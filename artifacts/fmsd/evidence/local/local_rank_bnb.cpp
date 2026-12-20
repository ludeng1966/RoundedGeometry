// Fixed-centre coverage for PS-DAG. No geometry or certificate oracle is used.
// local_rank_bnb.exe file.stmt (p|q|mid|hex:bits64,...) num[/den] [file.smt2|-] [batch]
#include <algorithm>
#include <array>
#include <atomic>
#include <cfenv>
#include <charconv>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <immintrin.h>

namespace {
using I = std::int64_t;
using U = std::uint64_t;
using Clock = std::chrono::steady_clock;
constexpr int N = 32, M = 64;
constexpr I top = 0x7f7fffff;
constexpr double overflow = 0x1.ffffffp127;
static_assert(sizeof(float)==4 && std::numeric_limits<float>::is_iec559 &&
              sizeof(double)==8 && std::numeric_limits<double>::is_iec559);
void require(bool ok, const char *why) {
    if (!ok) throw std::runtime_error(why);
}
template<class T, class S> T bits(S s) {
    static_assert(sizeof(T)==sizeof(S));
    T t;
    std::memcpy(&t,&s,sizeof t);
    return t;
}
void check_environment() {
    require(std::fegetround()==FE_TONEAREST && (_mm_getcsr() & 0xe040u)==0,
            "requires RNE, FTZ=DAZ=0");
    volatile float tiny = std::numeric_limits<float>::denorm_min(), one=1, half=0x1p-24f;
    volatile double den = std::numeric_limits<double>::denorm_min(), zero=0;
    require(tiny+tiny>tiny && den+zero>zero && one+half==one &&
            (one+2*half)+half==one+4*half, "bad FP controls");
}
I rank32(float x) {
    const auto b=bits<std::uint32_t>(x);
    const I m=b & 0x7fffffffu;
    return (b>>31) ? -m : m; // collapse both zeroes; infinity is the exterior sentinel
}
std::uint32_t raw(I r) {
    return r<0 ? (std::uint32_t(-r)|0x80000000u) : std::uint32_t(r);
}
float value(I r) { return bits<float>(raw(r)); }
I sum(I a,I b) {
    const float z = value(a)+value(b); // one binary32 instruction, no wider intermediate
    return rank32(z);
}
double wall(I r) {
    if (r==top) return overflow;
    if (r==-top-1) return -overflow;
    return (double(value(r))+double(value(r+1)))*0.5; // adjacent floats: exact in binary64
}
U number(const std::string &s,int base=10) {
    U v=0;
    const auto end=s.data()+s.size();
    auto a=std::from_chars(s.data(),end,v,base);
    require(a.ec==std::errc{} && a.ptr==end,"invalid integer");
    return v;
}
struct Radius {
    U num,den;
    explicit Radius(const std::string &s) {
        auto p=s.find('/');
        num=number(s.substr(0,p));
        den=p==std::string::npos ? 1 : number(s.substr(p+1));
        require(den!=0,"zero denominator");
    }
};
struct Range { I lo=0,hi=0; };
using Box=std::array<Range,N>;
using Point=std::array<I,N>;
struct Instance {
    int d=0,m=0;
    std::array<double,N> l{},h{},p{},q{};
    std::array<Box,M> guard{};
    explicit Instance(std::istream &f) {
        std::string magic;
        int n=0;
        require(bool(f>>magic>>d>>m>>n) && magic=="U" "11E" && d>=2 && d<=N && m>0 && m<=M &&
                n==2, "expected a two-pin PS-DAG statement");
        auto hex=[&](std::size_t width){
            std::string t;
            require(bool(f>>t) && t.size()==width,"bad bit string");
            return number(t,16);
        };
        auto f64=[&](){
            double x=bits<double>(hex(16));
            require(std::isfinite(x) && std::abs(x)<overflow,"input not finite after RNE");
            return x;
        };
        auto f32=[&](){
            auto u=std::uint32_t(hex(8));
            require((u&0x7fffffffu)<=top,"non-finite guard");
            return rank32(bits<float>(u));
        };
        for(int i=0;i<d;++i) {
            l[i]=f64(); h[i]=f64();
            require(l[i]<=h[i],"inverted clip");
        }
        for(int w=0;w<m;++w) for(int i=1;i<d;++i) {
            auto &g=guard[w][i];
            g.lo=f32(); g.hi=f32();
            require(g.lo<=g.hi,"inverted word");
        }
        for(auto *v:{&p,&q}) for(int i=0;i<d;++i) {
            (*v)[i]=f64();
            require(l[i]<=(*v)[i] && (*v)[i]<=h[i],"pin outside box");
        }
        require(!(f>>magic),"trailing data");
    }
};

// Exact signs of z +/- num/den - w, in units 2^-1075/den. Each term is
// a shifted unsigned product; 35 limbs cover even unrestricted binary64 and
// uint64 denominators. Splitting into 32-bit halves keeps this ISO C++17.
struct Nat {
    std::array<U,35> a{};
    void add_word(unsigned i,U v) {
        while(v) {
            U old=a[i];
            a[i]+=v; v=U(a[i]<old); ++i;
        }
    }
    void add(U v,unsigned shift) {
        const unsigned i=shift/64,k=shift%64;
        add_word(i,v<<k);
        if(k) add_word(i+1,v>>(64-k));
    }
    void product(U x,U y,unsigned shift) {
        const U mask=0xffffffffu;
        add((x&mask)*(y&mask),shift);
        if(x>>32) add((x>>32)*(y&mask),shift+32);
        if(y>>32) {
            add((x&mask)*(y>>32),shift+32);
            add((x>>32)*(y>>32),shift+64);
        }
    }
};
struct Exact {
    Nat pos,neg;
    U den;
    double approx;
    void add(double x,bool subtract=false,bool halve=false) {
        const U u=bits<U>(x);
        const unsigned e=unsigned((u>>52)&2047);
        U sig=u&((U(1)<<52)-1);
        if(e) sig|=U(1)<<52;
        ((bool(u>>63)!=subtract)?neg:pos).product(sig,den,std::max(1u,e)-unsigned(halve));
    }
    Exact(double p,double q,bool middle,Radius r,bool upper) : den(r.den),approx(p) {
        add(p,false,middle);
        if(middle) {add(q,false,true); approx=(p+q)*0.5;}
        (upper?pos:neg).add(r.num,1075);
        approx+=(upper?1.0:-1.0)*(double(r.num)/double(r.den));
    }
    int cmp(double w) const {
        Exact t=*this;
        t.add(w,true);
        for(int i=34;i>=0;--i)
            if(t.pos.a[i]!=t.neg.a[i]) return t.pos.a[i]<t.neg.a[i] ? -1:1;
        return 0;
    }
    bool left(I i) const {
        const int c=cmp(wall(i));
        return c<0 || (c==0 && i%2==0);
    }
    I rounded() const {
        constexpr double mx=std::numeric_limits<float>::max();
        I i=approx>=mx ? top : approx<=-mx ? -top : rank32(float(approx));
        // The approximation is never trusted, including near cancellation and ties.
        if(!left(i-1) && left(i)) return i;
        I l=-top,h=top;
        while(l<h) {
            I k=l+(h-l)/2;
            if(left(k)) h=k; else l=k+1;
        }
        return l;
    }
};
struct Projection {
    Box box{};
    int outside=-1;
    int sign=0;
};
Projection project(const Instance &s,int pin,Radius r) {
    Projection t;
    for(int i=0;i<s.d;++i) {
        double p=pin==1?s.q[i]:s.p[i];
        Exact a(p,s.q[i],pin==2,r,false), b(p,s.q[i],pin==2,r,true);
        if(a.cmp(s.l[i])<0) {t.outside=i; t.sign=-1; break;}
        if(b.cmp(s.h[i])>0) {t.outside=i; t.sign=1; break;}
        t.box[i]={a.rounded(),b.rounded()};
    }
    return t;
}
struct Result {
    U nodes=0,splits=0,pruned=0;
    unsigned depth=0;
    bool safe=false;
    Point witness{};
};
struct Search {
    const Instance &s;
    Box box;
    Result out{};
    bool fail(bool high) {
        for(int i=0;i<s.d;++i) out.witness[i]=high?box[i].hi:box[i].lo;
        return false;
    }
    bool cover(U active,unsigned depth) {
        ++out.nodes;
        out.depth=std::max(out.depth,depth);
        Box image;
        for(int i=1;i<s.d;++i)
            image[i]={sum(box[0].lo,box[i].lo),sum(box[0].hi,box[i].hi)};
        bool low=false,high=false;
        std::array<unsigned,N> score{};
        std::array<I,N> cut{};
        std::array<bool,N> event{};
        for(int w=0;w<s.m;++w) {
            const U mask=U(1)<<w;
            if(!(active&mask)) continue;
            const auto &g=s.guard[w];
            bool l=true,h=true,disjoint=false;
            for(int i=1;i<s.d;++i) {
                if(image[i].hi<g[i].lo || g[i].hi<image[i].lo) {disjoint=true; break;}
                l=l && g[i].lo<=image[i].lo;
                h=h && image[i].hi<=g[i].hi;
            }
            if(disjoint) {active&=~mask;continue;}
            if(l && h) {++out.pruned;return true;} // one whole word covers this subbox
            low|=l; high|=h;
            for(int i=1;i<s.d;++i) {
                const bool below=image[i].lo<g[i].lo;
                if(!below && image[i].hi<=g[i].hi) continue;
                for(int j:{0,i}) if(box[j].lo<box[j].hi) {
                    ++score[j];
                    int other=i-j;
                    if(box[other].lo!=box[other].hi || event[j]) continue;
                    // With a singleton mate, split at an exact guard preimage.
                    I a=box[j].lo,b=box[j].hi;
                    while(b-a>1) {
                        I m=a+(b-a)/2, v=sum(m,box[other].lo);
                        if(below ? v<g[i].lo : v<=g[i].hi) a=m; else b=m;
                    }
                    event[j]=true; cut[j]=a;
                }
            }
        }
        if(!low || !high) return fail(low);
        int j=0;
        for(int i=1;i<s.d;++i) if(score[i]>score[j]) j=i;
        require(score[j]>0,"undecided singleton");
        const Range old=box[j];
        const I pivot=event[j]?cut[j]:old.lo+(old.hi-old.lo)/2;
        ++out.splits;
        box[j].hi=pivot;
        if(!cover(active,depth+1)) return false;
        box[j]={pivot+1,old.hi};
        if(!cover(active,depth+1)) return false;
        box[j]=old;
        return true;
    }
};
Result solve(const Instance &s,const Projection &p) {
    if(p.outside>=0) return {};
    Search a{s,p.box};
    a.out.safe=a.cover(~U(0),0);
    return a.out;
}
std::string lit(I r) {
    std::ostringstream o;
    o<<"((_ to_fp 8 24) #x"<<std::hex<<std::setfill('0')<<std::setw(8)<<raw(r)<<")";
    return o.str();
}
void emit(const std::string &path,const Instance &s,const Projection &p) {
    std::ofstream f(path);
    require(bool(f),"cannot open SMT output");
    f<<"; SAT iff a closed-box counterexample exists. Finite rank image, RNE.\n(set-logic QF_FP)\n";
    if(p.outside>=0) {
        f<<"; Exact clip failure at axis "<<p.outside<<" sign "<<p.sign<<"\n(assert true)\n";
    } else {
        for(int i=0;i<s.d;++i) {
            f<<"(declare-fun x"<<i<<" () (_ FloatingPoint 8 24))\n"
             <<"(assert (and (fp.leq "<<lit(p.box[i].lo)<<" x"<<i<<") (fp.leq x"<<i<<" "<<lit(p.box[i].hi)<<")))\n";
            if(i) f<<"(define-fun y"<<i<<" () (_ FloatingPoint 8 24) (fp.add RNE x0 x"<<i<<"))\n";
        }
        f<<"(assert (not "<<(s.m==1 ? "\n" : "(or\n");
        for(int w=0;w<s.m;++w) {
            f<<" (and";
            for(int i=1;i<s.d;++i) {
                auto g=s.guard[w][i];
                f<<" (fp.leq "<<lit(g.lo)<<" y"<<i<<") (fp.leq y"<<i<<" "<<lit(g.hi)<<")";
            }
            f<<")\n";
        }
        f<<(s.m==1 ? "))\n" : ")))\n");
    }
    f<<"(check-sat)\n";
    f.close(); require(bool(f),"SMT write failed");
}
template<class F> std::array<double,3> measure(F run,U batch) {
    std::array<double,11> t{};
    volatile U sink=0;
    for(auto &v:t) {
        const auto start=Clock::now();
        for(U k=0;k<batch;++k) {
            // Keep identical repeated inputs from becoming one loop-invariant query.
            std::atomic_signal_fence(std::memory_order_seq_cst);
            auto ans=run();
            sink+=ans.nodes+ans.splits+U(ans.safe)+U(ans.witness[0]);
        }
        v=std::chrono::duration<double,std::nano>(Clock::now()-start).count()/double(batch);
    }
    std::sort(t.begin(),t.end());
    return {t[2],t[5],t[8]};
}
} // namespace

int main(int argc,char **argv) try {
    require(argc>=4 && argc<=6,"usage: local_rank_bnb file.stmt p|q|mid|hex:bits64,... num[/den] [query.smt2|-] [batch]");
    check_environment();
    std::ifstream f(argv[1]);
    Instance s(f);
    std::string which=argv[2];
    if(which.compare(0,4,"hex:")==0) {
        std::size_t start=4;
        for(int i=0;i<s.d;++i) {
            const auto end=which.find(',',start);
            require((end==std::string::npos)==(i+1==s.d),"wrong centre dimension");
            const auto t=which.substr(start,end-start);
            require(t.size()==16,"expected one binary64 bit string per axis");
            s.p[i]=bits<double>(number(t,16));
            require(std::isfinite(s.p[i]),"non-finite centre");
            if(end!=std::string::npos) start=end+1;
        }
        which="p";
    }
    require(which=="p" || which=="q" || which=="mid","unknown center");
    int pin=which=="p"?0:which=="q"?1:2;
    Radius r(argv[3]);
    auto p=project(s,pin,r);
    auto ans=solve(s,p);
    if(argc>=5 && std::string(argv[4])!="-") emit(argv[4],s,p);
    U batch=argc==6?number(argv[5]):256;
    require(batch<=1000000,"invalid batch");
    std::array<double,3> core{},full{};
    if(batch) {
        core=measure([&](){return solve(s,p);},batch);
        full=measure([&](){return solve(s,project(s,pin,r));},batch);
    }
    std::cout<<std::fixed<<std::setprecision(3)
        <<"{\"status\":\""<<(p.outside>=0?"OUTSIDE":ans.safe?"SAFE":"BAD")
        <<"\",\"dim\":"<<s.d<<",\"words\":"<<s.m<<",\"nodes\":"<<ans.nodes
        <<",\"splits\":"<<ans.splits<<",\"pruned\":"<<ans.pruned<<",\"depth\":"<<ans.depth
        <<",\"outside\":"<<p.outside<<",\"sign\":"<<p.sign<<",\"batch\":"<<batch
        <<",\"core_ns\":["<<core[0]<<","<<core[1]<<","<<core[2]
        <<"],\"full_ns\":["<<full[0]<<","<<full[1]<<","<<full[2]<<"],\"box\":[";
    if(p.outside<0) for(int i=0;i<s.d;++i)
        std::cout<<(i?",":"")<<"["<<p.box[i].lo<<","<<p.box[i].hi<<"]";
    std::cout<<"],\"witness\":[";
    if(!ans.safe && p.outside<0) for(int i=0;i<s.d;++i)
        std::cout<<(i?",":"")<<ans.witness[i];
    std::cout<<"],\"witness_hex\":[";
    if(!ans.safe && p.outside<0) for(int i=0;i<s.d;++i)
        std::cout<<(i?",":"")<<"\""<<std::hex<<std::setw(8)<<std::setfill('0')
                 <<raw(ans.witness[i])<<"\"";
    std::cout<<"]}\n";
    return 0;
} catch(const std::exception &e) {
    std::cerr<<e.what()<<'\n';return 2;
}
