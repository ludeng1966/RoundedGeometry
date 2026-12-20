# 给定高度表后，哪些端点可以独立选择

[总览](README.md) · [全半径的通用界](ALL_RADII.md) · [运行示例](CODEC.md) · [定理索引](THEOREMS.md) · [独立穷举](records/tests/adaptive.json)

五针示例给出了一张固定的数值高度表 $H$。通用的完整编码要 11 位，但和这张表相容的完整答案只有 180 种，8 位刚好足够。这个差别来自高度表里的重合和先后关系。下面给出精确的可实现性判据、计数公式和逐个编号方法。

## 1　要恢复的数据

记 $p_i$ 为第 $i$ 根探针，$E_0(r)=\{x:x+[-r,r]^d\subseteq S\}$。在半径 $r\ge 0$ 时，沿 $E_0(r)$ 内的连续路径从 $p_i$ 走到 $p_j$，其答案记为 $R_r(i,j)$。自查询 $R_r(i,i)$ 等价于 $p_i$ 安全。把所有答案写成数值高度 $H_{ij}\ge 0$ 及端点标记 $b_{ij}\in\{0,1\}$，

$$
R_r(i,j)\ \Longleftrightarrow\ r<H_{ij}
 \ \lor\ (r=H_{ij}\land b_{ij}=1).
$$

空谱写作 $(0,0)$，只在零半径成功写作 $(0,1)$。表 $H$ 同时给出对角和非对角的数值，不泄露这两种零高度的区别。下文计数只计算**附加消息**，不计算已经给出的 $H$。

**结果。** 对每张给定的 $H$，可以同时回答三个问题。

1. 能否补出至少一套端点？有解的充要条件是 $H$ 非负、对称，且对所有 $i,j,k$ 有
   $H_{ik}\ge\min(H_{ij},H_{jk})$。
2. 指定某套端点后，能否由真实的闭立方体安全路径产生？只需检查第 2 节的有限比较。若可行，在 $n+1$ 维的一个有界轴向网格内就能实现。
3. 有解时，不同标号之间的答案种数与含对角的答案种数分别等于第 4 节的两个乘积。每个乘积 $M$ 的最小定长位数是 $w(M)=\min\{k\in\mathbb N:M\le 2^k\}$。一个消息同时回答所有半径的指定查询。

**适用范围。** 实现定理覆盖一般有界轴向网格。同一个 $H$ 的所有合法补法共享维数、盒、墙表、探针和整个距离场。具体给定的某个场、某个程序模板或某种有限精度的硬件约束可能进一步排除补法。因此该计数是给定 $H$ 后的一般网格最坏代价。对 binary32 程序，公式总能给出可用上界。在[双事件族](CASES.md)中它也达到下界。一般的 $H$ 没有在这里被编译成 binary32 程序。若还要固定全部三轨计数和无标号等距类型，[反射构造](TOWER.md)用额外的 $w(M_{\rm full}(H))$ 根轴同时做到，最少消息数不变。

## 2　有限比较判据

用 $(h,b)\preceq(k,e)$ 表示第一段半径谱包含在第二段中。对非负高度，这等价于

$$
h<k\quad\text{或}\quad h=k\ \land\ (b=1\Rightarrow e=1).
$$

当 $h>k$ 时，两高度之间的半径构成反例。当 $h=k$ 时，只有该高度的成员资格可能不同。此论证也涵盖 $h=k=0$。写 $T_{ij}=(H_{ij},b_{ij})$，必要且充分的检查为

$$
T_{ij}=T_{ji},\qquad
T_{ij}\preceq T_{ik}\ \lor\ T_{jk}\preceq T_{ik}
\qquad(\forall i,j,k).
$$

路径可以反向和拼接，所以每一层 $R_r$ 都对称、传递。反过来，两个输入谱中的较小者恰是它们的交。把交包含于输出谱的条件写开，正是上式。检测至多使用三重标号循环。**允许下标重复**，例如 $T_{ij}\preceq T_{ii}$ 来自 $k=i$。如果 $T_{01}=(2,1)$ 而 $T_{00}=(2,0)$，两针能在 2 处相连、起针自己却不安全，这会被拒绝。强制所有时刻的自反性同样错误。

遗忘标记得到第 1 节的数值条件。反方向只需令所有标记为 1。对有理求解器报告还有规范性要求，空谱为 `none`，零点单例为 `some (0,true)`，`some (0,false)` 不予接受。`Profile.check` 的布尔结果与可实现性等价。它也接受任意正维程序在有理针上的实际报告。

形式化见 [ProfileOrder](CriticalLayers/ProfileOrder.lean)、[ProfileReadout](CriticalLayers/ProfileReadout.lean)、[ProfileCheck](CriticalLayers/ProfileCheck.lean) 和 [HeightClasses](CriticalLayers/HeightClasses.lean)。

## 3　必要条件何以充分

设 $a>0$ 且 $a>\max_{ij}H_{ij}$，空表时取任意正数。坐标顺序是 $(y,x_0,\ldots,x_{n-1})$。在盒 $[-4a,4a]^{n+1}$ 内，探针 $p_i$ 的 $y=2a$、$x_i=2a$，其他横坐标为 $-2a$。记 $u\triangleleft_b v$ 表示 $u<v$ 或 $u=v$ 且 $b=1$。

定义 $S_b$ 为盒中同时满足下列条件的点。

$$
\begin{aligned}
 &\exists i,\quad x_i>a,\\
 &x_i\ge0 \quad\Longrightarrow\quad y\triangleleft_{b_{ii}} 2a+H_{ii},\\
 &i\ne j,\quad x_i,x_j\ge0 \quad\Longrightarrow\quad
 -H_{ij}\le y\ \land\ y\triangleleft_{b_{ij}} H_{ij}.
\end{aligned}
$$

每一条条件都只看坐标与有限常数的比较。每个轴统一使用 $-4a,4a,0,a$ 及所有 $H_{ij},-H_{ij},2a+H_{ij}$ 为墙。允许冗余墙。探针相异，任何一个标记改变时都无需改变这些数据。

**共同的距离场。** 若一点是某个 $S_b$ 的内点，可以沿 $y$ 方向向上小移而仍留在 $S_b$。此时激活的条件没有改变，所以移动前的点在每一条已激活的可变上界处都有严格余量。它属于每个 $S_{b'}$。由内部的开放性和双向包含，所有内部相同。对正半径，开立方体落在集合内等价于落在其内部，故所有集合有同一距离场。这个结论甚至不要求标记通过第 2 节的检查。

**自查询。** 若 $p_i$ 安全，则把扰动全部用在 $y$ 的正方向给出 $r\triangleleft_{b_{ii}}H_{ii}$。反过来，该条件保证 $r<a$。扰动盒内 $x_i>a$，其他横坐标严格为负，唯一激活的上界也满足。

**正向路径。** 若 $R_r(i,j)$ 应为真，传递性先保证两针各自安全。把 $p_i$ 的 $y$ 从 $2a$ 降到 0。保持 $x_i=2a$，把 $x_j$ 升至 $2a$，再把 $x_i$ 降至 $-2a$，最后沿 $y$ 升至 $p_j$。在横向两段上，任何扰动至多激活 $i,j$ 两个下标，且 $[-r,r]$ 落在对应的共同纵窗内。整条折线安全。自查询用常值路径。

**反向排除绕路。** 每个安全中心至少有一个 $x_i>a$，称这样的 $i$ 为在场的标号。若不同的 $i,j$ 同时在场，固定横向，分别向上和向下扰动 $r$ 得到

$$
-H_{ij}\le y-r,\qquad y+r\triangleleft_{b_{ij}}H_{ij}.
$$

所以 $r\le H_{ij}$，等号时上界必须允许取等。每个点上所有在场标号都属于同一个类，这里用 $i=j$ 或 $R_r(i,j)$ 建立等价关系。严格不等式 $x_i>a$ 在相对邻域中保持，故这个类沿任何连续路径局部常值，在整个参数区间上必为同一类。不同针之间若有路径就必须满足指定的 $R_r(i,j)$。这里的局部常值论证避免了假设路径只穿过有限次墙。

[Profile](CriticalLayers/Profile.lean) 定义原始集合，[ProfileGrid](CriticalLayers/ProfileGrid.lean) 证明同网格同场，[ProfilePaths](CriticalLayers/ProfilePaths.lean) 与 [ProfileRealization](CriticalLayers/ProfileRealization.lean) 分别给出路径和逆向判据。`Profile.universal` 的构造数据在量化标记之前一次选定。`Readback.realization` 在 [Review.lean](Review.lean) 中将它重写成了逐坐标扰动与连续路径。

## 4　每个高度上独立数什么

以下假定数值表合格。为每个候选半径 $r$ 定义两种等价关系，

$$
i\sim_{\rm w} j\iff i=j\lor H_{ij}\ge r,\qquad
i\sim_{\rm s} j\iff i=j\lor H_{ij}>r.
$$

用 $w_r(i),s_r(i)$ 表示各自类里的最小标号。加入相等条件只是为每个标号分配代表，自查询的答案仍由 $R_r$ 决定。

### 4.1　事件、子类与可缺席的代表

对所有有序对，包括对角，生成 $(H_{ij},w_{H_{ij}}(i))$，去重得到事件集合 $\mathcal E$。同半径下处于不同弱类的事件分开处理。对一个事件 $z=(r,u)$，取

$$
L_z=\{s:H_{ss}\ge r,\ w_r(s)=u,\ s_r(s)=s\},\qquad
O_z=\{s\in L_z:H_{ss}=r\}.
$$

$L_z$ 每个元素代表一个严格类。$H_{ss}>r$ 的代表必定安全。$H_{ss}=r$ 的代表只能自己构成严格类，因为 $H_{sj}\le H_{ss}$。它可以在该层退出。对**完整查询**，可缺席者为 $O_z$。对**只查不同标号**，可以统一将所有对角标记设成 1，这只会增加自环，保持对称和传递。因此这时取可缺席集合为空。两个查询任务都保留相同的 $H$。

合法的局部选择就是先在可缺席者中任选一个子集删去，再给其余代表作任意划分。删去者和 $L_z$ 外的标号在局部关系中没有任何边。局部关系只作用于代表。

### 4.2　为什么各事件的选择可以相乘

从全表到局部，把 $R_r$ 限制在 $L_z$ 上就得到上述选择。反过来，若局部关系为 $P_z$，只在每个标号对自己的高度取一次值，

$$
b_{ij}=1\iff
P_{(r,w_r(i))}\bigl(s_r(i),s_r(j)\bigr),\qquad r=H_{ij}.
$$

当 $r\le H_{ij}$ 且 $(r,w_r(i))$ 是事件时，右侧也正好给出 $R_r(i,j)$。取等时这是定义，严格小于时两个严格类代表相同且必定安全。于是要证传递性，只需考虑 $R_r(i,j),R_r(j,k)$ 同时为真。数值条件给出 $r\le H_{ik}$。若严格小于就已成功，若取等，三者处于同一弱类，直接在同一事件里用 $P_z$ 的传递性。对称性同理。

最后，标号到其严格代表或者相同，或者本来就严格连通。将标号换成代表不会改变任一真实答案。反向在代表上重新限制时，代表是自己的严格代表，故每个局部选择都原样返回。这就建立了双射。只给一个可用的编码而缺少这个逆向论证，无法得到精确基数。

### 4.3　精确公式

记 $k_z=|L_z|$，$d_z=|O_z|$。用 $G(k,d)$ 表示 $k$ 个代表中恰有 $d$ 个可以缺席时的选择数。将第一个可缺席者分成在场和退出两支，有

$$
G(k,0)=B_k,\qquad
G(k,d+1)=G(k,d)+G(k-1,d)\quad(0\le d<k).
$$

由双射，

$$
\boxed{\displaystyle
 M_{\rm off}(H)=\prod_{z\in\mathcal E} B_{k_z},\qquad
 M_{\rm full}(H)=\prod_{z\in\mathcal E}G(k_z,d_z).}
$$

空积为 1。按删去 $j$ 个可缺席者直接分类，还可在纸面上写作
$G(k,d)=\sum_{j=0}^d\binom dj B_{k-j}$。Lean 采用前面的递推、局部双射和乘积证明，计算时使用数组动态规划。`Profile.completion_count` 给出补全与有限编号的等势。`Profile.sharp` 进一步把任意路径读取函数能否在 $q$ 条消息内成功，等价到相应乘积不超过 $q$。

这一步的下界也适用于把 $c,p$ 交给读者的情形。第 3 节的整族空间共享这些数据。任何两张在要求范围内不同的表，在某一对 $i,j$ 的高度 $H_{ij}$ 就可区分。两个空间若收到相同消息，读取函数在该查询上只能给出同一答案。上界则直接读出所选表。这里允许先固定 $H$ 再选读取函数。

证明入口为 [LocalFactor](CriticalLayers/LocalFactor.lean)、[HeightEvents](CriticalLayers/HeightEvents.lean)、[HeightDecode](CriticalLayers/HeightDecode.lean)、[HeightEncode](CriticalLayers/HeightEncode.lean) 和 [HeightCost](CriticalLayers/HeightCost.lean)。

## 5　实际编号与反编号

程序按行优先扫描有序对，重复事件保留最后一次出现，子类按照代表从小到大排列。可缺席者依次处理，在场的编号排在退出之前。退出分支越过前一段的全部 $G(k,d-1)$ 个编号。剩余在场者用[受限增长串的 Bell 编号](ALL_RADII.md)排列。设有 $m$ 个事件，局部编号 $t_\ell$ 的范围是 $0\le t_\ell<f_\ell$，第一项占最低位，

$$
t=t_0+f_0(t_1+f_1(\cdots+f_{m-2}t_{m-1})).
$$

零个事件输出 0，单个事件直接输出 $t_0$。逆过程每次求商和余数。最后按整个乘积取一次向上取整，不给每个事件单独填充二进制位。`Profile.readWords_eq` 证明顺序读取的实现等同于对每个事件单独查找。`Profile.local_inverse` 保证每个范围内的整数都能解成合格的表、保持 $H$，再编码得到原整数。`Profile.local_codec` 给出相反方向。异针模式下只保证非对角项，输出时对角标成 `_`。

`Profile.complete_family` 把有理数程序算出的消息数、同场几何族和所有半径的最小位数放在同一个定理里。`Profile.adaptive` 证明消息数至多是[通用界](ALL_RADII.md)，并给出基于合格表的最优整数编码。`Profile.local_program` 对基线实际求解器的表直接成立。参见 [HeightAlgorithm](CriticalLayers/HeightAlgorithm.lean)、[LocalWord](CriticalLayers/LocalWord.lean)、[MixedRadix](CriticalLayers/MixedRadix.lean)、[AdaptiveCode](CriticalLayers/AdaptiveCode.lean)、[AdaptiveCorrect](CriticalLayers/AdaptiveCorrect.lean) 和 [AdaptiveTheorem](CriticalLayers/AdaptiveTheorem.lean)。

## 6　把五针例子算到底

[五针高度表](examples/heights.csv)来自实际的二维程序。下表按 `inspect` 的输出顺序列出，和半径的大小次序可以不同。

| 半径 | 弱类代表 | 严格类代表 $L$ | 可缺席者 $O$ | 只查不同标号 | 含对角 |
|---:|---:|---|---|---:|---:|
| 3 | 2 | 2 | 2 | 1 | 2 |
| 1 | 1 | 1、2 | 1 | 2 | 3 |
| 2 | 2 | 2、3 | 3 | 2 | 3 |
| 0 | 0 | 0、1、4 | 0、4 | 5 | 10 |

因此两种任务分别有 $1\cdot2\cdot2\cdot5=20$ 和 $2\cdot3\cdot3\cdot10=180$ 种答案。完整编号 131 的四个局部编号为 $1,2,0,7$，因为 $131=1+2(2+3(0+3\cdot7))$。异针编号 13 的局部编号为 $0,1,0,3$。两条消息的二进制写法是 `10000011` 和 `01101`。这里的 180 种是一般网格上和这张 $H$ 相容的全表数，未要求这些表都能由示例中的二维门产生。

| 高度表 | 不同标号消息数 | 完整消息数 | 两种最小位数 |
|---|---:|---:|---:|
| [两针双事件](examples/roof-heights.csv) | 2 | 8 | 1、3 |
| [三针分层](examples/nested-heights.csv) | 4 | 32 | 2、5 |
| 四针全部高度为零 | 15 | 52 | 4、6 |
| [五针真实求解器](examples/heights.csv) | 20 | 180 | 5、8 |

[原始事件表](records/tests/events.txt)和[局部编号逐项输出](records/tests/fixed.tsv)可直接核算这些整数。独立 Python 代码没有调用上面的乘积公式，它枚举对称端点安排，在所有高度和相邻高度之间直接检查关系，再把完整集合与 Lean 的全部编号逐一比较。三维的独立网格检查另从 $S_b$ 的原始定义计算立方体包含和面关联，见[复验说明](VERIFICATION.md)。
