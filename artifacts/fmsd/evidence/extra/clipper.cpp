// Run an unmodified ImGuiListClipper. No graphics backend is needed.
#include "imgui.h"
#include "imgui_internal.h"
#include <fstream>
#include <iomanip>
#include <cassert>
void clipper_tests() {
    std::ofstream out("clipper.csv");
    out << std::setprecision(15) << "scroll,explicit,two_items,top,delta,height,start,end\n";
    for (int s: {1000,16777184,16777214,16777216,16777218,16777220,16777222,33554432,43529000,43529004})
    for (int fixed: {0,1}) for (int two: {0,1}) {
        ImGui::CreateContext();
        auto &io=ImGui::GetIO();
        io.IniFilename=nullptr;
        io.DisplaySize={800,600};
        unsigned char* pixels;int width,height;
        io.Fonts->GetTexDataAsAlpha8(&pixels,&width,&height);
        auto &style=ImGui::GetStyle();
        style.WindowPadding={0,0};style.WindowBorderSize=0;style.ItemSpacing={0,4};
        for (int t=-2;t<=0;++t) {
            ImGui::NewFrame();
            ImGui::SetNextWindowPos({0,0});
            ImGui::SetNextWindowSize({800,600});
            ImGui::SetNextWindowContentSize({100,51000000.f});
            ImGui::SetNextWindowScroll({0,float(s)});
            ImGui::Begin("clip",nullptr,ImGuiWindowFlags_NoDecoration|ImGuiWindowFlags_NoMove|ImGuiWindowFlags_NoSavedSettings);
            auto w=ImGui::GetCurrentWindow();
            auto row=[&](){
                if (two) {ImGui::Dummy({10,4});ImGui::Dummy({10,5});}
                else ImGui::Dummy({10,13});
            };
            ImGuiListClipper clip;
            clip.Begin(3000000,fixed?17.f:-1.f);
            const float y=w->DC.CursorPos.y;
            float delta=0;
            int first=-1,last=-1;
            while (clip.Step()) {
                if (clip.DisplayStart>0) {first=clip.DisplayStart;last=clip.DisplayEnd;}
                for (int i=clip.DisplayStart;i<clip.DisplayEnd;++i) {
                    row();
                    if (i==0) delta=w->DC.CursorPos.y-y;
                }
            }
            if (t==0) {
                assert(ImGui::GetScrollY()==s && y==-s);
                out<<s<<','<<fixed<<','<<two<<','<<y<<','<<delta<<','<<clip.ItemsHeight<<','<<first<<','<<last<<'\n';
            }
            ImGui::End();
            ImGui::Render();
        }
        ImGui::DestroyContext();
    }
    assert(out.good());
}
