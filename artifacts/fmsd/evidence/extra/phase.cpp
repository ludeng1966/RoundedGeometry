#include "imgui.h"
#include "imgui_internal.h"

#include <fstream>
#include <iomanip>
#include <vector>
#include <cmath>
#include <array>
#include <cassert>
#include <cstring>
#include <iostream>
using namespace std;
void frames(const char* file,int count,double start,double step,int page,int upper,bool compensate){
 ImGui::CreateContext();auto& io=ImGui::GetIO();io.DisplaySize={800,600};io.IniFilename=nullptr;
 unsigned char* pixels;int width,height;io.Fonts->GetTexDataAsAlpha8(&pixels,&width,&height);
 auto& style=ImGui::GetStyle();style.WindowPadding={0,0};style.WindowBorderSize=0;style.WindowRounding=0;
 ofstream out(file);out<<setprecision(15)<<"t,d,scroll_input,item_input,page,scroll,max,gap,y,hover,detach,mouse,local\n";
 for(int t=-2;t<count;t++){
  double d=max(t,0)*step,s=start+d,item=s+128.25,base=page?floor(s/page)*page:0;
  float local=float(s-base);
  float y=float(item-base)-(compensate ? local-round(local) : 0);
  io.AddMousePosEvent(10,129.f);ImGui::NewFrame();
  assert(io.MousePos.y==129.f);
  ImGui::SetNextWindowPos({0,0});ImGui::SetNextWindowSize({800,600});
  ImGui::SetNextWindowContentSize({100,y+600});ImGui::SetNextWindowScroll({0,local});
  ImGui::Begin("trace",nullptr,ImGuiWindowFlags_NoDecoration|ImGuiWindowFlags_NoMove|ImGuiWindowFlags_NoSavedSettings);
  auto w=ImGui::GetCurrentWindow();assert(w->Pos.y==0);
  ImGui::SetScrollY(local);ImGui::SetCursorPosY(y);
  auto p=ImGui::GetCursorScreenPos();ImRect rect(p,{p.x+40,p.y+3.5f});
  ImGui::ItemSize(rect);ImGui::ItemAdd(rect,w->GetID("badge"));
  bool hover=ImGui::IsItemHovered();
  auto dl=ImGui::GetWindowDrawList();int k=dl->VtxBuffer.Size;
  dl->AddRectFilled(rect.Min,rect.Max,IM_COL32_WHITE);
  auto scroll=ImGui::GetScrollY(),mx=ImGui::GetScrollMaxY(),gap=mx-scroll;
  ImGui::End();ImGui::Render();
  bool found=false;for(auto list:ImGui::GetDrawData()->CmdLists)found|=dl==list;
  if(t>=0){
   assert(found&&dl->VtxBuffer.Size>=k+4);
   out<<t<<','<<d<<','<<s<<','<<item<<','<<base<<','<<scroll<<','<<mx<<','<<gap<<','<<dl->VtxBuffer[k].pos.y<<','<<hover<<','<<(gap<127||gap>upper)<<','<<io.MousePos.y<<','<<local<<'\n';
  }
 }
 assert(out);ImGui::DestroyContext();
}

void clipper_tests();
int main(){
 clipper_tests();
 for(int h:{1,2,4,5,8,16,32,64})
  for(int p=0;p<64;p++)
   for(int page:{0,4096}){
    string name=to_string(h)+"_"+to_string(p)+"_"+to_string(page)+".csv";
    frames(name.c_str(),64,43529000+p/8.0,h/8.0,page,129,true);
   }
}
