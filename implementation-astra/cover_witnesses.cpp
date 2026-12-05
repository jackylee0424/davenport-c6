// Independently enumerate every doubled-point mask of length 22, test its
// actual total, and select one zero-four whose concrete 18-point remainder
// can be checked by a separate Walsh search. An earlier spectrum catalogue
// is only a scheduling hint. Each normalized remainder is the image under
// an explicitly constructed invertible map and is tested as actual points.
#include "caphash.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace caphash;using I=std::vector<int>;using Clock=std::chrono::steady_clock;
using Key=std::array<uint8_t,18>;
struct Hash{size_t operator()(const Key&v)const{W a=0,b=0;uint16_t c=0;memcpy(&a,v.data(),8);memcpy(&b,v.data()+8,8);memcpy(&c,v.data()+16,2);
return (a*0x9e3779b97f4a7c15ull)^(b*0xbf58476d1ce4e5b9ull)^(W(c)*0x94d049bb133111ebull);}};
struct Four{int use,dup;Hist h;};
struct Cover{
    int t,d,all,phase;I pts;Hist base{};std::vector<Four> fours;std::vector<uint8_t> sums;
    std::unordered_map<W,int>&freq;std::unordered_set<W>&possible;std::unordered_map<Key,int,Hash>&selected;
    std::vector<Key>&outputs;std::vector<int>&multiplicity;
    long long count=0,weighted=0,covered=0;std::ofstream remainder;Clock::time_point start=Clock::now();
    Cover(int t,int phase,std::unordered_map<W,int>&freq,std::unordered_set<W>&possible,std::unordered_map<Key,int,Hash>&selected,std::vector<Key>&out,I&mult):
       t(t),d(22-t),all((1<<t)-1),phase(phase),sums(1<<t),freq(freq),possible(possible),selected(selected),outputs(out),multiplicity(mult){
       if(phase==2)remainder.open("cover-exception-"+std::to_string(t)+".bin",std::ios::binary);}
    void blocks(int next,int left,int sum,int used,int dupl,Hist h){
        if(!left){if(!sum)fours.push_back({used,dupl,h});return;}
        for(int j=next;j<t;j++){int x=pts[j],b=1<<j;Hist h1=h;append(h1,weights[x]);int z=add3[sum][x];
            blocks(j+1,left-1,z,used|b,dupl,h1);if(left>=2){append(h1,weights[x]);blocks(j+1,left-2,add3[z][x],used|b,dupl|b,h1);}}
    }
    Key normalize(int support,int dup,const Hist&h,const Four&f){
        I points;for(int m=support;m;m&=m-1)points.push_back(__builtin_ctz((unsigned)m));std::array<W,20> color{};
        for(int c=0;c<40;c++){unsigned h0=h[c]-f.h[c];int ns[3]={int(h0>>5),int(h0&31),0};ns[2]=18-ns[0]-ns[1];
            int cp=16*ns[0]+std::min(ns[1],ns[2]);W u[3];
            for(int j=0;j<3;j++)u[j]=salts[cp]^((salts[j==0?320:352]+salts[384+ns[j]])*0x9e3779b97f4a7c15ull);
            for(int i:points)color[i]+=u[dot3[pts[i]][c]];}
        std::sort(points.begin(),points.end(),[&](int i,int j){if(((dup>>i)^(dup>>j))&1)return ((dup>>i)&1)!=0;if(color[i]!=color[j])return color[i]>color[j];return i<j;});
        // Enumerate all coordinate tuples in the chosen old-space basis.
        // The inverse sends each actual point to its base-three index.
        std::array<int,81> inv,span{};inv.fill(-1);inv[0]=0;int n=1;
        for(int i:points)if(inv[pts[i]]<0){for(int j=0;j<n;j++){
            int a=add3[span[j]][pts[i]],b=add3[a][pts[i]];if(inv[a]>=0||inv[b]>=0)std::abort();
            span[j+n]=a;span[j+2*n]=b;inv[a]=j+n;inv[b]=j+2*n;}n*=3;}
        if(n!=81)std::abort();Key out{};int k=0,total=0;
        for(int i:points){int old=pts[i];out[k++]=inv[old];total=add3[total][old];
            if(dup>>i&1){out[k++]=inv[old];total=add3[total][old];}}
        if(total||k!=18)std::abort();std::sort(out.begin(),out.end());return out;
    }
    void row(int id){
        base={};int total=0;for(int x:pts){append(base,weights[x]);total=add3[total][x];}
        for(int m=1;m<=all;m++)sums[m]=add3[sums[m&(m-1)]][pts[__builtin_ctz((unsigned)m)]];
        fours.clear();blocks(0,4,0,0,0,{});
        for(int m=(1<<d)-1;m<=all;){weighted++;
            if(sums[m]==neg3[total]){
                count++;Hist h=base;for(int u=m;u;u&=u-1)append(h,weights[pts[__builtin_ctz((unsigned)u)]]);
                int best=0,idx=-1;
                for(unsigned j=0;j<fours.size();j++){const auto&f=fours[j];if(f.dup&~m)continue;
                    W w=fingerprint(h,f.h,18,__builtin_popcount((unsigned)(m&~f.use)));if(possible.count(w))continue;
                    if(phase==1)freq[w]++;else if(freq.at(w)>best){idx=j;best=freq.at(w);}}
                if(phase==2){if(idx<0){uint32_t rec[]={(uint32_t)id,(uint32_t)m};remainder.write((char*)rec,8);}
                    else{covered++;auto&f=fours[idx];int support=all&~(f.dup|(f.use&~m)),dup=m&~f.use;
                        auto key=normalize(support,dup,h,f);auto[i,newone]=selected.try_emplace(key,outputs.size());
                        if(newone){outputs.push_back(key);multiplicity.push_back(0);}multiplicity[i->second]++;}}
            }
            if(!m)break;int bit=m&-m,z=m+bit;m=z+((m^z)/bit>>2);}
    }
    void run(){std::ifstream in("cap-support-"+std::to_string(t)+".dat");if(!in)std::abort();int id=0;std::string s;
        while(getline(in,s)){std::istringstream l(s);pts.clear();int x;while(l>>x)pts.push_back(x);if(int(pts.size())!=t)std::abort();row(id++);}
        printf("pass %d support %d weighted %lld total_zero %lld assigned %lld cumulative_concrete_cores %zu seconds %.3f\n",phase,t,weighted,count,covered,outputs.size(),std::chrono::duration<double>(Clock::now()-start).count());fflush(stdout);}
};
int main(int argc,char**argv){
    init();std::unordered_map<W,int> freq;std::unordered_set<W> good;std::unordered_map<Key,int,Hash> selected;
    std::vector<Key> outputs;I mult;if(argc==2){std::ifstream in(argv[1]);if(!in)return 2;W x;while(in>>x)good.insert(x);}else for(int t=9;t<=18;t++){
        std::ifstream in("atomfactor-18-"+std::to_string(t)+".sig");if(!in)return 2;W x;while(in>>x)good.insert(x);}
    for(int phase:{1,2})for(int t=11;t<=19;t++)Cover(t,phase,freq,good,selected,outputs,mult).run();
    std::ofstream out("cover-core18.bin",std::ios::binary),counts("cover-core-multiplicity.bin",std::ios::binary);
    for(auto&v:outputs)out.write((char*)v.data(),18);for(uint32_t n:mult)counts.write((char*)&n,4);
}
