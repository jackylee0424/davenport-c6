// Check closure of the supplied representatives by constructing actual GL
// maps for every possible one-point extension. No canonical labeling
// rule from the generator is used. A hash only selects candidates for
// an explicit invertible coordinate map, verified point by point.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <sstream>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint64_t;using I=std::vector<int>;using Clock=std::chrono::steady_clock;
int plusv[81][81],negv[81],dot[40][81];
U mix(U x){x+=0x9e3779b97f4a7c15ull;x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;x=(x^(x>>27))*0x94d049bb133111ebull;return x^(x>>31);}
void init(){
    for(int x=0;x<81;x++)for(int y=0;y<81;y++){int s=0;for(int h:{1,3,9,27})s+=h*((x/h%3+y/h%3)%3);plusv[x][y]=s;if(!s)negv[x]=y;}
    int h=0;for(int f=1;f<81;f++)if(f<negv[f]){for(int x=0;x<81;x++){int s=0;for(int j:{1,3,9,27})s+=(x/j%3)*(f/j%3);dot[h][x]=s%3;}h++;}
}
struct Set{
    I v;std::array<bool,81> member{};std::array<U,81> colors{};U sig=0;
    Set(I v):v(v){for(int x:v){if(!x||member[x])std::abort();member[x]=true;}
        for(int h=0;h<40;h++){int n[3]{};for(int x:v)n[dot[h][x]]++;int base=32*n[0]+std::min(n[1],n[2]);sig+=mix(base);
            U a[3];for(int j=0;j<3;j++)a[j]=mix(100000+64*base+2*n[j]+(j==0));
            for(int x:v)colors[x]+=a[dot[h][x]];}
    }
};
std::array<int,81> eval(const std::array<int,4>&basis,int k){
    std::array<int,81> out{};int n=1;for(int j=0;j<k;j++){for(int i=0;i<n;i++){
        out[n+i]=plusv[out[i]][basis[j]];out[2*n+i]=plusv[out[n+i]][basis[j]];}n*=3;}return out;
}
bool iso(const Set&a,const Set&b){
    I v=a.v;std::array<int,4> basis{},image{};int k=0;std::array<int,81> coord{};coord.fill(-1);coord[0]=0;
    std::sort(v.begin(),v.end(),[&](int x,int y){return a.colors[x]<a.colors[y];});
    for(int z:v)if(coord[z]<0){basis[k++]=z;auto m=eval(basis,k);int n=1;for(int j=0;j<k;j++)n*=3;
        for(int i=0;i<n;i++)coord[m[i]]=i;if(k==4)break;}
    if(k!=4)std::abort();
    auto go=[&](auto&&self,int level)->bool{
        if(level==4){auto m=eval(image,4);bool unique[81]{};
            for(int x:m){if(unique[x])return false;unique[x]=true;}
            for(int x:a.v)if(!b.member[m[coord[x]]])return false;return true;}
        for(int x:b.v)if(a.colors[basis[level]]==b.colors[x]){
            image[level]=x;auto m=eval(image,level+1);int n=1;for(int j=0;j<=level;j++)n*=3;bool ok=true;
            for(unsigned i=0;i<v.size();i++)if(coord[v[i]]<n&&!b.member[m[coord[v[i]]]]){ok=false;break;}
            if(ok&&self(self,level+1))return true;
        }return false;};return go(go,0);
}
std::vector<Set> read(int t){
    std::vector<Set> bank;std::ifstream in("cap-support-"+std::to_string(t)+".dat");if(!in)std::abort();std::string l;
    while(getline(in,l)){I v;std::istringstream s(l);int x;while(s>>x)v.push_back(x);if(int(v.size())!=t)std::abort();bank.emplace_back(v);
        auto&z=bank.back();for(int x:v){if(z.member[negv[x]])std::abort();for(int y:v)if(x!=y&&z.member[negv[plusv[x][y]]])std::abort();}}
    return bank;
}
int main(){
    init();auto start=Clock::now();auto current=read(4);if(current.size()!=1||!iso(Set({1,3,9,27}),current[0]))return 2;
    for(int t=4;t<=19;t++){auto next=read(t+1);std::unordered_map<U,I> buckets;for(unsigned i=0;i<next.size();i++)buckets[next[i].sig].push_back(i);
        long long extensions=0,maps=0;for(auto&a:current){bool blocked[81]={true};for(int x:a.v){blocked[x]=blocked[negv[x]]=true;for(int y:a.v)if(x!=y)blocked[negv[plusv[x][y]]]=true;}
            for(int x=1;x<81;x++)if(!blocked[x]){I v=a.v;v.push_back(x);Set larger(v);extensions++;bool found=false;
                auto b=buckets.find(larger.sig);if(b!=buckets.end())for(int j:b->second){maps++;if(iso(larger,next[j])){found=true;break;}}
                if(!found){printf("FAILED size %d added %d\n",t,x);return 1;}}}
        printf("size %d input %zu next %zu extensions %lld explicit_map_tests %lld seconds %.3f\n",t,current.size(),next.size(),extensions,maps,std::chrono::duration<double>(Clock::now()-start).count());fflush(stdout);current.swap(next);
    }puts("PASS");
}
