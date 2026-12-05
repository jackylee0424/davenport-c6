// GL4(F3)-orbits of pointed cap supports. The origin is always in the
// cap and is fixed. Coordinates are little-endian base three.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using Key=std::array<unsigned long long,2>;
using List=std::vector<int>;
using Small=std::array<unsigned char,81>;
using Colour=std::array<unsigned short,40>;
unsigned char add[81][81],neg[81],dot[40][81];int depth;
Key encode(const List&v){Key k{};for(int x:v)k[x/64]|=1ull<<(x%64);return k;}
List decode(const Key&k){List s;for(int i=1;i<81;i++)if(k[i/64]>>(i%64)&1)s.push_back(i);return s;}
void init(){
    for(int a=0;a<81;a++)for(int b=0;b<81;b++){
        int x=a,y=b,z=0;for(int d=1;d<81;d*=3,x/=3,y/=3)z+=d*((x+y)%3);
        add[a][b]=z;if(!z)neg[a]=b;
    }
    int h=0;for(int a=1;a<81;a++)if(a<neg[a]){for(int b=0;b<81;b++){int x=a,y=b,z=0;
        for(int i=0;i<4;i++,x/=3,y/=3)z+=(x%3)*(y%3);dot[h][b]=z%3;}h++;}
}
struct Canon{
    const List&v;List ranks;Key best{~0ull,~0ull};
    Canon(const List&v):v(v),ranks(v.size()){
        std::vector<Colour> colors(v.size());
        for(int h=0;h<40;h++){
            int hist[3]={1,0,0};for(int x:v)hist[dot[h][x]]++;
            for(unsigned i=0;i<v.size();i++){
                int a=dot[h][v[i]],b=hist[a],c=std::min(hist[1],hist[2]);
                colors[i][h]=(((hist[0]*21+c)*2+(a==0))*21+b);
            }
        }
        for(auto&c:colors)std::sort(c.begin(),c.end());
        auto sorted=colors;std::sort(sorted.begin(),sorted.end());
        for(unsigned i=0;i<v.size();i++)ranks[i]=std::lower_bound(sorted.begin(),sorted.end(),colors[i])-sorted.begin();
    }
    void go(const Small&map,const Small&span,int n){
        if(n==81){
            Key k{};for(int x:v){int w=map[x];k[w/64]|=1ull<<(w%64);}best=std::min(best,k);return;
        }
        int high=-1;for(unsigned i=0;i<v.size();i++)if(map[v[i]]==255)high=std::max(high,ranks[i]);
        for(unsigned j=0;j<v.size();j++)if(ranks[j]==high&&map[v[j]]==255){
            int x=v[j];Small m=map,s=span;for(int i=0;i<n;i++){
                int a=add[span[i]][x],b=add[a][x];s[n+i]=a;s[2*n+i]=b;m[a]=n+i;m[b]=2*n+i;
            }go(m,s,3*n);
        }
    }
    Key get(){Small m,s{};m.fill(255);m[0]=0;go(m,s,1);return best;}
};
int main(int argc,char**argv){
    if(argc!=2)return 2;int last=atoi(argv[1]);init();auto start=std::chrono::steady_clock::now();
    std::set<Key> current{encode({1,3,9,27})};
    for(int t=4;t<=last;t++){
        std::ofstream out("cap-support-"+std::to_string(t)+".dat");for(auto k:current){for(int x:decode(k))out<<x<<' ';out<<'\n';}out.close();
        printf("size %d orbits %zu seconds %.3f\n",t,current.size(),std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());fflush(stdout);
        if(t==last||current.empty())break;
        std::set<Key> next;
        for(auto k:current){List v=decode(k);bool bad[81]={true};for(int x:v){bad[x]=bad[neg[x]]=true;for(int y:v)if(y!=x)bad[neg[add[x][y]]]=true;}
            for(int y=1;y<81;y++)if(!bad[y]){v.push_back(y);Canon w(v);next.insert(w.get());v.pop_back();}
        }current.swap(next);
    }
}
