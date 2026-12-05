// C2^p x C3^4. Enumerate a fixed binary multiplicity distribution and
// normalize ternary pivots only. An optional finite-family exclusion
// rules out ternary-zero singles, pairs and triples in the sequence.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <random>
#include <numeric>
#include <vector>
#include <unordered_set>
#include "caphash.hpp"
using U=unsigned __int128;using Row=std::vector<int>;using Clock=std::chrono::steady_clock;
struct Sweep{
    static constexpr int d[4]={1,3,9,27};
    static constexpr U full=(U(1)<<81)-1;
    int b,L,shorts,seconds,want=0,nodecap=0,seed=0;long long visits=0,caps=0;bool stop=false;
    U mask[4][3]{};int neg[81]{};
    Row bin,terms,suffix,runleft,remainpairs;std::vector<Row> shapes,sym;std::ofstream out;long long nodes=0,leaves=0,profiles=0;Clock::time_point start=Clock::now();
    bool spectra=false;
    std::unordered_set<uint64_t> emitted;
    struct Cached{U used=0,doubled=0;};
    std::vector<Cached> cache;
    void save_projection(U used,U doubled){
        uint64_t support_hash=uint64_t(used)^(uint64_t(used>>64)*0xbeb978e3f65d24adull);
        uint64_t double_hash=uint64_t(doubled)^(uint64_t(doubled>>64)*0x85ebca77c2b2ae63ull);
        uint64_t key=(support_hash*0x9e3779b97f4a7c15ull)^(double_hash*0xbf58476d1ce4e5b9ull);
        auto&slot=cache[(key^(key>>26)^(key>>45))&(cache.size()-1)];
        if(slot.used==used&&slot.doubled==doubled)return;
        slot={used,doubled};
        caphash::Hist h{},zero{};int counts[81]={},dups=0;
        for(int v:terms){int x=v/b;dups+=++counts[x]==2;caphash::append(h,caphash::weights[x]);}
        uint64_t sig=caphash::fingerprint(h,zero,L,dups);
        if(emitted.insert(sig).second)out<<sig<<'\n';
    }
    Sweep(int p,int L,int shorts,int seconds,const char*path):b(1<<p),L(L),shorts(shorts),seconds(seconds),terms(L),out(path){
        spectra=std::string(path).find(".sig")!=std::string::npos;
        if(spectra){caphash::init();cache.resize(1<<20);}
        for(int j=0;j<4;j++)for(int t=0;t<81;t++){
            int z=t/d[j]%3;mask[j][z]|=U(1)<<t;neg[t]+=((3-z)%3)*d[j];
        }
    }
    U shift(U bits,int t)const{
        for(int j=0;t;j++,t/=3){
            int h=d[j],v=t%3;
            if(v==1)bits=((bits&~mask[j][2])<<h)|((bits&mask[j][2])>>(2*h));
            if(v==2)bits=((bits&mask[j][0])<<(2*h))|((bits&~mask[j][0])>>h);
        }return bits;
    }
    static int cut(U&x){
        uint64_t lo=x;int i=lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(x>>64));x&=x-1;return i;
    }
    double elapsed()const{return std::chrono::duration<double>(Clock::now()-start).count();}
    void grow(int at,int span,int lo,const U*state,U used,U pairs,int doubled,U triples=0,U duplicates=0){
        if(stop||(nodecap && visits>=nodecap))return;
        visits++;nodes++;
        if(!(nodes&33554431)){
            double time=elapsed();
            printf("progress profiles %lld nodes %lld leaves %lld seconds %.2f\n",profiles,nodes,leaves,time);
            fflush(stdout);out.flush();if(time>=seconds){stop=true;return;}
        }
        int c=bin[at],end=span<81?span+1:81;
        U valid=~state[c]&((U(1)<<end)-1)&~((U(1)<<lo)-1);
        if(shorts)valid&=~(used|pairs|1);
        if(shorts>=2)valid&=~triples;
        while(valid){
            int y=cut(valid),x=neg[y];terms[at]=b*x+c;
            bool repeat=at&&terms[at]==terms[at-1];
            int nd=doubled+repeat;
            if(nd+remainpairs[at]+(!repeat && (runleft[at]&1))<want)continue;
            if(at+1==L){
                leaves++;if(spectra){U bit=U(1)<<x;save_projection(used|bit,duplicates|(used&bit));continue;}out<<(b==4?2:b==8?3:4)<<" 4 "<<L;
                for(int v:terms)out<<' '<<v%b<<' '<<v/b;out<<'\n';continue;
            }
            U next[16];bool closed=false;
            for(int j=0;j<b;j++){
                next[j]=state[j]|shift(state[j^c],x);
                if(next[j]==full&&(suffix[at+1]&(1<<j))){closed=true;break;}
            }
            if(closed)continue;
            grow(at+1,y==span?3*span:span,bin[at+1]==c?y:0,next,
                 shorts?used|(U(1)<<x):0,shorts?pairs|shift(used,x):0,nd,shorts>=2?triples|shift(pairs,x):0,spectra?duplicates|(used&(U(1)<<x)):0);
            if(stop||(nodecap && visits>=nodecap))return;
        }
    }
    void profile(const Row&counts){
        int bundles=counts[0];
        for(int c=1;c<b;c++)bundles+=counts[c]/2;
        if(b==4 && (counts[1]&counts[2]&counts[3]&1))bundles++;
        if(bundles>8)return;
        if(b==8){for(int f=1;f<8;f++){int weight=0;for(int j=1;j<8;j++)if(__builtin_parity(f&j))weight+=counts[j];if(weight<7)return;}}
        Row order;for(int j=0;j<b;j++)if(counts[j])order.push_back(j);
        std::sort(order.begin(),order.end(),[&](int x,int y){return counts[x]>counts[y]||(counts[x]==counts[y]&&x<y);});
        bin.clear();for(int j:order)bin.insert(bin.end(),counts[j],j);
        suffix.assign(L+1,0);for(int j=L-1;j>=0;j--)suffix[j]=suffix[j+1]|(1<<bin[j]);
        runleft.assign(L,0);remainpairs.assign(L,0);
        for(int i=0;i<L;i++){Row rem(b);for(int j=i+1;j<L;j++)rem[bin[j]]++;runleft[i]=rem[bin[i]];for(int x:rem)remainpairs[i]+=x/2;}
        U initial[16]={1};visits=0;
        profiles++;long long old=leaves;grow(0,1,0,initial,0,0,0);if(nodecap && visits>=nodecap)caps++;
        if(!stop){
            printf("profile");for(int c:counts)printf(" %d",c);
            printf(" leaves %lld cumulative_nodes %lld capped %lld seconds %.3f\n",leaves-old,nodes,caps,elapsed());fflush(stdout);out.flush();
        }
    }
    void shapes3(int at,int left,Row&c){
        if(at+1==b){
            c[at]=left;for(auto&perm:sym){Row u(b);for(int j=0;j<b;j++)u[j]=c[perm[j]];if(u>c)return;}
            int m=0,packing=c[0];for(int j=1;j<b;j++){packing+=c[j]/2;if(c[j]&1)m|=1<<j;}
            auto pack=[&](auto&&self,int bits)->int{int out=0;for(int z=bits;z;z=(z-1)&bits){int a=0;for(int j=1;j<8;j++)if(z>>j&1)a^=j;if(!a)out=std::max(out,1+self(self,bits^z));}return out;};
            if(packing+pack(pack,m)<=8)shapes.push_back(c);return;
        }
        for(int j=0;j<=left;j++){c[at]=j;shapes3(at+1,left-j,c);}
    }
    void run(){
        if(b==8){
            for(int a=1;a<8;a++)for(int v=1;v<8;v++)if(v!=a)for(int c=1;c<8;c++)if(c!=a&&c!=v&&c!=(a^v)){Row perm(8);for(int j=0;j<8;j++)perm[j]=(j&1?a:0)^(j&2?v:0)^(j&4?c:0);sym.push_back(perm);}
            Row counts(8);shapes3(0,L,counts);std::mt19937 rng(seed);std::shuffle(shapes.begin(),shapes.end(),rng);
            for(auto&c:shapes){profile(c);if(stop)break;}
            printf("%s profiles %lld nodes %lld leaves %lld capped %lld seconds %.3f\n",stop?"cutoff":"done",profiles,nodes,leaves,caps,elapsed());return;
        }
        // GL_2(F2) permutes all three nonzero labels.
        for(int n=0;n<=L && !stop;n++)for(int h=L-n;h>=0 && !stop;h--)
            for(int j=std::min(h,L-n-h);j>=0 && !stop;j--){
                int k=L-n-h-j;if(k<0||k>j)continue;profile({n,h,j,k});
            }
        printf("%s profiles %lld nodes %lld leaves %lld seconds %.3f\n",stop?"cutoff":"done",profiles,nodes,leaves,elapsed());
    }
};
int main(int argc,char**argv){
    if(argc!=4&&argc!=5&&argc!=7)return 2;
    bool higher=argc==7;Sweep s(higher?3:2,higher?18:argc==5?atoi(argv[4]):15,atoi(argv[1]),atoi(argv[2]),argv[3]);
    if(higher){s.want=atoi(argv[4]);s.nodecap=atoi(argv[5]);s.seed=atoi(argv[6]);}s.run();
}
