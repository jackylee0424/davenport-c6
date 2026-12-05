// Search binary row spaces using exact Walsh coefficients, independent
// of the cap, contraction and polynomial methods. At dimension two the
// remaining three terms are v,w,v xor w, permitting an exact short-list
// search. The distinct-character bound and smallest representative
// ordering are necessary conditions only.
#include "caphash.hpp"
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>
using namespace caphash;using I=std::vector<int>;using Clock=std::chrono::steady_clock;
static constexpr int invalid=100000000;
struct Search{
    int p,L,goal;long long work=0,limit,pairs=0,nodes=0;bool cut=false;I seq,solution;
    Search(int p,I seq,long long limit):p(p),L(seq.size()),goal(1<<p),limit(limit),seq(seq){}
    static bool before(int a,int b,const I&F){return F[a]!=F[b]?F[a]<F[b]:a<b;}
    bool search(const I&F,int depth,const I&axes,I rows){
        int n=F.size(),need=(1<<depth)-1,threshold=goal-F[0];nodes++;
        if(work>limit){cut=true;return false;}
        I small(need,invalid),choices;for(int i=1;i<n;i++)if(F[i]!=invalid){
            if((long long)F[i]*need<=threshold)choices.push_back(i);if(F[i]<small.back()){
                int k=need-1;while(k&&F[i]<small[k-1]){small[k]=small[k-1];k--;}small[k]=F[i];}}
        work+=n;if(std::accumulate(small.begin(),small.end(),0ll)>threshold)return false;
        std::sort(choices.begin(),choices.end(),[&](int a,int b){return before(a,b,F);});
        auto unpack=[&](int w){int z=0;for(int v=w;v;v&=v-1)z|=1<<axes[__builtin_ctz((unsigned)v)];return z;};
        if(depth==1){if(choices.empty())return false;rows.push_back(unpack(choices[0]));solution=rows;return true;}
        if(depth==2){
            I second;int minval=choices.empty()?0:F[choices[0]];
            for(int i=1;i<n;i++)if(F[i]!=invalid&&2ll*F[i]<=threshold-minval)second.push_back(i);
            std::sort(second.begin(),second.end(),[&](int a,int b){return before(a,b,F);});
            for(int u:choices){for(int v:second){
                if(2ll*F[v]>threshold-F[u])break;if(!before(u,v,F))continue;
                int w=u^v;if(F[w]==invalid||!before(v,w,F))continue;pairs++;if(++work>limit){cut=true;return false;}
                if(F[u]+F[v]+F[w]<=threshold){rows.push_back(unpack(u));rows.push_back(unpack(v));solution=rows;return true;}
            }}return false;
        }
        for(int u:choices){
            if(work>limit){cut=true;return false;}int pivot=__builtin_ctz((unsigned)u),low=(1<<pivot)-1;I next(n/2,invalid),sub=axes;sub.erase(sub.begin()+pivot);
            next[0]=F[0]+F[u];for(int j=1;j<n/2;j++){
                int a=(j&low)|((j&~low)<<1),b=a^u;
                if(F[a]!=invalid&&F[b]!=invalid&&before(u,a,F)&&before(u,b,F))next[j]=F[a]+F[b];}
            work+=n/2;rows.push_back(unpack(u));if(search(next,depth-1,sub,rows))return true;rows.pop_back();if(cut)return false;
        }return false;
    }
    bool run(){
        int n=1<<L;I F(n);std::vector<uint8_t>tr(n);F[0]=1;for(int j=0;j<L;j++)for(int i=0;i<(1<<j);i++){
            int z=(1<<j)+i;tr[z]=add3[seq[j]][tr[i]];F[z]=!tr[z];}
        for(int d=1;d<n;d*=2)for(int i=0;i<n;i+=2*d)for(int j=i;j<i+d;j++){int a=F[j],b=F[j+d];F[j]=a+b;F[j+d]=a-b;}
        I axes(L);std::iota(axes.begin(),axes.end(),0);bool answer=search(F,p,axes,{});
        if(answer){for(int i=1;i<n;i++)if(!tr[i]){bool ok=false;for(int w:solution)if(__builtin_parity((unsigned)(w&i)))ok=true;if(!ok)std::abort();}}
        return answer;
    }
};
int main(int argc,char**argv){
    if(argc!=4)return 2;init();int p=atoi(argv[1]);long long limit=atoll(argv[2]);std::ifstream in(argv[3]);if(!in)return 2;std::string l;auto start=Clock::now();long long n=0,cut=0,yes=0;
    while(getline(in,l)){std::istringstream s(l);int x;I v;while(s>>x)v.push_back(x);Search g(p,v,limit);bool ok=g.run();yes+=ok;cut+=g.cut;n++;
        printf("template %lld positive %d capped %d nodes %lld sums %lld triples %lld",n,ok,g.cut,g.nodes,g.work,g.pairs);if(ok){printf(" binary_rows");for(int w:g.solution)printf(" %d",w);}printf(" seconds %.3f\n",std::chrono::duration<double>(Clock::now()-start).count());fflush(stdout);}
    printf("done %lld positive %lld capped %lld seconds %.3f\n",n,yes,cut,std::chrono::duration<double>(Clock::now()-start).count());
    return 0;
}
