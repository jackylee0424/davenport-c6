// Total-zero cap atoms and contraction to the previous binary rank.
// A minimal zero-sum atom is determined by any one deletion, since the
// last column must be the negative of the sum in both prime components.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <memory>
#include <sstream>
#include <string>
#include <unordered_set>
#include <vector>
#include "true17.hpp"
using namespace caphash;using I=std::vector<int>;using Clock=std::chrono::steady_clock;
struct Lin{
    int n=13;std::array<int,17>basis{};
    bool add(int bits,int rhs){int v=bits|(rhs<<n);while(v){int i=__builtin_ctz((unsigned)v);if(i==n)return false;if(!basis[i]){basis[i]=v;return true;}v^=basis[i];}return true;}
    int solve(int free,bool homogeneous)const{int s=free|(int(!homogeneous)<<n);for(int i=n-1;i>=0;i--)if(__builtin_parity((unsigned)(s&basis[i])))s|=1<<i;return s&((1<<n)-1);}
};
struct BinaryTwo{
    int first=0,second=0;long long trials=0;
    bool possible(const I&v){
        int n=v.size()-1;if(n<13||n>15)std::abort();std::vector<uint8_t> tr(1<<n);I zeros;
        for(int z=1;z<(1<<n);z++){int s=tr[z]=add3[tr[z&(z-1)]][v[__builtin_ctz((unsigned)z)]];if(!s)zeros.push_back(z);}
        std::sort(zeros.begin(),zeros.end(),[](int x,int y){return __builtin_popcount((unsigned)x)<__builtin_popcount((unsigned)y);});
        int a=0,b=0;for(int x:zeros){for(int y:zeros)if(!(x&y)){a=x;b=y;break;}if(a)break;}
        Lin fs{n},gs{n};if(a){if(!fs.add(b,0)||!gs.add(a,0))std::abort();
            for(int z:zeros){if(!(z&b)&&!fs.add(z,1))return false;if(!(z&a)&&!gs.add(z,1))return false;}}
        I choices(1,fs.solve(0,false));for(int i=0;i<n;i++)if(!fs.basis[i]){int d=fs.solve(1<<i,true);unsigned old=choices.size();for(unsigned j=0;j<old;j++)choices.push_back(choices[j]^d);}
        for(int f:choices){trials++;Lin e=gs;bool ok=true;for(int z:zeros)if(!__builtin_parity((unsigned)(f&z))&&!e.add(z,1)){ok=false;break;}
            if(ok){first=f;second=e.solve(0,false);for(int z:zeros)if(!__builtin_parity((unsigned)(first&z))&&!__builtin_parity((unsigned)(second&z)))std::abort();return true;}}
        return false;
    }
};
struct Quad{int a,b;Hist h;};
struct Run{
    int L,t,mode,all;bool lower_rank=false;std::unordered_set<W> bank,emitted;
    I cap;Hist base{};std::vector<Quad> fours;
    std::unique_ptr<degree17::Test>degree;std::unique_ptr<polar17::Polar>polar;std::unique_ptr<true17::Factor>factor;BinaryTwo binary;
    std::ofstream out,sig,samples;long long total=0,contract=0,checks=0,degfail=0,pass=0;Clock::time_point start=Clock::now();
    Run(int L,int t,int mode,const char*catalog):L(L),t(t),mode(mode),all((1<<t)-1){
        std::string name=std::string(L==18&&!mode?"atomrelax-":L==18&&mode==2?"atomfactor-":"atomtest-")+std::to_string(L)+"-"+std::to_string(t);
        out.open(name+".bin",std::ios::binary);sig.open(name+".sig");samples.open(name+".dat");
        if(L>=18){std::ifstream in(catalog);W x;while(in>>x)bank.insert(x);if(bank.empty())std::abort();}
        if(L==18){degree=std::make_unique<degree17::Test>();polar=std::make_unique<polar17::Polar>(*degree);factor=std::make_unique<true17::Factor>(*degree);}
    }
    void setup(){
        base={};fours.clear();for(int x:cap)append(base,weights[x]);if(L<=16)return;
        for(int i=0;i<t;i++)for(int j=i;j<t;j++)for(int k=std::max(i+1,j);k<t;k++)for(int l=std::max(j+1,k);l<t;l++)
            if(add3[cap[i]][cap[j]]==neg3[add3[cap[k]][cap[l]]]){
                int x=1<<i,y=1<<j,z=1<<k,w=1<<l;Hist h{};
                for(int v:{i,j,k,l})append(h,weights[cap[v]]);fours.push_back({x|y|z|w,(x&y)|(y&z)|(z&w),h});}
    }
    bool test(int m){
        total++;Hist h=base,zero{};I seq=cap;int d=__builtin_popcount((unsigned)m);for(int u=m;u;u&=u-1){int x=cap[__builtin_ctz((unsigned)u)];seq.push_back(x);append(h,weights[x]);}
        int total_sum=0;for(int y:seq)total_sum=add3[total_sum][y];if(total_sum||int(seq.size())!=L)std::abort();
        for(auto&f:fours)if(!(f.b&~m)){
            checks++;if(bank.count(fingerprint(h,f.h,L-4,__builtin_popcount((unsigned)(m&~f.a)))))continue;
            // The 14-point catalogue was generated from rank-four supports.
            // Admit every lower-dimensional complement conservatively.
            bool lower=false;if(L<=19)for(int i=0;i<40;i++)if(((h[i]-f.h[i])>>5)==L-4){lower=true;break;}
            if(!lower){contract++;return false;}
        }
        bool proved=false;I labels;
        if(L<=16){
            if(!binary.possible(seq)){degfail++;return false;}proved=true;for(int j=0;j<L-1;j++)labels.push_back((binary.first>>j&1)+2*(binary.second>>j&1));
        }
        if(L==18){
            std::array<uint8_t,17> v;
            if(mode==2){int freq[81]{};for(int i=0;i<17;i++)freq[seq[i]]++;
                std::sort(seq.begin(),seq.begin()+17,[&](int a,int b){return freq[a]!=freq[b]?freq[a]>freq[b]:a<b;});}
            std::copy_n(seq.begin(),17,v.begin());
            if(!degree->possible(v)){degfail++;return false;}
            if(mode==1){auto n=polar->actual;if(!polar->possible(1500))return false;
                if(polar->actual>n){proved=true;labels.assign(polar->lastlabels.begin(),polar->lastlabels.end());}}
            if(mode==2){if(!factor->possible(v))return false;if(!factor->capped){proved=true;labels.assign(factor->labels.begin(),factor->labels.end());}}
        }
        if(proved&&pass<32){samples<<(L<=16?2:3)<<" 4 "<<(L-1);for(int i=0;i<L-1;i++)samples<<' '<<labels[i]<<' '<<seq[i];samples<<'\n';}
        pass++;W w=fingerprint(h,zero,L,d);if(emitted.insert(w).second)sig<<w<<'\n';return true;
    }
    void stats(){printf("length %d size %d total %lld failed_contract %lld lookups %lld failed_degree_or_binary %lld retained %lld signatures %zu f_trials %lld seconds %.3f\n",L,t,total,contract,checks,degfail,pass,emitted.size(),binary.trials,std::chrono::duration<double>(Clock::now()-start).count());fflush(stdout);out.flush();sig.flush();}
};
int main(int argc,char**argv){
    if(argc!=5&&argc!=6)return 2;init();int L=atoi(argv[1]),t=atoi(argv[2]);Run r(L,t,atoi(argv[3]),argv[4]);std::string tag=std::to_string(L)+"-"+std::to_string(t);
    std::ifstream in(argc==6?std::string(argv[5]):"atomcap-"+tag+".bin",std::ios::binary),caps("cap-support-"+std::to_string(t)+".dat");if(!in||!caps)return 2;
    int previous=-1;double next=60;uint32_t rec[2];std::string line;
    while(in.read((char*)rec,sizeof(rec))){if((int)rec[0]!=previous){while(previous<(int)rec[0]){if(!getline(caps,line))std::abort();previous++;}
        std::istringstream s(line);int x;r.cap.clear();while(s>>x)r.cap.push_back(x);r.setup();}
        if(r.test(rec[1]))r.out.write((char*)rec,sizeof(rec));if(!(r.total&127)&&std::chrono::duration<double>(Clock::now()-r.start).count()>next){r.stats();next+=60;}}
    r.stats();if(r.factor&&r.mode==2)printf("factor cases %lld exact_positive %lld excluded %lld cutoff %lld nodes %lld\n",r.factor->tested,r.factor->positive,r.factor->excluded,r.factor->unknown,r.factor->work);if(r.polar&&r.mode==1)printf("polar cases %lld no_packing %lld nodes %lld verified_positive %lld impossible %lld cutoff %lld dimensions %lld\n",r.polar->cases,r.polar->nopack,r.polar->nodes,r.polar->actual,r.polar->failed,r.polar->cut,r.polar->dims);
    return 0;
}
