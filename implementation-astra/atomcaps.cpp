// A zero-free L-term sequence extends by the negative of its sum to a
// minimal zero-sum (L+1)-term sequence. Enumerate weighted pointed caps
// whose entire ternary sum is zero. caps of dimension <4 are handled
// separately where relevant; lengths 17+ force rank four by small_caps.py.
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
#include "caphash.hpp"
using namespace caphash;
int main(int argc,char**argv){
    if(argc!=3)return 2;init();int L=atoi(argv[1]),t=atoi(argv[2]),d=L-t,all=(1<<t)-1;
    if(d<0||d>t)return 2;std::string tag=std::to_string(L)+"-"+std::to_string(t);
    std::ifstream in("cap-support-"+std::to_string(t)+".dat");std::ofstream out("atomcap-"+tag+".bin",std::ios::binary);
    int id=0;long long seen=0,ok=0;std::vector<unsigned char> partial(1<<t);std::string line;auto start=std::chrono::steady_clock::now();
    while(getline(in,line)){std::istringstream s(line);std::vector<int> pts;int x,k=0;while(s>>x){pts.push_back(x);k=add3[k][x];}
        if((int)pts.size()!=t)return 3;int need=neg3[k];
        // Meet in the middle by cardinality and sum. Each double set
        // appears once and all output pairs are (support id, double mask).
        int a=t/2,b=t-a;std::vector<int> right[11][81];
        for(int m=0;m<(1<<b);m++){if(m)partial[m]=add3[partial[m&(m-1)]][pts[a+__builtin_ctz((unsigned)m)]];
            right[__builtin_popcount((unsigned)m)][partial[m]].push_back(m);}
        for(int m=0;m<(1<<a);m++){if(m)partial[m]=add3[partial[m&(m-1)]][pts[__builtin_ctz((unsigned)m)]];
            int q=d-__builtin_popcount((unsigned)m);if(q<0||q>b)continue;
            for(int v:right[q][add3[need][neg3[partial[m]]]]){uint32_t rec[2]={(uint32_t)id,(uint32_t)(m|(v<<a))};out.write((char*)rec,sizeof(rec));ok++;}}
        id++;
    }
    long long n=1;for(int i=0;i<d;i++)n=n*(t-i)/(i+1);seen=n*id;
    printf("length %d support %d orbits %d weighted %lld total_zero %lld seconds %.3f\n",L,t,id,seen,ok,std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());
}
