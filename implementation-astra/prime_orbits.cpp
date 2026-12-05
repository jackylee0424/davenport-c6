// Canonicalize one-binary-axis mixed stocks under GL_r(F3); the binary
// coordinate is fixed. At each step, any unseen basis image is a new unit.
#include <algorithm>
#include <array>
#include <cstdio>
#include <iostream>
#include <set>
#include <vector>
using Row=std::vector<int>;
struct Orbits{
    int q,b,t=1;std::vector<Row> sum;std::set<Row> reps;
    Orbits(int q,int p):q(q),b(1<<p){
        for(int j=0;j<q;j++)t*=3;
        sum.assign(t,Row(t));
        for(int i=0;i<t;i++)for(int j=0;j<t;j++){
            int x=i,y=j,z=0;for(int k=1;k<t;k*=3,x/=3,y/=3)z+=k*((x+y)%3);sum[i][j]=z;
        }
    }
    using Counts=std::array<int,64>;
    Row best,stock;std::vector<Counts> priority;
    void canon(const Row& table,const Row&span){
        int n=span.size();Counts high{};Row choices;
        for(int v=1;v<t;v++)if(table[v]<0 && priority[v]!=Counts{}){
            if(priority[v]>high){high=priority[v];choices.clear();}
            if(priority[v]==high)choices.push_back(v);
        }
        if(choices.empty()){
            Row key;for(int x:stock)key.push_back(b*table[x/b]+x%b);
            std::sort(key.begin(),key.end());if(best.empty()||key<best)best=key;
            return;
        }
        for(int v:choices){
            auto dst=table,elems=span;elems.resize(3*n);
            for(int i=0;i<n;i++){
                int w=sum[span[i]][v],u=sum[w][v];
                elems[i+n]=w;dst[w]=i+n;elems[i+2*n]=u;dst[u]=i+2*n;
            }
            canon(dst,elems);
        }
    }
    bool accept(Row v){
        stock=v;priority.assign(t,Counts{});best.clear();
        for(int x:v)priority[x/b][x%b]++;
        Row table(t,-1);table[0]=0;canon(table,{0});
        return reps.insert(best).second;
    }
};
int main(int argc,char**argv){
    if(argc!=2&&argc!=3)return 2;
    Orbits g(atoi(argv[1]),argc==3?atoi(argv[2]):1);int p,q,L;long long input=0;
    while(std::cin>>p>>q>>L){
        if((1<<p)!=g.b||q!=g.q)return 2;
        Row v(L);for(int &x:v){int b,t;std::cin>>b>>t;x=g.b*t+b;}
        input++;if(!g.accept(v))continue;
        std::cout<<p<<" "<<q<<" "<<L;for(int x:g.best)std::cout<<" "<<x%g.b<<" "<<x/g.b;
        std::cout<<std::endl;
    }
    fprintf(stderr,"input %lld orbit_representatives %zu\n",input,g.reps.size());
}
