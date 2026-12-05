#pragma once
#include "degree17.hpp"
#include <algorithm>
#include <array>
#include <fstream>
#include <functional>
#include <vector>
namespace polar17{
using namespace degree17;static constexpr W one=W(1)<<62;
using Labels=std::array<int,17>;using Clause=std::array<W,3>;
struct Linear{
    std::array<W,52> piv{};
    W reduce(W v)const{W todo=v&~one;while(todo){int j=__builtin_ctzll(todo);if(piv[j])v^=piv[j];todo=(v&~one)&(~W(0)<<(j+1));}return v;}
    bool add(W v){v=reduce(v);if(v==one)return false;if(v)piv[__builtin_ctzll(v)]=v;return true;}
    W solution()const{W w=one;for(int j=51;j>=0;j--)if(__builtin_parityll(piv[j]&w))w|=W(1)<<j;return w;}
};
struct Solver{
    std::vector<Clause> clauses;int limit=3000,nodes=0;bool cutoff=false;W assignment=0;
    bool dfs(Linear sys){
        if(++nodes>limit){cutoff=true;return true;}
        int best=4;Clause first{};bool changed;
        do{changed=false;best=4;
            for(auto&c:clauses){
                Clause f{};int n=0;bool satisfied=false;
                for(W v:c){
                    v=sys.reduce(v);
                    for(int i=0;i<n;i++){W k=f[i]&-f[i];if(v&k)v^=f[i];}
                    if(v==one){satisfied=true;break;}if(!v)continue;
                    W lead=v&-v;int i=n;while(i&&((f[i-1]&-f[i-1])>lead)){f[i]=f[i-1];i--;}f[i]=v;n++;
                }
                if(satisfied)continue;if(!n)return false;
                if(n==1){if(!sys.add(f[0]^one))return false;changed=true;continue;}
                if(n<best){best=n;first=f;}
            }
        }while(changed);
        if(best==4){assignment=sys.solution();return true;}
        for(int i=0;i<best;i++){Linear next=sys;if(next.add(first[i]^one)&&dfs(next))return true;
            if(!sys.add(first[i]))break;}
        return false;
    }
};
struct Polar{
    Test&d;std::array<std::array<uint8_t,16>,(D+3)/4> reduce{};
    long long cases=0,nopack=0,nodes=0,cut=0,actual=0,failed=0,dims=0;int lastdim=-1;Labels lastlabels{};
    explicit Polar(Test&d):d(d){}
    void prepare(){
        for(unsigned i=0;i<reduce.size();i++){unsigned piv=0,m=d.active[i];while(m){
            int z=__builtin_ctz(m);m&=m-1;if(z)piv|=z&-z;}
            for(int z=0;z<16;z++)if(d.active[i]>>z&1)for(int a=0;a<16;a++)if(!((a^z)&piv))reduce[i][a]=z;
        }
    }
    void remainder(Row&r)const{
        for(int w=0;w<14;w++)for(int j=0;j<64&&64*w+j<D;j+=4){
            int k=16*w+j/4,z=reduce[k][(r[w]>>j)&15];if(!z)continue;auto&v=d.table[k][z];
            for(int h=w;h<14;h++)r[h]^=v[h];
        }
    }
    bool triple(std::array<int,3>&out)const{
        for(int a=4;a<=9;a++)for(int x:d.zeros[a])
            for(int b=a;a+b+4<=17&&b<=9;b++)for(int y:d.zeros[b])if(!(x&y))
                for(int c=b;a+b+c<=17;c++)for(int z:d.zeros[c])if(!(z&(x|y))){out={x,y,z};return true;}
        return false;
    }
    bool possible(int budget=3000){
        cases++;lastdim=-1;std::array<int,3> pack{};if(!triple(pack)){nopack++;return true;}
        prepare();std::array<std::array<W,17>,3> rows{};std::array<Row,D> basis{};std::array<W,D> symbols{};int dim=0;
        for(int h=0;h<3;h++)for(int j=0;j<17;j++){
            Row f{};unsigned a=pack[(h+1)%3]&~(1<<j),b=pack[(h+2)%3]&~(1<<j);
            for(unsigned x=a;x;x&=x-1)for(unsigned y=b;y;y&=y-1){int k=d.id[(x&-x)|(y&-y)|(1<<j)];f[k/64]^=W(1)<<(k%64);}
            remainder(f);W constant=f[(D-1)/64]>>((D-1)%64)&1?one:0;
            f[(D-1)/64]&=~(W(1)<<((D-1)%64));W value=0;bool newp=false;
            for(int w=0;w<14&&!newp;w++)while(f[w]){int k=64*w+__builtin_ctzll(f[w]);
                if(!symbols[k]){W bit=W(1)<<dim++;symbols[k]=value^bit;basis[k]=f;value=bit;newp=true;break;}
                value^=symbols[k];for(int z=w;z<14;z++)f[z]^=basis[k][z];
            }rows[h][j]=constant^value;
        }
        lastdim=dim;dims+=dim;Solver s;s.limit=budget;Linear sys;
        auto eval=[&](int h,int z){W w=0;for(int u=z;u;u&=u-1)w^=rows[h][__builtin_ctz((unsigned)u)];return w;};
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(!sys.add(eval(i,pack[j])^(i==j?one:0))){failed++;return false;}
        for(const auto&bank:d.zeros)for(int v:bank)s.clauses.push_back({eval(0,v),eval(1,v),eval(2,v)});
        bool ok=s.dfs(sys);nodes+=s.nodes;if(!ok){failed++;return false;}
        if(s.cutoff){cut++;return true;}
        actual++;for(int i=0;i<17;i++){lastlabels[i]=0;for(int h=0;h<3;h++)lastlabels[i]|=__builtin_parityll(s.assignment&rows[h][i])<<h;}
        for(const auto&bank:d.zeros)for(int v:bank){int b=0;for(int u=v;u;u&=u-1)b^=lastlabels[__builtin_ctz((unsigned)u)];if(!b)std::abort();}
        return true;
    }
};
}
