#pragma once
#include "polar17.hpp"
#include <array>
#include <functional>
#include <vector>
namespace true17{
using namespace degree17;
struct Factor{
    Test&d;polar17::Polar reducer;std::vector<Row> expr;std::array<Row,D> basis{};
    std::array<std::array<Row,16>,(D+3)/4> combos{};std::array<Row,D> coefficients{};std::array<bool,D> occupied{};std::vector<int> trail;std::array<int,17> labels{};std::array<uint8_t,17> seq;
    int dim=0,words=0,limit=0,nodes=0;bool capped=false;std::function<bool(const std::array<int,17>&)> callback;
    long long tested=0,positive=0,excluded=0,unknown=0,work=0;
    explicit Factor(Test&d):d(d),reducer(d),expr(D-1){}
    void prepare(){
        reducer.prepare();std::array<int,D> remap{};dim=0;
        for(int i=0;i<D-1;i++){int k=i/4,bit=1<<(i%4);bool pivot=false;
            for(int m=1;m<16;m++)if((d.active[k]>>m&1)&&(m&-m)==bit)pivot=true;
            if(!pivot)remap[i]=dim++;}
        remap[D-1]=dim;words=dim/64+1;occupied.fill(false);trail.clear();
        for(int g=(D-1)/4;g>=0;g--){
            auto&tab=combos[g];
            for(int j=3;j>=0;j--){int i=4*g+j;if(i>=D)continue;auto&c=coefficients[i];c={};
                int pattern=reducer.reduce[g][1<<j];
                if(!pattern||i==D-1){int dst=remap[i];c[dst/64]=W(1)<<(dst%64);continue;}
                const auto&r=d.table[g][pattern];
                for(int k=j+1;k<4&&4*g+k<D;k++)if(pattern>>k&1)
                    for(int u=0;u<words;u++)c[u]^=coefficients[4*g+k][u];
                for(int w=(g+1)/16;w<14;w++){
                    W bits=r[w];if(w==g/16){int shift=4*((g+1)%16);if(shift)bits&=~W(0)<<shift;}
                    while(bits){int shift=__builtin_ctzll(bits)&~3;int m=(bits>>shift)&15;
                        const auto&v=combos[16*w+shift/4][m];for(int u=0;u<words;u++)c[u]^=v[u];bits&=~(W(15)<<shift);}
                }
            }
            for(int m=1;m<16;m++){int k=__builtin_ctz((unsigned)m),i=g*4+k;
                if(i>=D)continue;for(int u=0;u<words;u++)tab[m][u]=tab[m&(m-1)][u]^coefficients[i][u];}
        }
        for(int m:d.small){auto&f=expr[d.id[m]];f=coefficients[D-1];
            for(int sub=m;sub;sub=(sub-1)&m)for(int j=0;j<words;j++)f[j]^=coefficients[d.id[sub]][j];}
    }
    bool impose(int m,bool value){
        Row v=expr[d.id[m]];if(value)v[dim/64]^=W(1)<<(dim%64);
        for(int w=0;w<words;w++)while(v[w]){
            int j=64*w+__builtin_ctzll(v[w]);if(j==dim)return false;
            if(!occupied[j]){occupied[j]=true;basis[j]=v;trail.push_back(j);return true;}
            for(int n=w;n<words;n++)v[n]^=basis[j][n];
        }return true;
    }
    bool grow(int i,int span){
        if(i==17)return callback?callback(labels):true;if(++nodes>limit){capped=true;return true;}int bit=1<<i;
        int lo=i&&seq[i]==seq[i-1]?labels[i-1]:0;
        for(int b=lo;b<=std::min(7,span);b++){
            size_t old=trail.size();labels[i]=b;bool ok=impose(bit,b==0);
            for(int j=0;j<i&&ok;j++){
                int mask=bit|(1<<j),z=b^labels[j];ok=impose(mask,z==0);
                for(int k=0;k<j&&ok;k++)ok=impose(mask|(1<<k),z==labels[k]);}
            if(ok&&grow(i+1,span==b?2*span:span))return true;
            while(trail.size()>old){occupied[trail.back()]=false;trail.pop_back();}
        }return false;
    }
    bool enumerate(const std::array<uint8_t,17>&v,int budget,std::function<bool(const std::array<int,17>&)> cb){
        seq=v;limit=budget;nodes=0;capped=false;callback=cb;prepare();bool hit=grow(0,1);callback={};return hit&&!capped;
    }
    bool possible(const std::array<uint8_t,17>&v,int budget=10000){
        tested++;seq=v;limit=budget;nodes=0;capped=false;prepare();bool ok=grow(0,1);work+=nodes;
        if(!ok){excluded++;return false;}if(capped){unknown++;return true;}positive++;
        for(auto&bank:d.zeros)for(int z:bank){int b=0;for(int u=z;u;u&=u-1)b^=labels[__builtin_ctz((unsigned)u)];if(!b)std::abort();}
        return true;
    }
};
}
