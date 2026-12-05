#pragma once
// Incremental Gaussian elimination over F2, in four-column panels.
// For each panel cache all linear combinations of its pivot rows. The
// last column is the required constant, so a pure last pivot is a
// contradiction. Inputs are indexed ternary columns in little endian.
#include "caphash.hpp"
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <vector>
namespace degree17{
using W=uint64_t;using Row=std::array<W,14>;static constexpr int L=17,N=1<<L,D=834;
struct Test{
    std::vector<Row> truth;std::array<int,N> id{};std::vector<int> small;std::array<std::array<Row,16>,(D+3)/4> table;
    std::array<unsigned short,(D+3)/4> active{};
    std::array<int,512> bs{};std::array<int,256> as{};
    std::array<std::vector<int>,18> zeros;std::array<std::vector<int>,81> sums;
    long long calls=0,equations=0,packed=0;
    Test():truth(N){
        int col=0;for(int x=1;x<N;x++)if(__builtin_popcount((unsigned)x)<=3){
            small.push_back(x);id[x]=col;int free=N-1-x;for(int y=free;;y=(y-1)&free){truth[x|y][col/64]|=W(1)<<(col%64);if(!y)break;}col++;}
        if(col!=D-1)std::abort();for(auto&r:truth)r[col/64]|=W(1)<<(col%64);
    }
    bool contradiction(int x){
        Row row=truth[x];equations++;
        for(int w=0;w<14;w++){
            while(row[w]){
                int k=__builtin_ctzll(row[w])&~3,panel=w*16+k/4,z=(row[w]>>k)&15;
                unsigned mask=active[panel];auto&bank=table[panel];
                if(!(mask>>z&1)){
                    if(panel==(D-1)/4 && z==(1<<((D-1)%4)))return true;
                    bank[z]=row;unsigned updated=mask|(1<<z);
                    for(unsigned used=mask&~1u;used;used&=used-1){int m=__builtin_ctz(used);auto&dst=bank[m^z];
                        for(int j=w;j<14;j++)dst[j]=bank[m][j]^row[j];updated|=1<<(m^z);}
                    active[panel]=updated;
                    // A combination within the last (partial) panel can also isolate the constant.
                    return panel==(D-1)/4 && (updated>>(1<<((D-1)%4))&1);
                }
                for(int j=w;j<14;j++)row[j]^=bank[z][j];
            }
        }return false;
    }
    bool possible(const std::array<uint8_t,L>&seq){
        calls++;for(auto&r:sums)r.clear();sums[0].push_back(0);
        for(int i=1;i<512;i++){int j=__builtin_ctz((unsigned)i),v=i&(i-1);
            bs[i]=caphash::add3[bs[v]][seq[j+8]];sums[bs[i]].push_back(i);}
        for(int i=1;i<256;i++)as[i]=caphash::add3[as[i&(i-1)]][seq[__builtin_ctz((unsigned)i)]];
        for(auto&r:zeros)r.clear();
        for(int i=0;i<256;i++)for(int j:sums[caphash::neg3[as[i]]])if(i||j){
            int z=i+(j<<8);zeros[__builtin_popcount((unsigned)z)].push_back(z);}
        // A fourth disjoint short zero already gives a certificate.
        const auto&f= zeros[4];for(unsigned i=0;i<f.size();i++)for(unsigned j=0;j<i;j++)if(!(f[i]&f[j])){
            int both=f[i]|f[j];for(unsigned k=0;k<j;k++)if(!(both&f[k])){
                int rem=(N-1)^(both|f[k]);int s=caphash::add3[as[rem&255]][bs[rem>>8]];
                if(s==0){packed++;return false;}
                for(int bits=rem;bits;bits&=bits-1)if(s==seq[__builtin_ctz((unsigned)bits)]){packed++;return false;}
            }}
        active.fill(1);for(auto&level:zeros)for(int x:level)if(contradiction(x))return false;
        return true;
    }
};
}
