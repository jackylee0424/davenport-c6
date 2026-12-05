#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
namespace caphash {
using W=uint64_t;
int add3[81][81],neg3[81],dot3[81][40];
using Hist=std::array<unsigned short,40>;
std::array<Hist,81> weights;W salts[512];
void init(){
    for(int a=0;a<81;a++)for(int b=0;b<81;b++){int x=a,y=b,s=0;
        for(int h=1;h<81;h*=3,x/=3,y/=3)s+=h*((x+y)%3);add3[a][b]=s;if(!s)neg3[a]=b;}
    int f=0;for(int j=1;j<81;j++)if(j<neg3[j]){
        for(int k=0;k<81;k++){int x=k,y=j,s=0;for(int i=0;i<4;i++,x/=3,y/=3)s+=(x%3)*(y%3);
            dot3[k][f]=s%3;weights[k][f]=s%3==0?32:s%3==1?1:0;}f++;}
    W seed=0xa429b5ac85701ull;for(W&x:salts){seed^=seed<<13;seed^=seed>>7;seed^=seed<<17;x=seed;}
}
void append(Hist&h,const Hist&x){for(int i=0;i<40;i++)h[i]+=x[i];}
W fingerprint(const Hist&h,const Hist&part,int L,int doubles){
    W sum=salts[480+doubles];for(int j=0;j<40;j++){
        unsigned v=h[j]-part[j],a=v>>5,b=v&31;sum+=salts[16*a+std::min(b,unsigned(L)-a-b)];}
    return sum;
}
}
