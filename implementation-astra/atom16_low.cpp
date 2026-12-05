// In dimension three the only length-16 pointed-cap possibility has
// eight distinct nonzero points, all doubled. Fix a ternary basis and
// grow every cap containing it directly, without a GL quotient.
#define main atom_main_unused
#include "atomsieve.cpp"
#undef main
int main(){init();I v{1,3,9};long long caps=0,total=0,yes=0;BinaryTwo solve;
    auto go=[&](auto&&self,int low)->void{if(v.size()==8){caps++;int sum=0;I s=v;for(int x:v){sum=add3[sum][x];s.push_back(x);}
            if(!sum){total++;yes+=solve.possible(s);}return;}
        for(int x=low;x<27;x++){if(x==1||x==3||x==9)continue;bool ok=true;
            for(int y:v){if(x==neg3[y])ok=false;for(int z:v)if(y!=z&&x==neg3[add3[y][z]])ok=false;}
            if(ok){v.push_back(x);self(self,x+1);v.pop_back();}}
    };go(go,1);printf("basis_caps %lld total_zero_atoms %lld genuine_atoms %lld\n",caps,total,yes);}
