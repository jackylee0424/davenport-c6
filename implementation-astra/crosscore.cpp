// Independent enumeration in C2 x C3^4. Choose the number of even
// elements first. Keep the two sets of reachable ternary residues as
// 81-bit integers. A translation is a product of four digit rotations.
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
using U=unsigned __int128;
struct Counter{
    static constexpr int powers[]={1,3,9,27};
    static constexpr U full=(U(1)<<81)-1;
    U mask[4][3]{};
    int neg[81]{},terms[12]{},evens;
    long long nodes=0,leaves=0;
    std::ofstream out;
    Counter(const char*path):out(path){
        for(int j=0;j<4;j++)for(int t=0;t<81;t++){
            int d=t/powers[j]%3;
            mask[j][d]|=U(1)<<t;
            neg[t]+=((3-d)%3)*powers[j];
        }
    }
    U translate(U bits,int t)const{
        for(int j=0;t;j++,t/=3){
            int h=powers[j],v=t%3;
            if(v==1)bits=((bits&~mask[j][2])<<h)|((bits&mask[j][2])>>(2*h));
            if(v==2)bits=((bits&mask[j][0])<<(2*h))|((bits&~mask[j][0])>>h);
        }return bits;
    }
    static int cut(U&x){
        uint64_t lo=x;
        int i=lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(x>>64));
        x&=x-1;return i;
    }
    void extend(int at,int span,int least,U even,U odd){
        nodes++;
        int b=at>=evens;
        // Here the chosen coordinate is the negative of the actual term.
        // Normalize an unnamed direction in these candidate coordinates.
        int end=span<81?span+1:81;
        U valid=(b?~odd:~even)&((U(1)<<end)-1)&~((U(1)<<least)-1);
        while(valid){
            int y=cut(valid),x=neg[y];
            terms[at]=2*x+b;
            if(at==11){
                leaves++;out<<"1 4 12";for(int v:terms)out<<' '<<v%2<<' '<<v/2;out<<'\n';continue;
            }
            U ne=even|translate(b?odd:even,x);
            U no=odd|translate(b?even:odd,x);
            bool next_odd=at+1>=evens;
            if((next_odd?no:ne)==full)continue;
            extend(at+1,y==span?span*3:span,at+1==evens?0:y,ne,no);
        }
    }
    void run(){
        auto start=std::chrono::steady_clock::now();
        for(evens=0;evens<=5;evens++){
            // Pair the 12-evens odd terms. More than five even terms would
            // yield nine pure ternary bundles and hence a nonempty zero.
            long long prev=leaves;extend(0,1,0,1,0);out.flush();
            printf("evens %d normalized %lld cumulative_nodes %lld wall %.4f\n",evens,leaves-prev,nodes,
                   std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count());fflush(stdout);
        }
    }
};
int main(int argc,char**argv){if(argc!=2)return 2;Counter c(argv[1]);c.run();}
