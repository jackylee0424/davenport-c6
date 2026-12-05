// Degree bound over F2. The indicator of the simultaneous kernel of p
// binary linear forms is a Boolean polynomial of degree at most p and
// constant one. Its restriction to nonempty ternary-zero selections would
// have to vanish. Gaussian elimination gives a dual parity obstruction.
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <numeric>
#include <random>
#include <vector>
using W=uint64_t;using Row=std::vector<int>;using Clock=std::chrono::steady_clock;
struct Test{
    int p,q,L,n,t=1,D,words;std::vector<Row> add;Row neg,mono,id,cols;std::mt19937 rng;
    Test(int p,int q,int L,int seed):p(p),q(q),L(L),n(1<<L),id(n,-1),rng(seed){
        for(int x=1;x<n;x++)if(__builtin_popcount((unsigned)x)<=p){id[x]=mono.size();mono.push_back(x);}
        id[0]=mono.size();mono.push_back(0);D=mono.size();words=(D+63)/64;
        for(int i=0;i<q;i++)t*=3;add.assign(t,Row(t));neg.resize(t);
        for(int i=0;i<t;i++)for(int j=0;j<t;j++){int x=i,y=j,z=0;for(int k=1;k<t;k*=3,x/=3,y/=3)z+=k*((x+y)%3);add[i][j]=z;if(!z)neg[i]=j;}
    }
    void sample(){
        Row points(t-1),marks(t),base{0};std::iota(points.begin(),points.end(),1);std::shuffle(points.begin(),points.end(),rng);
        int low=(L+1)/2,target=low+rng()%(L-low+1);
        for(int v:points)if(!marks[v]){
            for(int u:base)marks[neg[add[u][v]]]=1;
            base.push_back(v);if(int(base.size())==target+1)break;
        }
        base.erase(base.begin());if(int(base.size())<low){sample();return;}
        cols=base;std::shuffle(base.begin(),base.end(),rng);
        for(int i=0;int(cols.size())<L;i++)cols.push_back(base[i]);
        std::shuffle(cols.begin(),cols.end(),rng);
    }
    void sub(int bits,int k,int mask,std::vector<W>&v)const{
        if(mask){int j=id[mask];v[j/64]|=W(1)<<(j%64);}
        if(k==p)return;
        while(bits){int low=bits&-bits;bits^=low;sub(bits,k+1,mask|low,v);}
    }
    bool eval(const char*cert,int&rank,int&used){
        std::vector<uint8_t> tr(n);Row zero;
        for(int j=0;j<L;j++)for(int i=0;i<(1<<j);i++){
            int k=(1<<j)+i;tr[k]=add[cols[j]][tr[i]];if(!tr[k])zero.push_back(k);
        }
        // Small selections give sparser equations; equal-size rows are shuffled.
        std::shuffle(zero.begin(),zero.end(),rng);
        std::stable_sort(zero.begin(),zero.end(),[](int a,int b){return __builtin_popcount((unsigned)a)<__builtin_popcount((unsigned)b);});
        std::vector<W> mat(size_t(D)*words),row(words);
        Row origin(D,-1);std::vector<Row> history(cert?D:0);rank=used=0;
        for(int x:zero){
            used++;std::fill(row.begin(),row.end(),0);sub(x,0,0,row);row[(D-1)/64]|=W(1)<<((D-1)%64);
            Row elim;bool done=false;
            for(int w=0;w<words&&!done;w++)while(row[w]){
                int col=64*w+__builtin_ctzll(row[w]);
                if(origin[col]<0){
                    origin[col]=x;rank++;if(cert)history[col]=std::move(elim);
                    std::copy(row.begin()+w,row.end(),mat.begin()+size_t(col)*words+w);
                    if(col==D-1){
                        if(cert){
                            std::vector<char> used(D);used.back()=1;Row list;
                            // Every recorded parent pivot has a smaller column.
                            for(int j=D-1;j>=0;j--)if(used[j]){
                                list.push_back(origin[j]);for(int a:history[j])used[a]^=1;
                            }
                            std::ofstream f(cert);f<<p<<' '<<q<<' '<<L<<'\n';for(int v:cols)f<<v<<' ';f<<'\n';for(int y:list)f<<y<<' ';f<<'\n';
                        }
                        return true;
                    }
                    done=true;break;
                }
                if(cert)elim.push_back(col);auto *base=&mat[size_t(col)*words];
                for(int j=w;j<words;j++)row[j]^=base[j];
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    if(argc!=8)return 2;int p=atoi(argv[1]),q=atoi(argv[2]),L=atoi(argv[3]),reps=atoi(argv[4]),secs=atoi(argv[5]);
    Test g(p,q,L,atoi(argv[6]));auto start=Clock::now();int success=0,failed=0;double checkpoint=0;
    for(int i=1;i<=std::max(reps,1);i++){
        if(reps)g.sample();else{int pp,qq,ll;if(scanf("%d%d%d",&pp,&qq,&ll)!=3||qq!=q||ll!=L)return 2;for(int j=0;j<L;j++){int b,t;if(scanf("%d%d",&b,&t)!=2)return 2;g.cols.push_back(t);}}
        int rank,used;bool ok=g.eval(success?nullptr:argv[7],rank,used);if(ok)success++;else failed++;
        if(!ok&&failed<=24){printf("survived degree %d rank %d rows %d ternary",p,rank,used);for(int x:g.cols)printf(" %d",x);puts("");}
        double sec=std::chrono::duration<double>(Clock::now()-start).count();
        if(sec>=checkpoint||sec>=secs||i==std::max(reps,1)){printf("templates %d certified_infeasible %d survived %d latest_rank %d equations %d seconds %.3f\n",i,success,failed,rank,used,sec);fflush(stdout);checkpoint=sec+60;}
        if(sec>=secs)break;
    }
}
