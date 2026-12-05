// Fast replay of concrete 17- and 18-term exclusions. Degree-three
// inconsistency suffices. Otherwise use an exact binary completion method.
#include "true17.hpp"
#define main walsh_entry_unused
#include "xorwalsh.cpp"
#undef main
#include <memory>
struct Degree18{
    static constexpr int n=18,D=1+n+n*(n-1)/2+n*(n-1)*(n-2)/6,words=(D+63)/64;
    using Row=std::array<uint64_t,words>;
    std::vector<Row> table;std::array<std::array<Row,16>,(D+3)/4> pivot{};std::array<unsigned,(D+3)/4> have{};
    std::vector<int> bins[81];int lo[512]{},hi[512]{};std::vector<int> size[n+1];
    Degree18():table(1<<n){
        int k=0;for(int s=1;s<(1<<n);s++)if(__builtin_popcount((unsigned)s)<=3){int rem=((1<<n)-1)^s;
            for(int x=rem;;x=(x-1)&rem){table[x|s][k/64]|=uint64_t(1)<<(k%64);if(!x)break;}k++;}
        if(k!=D-1)std::abort();for(auto&r:table)r[k/64]|=uint64_t(1)<<(k%64);}
    bool add(const Row&eq){
        Row r=eq;for(int w=0;w<words;w++)while(r[w]){
            int j=__builtin_ctzll(r[w])&~3,k=16*w+j/4,z=(r[w]>>j)&15;auto&v=pivot[k];unsigned m=have[k];
            if(!(m>>z&1)){v[z]=r;unsigned next=m|(1<<z);
                for(unsigned u=m&~1u;u;u&=u-1){int x=__builtin_ctz(u);for(int t=w;t<words;t++)v[x^z][t]=v[x][t]^r[t];next|=1<<(x^z);}
                have[k]=next;return k!=(D-1)/4||!(next>>(1<<((D-1)%4))&1);}
            for(int t=w;t<words;t++)r[t]^=v[z][t];
        }return true;
    }
    bool possible(const I&v){
        for(auto&b:bins)b.clear();for(auto&s:size)s.clear();bins[0].push_back(0);
        for(int m=1;m<512;m++){int j=__builtin_ctz((unsigned)m);lo[m]=caphash::add3[lo[m&(m-1)]][v[j]];hi[m]=caphash::add3[hi[m&(m-1)]][v[j+9]];bins[hi[m]].push_back(m);}
        for(int m=0;m<512;m++)for(int b:bins[caphash::neg3[lo[m]]])if(m||b){int z=m+(b<<9);size[__builtin_popcount((unsigned)z)].push_back(z);}
        have.fill(1);for(auto&s:size)for(int z:s)if(!add(table[z]))return false;return true;
    }
};
int main(int argc,char**v){
    if(argc!=5)return 2;caphash::init();int n=atoi(v[1]);std::string file=v[2];int limit=atoi(v[3]);std::ofstream out(v[4]);std::ifstream in(file,std::ios::binary);if(!in)return 2;
    std::unique_ptr<degree17::Test> d17;std::unique_ptr<true17::Factor> factor;std::unique_ptr<Degree18>d18;
    if(n==17){d17=std::make_unique<degree17::Test>();factor=std::make_unique<true17::Factor>(*d17);}
    else if(n==18)d18=std::make_unique<Degree18>();else return 2;
    long long total=0,poly=0,actual=0,fallback=0,pos=0;auto start=Clock::now();double next=30;
    auto stats=[&](){printf("length %d tested %lld degree_or_packing %lld factor_negatives %lld walsh_calls %lld positive %lld seconds %.3f\n",n,total,poly,actual,fallback,pos,std::chrono::duration<double>(Clock::now()-start).count());fflush(stdout);};
    auto one=[&](I s){
        if(int(s.size())!=n)std::abort();total++;bool use=false,ok=false;
        if(n==17){std::array<int,81> counts{};for(int x:s)counts[x]++;
            std::sort(s.begin(),s.end(),[&](int a,int b){return counts[a]!=counts[b]?counts[a]>counts[b]:a<b;});
            std::array<uint8_t,17> seq;std::copy(s.begin(),s.end(),seq.begin());
            if(!d17->possible(seq))poly++;else if(!factor->possible(seq,30000))actual++;else if(factor->capped)use=true;else ok=true;
        }else if(!d18->possible(s))poly++;else use=true;
        if(use){fallback++;Search x(3,s,INT64_MAX);ok=x.run();if(x.cut)std::abort();}
        if(ok){pos++;out<<total;for(int a:s)out<<' '<<a;out<<'\n';}
        if(!(total%128)&&std::chrono::duration<double>(Clock::now()-start).count()>next){stats();next+=30;}
        return limit&&total>=limit;
    };
    if(file.size()>=4&&file.substr(file.size()-4)==".bin"){std::array<uint8_t,18>a;if(n!=17)return 2;
        while(in.read((char*)a.data(),18)){int sum=0;for(int x:a)sum=caphash::add3[sum][x];if(sum)std::abort();if(one(I(a.begin(),a.end()-1)))break;}}
    else{std::string l;while(getline(in,l)){std::istringstream f(l);I s;int x;while(f>>x)s.push_back(x);if(one(std::move(s)))break;}}
    stats();
}
