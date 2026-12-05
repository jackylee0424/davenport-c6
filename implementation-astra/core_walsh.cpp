// Independently recheck each concrete 18-term contraction selected by
// the closure audit, using Fourier row-space search on its 17-term
// deletion. The full binary/ternary sum of an atom fixes the last entry.
#define main xorwalsh_main_unused
#include "xorwalsh.cpp"
#undef main
int main(int argc,char**argv){
    if(argc!=4)return 2;int part=atoi(argv[1]),parts=atoi(argv[2]);long long budget=atoll(argv[3]);init();
    std::ifstream in("cover-core18.bin",std::ios::binary);if(!in)return 2;std::ofstream exceptions("cover-walsh-"+std::to_string(part)+".dat");
    std::array<uint8_t,18> v;int id=0;long long count=0,pos=0,cut=0,nodes=0,work=0;auto start=Clock::now();double next=60;
    auto stats=[&](){printf("part %d of %d tested %lld exact_negatives %lld positive %lld cutoff %lld nodes %lld operations %lld seconds %.3f\n",part,parts,count,count-pos-cut,pos,cut,nodes,work,std::chrono::duration<double>(Clock::now()-start).count());fflush(stdout);exceptions.flush();};
    while(in.read((char*)v.data(),18)){int idx=id++;if(idx%parts!=part)continue;int s=0;for(int x:v)s=add3[s][x];if(s)std::abort();
        Search g(3,I(v.begin(),v.end()-1),budget);bool ok=g.run();count++;pos+=ok;cut+=g.cut;nodes+=g.nodes;work+=g.work;
        if(ok||g.cut){exceptions<<idx<<' '<<ok;for(int z:v)exceptions<<' '<<z;exceptions<<'\n';exceptions.flush();}
        if(ok)printf("FOUND lower countercheck index %d\n",idx);
        if((count&31)==0&&std::chrono::duration<double>(Clock::now()-start).count()>=next){stats();next+=60;}}
    stats();
}
