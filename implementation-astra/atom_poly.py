"""Write a standalone parity certificate for each residual ternary atom."""
from pathlib import Path
from struct import iter_unpack
from time import monotonic
from subprocess import run,PIPE
from check_poly import verify
import sys
def main():
    stem=sys.argv[1];start=monotonic();n=failed=0
    folder=Path(stem+'-certificates');folder.mkdir(exist_ok=True)
    with Path(stem+'-poly-survivors.dat').open('w') as out:
        for t in range(11,20):
            supports=Path(f'cap-support-{t}.dat').read_text().splitlines()
            for i,m in iter_unpack('<II',Path(f'{stem}-{t}.bin').read_bytes()):
                v=list(map(int,supports[i].split()));seq=v+[z for j,z in enumerate(v) if m>>j&1];assert len(seq)==22
                seq=seq[:-1];line='4 4 21 '+' '.join(f'0 {z}' for z in seq)+'\n'
                path=folder/f'{t}-{i}-{m}.cert'
                ans=run(['./polycover','4','4','21','0','120','18117',str(path)],input=line,text=True,stdout=PIPE,check=True).stdout
                n+=1
                if 'certified_infeasible 1 ' in ans:
                    cert=path.read_text()
                    assert list(map(int,cert.splitlines()[1].split()))==seq and verify(cert)
                else:failed+=1;print(t,i,m,*seq,file=out,flush=True)
                if n%10==0:print('tested',n,'certified',n-failed,'unresolved',failed,'seconds',monotonic()-start,flush=True)
    print('done',n,'certified',n-failed,'unresolved',failed,'seconds',monotonic()-start)
if __name__=='__main__':main()
