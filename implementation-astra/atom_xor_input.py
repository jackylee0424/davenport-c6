"""Make fixed ternary deletions for the independent Walsh completion search."""
from pathlib import Path
from struct import iter_unpack
import sys
def main():
    L=int(sys.argv[1]);t=int(sys.argv[2]);prefix=sys.argv[3];cap=Path(f'cap-support-{t}.dat').read_text().splitlines()
    for i,m in iter_unpack('<II',Path(f'{prefix}-{t}.bin').read_bytes()):
        s=list(map(int,cap[i].split()));s += [x for j,x in enumerate(s) if m>>j&1]
        assert len(s)==L
        print(*s[:-1])
if __name__=='__main__':main()
