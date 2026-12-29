"""Integer audit of BOTH sides of each proposed per-unit log price.

Read weight and reference pairs extracted by References.lean. No floating
values enter these checks. The lower bracket is a local arithmetic audit.
Lean separately proves the upper bracket used in the main theorem.
"""
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
import re
import sys

def require(ok, problem):
    if not ok:
        raise ValueError(problem)

def audit(source):
    root = Path(__file__).resolve().parent.parent
    saved = root/'review'/'references.txt'
    require(Path(source).read_bytes()==saved.read_bytes(),'different reference inputs')
    data=[tuple(map(int,t.split())) for t in saved.read_text().splitlines()]
    require(len(data)==1263,'row count')
    prices=[]
    groups=['Short','Products']+['Relay'+tag for tag in 'ABCDEFGHIJ']+['Layers','Tiles','Nested']
    for name in groups:
        s=(root/'direct'/('Direct'+name+'.lean')).read_text()
        ds=s.split('def prices : List ℕ := [')[1].split(']')[0]
        prices.extend(map(int,ds.split(',')))
    require(len(data)==len(prices),'price count')
    base = 10**20
    weight = 10**18
    power=2**80
    den=power*base*base
    def lower(t):
        a=(power*base + t)*base
        require(a>0,'square start')
        for i in range(80):
            a=(a*a)//den
        return a
    gains=[]
    old=0
    saved_credit=0
    for i,((w,r),c) in enumerate(zip(data,prices),1):
        require(w>0 and r>0 and c>0,'nonpositive row')
        # exp((c-M)/M) ≥ M/r and exp((M-c+1)/M) > r/M.
        require(r*lower(c-base) >= base*den,('upper bracket',i))
        require(base*lower(base-c+1) > r*den,('lower bracket',i))
        tangent = base**2//r+1
        bonus = 3*base*(base-r)**2//(r*(4*base+2*r))
        require(c <= tangent-bonus,('regression',i))
        saved_credit += w*(tangent-c)
        old += w*bonus
        gains.append((w*(tangent-bonus-c),i))
    require(old==223664434778634519816675005810336,'original rational credit')
    require(saved_credit==236915363258394952753200977671309,'summed savings')
    T=2487805448008877690138811505755744-saved_credit
    require(T==2250890084750482737385610528084435,'terminal debit')
    D=base*weight*(2**64)
    a=D-T
    for i in range(64):
        a=a*a//D
    target=158609437130647404544*a*10**28//(base*D)
    require(target==15860586704673303540600560969,'target mismatch')
    loss=Fraction(sum(w for w,r in data),base*weight)
    require(loss<Fraction(772,10**21),'rounding estimate')
    largest=sorted(gains,reverse=True)[:3]
    share=sum(v for v,_ in largest)*10000//(saved_credit-old)
    print('PASS',len(groups),'groups,',len(data),'upper and strict reciprocal brackets')
    print('PASS upper prices are the least possible integers at this scale')
    print('PASS savings, terminal debit and target',target,'/ 10^28')
    print('Top three positions',*[i for v,i in largest], 'share in basis points rounded down',share)
    print('Rounding loss in log units is less than',loss,'which is below 7.72e-19')
    print('Input SHA256',sha256(saved.read_bytes()).hexdigest())

if __name__=='__main__':
    audit(sys.argv[1])
