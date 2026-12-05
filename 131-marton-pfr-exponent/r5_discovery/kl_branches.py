"""Recover the fixed-trial cyclic identities independently of the outer transfer run."""
from kl_exact import *
def run(a):
    d=load(a.profile);names=load(a.support);b=F(d['c']);g=F(a.general);ab=dirs(d)
    s=build('inner',{freeze(n) for n in names['inner']},b,ab,g)
    lp=StaticSolver(s,float(b),np.array(ab,float),float(g));out=[];d['identities']=out;d['general']=str(g)
    for j,(aa,bb) in enumerate(ab):
        e=recover(lp,lin((aa,xx),(bb,ss)),b,ab,g,'klbranch'+str(j),j)
        e['general']=str(g);assert 0<F(e['bound'])<1;out.append(e);print(j,float(F(e['bound'])),flush=True)
    put(a.output,d)
if __name__=='__main__':
    a=argparse.ArgumentParser()
    for k in ('profile','support','general','output'):a.add_argument('--'+k,required=True)
    run(a.parse_args())
