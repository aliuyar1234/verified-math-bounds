"""Price a second inner chart with a different distinguished vertex of the cyclic triple."""
from base import *
class RotatedDiagram(Diagram):
    def rotated_row(self, native, c, ab, general):
        # Re-root the cyclic triple at an endpoint, then symmetrize the other two.
        assert self.mode == "inner" and not native[0].startswith("rot_")
        if not hasattr(self, "_rotated_model"):
            self._rotated_model = Diagram("inner")
        rotated = self._rotated_model
        row = rotated.row(native, c, ab, general)
        delta = self.RU((2,), 1)
        endpoint = self.RU((), 2)
        label = self.RU((), 1)
        shared = {
            -1: lin((1, goal), (-1, delta), (F(1, 2), ss), (-1, xx)),
            -2: times(F(1, 2), ss),
            -3: lin((1, xx), (F(1, 2), ss)),
            next(iter(rotated.RU((), 1))): diff(endpoint, delta),
            next(iter(rotated.RU((), 2))): lin((F(1, 2), endpoint), (F(1, 2), label), (-1, delta)),
            next(iter(rotated.RU((2,), 1))): times(-F(1, 2), delta),
        }
        def translated(key):
            if key in shared:
                return shared[key]
            return self.var(("rotated", key))
        return lin(*[(weight, translated(key)) for key, weight in row.items()])

    def row(self,name,c,ab,general=None):
        if name[0].startswith("rot_"):
            return self.rotated_row((name[0][4:], *name[1:]),c,ab,general)
        return super().row(name,c,ab,general)
old.Diagram=RotatedDiagram
plain_branch=set(BRANCH)
plain_inverse=set(INVERSE)
BRANCH.update('rot_'+n for n in plain_branch)
INVERSE.update('rot_'+n for n in plain_inverse)
old_register=register

def add_row(s,n):
    if not n[0].startswith('rot_'):
        return old_register(s,n)
    if n[0] in BRANCH:
        b,x,y=[s.m.row(n+(j,),F(0),s.ab) for j in range(3)]
        x,y=diff(x,b),diff(y,b)
        k=('rotbranch',tuple(sorted(b.items())),tuple(sorted(x.items())),tuple(sorted(y.items())))
        if k not in s.seen:
            s.seen.add(k);s.brs.append((n,b,x,y))
    elif n[0] in INVERSE:
        b=s.m.row(n,F(0),s.ab,F(0)); d=diff(s.m.row(n,F(1),s.ab,F(1)),b)
        k=('rotinv',n[0],tuple(sorted(b.items())),tuple(sorted(d.items())))
        if k not in s.seen:
            s.seen.add(k); s.invs.append((n,b,d))
    else:s.push(n)

def enable():
    import base
    base.register=add_row

def main():
    enable()
    names=simplemenus()['inner']|readmenus('inner',[D4/'tangent_menu.json',D4/'polar_inner.json'])
    both=names|{('rot_'+n[0],*n[1:]) for n in names if n[0]!='general'}
    d=load(D4/'latest.json');ab=dirs(d);c=F(d['c'])
    s=build('inner',both,c,ab,c+1)
    p=StaticSolver(s,float(c),np.asarray(ab,float))
    keep=set()
    for i in [61,74,40,67,81,50,32,15,0,10,57,79,70,44,54,27,6,36,65,58,68,73,71]:
        norm=lin((ab[i][0],xx),(ab[i][1],ss));v,_,sol=p.solve(norm)
        keep|=geoms(p,sol)
        print(i,v,len(keep),sum(n[0].startswith('rot_') for n in keep),flush=True)
        store('rot_support.json',{'inner':sorted(keep,key=repr)})
if __name__=='__main__':main()
