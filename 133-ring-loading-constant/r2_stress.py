"""Exact tests on concrete sequences, independent of the affine proof checker."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random

from r1_stress import (DAUBEL12, MAKAROV, SKUTELLA, YADAV, YDEN, enumerate_optimum,
                       fits, greedy, increments, optimum, rotated, walk_score)


def parameters(seq, w):
    ranks = sorted((min(u+v, w-u-v) for u, v in seq), reverse=True)
    return ranks[0], (ranks[1] if len(ranks) > 1 else 0)


def test_divergence(seq, p, q, backward):
    if backward:
        p, q = p[::-1], q[::-1]
    gap = p[0] - q[0]
    for i, (dp, dq) in enumerate(zip(increments(p), increments(q))):
        if dp != dq:
            assert p[i]-q[i] == gap
            return
    assert p[-1]-q[-1] == gap


def count_up(seq, p, h, width):
    return sum(int(z == v) for z, (u,v) in zip(increments(p),seq)
               if u+v > 2*h and u+v >= width-2*h)


def local_order(seq, w, h, p, q, same_direction):
    if same_direction and abs(p[0]-q[0]) > w-h:
        return 0
    if any(abs(a-b) <= h for a,b in zip(p,q)):
        return 0
    for i,(u,v) in enumerate(seq):
        change = int(p[i+1]>q[i+1]) - int(p[i]>q[i])
        large = u+v > 2*h
        assert u+v <= 2*h or u+v >= w-2*h
        ups = int(p[i+1]-p[i] == v)-int(q[i+1]-q[i] == v)
        assert change == large*ups
    assert int(p[-1]>q[-1])-int(p[0]>q[0]) == count_up(seq,p,h,w)-count_up(seq,q,h,w)
    return 1


def chain_witness(seq, w, n=5):
    """Actually build the bridge path and find a direct or spliced signing on it."""
    delta, second = parameters(seq,w)
    h = F(second,2)
    if delta > second:
        j = next(i for i,(u,v) in enumerate(seq) if min(u+v,w-u-v) == delta)
        seq = rotated(seq,j+1)
        prefix, (u,v) = seq[:-1], seq[-1]
        x0 = max(h,u)
        assert x0 <= min(w-h,w-v)
        optional = True
    else:
        prefix, u, v, x0, optional = seq, 0, 0, F(w,2), False
    first = greedy(prefix,x0,False,w)
    z = v if first[-1] <= w-v else -u
    b = w-z-first[-1]
    anchors = [x0 + (b-x0)*F(i,n) for i in range(n+1)]
    fwd = [greedy(prefix,x,False,w) for x in anchors]
    back = [greedy(prefix,w-z-(a+b1)/2,True,w) for a,b1 in zip(anchors,anchors[1:])]
    eps = abs(anchors[-1]-anchors[0])/(2*n)
    bound = w+h+eps
    def verify(p, q, j):
        zz = increments(p)[:j]+increments(q)[j:]+([z] if optional else [])
        assert walk_score(zz) <= bound
    for p in fwd+back:
        if w+abs(p[0]+p[-1]+z-w) <= bound:
            verify(p,p,0)
            return
    for p,q in [(first,fwd[-1])] + [(back[i],fwd[j]) for i in range(n) for j in (i,i+1)]:
        e,j = min((abs(a-b1),k) for k,(a,b1) in enumerate(zip(p,q)))
        if w+abs(p[0]+q[-1]+z-w)+e <= bound:
            verify(p,q,j)
            return
    raise AssertionError(('bridge chain failed',seq,w))


def arc_checks(seq,w,rng):
    if len(seq)<2:
        return
    inds = sorted(range(len(seq)), key=lambda i:min(sum(seq[i]),w-sum(seq[i])),reverse=True)
    ia,ib = sorted(inds[:2])
    s = rotated(seq,ib+1)
    j = (ia-ib-1) % len(seq)
    left, right = s[:j], s[j+1:-1]
    x,y = rng.randrange(w+1), rng.randrange(w+1)
    p = greedy(left,x,False,w)
    q = greedy(right,y,True,w)
    for za,zb in product((-s[j][0],s[j][1]),(-s[-1][0],s[-1][1])):
        e,center = p[-1]+za-q[0], x+y+zb-w
        actual = increments(p)+[za]+increments(q)+[zb]
        signed = [2*v-x-y-zb-e for v in p] + [2*v-x-y-zb+e for v in q]
        assert walk_score(actual) == max(map(abs,signed))
        assert max(abs(center-e),abs(center+e)) == abs(center)+abs(e)
        assert walk_score(actual) <= w+abs(center)+abs(e)
        if 0 <= p[-1]+za <= w:
            continued = greedy(right,p[-1]+za,False,w)
            actual = increments(p)+[za]+increments(continued)+[zb]
            assert walk_score(actual) <= w+abs(x+continued[-1]+zb-w)


def patterns(seq,w,rng):
    d,_ = parameters(seq,w)
    h = F(d,2)
    anchors = (0,F(w,2),w,rng.randrange(w+1))
    f,b = [[greedy(seq,a,back,w) for a in anchors] for back in (False,True)]
    far = 0
    for p,q in product(f,b):
        far += local_order(seq,w,h,p,q,False)
    for p,q in combinations(f,2):
        test_divergence(seq,p,q,False)
        far += local_order(seq,w,h,p,q,True)
    for p,q in combinations(b,2):
        test_divergence(seq,p,q,True)
    arc_checks(seq,w,rng)
    return far


def dyadic_cases(rng):
    # Reconstruct the quotient and check all actual sheet transitions,
    # including quotient coordinates on either boundary.
    for width in (2,4,8):
        for d in range(width+1):
            if d > width//2 and d != width:
                continue
            l = width//2
            for u in range(d+1):
                v = d-u
                qu = (u if u <= l else u-l) if d==width else u
                qv = l-qu if d==width else v
                for a in range(l+1):
                    for step in (-qu,qv):
                        b = a+step
                        if not 0 <= b <= l:
                            continue
                        rel = {(i,j) for i,j in product((0,1),repeat=2)
                               if b+j*l-a-i*l in (-u,v)}
                        assert {(0,0),(1,1)} <= rel or {(0,1),(1,0)} <= rel
                        if d==l:
                            assert len(rel)>=3
    for i in range(600):
        w = rng.choice((8,12,16,24,32))
        ds = [w,w//2] + [rng.choice((w,w//2)) if i%2 else rng.choice([*range(w//2+1),w])
                           for _ in range(rng.randrange(24))]
        rng.shuffle(ds)
        seq = []
        for d in ds:
            u = rng.randrange(d+1)
            seq.append((u,d-u))
        assert fits(seq, w if i%2 else 9*w//8)
    for _ in range(600):
        w = rng.choice((16,24,32))
        ds = [w] + [rng.choice([*range(w//2),w]) for j in range(18)]
        s = [(u,d-u) for d in ds for u in [rng.randrange(d+1)]]
        assert fits(s,19*w//16)
    return 1200


def lower_probe(rng):
    best = F(9,8)
    base = tuple((2*u,2*v) for u,v in DAUBEL12)
    current, score = base, 36
    for i in range(1600):
        if i%80==0:
            current,score = rotated(base,rng.randrange(len(base))),36
        candidate = list(current)
        j = rng.randrange(len(candidate))
        u,v = candidate[j]
        du,dv = rng.choice(((-1,0),(1,0),(0,1),(0,-1),(-1,1),(1,-1)))
        if min(u+du,v+dv)>=0 and u+v+du+dv<=32:
            candidate[j] = u+du,v+dv
        candidate = tuple(candidate)
        a = optimum(candidate)
        w = max(map(sum,candidate))
        assert F(a,w) <= 1+F(parameters(candidate,w)[1],2*w)
        best = max(best,F(a,w))
        if a>=score or rng.randrange(20)==0:
            current,score = candidate,a
    return best

def long_inputs(rng):
    for k in range(120):
        w = (24,32,40,80)[k%4]
        n = (65,129,257,513)[k%4]
        sequence = []
        for j in range(n):
            choices = (w//2-1,w//2+1,3*w//4,7*w//8,w)
            d = w if j==0 else rng.choice(choices)
            u = rng.randrange(d+1)
            sequence.append((u,d-u))
        _,second = parameters(sequence,w)
        assert fits(sequence, w+second//2)

def adjacent_cases(rng):
    for _ in range(500):
        original, merged, lengths = [], [], []
        blocks = [[200], [rng.randrange(201)]]
        for j in range(rng.randrange(1,7)):
            blocks.append([rng.randrange(99,102),rng.randrange(99,102)])
            blocks.append([rng.choice((90,110,175,200))])
        rng.shuffle(blocks)
        for block in blocks:
            pairs = []
            for d in block:
                u = rng.randrange(d+1)
                pairs.append((u,d-u))
            original.extend(pairs)
            merged.append(tuple(map(sum, zip(*pairs))))
            lengths.append(len(block))
        assert fits(original,248)
        _,second = parameters(merged,202)
        assert 202+F(second,2) <= 248
        zz,expanded,ix = [],[],0
        for (u,v),n in zip(merged,lengths):
            up = rng.getrandbits(1)
            zz.append(v if up else -u)
            expanded.extend(b if up else -a for a,b in original[ix:ix+n])
            ix += n
        assert walk_score(zz) == walk_score(expanded)

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    rng = Random(1330202)
    for name,s,w,expected in (('Skutella',SKUTELLA,10,F(11,10)),
                              ('Yadav',YADAV,YDEN,F(47,42)),
                              ('Makarov',MAKAROV,16,F(9,8)),
                              ('Däubel',DAUBEL12,16,F(9,8))):
        a,n = enumerate_optimum(s)
        assert F(a,w)==expected and fits(s,a) and not fits(s,a-1)
        patterns(s,w,rng)
        chain_witness(s,w)
        print(f'{name}: exact optimum {expected}, {n} minimizing signings')
    far = checked = exhaustive = 0
    # Exhaust every ordered list of up to four pairs on denominator two.
    alphabet = [(u,d-u) for d in range(3) for u in range(d+1)]
    for m in range(1,5):
        for s in product(alphabet,repeat=m):
            w = max(map(sum,s))
            _,second = parameters(s,w)
            best,_ = enumerate_optimum(s)
            assert best == optimum(s) <= w+F(second,2)
            exhaustive += 1
    for i in range(3600):
        w = rng.choice((8,12,16,20,24,32))
        m = rng.randrange(1,27)
        ds = []
        for j in range(m):
            if i%4==0:
                d = rng.choice((0,w//2,w//2,w))
            elif i%4==1:
                d = rng.choice((w//2-1,w//2,w//2+1,w))
            elif i%4==2:
                d = rng.randrange(w+1)
            else:
                d = rng.choice((0,1,w-1,w)) if j else w//2
            ds.append(d)
        ds[rng.randrange(m)] = w
        s = []
        for d in ds:
            u = rng.choice((0,d//2,d)) if i%3==0 else rng.randrange(d+1)
            s.append((u,d-u))
        s = tuple(s)
        if i%7==0:
            s = (s+tuple(reversed(s)))[:2*m]
        _,second = parameters(s,w)
        assert fits(s,w+second//2)
        far += patterns(s,w,rng)
        if i%4==0:
            chain_witness(s,w)
            checked += 1
    # An explicit tie in each direction and the four local parity edges.
    assert greedy(((1,1),),2,False,4)==[2,3]
    assert greedy(((1,1),),2,True,4)==[1,2]
    special = dyadic_cases(rng)
    best = lower_probe(rng)
    long_inputs(rng)
    adjacent_cases(rng)
    print(f'{exhaustive} exhaustive inputs; 3600 adversarial inputs; {far} separated pairs.')
    print(f'1600 local lower-bound probes, best including seed {best}.')
    print(f'{checked} additional bridge witnesses; {special} half-width, 120 long, and 500 adjacent-pair inputs. All passed.')


if __name__ == '__main__':
    main()
