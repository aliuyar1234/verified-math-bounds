"""Reproducible, exact-arithmetic falsification and lower-bound search."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import lcm
from random import Random

from r1_cert import TARGET

MAKAROV = ((6, 2), (3, 13), (12, 2), (8, 8), (2, 12), (11, 5), (4, 4),
           (5, 11), (12, 2), (8, 8), (2, 12), (13, 3), (2, 6), (12, 4))
DAUBEL12 = ((4, 4), (5, 11), (12, 2), (8, 8), (2, 12), (11, 5)) * 2
SKUTELLA = ((4, 6), (4, 4), (6, 4), (2, 2), (7, 3), (1, 7), (7, 3), (2, 2))
DAUBEL7 = tuple(zip((7, 11, 6, 10, 6, 8, 5), (11, 3, 12, 2, 2, 10, 5)))
YU = tuple(map(F, '33/35 19/42 10/21 1/3 11/42 25/84 16/21 1/2 5/42 59/84 5/21 2/3 3/7 23/42 23/210'.split()))
YV = tuple(map(F, '1/105 23/42 3/7 2/3 5/21 59/84 5/42 1/2 16/21 25/84 11/42 1/3 10/21 19/42 59/70'.split()))
YDEN = lcm(*(x.denominator for x in YU + YV))
YADAV = tuple((int(u * YDEN), int(v * YDEN)) for u, v in zip(YU, YV))


def walk_score(steps):
    points = tuple(accumulate(steps, initial=0))
    return max(2 * max(points) - points[-1], points[-1] - 2 * min(points))


def enumerate_optimum(seq):
    best, count = None, 0
    for z in product(*[(-u, v) for u, v in seq]):
        score = walk_score(z)
        if best is None or score < best:
            best, count = score, 1
        elif score == best:
            count += 1
    return best, count


@lru_cache(maxsize=256)
def strip_geometry(alpha, max_jump):
    # Row i corresponds to doubled starting height i-alpha. Padding prevents
    # either shifted bitset from leaking into the next row.
    length = 2 * alpha + 1
    stride = length + 2 * max_jump
    band = (1 << length) - 1
    mask = band * sum(1 << (i * stride) for i in range(length))
    diagonal = sum(1 << (i * stride + i) for i in range(length))
    opposite = sum(1 << (i * stride + length - 1 - i) for i in range(length))
    return mask, diagonal, opposite


def fits(seq, alpha):
    if alpha < 0:
        return False
    largest = max((max(uv) for uv in seq), default=0)
    mask, reachable, opposite = strip_geometry(alpha, largest)
    for u, v in seq:
        reachable = ((reachable << (2 * v)) | (reachable >> (2 * u))) & mask
    return bool(reachable & opposite)


def optimum(seq):
    den = max((sum(uv) for uv in seq), default=0)
    lo, hi = -1, 2 * den
    assert fits(seq, hi)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if fits(seq, mid):
            hi = mid
        else:
            lo = mid
    return hi


def rotated(seq, k):
    return seq[k:] + tuple((v, u) for u, v in seq[:k])


def greedy(seq, anchor, backward, width):
    position = anchor
    points = [position]
    for u, v in (reversed(seq) if backward else seq):
        candidates = ((position - v, position + u) if backward else
                      (position + v, position - u))
        position = min((p for p in candidates if 0 <= p <= width),
                       key=lambda p: abs(2 * p - width))
        points.append(position)
    return points[::-1] if backward else points


def increments(points):
    return [b - a for a, b in zip(points, points[1:])]


def near(p, q):
    return min((abs(a - b), k) for k, (a, b) in enumerate(zip(p, q)))


def test_patterns(raw, rng):
    # Scale the coordinates to an integer grid fine enough for quarter-delta
    # anchors and the induced patterns with thirds.
    seq = tuple((12*u, 12*v) for u, v in raw)
    width = max((u + v for u, v in seq), default=0)
    if not width:
        return 0, 0
    delta = max(min(u + v, width - u - v) for u, v in seq)
    h, pad = delta // 2, delta // 4
    idx = next(i for i, uv in enumerate(seq) if min(sum(uv), width - sum(uv)) == delta)
    seq = rotated(seq, idx + 1)
    u, v = seq[-1]
    d = u + v
    prefix = seq[:-1]
    anchors = [pad, width - pad, width // 2] + [
        rng.randint(pad, width - pad) for _ in range(2)]
    paths = [greedy(prefix, a, backwards, width) for a in anchors for backwards in (True, False)]
    step_lists = [increments(p) for p in paths]
    big = [a + b > delta for a, b in prefix]
    potential = [sum(large and z == b for large, z, (_, b) in zip(big, zz, prefix))
                 for zz in step_lists]
    separated = spliced = 0
    for i, j in combinations(range(len(paths)), 2):
        p, q = paths[i], paths[j]
        gap, k = near(p, q)
        if gap > h:
            separated += 1
            order = int(p[0] > q[0])
            for t, ((_, up), large) in enumerate(zip(prefix, big)):
                after = int(p[t+1] > q[t+1])
                assert after-order == large * (int(step_lists[i][t] == up) -
                                               int(step_lists[j][t] == up))
                order = after
            assert order-int(p[0] > q[0]) == potential[i] - potential[j]
        else:
            spliced += 1
            for first, last in ((i, j), (j, i)):
                for z in (-u, v):
                    zz = step_lists[first][:k] + step_lists[last][k:] + [z]
                    assert walk_score(zz) <= width + abs(paths[first][0]+paths[last][-1]+z-width) + gap

    # Double splice, retaining the actual offsets of all three pieces.
    order = rng.sample(range(len(paths)), 3)
    k, ell = sorted(rng.choices(range(len(seq)), k=2))
    p, q, r = (paths[i] for i in order)
    first, second = p[k]-q[k], q[ell]-r[ell]
    correction = max(abs(first+second), abs(first-second))
    z = v if rng.getrandbits(1) else -u
    zz = increments(p)[:k]+increments(q)[k:ell]+increments(r)[ell:]+[z]
    assert walk_score(zz) <= width+abs(p[0]+r[-1]+z-width)+correction

    # Published outer-case constructions, including their two greedy extensions.
    end = (width+d)//2 - v
    pp = greedy(prefix, end, True, width)
    choose = v if pp[0] <= width//2 else -u
    a = pp + [end + choose]
    assert a == greedy(seq, a[-1], True, width) or all(
        abs(2*a[i]-width) == min(abs(2*(a[i+1]-z)-width) for z in (-aa, bb)
                                  if 0 <= a[i+1]-z <= width)
        for i, (aa,bb) in enumerate(seq))
    assert 2*walk_score(increments(a)) <= 3*width-delta
    xb = F(2*(width-a[-1])+a[0],3)
    yc = F(2*(width-a[0])+a[-1],3)
    if all(pad <= anchor <= width-pad for anchor in (a[-1],xb,yc)):
        trip = [a, greedy(seq, xb, False, width), greedy(seq, yc, True, width)]
        values = [walk_score(increments(p)) for p in trip]
        for p,q in ((trip[1],trip[0]),(trip[0],trip[2]),(trip[1],trip[2])):
            gap,k = near(p,q)
            if gap<=h:
                values.append(walk_score(increments(p)[:k]+increments(q)[k:]))
        assert 3*min(values) <= 3*width+abs(a[0]+a[-1]-width)+3*h
    return separated, spliced


def benchmark_examples(rng):
    examples = [('Skutella',SKUTELLA,10,F(11,10)), ('Daubel m=7',DAUBEL7,18,F(19,18)),
                ('Yadav / AlphaEvolve',YADAV,YDEN,F(47,42)),
                ('Makarov',MAKAROV,16,F(9,8)), ('Daubel m=12',DAUBEL12,16,F(9,8))]
    for name,seq,den,value in examples:
        best,count=enumerate_optimum(tuple((F(u,den),F(v,den)) for u,v in seq))
        assert best==value
        a=int(best*den)
        assert not fits(seq,a-1) and fits(seq,a)
        test_patterns(seq,rng)
        print(f'{name}: {best}, {count} minimizing signings')
    for epsilon in (F(0),F(1,4),F(1,2),F(1),F(3),F(17,2)):
        for all_entries in (False,True):
            if all_entries and epsilon>1:
                continue
            terms=[(u+epsilon,v+epsilon) if all_entries or i not in (3,7) else (F(u),F(v))
                   for i,(u,v) in enumerate(SKUTELLA)]
            assert enumerate_optimum(terms)[0]==11+2*epsilon
            test_patterns(tuple((int(u*epsilon.denominator),int(v*epsilon.denominator))
                                for u,v in terms),rng)


def random_tests(rng, trials=3600):
    far = close = 0
    for j in range(trials):
        den = rng.choice((8, 12, 16, 20, 24, 32))
        m = rng.randint(1, 24)
        delta = rng.randrange(den//2+1) if j%3 else (2*den)//5
        seq=[]
        for i in range(m):
            if j%4==0:
                d=rng.choice((delta,den-delta,den))
            elif j%4==1:
                d=rng.randrange(den+1)
            else:
                d=rng.randrange(delta+1)
                if rng.getrandbits(1):
                    d=den-d
            v=rng.randrange(d+1)
            seq.append((d-v,v))
        seq=tuple(seq)
        if j%7==0:
            seq=(seq + tuple(reversed(seq)))[:24]
        if j%11==0:
            seq=(seq*2)[:24]
        a,b=test_patterns(seq,rng)
        far+=a
        close+=b
        width=max(map(sum,seq))
        bound=(TARGET.numerator*width)//TARGET.denominator
        assert fits(seq,bound)
        if j%6==0:
            t=seq[:9]
            best,_=enumerate_optimum(t)
            assert optimum(t)==best==optimum(rotated(t,rng.randrange(len(t)+1)))
        # Compute all 2m edge changes directly from membership in semicircle i.
        zz=[v if rng.getrandbits(1) else -u for u,v in seq]
        m=len(zz)
        edges=[sum(z if (k-i)%(2*m)<m else -z for i,z in enumerate(zz))
               for k in range(2*m)]
        assert max(edges)==walk_score(zz)
    print(f'{trials} sequences; {far} separated pairs; {close} close pairs; all passed')


def long_walks(rng, trials=160):
    direct = crossed = 0
    for j in range(trials):
        size = (64, 128, 256, 512)[j % 4]
        middle = (7, 8, 12, 13)[j % 4]
        data = []
        for _ in range(size):
            d = rng.choice((middle, 20, 20, rng.randrange(5)))
            u = rng.randrange(d + 1)
            data.append((u, d-u))
        # Reserve one of the designated middle-size demands.
        data.append((middle//2, middle-middle//2))
        seq = tuple(data)
        assert fits(seq, (20*TARGET.numerator)//TARGET.denominator)
        candidates = [greedy(seq[:-1], a, backward, 20) for a in range(2, 19, 2)
                      for backward in (False, True)]
        u, v = seq[-1]
        bound = 20 * TARGET
        z_options = (-u, v)
        if any(20+abs(p[0]+p[-1]+z-20) <= bound for p in candidates for z in z_options):
            direct += 1
            continue
        found = False
        for p,q in product(candidates, repeat=2):
            distance,k = near(p,q)
            for z in z_options:
                if 20+abs(p[0]+q[-1]+z-20)+distance <= bound:
                    assert walk_score(increments(p)[:k]+increments(q)[k:]+[z]) <= bound
                    found = True
                    break
            if found:
                break
        assert found
        crossed += 1
    print(f'{trials} long inputs (65..513 demands); {direct} direct and {crossed} spliced strip witnesses')


def evolve(rng, rounds=240):
    den=32
    best_seen=0
    for m in range(12,25):
        base=(MAKAROV if m>=14 and m%2==0 else DAUBEL12)
        seed=[(2*u,2*v) for u,v in base]+[(0,0)]*(m-len(base))
        incumbent=tuple(seed)
        value=optimum(incumbent)
        best=value
        for n in range(rounds):
            if n%60==0:
                incumbent=rotated(tuple(seed),rng.randrange(m))
                value=optimum(incumbent)
            new=list(incumbent)
            i=rng.randrange(m)
            u,v=new[i]
            if n%8==0:
                k=rng.randrange(m)
                new[i],new[k]=new[k],new[i]
            else:
                jump=rng.choice((-4,-2,-1,1,2,4))
                du,dv=rng.choice(((jump,0),(0,jump),(jump,-jump)))
                new[i]=(max(0,min(den-v,u+du)),v)
                nu,_=new[i]
                new[i]=(nu,max(0,min(den-nu,v+dv)))
            new=tuple(new)
            score=optimum(new)
            if score>36:
                exact,count=enumerate_optimum(tuple((F(u,den),F(v,den)) for u,v in new))
                raise RuntimeError(f'Improved instance {new}, exact {exact}, minimizers {count}')
            if score>=value or rng.randrange(12)==0:
                incumbent,value=new,score
            best=max(best,score)
        best_seen=max(best_seen,best)
    print(f'{13*rounds} evolved candidates of lengths 12..24; best including seeds {F(best_seen,den)}')


if __name__=='__main__':
    rng=Random(13320261204)
    benchmark_examples(rng)
    random_tests(rng)
    evolve(rng)
    long_walks(rng)
