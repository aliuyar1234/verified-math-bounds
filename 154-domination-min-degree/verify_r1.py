"""Exact certificates and finite adversarial tests. Run with Python 3.10+."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod
from collections import Counter


def check(ok, *detail):
    if not ok:
        raise AssertionError(detail)


@dataclass(frozen=True)
class Certificate:
    d: int
    T: F
    w: F
    b: tuple

    def blue(self, degree):
        return self.b[min(self.d, degree)]

    def p(self, cap):
        return min(self.b[i] - self.b[i - 1] for i in range(1, cap + 1))


def certificate(d, T, w, *blue):
    return Certificate(d, F(T), F(w), tuple(map(F, (0, *blue))))


certs = (certificate(4, 369, 133, 59, 68, 76, 84),
         certificate(5, 6208, 2038, 834, 995, 1116, 1226, 1336),
         certificate(6, 528000, 159720, 61380, 74760, 85060, 93395, 99329, 105263))

floors = {
    4: (0, 0, 0, 0, F(7, 64), F(13, 64), F(9, 32)),
    5: (0, 0, 0, 0, 0, F(9, 125), F(18, 125), F(29, 125), F(38, 125)),
    6: (0, 0, 0, 0, 0, 0, F(91, 1296), F(91, 648),
        F(23, 108), F(89, 324), F(53, 162)),
}
counts = Counter()


def profiles(d):
    bound = (d + 1) // 2
    pairs = [(a, b) for a in range(bound) for b in range(bound) if 0 < a + b <= d]

    def extend(start, left, right, profile):
        yield profile
        for j in range(start, len(pairs)):
            a, b = pairs[j]
            if left+a < d and right+b < d:
                yield from extend(j, left+a, right+b, profile + ((a, b),))

    return extend(0, 0, 0, ())


def verify_finish(c):
    d, w, T, b, p = c.d, c.w, c.T, c.b, c.p
    g, h = b[3]/3, b[2]-b[1]
    check(0 <= h <= g <= min(b[1], b[2]/2))
    check(w+d*b[1] >= T)
    values = {}
    for profile in profiles(d):
        t = sum(a+b for a, b in profile)
        den = d**len(profile)
        miss_left = prod(d-a for a, b in profile)
        miss_right = prod(d-b for a, b in profile)
        miss_both = prod(d-a-b for a, b in profile)
        q = 1+F(miss_both-miss_left-miss_right, den)
        values[t] = min(q, values.get(t, F(1)))
        check(2*w+t*h+(2*(d-1)-t)*g >= T*(1-q), d, profile)
        counts["endpoint profiles"] += 1
        # Independently enumerate which end(s) were hit, with integer choice multiplicities.
        ways = [1, 0, 0, 0]
        for a, b0 in profile:
            nxt = [0]*4
            for state, multiplicity in enumerate(ways):
                for event, choices in ((0, d-a-b0), (1, a), (2, b0)):
                    nxt[state | event] += multiplicity*choices
            ways = nxt
        check(F(ways[3], den) == q)
    check(tuple(values[t] for t in range(2*d-1)) == floors[d])
    if d == 4:
        a = F(103, 4)
        check(g <= a <= min(b[2]/2, b[1]))
        check(0 <= b[3]-2*a <= g)
        check(4*(w+2*a) >= 2*T and 7*(w+2*(b[3]-2*a)) >= 3*T)
        check(5*(w+2*p(3)) >= 2*T)
    else:
        check(4*(w+(d-2)*g) >= 2*T and 7*(w+(d-2)*g) >= 3*T)
        check(5*(w+(d-2)*h) >= 2*T)


def full_cost(k, m):
    z, cost = m-2*k, 2
    while z:
        z -= min(z, max(2, ((k+1)*z+m-1)//m))
        cost += 1
    return min(k, cost)


def algebra(c):
    d, w, T, b, p = c.d, c.w, c.T, c.b, c.p
    def move(name, drop, cost=1):
        check(drop >= cost*T, d, name, drop, cost*T)
        counts["move inequalities"] += 1

    check(0 == b[0] < b[1] and all(x <= y for x,y in zip(b,b[1:])) and b[-1] <= w)
    for cap in range(1, d+1):
        for j in range(1, cap+1):
            for lost in range(j+1):
                check(b[j]-b[j-lost] >= p(cap)*lost)
    move("large white", w+(d+1)*(w-b[d]))
    for k in range(d, 1, -1):
        if k < d:
            j = k+2
            t = p(j) if j <= d else 0
            move("blue", c.blue(j)+j*(w-b[k])+j*(d-k-1)*t)
        if k == 2:
            continue
        t = p(k+1) if k < d else F(0)
        S = (k+1)*w-k*b[k-1]+(k+1)*(d-k)*t
        gap = b[k-1]-b[k-2]
        move("mixed", S+gap+t)
        move("triangle", S+2*gap)
        move("distance three", 2*S+gap+p(k-1), 2)
        for m in range(2*k, k*k+2):
            if k*m%2 or (k,m) == (4,9):
                continue
            unit = w+(d-k)*t
            if (k,m) in ((3,8), (4,12)):
                check(k*(k-1) < 2*(m-k-1))
                move("all but one", (m-1)*unit-k*b[1], k-1)
            else:
                cost = 3 if (k,m) == (4,11) else full_cost(k,m)
                move("diameter two", m*unit, cost)
    move("path", 3*w-b[1]+(3*d-5)*p(3))
    move("three touches isolate", b[3]+3*w-2*b[2]+(3*d-7)*p(3))
    move("two isolates", b[2]+2*w+2*(d-1)*p(2))
    for L in (4,7):
        move("special at cycle", b[2]+(L+1)*w+(d-1)*p(2)+(L*(d-2)-1)*p(3),
             (L+2)//3)
    r = (d+1)//2
    move("parallel specials", 2*w-b[1]+r*b[2]+(d-r)*p(2)+(d-1-r)*p(3))
    if d == 4:
        move("square hits one", b[3]+6*w-2*b[2]+9*p(3), 2)
        move("square hits three", b[3]+3*w-2*b[1]+3*p(3))
        move("square hits two and an edge end", b[3]+5*w-b[1]+8*p(3), 2)
    verify_finish(c)


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def graph(n, edges):
    adj = [0]*n
    for i, j in edges:
        check(i != j)
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return tuple(adj)


def components(*parts):
    """White graph from ('p' or 'c', size) components."""
    edges, n = [], 0
    for kind, size in parts:
        edges.extend((n+i,n+i+1) for i in range(size-1))
        if kind == 'c':
            edges.append((n+size-1,n))
        n += size
    return graph(n, edges)


def masks(n, cap):
    return [sum(1<<i for i in group) for j in range(1,cap+1)
            for group in combinations(range(n), j)]


def padded(d, adj, blue, packed):
    blue = list(blue)
    need = [max(0,d-neighbors.bit_count()-sum((m>>i)&1 for m in blue))
            for i,neighbors in enumerate(adj)]
    while any(need):
        group = [i for i,x in enumerate(need) if x][:packed]
        blue.append(sum(1<<i for i in group))
        for i in group:
            need[i] -= 1
    return tuple(blue)


def dominated(adj, blue, whites=(), blues=()):
    U = 0
    for i in whites:
        U |= adj[i] | 1<<i
    for i in blues:
        U |= blue[i]
    return U


def potential_drop(c, adj, blue, U):
    # Recompute the complete residual potential before and after the move.
    # Integer numerators in the common units of the certificate.
    b = tuple(int(x) for x in c.b)
    d, w = c.d, int(c.w)
    before = len(adj)*w+sum(b[min(d,m.bit_count())] for m in blue)
    after = (len(adj)-U.bit_count())*w
    after += sum(b[min(d,(adj[i]&~U).bit_count())] for i in vertices(U))
    after += sum(b[min(d,(m&~U).bit_count())] for m in blue)
    return before-after


def audit_move(c, adj, blue, whites, blues, name):
    U = dominated(adj,blue,whites,blues)
    check(potential_drop(c,adj,blue,U) >= (len(whites)+len(blues))*c.T, c.d,name,adj,blue)
    counts["residual move tests"] += 1


def terminal_tests(c):
    d = c.d
    path = components(('p',5))
    shapes = [(path, (), (1,), (), 'path')]
    for extra in product(range(3), repeat=2):
        adj = components(('p',1),('p',1+extra[0]),('p',1+extra[1]))
        i, j = 1+int(extra[0]==2), 2+extra[0]+int(extra[1]==2)
        shapes.append((adj,(1|1<<i|1<<j,),(),(0,),'B3+isolate'))
    shapes.append((components(('p',1),('p',1),('p',2)),(3,),(),(0,),'two isolates'))
    for L in (4,7):
        adj=components(('p',1),('c',L),('p',1))
        shapes.append((adj,(3,),tuple(range(3,L+1,3)),(0,),'special at cycle'))
    r=(d+1)//2
    adj=components(('p',1),('p',2),('p',1))
    # Includes two different specials with the very same isolated neighbor.
    for left,right in product(range(r,r+2),range(1,d)):
        shapes.append((adj,(3,)*left+(5,)*right,(),(0,),'parallel specials'))
    if d==4:
        for i,j in combinations(range(4),2):
            adj=components(('c',4),('p',2))
            shapes.append((adj,((1<<i)|(1<<j)|16,),((i+2)%4,),(0,),'square hits two'))
        adj=components(('c',4),('c',3),('c',3))
        for i,j in combinations(range(4,10),2):
            shapes.append((adj,(1|1<<i|1<<j,),(2,),(0,),'square hits one'))
        adj=components(('c',4),('p',2))
        for omitted in range(4):
            shapes.append((adj,(15^(1<<omitted),),(),(0,),'square hits three'))
        for L in (3,5,6,8,9,10,11,13,16):
            adj=components(('c',L))
            cover=tuple(range(1,L,3))
            if dominated(adj,(),cover).bit_count()<L:
                cover+=(L-1,)
            for packed in (1,2,3):
                audit_move(c,adj,padded(d,adj,(),packed),cover,(),'prune cycle')
    for adj,base,whites,blues,name in shapes:
        n=len(adj)
        isolates=sum(1<<i for i,neighbors in enumerate(adj) if not neighbors)
        # One arbitrary added neighborhood (all supports); also every pair on
        # the small motifs. Distinct blue vertices may have identical supports.
        options=masks(n,3)
        if name!='B3+isolate' and name!='path':
            options=[m for m in options if m.bit_count()!=3 or not (m&isolates)]
        extras=(combinations_with_replacement([0,*options],2) if n<=4
                else ((m,) for m in [0,*options]))
        for supplement in extras:
            initial=base+tuple(m for m in supplement if m)
            for cap in (1,2,3):
                blue=padded(d,adj,initial,cap)
                if name not in ('path','B3+isolate') and any(m.bit_count()==3 and m&isolates for m in blue):
                    continue
                audit_move(c,adj,blue,whites,blues,name)


def head_tests(c):
    d=c.d
    adj=graph(d+2,combinations(range(d+2),2))
    audit_move(c,adj,(),(0,),(),'large white')
    for k in range(2,d):
        j=k+2
        for degree in range(j, (j+3) if j>d else j+1):
            # Enumerate every set of selected blue neighbors in this white graph.
            adj = graph(2*(k+1),[(i,q) for base in (0,k+1)
                                  for i,q in combinations(range(base,base+k+1),2)])
            for group in combinations(range(len(adj)),degree):
                mask=sum(1<<i for i in group)
                for cap in (1,min(j,d)):
                    blues=padded(d,adj,(mask,),cap)
                    audit_move(c,adj,blues,(),(0,),'blue stage')
    for k in range(3,d+1):
        triangle=graph(k+1,combinations(range(k+1),2))
        cube=graph(1<<k,((v,v^(1<<i)) for v in range(1<<k)
                          for i in range(k) if not v&(1<<i)))
        edges=[(i,j) for i in range(len(cube)) for j in vertices(cube[i]) if j>i]
        mixed=graph(len(cube),edges[1:])
        for cap in (1,k-1,k+1):
            blue=padded(d,triangle,(),cap)
            audit_move(c,triangle,blue,(0,),(),'triangle')
            blue=padded(d,mixed,(),cap)
            for i,adj in enumerate(mixed):
                if adj.bit_count()==k and any(mixed[j].bit_count()<k for j in vertices(adj)):
                    audit_move(c,mixed,blue,(i,),(),'mixed')
            blue=padded(d,cube,(),cap)
            for dest in range(len(cube)):
                if dest.bit_count()==3:
                    audit_move(c,cube,blue,(0,dest),(),'distance three')
            # Give an old blue every allowable overlap with the radius-one
            # ball of a center. At top degree the old blue cap is unbounded.
            sites=(0,1,2,4,3,7)
            for subset in masks(len(sites),min(len(sites),k+1 if k<d else len(sites))):
                mask=sum(1<<sites[j] for j in vertices(subset))
                audit_move(c,cube,padded(d,cube,(mask,),cap),(0,7),(),'distance three, shared blues')
        adj=graph(2*k,product(range(k),range(k,2*k)))
        audit_move(c,adj,padded(d,adj,(),k),(0,k),(),'whole diameter-two component')


def diameter_exceptions(k,n):
    """All rooted triangle-free regular diameter-two graphs, up to first-layer order."""
    s=n-1-k
    row_masks=[sum(1<<i for i in row) for row in combinations(range(s),k-1)]
    found=0
    for rows in combinations_with_replacement(row_masks,k):
        columns=[sum(1<<j for j,row in enumerate(rows) if row&(1<<i)) for i in range(s)]
        if not all(columns):
            continue
        need=[k-col.bit_count() for col in columns]
        allowed=[sum(1<<j for j in range(s) if i!=j and not col&columns[j])
                 for i,col in enumerate(columns)]
        if any(deg<0 or deg>mask.bit_count() for deg,mask in zip(need,allowed)):
            continue
        layer=[0]*s
        def extend(i):
            nonlocal found
            if i==s:
                edges=[(0,j+1) for j in range(k)]
                edges += [(j+1,k+1+q) for j,row in enumerate(rows) for q in vertices(row)]
                edges += [(k+1+j,k+1+q) for j,row in enumerate(layer) for q in vertices(row) if j<q]
                adj=graph(n,edges)
                if any(not (adj[u]&(1<<v) or adj[u]&adj[v]) for u,v in combinations(range(n),2)):
                    return
                found+=1
                check(n!=9, k,n,adj)
                size=2 if k==3 else 3
                target=n if n==11 else n-1
                check(any(dominated(adj,(),group).bit_count()>=target
                          for group in combinations(range(n),size)), k,n,adj)
                return
            candidates=[j for j in vertices(allowed[i]) if j>i and need[j]>0]
            for group in combinations(candidates,need[i]):
                mask=sum(1<<j for j in group)
                neighbors=mask|layer[i]
                if any(layer[j]&neighbors for j in group):
                    continue
                for j in group:
                    need[j]-=1
                    layer[j]|=1<<i
                layer[i]|=mask
                extend(i+1)
                layer[i]^=mask
                for j in group:
                    layer[j]^=1<<i
                    need[j]+=1
        extend(0)
    if n in (8,11):
        check(found>0,k,n)
    counts["rooted diameter-two instances"]+=found


def finish_graphs(c):
    d=c.d
    for profile in profiles(d):
        # Realize every endpoint profile with actual white isolates and distinct
        # blue vertices. Some blue pairs have identical neighborhoods.
        adj=components(('p',2),*(('p',1),)*len(profile))
        blue=[]
        ways=[1,0,0,0]
        for j,(a,b) in enumerate(profile,2):
            options=[(1<<j)|1]*a+[(1<<j)|2]*b+[1<<j]*(d-a-b)
            blue.extend(options)
            nxt=[0]*4
            for hit,mult in enumerate(ways):
                for option in options:
                    nxt[hit|(option&3)]+=mult
            ways=nxt
        blue=padded(d,adj,blue,1)
        full=(1<<len(adj))-1
        expected=len(profile)+1-F(ways[3],sum(ways))
        check(potential_drop(c,adj,blue,full)>=c.T*expected)
        counts["terminal graph tests"]+=1

    # Two distinct P2 components sharing each of two choosing isolates. Enumerate
    # every competing assignment on four marked blues, and every actual choice.
    adj=components(('p',2),('p',2),('p',1),('p',1))
    for targets in product(range(4),repeat=4):
        blue=[]
        for j in range(2):
            x=1<<(4+j)
            blue.extend(x|(1<<i) for i in targets[2*j:2*j+2])
            blue.extend([x]*(d-2))
        blue=padded(d,adj,blue,1)
        total=0
        for i,j in product(range(d),range(d,2*d)):
            selected=(i,j)
            U=dominated(adj,blue,(),selected)
            whites=tuple(start for start in (0,2) if U&(3<<start)!=3<<start)
            check(dominated(adj,blue,whites,selected)==63)
            total+=len(whites)+2
        check(potential_drop(c,adj,blue,63)>=c.T*F(total,d*d))
        counts["terminal graph tests"]+=1

    # Every square pair and heptagon hit. Two such B3s may share any part
    # of their white neighborhood. The square/heptagon moves dominate all 11.
    adj=components(('c',4),('c',7))
    opts=[1<<i|1<<j|1<<q for i,j in combinations(range(4),2) for q in range(4,11)]
    for x,y in combinations_with_replacement(opts,2):
        blue=padded(d,adj,(x,y),1)
        U=dominated(adj,blue,(0,2,4,7,9),())
        check(U==(1<<11)-1)
        check(potential_drop(c,adj,blue,U)>=5*c.T)
        counts["terminal graph tests"]+=1
    for L in range(3,60):
        if L not in (4,7):
            check(F((L+2)//3,L)<=F(2,5))
        adj=components(('c',L))
        selected=tuple(range(1,L,3))
        if dominated(adj,(),selected).bit_count()<L:
            selected+=(L-1,)
        check(len(selected)==(L+2)//3 and dominated(adj,(),selected).bit_count()==L)
        counts["terminal graph tests"]+=1


def original_graphs():
    # A graph with n=6 and minimum degree four misses a matching.
    def matchings(rem):
        if not rem:
            yield ()
            return
        i,*rest=rem
        yield from matchings(rest)
        for j in rest:
            for tail in matchings([v for v in rest if v!=j]):
                yield ((i,j),)+tail
    for n in (5,6,7):
        full=set(combinations(range(n),2))
        for missing in matchings(list(range(n))):
            adj=graph(n,full-set(missing))
            degree=min(x.bit_count() for x in adj)
            for c in certs:
                if c.d>degree:
                    continue
                closed=[x|1<<i for i,x in enumerate(adj)]
                dom=[0]*(1<<n)
                for S in range(1,1<<n):
                    bit=S&-S
                    dom[S]=dom[S^bit]|closed[bit.bit_length()-1]
                all_v=(1<<n)-1
                gamma=min(S.bit_count() for S,U in enumerate(dom) if U==all_v)
                check(gamma*c.T<=n*c.w)
                if n==6 and len(missing)==3:
                    check(gamma==2 and degree==4)
                for D,U in enumerate(dom):
                    W=all_v^U
                    if not W:
                        continue
                    # Exact V-to-residual map, including complete overlap of blue neighborhoods.
                    ids=list(vertices(W))
                    def remap(mask):
                        return sum(1<<i for i,v in enumerate(ids) if mask&(1<<v))
                    white=tuple(remap(adj[i]) for i in ids)
                    blue=tuple(remap(adj[i]) for i in vertices(U) if adj[i]&W)
                    ok=False
                    for cost in range(1,gamma+1):
                        for A in combinations([i for i in range(n) if not D&(1<<i)],cost):
                            added=dom[sum(1<<i for i in A)]&W
                            if potential_drop(c,white,blue,remap(added))>=cost*c.T:
                                ok=True
                                break
                        if ok:
                            break
                    check(ok,c.d,missing,D)
                    counts["original graph residuals"]+=1


def coincidence_test():
    # Original Claim F's particular pair can genuinely miss its required drop.
    # Whites 0,1 form the edge, 2 is the common isolate. Each of three other
    # neighbors of 2 has a fresh partner on a disjoint white edge. The six other
    # incidences at 0,1 each use a B3 with two fresh white partners.
    adj=components(('p',2),('p',1),*(('p',2),)*15)
    blues=[5,6]
    for j in range(3):
        blues.append(4 | 1<<(3+2*j))
    for j in range(6):
        blues.append((1<<(j//3)) | 1<<(9+4*j) | 1<<(11+4*j))
    blue=padded(5,adj,blues,1)
    old=certificate(5,105,35,14,17,19,21,23)
    U=dominated(adj,blue,(),(0,1))
    check(U==7 and potential_drop(old,adj,blue,U)==160)
    counts["explicit shared-isolate witnesses"]+=1


def main():
    for c in certs:
        algebra(c)
        terminal_tests(c)
        head_tests(c)
        finish_graphs(c)
    for k,n in ((3,8),(4,9),(4,11),(4,12)):
        diameter_exceptions(k,n)
    original_graphs()
    coincidence_test()
    check(certs[0].w/certs[0].T<F(4,11))
    check(certs[1].w/certs[1].T<F(33,100)<F(1,3))
    check(certs[2].w/certs[2].T<F(127,418) and certs[2].w/certs[2].T>F(3,10))
    check(max(F((71*n+5)//200,n) for n in range(5,45))<=F(16,45))
    check(F(71*45+5,200*45)==F(16,45))
    for label,count in counts.items():
        print(f"{label}: {count}")
    print("PASS")


if __name__=="__main__":
    main()
