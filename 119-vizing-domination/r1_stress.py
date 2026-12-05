"""Numerical falsification of the R1 inequalities on actual product dominating sets."""
from fractions import Fraction as F
from itertools import combinations
from functools import lru_cache
import random
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def union(values):
    result = 0
    for value in values:
        result |= value
    return result

def masks(graph):
    graph = nx.convert_node_labels_to_integers(graph)
    return tuple((1 << v) | union(1 << u for u in graph[v]) for v in graph)

@lru_cache(maxsize=2048)
def opt(G, demand=None, packing=False):
    n = len(G)
    full = (1 << n) - 1
    demand = full if demand is None else demand
    if not demand:
        return 0
    active = list(bits(demand))
    if n <= 16 and (not packing or len(active) <= 16):
        for size in (range(len(active), -1, -1) if packing else range(n + 1)):
            for choice in combinations(active if packing else range(n), size):
                if packing:
                    seen = 0
                    for v in choice:
                        if seen & G[v]:
                            break
                        seen |= G[v]
                    else:
                        return sum(1 << v for v in choice)
                elif union(G[v] for v in choice) & demand == demand:
                    return sum(1 << v for v in choice)
    matrix = np.array([[int(bool(G[j] & (1 << i))) for j in range(n)] for i in range(n)])
    if packing:
        cost = -np.ones(len(active))
        rule = LinearConstraint(matrix[:, active], -np.inf, 1)
    else:
        cost = np.ones(n)
        rule = LinearConstraint(matrix[active], 1, np.inf)
    solution = milp(cost, integrality=np.ones(len(cost)), constraints=rule, bounds=Bounds(0, 1),
                    options={'mip_rel_gap': 0.0})
    assert solution.success
    chosen = [active[i] if packing else i for i in range(len(cost)) if solution.x[i] > 0.5]
    assert abs(abs(solution.fun) - len(chosen)) < 1e-6
    return sum(1 << v for v in chosen)

def dom(G):
    return opt(G).bit_count()

def rho(G):
    return opt(G, packing=True).bit_count()

def trans(rows, size):
    cols = [0] * size
    for g, row in enumerate(rows):
        for h in bits(row):
            cols[h] |= 1 << g
    return cols

def covered(G, vertices):
    return union(G[v] for v in bits(vertices))

def packing_core(G, S):
    # A maximal disjoint family of pairs with a common witness.
    left = S
    for nb in G:
        while (nb & left).bit_count() >= 2:
            pair = list(bits(nb & left))[:2]
            left ^= (1 << pair[0]) | (1 << pair[1])
    assert all((nb & left).bit_count() <= 1 for nb in G)
    return left

def triple_core(G, S):
    left = S
    for nb in G:
        while (nb & left).bit_count() >= 3:
            three = list(bits(nb & left))[:3]
            left ^= sum(1 << v for v in three)
    assert all((nb & left).bit_count() <= 2 for nb in G)
    return left

def partition(H, W, centers):
    parts = []
    for h in bits(centers):
        part = W & H[h]
        parts.append(part)
        W ^= part
    assert W == 0
    return parts

def census(G, H, rows, P, Q=None):
    k, l, u = dom(G), dom(H), rho(G)
    fullG, fullH = (1 << len(G))-1, (1 << len(H))-1
    delta = covered(H, P)
    W = fullH ^ delta
    Q = opt(H, W) if Q is None else Q
    parts = partition(H, W, Q)
    r, s = P.bit_count(), len(parts)
    a = sum((row & P).bit_count() for row in rows)
    b = sum((row & (delta ^ P)).bit_count() for row in rows)
    w = sum((row & W).bit_count() for row in rows)
    T = [sum(1 << g for g,row in enumerate(rows) if row & part) for part in parts]
    R = [fullG ^ covered(G,t) for t in T]
    Cg = [(row & ~P).bit_count() - sum((rset >> g) & 1 for rset in R) for g,row in enumerate(rows)]
    assert min(Cg, default=0) >= 0
    A, B, C = a+b-r*k, 2*a+b-r*(2*k-u), sum(Cg)
    E = 2*w+sum(x.bit_count() for x in R)-s*(2*k-u)
    assert min(A,B,C,E,r+s-l) >= 0
    assert A+B+C+E == 3*(a+b+w)-r*k-(r+s)*(2*k-u)
    return locals()

def high(G,H,rows):
    cols = trans(rows,len(H))
    P = opt(H,packing=True)
    data = census(G,H,rows,P)
    k,l,u,r,s,A,B,C,b,Cg = [data[i] for i in ('k','l','u','r','s','A','B','C','b','Cg')]
    chosen = []
    bad = [0]*len(G)
    good = [0]*len(G)
    for h in bits(P):
        X = packing_core(G, ((1 << len(G))-1) ^ covered(G, cols[h]))
        chosen.append(X)
        for g in bits(X):
            assert rows[g] & (H[h] ^ (1 << h))
            if H[h] & ~covered(H,rows[g]):
                bad[g] += 1
            else:
                good[g] += 1
        alt = census(H,G,cols,X)
        # Exact alternate-packing mass bound (integer form).
        size = X.bit_count()
        d = sum(row.bit_count() for row in rows)
        assert sum(rows[g].bit_count() for g in bits(X)) >= size*(l-r) - (3*d-2*k*l+k*r-size*l)
    assert sum(u-x.bit_count() for x in chosen) <= B
    assert sum(bad) <= b - sum(x.bit_count() for x in chosen) <= 2*A
    assert all(good[g] <= r+s-l+Cg[g] for g in range(len(G)))
    order = k*l
    x,y = F(u,k),F(r,l)
    delta = r+s-l
    d=sum(row.bit_count() for row in rows)
    e=F(3*d,order)-2
    weighted=sum((good[g]+bad[g])*row.bit_count() for g,row in enumerate(rows))
    assert weighted <= delta*d+(l+delta+r)*C+2*(l+delta)*A
    assert F(weighted,l*order) >= x*y*(1-y)-y*(e+y-x)-(2-y)*F(B,order)
    return sum(bad),sum(good)

def low(G,H,rows):
    data = census(G,H,rows,0)
    k,l,T,R,C = [data[i] for i in ('k','l','T','R','C')]
    d = sum(row.bit_count() for row in rows)
    U = [triple_core(G,subset) for subset in R]
    q = sum((subset.bit_count()-core.bit_count())//3 for subset,core in zip(R,U))
    O = d - sum(t.bit_count() for t in T)
    sigma = 3*d - (2*k-rho(G))*l
    assert C+2*O+q <= sigma
    mass = sum(core.bit_count() for core in U)
    assert mass >= d-3*sigma
    membership = [sum((core >> g) & 1 for core in U) for g in range(len(G))]
    z = [sum((t >> g) & 1 for t in T) for g in range(len(G))]
    for g, row in enumerate(rows):
        deg = row.bit_count()
        assert deg*(membership[g]-z[g]) <= l*(deg-z[g])
        assert (2*l-rho(H)) <= deg + sum(rows[v].bit_count() for v in bits(G[g]))
    Pmass = sum(row.bit_count()*membership[g] for g,row in enumerate(rows))
    assert (2*l-rho(H))*mass <= 2*d*l-Pmass+2*O*l
    assert Pmass <= rho(H)*d+3*(2*l-rho(H))*sigma
    return mass,Pmass,U

def packed_low(G,H,rows):
    data=census(G,H,rows,opt(H,packing=True))
    k,l,u,r,s,A,B,C,E,a,b,w,T,R,Cg=[data[i] for i in
        ('k','l','u','r','s','A','B','C','E','a','b','w','T','R','Cg')]
    M=k*l; x=F(u,k); y=F(r,l); t=F(a+b+w,M); e=3*t-2
    z=F(r+s-l,l); h=F(s,l); eta=e+x-y
    U=[triple_core(G,subset) for subset in R]
    q=sum((subset.bit_count()-core.bit_count())//3 for subset,core in zip(R,U))
    O=w-sum(j.bit_count() for j in T)
    S=F(sum(j.bit_count() for j in U),M)
    assert 2*O+q<=E
    assert S==t-F(a+C+3*q,M) and S>=t-y*(1-x)-3*eta
    weight=0
    for g,row in enumerate(rows):
        v=sum((core>>g)&1 for core in U)
        occupied=sum((j>>g)&1 for j in T)
        b_row=(row & (data['delta'] ^ data['P'])).bit_count()
        rep=(row & data['W']).bit_count()-occupied
        assert F(row.bit_count()*(v-occupied),l)<=(1+z)*(b_row+rep)+h*Cg[g]
        weight+=row.bit_count()*v
    P=F(weight,l*M)
    assert P<=2*h*t-(2-y)*S+2*(1+z)*F(b+O,M)+2*h*F(C,M)
    assert P<=y*(2-y-t+x*y)+F(6*(A+B+C+E),M)+4*z*t
    if t<=1: assert P<=y*(2-y-t+x*y)+6*eta
    return S,P

def check(G,H,rows):
    cols = trans(rows,len(H))
    d = sum(row.bit_count() for row in rows)
    k,l=dom(G),dom(H)
    assert all((1<<len(H))-1 == covered(H,row) | union(rows[v] for v in bits(G[g])) for g,row in enumerate(rows))
    gh = high(G,H,rows)
    hg = high(H,G,cols)
    m,pm,U = low(G,H,rows)
    n,pn,V = low(H,G,cols)
    assert m*n <= 2*(k*pm+l*pn)
    for ui in U:
        for vj in V:
            assert ui.bit_count()*vj.bit_count() <= 2*(sum(rows[g].bit_count() for g in bits(ui))
                                                       +sum(cols[h].bit_count() for h in bits(vj)))
    S1,P1=packed_low(G,H,rows)
    S2,P2=packed_low(H,G,cols)
    assert S1*S2<=2*(P1+P2)
    ratio=F(d,k*l)
    x,y=F(rho(G),k),F(rho(H),l)
    if x>y: x,y=y,x
    e=3*ratio-2
    assert abs(x-y)<=e
    if ratio<=1:
        assert x*y*(1-y) <= e*(2+y+2*e)
        if ratio-y-6*e>=0: assert (ratio-y-6*e)**2<=4*y*(2-ratio)+24*e
    assert ratio >= F(66719,100000)
    return gh[0]+hg[0], gh[1]+hg[1], ratio

def make_D(G,H,rng,kind):
    # Greedy or random-permutation deletion, both evaluated as actual dominating sets.
    n,m = len(G),len(H)
    rowbits=[sum(1 << (x*m) for x in bits(nb)) for nb in G]
    neighborhoods=[(rowbits[g] << h) | (H[h] << (g*m)) for g in range(n) for h in range(m)]
    full=(1<<(n*m))-1
    order=list(range(n*m));rng.shuffle(order)
    if kind=='greedy':
        left=full;chosen=[]
        while left:
            v=max(order,key=lambda x:(neighborhoods[x]&left).bit_count())
            chosen.append(v);left &= ~neighborhoods[v]
    else:
        counts=[nb.bit_count() for nb in neighborhoods];chosen=[]
        for v in order:
            if all(counts[u]>1 for u in bits(neighborhoods[v])):
                for u in bits(neighborhoods[v]): counts[u]-=1
            else: chosen.append(v)
    selected = set(chosen)
    return [sum(1<<h for h in range(m) if g*m+h in selected) for g in range(n)]

def edge_split(m):
    elements=list(combinations(range(m),2))
    blocks=[{i for i,e in enumerate(elements) if a in e} for a in range(m)]
    blocks.extend({i,j} for i,j in combinations(range(len(elements)),2) if set(elements[i]).isdisjoint(elements[j]))
    c=len(elements); graph=nx.Graph()
    graph.add_nodes_from(range(c+len(blocks)))
    graph.add_edges_from(combinations(range(c,c+len(blocks)),2))
    graph.add_edges_from((i,c+j) for j,B in enumerate(blocks) for i in B)
    return graph

def kneser(n,k):
    V=list(combinations(range(n),k));g=nx.Graph();g.add_nodes_from(V)
    g.add_edges_from((a,b) for a,b in combinations(V,2) if set(a).isdisjoint(b))
    return g

def families():
    fano=nx.Graph()
    fano.add_edges_from((i,7+(i+j)%7) for i in range(7) for j in (0,1,3))
    hyperplanes=nx.Graph()
    hyperplanes.add_edges_from((i,15+j) for i in range(1,16) for j in range(1,16) if (i & j).bit_count()%2==0)
    # The 15 points of GQ(2,2) are two-subsets of a six-set. Its 15 lines are perfect matchings.
    doily=nx.Graph()
    edges=list(combinations(range(6),2))
    matchings=[trio for trio in combinations(edges,3) if len(set().union(*trio))==6]
    for j,trio in enumerate(matchings):
        doily.add_edges_from((edges.index(edge),15+j) for edge in trio)
    rng = nx.gnp_random_graph(16,.48,seed=2026)
    return dict(cocktail=nx.complete_multipartite_graph(*([2]*6)),comp_cycle=nx.complement(nx.cycle_graph(13)),
                kneser=kneser(6,2),fano=fano,paley=nx.Graph(nx.paley_graph(13)),cube=nx.hypercube_graph(4),
                cayley=nx.circulant_graph(15,[1,4]),random=rng,
                grid=nx.cartesian_product(nx.cycle_graph(4),nx.path_graph(3)),
                blowup=nx.lexicographic_product(nx.cycle_graph(5),nx.empty_graph(2)),
                split4=edge_split(4),split5=edge_split(5),hyperplanes=hyperplanes,doily=doily)

def frac(G):
    n=len(G)
    a=np.array([[int(bool(G[j] & (1<<i))) for j in range(n)] for i in range(n)])
    res=linprog(np.ones(n),A_ub=-a,b_ub=-np.ones(n),bounds=(0,None),method='highs')
    assert res.success
    return F(res.fun).limit_denominator(100000)

def main():
    rng=random.Random(119)
    atlas=[masks(g) for g in nx.graph_atlas_g() if 1<=len(g)<=4]
    results=[]
    for i,G in enumerate(atlas):
        for H in atlas[i:]:
            prod=masks(nx.cartesian_product(graph_from(G), graph_from(H)))
            dm=opt(prod)
            rows=[(dm >> (g*len(H))) & ((1<<len(H))-1) for g in range(len(G))]
            results.append(check(G,H,rows))
    print('atlas unordered pairs (all nonempty unlabeled factors through order 4), optimal product D:',len(results),
          'minimum ratio:',min(v[2] for v in results),'bad/good incidences:',sum(v[0] for v in results),sum(v[1] for v in results))
    exhaustive=[]
    small=[G for G in atlas if len(G)<=3]
    for i,G in enumerate(small):
        for H in small[i:]:
            m=len(H)
            for mask in range(1,1<<(len(G)*m)):
                rows=[(mask>>(g*m))&((1<<m)-1) for g in range(len(G))]
                if all((1<<m)-1 == covered(H,row) | union(rows[v] for v in bits(G[g])) for g,row in enumerate(rows)):
                    exhaustive.append(check(G,H,rows))
    print('all dominating sets, all unordered nonempty unlabeled factor pairs through order 3:',len(exhaustive),
          'bad/good incidences:',sum(v[0] for v in exhaustive),sum(v[1] for v in exhaustive))
    cases=families()
    graphs=list(map(masks,cases.values()))
    for name,G in zip(cases,graphs):
        print(name, 'n/gamma/rho/gamma_f',len(G),dom(G),rho(G),frac(G))
    family=[]
    for i,G in enumerate(graphs):
        for H in graphs[:i+1]:
            for kind in ('greedy','delete'):
                family.append(check(G,H,make_D(G,H,rng,kind)))
    print('named-family products, two dominating sets per unordered pair:',len(family),'minimum ratio:',min(v[2] for v in family),
          'bad/good incidences:',sum(v[0] for v in family),sum(v[1] for v in family))
    print('all assertions passed')

def graph_from(G):
    graph=nx.Graph();graph.add_nodes_from(range(len(G)))
    graph.add_edges_from((i,j) for i,nb in enumerate(G) for j in bits(nb) if i<j)
    return graph

if __name__=='__main__':
    main()
