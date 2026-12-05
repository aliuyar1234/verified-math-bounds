# A proposed universal improvement for domination in Cartesian products

**Theorem.** For all finite simple graphs,
\[
  \gamma(G\square H)\ \ge\ \frac{66719}{100000}\,\gamma(G)\gamma(H).
\]
The increase over \(2/3\) is exactly \(157/300000\). The proof below actually excludes equality at the displayed constant for nonempty factors. The argument uses the leftover sets from both factors. This manuscript awaits independent mathematical review.

## 1. Notation and an exact budget for the counts

Write \(N[v]\) for a vertex and its neighbors and \(N[X]=\bigcup_{v\in X}N[v]\). A set dominates a demand set if its closed neighborhood contains that set. Write \(\gamma_F(S)\) for the least size of such a set in \(F\), and \(\gamma(F)=\gamma_F(V(F))\). A *packing* is a set whose vertices have pairwise disjoint closed neighborhoods. Write \(\rho(F)\) for its largest size. Any dominating set must assign a different dominator to each member of a packing, so \(\rho(F)\le\gamma(F)\).

If a factor has no vertices the theorem holds with both sides zero. Henceforth put
\[
 k=\gamma(G),\quad l=\gamma(H),\quad M=kl,\quad u=\rho(G),\quad v=\rho(H),
 \qquad x=u/k,\quad y=v/l.
\]
Let \(D\) be any dominating set in \(G\square H\), let \(d=|D|\), and set \(t=d/M,\ e=3t-2\). A token is one vertex of \(D\). The row \(g\) contains the set \(D_g=\{h:(g,h)\in D\}\) of size \(d_g\). The column \(h\) contains the set \(D^h=\{g:(g,h)\in D\}\). The defining property used throughout is that \((g,h)\) is dominated either by a token in column \(h\) whose row is in \(N_G[g]\), or by a token in row \(g\) whose column is in \(N_H[h]\).

We use one elementary pairing procedure repeatedly. In a demand set \(S\), remove disjoint pairs, each sharing a possible dominator, until no further pair is available. The surviving set \(X\) is a packing. One witness per removed pair and one vertex per survivor dominate \(S\), giving
\[
 2\gamma_F(S)\le |S|+|X|\le |S|+\rho(F). \tag{1}
\]

Choose **any** packing \(P\) of \(H\), of size \(r\). Its closed neighborhoods are disjoint. Set \(W=V(H)\setminus N_H[P]\) and choose \(s=\gamma_H(W)\) centers dominating \(W\). Assign each vertex of \(W\) to a center that dominates it, forming parts \(\pi_1,\ldots,\pi_s\). Write \(\delta=r+s-l\ge0\), since both sets of centers together dominate \(H\). Write \(a,b,w\) for the numbers of tokens with column in \(P,N_H[P]\setminus P,W\), respectively. For each leftover part let
\[
 T_i=\{g:D_g\cap\pi_i\ne\varnothing\},\qquad R_i=V(G)\setminus N_G[T_i].
\]
Every \(g\in R_i\) must dominate the whole of \(\pi_i\) from its own row. No token above \(P\) can help with this, since \(\pi_i\subseteq W\). Write \(m_g=|\{i:g\in R_i\}|\). The row tokens outside \(P\), together with the original centers of the other \(s-m_g\) parts, dominate \(W\). The definition of \(s\) gives
\[
 C_g=|D_g\setminus P|-m_g\ge0,\qquad
 C=\sum_g C_g=b+w-\sum_i|R_i|. \tag{2}
\]

Introduce three more nonnegative quantities:
\[
 A=a+b-rk,\qquad B=2a+b-r(2k-u),\qquad E=2w+\sum_i|R_i|-s(2k-u).
\]
Here are their justifications.

* For \(h\in P\), the row coordinates of all tokens above \(N_H[h]\) dominate \(G\). Apply product domination to \((g,h)\) for every \(g\). Summing over the disjoint neighborhoods proves \(A\ge0\).
* Set \(Z_h=D^h\), \(S_h=V(G)\setminus N_G[Z_h]\), and let \(b_h\) count tokens above \(N_H(h)\), the open neighborhood. Every \(g\in S_h\) has such a token in its own row. In particular \(|S_h|\le b_h\). Apply (1) to \(S_h\) and call its surviving packing \(X_h\), of size \(u_h\). The sets \(Z_h\) and a cover of \(S_h\) dominate \(G\), so \(2k\le2|Z_h|+b_h+u_h\). Summing proves the stronger fact
\[
                 \sum_{h\in P}(u-u_h)\le B. \tag{3}
\]
* The analogous argument on \(R_i\) gives \(2k\le2|T_i|+|R_i|+u\). Since \(\sum_i|T_i|\le w\), this proves \(E\ge0\).

Expansion of these four quantities gives the exact identity
\[
 A+B+C+E=3d-rk-(r+s)(2k-u). \tag{4}
\]
For a maximum packing \(r=v\), this is
\[
 (A+B+C+E)/M+(2-x)\delta/l=e+x-y. \tag{5}
\]
Using (5) in both orientations gives \(e\ge |x-y|\), in particular \(t\ge2/3\). Also \(t\ge y\) because \(a+b\ge vk\), and \(t\ge x\) by symmetry. Equations (2)–(5) retain the separate losses from the partition argument of Aliabadi and Krop. The rest of the proof uses information about actual rows that these four totals discard.

## 2. Crossing sparse leftover sets

Take a maximum packing \(P\) of \(H\). Put \(z=\delta/l\), \(f=s/l=1-y+z\), and \(\eta=e+x-y\). We have \(0\le f\le1\), since any dominating set of \(H\) also dominates \(W\). Let \(O=w-\sum_i|T_i|\) count repetitions of a row within a leftover part. For each \(R_i\), remove triples having a common dominator, three vertices at a time, until no such triple remains. Call the number removed in triples \(3q_i\), and the rest \(U_i\). Every closed neighborhood of \(G\) contains at most two vertices of \(U_i\). Cover the deleted triples with \(q_i\) vertices and apply (1) to \(U_i\). Then
\[
 2k\le2|T_i|+2q_i+|U_i|+u=2|T_i|+|R_i|+u-q_i.
\]
Write \(q=\sum_i q_i\) and \(S=M^{-1}\sum_i|U_i|\). Summation gives \(2O+q\le E\). Equations (2) and (5), and the identity \(a=y(1-x)M+B-A\), therefore give
\[
 S=t-(a+C+3q)/M\ \ge\ t-y(1-x)-3\eta. \tag{6}
\]
Indeed, \(B-A+C+3q\le3(A+B+C+E)\le3\eta M\).

For row \(g\), put \(p_g=|\{i:g\in U_i\}|/l\) and \(z_g=|\{i:g\in T_i\}|\). Write \(b_g\) for its tokens in \(N_H[P]\setminus P\) and \(o_g=|D_g\cap W|-z_g\). Then \(\sum b_g=b\), \(\sum o_g=O\), and (2) implies \(lp_g\le m_g\le z_g+o_g+b_g\). We also have \(p_g\le f\) and \(d_g=m_g+C_g+|D_g\cap P|\le l+\delta+C_g\). Consequently
\[
       d_g(p_g-z_g/l)\le (1+z)(b_g+o_g)+f C_g. \tag{7}
\]
If the left factor in parentheses is nonpositive the inequality is immediate. Otherwise truncate \(d_g\) at \(l+\delta\), bound the parenthesis by \((b_g+o_g)/l\) for the truncated term and by \(f\) for the excess term.

For each row \(g\), every column outside \(N_H[D_g]\) needs a token in that column at an open neighbor of \(g\). Apply (1) to those columns and add the \(d_g\) row vertices. This gives
\[
 2l-v\le 2d_g+\sum_{a\in N_G(g)}d_a=d_g+\sum_{a\in N_G[g]}d_a. \tag{8}
\]
Sum (8) over \(g\in U_i\), then sum over \(i\) and divide by \(l\). For a token in row \(g\), the contribution from the last sum involves \(l^{-1}\sum_i|N_G[g]\cap U_i|\), which is at most \(2(f-z_g/l)\). Each intersection has size at most two, and it is empty when \(g\in T_i\), because \(U_i\subseteq V(G)\setminus N_G[T_i]\). Define \(P_G=M^{-1}\sum_g d_g p_g\). Rewriting \(2(f-z_g/l)+p_g=2f-p_g+2(p_g-z_g/l)\) and applying (7) gives
\[
  P_G\le 2ft-(2-y)S+2(1+z)(b+O)/M+2fC/M. \tag{9a}
\]

Hereafter assume \(t\le1\); larger values already imply the theorem. We claim
\[
                   P_G\le y(2-y-t+xy)+6\eta. \tag{9b}
\]
To see this, substitute into (9a) the exact identities \(S=t-(a+C+3q)/M\), \(a=y(1-x)M+B-A\), \(b=xyM+2A-B\), and \(f=1-y+z\). The terms independent of \(A,B,C,q,O,z\) sum to \(y(2-y-t+xy)\). The remaining terms, retaining \(f\) in the coefficient of \(C\), are
\[
 2zt+2z(b+O)/M+
 \big[(2+y)A-yB+(2-y+2f)C+3(2-y)q+2O\big]/M.
\]
Since \(b+O\le b+w\le d\), the first two terms total at most \(4zt\). The bracket is at most \(6(A+B+C+E)\), using \(2O+q\le E\). Finally \(4zt\le6(2-x)z\) as \(t\le1\). Equation (5) now gives (9b).

Repeat the construction with the factors reversed. This gives cores \(V_j\subseteq V(H)\), normalized total size \(S'=M^{-1}\sum_j|V_j|\ge t-x(1-y)-3(e+y-x)\), and \(P_H\le x(2-x-t+xy)+6(e+y-x)\). Pad the two lists with empty sets to lengths \(l,k\) respectively. For fixed \(i,j\), a token with column in \(V_j\) can cover at most two vertices of \(U_i\times V_j\) along its column. A token with row in \(U_i\) can cover at most two along its row. Every vertex of the rectangle must be covered. Averaging over the \(lk\) pairs and dividing by \(M\) gives
\[
                           SS'\le2(P_G+P_H). \tag{10}
\]
In particular, orient the factors so that \(x\le y\). Since \(|x-y|\le e\), both \(S,S'\) are at least \(t-y-6e\). In (9b) use \(-y+xy\le0\) and its reverse. The two error terms add to \(12e\). Consequently, whenever \(t-y-6e\ge0\),
\[
                    (t-y-6e)^2\le4y(2-t)+24e. \tag{11}
\]
This estimate addresses small packing numbers.

## 3. Exchanging the packing that defines the partition

Take a maximum packing \(P\) in \(H\), so \(r=v\), and use the packings \(X_h\subseteq S_h\) from (3). An incidence means a pair \((g,h)\) with \(h\in P\) and \(g\in X_h\). Call it good when \(N_H[h]\subseteq N_H[D_g]\), and bad otherwise.

**Counting the bad incidences.** Each \(g\in X_h\) has a token above \(N_H(h)\) in row \(g\), because \(g\in S_h\). Reserve one such token for each incidence. If the incidence is bad, choose \(h'\in N_H[h]\setminus N_H[D_g]\). We have \(h'\ne h\), since the reserved token dominates \(h\) in row \(g\). The vertex \((g,h')\) therefore needs a token \((g',h')\) with \(g'\in N_G(g)\). This token is unreserved: \(g'\notin X_h\), since \(X_h\) is a packing containing \(g\). It cannot certify two bad incidences for the same \(h\), since the closed neighborhoods of the different \(g\in X_h\) are disjoint. For different \(h\), the column blocks are disjoint. Hence the number of bad incidences is at most
\[
 b-\sum_h u_h\le b-ru+B=2A. \tag{12}
\]
The last identity follows from the definitions of \(A,B\).

**Counting good incidences within a row.** Let \(j_g\) be the number of good incidences in row \(g\). The set consisting of \(D_g\setminus P\), the original centers of the \(s-m_g\) uncredited leftover parts, and the \(r-j_g\) original packing centers of the other packing blocks dominates \(H\). Indeed, (2) already accounts for all leftover parts. In a good block, row \(g\) dominates the entire block. The token at its center \(h\) is absent because \(g\in S_h\). Other members of \(P\) have closed neighborhoods disjoint from this block, so deleting them from the row cannot harm its coverage. Thus
\[
 l\le |D_g\setminus P|+(s-m_g)+(r-j_g),\qquad j_g\le\delta+C_g. \tag{13}
\]
We also have \(d_g\le l+\delta+C_g\), since \(d_g=m_g+C_g+|D_g\cap P|\le s+C_g+r\).

Let \(J=\sum_{h\in P}\sum_{g\in X_h}d_g\) weight each incidence by its row size. Truncate these weights at \(l+\delta\). Each row occurs in at most \(r\) incidences and each truncation removes at most \(C_g\), so the total removed weight is at most \(rC\). By (13) the truncated good weight is at most \(\delta d+(l+\delta)C\). By (12) the truncated bad weight is at most \(2(l+\delta)A\). Altogether
\[
               J\le\delta d+(l+\delta+r)C+2(l+\delta)A. \tag{14}
\]

**A lower bound for the same weight.** For each \(h\), apply (4) with the factors reversed and with the particular packing \(X_h\) in \(G\). Denote the resulting budget quantities by primes. Its center mass is \(a'=\sum_{g\in X_h}d_g\), and the definitions give \(a'=u_h(l-v)+B'-A'\). Since the new number of centers is at least \(k\), (4) gives
\[
 A'\le 3d-u_h l-k(2l-v)=(e+y-u_h/k)M.
\]
Put \(F=M^{-1}\sum_h(u-u_h)\), so \(F\le B/M\) by (3). We have \(\sum_h u_h/M=xy-F\). Summing the bound for \(a'\), dividing by \(lM\), and simplifying gives
\[
 J/(lM)\ge xy(1-y)-y(e+y-x)-(2-y)F
          \ge xy(1-y)-y(e+y-x)-(2-y)B/M. \tag{15}
\]

Assume \(t\le1\), and put \(z=\delta/l\). Combining (14) and (15), using \(1+z+y\le2(1+z)\) and \(2-y\le2(1+z)\), gives
\[
 xy(1-y)\le y(e+y-x)+zt+2(1+z)(A+B+C)/M.
\]
By (5), \((A+B+C)/M\le e+x-y-(2-x)z\). The coefficient \(t-2(1+z)(2-x)\) is nonpositive. We may choose the orientation so that \(x\le y\); then (5) gives \(0\le z\le e\). It follows that
\[
 \begin{aligned}
 xy(1-y)&\le y(e+y-x)+2(1+z)(e+x-y)\\
        &=(2+y+2z)e+(2+2z-y)(x-y)\\
        &\le (2+y+2e)e.
 \end{aligned} \tag{16}
\]
Any near equality in the aggregate bound must thus have small packing ratios. This conclusion comes from applying the partition argument again to packings generated by the actual columns of the product dominating set.

## 4. An explicit constant

Suppose \(t\le T=66719/100000\). Set \(E_0=157/100000\), \(p=597/10000\), and orient the factors so that \(x\le y\). By (5), \(2/3\le t\le T\), \(0\le e\le E_0\), \(y-e\le x\le y\le t\).

1. If \(y\le p\), the left side of (11) is at least \([2/3-p-6E_0]^2\), with positive bracket. Its right side is at most \(4p(2-2/3)+24E_0\). The lower bound exceeds the upper bound by \(345241/351562500>0\).
2. If \(p\le y\le1/2\), (16) gives \(y(y-E_0)(1-y)/(2+y+2E_0)\le E_0\). Here \(y/(2+y+2E_0)\) increases, as does \((y-E_0)(1-y)\), whose derivative is \(1+E_0-2y>0\). At \(p\) the numerator already exceeds \(E_0(2+p+2E_0)\) by \(245216483/10000000000000>0\).
3. If \(1/2\le y\le T\), the left side of (16) is at least \((1/2)(1/2-E_0)(1-T)\). The right side is at most \(E_0(2+T+2E_0)\). The difference is \(1574976521/20000000000>0\).

These cases exhaust the possibilities. Consequently \(d>TM\). Taking \(D\) minimum proves the theorem.

## 5. Hard examples, sharp local estimates, and the limit of the final calculation

A single-part approach faces a genuine obstruction. Here is an explicit family for which (1) is exact on large demands, the packing number is one, and the fractional-to-integral domination ratio tends to one half.

More generally, fix \(a=2\) or \(3\) and \(m\ge 2a+1\). Form a split graph \(F_{m,a}\) as follows. Its independent vertices are the \(a\)-subsets of an \(m\)-set, called elements. The other vertices form a clique of centers. There is one star center for each ground point, incident with the elements containing that point. For every unordered pair of disjoint elements there is one more center incident with those two elements. Incidences are the only edges between the clique and the independent set.

* Any two elements have a common center. Intersecting elements share a star and disjoint ones have a pair center. Any center and element have a common closed neighbor, since the centers form a clique and the element has a star. Thus \(\rho=1\).
* A selected element can be replaced by an incident star without losing any dominated vertex. If a cover uses \(m-j\) stars, then \(\binom ja\) elements miss them, and each other selected center covers at most two of these. Its cost is at least \(m-j+\lceil\binom ja/2\rceil\). For \(j<a\) this is at least \(m-a+1\). At \(j=a\) it equals \(m-a+1\). After that, each increment of \(j\) adds \(\binom j{a-1}\ge2\) elements, so the lower bound cannot decrease. Any \(m-a+1\) stars dominate the graph, proving \(\gamma=m-a+1\).
* Give the stars weight \(1/a\). This is a fractional dominating set of weight \(m/a\). Conversely, assign each element weight \(1/\binom{m-1}{a-1}\), and every center weight zero. Each closed neighborhood sees total weight at most one, and the total is \(m/a\). Multiplying the covering inequalities by these latter weights and summing proves \(\gamma_f=m/a\).
* For \(a=2\), the \(m\) edges of a Hamilton cycle form an integer packing of capacity two per neighborhood. For \(a=3\) and \(3\mid m\), take a partition into consecutive triples on cyclic ground points, and the same partition shifted one place. These \(2m/3\) distinct elements have capacity two. Any integral packing of capacity two has weight at most \(2m/a\) by the fractional cover above. Hence \(\rho^{\{2\}}=2m/a\) in these cases. The \(a=2\) examples realize \(\rho^{\{2\}}/\gamma\to1\) and \(\gamma_f/\gamma\to1/2\). The \(a=3\) examples have \(\gamma_f/\gamma\to1/3\).
* For \(a=2\), take an odd number \(s\) of successive edges in the Hamilton cycle, with \(s\) the largest odd integer at most \(2(m-1)/3\). No center covers more than two of them, and any pair can be covered together. For this demand \(U\), \(\gamma_F(U)=(s+1)/2=(|U|+\rho)/2\). For \(a=3\), drop one triple from the two partitions to get the same odd-cardinality equality. These examples rule out a uniform coefficient saving on every hard single demand.

These demands can occur simultaneously as the two residual cores in an actual product. In \(F_{m,a}^2\), take the element \(b\) of the last \(a\) ground points and choose the cores as above avoiding \(b\) (drop \(b\) from the first triple partition). Then \(b\notin N[U]\). Select all tokens except those in
\[
 (N[U]\times\{b\})\ \cup\ (\{b\}\times N[U]).
\]
A missing vertex in the first strip is dominated in its row by a token above a center incident with \(b\), since that row is different from \(b\) and only the column \(b\) is absent from it. The reversed statement covers the second strip. Above column \(b\) the row projection is \(V(F)\setminus N[U]\). Its uncovered set is exactly \(U\). Indeed, all elements outside \(U\) belong to the projection, and a pair center on two disjoint elements outside \(U\) belongs to the projection and dominates the entire clique. Such a pair exists in every instance tested: there is an element outside \(U\) and it has \(\binom{m-a}{a}>|U|\) disjoint partners. No member of the projection can dominate a vertex of \(U\). Choosing the first \(m-a+1\) ground points as the minimum star cover and assigning each element to its least ground point makes \(\{b\}\) the final part (assign all centers to the first star). Hence \(U\) really is an \(R_i\) from Section 2 in each orientation if the initial packing consists of star 0. Its neighborhood takes all centers and the elements containing 0. The remaining elements have a minimum cover by the next \(m-a\) stars: the same lower count on the remaining ground points applies, with all pair centers still covering at most two elements. Assigning by the least remaining point again leaves the singleton last part. The certificate script checks these examples explicitly or by exact counts over the two strips. These are dense product dominating sets; their purpose is to test the residual structure.

**Where the constant stops.** At \(t=417/625=0.66720\) and \(x=583/10000,\ y=599/10000\), both final necessary conditions (11) and (16) hold. The right side minus the left is respectively \(49359/100000000\) and \(17970983/1000000000000\). Thus optimizing just these two scalar inequalities can improve 0.66719 by at most 0.00001. This is a feasible point of the scalar relaxation. No graph attaining that ratio is asserted. An advance to \(3/4\) or to 1 would require retaining information lost before (11) or (16), or using different inequalities. In particular (10) counts two possible contributions per token without tracking their overlap, and (14) bounds good and bad incidences separately. Graphs with an edgeless factor attain the ratio 1, so a universal constant exceeding 1 is impossible.

## 6. Reproducible checks

The proof in Sections 1–4 uses counting and rational arithmetic. The experiments below separately try to falsify the identities and inequalities on actual graphs. The exhaustive test uses every unlabeled nonempty graph of order at most four, including disconnected graphs, and one optimal product dominating set for each unordered pair. It also checks **every** dominating set for factors of order at most three. The larger suite uses a greedily constructed dominating set and a randomly ordered minimal dominating set for each unordered pair of 14 named graphs. For these larger products, the reported ratios concern the constructed sets. They are upper bounds for the product optima. The program checks product domination independently before testing the inequalities. Factor covers and packings are obtained by enumeration or by requiring an optimal MILP solve at zero relative gap. The reported fractional parameters are numerical LP values reconstructed as rationals. The second script uses integer and rational arithmetic only.

In the output, the Fano example is the incidence graph of the projective plane of order two. The hyperplane example is point–hyperplane incidence in projective 3-space over the field of order two. The doily is the incidence graph of the generalized quadrangle of order two. The Kneser example is \(KG(6,2)\); its vertices are also the points of that quadrangle. The random and both domination-construction orders have fixed seeds in the script.

The graph suite ran with Python 3.13.13, NetworkX 3.7, NumPy 2.5.5 and SciPy 1.18.1. The following command reproduces that environment.

```sh
uv run --python 3.13.13 --with networkx==3.7 --with numpy==2.5.5 --with scipy==1.18.1 python -u r1_stress.py
```

Exact output of the final graph suite:

```text
atlas unordered pairs (all nonempty unlabeled factors through order 4), optimal product D: 171 minimum ratio: 1 bad/good incidences: 0 113
all dominating sets, all unordered nonempty unlabeled factor pairs through order 3: 2530 bad/good incidences: 100 1229
cocktail n/gamma/rho/gamma_f 12 2 1 12/11
comp_cycle n/gamma/rho/gamma_f 13 2 1 13/11
kneser n/gamma/rho/gamma_f 15 3 1 15/7
fano n/gamma/rho/gamma_f 14 4 2 7/2
paley n/gamma/rho/gamma_f 13 3 1 13/7
cube n/gamma/rho/gamma_f 16 4 2 16/5
cayley n/gamma/rho/gamma_f 15 4 2 3
random n/gamma/rho/gamma_f 16 3 2 8/3
grid n/gamma/rho/gamma_f 12 3 2 20/7
blowup n/gamma/rho/gamma_f 10 3 1 2
split4 n/gamma/rho/gamma_f 13 3 1 2
split5 n/gamma/rho/gamma_f 30 4 1 5/2
hyperplanes n/gamma/rho/gamma_f 30 6 2 15/4
doily n/gamma/rho/gamma_f 30 9 6 15/2
named-family products, two dominating sets per unordered pair: 210 minimum ratio: 5/3 bad/good incidences: 271 149
all assertions passed
```

Run the arithmetic and hard-family suite:

```sh
python3 r1_certificates.py
```

Exact output:

```text
exact scalar margins (low, middle, high): 345241/351562500 245216483/10000000000000 1574976521/20000000000
scalar witness (t,x,y), slacks low/high: 417/625 583/10000 599/10000 49359/100000000 17970983/1000000000000
m n gamma rho rho2 gamma_f |U| gamma(U) |D| check
5 30 4 1 5 5/2 1 1 888 explicit
8 246 7 1 8 4 3 2 60414 explicit
12 1563 11 1 12 6 7 4 2442339 symbolic
32 108408 31 1 32 16 19 10 11752278162 symbolic
101 12253926 100 1 101 101/2 65 33 150158701786616 symbolic
1001 124750376751 1000 1 1001 1001/2 665 333 15562656499515778747241 symbolic
symbolic product counts, arity/m/n/gamma/|core|/|D|
2 8 246 7 3 60414
2 32 108408 31 19 11752278162
2 101 12253926 100 65 150158701786616
2 1001 124750376751 1000 665 15562656499515778747241
3 9 933 7 5 870273
3 30 5941840 28 19 35305462474658
3 99 11205449508 97 65 125562098676318871368
3 999 13599642757645008 997 665 184950283135566317800011789713568
```

“Explicit” checks the actual closed neighborhoods, both residual sets and every product vertex. “Symbolic” counts whole classes of vertices in the specified graph using the displayed construction. The final eight rows also check the unnormalized budget, weighted incidence estimates and crossed-core estimates directly on these product certificates. The largest finite graph has more than \(10^{16}\) vertices in one factor; its vertices were counted by formula.

Development runs used smaller subsets of the final suite. The first graph run had the same atlas line and the same parameter lines through `split5`, followed by `named-family products, two dominating sets per unordered pair: 156 minimum ratio: 5/3 bad/good incidences: 116 88` and `all assertions passed`. The next run gave the final graph output with the exhaustive order-three line omitted. The initial arithmetic run gave the three preliminary margins listed below and the six arity-two rows; its earlier, looser scalar witness line was `scalar witness (t,x=y), slacks low/high: 1667/2500 3/200 611591/25000000 116939/200000000`. An intermediate run of the eight symbolic checks had the same graph counts and verified the preliminary bound 0.666700. Its endpoint margins were 1741297/900000000, 46711/31250000000 and 16608329/200000000. Its scalar witness was (666701/1000000, 29/2000, 29/2000), with slacks 17909599/15625000000 and 313343/1000000000000. Retaining the packing blocks in Section 2 gives the stronger final output above. Adding these stronger checks to the graph suite left its printed output identical.

## References and attribution

The partition framework, its original aggregate bound, and the distinction between half-integral packing and fractional domination are from Mohsen Aliabadi and Elliot Krop. Section 1 gives the counting details needed here. [A 2/3 Bound for Vizing’s Conjecture, v3](https://arxiv.org/abs/2607.01109v3)

The pair estimate and higher-capacity packing approach also appear in Raphael Steiner's work. [A constant-factor step towards Vizing's conjecture](https://arxiv.org/abs/2606.14414)

Mika Han's Theorem 6.1 provided a useful related idea for Section 3: a whole packing block dominated from a row can replace its center. Han assumes the packing belongs to a minimum dominating set. Equations (12)–(16) here retain the excess number of centers and control its row-weighted cost by applying the partition budget to the extracted packings in the other factor. [Three results on Vizing’s conjecture, Section 6](https://zenodo.org/records/24539624)
