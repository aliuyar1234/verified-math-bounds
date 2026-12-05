# Track 156 · Transversals of five- and six-uniform hypergraphs

Round 1 research report, 4 December 2026

## Results

Let a finite hypergraph have $n$ vertices and $m$ indexed edges. Write $\tau$ for the smallest number of vertices that meet every edge. The following bounds hold with no additive term, for arbitrary overlaps, multiplicities and isolated vertices.

| Minimum edge size | Upper bound on $\tau$ | Coefficient when $m=n$ | Published comparison |
|---|---:|---:|---:|
| 5 | $(23373n+11542m)/92625$ | $6983/18525=0.376950067\ldots$ | $2453/6500=0.377384615\ldots$ |
| 6 | $(226387n+112325m)/1012662$ | $56452/168777=0.334476854\ldots$ | $946/2821=0.33534\ldots$ |
| 5, entirely elementary proof | $(369n+176m)/1425$ | $109/285=0.382456140\ldots$ | $17/44=0.386363636\ldots$ in 2015 |

**The same coefficients bound total domination divided by graph order** when the graph has the indicated minimum degree. The improvements over the two stronger published comparisons are exactly $161/370500$ and $58850/68017131$. The six-uniform coefficient exceeds $1/3$ by $193/168777$. The five-uniform conjecture $c_5=4/11$ remains open.

The two strongest estimates use one published bounded-degree theorem each. Sections 2–5 prove the extension from bounded degree to arbitrary finite inputs, including the finite arithmetic certificate. The third row has a self-contained proof, including its bounded-degree base. For a formalization from first principles, the two cited base theorems are additional proof obligations for the first two rows. All three rows are upper bounds. Exact extremal values and absolute publication priority are separate questions.

### 1. Literature and normalization

Dorfling and Henning proved $44\tau\le10n+7m$ in 2015. The 2016 independence theorem of Eustis, Henning and Yeo improved the balanced five-uniform estimate. Its degree-five independence weight is $1-2453/6500$. Henning's survey gives the graph implication explicitly in Theorem 32. We found no stronger published balanced five-uniform estimate in the sources checked. [2015 paper](https://doi.org/10.2989/16073606.2014.981694) · [2016 paper and degree weights](https://pure.uj.ac.za/en/publications/independence-in-5-uniform-hypergraphs/) · [Henning's survey, Theorem 32](https://bibliotekanauki.pl/articles/32313552.pdf#page=12)

For minimum degree six, the 2021 bound was $5138/14145$. Henning and Yeo's 2022 bound was $4549/13299$. Their 2025 Theorems 5 and 6 give $2821\tau\le571n+375m$ and $\gamma_t\le(946/2821)n$. The 2025 paper also studies Tuza's constant $\sup_H\tau(H)/(n(H)+m(H))$. Throughout this report $c_k$ refers to the balanced problem, the supremum of $\tau(H)/n$ over $m=n>0$. These normalizations have different domains and denominators. [2021 primary result](https://www.sciencedirect.com/science/article/pii/S0166218X21002304) · [2022 bound, survey Theorem 33](https://bibliotekanauki.pl/articles/32313552.pdf#page=12) · [2025 paper, Theorems 5 and 6](https://doi.org/10.1016/j.ejc.2025.104201)

### 2. Selecting vertices and paying for degree losses

For now every edge has size exactly $k$. Degrees count indexed occurrences. For $D\le k$, let $w_0=0$ and give a vertex of degree $i\le D$ weight $w_i$. Put $\Phi(H)=\sum_xw_{d(x)}$ and $p_i=w_i-w_{i-1}$. The weights used below have $p_1\ge\cdots\ge p_D>0$.

Selecting $S$ deletes all edges meeting $S$. Residual edges retain all $k$ vertices. Every residual transversal extends by $S$. One may keep selected vertices as isolates for degree-potential calculations. In a second move, suppose $T\subseteq C$ meets every edge meeting $C$. Delete all these edges and spend $|T|$, since $T$ extends any residual transversal. In both moves the cost is covered if it is at most the fall in $\Phi$.

Suppose all degrees are at most $D$ and the desired bound is already proved when they are at most $D-1$. Prove the bound for maximum degree $D$ by induction on the number of edges. Let $X$ be the vertices of degree $D$. Join distinct elements of $X$ if they share an edge. This defines a simple graph $J$. Every $x\in X$ has at most $M=D(k-1)$ distinct hypergraph neighbors in total. Fix a clique threshold $t$, and define

$$
 L=M+1-t,\qquad q=(L+1)/2,\qquad B=\lfloor L/2\rfloor.
$$

Our weights satisfy the payment identity

$$
 w_D+M p_D+q(p_{D-1}-p_D)=1. \tag{1}
$$

**Case A. Repeated neighbors of a single vertex.** For $x\in X$, list the other $k-1$ vertices on each of its $D$ incident edges, with multiplicity. Let $r_x$ be $M$ minus the number of distinct entries. If $r_x\ge q$, select $x$. The first loss at a neighbor costs it at least $p_D$ in weight. Every later loss costs it at least $p_{D-1}$, since its degree has already fallen at least once. Counting each occurrence separately, the potential fall is at least the left side of (1). When this case is unavailable, every $r_x\le B$, by integrality. This includes coincidences from equal indexed edges.

**Case B. Packing when $J$ has no $t$-clique.** Choose a maximum independent set $S$ of $J$, with $s=|S|$ and $N=|X|$. Every vertex outside $S$ in $J$ has a neighbor in $S$. The vertices whose unique $S$-neighbor is $x$ form a clique together with $x$. Indeed, two nonadjacent such vertices could replace $x$ and increase $s$. If $P$ vertices have a unique $S$-neighbor, then $P\le(t-2)s$. There are at least $2(N-s)-P$ and at most $Ms$ edges from $S$ to $X\setminus S$. Hence

$$
 2N\le(M+t)s,\qquad (M+1)s-N\ge qs. \tag{2}
$$

Select all of $S$. Their incident edge lists are disjoint. There are exactly $Ms$ lost incidences at vertices outside $S$. Only the first loss at an initially degree-$D$ vertex can cost less than $p_{D-1}$. There are at most $N-s$ such losses. Therefore at least $(M+1)s-N$ losses cost at least $p_{D-1}$. Equations (1) and (2) give a potential fall of at least $s$. A vertex appearing on many deleted edges contributes its successive marginal losses, each exactly once. The proof also pays whenever the numerical inequality (2) holds in a graph containing a large clique.

**Case C. A $t$-clique.** With Case A unavailable, fix any $t$ vertices forming a clique $C$ in $J$. A *trace* is $e\cap C$ for an indexed edge $e$ meeting $C$. Let $c_j$ be the number of traces of size $j$, and $m_C=\sum_j c_j$. Write $h_e=k-|e\cap C|$ for the number of outside incidences on $e$, and $h=\sum_e h_e=k m_C-Dt$. If the traces have a cover of size at most

$$
                 t w_D+h p_D, \tag{3}
$$

delete all edges meeting $C$. The $t$ vertices lose their entire weight. The outside vertices lose exactly $h$ incidences in total, each worth at least $p_D$. This proves payment, including when outside vertices coincide. Section 3 certifies (3) for every row used here.

Every applied move deletes at least one edge. The empty-edge-list case has $\tau=0$. This finishes the induction, including disconnected inputs, as soon as the base and (3) are proved.

### 3. Finite clique certificate

Every $v\in C$ meets the other $t-1$ clique vertices in its $M$ neighbor slots. Write $e_v=\sum_{e\ni v}h_e$. If $\lambda_{uv}$ is the indexed codegree, the number of repeated *internal* slots at $v$ is

$$
 R_v=\sum_{u\in C\setminus\{v\}}(\lambda_{uv}-1)=L-e_v.
$$

Consequently $0\le R_v\le B$, every trace size is at least $\max(1,k-L)$, and all admissible profiles satisfy

$$
 \sum_j j c_j=Dt,\qquad \sum_j j(k-j)c_j\le tL. \tag{4}
$$

The following number bounds $\sum_v R_v$ from above for every realizable profile:

$$
 R=\min\left(tL-\sum_j jc_j(k-j),\
 tB-\sum_j jc_j\max(0,k-j-L+B)\right). \tag{5}
$$

Indeed $R_v\le B-\max(0,e_v-(L-B))$. For nonnegative $a_i$ and $b\ge0$, $\max(0,\sum_i a_i-b)\ge\sum_i\max(0,a_i-b)$. If at least one term on the right is positive, summing only those $a_i$ proves this directly. Apply this inequality to the incident holes $h_e$ at $v$ and sum over $v$.

**Starting with one trace.** For any $j$ with $c_j>0$, some size-$j$ trace $F$ satisfies

$$
 P(F):=\sum_{\{u,v\}\subseteq F}(\lambda_{uv}-1)
 \ \le\ P_j=\min\left(\left\lfloor jB/2\right\rfloor,\
 \left\lfloor (B+1)R/(2c_j)\right\rfloor\right).
$$

The first bound follows by summing $R_v$ over the vertices of $F$ and dividing by two. For the second, sum $P(F)$ over the indexed $j$-traces. A pair of codegree $\lambda$ occurs on at most $\lambda\le B+1$ of these traces. All pair excesses sum to $\frac12\sum_v R_v$.

Select the $j$ vertices of such an $F$. Count the indexed edges they meet starting from $jD$ incidences. The source edge of $F$ contributes $j-1$ excess incidences. Each other edge meeting $F$ in $a\ge1$ vertices contributes $a-1\le\binom a2$ excess incidences. Summing these binomial coefficients over other edges gives exactly $P(F)$. Thus we hit at least $H_j=\max(1,j(D-1)+1-P_j)$ indexed edges. This argument also counts another edge with the identical trace correctly.

**Finishing from sizes alone.** Let $A$ be a sorted list of positive sizes. Suppose at most $b\le |A|$ traces survive on $u$ available vertices and the sorted surviving sizes dominate the initial segment of $A$ of their length, entry by entry. With exactly $a\le b$ traces, their total sizes are at least $\sum_{i=1}^{a}\min(A_i,u)$. Some vertex hits at least the ceiling of this sum divided by $u$. The integer function

$$
 a\longmapsto a-\left\lceil\frac{\sum_{i=1}^a\min(A_i,u)}u\right\rceil
$$

is nondecreasing. Adding one entry increases the ceiling by at most one. After the greedy choice replace $b$ by this function evaluated at $b$, and $u$ by $u-1$. The surviving traces retain their sizes. The remaining sorted list continues to dominate the same lower bounds. With $b>0$, the bound decreases by at least one. Call the number of choices so computed $G(A,u)$ when initialized with $b=|A|$. The empty list costs zero. For all calls in the certificate the recurrence reaches zero before needing a step with $u=0$.

For a profile, form the sorted list $A$ with $c_j$ copies of $j$. One upper bound is $G(A,t)$. For each $j$ with $c_j>0$, remove one $j$ from $A$, keep the smallest $\max(0,m_C-H_j)$ remaining entries to obtain $A_j$, and use the alternative $j+G(A_j,t-j)$. Any actual residual of that size or smaller dominates this prefix, since we already accounted for the chosen source occurrence. Let $U$ be the minimum over these alternatives. It is an upper bound on a trace cover, with the construction selecting only clique vertices.

Here is the finite arithmetic certificate for $U\le t w_D+h p_D$. Each row enumerates all solutions of (4) with the stated minimum trace size. The last column is the exact minimum of $t w_D+h p_D-U$, including profiles that need never arise.

| Weights | $k$ | $D$ | $t$ | $q$ | Profiles | Minimum surplus |
|---|---:|---:|---:|---:|---:|---:|
| Elementary five | 5 | 4 | 14 | 2 | 30 | $3/35$ |
| Elementary five | 5 | 5 | 18 | 2 | 58 | $423/665$ |
| Five | 5 | 5 | 18 | 2 | 58 | $3348/6175$ |
| Six | 6 | 5 | 22 | $5/2$ | 281 | $418/423$ |
| Six | 6 | 6 | 27 | $5/2$ | 576 | $4198/56259$ |

The following recurrence enumerates the table without a solver. The verifier implements this recurrence, (5), and both bounds defining $U$.

1. Start at size $j=1$ with remaining incidences $I=Dt$ and remaining slot budget $A=tL$.
2. For $j<k$, take each integer $z$ from zero through $\min(\lfloor I/j\rfloor,\lfloor A/[j(k-j)]\rfloor)$. If $k-j>L$, take only zero. Record $c_j=z$ and recurse on $j+1,I-jz,A-j(k-j)z$.
3. At $j=k$, accept exactly when $k$ divides $I$ and set $c_k=I/k$. Compute $h=k\sum c_i-Dt$, the cover bound $U$, and the surplus.

Every vector yielded satisfies (4). Conversely, the next entry of any solution of (4) is in the enumerated interval at each step. This makes the table an exhaustive finite proof for hypergraphs of every order.

### 4. Weights and bounded-degree bases

| Degree $i$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Elementary five | 0 | $1/5$ | $9/35$ | $11/35$ | $37/105$ | $109/285$ | |
| Five | 0 | $1/5$ | $9/35$ | $4/13$ | $26/75$ | $6983/18525$ | |
| Six | 0 | $5/28$ | $2/9$ | $16/63$ | $2/7$ | $926/2961$ | $56452/168777$ |

The marginal weights are positive and nonincreasing in every row. At each lifting step from Section 3, solving (1) gives

$$
 w_D=w_{D-1}+
 \frac{1-w_{D-1}-q(w_{D-1}-w_{D-2})}{M+1-q}.
$$

**Elementary five, degrees at most two.** For an arbitrary 5-uniform hypergraph with maximum degree at most two, form a loopless multigraph $K$ on the $m$ indexed hyperedges. Each degree-two vertex contributes one edge joining the two distinct indices containing it. Different vertices can give parallel edges. Write $n_i$ for the number of degree-$i$ vertices. Then $|E(K)|=n_2$, $\Delta(K)\le5$ and $5m=n_1+2n_2$. Let $\nu$ be the size of a maximum matching of $K$. Picking shared vertices for matched pairs and one vertex for each unmatched hyperedge gives $\tau\le m-\nu$. Conversely, given a transversal, assign each indexed hyperedge to one selected vertex it contains. The selected vertices with two assignments give disjoint pairs, hence a matching. This proves $\tau=m-\nu$.

We prove $|E(K)|\le7\nu$ for every loopless multigraph of maximum degree at most five. If $u,v$ are joined by at least three parallel edges, delete both endpoints. This removes at most $5+5-3=7$ edges, and a matching of the residual extends by $uv$. Induct on the vertex count. It remains to handle maximum multiplicity at most two. Fix a maximum matching. The unmatched vertices are independent. For a matched pair $u,v$, let $h$ count incidences from its endpoints to unmatched vertices. If only one endpoint has an unmatched neighbor, then $h\le4$ because its matched edge uses one position. If both do, their unmatched neighbors must be the same single vertex, since two distinct neighbors would replace this matched edge by two. Multiplicity at most two again gives $h\le4$. If neither does, $h=0$. Charge $(d(u)+d(v)+h)/2\le7$ to the pair. Summing counts every edge once, including all parallel copies. This proves the matching estimate and therefore

$$
 \tau\le m-n_2/7=n_1/5+(9/35)n_2.
$$

**Elementary five, degree three.** Select any degree-three vertex. Its twelve other incidences, regardless of overlap, each lose weight at least $p_3=2/35$. The total loss is at least $11/35+12(2/35)=1$. Induct on the edge count down to the degree-two base. Sections 2 and 3 lift through degrees four and five using the first two certificate rows. This proves the elementary degree potential entirely within this report.

**Five, published degree-four input.** For connected simple 5-uniform hypergraphs of maximum degree at most four, the degree-four theorem of Eustis, Henning and Yeo, expressed through $\tau=n-\alpha$, gives

$$
 \tau \ \le\ \tfrac15 n_1+
  \left(\tfrac14+\tfrac1{260}\right)n_2+
  \left(\tfrac3{10}+\tfrac2{260}\right)n_3+
  \left(\tfrac7{20}-\tfrac1{300}\right)n_4
$$

with one exceptional isomorphism type among connected hypergraphs with edges. Here $\alpha$ is the largest size of a vertex set containing no edge. Its complement meets every edge, proving the conversion. [Published theorem with coefficients](https://pure.uj.ac.za/en/publications/independence-in-5-uniform-hypergraphs/)

The exceptional type can be identified directly from uniqueness. Take disjoint groups $A,B,C,P$ of sizes $3,2,2,1$, respectively, with edges $A\cup B,A\cup C,B\cup C\cup P$. Their common intersection is empty, while one point of $A$ and one of $B$ hit all three. Hence $\tau=2$, $n_1=1,n_2=7$. The displayed right side is strictly less than two. This identifies the exception and the slightly larger weight $9/35$ pays for it exactly. For every other component the table dominates the published coefficients. Isolates cost zero. If parallel edges occur, first discard extra copies to apply the theorem. The transversal number stays the same and each vertex weight only decreases upon discarding copies. Add the component bounds. We obtain the stated potential for every input of maximum degree at most four. The third certificate row lifts it to degree five.

For comparison, their published general degree-sequence theorem assigns the same first four weights and assigns $2453/6500$ at degree five. Applying it on components of maximum degree exactly five, and using the preceding base on the other components, gives a potential on all inputs of maximum degree at most five. Section 5 with that old terminal weight yields the explicit prior consequence $\tau\le(8218n+4047m)/32500$, including the balanced coefficient $2453/6500$. The improvement in the first row comes from the new degree-five step. [Eustis, Henning and Yeo, general degree-sequence theorem](https://pure.uj.ac.za/en/publications/independence-in-5-uniform-hypergraphs/)

**Six, published degree-four input.** Henning and Yeo's 2025 Theorem 2 gives, for 6-uniform hypergraphs of maximum degree at most four,

$$
 28\tau\le4n+6m+2\,\mathrm{sb}(H)+\mathrm{sb}^{1}(H).
$$

Here $\mathrm{sb}$ counts components consisting of three edges formed by taking the three pairwise unions of three disjoint triples. The term $\mathrm{sb}^{1}$ is the maximum number of vertex-disjoint such subhypergraphs that become components after deleting one edge. See also their proof of Corollary 14 for the degree-count comparison. [Theorem 2 and Corollary 14](https://findresearcher.sdu.dk/ws/portalfiles/portal/292254822/1-s2.0-S0195669825000897-main.pdf)

Handle isolated vertices separately. A component of the displayed three-edge type has nine degree-two vertices and transversal number two, so $9w_2=2$ pays for it. In any other connected component with edges, $\mathrm{sb}=0$. Each of the nine vertices of a subhypergraph counted by $\mathrm{sb}^{1}$ has degree two or three, since all its additional incidences must be on the one deleted edge. Each therefore contributes at least one unit to $2n_2+n_3$. The counted vertex sets are disjoint, giving $9\,\mathrm{sb}^{1}\le2n_2+n_3$. Substituting this and $6m=\sum_i i n_i$ yields
$$
 28\tau\le 5n_1+(6+2/9)n_2+(7+1/9)n_3+8n_4,
$$
which gives the six-uniform weights through degree four. Sum over components. Deduplication is also available exactly as in the five-uniform argument. The fourth and fifth certificate rows lift this base through degrees five and six.

### 5. All degrees, arbitrary edge sizes, and graphs

Write $c=w_k$, $b=(1-c)/k$, and $a=c-b$ in each row. Direct substitution yields $a,b>0$ and

$$
 w_i\le a+\frac{bi}{k}\quad(0\le i\le k),\qquad
 a+b=c,\qquad a+(k+1)b=1.
$$

For example, the first inequality follows from equality at $i=k$ and $p_k\ge b/k$, since all earlier increments are at least $p_k$. When all degrees are at most $k$, summing the inequality gives $\tau\le an+bm$ by $\sum d(x)=km$. Otherwise take a vertex of degree $d\ge k+1$, select it, remove that vertex and its $d$ indexed edges, and retain every other vertex. The residual has $n-1$ vertices and $m-d$ edges. Induction on $n$ gives $\tau\le1+a(n-1)+b(m-d)\le an+bm$. An edgeless hypergraph satisfies the bound even when $n=0$. This gives exactly the three affine inequalities in the first table. They improve the stated balanced coefficients. The slopes differ, so for other densities one can take the smaller of the applicable affine bounds.

For any finite hypergraph whose edge sizes are at least $k$, choose an arbitrary $k$-subset of each indexed edge, keeping all vertices and all indices. Any transversal of the shrunk instance hits the original edges. Coinciding chosen subsets are permitted. This proves every result above for the specified minimum edge size. This initial shrinking operation creates only $k$-edges. Internal trace families in Section 3 are covered on their own vertex set and never passed to a uniform bounded-degree theorem.

For a finite simple undirected graph $G$, put one edge $N_G(v)$ on the vertex set $V(G)$ for each vertex $v$. A set $T$ hits all these edges exactly when every vertex, including each member of $T$, has a neighbor in $T$. Thus $\tau=\gamma_t(G)$ for this indexed hypergraph, including when two open neighborhoods coincide. It has $m=n$. Hence

$$
 \delta(G)\ge5\ \Longrightarrow\ 18525\,\gamma_t(G)\le6983\,n,\qquad
 \delta(G)\ge6\ \Longrightarrow\ 168777\,\gamma_t(G)\le56452\,n.
$$

The elementary proof gives $285\,\gamma_t(G)\le109\,n$ for minimum degree at least five. The empty graph satisfies all three inequalities directly. No symmetry-specific strengthening is needed.

### 6. Extremal examples and verification

For $p=11$, take the eleven translates of $\{1,3,4,5,9\}$ in $\mathbb Z_{11}$. For $p=13$, take the translates of $\{1,3,4,9,10,12\}$ in $\mathbb Z_{13}$. The exact subset search checks that each hypergraph and its dual has transversal number four. The two sides of the bipartite incidence graph impose the two separate hitting conditions, so the corresponding graph requires eight vertices for total domination. In particular the five-uniform lower bound is $4/11$, and the six-uniform graph lower bound is $4/13$. [Thomassé and Yeo](https://doi.org/10.1007/s00493-007-2020-3) · [Henning and Yeo, six-uniform example](https://doi.org/10.1016/j.ejc.2025.104201)

Run **python3 verify_r1.py** in this directory. The script uses the Python standard library. All weights, ceilings, gaps and comparisons use exact integers or fractions. The proof uses the exhaustive profile calculation in Section 3. Separate finite-instance tests exercise the implementation and the overlap-sensitive steps.

- All 1,003 profile-row evaluations have nonnegative surplus. An independent calculation enumerating sizes in descending order and maximizing explicitly over all smaller surviving edge counts reproduced all five counts and exact minima. This count includes the same 58 five-uniform profiles evaluated with two different sets of weights.
- The verifier checks 13,914 small uniform instances. The exhaustive families include all multiplicities from zero through two on the $k$-subsets of $k+1$ vertices, all multisets of up to three $k$-edges on $k+2$ vertices, and four indexed edges with all admissible pair multiplicities through three and private padding. Additional cases include maximal overlaps, extra isolates, disjoint unions, the degree-four base exceptions, randomized enlargements, and both residue constructions.
- The direct checks use an exact minimum transversal computed independently of the potential. For the elementary terminal they also compute a maximum matching independently. They verify the costs of 3,286 repeated-neighbor choices, 1,146 packings, and 2,114 high-degree test cases. The finite-plane tests check 3,150 concrete dense-clique completions, with distinct source edges, coinciding outside neighbors, and split outside vertices.
- For 3,638 graph inputs, the verifier compares open-neighborhood hitting with total domination computed by taking unions of neighborhoods from the selected side. This includes complete bipartite graphs with repeated open neighborhoods, all eligible graphs on six and seven labeled vertices, and all eligible eight-vertex graphs obtained from the complete graph by deleting up to three edges.

The final timed run printed **PASS** in 17.63 seconds. The strong degree-four base theorems are cited mathematical inputs. Finite tests exercise their interface and exceptional components. The elementary five-uniform row has no external theorem dependency.
