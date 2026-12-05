# Domination in graphs of minimum degree four, five and six

## Result and comparisons

For every finite simple graph on $n$ vertices the following bounds hold. Each row has an independent certificate. The proof below also applies to disconnected graphs, with no additive term and no restriction on the order.

| Minimum degree at least | Bound proved here for $\gamma(G)/n$ when $n>0$ | Decimal | Comparison |
|---|---:|---:|---|
| 4 | $133/369$ | 0.360434 | Below the published $4/11$. The 2022 conference announcement implies a stronger $16/45$ for the full class. |
| 5 | $1019/3104$ | 0.328286 | Below Bujtás’s $1/3$, and below $33/100$. |
| 6 | $121/400$ | 0.302500 | Below Bujtás–Henning’s $127/418$. The $3/10$ target remains open here. |

The five- and six-degree comparisons are against the published universal bounds located for this report. These are research results awaiting independent review. The proof uses the residual potential framework from Bujtás. Its main changes are a pair of white moves at distance three, a separate treatment of small regular white components, and a choice at each isolated white vertex that can cover a white edge for free. The last choice works even if both ends use the same isolated vertex. [Bujtás, degree five](https://arxiv.org/abs/1912.13499), [Bujtás and Henning, degree six](https://doi.org/10.1016/j.disc.2021.112449), [Bujtás and Henning, 2025 comparison](https://doi.org/10.1016/j.disc.2025.114424).

For degree four, Bujtás announced $\gamma\le(71n+5)/200$ for connected graphs of minimum degree four. At $n\ge45$ this is at most $16n/45$, with equality of the two numerical expressions at 45. For $5\le n<45$, direct integer division gives $\lfloor(71n+5)/200\rfloor\le16n/45$. Components of higher minimum degree satisfy the degree-five row above. Summing proves the indicated implication of the announcement, without needing its unpublished proof for any result below. Henning and Yeo also cite the zero-additive $71/200$ bound for **4-regular** graphs as their Theorem 4. Our degree-four row does not improve either the announcement's implied full-class bound or that regular-graph coefficient. [Sohn and Yuan](https://doi.org/10.4134/JKMS.2009.46.4.759), [Bujtás, conference abstract](https://www.9ccgt.agh.edu.pl/rytro2022/abstracts/2022/Bujtas.pdf), [Henning and Yeo, 2026](https://doi.org/10.1002/jgt.70013).

## 1. Potential and accounting

Fix a row $d$ and a set $D$ already selected. Write $W=V\setminus N[D]$. A vertex outside $W$ with at least one neighbor in $W$ is blue. All other dominated vertices are red. Write $d_W(v)=|N(v)\cap W|$. Every neighbor of a white vertex is either white or blue. In particular a white vertex of white degree $i$ has at least $d-i$ blue neighbors. A blue or white vertex eligible for a move lies outside $D$.

Assign each white vertex weight $w$, each blue vertex weight $b_{\min(d,d_W(v))}$, and each red vertex zero. Write $b_0=0$ and extend $b_j=b_d$ for $j>d$. Let $F(D)$ be the sum. The integer units are as follows.

| $d$ | $T$ | $w$ | $b_1$ | $b_2$ | $b_3$ | $b_4$ | $b_5$ | $b_6$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4 | 369 | 133 | 59 | 68 | 76 | 84 | | |
| 5 | 6208 | 2038 | 834 | 995 | 1116 | 1226 | 1336 | |
| 6 | 528000 | 159720 | 61380 | 74760 | 85060 | 93395 | 99329 | 105263 |

For $1\le j\le d$, put $p_j=\min_{1\le i\le j}(b_i-b_{i-1})$. All weights are nonnegative, nondecreasing in blue degree and at most $w$. A blue vertex of degree at most $j$ losing $l$ white neighbors contributes at least $lp_j$, by telescoping. This pays for *incidences*, including several at the same blue vertex. When using two different lower rates for incidences at one vertex, each assigned rate must be valid for that vertex's initial degree. In the proof each higher rate is assigned only to blue vertices with the indicated smaller initial cap.

For a move $A$, let $U=W\cap N[A]$. Its exact drop is
$$
 |U|w-\sum_{y\in U}b_{|N(y)\cap(W\setminus U)|}
 +\sum_{y\ {\rm originally\ blue}}\big(b_{d_W(y)}-b_{|N(y)\cap(W\setminus U)|}\big).
$$
Thus edges between newly dominated whites can only improve an upper bound on their remaining degrees. A selected blue contributes its full weight and must be omitted from incidence counts that pay for its neighbors. These facts apply throughout, including when outside neighborhoods overlap.

Call a nonempty move good if its drop is at least $T|A|$. We prove that any state with a white vertex has a good move. Initially $F(\varnothing)=wn$. A good move strictly decreases the nonnegative potential and increases $D$. At termination $F=0$, $D$ dominates $G$, and $T|D|\le wn$. This gives all three constants. The empty graph satisfies the corresponding unnormalized inequalities as well.

## 2. Reduction to white paths and cycles

Suppose no good move is available. If a white vertex has at least $d+1$ white neighbors, selecting it drops at least $w+(d+1)(w-b_d)\ge T$. Hence the maximum white degree among whites is at most $d$.

Proceed through $k=d,d-1,\dots,2$, assuming all white degrees of whites are at most $k$. For $k<d$, first exclude a blue vertex of white degree at least $j=k+2$. At the first such stage $j=d+1$ its degree can exceed $j$. At subsequent stages the preceding blue-degree bound makes its degree exactly $j$. Select that blue vertex. Each of its white neighbors finishes with at most $k$ white neighbors and has at least $d-k-1$ other original blue neighbors. With $t'=0$ for $j>d$, and $t'=p_j$ otherwise, the drop is at least
$$
 b_j+j(w-b_k)+j(d-k-1)t'\ \ge T.
$$
At $k=2$ this leaves the desired maximum blue degree three. For every $k\ge3$ we must still exclude a white vertex of degree $k$.

Put $t=0$ at $k=d$, and $t=p_{k+1}$ otherwise. A move at a white vertex of degree $k$ always earns at least
$$
 S=(k+1)w-kb_{k-1}+(k+1)(d-k)t.
$$
The center turns red. Each white neighbor loses the center, and each of the $k+1$ vertices has at least $d-k$ blue neighbors. Write $e=b_{k-1}-b_{k-2}$.

* If a degree-$k$ vertex has a white neighbor of degree at most $k-1$, its singleton earns $S+e+t$. That neighbor contributes an extra blue incidence and finishes at degree at most $k-2$.
* Otherwise every white component containing a degree-$k$ vertex is $k$-regular, by propagation along white edges. If such a component contains a triangle, selecting one of its vertices earns $S+2e$. Two distinct neighbors each lose another white neighbor.
* In a triangle-free such component of diameter at least three, take a shortest path $v,a,y,u$ of length three. Select $v$, then $u$. After the first move $u$ still has all $k$ white neighbors. Its neighbor $y$ has lost $a$. The old white $a$ is now blue, has degree at most $k-1$, and is still adjacent to white $y$. On the second move use $p_{k-1}$ on this incidence, over and above $d-k$ other blue incidences at $y$. Thus the two moves together earn $2S+e+p_{k-1}$. The post-first-move blue cap used by $S$ is valid because newly blue vertices have degree at most $k-1$. The four path vertices are distinct, the two closed white neighborhoods of its endpoints are disjoint, and additional cross-edges only lower the remaining degrees. If the blue $a$ also meets another neighbor of $u$, the incidence rule in Section 1 covers both.

For reference, the three slacks, after subtracting $T,T,2T$ respectively, are below. Entries within a cell are ordered by decreasing $k=d,\ldots,3$.

| $d$ | Mixed degree | Triangle | Distance three |
|---:|---|---|---|
| 4 | 0, 8 | 8, 9 | 0, 0 |
| 5 | 0, 299, 110 | 110, 310, 161 | 0, 378, 0 |
| 6 | 0, 13218, 5934, 8335 | 5934, 15619, 10300, 13380 | 0, 14568, 0, 0 |

### Regular components of diameter at most two

Let $H$ be one remaining triangle-free regular white component, of order $m$. Adjacent vertices have closed neighborhoods whose union has size $2k$, and a radius-two ball contains at most $1+k^2$ vertices. Thus $2k\le m\le k^2+1$, and $km$ is even. Each pair of vertices of $H$ can be dominated by one vertex. Also $N_H(v)$ dominates $H$, at cost $k$.

For a second bound start with an adjacent pair. For any remaining set of $z>0$ vertices, some closed neighborhood meets it in at least $\lceil (k+1)z/m\rceil$ vertices, by counting incidences with the $m$ closed neighborhoods. The pair property guarantees at least $\min(z,2)$ as well. Start at $z=m-2k$ and count one step for each replacement
$$
 z\gets z-\min\{z,\max(2,\lceil(k+1)z/m\rceil)\}.
$$
The recurrence is monotone as a bound on the number left, even if a choice covers more than required. Let $h$ be the smaller of $k$ and two plus this step count. Dominating all of $H$ earns at least $mU$, where $U=w+(d-k)t$. Each covered white turns red because it has no other white neighbor outside $H$.

The following are the only exceptions to using this recurrence and testing $mU\ge hT$.

1. At $(k,m)=(3,8),(4,12)$, some nonadjacent pair has exactly one common neighbor. Indeed for any root the $k(k-1)$ paths of length two ending away from the root distribute over $m-k-1$ nonneighbors, each hit at least once, and $k(k-1)<2(m-k-1)$. Such a pair covers $2k+1$ vertices. At $(3,8)$ this leaves one. At $(4,12)$ cover two of the remaining three by one more vertex. If one vertex remains white, at most its $k$ original white neighbors in $H$ keep weight, at most $b_1$ apiece. If all are covered the same lower estimate holds. The drop is at least $(m-1)U-kb_1\ge(k-1)T$.
2. At $(4,9)$ no such component exists. For an edge $uv$, write $A=N(u)\setminus\{v\}$, $B=N(v)\setminus\{u\}$. These are independent disjoint triples. The ninth vertex $x$ has all four neighbors in $A\cup B$. Counting edges from $A$ to $B$ from both sides shows $x$ has two neighbors in each side and there are seven edges between the triples. The four pairs between those two pairs of neighbors of $x$ must all be absent. At most five edges can remain, a contradiction.
3. At $(4,11)$ some nonadjacent pair has just one common neighbor. Otherwise every nonadjacent pair has exactly two, since each root sends $12$ length-two paths to six nonneighbors. Fix a root and label each of its six nonneighbors by the pair of its four neighbors adjacent to it. The six labels are all different because each pair of root neighbors has just one common neighbor besides the root. Two labels can be adjacent only if disjoint, to avoid a triangle. Each label has only one disjoint label, whereas its vertex needs two more neighbors. This proves the assertion. The pair covers nine vertices, and the remaining two can be covered by one vertex. Use $h=3$.

For clarity, the complete ordinary finite arithmetic test is the following recurrence in integer or rational arithmetic. It has no graph enumeration dependency.

```text
for each row d and k = 3,...,d:
    U = w + (d-k)t
    for m = 2k,...,k*k+1 with km even:
        if (k,m) == (4,9): continue
        if (k,m) is (3,8) or (4,12): check (m-1)U-k*b1 >= (k-1)T
        otherwise: compute h above (3 for (4,11)) and check m*U >= h*T
```

All checks pass with the displayed weights. This finishes the descending induction. In the rest of the proof the white graph has maximum degree two and all original blues have at most three white neighbors.

## 3. Local reductions at white degree at most two

Paths and cycles are components **in the induced white graph**. A white isolate is a $P_1$. A special blue is a degree-two blue with a white isolate as a neighbor. In this section and the next all stated degree classes refer to the current residual state before the proposed move.

| Configuration | Move | Lower bound on drop | Cost |
|---|---|---|---:|
| Path with at least three vertices | Second vertex from one end | $3w-b_1+(3d-5)p_3$ | 1 |
| A degree-three blue touches a white isolate | That blue | $b_3+3w-2b_2+(3d-7)p_3$ | 1 |
| A degree-two blue touches two isolates, after the previous exclusion | That blue | $b_2+2w+2(d-1)p_2$ | 1 |
| A special blue touches a cycle of length $L=4,7$ | That blue and $(L-1)/3$ white vertices | $b_2+(L+1)w+(d-1)p_2+(L(d-2)-1)p_3$ | $(L+2)/3$ |
| At least $r=\lceil d/2\rceil$ special blues join the same isolate and the same $P_2$ endpoint | One of these blues | $2w-b_1+rb_2+(d-r)p_2+(d-1-r)p_3$ | 1 |

Every listed bound is at least cost times $T$. Here are the details that justify the counts.

* On the path the first three white vertices are distinct. The first two turn red, the third has at most one remaining white neighbor. Their original white degrees are at most $1,2,2$.
* The blue of degree three has three distinct white neighbors. The chosen isolate turns red, and the other two finish at degree at most two, even if they are adjacent or are themselves isolates. Their blue incidences apart from the chosen blue total at least $(d-1)+2(d-3)$.
* In the two-isolate move the two white neighbors are distinct. All their original blue neighbors have degree at most two after the preceding exclusion. Besides the selected blue there are $2(d-1)$ incidences, counting a shared neighbor twice at rate $p_2$.
* For the cycle move label its vertices $0,\ldots,L-1$ with the special adjacent to 0. Its other white neighbor is the isolate, outside the cycle. Select the special and vertices $2,5,\ldots,L-2$. Their closed neighborhoods cover vertices $1,\ldots,L-1$. All cycle vertices and the isolate turn red. At the isolate count $d-1$ other incidences at rate $p_2$, and on the cycle $L(d-2)-1$ at rate $p_3$. A blue counted at both has initial degree at most two.
* For the parallel case fix exactly $r$ distinct blues joining $x$ to the same endpoint $y$. Selecting one dominates $x,y$, and all $r$ blues turn red. The other endpoint of the $P_2$ remains white and $y$ finishes at weight $b_1$. After removing these $r$ blues from the count there are $d-r$ incidences at $x$ and $d-1-r$ at $y$. Any additional parallel blue can pay for both. In particular this argument never requires distinct isolates on opposite ends.

Consequently, if no good move exists, the only path components are $P_1,P_2$. Each special has exactly one isolated neighbor, none touches a $C_4$ or $C_7$, and there are at most $r-1$ special blues joining a specified isolate to a specified edge endpoint.

### Extra square reductions for $d=4$

Write $L$ for a cycle length. A cycle can be dominated with $\lceil L/3\rceil$ vertices by taking centers of consecutive blocks of three and covering any remaining block. For $L\ge3$ outside $\{4,7\}$, $\lceil L/3\rceil/L\le2/5$. This follows by checking $3,5,6,8,9,10$, and observing that adding three vertices and one choice preserves the inequality. Here $w+2p_3=149\ge 2T/5$. Selecting the cycle cover earns at least $L(w+2p_3)$. Thus only $C_4,C_7$ remain at $d=4$.

Let a blue of degree three touch a square. If it hits the square exactly once, select the blue and the white vertex opposite that hit. This covers the square plus two distinct outside whites, each finishing at degree at most two. The six whites have at least twelve original blue incidences. Discount the selected blue's three incidences. The drop is at least $b_3+6w-2b_2+9p_3\ge2T$.

If all three hits lie on the square, selecting just the blue covers three whites. The middle of their three-vertex path becomes red, and the other two finish at degree at most one. Excluding the selected blue leaves at least three incidences. The drop is at least $b_3+3w-2b_1+3p_3\ge T$.

If there are two hits and the third is a $P_2$ endpoint, select the blue and the square vertex opposite either hit. That opposite vertex may itself be the second hit. It is still a valid distinct **choice** from the blue, and the whole square is covered in either case. The endpoint finishes at degree at most one. The five whites have $4\cdot2+3$ or more blue incidences, three belonging to the selected blue. The drop is at least $b_3+5w-b_1+8p_3\ge2T$.

The third hit cannot be an isolate by Section 3, or another square because it would be a single hit on that square. Thus **every remaining degree-three blue on a square meets that square twice and a $C_7$ once**.

## 4. Finishing all remaining components

We give a distribution on sets that dominate every remaining white vertex. Its expected size is at most $F(D)/T$, so at least one of the finitely many sets has size at most $F(D)/T$. That entire set is a good move. Randomness is only a counting device in this finite argument.

At each isolate mark any $d$ distinct adjacent blues. Each such blue is a leaf or a special and belongs to just one isolate. Independently at each isolate select one of its $d$ marked blues uniformly. Every isolate is covered with one choice. Complete each cycle using its own white vertices as above. For each $P_2$ add one endpoint unless both endpoints were already covered. The white sets of the components are disjoint and the selected blues are distinct. Every white is now dominated.

Distribute the initial blue weights as follows. Keep every white's weight on its own component. Write $g=b_3/3$, $h=b_2-b_1$, so $0\le h\le g\le\min(b_1,b_2/2)$.

* A blue leaf gives $b_1$ to its sole neighbor. A marked special gives $b_1$ to its isolate and $h$ to its other neighbor. An unmarked special gives its full $b_2$ to its nonisolated neighbor.
* A nonspecial blue of degree two or three splits its weight equally, with the following sole modification for $d=4$. A degree-three blue meeting a square gives $a=103/4$ to each of its two square neighbors and $b_3-2a$ to its heptagon neighbor. We have $g\le a\le\min(b_1,b_2/2)$ and $0\le b_3-2a\le g$.

These rules conserve the total charge. Every isolate receives at least $w+d b_1\ge T$. When $d=4$, the square and heptagon receive at least $4(w+2a)\ge2T$ and $7(w+2(b_3-2a))\ge3T$. Both types are free of specials. For $d=5,6$, their respective bounds are $4(w+(d-2)g)\ge2T$ and $7(w+(d-2)g)\ge3T$. Every other cycle receives at least $w+(d-2)h\ge2T/5$ per vertex in these two rows, enough by the cycle ratio above.

### Exact calculation at an edge component

Fix its two endpoints and retain any $d-1$ blue incidences at each, permitted by minimum degree. A nonspecial blue meeting both endpoints contributes separately on both incidences under its stated split. The square-specific rule never affects an edge endpoint. Each retained incidence pays at least $g$, except a marked special which pays $h$.

For each distinct isolate $x_i$ represented among the retained marked specials, let $a_i,b_i'$ count these specials at the first and second endpoint. One special has exactly two white neighbors, its isolate and a **single** nonisolated endpoint. Thus the two options at one isolate are disjoint even if they belong to the same white edge. We have
$$
 0\le a_i,b_i'< r,\qquad 1\le a_i+b_i'\le d,\qquad
 \sum a_i\le d-1,\quad \sum b_i'\le d-1 .
$$
Let $s=\sum(a_i+b_i')$. Using only retained options, the probability of hitting both endpoints is
$$
 Q=1-\prod_i(1-a_i/d)-\prod_i(1-b_i'/d)+\prod_i(1-(a_i+b_i')/d).
$$
This is inclusion–exclusion, with independence **between isolates**. A represented isolate can occur on both endpoints or on just one. Further choices omitted by truncation can only increase the chance of covering both. The edge has expected cost at most $1-Q$ and charge at least $2w+sh+(2d-2-s)g$.

The exact minima of $Q$, ordered by $s=0,\ldots,2d-2$, are as follows.

| $d$ | Number of multisets | Minimum probabilities in increasing $s$ |
|---:|---:|---|
| 4 | 30 | $0,0,0,0,7/64,13/64,9/32$ |
| 5 | 245 | $0,0,0,0,0,9/125,18/125,29/125,38/125$ |
| 6 | 598 | $0,0,0,0,0,0,91/1296,91/648,23/108,89/324,53/162$ |

For a reproducible finite derivation, order lexicographically the pairs $(a,b)$ with $0\le a,b<r$ and $1\le a+b\le d$. Start at the empty list with both column sums zero and all three numerators $X,Y,Z$ equal to one. At each list of length $l$ record $1+(Z-X-Y)/d^l$ at the sum of its two column sums. Append every pair no earlier than the previous pair for which each updated column sum is at most $d-1$. Multiply $X,Y,Z$ respectively by $d-a,d-b,d-a-b$. Take the minimum in each column of recorded results. The list length is bounded by $2d-2$, and sorting recovers exactly one list for each possible multiset. The verifier also evaluates the probabilities by a four-state integer count of outcomes.

Substitution of each table entry $Q_s$ gives
$$
 2w+sh+(2d-2-s)g \ \ge\ T(1-Q_s).
$$
Summing the component inequalities shows $F(D)$ is at least $T$ times the expected completion size. Correlations between different edge components do not affect a sum of expectations. This proves the good-move assertion and completes the theorem.

## 5. The shared-isolate trap and reproducibility

In the two-special move in Claim F of the supplied preprint, let the two endpoints be $u,v$ and let both special blues lead to the same white isolate $x$. The two blues must be distinct because each has exactly two white neighbors, including its isolate. The move covers exactly three whites. Here is a realizable example where the proposed pair falls strictly short of the old target.

Start the white graph with $uv$ and $x$. Give $x$ three further degree-two blues, each with a fresh partner on a fresh white edge. At each of $u,v$ put three further degree-three blues, each with two fresh partners on different fresh white edges. Add private blue leaves as needed to bring the remaining white vertices to degree five. Selecting the original two specials turns $x,u,v$ red. Among the original blues, the two selected ones disappear, three degree-two blues lose one neighbor each, and six degree-three blues lose one each. In the preprint's units the drop is exactly $3(35)+2(17)+3(17-14)+6(19-17)=160$, below the required $210$. The witness diagnoses the proposed move. Other good moves can exist in this graph. The present theorem uses the parallel-special reduction and the joint probability calculation in place of Claims F and L. [Bujtás, arXiv v2](https://arxiv.org/abs/1912.13499v2).

Every synthetic residual state used in the move tests can be realized in a finite graph of minimum degree at least $d$. Keep its white edges and blue-to-white incidences, add a red clique of size $d+1$, join each blue to the whole clique, and select the clique. The white degree deficits were filled before this step. This makes exactly the designated whites undominated, and each designated blue has a white neighbor.

Run **python3 verify_r1.py** in this directory. The standard-library program checks the move and discharge inequalities with exact fractions, and recomputes potential differences on concrete graphs in integer certificate units. It additionally checks choice probabilities with a separate four-outcome count. On the recorded run it printed **PASS** in 3.02 seconds.

| Finite check | Count |
|---|---:|
| Move inequalities, including each admissible order in the diameter-two recurrence | 140 |
| All feasible edge-component profiles | 873 |
| Concrete residual move tests | 26,005 |
| Terminal graph tests | 4,521 |
| Rooted triangle-free diameter-two instances checked in the four exceptional parameter pairs | 9,192 |
| Nonterminal original-graph residual tests on orders 5–7 | 3,027 |
| Explicit old-weight shared-isolate witness | 1 |

The finite graph families include arbitrary additional blue supports on the small test motifs, repeated and overlapping supports, edges among neighbors of the chosen vertex, opposite and adjacent hits on a square, two edge components drawing on the same pair of isolates, hypercubes, complete bipartite components, and every labeled $K_6$ minus a matching including a perfect matching. The exceptional-graph generator fixes a root, enumerates all possible neighbor sets between its first and second layers up to permutations of the first layer, and fills in all triangle-free second-layer edges allowed by the required degrees. Counts refer to test instances and can include isomorphic graphs. The arguments in Sections 1–4 cover arbitrary remaining orders and arbitrary overlaps.
