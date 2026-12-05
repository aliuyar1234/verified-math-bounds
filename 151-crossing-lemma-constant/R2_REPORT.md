# The Crossing Lemma below 1/27

Round 2 research report, 4 December 2026.

**Theorem.** Let $G$ be a finite simple graph on $n\ge1$ vertices with $m$ edges. Each row gives
$$
                 \operatorname{cr}(G)\ \ge\ \frac{1}{D}\frac{m^3}{n^2}.
$$
All the decimals in the two columns are exact rationals rounded in the safe direction.

| If $m/n\ge$ | $D$ | Proof |
|---:|---:|---|
| 7.34 | 26.99 | Six marked crossings |
| **7.369** | **26.98** | At the original Round 1 threshold |
| 7.57 | 26.96 | Six marked crossings |
| 20 | 26.584 | Random edge ordering |
| 78 | 26.432 | Random edge ordering |
| 309 | 26.4212 | Random edge ordering |
| 463 | 26.4199 | Edge ordering and vertex integrality |
| **772** | **26.41971** | Edge ordering and vertex integrality |

The low-threshold proof improves the upper bound for a simple 5-plane drawing to **$160(n-2)/23$**, about $6.95652(n-2)$. The second sampling argument also gives an independent way through $1/27$. Using **only the published inequality** $X\ge5m-(203/9)n$ as its graph-theoretic input, it gives **$D=26.908$ for $m\ge18n$**. Combining the same published inequality with the published 5-plane cap of seven gives $D=26.575$ for $m\ge194n$. Both conclusions use published graph-theoretic inputs independently of the H-block refinement and Conjecture 5.7. [Büngener–Kaufmann](https://jgaa.info/index.php/jgaa/article/view/3000) · [Büngener–Franz–Kaufmann–Pfister, Theorems 7 and 17](https://doi.org/10.4230/LIPIcs.GD.2026.33)

The GD 2026 theorem gives $648/17689>1/27.3$ for $m\ge7.39n$. Round 1 gives $10000/271081=1/27.1081$ for $m\ge7.369n$. Thus the second row increases the coefficient at the **same threshold** and also covers the entire GD range. The exact ratios of the second-row coefficient to the GD and R1 coefficients are $23275/23004$ and $271081/269800$, respectively. The last row has a higher linear density requirement. It still applies when $m/n^2\to0$, including the midrange $n\ll m\ll n^2$. Montaron obtained larger coefficients under hypotheses on $m/n^2$, for example $1/25$ when $m/n^2>0.291$ and $n>22$. These are different ranges. The results here are research proofs with reproducible certificates. The literature comparison does not certify external priority or peer review. [GD 2026](https://doi.org/10.4230/LIPIcs.GD.2026.33) · [Montaron](https://doi.org/10.1002/jgt.20090)

Version history matters for the density comparison. BFKP v1 announced $340/49$ and a crossing denominator of $27.19$. The revised v3 and proceedings state $7$ and $27.3$. The $160/23$ cap here improves the proceedings bound. The smaller number in v1 is not an input. [First preprint](https://arxiv.org/abs/2505.24364v1) · [Revised preprint](https://arxiv.org/abs/2505.24364v3)

## 1. Six witnesses for an edge

Write $X(D)$ for the crossing count of a drawing and $N=n-2$. We use general position. A simple graph has a crossing-minimal drawing with Jordan edges, no adjacent crossings and at most one crossing per pair. Indeed an exchange of the initial segments of adjacent crossing edges removes a crossing. Exchanging the segments between two crossings of a pair removes both. The exchange preserves the total number of encounters with third edges before erasing any closed detours. Local smoothing can be performed in disjoint small disks. Any resulting self-intersecting walk can have its closed detours erased. These operations contradict minimality if the stated defects occur. All sampled or edge-deleted drawings below inherit simplicity. We apply graph crossing lower bounds to them since any particular drawing has at least the minimum crossing count.

Suppose that every simple graph satisfies $X\ge a m-bn$, with $0<a\le6$, and every simple 5-plane drawing has at most $c n$ edges. Use the weakened form with $n$, so orders 0, 1 and 2 are included. For any $0<p\le1$ we claim the global line
$$
 X\ge A m-Bn,\qquad
 A=a/p^2+(6-a)p^{10},\quad B=b/p^3+c(6-a)p^{10}.                 \tag{1}
$$

In the original drawing, delete edges with at least six current crossings until the remainder is 5-plane. Each time, mark six distinct crossings on the edge being deleted. There are at least $m-cn$ deletions. Each marked crossing is between the deleted edge and an edge later in the order or in the remainder. Thus the sets of marked crossing points are disjoint.

Sample **vertices** with probability $p$. In the sampled drawing repeat the original order, deleting an edge only if all six of its marks survived vertex sampling. At the instant of deletion all six partner edges are still present. An earlier edge was never used as a later edge's marked partner. The marked event has probability $p^v\ge p^{14}$. There are at most two endpoints for the centre and twelve more for the six partners. Shared endpoints increase this probability. If $S$ marked events occurred, the residual sampled drawing has lost $S$ edges and at least $6S$ crossings. Applying the given line to it gives $X_{\rm sample}\ge a m_{\rm sample}-b n_{\rm sample}+(6-a)S$. Take expectations and divide by $p^4$. This proves (1), including $m<cn$, where the lower estimate on the number of deletions is negative.

For any universal line $A m-Bn$, a further vertex sample of probability $z n/m\le1$ gives the coefficient $(Az-B)/z^3$ for **all** $m\ge zn$. Its maximum is $K=4A^3/(27B^2)$ at $z=3B/(2A)$. A smaller $z$ can be chosen to lower the threshold. In (1), take $a=5,b=45/2$ from §5 and $c=160/23$ from §3. Choose $p=47/50$ and $z=7.34$ or $7.369$ for the first two rows. Choose $p=11/12$ and the optimizing $z<7.57$ for the third. Even with the original $c=7$, the last choice gives $D=26.991$ for $m\ge7.57n$.

## 2. A crossing bound from the local crossing counts

This argument also proves the published-input-only results in the introduction. Let $X\ge am-bn$ be any universal line with $a,b>0$. For an integer $j\ge0$, put
$$
 f_a(j)=\frac1{j+1}\sum_{i=0}^j(a-i)_+.
$$
If edge $e$ has $j_e$ crossings in a simple drawing, then
$$
                         \sum_e f_a(j_e)\le bn.                   \tag{2}
$$
Order all the edges uniformly at random. Keep $e$ if the number $i_e$ of its earlier crossing partners is less than $a$. Each crossing between two kept edges is counted at its later edge. Hence $a|E_{\rm kept}|-X_{\rm kept}\ge\sum_e(a-i_e)_+$. The given line bounds the left side above by $bn$. The rank of $e$ among its $j_e$ partners and itself is uniform, giving (2). For $a=1$ this rank argument is the familiar reciprocal-weight bound on a planar independent set in the crossing graph. Ágoston and Pálvölgyi used that case in their harmonic crossing lemma. [§2.2, Lemma 10](https://arxiv.org/html/2006.06285v3)

**Convexity and shared endpoints.** The sequence $f_a$ is decreasing and discretely convex. For a proof, order by independent uniform labels and condition on the label $u$ of the chosen edge. Its earlier-neighbor count has distribution $B_j\sim\mathrm{Bin}(j,u)$. For any convex sequence $g$, the second difference in $j$ of $\mathbb E g(B_j)$ equals $u^2\mathbb E[\Delta^2 g(B_j)]\ge0$, by coupling two more independent trials. Apply this to $g(i)=(a-i)_+$ and integrate over $u$. Monotonicity follows by the same coupling.

Sample vertices with probability $p$, $0<p<1$, and condition on both endpoints of $e$ surviving. Its $j$ partners form a simple graph on foreign vertices. The number $Y$ of surviving partners is the number of its edges with both endpoints retained. Then
$$
       \mathbb E f_a(Y)\ \ge\ F(j),\qquad
       F(j)=\mathbb E f_a(\mathrm{Bin}(j,p^2)).                   \tag{3}
$$
To prove this, split any shared foreign vertex into independent copies, one per incidence. Condition on the statuses of all other vertices. Before the split its contribution to $Y$ is $B s$, where $B$ is Bernoulli $p$ and $s$ is the number of incident edges whose other endpoint survived. After splitting the contribution lies in $[0,s]$ with the same mean $ps$. For $s>0$ the secant between the extreme values bounds the convex function from above throughout this interval, with the contribution from other edges fixed. Thus splitting can only reduce the expected convex function. The case $s=0$ is equality. Repeating yields a matching with $j$ independent edge-survival events. This splitting is solely a comparison of random variables. It makes no alteration to the drawing.

Apply (2) to the sampled drawing and take expectations. By (3), $bpn\ge p^2\sum_e F(j_e)$. The same two-trial coupling shows $F$ is discretely convex. Fix an integer $k\ge0$, let $s=F(k)-F(k+1)>0$, and extend the line through those two values. At every **integer** $j\ge0$, $F(j)\ge F(k)+(k-j)s$. As $\sum_e j_e=2X$, this proves another universal affine line
$$
          X\ge A m-Bn,\qquad
          A=\frac{k}{2}+\frac{F(k)}{2s},\quad B=\frac{b}{2ps}.     \tag{4}
$$
All instances used here have strictly positive $s$, as checked exactly. The use of (2) on every subgraph is legitimate for disconnected graphs and for samples with isolated vertices.

For the rows at 20, 78 and 309, start with (1) at $p=93/100$ and the improved cap. In (4) use respectively $(p,k)=(2/5,27),(1/10,450),(1/40,7200)$, and optimize the final ordinary sample. For the rows at 463 and 772, start instead with the lattice-adjusted line in §5, apply (1) at $467/500$, then (4) at $(1/60,16222)$ or $(1/100,45060)$. For the independent $18n$ result apply (4) **directly** to the published pair $(5,203/9)$ with $(p,k)=(2/5,22)$. Choosing $(1/10,366)$ directly gives $D=26.692$ at $71n$. Using the same published pair first in (1) with $c=7,p=93/100$, then in (4) with $(1/25,2830)$, gives $D=26.575$ at $194n$.

The verifier evaluates the binomial expectation as a rational. For efficient large-$k$ verification put $t=\lfloor a\rfloor$, $T=(t+1)(a-t/2)$. For $i\ge t$, $f_a(i)=T/(i+1)$, and for $i\le t$, $f_a(i)=a-i/2$. For $Y\sim\mathrm{Bin}(k,q)$,
$\mathbb E[1/(Y+1)]=(1-(1-q)^{k+1})/((k+1)q)$, by the binomial theorem. Correcting the first $t$ terms gives exactly $F(k)$. The two largest certificates bound $(1-q)^k$ by repeated squaring with outward rational rounding to multiples of $10^{-36}$. The expression is affine in that power. If $s\in[s_-,s_+]$ and $F(k)\ge v$, the verified line uses $k/2+v/(2s_+)$ and $b/(2ps_-)$. This weakens both coefficients in the required directions.

## 3. Five crossings per edge and the hexagon calculation

**Density theorem.** Every simple topological 5-plane graph on $n\ge3$ vertices has $m\le160(n-2)/23$. An intermediate proof requiring no finite disk enumeration gives $440(n-2)/63$.

We use the H-block construction of Büngener, Franz, Kaufmann and Pfister (BFKP). The following are the specific geometric inputs from their proof. In their modified planarization the marked H faces are empty disks with six distinct original corners, obtained from triples of pairwise crossing edges. The remaining faces are in Q blocks and have no ordinary 0-triangle. The construction permits disconnected drawings and shared boundaries. For an H face let $d$ be its number of removed edge incidences and $j$ its number of HH incidences. An internal edge lies in its hexagon, an HQ edge also enters the Q region, and an HH edge meets another marked block. Each removed edge gets its full charge from its incident block or blocks, with an HH incidence costing half as much. There are at most nine internal chords. Each further edge counted at the block meets a core diagonal. The three core diagonals already cross each other. Thus $d\le12$, and at $d=12$ each diagonal has exactly three more crossings, with nine distinct secondary edges, one diagonal per secondary edge. A boundary side crossed by an HQ edge leads to a Q charging neighbor. These are the incidence and saturation facts used by BFKP in Lemmas 11–16. We also use their wedge and side supplier existence (Propositions 8–9), the side-payment counts in Lemma 15 and the two-real-side geometric conclusion of Lemma 16, Case 2. Their construction supplies the boundary curves and the empty-lens exclusions. We make no new boundary insertion. [BFKP, §4 and Appendix A](https://arxiv.org/html/2505.24364v3)

Give a face with size $y$, $x$ original corner occurrences and $h$ extra boundary components charge $y+x-4+4h$. Sizes count repeated corners and both occurrences of a bridge. Isolated points are components of length zero. The charge sums to $4N$ by Euler. Put $\alpha$ on each original-edge incidence, use wedge payment $w$, and put $s=\alpha-w$ on each prescribed paying side relation. The proof uses the same sets of wedge and side suppliers as BFKP. A one-vertex triangle gets at least $w+s$, and a face pays at most $w$ per participating side when $2s\le w$. A Q 2-triangle retains at least $g=1-2\alpha-4s$, a 1-quadrilateral retains at least $1-\alpha-2w-2s$, a 0-quadrilateral relays and a 3-triangle retains $2-3\alpha$. For $y\ge5$ the lower bound $x(1-\alpha)+y(1-w)-4$ is nonnegative when $w\le1/5$. For $y=4,x\ge2$ use the same expression. With $h\ge1$ omitting the now nonpositive cost $4-4h$ gives at least $x(1-\alpha)+y(1-w)$. These budgets include small outer components. An ordinary face with a single boundary component of size below three is excluded by the source's loop and empty-lens conditions, or consists of the entire isolated vertex or isolated edge, impossible at $n\ge3$.

An H block starts the neighbor step with at least
$$
                     H(d,j)=8-(6+2d-j)\alpha.
$$
Every added boundary edge receives $2\alpha$ from the ordinary incidence accounting. Refund the entire amount to its H block when it borders Q. Split it evenly if it borders two H blocks. Count each artificial edge once in this rule. The estimates below spend **zero** of the refunds at H–H sides. A Q face with six original corners remains an ordinary Q donor. An original side retains its edge charge and gives no refund. Thus an artificial H–Q side can pay its refund and its Q face can independently donate its own surplus. These are distinct sources of charge.

Distribute Q surplus by **side occurrences**, including repeated neighbors. A 2-triangle has only one original-to-original side. At a real charging side its guaranteed transfers are
$$
 u=1-2\alpha-3s,\qquad v=u+s,\qquad z=u+2s.
$$
Use $u$ for one HQ edge, $v$ for at least two, and $z$ if one has at least three crossings inside H. These are the payment-count statements of Lemma 15, with respective maxima of three, two or one remaining side payments. A 3-triangle can give $J=(2-3\alpha)/3\ge z$ **per side**. At an artificial Q side $g$ always suffices for the generic Q contribution. The artificial refund is additional.

For a Q face of length $y\ge4$ with $l$ charging sides, each such side has two original ends and spends nothing on wedge or side receivers. Thus its distributable charge is at least $x(1-\alpha)+y-4-(y-l)w$. Since $x\ge l$, a face of length at least five gives $1-\alpha+w$ per side. In a quadrilateral the minimum $x$ for $l=1,2,3,4$ is respectively $2,3,4,4$, counting occurrences. Divide the preceding expression by $l$. Each resulting share covers even the maximum H deficit $30\alpha-8$ at our parameters. A face with holes can give $1-\alpha$ per side. These counts apply even when two side occurrences lead to the same H block. In particular every Q charging side can supply at least $g$.

For $d\le10$, or $d=11,j\ge1$, or $d=12,j\ge3$, the H balance is already nonnegative. At $(d,j)=(11,0),(12,2)$ there is at least one HQ edge, since at most nine chords are internal. Use one Q share $g$. If a remaining case has an artificial Q charging side, use $2\alpha+g$ there. If it has a large Q donor, use the share just proved. It remains to consider $d=12,j=0,1$ with ordinary triangular charging neighbors on real sides.

For the enumeration-free version, use BFKP Lemma 16's remaining cases. For two charging sides with no HH incidence the side contributions are each at least $z$; with one HH and one Q the Q contribution is at least $z$. Opposite sides and a single charging side are excluded in that lemma. With one HH and at least three charging sides use $2u$. With no HH, four Q sides give $4u$. For three Q sides the lower receipts are $2u+v$, $2u+J$, or $3z$ in the three-singleton, nine-internal-edge case. Substituting $w=1/5,\alpha=63/220$ satisfies all rows. The tight mixed row and the empty-pentagon row have the combination $[H(12,0)+2u+v+(8/5)(1-5w)]/44=63/220-\alpha$. Thus this restricted LP is solved exactly.

### The finite disk lemma

Each saturated H block has three core diagonals whose endpoints alternate pairwise on its boundary. Place its six corner vertices at the even slots $0,2,4,6,8,10$ in clockwise order. An odd slot denotes the entire open side between two consecutive vertices. After relabeling, the core pairs are $(0,6),(2,8),(4,10)$. These labels record cyclic order only.

For each of the nine secondary edges, take the component of its intersection with the disk that contains its unique core crossing. Its two ends are boundary vertices or points of open sides. In disk coordinates each open side is an interval between the indicated consecutive corners. The boundary curves can be taken transverse on open sides with the core interiors in the interior of the disk, as in the marked-block construction. Equivalently one can take the closed subarc between the last entrance before the crossing and the first exit afterwards, using an original endpoint if reached first. This description allows an original edge to leave and reenter the disk. At a corner an edge can only end. The only other original vertices are outside the empty marked region.

Two disk arcs with four cyclically alternating, distinct end positions intersect by the Jordan curve theorem. For a secondary arc and a core, the converse holds here as well. If the ends are distinct, the parity of the number of transverse intersections is the alternation indicator and there is at most one intersection. A shared vertex forbids any crossing of those original edges. Two ends in the same open side cannot give one core crossing. Thus each secondary arc chooses an unordered slot pair alternating with **exactly one** core. Exactly three pairs must be chosen for each core. A pair of even slots is an entire original edge between two corners, so cannot be chosen twice. An odd slot can be used repeatedly, with no restriction imposed on orders inside the slot. This relaxation includes all possible embeddings.

For each of the nine arcs $e$ let $I_e$ be one plus the number of other secondary arcs whose slot pairs strictly alternate with its pair. The initial one counts the core crossing. The certified crossings are distinct, and $I_e$ is a lower bound for crossings **inside** this H. Discard a list only when some $I_e>5$. In the case $j=1$ omit the shared edge when counting available Q contributions. It is an external edge and its selected component has at least one open-side end, since two vertex ends would be the whole edge. Count all open-side ends of the other external arcs. Each is a port to a Q charging neighbor. Crossing into another marked block would make that original edge shared. Additional uncounted components can only add physical charging sides or crossings. In particular this argument does not assume that a side can only be used by one external edge.

Assign a port side a score of two if some counted arc there has $I_e\ge3$, one if there are at least two distinct counted arcs and no strong one, and zero otherwise. An ordinary triangular neighbor across a real side of score $b\in\{0,1,2\}$ contributes at least $u+s\,b$. This uses Lemma 15 for a 2-triangle and $J\ge z$ for a 3-triangle. A single arc cannot be counted twice at the same port, by the parity observation above.

Here is the finite assertion used in the proof. If $j=0$ there are at least two port sides. If $j=1$ there is at least one. In each of the following four cases the sum of the port-side scores is at least two.

| Shared edges $j$ | Number of port sides | Minimum score sum |
|---:|---:|---:|
| 0 | 2 | 2 |
| 0 | 3 | 2 |
| 1 | 1 | 2 |
| 1 | 2 | 2 |

The following exhaustive algorithm proves this finite statement. All its sets and predicates are specified, and the accompanying verifier supplies the executable certificate.

1. For each of the three cores form the ordered list of pairs from the twelve slots which alternate only with that core. For pairs $(a,b),(c,d)$ in increasing order the predicate is $a<c<b<d$ or $c<a<d<b$.
2. Enumerate triples with repetition from each list. Reject repetitions of even–even pairs. Each of the three lists of valid triples has 104 elements. Take their Cartesian product. It suffices to keep the lexicographically least first triple under the symmetries preserving the first core, because the two other triple sets are enumerated in full. The allowed symmetries are rotations by even offsets and reversals that map the first core to itself.
3. Compute the nine $I_e$ by the strict predicate and discard lists exceeding five. For $j=0$ omit no arc. For $j=1$ enumerate every possible choice of one external arc to omit. At each used side record the arc count truncated to two and the maximum $I_e$ truncated to four. Sort the side records, ignoring empty sides, and retain $j$.
4. This yields 4,170 different signatures. Take the minimum sum of the side scores separately for each pair in the table. The verifier also checks the stated minima on the number of sides. This is a finite integer proof about all permissible slot lists. Geometric realizability of the extra lists admitted by the relaxation is unnecessary.

To finish, take $\alpha=23/80,w=1/5$. With no shared edge and two model ports, if these are all physical charging sides, BFKP Lemma 16, Case 2 gives two strong receipts. If there is another physical side, the two modeled sides have total score at least two and the additional side supplies $u$, giving $3u+2s$. With three model ports use $3u+2s$ directly. Four or more ports give $4u$. With one shared edge, one modeled port has score two, two modeled ports give $2u+2s$, and three or more give $3u$. These exhaust the remaining cases. All balances are nonnegative. For example the one-Q, one-shared row is $H(12,1)+z=9+w-32\alpha$. Adding $(1-5w)/5$ and dividing by 32 gives the dual bound $23/80-\alpha\ge0$. The stated parameters attain it. The dual bounds concern the stated budget systems. Summing the charges gives $2\alpha m\le4N$, as claimed.

## 4. Positive crossing weight on a modified drawing

For arbitrary coefficients $A,B,C$, planarization gives
$$
 \sum_f(Ay+Bx-C+Ch)=C(n-2)+(2A+2B-C)e+(4A-C)X .
$$
Indeed the numbers of vertices and segments are $n+X,e+2X$, the two degree sums are $2e+4X,2e$, and for $s$ components Euler gives $e+X-n+1+s$ faces and $\sum h=s-1$. Joining components by bridges in common faces proves the last identity including isolated vertices. On the BFKP modified drawing this formula counts the **surviving** crossings. A proof using the original edges must account separately for crossings lost during the modification.

Here is an explicit direct weighted inequality for every simple 5-plane drawing:
$$
                        X(D)\ge (4613/16)e-2000N .                 \tag{5}
$$
Give the modified faces the preceding charge plus $\eta(y-x)$, with $\eta=1/2000$. The new face sum is $4N+4\eta X_{\rm surviving}$. From the deleted crossings give every H block $4\eta$ for each of its three core crossings. For $d=12$ give it the same amount for each of its nine additional pivot–secondary crossings. The latter are distinct by saturation. No two different blocks' core edges cross: a later core edge survived deletion of **every** edge crossing the earlier core. Thus no credited crossing belongs to two blocks. Newly inserted boundary edges are crossing-free. Total charge used is at most $4N+4\eta X(D)$.

Set $w=1/5+\eta$, $\alpha=23/80+13\eta/8$ and $s=\alpha-w-2\eta$. The one-vertex triangle supplies $2\eta$ toward its own demand. The 2-triangle budgets $g,u,v,z$ each gain $\eta$ in initial charge. The 3-triangle and its share $J$ have unchanged initial charge. A 1-quadrilateral gains $3\eta$. The generic large-face expression becomes $x(1-\eta-\alpha)+y(1+\eta-w)-4$. For a large charging face add $lw$ before dividing by its number of charging sides $l$. The H expressions gain $12\eta$ or, for $d=12$, $48\eta$. All other geometric and score cases are precisely those just proved. The verifier checks every modified row. The former one-Q tight row becomes $9+w+51\eta-32\alpha$, and the 0-pentagon row is $1+5\eta-5w$. Their normalized nonnegative combination certifies the optimum $23/80+13\eta/8$ at this fixed $\eta$. Dividing $2\alpha e\le4N+4\eta X(D)$ proves (5).

This direct weighting falls short where it matters for sampling. At the improved cap $e/N=160/23$, (5) gives $130/23$ crossings per unit of $N$. The slope-five line already gives $5(160/23)-45/2>130/23$ there. Since (5) has the larger slope, it is weaker on the whole allowed interval. At $6.2n-O(1)$ its right side is eventually negative.

For the simplified 4-plane proof, Büngener's Propositions 4–7 use an extremal drawing that maximizes the number of $H^*$ configurations before minimizing crossings. Proposition 7 may replace up to nine edges by nine hexagon chords. Its comparison controls the edge count and $H^*$ count. There is a concrete obstruction to transporting a **crossing count** by the same comparison. Start with three independent pairwise crossing arcs with six ends and an empty central triangle. On the spokes place six tiny disjoint transverse edges with fresh endpoints, two per core, so no other crossings occur. This is a simple 4-plane drawing with nine edges and nine crossings. Take a thin disk around the core plus its filled central triangle, ending at the six core vertices and excluding the new endpoints. The nine hexagon diagonals can be inserted in that disk after deleting these nine original edges. They have fifteen crossings at the same edge count. This example tests the local replacement; it does not assert extremality of the initial graph. Thus the published extremal reduction alone does not give a weighted inequality for the original drawing. Filled hexagons attain $X/N=15/2$ at $e/N=6$ in the limiting construction, so a universal slope-five intercept below $45/2$ would contradict this family. A stronger result restricted to drawings excluding the dense hexagon needs an additional structural argument. [Büngener, Propositions 4–7](https://arxiv.org/abs/2509.20999v3)

## 5. The sparse input, its exact slack, and the lattice correction

For clarity, the following is a derivation of the Round 1 graph-theoretic input. Its external packing facts are those of Büngener–Kaufmann (BK). Orders below three use $X\ge5m-(45/2)n$ trivially.

**The 2-plane face calculation.** In a simple 2-plane drawing, allow additional crossing-free parallel boundary edges provided there are no loops or empty planar digons. If there is no full 2-plane pentagram $F^2_5$, then $X\ge3e-11N$. Give a face charge $3y+x-11+11h$, totalling $11N-3e+X$. A face with $h\ge1$ has enough to spend one unit per boundary occurrence. At $h=0$ an empty monogon or digon would violate the loop, simplicity or boundary conditions. A whole bridge traversed twice, or an isolated vertex bounding the only face, is excluded at $n\ge3$.

A triangle with no original corner needs two units. Give it $2/3$ across each side. Its three supporting edges are pairwise crossing, hence saturated. Across the shared side the two departing rails end immediately at distinct original vertices, so the donor has at least two original corners and length at least four. A triangle with one original corner needs one unit. Follow its two rails across its unique crossing-to-crossing side, through any intervening ordinary all-crossing quadrilateral, to the terminal face. There is at most one relay since the rails have at most two crossings each. The rails share the initial apex and cannot cross or end together at another vertex, excluding an ordinary all-crossing or one-original-corner terminal triangle. Triangles with more original corners have no crossing-to-crossing side. Send one unit from the terminal face. Each donor pays at most once through a particular crossing-to-crossing side occurrence, since that side determines its receiver by retracing this rule. Relays make no payments of their own.

A quadrilateral with one original corner has initial charge two and at most two paying sides. One with $x\ge2$ has $1+x$ and at most $4-x$ paying sides. Original occurrences on a nonsimple boundary walk still have distinct following occurrences of nonpaying sides. Ordinary all-crossing quads only relay. A pentagon with $x\ge1$ can pay five. A face with $y\ge6$ retains at least $2y+x-11\ge1$. An all-crossing pentagon has four units. Its five corners and supporting edges are distinct: a repeated corner of a walk of length five in this loopless map would force a two-step return, impossible at a crossing of degree four without parallel segments between the same two crossings. Each supporting edge is saturated and accounts for only one central segment. It cannot pay a zero-corner triangle. To pay five units, its five side neighbors must therefore be one-corner triangles, with no relay since all supports are saturated. If their apices are $u_i$ cyclically, central side $i$ has original endpoints $u_{i-1},u_{i+1}$. Agreement at distance two produces a loop. Agreement at distance one makes crossing edges adjacent. All five apices are distinct. The pentagon and its five triangular neighbors exhibit the full pentagram in an empty disk, with boundary pushed through the unused crossing sectors. This is exactly the excluded $F^2_5$. All other faces retain nonnegative charge.

**Packing and substitution.** For $m\le5N$ the published line $(7/3)m-(25/3)N$ implies the claimed sparse line below. For $m>5N$ use BK's deletion and packing construction. Let $A,B,C$ count deletions costing at least five, exactly four, and exactly three down to $5N$ edges, the last in distinct marked full 3-plane hexagons. Remove two further three-crossing edges in each marked hexagon and then $U$ further edges at cost at least three until 2-plane. Write $D_2$ for the result, $P,H$ for its full 2-plane pentagons and hexagons, $L$ for missing planar boundary edges and $T$ for exterior triangles. The published packing gives
$$
 m=5N+A+B+C,\quad e_2=5N-2C-U,\quad
 3P+4H+4C+T\le2N,\qquad B\le C+H+4L+2T .
$$
The final auxiliary drawing of BK Proposition 21 in arXiv v2 has $n+C$ vertices and $e_2+L+5C-P-H$ edges and is $F^2_5,F^2_6$-free. Its inserted boundary edges are planar and the permitted parallel edges have original vertices on both sides. The six corner labels in a marked hexagon represent distinct vertices. Equality at cyclic distance two makes a short chord a loop. At distance one or three it identifies endpoints of the crossing short chords $(i,i+2)$ and $(i+1,i+3)$, contrary to simplicity. BK's definition and boundary observation in §2 give the uncrossed surrounding cycle in the absence of empty lenses. For example, with long diagonal $(0,3)$ missing, the short chords $(1,5),(2,4)$ each have two crossings and the other four have three. No assumption that all six short chords are saturated is needed. The prescribed three deletions leave a separating diagonal and a crossing pair on each side. The five surviving chords have crossing counts $0,1,1,1,1$. They stay outside the other saturated two-crossing configurations and survive the further three-crossing removals. Inserting one new vertex near the middle of the separating diagonal and joining it to five old vertices costs $0,0,1,1,2$ crossings. The two joins along the separator are uncrossed, the two to its near corners each cross one old edge and the one to a far corner crosses the separator and one more edge. The two quadrilaterals split into four triangular disks each, so this model transfers to the original hexagon. The verifier from Round 1 gives rational coordinates. Each chord subsequently erased in a full 2-plane polygon removes two crossings. The marked interiors are disjoint, and the saturated chords have no further crossings. Thus the final drawing has at most $X(D_2)+4C-2(P+H)$ crossings. [BK, §5 and Appendix B](https://arxiv.org/html/2409.01733v2) · [Journal version](https://jgaa.info/index.php/jgaa/article/view/3000)

The face calculation now gives $X(D_2)\ge4N-6C-3U+3L-P-H$. Add back the deletion costs $5A+4B+9C+3U$. Put $Z=C+H+4L+2T-B$ and $W=2N-3P-4H-4C-T$. Subtraction yields
$$
 X-\left(\frac{25}{6}m-\frac{35}{2}N\right)
 \ \ge\ \frac56A+\frac16H+\frac73L+\frac16Z+\frac13W .          \tag{6}
$$
This proves the proposed bound of Pach–Radoičić–Tardos–Tóth, Conjecture 5.7. Since a simple 4-plane drawing has at most $6N$ edges, deleting edges at cost at least five down to $6N$, then applying (6), gives $X\ge5m-(45/2)N$. For $m\le6N$ the sparse line gives this directly. For disconnected graphs the 4-plane bound follows by applying the connected result to the abstract components with at least three vertices, counting at most one edge in a two-vertex component. [Original conjecture](https://doi.org/10.1007/s00454-006-1264-9) · [4-plane theorem](https://arxiv.org/abs/2509.20999v3)

The slacks alone cannot force an extra linear term above density six. In their scalar constraints set $N=1,B=1,P=T=1/2,U=1/6,C=H=L=0$, and $A=x\ge0$. Both $Z$ and $W$ vanish, $m=6+x$, and the $5A/6$ in (6) exactly recovers $5m-45/2$. This is an algebraic witness to the limitation of the relaxation. It makes no claim that these data are realized by a drawing. The marked-edge sampling in §1 uses geometric information absent from those equalities.

**Vertex integrality.** Given a line $am-bn$, let $h=1/q$ for any positive integer $q$ with $qa$ integral. At vertex $v$ write $d_v$ for degree, $x_v$ for crossings on incident edges and $g_v=x_v-ad_v+b$. Put $\theta=\{qb\}$. Then $g_v\in h(\theta+\mathbb Z)$ and
$$
 (g_v)_+\ge\theta g_v+h\theta(1-\theta).
$$
This is the secant on the two lattice points bracketing zero, including the trivial limiting case $\theta=0$. Independently delete vertices with $g_v>0$ with probability $t$. A crossing with $k$ eligible endpoints is hit with probability $1-(1-t)^k$. The loss relative to $kt$ increases with $k$ and is at most $L_t=4t-1+(1-t)^4$. Use the edge-removal union bound and $\sum x_v=4X$, $\sum d_v=2m$. Applying the original line to the remainder gives the new global pair
$$
 D_t=1-4\theta t+L_t,\qquad
 a'=\frac{a(1-2\theta t)}{D_t},\qquad
 b'=\frac{b-\theta t[b+h(1-\theta)]}{D_t}.
$$
Only $D_t>0$ is used. At $a=25/6,b=35/2$ the offset is zero so this correction by itself yields no gain. At the interpolated valid line $(14/3,41/2)$ the offset is $1/2$, and the verifier checks strict improvement in $K$ with $t=1/2000$. For the strongest two reported rows use $(5,45/2),q=1,t=1/650$. The resulting $5<a'<6$ allows a bonus of $6-a'$ in (1). These rational parameter choices certify the displayed results without assuming global optimality over sampling schedules.

## Verification notes

Run `python3 -B verify_r2.py` from this folder. The script enumerates the disk signatures, checks all charge rows and the exact dual identities, and verifies each advertised threshold and coefficient with rational inequalities. It also checks the endpoint-splitting estimate on all 1,024 possible partner graphs on five foreign vertices, the ordering inequality on all 1,536 ordered four-vertex conflict graphs, and the binomial formula by direct summation. The universal versions are established by the proofs above. The existing `python3 -B verify_r1.py` checks the sparse substitution, the hexagon insertion and the earlier constants.

The simple 4-plane, 5-plane and 6-plane constructions have respective limiting densities $6,31/5,34/5$. The 4-plane slope-five check is tight at the filled hexagon. The new 5-plane cap exceeds $31/5$, and the whole supplied family $(31n-92)/5$ lies below that cap for $n\ge3$. The theorem imposes no new cap on 6-plane drawings. The supplied $(34n-114)/5$ family lies below the published $9(n-2)$. These families are below the edge-density hypotheses of the new cubic rows. The verifier also tests affine bounds on actual convex complete-graph drawings, which extend across the thresholds of the shorter bounds. [BFKP constructions, Theorems 6 and 23](https://arxiv.org/html/2505.24364v3)
