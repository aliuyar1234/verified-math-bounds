# Track 151 · The classical Crossing Lemma

**Round 1 research result, 4 December 2026.** For every finite simple graph on $n\ge1$ vertices and $m\ge 7.369n$ edges, the proof below gives

$$
\operatorname{cr}(G)\;\ge\;\frac{10000}{271081}\frac{m^3}{n^2}
=\frac{1}{27.1081}\frac{m^3}{n^2}.
$$

This increases the coefficient in the GD 2026 proof by about 0.70% and lowers its density threshold. The main structural result is the linear inequality $\operatorname{cr}(G)\ge (25/6)m-(35/2)(n-2)$ for $n\ge3$, exactly Conjecture 5.7 of Pach, Radoičić, Tardos and Tóth. This is a research proof for independent review. The references found establish the comparison with the published record. Priority has not been independently certified. [Original conjecture, §5](https://doi.org/10.1007/s00454-006-1264-9) · [GD 2026 theorem](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.GD.2026.33)

The idea is to keep track of what remains after removing heavily crossed edges. When each remaining edge has at most two crossings, almost every face can pay for its neighboring triangles. A pentagon which cannot pay identifies a specific five-edge pattern. Büngener and Kaufmann already construct an auxiliary drawing with that pattern removed. Counting the crossings of their auxiliary drawing gives the new linear inequality.

There is also a short, independent result. Applying ordinary random sampling **before and after** the published 5-planar edge-deletion step proves $c=5658248/154032921$, about $1/27.222724$. This result uses just two published theorems and applies even if the new structural argument is set aside. Its proof is in §4.

## 1. Drawing conventions and the weighted 2-plane inequality

Use the sphere, with any point outside the drawing chosen as the point at infinity. Edges are Jordan arcs. Intersections away from endpoints are transverse crossings of two arcs, and no arc goes through a foreign vertex. A crossing-minimal drawing of a simple graph can be taken to have no crossings between adjacent edges and at most one crossing per pair. For adjacent edges, exchanging their initial arcs up to an unwanted crossing and smoothing there removes it. At two crossings of a pair of edges, exchange the two intervening subarcs and smooth both ends. These operations preserve the endpoints and do not increase the number of intersections with other edges. Any self-intersecting walk created by the exchange can have its closed detours erased. Thus a minimum drawing has the required representative. Edge deletion from this representative preserves these properties, even if the remaining drawing ceases to minimize the crossing number of its subgraph. [Pach et al., §1](https://math.nyu.edu/~pach/publications/newfew-socg.pdf)

**Weighted face lemma.** Let $D$ be a 2-plane drawing with $n\ge3$ original vertices, $e$ edges and $X$ crossings. Start with a simple topological drawing. We also allow additional uncrossed edges, including parallel edges, provided there are no loops or empty planar digons on either side. In particular two distinct crossed edges never have the same endpoints. If $D$ contains no full 2-plane pentagon, then

$$
X\ge 3e-11(n-2). \tag{1}
$$

In fact the right side may be decreased by the number of full 2-plane pentagons when these are present. A full pentagon consists of the five crossed diagonals of a pentagon in their usual cyclic arrangement. Its boundary edges need not be present. This is the configuration $F^2_5$ of Büngener and Kaufmann. [Definition and Figure 2](https://jgaa.info/index.php/jgaa/article/download/3000/3042/3937)

**Proof.**

1. Planarize $D$, retaining isolated vertices. For a face $f$, let $y$ be the total number of edge occurrences along all boundary walks, $x$ the number of nonisolated original-vertex occurrences on those walks, and $h$ its number of extra boundary components beyond the first. An isolated point is a boundary component of length zero. Give $f$ charge $3y+x-11+11h$.
2. The planarization has $n+X$ vertices and $e+2X$ edges. The sums of $y$ and $x$ over all faces are $2e+4X$ and $2e$. If the planarization has $s$ components, Euler gives $e+X-n+1+s$ faces and $\sum h=s-1$. For the second identity, join different components by bridges in common faces until connected. Each bridge merges two boundary components without splitting a face. In the resulting connected plane map all boundaries are connected. Thus total charge is $11(n-2)-3e+X$.
3. Call a boundary segment a zero-edge when both endpoints are crossings. Only faces with $h=0$ can be short of charge. Their boundaries have length at least three. A length-one walk would require a loop or self-crossing. An empty length-two face formed by different segments would require two crossings of the same pair, a crossing of incident edges, or an empty digon of parallel planar edges. A single bridge traversed twice as the entire boundary walk has degree-one endpoints and is a whole isolated edge component. If its face has no other boundary component the graph consists of this edge alone, contrary to $n\ge3$. A face bounded only by an isolated point has the same small-order obstruction. Triangular walks have three distinct corners.
4. A triangle with no original vertex has charge $-2$. Its three supporting edges cross pairwise. Each has used both its allowed crossings, and their six endpoints are distinct. Across each of the triangle's three sides, the two departing rails end directly at two distinct original vertices. That neighbor therefore has both original vertices on its boundary and, since the shared side is a zero-edge, length at least four. Transfer $2/3$ to the triangle through each side.
5. A triangle with one original vertex $u$ has charge $-1$. Its two rails start at $u$. Trace them away from $u$ across the triangle's unique zero-edge. If the opposite face is a quadrilateral consisting entirely of crossings with $h=0$, continue across its opposite side. There is at most one such relay. Each rail has already met the triangle's base, and the far side of the relay uses its last permitted crossing. The terminal face cannot be an ordinary zero-vertex triangle, since the rails would have to cross each other. It cannot be an ordinary one-vertex triangle, since the rails would have to end at the same vertex, yielding two crossed edges with the same endpoints. A triangle with two or three original vertices has no zero-edge. Thus the terminal donor has either $h\ge1$ or length at least four, and is not an ordinary all-crossing quadrilateral. Send one unit from this donor to the triangle. A relay merely specifies where the unit goes.
6. Each donor pays at most one unit per zero-edge occurrence. Looking out from that occurrence fixes the next face and any relay uniquely. A zero-vertex triangle receives directly, whereas a one-vertex triangle is identified by the terminating wedge. The same side cannot serve both. A donor with $h\ge1$ starts with at least $3y+x$, sufficient for all its transfers. This also handles multiply connected outer faces.
7. For $h=0$, triangles with $x=2,3$ owe nothing and start with $x-2\ge0$. An all-crossing quadrilateral retains its initial unit. A quadrilateral with $x=1$ starts with two units and has two zero-edges. A quadrilateral with $x\ge2$ starts with $1+x$ and has at most $4-x$ zero-edge occurrences. Each original-vertex occurrence is followed by a nonzero edge on the boundary walk, which justifies this last bound even with repeated vertices. A pentagon with $x\ge1$ starts with $4+x\ge5$. For $y\ge6$, even paying one through every side leaves $2y+x-11\ge1$.
8. The remaining face is a pentagon with $x=h=0$. Its five corners and five supporting edges are distinct. A repeated vertex on a closed walk of length five in this loopless, locally simple map of crossing vertices would force a two-step return. At a crossing of degree four a facial walk cannot immediately reverse an edge. A pair of different segments between the same two crossings is impossible. Each supporting edge already has its two crossings at the corners of its side.
9. The pentagon starts with four units. It is not a direct donor to a zero-vertex triangle, by step 4. In order to pay five units, all five sides must therefore serve one-vertex triangles. Across any side the two departing rails are the adjacent supporting edges. Both are saturated, so they end at original vertices without another crossing. There can be no relay. Hence each of the five side neighbors must itself be a one-vertex triangle. Index the sides $e_i$ cyclically and let $u_i$ be the apex across $e_i$. The endpoints of $e_i$ are $u_{i-1},u_{i+1}$. If two apices at cyclic distance two agree there is a loop. Agreement at distance one makes two crossing sides incident to the same vertex. Thus there are five distinct apices. The central pentagon together with the five triangles is a disk with the pentagram inside. Its boundary may be pushed into the unused sectors at the five crossings, keeping the five apices on it. No extra vertex or arc is enclosed since the six regions used were faces. This is an $F^2_5$. A full pentagram has a unique cycle of five central crossing-to-crossing segments, so distinct deficient pentagons charge distinct configurations. In the forbidden-configuration case no face has a final deficit. Summing charges proves (1).

## 2. A sharp linear bound for sparse graphs

**Theorem.** For every simple graph with $n\ge3$, $N=n-2$, and $m$ edges,

$$
\operatorname{cr}(G)\ge\frac{25}{6}m-\frac{35}{2}N. \tag{2}
$$

For $m\le5N$, the published lower bound $7m/3-25N/3$ exceeds the right side of (2) by $11(5N-m)/6$. Assume $m>5N$ and fix a minimum drawing. We use the following specific published packing results. The cited proofs establish the existence of the configurations, the simultaneous boundary insertion, and the triangulation bound. The new use of these results begins with the crossing count of the auxiliary drawing. [Pach et al., Theorem 2](https://doi.org/10.1007/s00454-006-1264-9) · [Büngener–Kaufmann, §5, pp. 158–162 and Appendix B](https://jgaa.info/index.php/jgaa/article/download/3000/3042/3937)

1. Use the deletion order in the proof of Büngener–Kaufmann Theorem 4. Write $A,B,C$ for the numbers of edges removed at cost at least five, exactly four, and exactly three up to the point where $5N$ edges remain. The three-crossing deletions are chosen in distinct full 3-plane hexagons $F^3_6$. In each of the $C$ hexagons erase two further edges at cost three each. Then erase $U$ more edges at cost at least three until the drawing $D_2$ is 2-plane. In particular
   $$
   m=5N+A+B+C,\qquad e(D_2)=5N-2C-U,\qquad
   \operatorname{cr}(G)\ge 5A+4B+9C+3U+X(D_2). \tag{3}
   $$
   A phase may be empty. All costs refer to crossings still present at deletion.
2. Let $P,H$ count full 2-plane pentagons and full 2-plane hexagons in $D_2$. Let $L$ count missing planar boundary edges in the authors' construction. Let $T$ count its exterior triangles. The full polygons reserve three or four triangles each. The authors' triangulation and Proposition 15 give
   $$
   3P+4H+4C+T\le2N,\qquad B\le C+H+4L+2T. \tag{4}
   $$
   These are Proposition 23 and the packing calculation following it in the supplied arXiv v2. Polygon boundaries may share vertices and edges. The packing concerns their interior triangles.
3. Use **the final auxiliary drawing** $J=\widetilde D$ in the published proof of Proposition 14 (arXiv v2, Proposition 21). That proof inserts $L$ planar boundary edges, adds one fresh vertex and five edges per marked 3-plane hexagon, then deletes one chord per full 2-plane pentagon or hexagon in $D_2$. It establishes that $J$ is 2-plane and $F^2_5,F^2_6$-free, with
   $$
   n(J)=n+C,\qquad e(J)=5N-2C-U+L+5C-P-H.
   $$
   The paper works with loopless multigraphs in which parallel edges must separate original vertices on both sides. In particular its final auxiliary drawing has no empty planar digon. All crossed original edges used here come from a simple minimum drawing. Additional boundary edges are planar, and the five new edges at a fresh vertex have distinct old endpoints. In the inserted gadget no edge crosses an incident edge and no pair crosses twice. Thus $J$ has precisely the extra simplicity needed for the wedge argument in §1. We do not apply (1) to an arbitrary non-simple drawing of a multigraph.
4. Here is the crossing count of the published insertion (journal Figure 8, arXiv Figure 14). After the three prescribed deletions in the marked hexagon, the surviving long diagonal $uv$ separates two quadrilaterals; both diagonals of each quadrilateral survive and cross once. Put the fresh vertex $w$ close to the middle of $uv$ on the first side. Join it to $u,v$ in the sector incident with $uv$, without crossings. Its joins to the other two vertices on that side each cross one old diagonal. Its join to one vertex other than $u,v$ on the far side crosses $uv$ and one diagonal there. These five joins form a noncrossing star. This costs $0+0+1+1+2=4$ crossings. One may use the coordinates in the verifier inside a model hexagon. The two quadrilaterals cut by their crossing diagonals are disks divided into four triangles. Identifying corresponding triangles transfers the model to the original hexagon. All insertions take place in disjoint interiors. The final removed chord in each full 2-plane polygon has exactly two crossings within that polygon. The polygons are edge-disjoint and their saturated chords have no further crossings. Consequently
   $$
   X(J)\le X(D_2)+4C-2(P+H). \tag{5}
   $$
5. Apply (1) to $J$. Combining its vertex and edge counts with (5) gives
   $$
   X(D_2)\ge 3e(J)-11(N+C)-4C+2(P+H)
   =4N-6C-3U+3L-P-H.
   $$
   Inserting this in (3) gives $X(G)\ge 5A+4B+3C+4N+3L-P-H$, where $X(G)$ denotes the crossing count of the fixed minimum drawing.
6. Define the two nonnegative slacks in (4) by $W=2N-3P-4H-4C-T$ and $Z=C+H+4L+2T-B$. Subtracting the right side of (2) from the last lower bound leaves **exactly**
   $$
   \frac{5A}{6}+\frac H6+\frac{7L}{3}+\frac Z6+\frac W3\ \ge\ 0. \tag{6}
   $$
   This proves (2). The bound is asymptotically sharp on the interval $5N\le m\le6N$ by the published filled-pentagon/filled-hexagon constructions. An individual filled $s$-gon contributes $s/2+s(s-3)/2$ edges, $\binom{s}{4}$ crossings, and $(s-2)/2$ units of $N$. For both $s=5,6$ these satisfy (2) at equality before any necessary construction boundary adjustments. [Conjecture 5.7 and tight examples](https://doi.org/10.1007/s00454-006-1264-9)

## 3. From the linear bound to the classical Crossing Lemma

A simple topological 4-plane drawing on $n\ge3$ vertices has at most $6N$ edges. For $m>6N$, remove edges with at least five crossings until $6N$ remain, then apply (2) to the surviving graph. For $m\le6N$, (2) itself implies the following line. Hence in both regimes
$$
\operatorname{cr}(G)\ge5m-\frac{45}{2}N. \tag{7}
$$
This lowers the previous intercept $203/9$ by $1/18$. The simple 4-plane bound is valid for disconnected graphs as well. If using the connected formulation, apply it to each abstract component with at least three vertices, redraw different components separately, and include at most one edge per two-vertex component. If all components have at most two vertices, $m\le n/2\le6(n-2)$. The extremal reductions involving loops and multiedges in the simplified 4-plane paper are internal to its proof. [4-plane theorem](https://arxiv.org/abs/2509.20999v3)

Here is the sampling argument in a form that can be used twice. If every simple graph, including orders 0, 1 and 2, satisfies $X\ge a m-b n$, retain each vertex independently with probability $0<p\le1$. Edges survive with probability $p^2$ and crossings in the fixed minimum drawing survive with probability $p^4$, since the four endpoints are distinct. The inherited drawing has at least as many crossings as the minimum of the surviving graph. Taking expectations gives the universal line
$$
X\ge (a/p^2)m-(b/p^3)n. \tag{8}
$$
For $a,b>0$ the choice $p=qn/m$, $q=3b/(2a)$, gives $X\ge K(a,b)m^3/n^2$ for $m\ge qn$, with $K(a,b)=4a^3/(27b^2)$. Indeed the derivative of $(az-b)/z^3$ is $(3b-2az)/z^4$. Replacing $N$ by $n$ in (7) gives the small-order-compatible line, which is trivial at orders below three.

Start with a minimum drawing. Delete edges with at least six current crossings until the residual drawing $R$ is 5-plane. Write $r$ for its edge count and retain all isolated vertices. The GD 2026 theorem gives $r\le7(n-2)\le7n$ when $n\ge3$. Orders zero through two satisfy $r\le7n$ directly. No maximality or connectivity assumption is required. Each deletion accounts for distinct crossings absent thereafter. Thus $X\ge6(m-r)+X(R)$. [GD 2026 density theorem](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.GD.2026.33)

Apply (8) **to this residual graph** with fixed $p=27/28$, which optimizes (7) at the upper density $r/n=7$. The resulting slope $5/p^2$ is smaller than six. Therefore
$$
X\ge6m-(6-5/p^2)r-(45/2)p^{-3}n
\ge6m-\frac{64414}{2187}n. \tag{9}
$$
The intercept is $42-343K(5,45/2)=42-343(80/2187)$. Apply (8) once more to (9). This proves the short exact version of the main result,
$$
\boxed{\operatorname{cr}(G)\ge\frac{38263752}{1037290849}\frac{m^3}{n^2}
\quad\text{if }m\ge\frac{32207}{4374}n.} \tag{10}
$$
The reciprocal is between 27.10896 and 27.10898. The threshold is about 7.36328. All constant-size corrections were weakened in the valid direction before sampling. The proof does not identify a sampled drawing's crossing count with its graph's minimum.

## 4. Independent proof from two published theorems

Use the published line $X\ge5m-(203/9)n$ in place of (7). In the same 5-plane residual, fix $p=29/30$. Equation (8) gives $X(R)\ge(4500/841)r-(21000/841)n$. Since $4500/841<6$, substitution into $6(m-r)+X(R)$, followed by $r\le7n$, gives $X\ge6m-(24822/841)n$. An outer sample with $q=12411/1682$ proves
$$
\operatorname{cr}(G)\ge\frac{5658248}{154032921}\frac{m^3}{n^2},
\qquad m\ge\frac{12411}{1682}n.
$$
This already beats $648/17689$. The earlier cubic estimate gives $10500/841$ crossings per vertex at density seven, compared with $112/9$ from its underlying line. The argument uses a fixed affine support throughout the residual density range, so no concentration or interchange of a maximum and an expectation is required. [Büngener–Kaufmann, Theorem 4](https://jgaa.info/index.php/jgaa/article/download/3000/3042/3937) · [GD 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.GD.2026.33)

## 5. A further exact gain from the integer number of crossings at a vertex

Suppose $X\ge a m-b n$ holds for every simple graph, including small orders, where $a$ is a positive integer and $r=b-\lfloor b\rfloor$ lies strictly between zero and one. For a vertex $v$ let $d_v$ be its degree, $x_v$ the number of crossing points on incident edges, and $g_v=x_v-a d_v+b$. In a minimum drawing the four endpoints at each crossing are distinct, so $\sum x_v=4X$. We have $g_v\in r+\mathbb Z$. The line joining the points at $r-1$ and $r$ on the graph of the positive part yields
$$
(g_v)_+\ge r g_v+r(1-r).
$$
Equality holds at both these points. On either side, the difference grows with the integer distance from them.

Independently delete each vertex with $g_v>0$ with probability $t$, retaining all other vertices. For a crossing with $k$ eligible endpoints, the probability of removal is $1-(1-t)^k\ge kt-\binom{k}{2}t^2\ge kt-6t^2$. The expected number of removed edges is at most $t\sum_{g_v>0}d_v$. Apply the initial affine bound to the remaining graph, then restore all removed crossings. This gives
$$
X\ge a m-b n+t\sum_v(g_v)_+-6t^2X.
$$
Since $\sum g_v=4X-2a m+b n$, rearrangement gives a new universal affine bound $X\ge a' m-b' n$ with
$$
D=1-4rt+6t^2,\qquad
a'=\frac{a(1-2rt)}D,\qquad b'=\frac{b-rt(b+1-r)}D. \tag{11}
$$
Our choices all have $D>0$. This proof accounts explicitly for a crossing removed by two or more eligible vertices.

1. Apply (11) to $(5,45/2)$ with $t=1/474$. The resulting pair is $(186835/37289,1683253/74578)$.
2. Use the fixed inner sample at density seven and the 5-plane deletion of §3. For an incoming pair $(a,b)$ the inner probability is $3b/(14a)$. Its transported slope is below six, giving the outgoing pair $(6,42-343K(a,b))=(6,2270569533806/77091707043)$.
3. Apply (11) again, with $t=1/642$. The resulting pair is
   $$
   (a_*,b_*)=
   \left(\frac{31729601863717296}{5280873322667633},
   \frac{155862442360384974}{5280873322667633}\right).
   $$
4. The outer sample (8) gives the exact coefficient $K(a_*,b_*)$ for $m/n\ge 3b_*/(2a_*)$. The reciprocal lies strictly between $27.108070$ and $27.108071$. The exact threshold is $728329169908341/98846111724976<7.369$. Rounding the coefficient downward gives the headline. The probabilities were selected for a short reproducible rational certificate. No optimality claim about these probabilities is needed.

## 6. Edge-density LP, binding cases and the next round

**The original transfer template.** Let $\alpha$ be the charge per edge incidence, $w$ the wedge payment and $s=\alpha-w$ the side payment. A single wedge and a single paying side suffice for a one-vertex triangle. The LP maximizes $\alpha$ with the proof's sufficient inequalities, including $2s\le w$. It covers the numerical branches of Propositions 8–9, Lemmas 10–16 and Appendix A of the 5-plane paper. The geometric case exclusions are inputs from that paper. The program enumerates the feasible vertices in exact arithmetic. [BFKP §4 and Appendix A](https://arxiv.org/html/2505.24364v3)

| Source case | Charge or requirement |
| --- | --- |
| Ordinary Q face with $x$ original corners, $y$ sides | At least $x+y-4-yw-x\alpha$. For $y\ge5$ the extremal endpoint is $x=0,y=5$. The increments are $1-w$ and $1-\alpha$. |
| Q triangles and quadrilaterals | One-vertex triangle receives $w+s$. Two-vertex triangle retains $1-4s-2\alpha$. An all-crossing quadrilateral relays. A one-vertex quadrilateral retains $1-2w-2s-\alpha$. A fully original triangle retains $2-3\alpha$. |
| H face with $d$ removed edge incidences, $j$ shared | Its preliminary lower bound is $8-(6+2d-j)\alpha$. The branches $(11,0)$ and $(12,2)$ are both closed before any Q transfer. |
| One artificial side or neighboring ordinary six-hexagon | Receipt $2\alpha$ or at least $(8-6\alpha)/6$. |
| Large Q donor with $k$ charging neighbors | For $k=1,y=4$, receipt at least $2-w-3s-2\alpha$. For $k=1,y\ge5$, at least $2(1-\alpha)$. For $k>1,y\ge5$, at least $1+w-\alpha$, using $x\ge k$ and $y(1-w)\ge4$. For $y=4,k=2$, at least $(3-2w-3\alpha)/2$. For $k=3,4$, at least $(4-4\alpha)/k$. |
| Two- or three-vertex triangular Q donor | Weak, multiple-edge and strong budgets $u=1-2\alpha-3s$, $v=1-2\alpha-2s$, $z=1-2\alpha-s$. The fully original triangle contributes $j_3=(2-3\alpha)/3$. |
| H with twelve incidences, few charging sides | The sole-side and opposite-side cases are excluded in Lemma 16. In the two remaining two-side arrangements, each Q side supplies $z$ or $j_3$, and a shared incidence reduces the H cost by $\alpha$. |
| H with at least three charging sides | The cases have receipts at least $2u$ with a shared edge, or $4u$, $2u+v$, $2u+j_3$, or $3z$ in the nine-interior-edge case. The verifier retains the individual inequalities. |

The optimum is **exactly $2/7$**. A primal solution is $(\alpha,w,s)=(2/7,1/5,3/35)$. Either of the two H cases with preliminary bound $8-28\alpha$ is a one-row dual certificate. Multiplying that row by $1/28$ gives $2/7-\alpha\ge0$. The added-side-only receipt yields the same obstruction. At the primal point the shared three-side case has surplus $2/35$, the full nine-interior-edge branch has $16/35$, and the mixed weak/weak/multiple branch has only $1/35$. This explains why optimizing the original weights alone cannot lower the density cap. These are binding proof inequalities. Their occurrence together in extremal graphs has not been established.

**Where Route B gained its improvement.** In the old scalar accounting, normalize $N=1$ and take $A=C=H=L=0$, $B=1$, $U=1/6$, $P=T=1/2$. This satisfies the published packing rows and gives exactly $67/9$ crossings at six edges per vertex. It is an algebraic witness, without an asserted drawing. The weighted face bound rules out this extremal value and raises it to $15/2$. Formula (6) identifies the conditions for the improved linear estimate to bind. Filled pentagonal and hexagonal regions explain why this particular slope is sharp.

**The 6-plane route.** The published 6-plane method charges a saturated H block eight units and spends $36(2/9)=8$ before borrowing anything. With the published caps seven and nine, the plain seven-slope calculation gives $4116/120409<648/17689$. A better threshold for a future seven-slope improvement can be read from the new cubic. At density $d$ the tangent slope is $3K d^2$. To improve by transporting this cubic to a seven-slope line at a new 6-plane cap, the cap should lie below $\sqrt{7/(3K)}$ and above the cubic's starting density. For (10) the contact lies between 7.95 and 7.96. A cap of nine cannot do this. The published lower constructions have slopes $6$, $31/5$, and $34/5$ for 4-, 5-, and 6-plane graphs respectively. Our proof uses caps $6,7,9$ where relevant and introduces no stronger cap for these classes. [Constructions and Theorem 19](https://arxiv.org/html/2505.24364v3)

**Round 2 priorities.**

1. Independently audit the identification of a five-paying pentagon with $F^2_5$ and the map from journal Proposition 14 and Figure 8 to (5). These are the two steps that distinguish the structural theorem from the short two-theorem corollary.
2. For a 5-plane density improvement, reopen the $(11,0)$ and $(12,2)$ branches together with the artificial-side branch. Since there are at most nine internal chords, the first two have at least two or one H-to-Q incidences respectively. An ordinary two-vertex triangle has $3/35$ left even before recovering any side payment. A strengthening needs a uniform allocation of these surpluses to simultaneous incident H blocks, with an explicit convention for artificial shared boundaries.
3. For a stronger *crossing* bound above density six, retain the nonnegative terms in (6) during the five-crossing deletions. The sharp sparse theorem leaves available the number of missing boundaries, the 2-plane full hexagons and the slack of the exterior-triangle bound. A useful next lemma would lower-bound one such remainder in terms of the extra edges in a dense 5-plane residual. The asymptotic equality constructions prevent a uniform improvement of (2) throughout the sparse interval.

## Verification and provenance

Run `python3 -B verify_r1.py` from this folder. The standalone script verifies the local charge rows, the geometric insertion in exact rational coordinates, the complete affine identity (6) on a coordinate basis, the original LP primal and dual certificates, and both sampling stages. It also checks all 29,188 labeled 2-plane chord subsets on convex polygons of orders 3 through 8 against the disk inequality. The latter is a falsification test. The face proof supplies the quantification over arbitrary topological drawings.

The 5-plane authors' May 2025 v1 advertised $340/49$ and $1/27.19$. Their July 2026 v3 and November 2026 proceedings give seven and $1/27.3$. Our main bound exceeds both advertised crossing coefficients. The outer 5-plane Theorem 1 in v3 actually states $4n-9$; the $4n-10$ figure applies to subcases of its proof. The result above concerns the ordinary crossing number of all simple graphs. [May v1](https://arxiv.org/abs/2505.24364v1) · [July v3](https://arxiv.org/abs/2505.24364v3) · [November proceedings](https://doi.org/10.4230/LIPIcs.GD.2026.33)

The journal paper explicitly retains Conjecture 5.7 as open, and an October 2026 primary paper still describes the same sparse bound as conjectural. The three supplied full texts, the journal versions and searches for later numerical and structural improvements formed the priority check. There has been no external referee review of this report. [JGAA §6](https://jgaa.info/index.php/jgaa/article/download/3000/3042/3937) · [October 2026 discussion](https://arxiv.org/html/2610.21017v1)
