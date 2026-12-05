# Round 2 · Shortest three-cycle covers

For a finite bridgeless multigraph write $m=|E(G)|$ and let $L=\mathrm{cc}_3(G)$ be the minimum total length of three even edge sets covering its edges. A loop contributes two to the degree. Splitting the even sets into circuits gives an ordinary circuit cover of the same length.

| Graph class | Bound proved here | Numerical comparison |
|---|---|---|
| Minimum degree at least three, with $b$ components | $L\le (2347/1467)m-(59/163)b$ | $2347/1467=1.5998636673\ldots =8/5-1/7335$ |
| Cyclically four-edge-connected cubic | $L\le (3877/2475)m$ | $3877/2475=1.5664646464\ldots =47/30-1/4950$ |
| Connected bridgeless cubic | $L\le \max (14m/9, 212m/135-1/3)$ | An additive improvement at the published leading coefficient |
| All bridgeless graphs, $m\ge 1$ | $L<5m/3-(\log_2 m+6)/13$ | The implicit estimate has asymptotic logarithmic coefficient $1/12$ |

The first result passes $8/5$ unconditionally. The minimum-degree-three coefficient remains above 1.589. The unrestricted cubic leading coefficient remains $212/135$. The cyclically four-edge-connected result improves Lukoťka's published coefficient on the stated class. A 2019 conference abstract already announces a coefficient below 1.589 for minimum degree three. Its numerical claim precedes this work. The bounded literature check does not establish absolute priority. A 2026 result of Luo, Ye, Hao and Zhang gives separate bounds under stronger cyclic odd-connectivity assumptions. [Lukoťka](https://doi.org/10.1137/19M1241866) · [Kompišová–Lukoťka announcement](https://csgt2019.tuke.sk/pdfs/LUKOTKA.pdf) · [Song–Zhu](https://doi.org/10.1007/s00493-025-00191-x) · [Luo et al.](https://doi.org/10.1002/jgt.70026)

## 1. What the two published covers actually do

Use the cubic expansion and perfect matching distribution in R1, sections 1–3. For a connected graph with a nonempty core, write $n_2$ for its number of degree-two vertices, $a=m-n_2$ for the number of core edges, $s=\sum_{\deg v\ge 3}(\deg v-3)$, $H$ for the bridgeless cubic expansion, $h=a+s$, and $D$ for its forest of $s$ artificial edges. Its cubic vertex count is $n_H=2h/3$. A matching $M$ has every edge marginal $1/3$, $J=H-M$, and $Q=H/J$ has no odd cut of size one or three. Throughout, the three nonzero values of the two-bit flow are called red, green and blue.

Lukoťka's Lemma 15 supplies a good flow for each such $J$. In Lemma 16, cover A uses every matching edge twice and a factor edge once, with two extra occurrences at a zero. In Lemma 17, the initial six color permutations are equiprobable. **After** the permutation, monochromatic red or green circuits in $Q$ are recolored blue. The final matching multiplicities are respectively $3,2,1$. On the factor, two of the even sets are complementary, and the third is one of two complementary binary lifts on each circuit. In particular every factor edge has multiplicity at most two in B. A matching edge which is a loop in $Q$ finishes blue for every permutation. For example take a Hamiltonian factor of $K_4$, and mark either chord as the single artificial edge. Thus assigning mean multiplicity two to every matching edge *after pruning* would give an incorrect projection. The suggested $3/2$ loss would indeed yield $1823/1152=1.582465\ldots$ if independently proved.

Put $z_C=|Z\cap C|$ in the good flow. On a length $i$ factor circuit, the A charge is $2i+2z_C$, with one unit from each matching incidence. For B the generic charge is

$$
b^{*}(i)=3i/2+\lfloor i/2\rfloor +3.
$$

It consists of one unit per factor edge, half a unit per matching incidence, the short third lift, and forest charges two red and one green. Relative to this generic charge, the savings in Figure 3 are two for a digon, one for a square, one for a six-circuit, and one for the designated $P_2$ of a paired block. All other B types have generic charge. A $U$ or $P_1$ pentagon is zero-free in the good flow. A pair has at most one $P_2$. An $N$ pentagon is a factor circuit globally disjoint from all other graph pentagons. Its generic A and B ceilings are 12 and $25/2$. The $1/3,2/3$ mixture of the ceilings sums to at most $14h/9+2N_J/3$, where $N_J$ counts selected $N$ pentagons. These are the definitions, tables and proof of Lemmas 15–19 in the supplied preprint. The numerical mixture uses divisor three as specified in Lemma 18 and verified by the entries themselves. [Local primary text](/Users/user/Developer/math/150-shortest-cycle-cover/refs/1901.10718v1.txt) · [Published paper](https://doi.org/10.1137/19M1241866)

For ordinary long factor circuits, Song–Zhu Lemma 2.1 can replace Lemma 11 during step 3 of Lemma 15, after reopening the relevant circuit and extending the flow. This gives $z_C\le \lfloor (i-1)/4\rfloor$ also at multiples of four starting at 20. The earlier $U$ circuits stay zero-free because exterior support is preserved. The six-circuits and paired blocks are processed later by their own steps. The other results below can use the original Figure 3 ceilings unchanged.

## 2. A projection that saves an extra $s/45$

Let $\mathcal{P}$ be the set of chordless globally isolated pentagons of $H$, $p=|\mathcal{P}|$, and $u=n_H-5p$. They are vertex-disjoint. A chorded pentagon cannot belong to $J$, since its odd cut has at most three edges and every three-cut meets $M$ exactly once. For $P \in \mathcal{P}$ write $\pi_P=\Pr (P\subseteq J)$. The cut of $P$ has five edges, with expected matching intersection $5/3$. Its intersection has size one, three or five, with five precisely when $P\subseteq J$. Thus $\pi_P\le 1/6$. The deficit is exactly half the probability of three spokes.

Root each tree of $D$ and assign every dummy edge to its child vertex. Each vertex receives at most one edge. For $P \in \mathcal{P}$, let $i_P$ count assigned edges internal to $P$, and $x_P$ count edges assigned to its vertices that leave $P$. Then $i_P+x_P\le 5$. At most $u$ edges are assigned outside the pentagons.

**Saving in A.** Whenever a selected $P$ has an internal dummy, contract its internal dummy edges. They form a proper forest. The remaining circuit has length between one and four. Project the good flow, apply Song–Zhu Lemma 2.1 to this circuit, and lift over the contracted forest by leaf elimination. All remaining real edges on $P$ are now nonzero and the exterior support is unchanged. For a loop the label can be chosen directly. Treat all marked pentagons successively. On the core this saves two over the Figure 3 ceiling of 12, *in addition* to deducting one per factor dummy and two per matching dummy. If $P$ was already zero-free the same two units were already slack in its ceiling. B uses the original good flow. [Song–Zhu, Lemma 2.1](https://arxiv.org/abs/2412.20874)

**Saving in B.** For the fixed matching mark each dummy assigned to a vertex of a selected $P$ that leaves $P$. All marked edges belong to $M$. Each joins distinct vertices of $Q$, since the selected pentagon is chordless. Call this set $T$. Contract $T$ in $Q$ *before* pruning. Its graphic rank $r_T$ is the decrease in vertex count. In each nontrivial merged group of $k$ vertices there is at least one selected pentagon. If all $k$ are selected, the group contains at most $5k/2\le 5(k-1)$ marked edges. Otherwise the selected vertices number at most $k-1$ and have at most $5(k-1)$ assigned edges. Consequently

$$
5r_T\ge |T|=\sum_{P\subseteq J} x_P .
$$

Start on $Q/T$ with the projected good flow and the usual random permutation. Prune red and green monochromatic circuits to blue. On every surviving matching edge the support stays full and both red and green can only disappear. To restore $T$, assign zero to the non-tree edges of each merged group and lift over a spanning tree by leaf elimination. Matching edges with zero labels in this lift are artificial and disappear on projection. Lift to the factor circuits. Where the boundary is unchanged one may keep the original permuted internal labels. For the third binary lift, minimize the number of real edges used on each circuit. Under projection the three even sets cover every real edge.

Give each real matching edge baseline one, each real factor edge baseline one, and budget $\lfloor i/2\rfloor$ additional third-lift edges on an original length $i$ circuit. This deducts the baseline of **all** dummies from the original charge. The remaining matching excess on real edges is at most twice the number of red forest edges plus the number of green forest edges on $Q/T$. Other, unmarked dummy edges can be included in this forest count for an upper bound.

For each forest color a graph on $v$ vertices has $v-\#\text{components}$ edges. The following reserves of components and third-lift savings retain the published discounts away from merged groups.

- An untouched digon or square misses respectively at least two or one of the initial three colors on its boundary. A missing red or green stays absent. The isolated forest vertex gives expected discounts of two or one after weighting the two forests.
- For an untouched six-circuit with an initially missing color, the same argument gives one unit. If all three are present, there are two incidences of each. When the boundary changes, a pruned color loses both its incidences there by parity. Its isolated forest vertex supplies at least one unit. When the boundary is unchanged, Property 4b of the good flow makes the size of the third lift even. Its shorter choice has size at most two, saving one against three.
- An untouched pair containing a $P_2$ has an initially missing color on the six-edge boundary of its assigned two-pentagon block, by Property 5. When this color is red or green, the two vertices of the pair have no edge of that forest leaving them. They supply at least one component between them. The expectation gives one unit. Intact protected pairs are disjoint, and the other isolation reserves above use different vertices.
- In a merged group use the generic charge. If any member of a protected pair is touched, discard its single pair discount everywhere. Allocate this loss once to a touched member of the pair. Every touched non-$N$ vertex can thus lose at most two units of discount, and touched $N$ vertices have no discount to lose.

A group of $k$ vertices saves $3(k-1)$ generic forest units. Its possible losses are at most $2(k-1)$ because it contains an $N$. Pair losses spanning two groups are allocated once. Summing, B gains at least $r_T$ in expectation over the palettes in addition to the baseline dummy deduction. This argument also covers noncontiguous identifications, parallel marked edges, quotient loops, and the case in which $Q/T$ has one vertex.

**Average over matchings.** The baseline projection saves $s+(1/3)\mathbb{E}|D\cap M|=10s/9$ in the mixture. The ordinary cubic ceiling $212h/135$ has slack $u/45+(2/3)\sum_P(1/6-\pi_P)$ against the pentagon count. The further savings from A and B, together with this slack, are at least

$$
\frac{u}{45}+\frac{2}{3}\sum_P\left[\frac{1}{6}-\pi_P+
 \pi_P\left({\mathbf{1}}_{i_P>0}+\frac{x_P}{5}\right)\right] \ge \frac{s}{45}.
$$

For each bracket the minimum on $[0,1/6]$ occurs at an endpoint. After multiplying by $2/3$ it is at least $\min (1,{\mathbf{1}}_{i_P>0}+x_P/5)/9\ge (i_P+x_P)/45$.

Restoring subdivisions costs at most $20n_2/9$ in expectation. In A a given real edge costs exactly two if matched and at most three otherwise, so its mean is at most $8/3$. In B a real factor edge costs at most two. A real matching edge has initial mean two over the independent palette, and pruning can only lower its multiplicity. Artificial forest lifts do not change it. The weighted mean is at most $(8/3)/3+2(2/3)=20/9$.

This proves the two rows

$$
 L\le (29m+n_2)/18-s/6-1/2,\qquad 
 L\le (212m+88n_2+59s)/135 .
$$

The first row is R1, equation (1). Weights $118/163,45/163$ cancel $s$ and give $L\le (2347m+323n_2)/1467-59/163$. The homogeneous two-row LP has equality at $s/m=11/163, n_2=0$. Thus further improvement to 1.589 needs another inequality or a stronger row. Pure-circuit components cost precisely $m$, and for all other components the indicated bounds add. The $8/5$ result makes no flow-conjecture assumption.

## 3. Cyclically four-edge-connected cubic graphs

Write $n=|V(H)|$. A nontrivial cyclically four-edge-connected cubic graph containing an isolated pentagon has no triangles. A triangle has a three-edge cut with a cycle on the other side when $n\ge 6$. The same small-cut observation excludes digons. An isolated pentagon is chordless. The five neighbors reached by its spokes are distinct. A shared neighbor of adjacent pentagon vertices gives a triangle. A shared neighbor of nonadjacent vertices gives another pentagon using their length-three arc. Cases with no isolated pentagons already satisfy $14h/9$.

Let $A$ consist of all $5p$ vertices in the isolated pentagons, let $a_0$ count the edges between different such pentagons, and let $b_0$ count edges with both ends outside $A$. Counting the edges between $A$ and its complement in two ways gives

$$
20p=3n+2a_0-2b_0.
$$

Call a pentagon clean when all five outside neighbors lie outside $A$ and all their neighbors lie in $A$. At most $2a_0$ pentagons are spoiled by inter-pentagon edges. Each endpoint incident with an outside–outside edge has at most two neighbors in $A$, so at most $4b_0$ more are spoiled. Each clean pentagon shares an outside neighbor with at most ten other clean pentagons. Greedily choose $t\ge (p-2a_0-4b_0)/11$ centers with disjoint outside neighborhoods.

Build a fractional perfect matching $y$. Start at $1/3$. Give every inter-pentagon edge weight $1/5$, as in the proof of Lukoťka's Theorem 2. At each center keep the spokes at two adjacent vertices at $1/3$, and raise the other three spokes to $3/5$. At each of the three receiving outside vertices lower its other two edges to $1/5$. Cleanliness guarantees these are spokes to pentagons. Distinctness and the disjoint neighborhoods guarantee that these are spokes of noncenters and receive at most one change.

Restore vertex sums on each pentagon. At a center, assign $7/15$ to the edge joining the two unchanged spoke vertices and $1/5$ to the four other internal edges. On any noncenter, every changed spoke fell by $2/15$. Compensate at its vertex by adding $1/15$ to both incident pentagon edges and the opposite pentagon edge, and subtracting $1/15$ from the other two. Vertex sums hold at all five vertices. Each internal edge can receive at most two negative contributions, so its final weight is at least $1/5$. Thus all vertex sums are one and all edge weights are at least $1/5$. Every odd cut either isolates one vertex on a side or has size at least five. Edmonds' theorem gives a matching distribution with marginals $y$. Its complements meet the hypotheses of Lukoťka's Lemma 19.

For each pentagon $P$, use **both** bounds

$$
 \Pr (P\subseteq J)\le 
 \min \left(\min_{e \in \delta (P)}y_e, 
 \frac{\sum_{e \in \delta (P)}y_e-1}{4}\right).
$$

The first follows since selection requires every spoke. On a center the bounds are $1/3$ and $11/30$, giving a strict saving of $1/30$. Summing the second bound over all pentagons gives $p/6-a_0/15$. The inter-pentagon changes count twice, and at each modified outside vertex the changes in the three spokes cancel. Hence

$$
\begin{aligned}
\mathbb{E} N_J &\le p/6-a_0/15-t/30\\
&=n/40-a_0/20-b_0/60-t/30\\
&\le 27n/1100-(73a_0+7b_0)/1650 .
\end{aligned}
$$

Now apply $L\le 14h/9+(2/3)\mathbb{E} N_J$ and $n=2h/3$. The coefficient is $14/9+3/275=3877/2475$. On graphs with nontrivial three-edge cuts, the same $1/5$ coordinate floor does not certify their cut sums. Section 2 instead uses the uniform-marginal face of the matching polytope for that class.

## 4. All cubic graphs and the limitation of the two-row table

For a fixed $J$ with $N_J>0$, each red and each green forest on $Q$ has a component containing a selected $N$ vertex. This component is distinct from every reserve charged for an isolated small circuit or a closed protected pair in section 2. Hence the B estimate saves another three units, and the mixture saves two. For a connected cubic graph, putting $\mu =\mathbb{E} N_J$ gives

$$
 L\le 14h/9+(2/3)\mu -2\Pr (N_J>0).
$$

If $p>0$, then $\Pr (N_J>0)\ge \mu /p$ and $\mu \le p/6$. For $p\le 3$ the last two terms sum to at most zero. For $p\ge 3$ they sum to at most $p/9-1/3$, with $p\le 2h/15$. This proves the additive cubic bound in the table. The $p=0$ case follows directly.

There is an exact obstruction to improving the unrestricted leading coefficient just by retuning the A/B mixing weights, even after upgrading all long circuits by Song–Zhu. Give the normalized Figure 3 relaxation three $N$ circuits, one length-nine circuit, and eleven length-six circuits. The totals are 90 vertices, 135 edges, and **212 in each cover row**. The allowed pentagon mean $n/30=3$ is saturated. The analogous old cyclically four-connected relaxation uses sixteen six-circuits, with 120 vertices, 180 edges and **282 in both rows**. Scaling these vectors makes finite forest offsets negligible. These are LP certificates, with fractional expectations allowed. Graph realization is a separate constraint. Section 3 improves the second relaxation by adding the individual spoke bound.

## 5. Doubling the logarithmic saving asymptotically

Fix a simple circuit of $j$ core threads, of lengths $w_1\le \cdots \le w_j$, with total length $\ell$. Fix the support outside that circuit of an existing two-bit flow. Define $z$ as the minimum weighted number of zeros on the circuit among flows with this prescribed exterior support, and put $\Delta =\ell -4z$. Adding a constant along the entire circuit permutes its four label classes. Consequently, in **every** admissible flow each class has weight in $[z,\ell -3z]$. This interval has width $\Delta$.

We use an intermediate alternative from the **proof** of Song–Zhu Lemma 2.1. On a circuit all of whose threads have length at least $q$, with prescribed admissible exterior support, either a flow misses a label on that circuit or two flows with this exterior support have zero counts differing by at least $q$. To see it, take the longest two-label segment over the admissible flows as in that proof. If it is the entire circuit, two labels are absent. Otherwise the proof constructs a switch on a subarc and an exterior two-color path. A switch on the complementary subarc would lengthen the extremal segment if the returning endpoint lay beyond it. On the chosen subarc the labels therefore change from the pair $00,11$ to the pair $01,10$, after a translation and a permutation of labels. It contains an entire initial zero thread of length at least $q$. Outside the circuit the switch exchanges two nonzero labels, and elsewhere on the circuit the labels agree. This gives the pair with the claimed difference. A loop, or a full thread returning to one vertex, can directly be given a nonzero constant. [Song–Zhu, proof of Lemma 2.1](/Users/user/Developer/math/150-shortest-cycle-cover/refs/2412.20874v2.txt)

Put $S_i=\sum_{k\le i}w_k$. Contract the first $i-1$ threads. They form a forest as at least one edge of the core circuit remains. Project the given flow and apply the alternative on the surviving circuit with $q=w_i$. Lift any resulting flow across that forest by leaf elimination. Every lift preserves the originally prescribed exterior support.

- If some class is absent on what survives, translate it to zero there and lift. All zeros of the circuit are now confined to the prefix. Hence $z\le S_{i-1}$, giving $\ell \le 4S_{i-1}+\Delta$.
- Otherwise lift both flows of the alternative. The restored prefix can offset their difference in zero counts by at most $S_{i-1}$. The full zero counts both lie in an interval of width $\Delta$, so $w_i\le S_{i-1}+\Delta$. Therefore $S_i\le 2S_{i-1}+\Delta$.

When at most three threads survive, at most three labels appear, so the first case is available. If $j\le 3$, the entire circuit can be made zero-free. For $j\ge 4$, iterate the second case until the first is available, at latest at $i=j-2$. The prefix is then at most $(2^{j-3}-1)\Delta$. We have proved

$$
 \Delta \ge \ell /K_j,\qquad K_j=\max (1,2^{j-1}-3).
$$

Take the projected factor from R1 with $f\ge 2m/3$ and split its core edges into edge-disjoint simple circuits, each visiting at most $v_*$ vertices of degree at least three. Apply the local estimate successively. Earlier zeros remain controlled since each step preserves exterior support. Cover A gives

$$
 L\le 2m-f/2-f/(2K_{v_*}),\qquad m\le 3gK_{v_*},\qquad g=5m/3-L .
$$

For a connected graph with nonempty core, R1 gives $g\ge a/18+s/6+1/2$. The exact degree count is $3v_*=2a-s$, hence $v_*\le 12g-6-7s/3$. Since $v_*\ge 1$,

$$
 m\le (3/2)g 2^{12g-6-7s/3}.
$$

A pure circuit has $g=2m/3$ and directly satisfies the same estimate with $s=0$. Sum over edge-containing components, dropping the $s$-term and using $g_i\le \sum g_i=g$. For every $m\ge 1$ this gives $m\le (3/2)g 2^{12g-6}$. Since $2^g/g\ge e\log_e 2>3/2$ for positive $g$, the explicit inequality in the opening table is strict. The implicit version yields $g\ge (\log_2 m-\log_2\log_2 m+O(1))/12$ as $m$ grows.

## 6. Reproduction and limits

Run `python3 -B verify_r2.py` in this directory. The standard-library verifier uses exact rational matching distributions, flow values and inequalities. It finds a good four-flow separately for each tested matching, classifies $U/P_1/P_2/N$, tests the six-circuit parity condition, and constructs the six palette covers for that same matching. It checks edge coverage and even degree on the projected graph. Subdivision weights charge each occurrence along its entire thread. A separate exact matching decomposition exercises the nonuniform centers in section 3.

The suite includes 30 graphs and 132 uniform-distribution factor cases, with 792 projected palette covers. It includes both Blanuša and Loupekine pairs, flower snarks, Petersen with an attached wheel hub, a flower snark with an attached digon hub, two- and three-edge cuts, loops, and unequal subdivisions. A pentagonal inflation of $K_6$ supplies actual internal pentagon repairs and matching-edge contractions, including rank loss among parallel quotient edges. A pentagonal inflation on the size-three part of $K_{3,5}$ exercises the center perturbation. Thirteen cubic fixtures passed the explicit cyclic cut check and their tilted distributions supplied 69 further matching cases. The weighted circuit checks construct 79 witnesses across 31 inputs, including a Petersen subdivision with exponentially varying thread lengths. A separate planted-factor test also checked 180 palettes in which the merged neighbor was a digon, square, six-circuit, $P_2$, or a $P_1$ whose partner was $P_2$, among other types. The verifier includes the $K_4$ counterexample to the proposed post-pruning edge marginal. [Verifier](/Users/user/Developer/math/150-shortest-cycle-cover/verify_r2.py) · [Round 1](/Users/user/Developer/math/150-shortest-cycle-cover/R1_REPORT.md)
