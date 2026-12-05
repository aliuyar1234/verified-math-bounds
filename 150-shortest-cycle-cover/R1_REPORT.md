# Round 1 · Shortest cycle covers

## Result and prior work

Let $G$ be a finite bridgeless multigraph with $m$ edges, minimum degree at least three, and $b$ connected components. Loops count twice toward degree. There is a cover by three even subgraphs of total length

$$
\boxed{\operatorname{cc}_3(G)\ \le\ \frac{2434}{1521}m-\frac{62}{169}b.}
$$

Splitting each even subgraph into edge-disjoint circuits gives the same bound for the usual shortest circuit cover. The coefficient is approximately 1.600263. It improves $29/18$ by exactly $11/101$\{1,2,3,4\}$. For every bridgeless graph with arbitrary subdivisions and $m\ge1$, section 6 also proves $\operatorname{cc}_3(G)<5m/3-(\log_2 m+12)/25$.

**Priority matters.** Song and Zhu published the $29/18$ bound for the whole minimum-degree-three class. Lukoťka had already published $212/135$ for the cubic class, with $47/30$ for cyclically four-edge-connected cubic graphs. Kompišová and Lukoťka also publicly announced a bound below 1.589 for the whole minimum-degree-three class. Their conference abstract gives the claim without its proof. The 2020 journal paper by the same two authors gives a different, weaker numerical bound. I did not locate a full proof of the announced constant. The theorem here improves Song and Zhu's published coefficient, and a world-record claim would require resolving that earlier announcement. [Song–Zhu, Combinatorica](https://doi.org/10.1007/s00493-025-00191-x) · [Lukoťka, SIAM J. Discrete Math.](https://doi.org/10.1137/19M1241866) · [Conference abstract](https://csgt2019.tuke.sk/pdfs/LUKOTKA.pdf) · [Kompišová–Lukoťka, Electronic J. Combin.](https://doi.org/10.37236/9284)

A connected even subgraph can contain several independent cycles. Its edges can be reopened in stages after contraction. Each stage pays its own rounding saving. The second part of the proof uses the edge multiplicities in Lukoťka's construction when projecting a cubic expansion back to the original graph.

## A stronger parameterized statement

Delete isolates. First assume that $G$ is connected and has at least one vertex of degree at least three. Write $n=|V(G)|$, let $n_2$ be its number of degree-two vertices, and put

$$
s=\sum_{\deg(v)\ge3}(\deg(v)-3)=2m-3n+n_2.
$$

We prove both inequalities

$$
\begin{aligned}
\operatorname{cc}_3(G)&\le \frac{29m+n_2}{18}-\frac{s}{6}-\frac12, \qquad (1)\\
\operatorname{cc}_3(G)&\le \frac{212m+178n_2+62s}{135}. \qquad (2)
\end{aligned}
$$

Their convex combination gives $(2434m+596n_2)/1521-62/169$. Keeping the minimum of (1) and (2) gives the better estimate for each degree sequence. In particular, (1) retains Song and Zhu's coefficient on $n_2$ and improves their bound whenever $s>0$. A component with every vertex of degree two is a single circuit and costs precisely its number of edges. For disconnected graphs, apply these formulas separately to the components and take unions of corresponding even subgraphs.

## 1. A distribution on spanning even subgraphs of the core

Suppress the degree-two vertices. Denote the connected core by $K$. An edge $e$ of $K$ represents a thread of $w_e\ge1$ edges, possibly returning to its starting vertex. Thus $|E(K)|=m-n_2$ and $\sum_e(w_e-1)=n_2$.

Expand each vertex of $K$ into a tree of cubic vertices, keeping the expansion bridgeless. Here is an explicit existence argument that includes parallel edges and loops. At a vertex of degree $d\ge$\{1,2,3,4\}$, take a circuit through a half-edge there. Put one of the circuit's two incident half-edges on a new vertex together with a third half-edge, put the remaining half-edges on the old vertex, and join the two vertices by a new edge. The chosen circuit lifts across the new edge and witnesses that it is not a bridge. Any bridge consisting of an old edge would give a bridge after contracting the new edge. Thus each split preserves bridgelessness. The two new degrees are 3 and $d-1$. After $s$ splits we have a bridgeless cubic multigraph $H$ and a set $D$ of $s$ artificial edges. Contracting $D$ gives $K$. A vertex of original degree $d$ has a tree of $d-2$ vertices and $d-3$ artificial edges as its inverse image. Write $h=|E(H)|=m-n_2+s$.

Use Edmonds' perfect matching polytope theorem. On $H$, the vector with all entries $1/3$ has vertex sums one. An odd vertex set has an odd cut by cubicity, of size at least three by bridgelessness. The vector therefore satisfies every odd-set inequality. Decompose it into a probability distribution of perfect matchings $M$, and write $J=H-M$. Every edge belongs to $M$ with probability $1/3$. On any three-edge cut, every matching takes at least one edge by parity and the expected number is one. Every matching of positive probability therefore takes exactly one. It follows that $H/J$ has neither a one-edge cut nor a three-edge cut. Jaeger's four-flow theorem supplies a nowhere-zero flow on $H/J$ with values in $\Gamma=\mathbb F_2^2$. These classical inputs are also stated in the cited papers. [Edmonds](https://doi.org/10.6028/jres.069B.013) · [Kaiser et al., Theorem 10 in the preprint](https://arxiv.org/abs/0908.1423)

Project $J$ to $K$, then replace each of its real edges by its full thread in $G$, obtaining an even edge set $F$. At the expansion tree of a degree-$d$ vertex its projected degree is at least $2(d-2)-2(d-3)=2$. Consequently all original core vertices lie on $F$. The vertices outside $F$ have degree two. Write $f=|F|$, $d=|V(G)\setminus V(F)|$, and let $k$ be the number of components with edges in $F$. By the edge marginals,

$$
\mathbb E f=2m/3,\qquad \mathbb E d=n_2/3.
$$

The graph $Q=G/F$ has a nowhere-zero $\Gamma$-flow. Indeed, contract the remaining artificial edges of $H/J$ and subdivide matching edges back into their threads. Contraction preserves the flow equations by summing them over the identified vertices, and a subdivision repeats an edge label. There are $k+d$ vertices in $Q$, with loops allowed. This argument uses averages of $f$ and $d$ together and needs no claim about the number of omitted degree-two vertices for a factor selected solely by its maximum size.

## 2. Flow extension, one ear at a time

An ear of a connected partial subgraph is a path with both ends in that subgraph and all internal vertices new. The ends may coincide. One edge, including a loop, is allowed. Each nonempty component of $F$ has an ear decomposition starting from one vertex. Indeed, each edge of a connected even graph lies on a circuit. If some edge remains, by connectedness an unused edge incident to the constructed vertex set can be chosen. Follow a simple circuit containing that edge until the first return to the constructed vertex set. The part followed contains only unused edges and is an ear. Continue until all edges are included. An ear with $l$ edges adds $l-1$ new vertices. For all components together the number $r$ of ears therefore satisfies

$$
r=f-(n-d)+k. \tag{3}
$$

Order the ears component by component. Contracting all ears gives $Q$. Reopen them in reverse order. In the graph where the earlier ears are still contracted, the ear just reopened is a circuit. Its ends are identified by its earlier connected prefix, and its distinct internal vertices are outside that prefix. Reopened later ears remain present, and their edges do not identify vertices. This remains true for a closed first ear, a digon or a loop.

**Four-flow extension.** Start with the nowhere-zero flow on $Q$. When a circuit $P$ is reopened, the current flow extends over it. In cyclic order, the sum of the boundary demands on the circuit is zero by conservation at the previously contracted vertex. Fix an initial label and take successive partial sums of these demands. This assigns all labels consistently. A loop carries any label.

Apply Song and Zhu's Lemma 2.1 to this actual circuit with thread parameter one. It gives a new flow with exactly the same support outside $P$, and at most $\lfloor(|P|-1)/4\rfloor$ zeros on $P$. The loop case is immediate as well. Later steps preserve the zero/nonzero status of every already treated edge, including all exterior edges. The resulting flow thus has at most $\sum_P\lfloor(|P|-1)/4\rfloor$ zero edges and every zero is in $F$. Preserving the *support* is sufficient. The exterior labels may change. [Song–Zhu, Lemma 2.1](https://arxiv.org/html/2412.20874v2)

**Binary extension.** Any binary flow on $Q$ extends over the same ears using at most $\lfloor |P|/2\rfloor$ edges of each ear. The two lifts of a binary flow over a circuit are complementary on the circuit, so choose the shorter one. The lift keeps all previously assigned labels.

## 3. Two covers on the original graph

For the resulting four-flow and each nonzero $a\in\Gamma$, let $C_a$ comprise the edges labeled by the other two nonzero values. It is an even subgraph, being the support of a binary linear functional of the flow. Use the three sets $C_a\triangle F$ as cover A. Each exterior edge is used twice, each nonzero edge on $F$ once, and each zero edge three times. For ear length $l$, set $u(l)=1+((l-1)\bmod 4)$, in ${1,2,3,4}$. Then

$$
L_A\le 2m-f+2\sum_P\left\lfloor\frac{|P|-1}{4}\right\rfloor
=2m-f/2-\tfrac12\sum_P u(|P|). \tag{4}
$$

For cover B use a fresh nowhere-zero four-flow on $Q$. Randomly permute the names of its three nonzero colors $R,G,B$ uniformly. Recolor any monochromatic $R$-circuit to $B$ until the red subgraph is a forest, and do the same for $G$. A recoloring adds a constant group element on a circuit and preserves the flow and its full support. This procedure only removes red and green edges. It also removes monochromatic loops of those colors.

Write $a_R,a_G$ for the final red and green edge counts. Each of the $d$ untouched degree-two vertices initially has just one incident color by conservation. For each of red and green its probability of being absent there is $2/3$, and an absent color stays absent. A forest on $k+d$ vertices with $j$ isolated vertices from this specified set of $d$ has at most $k+d-j-1$ edges, since $k\ge1$. Therefore

$$
\mathbb E(2a_R+a_G)\le 3(k+d-1)-2d=3k+d-3.
$$

Fix an outcome at most this expectation. Lift the binary cycle $R\cup G$ arbitrarily to $U$ in $G$. Lift $R\cup B$ to $W$ by the short binary extension in section 2. The three even subgraphs $U,U\triangle F,W$ cover $G$. Their exterior multiplicities are three on red, two on green and one on blue. On $F$, the first two cover every edge once between them, and the third uses at most the sum of the half-ear bounds. If $o$ is the number of odd-length ears, this gives

$$
L_B\le m+3k+d-3+f/2-o/2. \tag{5}
$$

Take $5/6$ of (4) and $1/6$ of (5). Each ear pays at least $1/2$ because $5u(l)+(l\bmod 2)\ge6$. By (3),

$$
\begin{aligned}
\operatorname{cc}_3(G)
&\le 11m/6-f/3+k/2+d/6-1/2-r/2\\
&=11m/6-5f/6+n/2-d/3-1/2.
\end{aligned}
$$

Average over the matchings in section 1 and use $3n=2m+n_2-s$. This proves (1).

## 4. Projecting the cubic estimate with its edge multiplicities

Here is the precise published input. For a fixed two-factor $J$ of a bridgeless cubic graph $H$ such that $H/J$ has no odd cut smaller than five, let $N_J$ count the five-circuits of $J$ disjoint from all other five-circuits of $H$. Lukoťka's Lemmas 15–19 give two three-cycle covers $A_J,B_J$. The first uses each edge outside $J$ exactly twice. Their proof of Lemma 19 combines their respective upper estimates with weights $1/3,2/3$, giving
$$
\tfrac13|A_J|+\tfrac23|B_J|\le 14h/9+2N_J/3. \tag{6}
$$
Here vertical bars on a cover denote its total length. The weighted statement is in the proof, and is stronger than just the minimum of the two lengths. In the preprint, the repeated $C_1$ in the first displayed line of the proof of Lemma 18 is a typographical error. Its next line, Figure 3's numerical entries and the proofs of Lemmas 16–17 identify the two different terms. [Lukoťka, Lemmas 16–19 and Figure 3](https://arxiv.org/pdf/1901.10718)

The globally isolated five-circuits are vertex-disjoint. In a cubic graph intersecting at a vertex forces a common edge. There are at most $|V(H)|/5=2h/15$ such circuits. For any one $P$, its odd cut has size at most five and expected matching intersection at most $5/3$. If it has a chord then membership in $J$ forces all its cut edges into $M$, and its cut has size three or one. Size one is impossible, and every positive-probability matching meets a three-cut exactly once, so membership has probability zero. For a chordless $P$, this intersection is at least one in every matching and equals five if $P\subseteq J$. Thus $1+4\Pr(P\subseteq J)\le5/3$, and $\mathbb E N_J\le h/45$. Averaging (6) gives $212h/135$.

Contracting each expansion tree maps an even subgraph to an even subgraph and deletes exactly the artificial edge occurrences. The first cover loses at least $s+|D\cap M|$ occurrences, and the second loses at least $s$. The expected loss in the mixture is at least $s+(1/3)(s/3)=10s/9$.

Finally, restoring a thread of length $w_e$ adds its original multiplicity times $w_e-1$. Every edge has multiplicity at most three in both covers. An original edge in $M$ has multiplicity exactly two in the first cover. Thus its expected multiplicity in the first cover is at most $8/3$, and in the mixture at most $(1/3)(8/3)+(2/3)3=26/9$. The sum of extra thread lengths is $n_2$. Some projected cover has length at most
$$
\frac{212}{135}(m-n_2+s)-\frac{10}{9}s+\frac{26}{9}n_2,
$$
which proves (2). All cover choices and expectations here are finite. A minimum is bounded by the mean.

## 5. Exact optimization and what binds

For $n_2=0$ the coefficients of $s$ in (1) and (2) are $-1/6$ and $62/135$. Multipliers $124/169$ and $45/169$ sum to one and cancel those coefficients. Their weighted intercept is $2434/1521$, and their weighted constant term is $-62/169$. This proves the claimed theorem for connected graphs, hence for disjoint unions by summation.

The homogeneous two-row linear program is sharp at the exact primal point
$$
m=1,\qquad s=11/169,\qquad L=2434/1521 .
$$
Substitution makes both rows equalities. This establishes optimality for **these two inequalities**. Realization by actual graphs is a separate open issue.

The original fixed-flow obstruction can also be audited exactly. Give three quarters of the factor components length 5 and one quarter length 9. On a component of length $4t+1$, take the counts of the four partial-sum labels to be $t+1,t,t,t$. These counts admit a cyclic ordering with successive labels distinct for both lengths. Set the three exterior class counts equal to one each per factor component in the normalized relaxation. Then $m=9$ per component on average, $f=6$, and both principal cover expressions equal $29/2$ per component after dropping the finite forest offset. The coefficient is $29/18$.

Even allowing a global injective linear relabeling of a fixed two-bit exterior flow into three bits, with an independent additive translation on each factor circuit, does not remove this obstruction. The three exterior Hamming weights can only be $(1,1,2),(1,2,3),(2,2,2)$. All four interior labels occur, so a valid translation must lie outside their image plane. Minimizing interior Hamming weight over those four translations incurs respectively $9,7,7$ on a five-circuit and $17,13,13$ on a nine-circuit. The corresponding normalized lengths are $5/3,29/18,29/18$. This is a relaxation for a fixed exterior flow. It does not impose that the global counts form a graph realizing the obstruction. Four or more nonconstant binary coordinates cannot lower this value. Each costs two exterior edges per component on average on this ray, plus at least $2t$ internal edges on each circuit of length $4t+1$. Two nonconstant coordinates require a constant-one coordinate on every circuit to cover all four internal labels, giving the $(1,1,2)$ case. With three nonconstant coordinates, adding a constant-one coordinate costs the full circuit length and can save at most one edge over the optimal three-coordinate translation in the two remaining cases. This accounts for arbitrary numbers of globally linear coordinates with independent local translations.

## 6. A stronger logarithmic saving for all bridgeless graphs

For every bridgeless graph with $m\ge1$ edges, loops and arbitrary subdivisions included, write $g=5m/3-\operatorname{cc}_3(G)$. Then

$$
m < g\,2^{24g-12},\qquad
\boxed{\operatorname{cc}_3(G)<\frac53m-\frac{\log_2 m+12}{25}}.
$$

In particular the coefficient on $\log_2 m$ improves Song and Zhu's $1/42$ to $1/25$. The implicit bound gives $g\ge(\log_2 m-\log_2\log_2 m)/24$ for $m\ge2$ by considering $g\le\log_2 m$ and $g>\log_2 m$ separately.

To prove this, first take a connected component containing a vertex of degree at least three. Put $a=m-n_2$ and let $v_*$ count vertices of degree at least three. Counting the ends of the $a$ core edges gives $3v_*\le2a$. Choose a factor from section 1 with $f\ge2m/3$ and decompose its projected core edges into edge-disjoint simple circuits. Expand their threads. Circuits can meet at vertices. The procedure treats these circuits successively. On every step it preserves the zero set outside the circuit being treated.

Fix one such circuit $C$, of total length $L$, with $j$ core edges. It visits $j$ distinct core vertices (also for a loop or digon), hence $1\le j\le v_*$. Order its thread lengths $w_1\le\cdots\le w_j$ and set $S_i=\sum_{h=1}^i w_h$, $S_0=0$. For any $i$, contract the first $i-1$ threads within $C$. They form a forest since at least one core edge of this simple circuit remains. The image of $C$ is again a circuit and every remaining edge is in a thread of length at least $w_i$. Contraction affects endpoint identifications, and each remaining expanded path still has its original degree-two internal vertices. If the component is itself a circuit, a constant nonzero label solves it directly.

Project the current flow under this contraction, apply Song–Zhu Lemma 2.1 with $q=w_i$, and lift across the contracted forest. Such a lift exists by solving the vertex equations successively from the leaves, with the last equation valid by conservation at the contracted vertex. The number of newly zero edges in the restored forest is at most $S_{i-1}$. On $C$ we therefore obtain
$$
4Z_C \ \le\ L-S_{i-1}-w_i+4S_{i-1}
=L-(w_i-3S_{i-1}).
$$
All support outside $C$ was preserved. If the remaining contracted circuit consists of a single loop, that loop, or the full thread returning to one vertex, can directly be assigned an arbitrary nonzero constant on its degree-two interior, preserving all other labels.

Let $D=\max_i(w_i-3S_{i-1})$. From $S_i\le4S_{i-1}+D$ and $S_0=0$ we obtain $L\le D(4^j-1)/3$. Choosing an index attaining $D$, the above bound gives $4Z_C\le L-3L/(4^{v_*}-1)$. Start with an extension of the flow on $G/F$ and perform this construction on each circuit. Preservation of exterior support keeps the earlier estimates valid. Cover A of section 3 gives
$$
\operatorname{cc}_3(G)\le 2m-
 \left(\frac12+\frac{3}{2(4^{v_*}-1)}\right) f
\le \frac53m-\frac{m}{4^{v_*}-1}.
$$

Thus $m\le g(4^{v_*}-1)<g\,2^{4a/3}$. Inequality (1) also gives $g\ge a/18+1/2$. Substituting $4a/3\le24g-12$ proves the implicit bound. A pure circuit has $g=2m/3$ and satisfies it directly because $24g-12\ge4$ even for $m=1$. For multiple edge-containing components, their optimal three-cycle lengths add, since the restrictions of each cycle form cycles and conversely corresponding cycles can be united. Thus $g=\sum g_i$ and $\sum m_i<\sum g_i2^{24g_i-12}\le g2^{24g-12}$. Finally $g\le 2^g$ for $g\ge0$, so $m<2^{25g-12}$, which gives the displayed explicit estimate.

## 7. Hostile checks and next mathematical targets

Run `python3 verify_r1.py` from this folder. The script uses Python's standard library. Edge IDs preserve parallel edges and loops. The matching distribution, its edge marginals, and the final LP certificate use exact rational arithmetic. The graph checks construct actual covers and check binary parity at every vertex, edge coverage and multiplicities. Every reverse ear step checks the current flow equations and its local bound. A repair of a balanced four-flow checks that the exterior zero set is exactly preserved.

The named suite includes Petersen, both Blanuša and both Loupekine snarks, the flower snarks $J_5,J_7$, five additional generalized Petersen graphs, cubic digons, a cyclic two-cut and a cyclic three-cut, noncubic graphs, loops, and unequal and uniform subdivisions. A 76-edge contracted prism falls inside the narrow interval where the two bounds cross. Cases with original vertices shared by several factor circuits exercise the extra ears. A four-rim wheel shows explicitly that keeping exterior flow *labels* fixed can force a zero on the rim, although preserving exterior *support* permits a repair. The run checked 25 graphs, 210 factor-level constructions, 105 explicit cubic-mixture witnesses, 5,993 ear lifts and 56 weighted circuit witnesses. For the cubic mixture check, the script constructs both covers and verifies their weighted lengths on every matching in the selected distribution. [Blanuša graph definitions](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/smallgraphs.html) · [Loupekine edge lists, section 5](https://arxiv.org/pdf/1207.3032)

Three concrete targets remain.

1. **The $8/5$ threshold.** The current homogeneous coefficient exceeds $8/5$ by just $2/7605$. For $n_2=0$, (1) already gives $8m/5$ when $s/m\ge1/15$, and (2) gives it when $s/m\le2/31$. The uncovered interval has width $1/465$. One sufficient target is to improve the coefficient of $s$ in (2) from $62/135$ to $4/9$, without increasing its constant coefficient. This would require an extra expected saving of $2s/135$ in the projection. Improving the projected cost of pentagons and six-circuits containing artificial edges is a specific place to look.
2. **The two-factor bottleneck.** Equality in the estimate of $\mathbb E N_J$ requires isolated pentagons covering essentially every cubic vertex and matching cuts using essentially only one or five spokes. If many use three spokes, the exact identity $\Pr(5)=1/6-\Pr(3)/2$ for a chordless pentagon improves (2). At the same time (1) loses whenever a projected ear has length other than one modulo four. A joint inequality connecting these two losses would improve the two-row LP.
3. **Small cuts and priority.** The proof already allows loops and all two- and three-edge cuts. In particular, no inductive assertion about gluing shortest covers across a small cut is needed. A proposed gluing argument must control boundary multiplicities. Obtaining the full proof behind the earlier 1.589 announcement would clarify which discharging ideas already exist and set a sharper target for a record claim.
