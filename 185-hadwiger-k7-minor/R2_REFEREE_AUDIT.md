# Referee report on the seven-color claim

**Scope.** I reviewed the proof of seven-colorability, its finite certificate, the reproduction claims and the separate six-color appendix. I treated the cited results as external theorems, checked their statements against the papers and checked each application. I did not independently prove those external theorems or formally verify the manuscript. This distinction matters especially for the recent rooted-minor preprint.

**Finding.** I found no mathematical gap or false rejection in the submitted argument. The most consequential checks were the passage to the completed minor, the dependence between simultaneous contractions, and the coverage of the neighborhood search. Below I give exact identities and independent computations that would have exposed errors in those steps. The conclusion concerns seven colors only.

I use **R** for lines of [the manuscript](./R2_REPORT.md), **V** for lines of [the verifier](./verify_r2.py), and **L** for lines of [the log](./R2_VERIFICATION.txt). The audited SHA-256 digests are

| Input | SHA-256 |
|---|---|
| R | `96f4f082c17986a4a0f2137285011f5c88a719a104959aafe32ecd759fa6bbc0` |
| V | `37dd9b3514ae79b170db423d1afe04472bd382ce0983796d6689cbfa7f38103a` |
| L | `aadba6795422618b13478fc70e5ddded485d3233f9f95e66b910862ade5983e6` |

I ran the entire verifier with Python 3.14.9, assertions enabled and bytecode writing disabled. The process succeeded and its full standard output matched L byte for byte. I also ran separate in-memory programs. Where I reused a labeling from V for a comparison, I specify that below.

## 1. External inputs and their exact scope, R1–33

**R5–15.** The theorem concerns finite simple graphs. A contact needs only one edge. Nonedges of a target impose no restriction. Suppressing parallel copies and loops after contraction therefore preserves the required contacts. For a labeled five-root model, disjointness and the five specified memberships prevent any bag from absorbing a second root. The multigraph argument in Section 2 is auxiliary and never passed to a simple-graph theorem.

**R21–23.** I checked [Rolek–Song–Thomas, pp. 1–3, Theorems 1.2, 1.3, 1.5 and 1.8](https://arxiv.org/pdf/2208.07335) and [Lafferty–Liu–Rolek–Yu, Theorem 1.1](https://arxiv.org/pdf/2509.07144). The criticality definition quantifies over proper minors. For connectivity I used the noncomplete formulation, including in the appendix. At $p=7$ the forcing threshold in Mader's theorem is $5m-14$ for $m\ge7$, hence the upper bound $5m-15$. There is no connectivity requirement for this edge bound. The degree-eight restriction applies to an 8-contraction-critical graph without a $K_7$ minor. The three-clique implication requires seven-connectivity, order at least 19 and union size at least 12. None of these applications requires the graph to be non-apex.

**R24.** [Kriesell–Mohr, Definition 1, Theorem 1, Lemma 1 and Theorems 5 and 7](https://arxiv.org/pdf/1911.09998) allow a spanning subgraph of the two-color routing graph of a single coloring with a transversal. The edges of the demand may be a strict subset of the routable pairs. Subgraph inheritance, the component rule and leaf restoration have the directions used in R49 and R66. For the six-edge theorem the order is five. The proof uses padding or the component rule when the order differs.

**R25–31.** I checked [Dvořák, pp. 4–6, Theorems 2–4 and the definitions in Section 2](https://arxiv.org/pdf/2609.13818). For order $q$, Theorems 2 and 3 use the full simple edge count $e\ge4q-10$, under five-connectivity and 4-lightness respectively. For Theorem 4, the density parameter is
\[
e(J)-e_J(T)-4(q-5)
\]
for five roots $T$. The target families allow every bijection to the roots. The upper limits on target edges are 8 at density 5, 9 at 6 and 10 at 7 or more. In particular there is no intermediate gap at 6. Removing edges internal to $T$ leaves the neighborhoods of all sets of nonroots unchanged. In a root separation of order below five the side containing $T$ has nonempty open side. If the opposite open side is nonempty it is root-free with at most four external neighbors. Excluding this leaves only right sides consisting of separator roots, of 4-density zero. This proves precisely the implication to 4-lightness used here.

**R33.** The [Kawarabayashi–Simon](https://arxiv.org/abs/2612.03262) and [Erginsoy](https://arxiv.org/abs/2612.04223) results on $K_7^-$ and the [large-order two-apex result](https://arxiv.org/abs/2612.07532) are correctly separated from the dependencies. For example $K_7^-$ itself has no $K_7$ minor. No lower bound on $n$ here permits invoking an unspecified large-order cutoff.

### Ledger of rooted-minor applications

| R lines | Graph and order | Hypotheses verified | Five roots |
|---|---|---|---|
| 70–76, 90 | $G-x-y$, $n-2\ge13$ | Theorem 2. At most four further deletions give at most six altogether. The edge count is exactly $e-d(x)-d(y)+1$, at least $4n-18$. | Five distinct common neighbors if the cap fails. |
| 141–157 | One open side and five cut vertices, $m+5\ge12$ | Theorem 4. Every nonempty subset of the open side retains at least five neighbors externally. Only edges with a nonroot end enter the two thresholds. | $W_0\cup P_i$ on each side, with the three shared labels matched individually. |
| 159 | Delete two vertices and contract the opposite edge, $n-3\ge30$ | Theorem 2. The cut lift is checked below. At least $4n-8$ simple edges remain, exceeding $4n-22$. | Four original common neighbors and the contracted vertex, distinct by inducedness. |
| 163–169 | $G-\{v,x,y\}$, $n-3\ge30$ | Theorem 3. Root-relative internal five-connectivity is proved below. At least $4n-14\ge4n-22$ edges remain. | Five neighbors of $v$ meeting the residual partition and each seeing $x$ or $y$. |
| 185, used at 311, 352, 373 | Remove the three bag vertices, $n-3\ge30$ | Theorem 2. A small cut would lift to a cut of size at most seven through a robust vertex. Same edge bound as the preceding row. | Any five distinct vertices outside the two bags touching both. |
| 222 | $B\cup(S\setminus C)$, $m+5\ge13$ | Theorem 4. At most two neighbors lost from every nonempty subset of $B$. The density excluding root edges is at least 7. | The five retained cut vertices. |
| 541 | Appendix only, $G-x-y$ | Theorem 2. Under $b_7=b_8=0$, $e\ge4n$ gives $n\ge15$ by Mader. The degree-sum calculation below gives $4n-18$. | Any five distinct common neighbors. |

The orders $\ge30$ in this ledger are used only after R123–127. There is no appeal to the later density reserve in proving the earlier codegree cap.

## 2. Criticality, demands and the two forests, R35–66

**R37–43.** A proper minor remains $K_7$-minor-free. Minimality gives seven colors for every proper minor, and adding a deleted vertex costs at most one more. A complete graph of chromatic number eight is excluded. Thus Mader applies, $n\ge8$, and deleting six clique vertices would leave a connected nonempty remainder touching each by minimum degree. A six-clique is impossible. Contracting the star gives a proper coloring of $G-v$ on expansion of its independent leaves alone. Every neighbor color is necessary, so $7\le1+d(v)-|I|$. Degree seven forces a clique of neighbors. Now $4n\le e\le5n-15$ yields $n\ge15$.

**R45–49.** At equality the six remaining neighbors are assigned different colors, all different from the fixed color. Deleting its whole color class leaves precisely one designated terminal of each remaining color. If any six-coloring made two terminals agree, restoring the fixed class would leave a free color at $v$. A component swap in a missing two-color connection would do exactly that. A simple such path has no other terminal in its interior, and the vertices of $I$ were removed. The same coloring works for every pair. Assignments of several members of $I$ to one root keep that bag connected, unused vertices can be discarded, and the new vertices cannot intersect a bag of the six-color model. Each demanded contact is supplied by the model, every other contact by the initial bags. The terminal in each bag sees $v$.

Reversing the stripping order restores isolates and leaves. A core on at most five vertices and at most six edges is covered by the five-vertex result and inheritance. On six vertices with minimum degree two the edge bound six forces every degree to be two. This includes two disjoint triangles. An empty core also passes. The later bipartite test uses the same restoration.

**R53–60, proof of (1).** Write $k_i^E(L)$ for the component count on labels $E\setminus L$ with the original vertex set. Isolates never disappear. For a single label a nonloop contributes one to the deletion increment, a loop zero. With a proper nonempty tight set $D$, the increments for the restricted first problem are
\[
  \sum_i [k_i^E(D\cup L)-k_i^E(D)]\le |D\cup L|-|D|=|L|.
\]
Its forests span precisely the components on $E\setminus D$ in each graph. Contract each such tree in its own graph and discard all remaining labels outside $D$, now loops there. For $L\subseteq D$ the quotient component count is $k_i^E(L)$, also at $L=\varnothing$, because the whole of $E\setminus D$ was present. A spanning forest of the quotient lifts without a cycle, and the two induction stages use disjoint label domains. Corresponding labels need never have corresponding endpoints.

With no proper tight set and at least two labels, a chosen nonloop can be contracted in one graph. The strict singleton bound forces deletion in the other to preserve its component count. For any nonempty remaining deletion set, even the full set of remaining labels, the original slack was at least one. The contracted edge would still be present, so contraction preserves the count, and the extra deletion on the other side costs at most one component. The empty set is automatic. Lifting adds just the chosen label on the contracted side. This covers bridges, parallel edges, loops created during the induction and disconnected starting graphs. If there are no nonloops both empty forests suffice.

**R62, possible failure under shortening.** Minimize the number of vertices of a bad instance for fixed $r$. Restrict to the chosen simple paths and terminals, discarding any other edges and vertices. A model here would lift to the original graph. On an $ij$ path a terminal of any other color is impossible and a second occurrence of either endpoint is impossible. If an internal vertex $p$ occurs only once, its only incident edges in this union go to two distinct vertices $q,s$ of one color. They are nonadjacent, at most one is a terminal, and $p$ is not a terminal. Every surviving edge at the merged vertex comes from $q$ or $s$ and goes to a different color. Suppress loops and duplicates. The special path shortens, and any other path using both $q,s$ projects to a walk in its two colors. Erase closed subwalks. Its distinct terminal ends persist, even if one of $q,s$ was the designated terminal. Expanding one connected triple inside whichever bag uses it preserves a rooted model. This eliminates a single-use vertex of **either** kind of color. No simple path can furnish two uses on its own.

**R64–66, packing and realization.** An internal $j$ occurs on both paths of that index and nowhere else. If one path is direct, the other in the reduced instance must also be direct. A longer alternating path would contain an internal $j$ used just once. Each hub-colored vertex is reached from its root by the projected prefix of a path. A root-only multigraph is connected. A nonroot vertex belongs to two different paths of this hub and these have distinct other colors. In a component separated from the root after deleting $D$, take those two prefixes ending at the chosen vertex. Their last entrances use deleted labels, different by color even if other portions coincide. A fixed oriented label enters just one component in that hub graph. Thus each hub contributes at most $|D|/2$ new components. This proves (1) without an assumption about the lengths or congestion of the original paths.

Each selected tree edge consumes exactly its intervening vertex. Disjoint labels and disjoint hub colors give disjoint connected bags. A terminal $t_j$ never labels an edge. Its penultimate neighbor on each of its two paths lies in the corresponding spanning tree, including a hub root in the direct case. This proves the claimed property for all $r$. Isolated terminals in the vacuous case cause no difficulty.

## 3. Small orders, codegrees and clique classes, R68–97

**R70–76.** For $15\le n\le18$ the total excess over degree eight is at most $2n-30\le6$. For an edge put $t=d(x)+d(y)\le22$. From $2e\ge8(n-2)+t$ one obtains
\[
 e-t+1\ge4n-7-t/2\ge4n-18=4(n-2)-10.
\]
There are at least 13 vertices after deletion. The five-root model with common neighbors would combine with the two adjacent singletons. This proves the cap in this interval without the later estimate for $n_8$.

**R78–80.** The two hereditary tests survive vertex deletion. A deleted minimum-degree vertex has $k\le m+1$ for old minimum $m$, since no old degree rises by more than one. The independent enumeration below confirms all eight possibilities and the two survivors. The $K_5$ component of the second survivor is forbidden with its center. At most six vertices have degree above eight, so there is a degree-eight vertex and **each** degree-eight vertex has at least two degree-eight neighbors. For adjacent such $x,y$, the component of $y$ in $H_x$ yields a five-clique $L$. In $H_y$ the other four of this same $L$ must also fill one component. Hence an outside vertex touching $x$ or $y$ touches no other vertex of $L$. Among the three remaining members each pair has room for only one outside common neighbor. Thus
\[
 \sum_{z\notin L}(d_L(z)-1)_+
 \le\sum_{z\notin L}\binom{d_L(z)}2\le3.
\]
The contraction leaves $n-4\ge11$ vertices. It gains at least $5\cdot4-10-3=7$ against allowance $5n-15-e\le n-15\le3$.

**R82–90.** Now $n\ge19$, and the hypotheses of Rolek–Song–Thomas hold. The identity $10n-2e=2a+n_9-X=30+2D$ yields (2) using $n\ge a+n_9$ and $e-4n=n-15-D$. In particular $e-d(x)-d(y)+1\ge4n-4-a+D\ge4n-5$. This proves the cap at all remaining orders. There is no assumption that the largest two degrees are individually bounded by ten.

**R92–97.** For two distinct five-cliques meeting in $i\ge2$ vertices, an intersection edge sees every other member of the union, numbering $8-i$. Only $i=4$ survives. Two such overlaps through a middle clique have at least three members in common, which proves transitivity. For three in one class, choose an edge in this triple intersection. The union has at most six vertices. On six points three distinct five-sets omit three distinct points and every pair avoids at least one of these omissions. This would give $K_6$. Representatives of three distinct classes have pairwise intersections of size at most one, so inclusion-exclusion gives union size at least 12. Seven-connectivity and $n\ge19$ permit Kawarabayashi–Toft.

For $a=0$ at most $2\cdot6=12$ degree-nine vertices are covered, leaving at least $30+2D+X-12$. For $a=1$ the two components of its neighborhood put the sole eight-vertex in two distinct classes. Their union has at most 11 vertices including that vertex. Subtracting at most ten from $28+2D+X$ gives the same (3). No disjointness of different classes has been assumed.

## 4. Local enumeration and density reserve, R99–127

**R101–119.** I regenerated the two searches independently with sets of neighbors, trying **every** possible new neighborhood of size up to four subject to the cap and independence bound, without a minimum- or maximum-degree insertion rule. I used vertex signatures only for bucketing and tested isomorphism by actual adjacency-preserving bijections. For the demand calculation I mapped the endpoints of every original edge to their assigned terminals, took missing terminal pairs, and stripped all current low-degree vertices in parallel rounds. The second test asked for a two-set meeting each residual edge in exactly one endpoint.

| Search | Numbers of isomorphism classes at successive positive orders | Valid extensions at last step |
|---|---|---:|
| $\alpha\le2$, $\Delta\le4$ | 1, 2, 3, 7, 14, 24, 17, 8 | 21 |
| $\alpha\le3$, $\Delta\le4$ | 1, 2, 4, 10, 29, 91, 285, 754, 1240 | 12906 |

Among 929 four-clique-free graphs, 904 succumbed to the first test, nine more to the second, and 16 remained. All 25 first survivors had the three degree properties at R101. Each of the 16 had exactly one triangle partition. Checking (7) left precisely the nine graphs at R269–277 up to isomorphism. The new enumeration used the printed descriptions only at the comparison stage.

For the label-dependent **First** column I separately took V's representatives, regenerated all 6,728 assignments across the 25 graphs, checked the full multiset of labeled demands per graph, tried pairings of all six vertices for a complement matching and minimized over all $6!$ relabelings when comparing isomorphism types. There were 422 distinct labeled demands summed over the 25 graphs, counting a demand again in each different neighborhood where it occurred. All eleven rows including ties and the first choices agree with R107–117 and L4–14. The nonmatching cases are still eligible for rejection. For type 1, each of $3^3=27$ independent triples has $2^3$ assignments. Each residual triangle pair already has contact and no two different triangles have contact. All 216 assignments give the octahedron. No routing assertion for that graph is needed.

**R123–127.** A single contraction removes the edge itself and one copy for every common neighbor. Its gain is $5-1-c$. By (3) there is a member of $F$, and a local degree-two neighbor gives gain two with $n-1\ge18$. Thus $D\ge2$. The weakest cases in (2) give $n\ge30-1+4+X=33+X$ and $e-4n\ge15-1+2+X=16+X$. A set of $k$ deleted vertices has degree sum at most $10k+X$. Internal edges of the deleted set are overcounted, which is safe. The margin of $4n+16-10k$ above $4(n-k)-10$ is $26-6k\ge8$ when $k\le3$.

## 5. Cuts, gluing and robust vertices, R129–185

**R131–143.** With no edges between open sides, the two nonroot edge counts sum to $e(G-C)-e(S\setminus C)$, proving (5). For the two-column argument, integrality forces a value at least seven in each column and at least five in each row. If the high entries can be chosen in different rows, use them. Otherwise take a value at least five from the other row and the high value in the opposite column. The labels of the two opposite pairs can be interchanged.

The strong side gives all ten contacts on $W_0\cup P_0$. The weak side needs only the six edges from $W_0$ to $P_1$ and the internal $P_1$ edge. Its target has seven edges, within the threshold eight. The four edges across $P_0,P_1$ complete $10+7+4=21$ distinct pairs. A chord is harmless. Only the three roots of $W_0$ occur on both sides, and each occurs only in its own bag on either side. Joining at those three individual roots therefore leaves seven disjoint connected bags. This argument works even if neither side's density calculation credits a single edge internal to its root set.

**R147–157.** A cut member missing one open side could be returned to the opposite side to give a smaller cut. A singleton open side contradicts minimum degree. A side of size at least two has a vertex of degree at least nine and hence at least two neighbors there, at least one of degree at least nine. For adjacent $x,y$, their closed neighborhoods intersect in both ends and their common neighbors, proving (6) exactly. Thus $m+7\ge14$. Any nonempty subset of a side is separated from the other side by its external neighborhood, which has size at least seven before omission and at least five after omission. The column bound is
\[
 (4n+16+X)-(20+X)-4(n-7)-10=14.
\]
Adding the two side entries counts each internal side edge twice, each contact to the cycle once and each contact to $W_0$ twice. Subtracting $8m$ gives $\sum_{y\in Y}(d(y)-8)+e(Y,W_0)\ge m-1+3\ge9$. The gluing argument excludes every four-cycle in a seven-cut, including cycles with chords.

**R159.** Write $p,q$ for the opposite edge and $z$ for its contraction. A cut avoiding $z$ lifts by adding $x,y$ because splitting $z$ back into the connected pair cannot join different components of the cut graph. A cut containing $z$ lifts by replacing it with $p,q$ and adding $x,y$. The sizes are at most six and seven respectively. In the latter case equality would put all four cycle vertices in a seven-cut. Deletion of $x,y$ cannot increase the codegree of $pq$. Its contraction therefore loses at most five edges after simplification. The lower bound is $4n+16-20+1-5=4n-8$. Inducedness ensures neither $p$ nor $q$ is one of the four original common neighbors. Expanding $z$ within its rooted bag gives contacts to both singleton ends, with the other four rooted bags unaffected.

**R161.** Among six candidates in a 14-set an independent six would have outside capacity eight apiece. An adjacent pair forces equality in (6), both degrees nine, codegree four and the whole 14-set accounted for. The two private sets have four vertices each. Any cross edge would be an induced cycle through the codegree-four edge. A private vertex has at most $13-1-4=8$ available neighbors in the set. Thus the four other candidates are common. Applying the same argument to each edge from the first end to a candidate proves pairwise adjacency of all six. This excludes a seven-vertex side, since only one vertex can have degree eight.

**R163–171.** For an edge of $H$, its two endpoints are in the open-neighborhood union. A violation of (7) leaves at least five candidates among the other seven. Every nonempty remainder of a touched triangle consists of candidates. An untouched triangle of size three cannot lie among the at most two noncandidates. Selecting one candidate per remainder and filling to five is valid.

Let a nonempty root-free set have boundary of size at most four after the three deletions. A root remains beyond the boundary. Its original boundary must have size exactly seven and include all three deleted vertices. A boundary root adjacent to $x$ would give the cycle root–$x$–$y$–$v$–root, and the other choice is symmetric. Hence no root is on the boundary. Since $v$ is on it, a surviving neighbor of $v$ lies in the set. This neighbor is itself a root or is adjacent to a selected root of its triangle, both impossible. This is the required internal connectivity. The five rooted bags see both $\{v\}$ and the connected bag $\{x,y\}$, which also touch each other. The failed indices at R171 agree with V322.

**R175–181, uncrossing.** Minimality is among open sides contained in the original chosen side. A further subset remains eligible. In the array with rows $A_0,B_0$ and columns $U,V$, no row or column can be empty because all four sides have size at least eight and the other cut has size seven. A $2\times2$ array with this property admits a nonempty diagonal after a column permutation. If the first row has just one nonempty cell, the other column must meet the second row. If it has both, choose a cell in the second row first. This does not require the initially named diagonal to work.

For $A_0\cap U$ an outside neighbor can lie in neither $B_0$ nor $V$, so its boundary is contained in the three sets in R179. The opposite corner has the complementary three sets, counting $S_0\cap T$ again. The sum of the **containing** sizes is
\[
 |T\setminus S_0|+|S_0\setminus T|+2|S_0\cap T|=14.
\]
Both actual boundaries separate nonempty opposite corners. They each have size at least seven and thus exactly seven. Removing the first boundary makes the first corner a union of components, with nonempty opposite remainder. Since $T$ hits $A_0$, the corner is a strict subset. This contradicts minimality and proves robustness of the chosen sides.

**R183–185.** A clique cannot cross the original two sides. Distinct cliques of one class meeting opposite sides would have their common four vertices in the original separator, giving a four-cycle. With at most two classes, at least one chosen side meets at most one class. Its external neighborhood equals its entire cut. If a cut vertex had the sole neighbor $a$ in $A$, replacing that cut vertex by $a$ would still separate $A\setminus\{a\}$ from $B$ together with the returned vertex. This is a seven-cut through a robust vertex. Consequently $s\ge14$. With no seven-cut, all vertices are robust and the one-class restriction is never used for $A=V(G)$.

Deleting three vertices including a robust one leaves a five-connected graph, since any smaller separating set would lift to a cut of size at most seven through that vertex. The rooted-minor ledger proves the three-vertex contact bound. For a neighborhood edge the union in (7) consists of the two ends and those exterior contacts. This argument applies to covered vertices as well.

## 6. Boundary pairs, completed minor and reserved clique, R187–248

**R189–201.** In the whole-graph case (3) gives (8) directly, with $X_A=X$. No covered vertices are counted in $P$. For proper $A$ an eight-vertex would meet two classes, so all vertices in $A$ have degree at least nine. For two disjoint bad pairs summing the densities on $B$ gives exactly $\sum_{v\in B}(d(v)-8)+e(B,W)$. Put $a_B=n_8(B)\in\{0,1\}$, $t=e(B,W)$ and $p=\sum_{v\in B}(d(v)-9)_+$. Then
\[
 3\le t\le12-m+a_B-p.
\]
At $m\ge11$ even $a_B=1,p=0$ cannot suffice.

**R203–211, $m=8$.** We have $t\le5$, $2l+t+e(B,S\setminus W)\ge71$ and $e(B,S\setminus W)\ge d=66-2l$. Capacity 32 gives $17\le l\le28$, hence $10\le d\le32$. For internal edges summing the two endpoint degrees in $B$ counts $\sum d_B(u)^2$. Subtracting $8l$ bounds internal common-neighbor incidences below by $l^2/2-8l$. This counts each internal triangle three times. For the other four cut vertices with total incidence $q\ge d$, the lower bound is $q^2/8-q/2-4(28-l)$ by convexity and at most $28-l$ missing pairs per vertex. The derivative $q/4-1/2$ is positive throughout. The three omitted contributions are nonnegative. Substitution and subtraction of $4l$ yield $(l-20)^2-1/2$. Only the integer $l=20$ remains. There $d=26$, the exterior bound is $79/2$, and the internal lower bound 40 must rise to at least 42. The sum exceeds 80. As a second check I minimized the two sums of squares over balanced integer degree sequences for all 12 possible $l$. Only 20 failed to give a strict contradiction before triangle divisibility, with bounds 40 and 40.

**R213–216, $m=10,9$.** At ten, $t\ge3$ forces $a_B=1,p=0,t=3$, giving at least $10-1-3=6$ high vertices with all neighbors on 14 points. At nine, the possibilities before using (6) are

| $a_B$ | $t$ | Lower bound on $\lvert Z\rvert$ | Result |
|---:|---:|---:|---|
| 0 | 3 | 6 | Impossible on 13 points |
| 1 | 3 | 5 | Impossible on 13 points |
| 1 | 4 | 4 | Equality required, $p=0$ |

In the last two rows $p$ can only restrict the possibilities further. On 13 points (6) forces $Z$ independent, so each degree at least nine gives $|Z|\le4$. Equality makes every member complete to the other nine points. All four contacts to $W$ must go to four distinct high vertices outside $Z$ in $B$, leaving the degree-eight vertex without one. For each $y\in B\setminus Z$ and $z\in Z$, the neighbors of $y$ outside $N(z)$ are exactly the four members of $Z$ and the $d_W(y)$ contacts. Hence $c(yz)=d(y)-4-d_W(y)=4$ in both degree cases. Of the eight vertices in $N(z)\setminus\{y\}$, four miss $y$. For any such $u$ and another $z'\in Z$, both $y,u$ see both $z,z'$, and both diagonals $yu,zz'$ are missing. This is the forbidden induced cycle.

**R218–222.** Two distinct pairs through $x$ force a pair avoiding $x$ to be the pair of their other endpoints. A pair meeting all three triangle edges must itself be one of them. Empty and one-pair families allow a common point. In the common-point case every pair of the other six is good and the cheapest two cost at most one third of the six costs, at most $(s-2)/3$. For a triangle put its vertices at positions 1, 3 and 5 around a seven-cycle. Every consecutive pair is good and their mean cost is $2s/7\le(s-2)/3$ exactly when $s\ge14$. A good pair gives $h(B,C)\ge7$ by integrality. The rooted model on the far side leaves the five roots in distinct bags. Delete unused far-side vertices and $C$, and collapse those bags. No vertex of $A$ has an edge to $B$, so the resulting simple graph preserves exactly its old incidences to the retained roots and completes just their clique.

### R224–228. Exact comparison of simultaneous gains

Let $J$ be the completed minor and $\mathcal U$ the disjoint connected groups in $A$. Include uncontracted vertices of $A$ as singletons in the partition when counting losses. For each part, internal edges disappear, and for each distinct pair of parts with $m$ contacts precisely $(m-1)_+$ contacts disappear. All these quantities internal to $A$ agree in $G$ and $J$. Contacts to a retained root also agree, since its far-side bag gains no neighbors in $A$. Edges with both ends outside $A$ are unaffected by the operation, including the newly completed ones. There are no $A$–$B$ edges. The number of eliminated vertices is identical. In particular
\[
 \operatorname{gain}_J(\mathcal U)-\operatorname{gain}_G(\mathcal U)
 =\sum_{c\in C}\sum_{U\in\mathcal U} (|N_G(c)\cap U|-1)_+\ \ge0 .
\]
This settles the direction and also rules out a hidden interaction between two simultaneous groups. It compares gains measured from each graph's **own** initial value.

Write $a'=|A|$, $q=e(A,C)$. The final order of $J$ is at least $5+\lceil a'/5\rceil\ge7$, including $a'=8$. Mader's allowance equals
\[
 5(a'+5)-15-[e(A)+s-q+10]=5a'-e(A)-s+q.
\]
Since $2e(A)+s=10a'-|P|-r+X_A$, the expression is $(|P|+r-X_A)/2-s/2+q$. Substituting $q\le(s-2)/3$ gives (9), including the negative constant $-2/3$. Mader is used on the completed minor after contraction, which is still $K_7$-minor-free by transitivity.

**R230–236.** The covered-neighborhood search imposes (7) only where robustness warrants it. My separate enumeration gave the following counts.

| Number of four-cliques | Number that are isolated components | Graphs |
|---:|---:|---:|
| 1 | 1 | 9 |
| 2 | 1 | 2 |
| 2 | 2 | 1 |
| 2 | 0 | 1 |
| 3 | 1 | 1 |

The case with no isolated one has disjoint four-cliques. In any other case a second four-clique cannot intersect the isolated component unless equal to it. Two disjoint ones put the center in two different five-clique classes. Thus one may actually keep only the first row in a proper $A$. Each counted vertex is on exactly one five-clique. In a double class only the two tips can qualify. For $r\ge3$ there is consequently a unique $L$ in the class, and $3\le r\le5$. Its mates are an isolated component at each $v\in R$. An outside neighbor of that $v$ misses all other members of $L$, even those outside $A$.

Collapsing $R$ loses its $\binom r2$ internal edges and exactly $(5-r)(r-1)$ repeated contacts to $L\setminus R$. Its gain is $5(r-1)-\binom r2-(5-r)(r-1)=\binom r2$. Each vertex has five neighbors outside $L$, and $P$ avoids $L$, giving $e(R,P)\le5r$. For $r\le2$ no group is reserved, but the $r/2$ in (9) remains.

**R238–248.** The whole-graph bound leaves $\lceil n/4\rceil\ge9$ vertices, with margin nine between (11) and (8). For proper $A$, lower bound (11) minus the final upper bound (9) is
\[
 \frac{s}{10}+\frac23-\frac r2-\frac{|R|}3+\frac49\binom{|R|}2 .
\]
At $s=14$ the six margins in order $r=0,\ldots,5$ are $31/15,47/30,16/15,9/10,7/5,211/90$. They increase with $s$. In particular the minimum margin is $9/10$, and there is no division by $|P|$ or assumption it is positive.

## 7. Two-star restriction, R250–295

**R254–261.** Contracting the two stars gives a proper minor. The edge $xy$ survives between the two distinct images, so their colors differ. Every edge between $I,J$ and every edge from either leaf set to a third part is respected after expanding only the leaves. Independence handles pairs within a leaf set. There are $d(x)-1$ colored neighbors of $x$. Among these the $I$ block saves $|I|-1$ and the $J$ intersection saves zero for size zero or one and its size minus one otherwise. These disjoint savings give exactly the claimed lower bound $b_x$ on free colors. The argument for $y$ is symmetric. Color the endpoint with smaller guaranteed supply first. At worst this removes one color at the other.

**R265–283.** I built the graphs directly from the printed triangle and extra-edge strings and independently enumerated all independent triples and all common-neighbor pairs. All nine weight multisets and adjusted prices agree. The 81 positions split as follows.

| Codegree | Graph on the common neighbors | Positions |
|---:|---|---:|
| 2 | One edge | 48 |
| 3 | Edge and isolate | 14 |
| 3 | Three-vertex path | 12 |
| 4 | Two disjoint edges | 5 |
| 4 | Four-vertex path | 2 |

There were 40 independent-pair tests at codegree three, each with both a containing and an avoiding triple omitting the opposite endpoint. At codegree four I found a total of 66 qualifying triples with independent complementary pairs, with at least one at every position. The shapes follow from the local edges, independently of any identification between two different links.

**R285–295.** At codegree three both centers can work with the same physical pair, since the containing and avoiding conditions hold for every independent pair. The containing triple has exactly two common vertices by independence number two in the common graph. Its third vertex cannot belong to the other leaf set. The bounds are at least $(1,2)$. At codegree four, the two vertices of $J_0$ both see $x$ and each has a neighbor inside $M(xy)$. Their degrees in $H_y$ are at most four, so together they touch at most four of five private vertices if $d(y)=10$. The extra leaf misses $x$ and cannot belong to $I$. For $d(y)=8,9,10$ the respective bounds are at least $(2,2),(2,1),(2,1)$. The only remaining codegree for adjacent centers is two, since each center edge lies in its partition four-clique.

## 8. Consistency and probability space, R297–324

**R299–305.** The two common neighbors of adjacent centers already form the other two vertices of a partition block. They determine the only possible four-clique containing this edge. Thus each center in a generated block chooses among three blocks including that one, even if it was generated elsewhere. A common neighbor $z$ of two adjacent centers is in their unique block, giving $C(x,z)=C(y,z)$. Consequently representatives of distinct incident blocks at $z$ are independent. The neighborhood independence bound gives (13). A center-to-noncenter edge need not be unique among all four-cliques of $G$. Uniqueness among the generated blocks is sufficient and follows from this consistency.

**R307–311.** For adjacent centers counted by $h_z$, the two three-sets after removing the opposite center overlap in at most $|M(xy)\setminus\{z\}|=1$. Their union consists of at least five distinct exterior vertices seeing $z$ and $\{x,y\}$. The latter bag meets $A$, so R185 applies even if $z\in S$. The counted centers are independent, proving (14).

**R313–324.** Every generated block is in $A\cup S$ because it has a center in $A$. Far-side vertices have no incident block. For $t=|\mathcal C_z|>4$ the omission probability is $1-4/t\le1-4/(d(z)-6)$. When $t\le4$ it is zero for an eligible vertex. Reserved and boundary vertices are handled separately. Conditional on the lists one can use independent three-way draws at centers and independent four-way draws at other vertices, assigning unused slots to inaction. A vertex cannot be selected in two blocks. Every ordinary selected group is a clique in $A$, has at least one center, and is disjoint from $R$. The fixed tie rule is relevant to measurability in the next step.

## 9. Simultaneous contractions and dependence, R326–373

**R330–334, equation (16).** For a $k$-clique $U$ write $m_z=|N(z)\cap U|$. Subtracting $\sum_{e\subset U}w_e$ from the actual gain gives
\[
 5(k-1)+(k-7)\binom k2+
 \sum_{z\notin U}\left[\binom{m_z}{2}-(m_z-1)_+\right].
\]
The constants are $0,-2,-3$ for $k=2,3,4$. The summands are nonnegative. At size three the fourth vertex of the containing block has $m_z=3$, contributing one even when it will later be contracted elsewhere. Thus the penalties can be taken as $0,1,3$. This is a calculation of the individual gain in the original graph.

**R336–342, equation (17).** For $m>0$ the two individual losses from a pair of cliques sum to $2m-a_1-a_2$. The final loss is $m-1$, giving $a_1+a_2-m-1$. There is no correction at $m=0$. A contact has exactly two final parts as endpoints, so a third group cannot create another term. Keeping only positive corrections makes the gain bound weaker in the safe direction.

After deleting isolates in the cross graph, $\ell$ components give $m\ge a_1+a_2-\ell$. Thus a positive correction is at most $\ell-1$. Choose edges $u_iv_i$ in different components with all $u_i$ on one side. Each pair gives a cycle with the internal edges $u_iu_j,v_iv_j$. The two diagonal cross edges would join components and so are absent. Distinct pairs of chosen edges give distinct cycles. The bound $\binom\ell2\ge\ell-1$ applies for all $\ell\ge1$. This argument includes a five-vertex $R$. In addition to V's tests I enumerated all row masks for cross graphs of sizes $5\times2$, $5\times3$ and $5\times4$.

| Sizes | Graphs tested | Positive corrections | Largest correction |
|---|---:|---:|---:|
| $5\times2$ | 1,024 | 180 | 1 |
| $5\times3$ | 32,768 | 3,555 | 2 |
| $5\times4$ | 1,048,576 | 50,280 | 3 |

For every positive correction I counted witnesses by taking two rows and choosing a column unique to each. In no case was the correction larger.

**R346–354, orientation and private neighbors.** Fix an edge $vu$ in $C$ with center $v$. Orient the description of the cycle once by this choice. Since $v$ has degree nine, there are $9-1-c(vu)=4+w_e$ vertices $y$ seeing $v$ and missing $u$. For each such $y$ the common contacts of $\{u\}$ and $\{v,y\}$ include every original common neighbor of $v,u$ plus every candidate $b$ seeing $u,y$ and missing $v$. The sets are disjoint, exterior, and the bags touch along $uv$. The robust vertex $v$ gives the bound $4-c(vu)=w_e$ on the number of $b$. Both $y$ and $b$ are outside the entire clique $C$ by the missing diagonals.

An ordinary merge of $yb$ is impossible with no center. With a center it requires **both** endpoints to choose the one generated block determined by that center and the other endpoint. If both are centers their required block agrees. Even if that other block overlaps $C$, the two required draws are at vertices outside $C$. Conditional on the lists and the input to $C$, these draws retain their independent probabilities. The product is at most $1/9$ and is at most $1/12$ when $y$ is a noncenter. A later selection decision in the other block can only reduce the probability of satisfying this necessary event.

**R356–367.** For weights $0,1,2$ the basic half-charges are $0,5/18,2/3$. When $w_e=2$ and the word at $v$ differs from $222$, a triangle mate other than $u$ has a neighbor $y$ outside the triangle within $H_v$. Its two mates from its own triangle and this additional neighbor give $c(vy)\ge3$. Thus $y\notin P$. It misses $u$ because the two common-neighbor slots of $vu$ are already full inside $C$. Of the six positions for $y$, this position permits at most two terms of $1/12$ instead of two terms of $1/9$, even if fewer than two candidates actually exist. The half-charge drops by $1/36$. Reversing the orientation at a second center describes the same set of cycles. One can choose the better bound in advance. The resulting numerators in units of $1/36$ are $0,26,48,49$.

**R369, conditioning.** Fix the lists $\mathcal L$ and let $\mathcal F_C$ include them and the four indicators of choosing $C$. The score inputs other than these indicators are fixed graph data. The local maximization and deterministic tie rule make $I_e$ measurable with respect to $\mathcal F_C$. The preceding bound applies to each possible local input, irrespective of how much the *other* group's final selection depends on it. Hence
\[
 \mathbb E[I_e Z_e\mid\mathcal L]
 =\mathbb E[I_e\,\mathbb E[Z_e\mid\mathcal F_C]\mid\mathcal L]
 \le 2(w_e-a_e)\,\mathbb E[I_e\mid\mathcal L].
\]
There is no conditioning on final groups elsewhere. Each realized cycle of the relevant kind has just two internal opposite edges in its two ordinary groups. Each internal edge belongs to only one selected group, the two edges cannot be in one clique because of the missing diagonals, and either fixed orientation counts this cycle once at that edge. Thus the sum divided by two counts each such cycle exactly once. Multiple cycles for one interaction merely overpay a possible loss. This proves that maximizing after using the adjusted prices is legitimate.

**R373, the reserved group.** For $v,u\in R$ the other three members of $L$ exhaust their common neighbors, as no external neighbor of $v$ sees another member of $L$. Fix **one** endpoint $v$ of this unordered edge. In every induced cycle of the required form, precisely one of the opposite endpoints sees $v$. Name that endpoint $y$ and the other $b$. The assignment is unique, so there is no missing factor of two. There are $9-1-3=5$ possibilities for $y$ and at most one $b$ per $y$ by R185. Neither can lie in $L$. Conditional on the lists, each opposite ordinary merge has probability at most $1/9$. The entire charge is at most $5/9$ per edge of $R$, on this side alone. If a single ordinary edge faces several edges of $R$, the sum over reserved edges already counts all corresponding cycles. Subtracting from (10) gives $(4/9)\binom{|R|}2$. There is only one reserved group.

## 10. Hand proof, exhaustive arithmetic and summation, R375–476

**R377–403.** The maximum includes a zero option. There is at most one nontrivial ordinary group per block. Summing (16), subtracting the pairwise corrections just bounded and including the net reserved gain proves (18) for any fixed lists. The prices at R391 match V400. In thousandths the three-word sums before adding the zero-weight credit, in printed order, are
\[
 564,\ 532,\ 500,\ 474,\ 500,\ 441,\ 443,\ 418,\ 391 .
\]
The zero counts are $0,0,0,1,0,1,1,2,2$ respectively. Adding $1/15$ per zero gives precisely R269–277. The weak equality $1/2$ occurs at types 3 and 7. A strictly positive final gap comes from R243–248 or (8), so individual equality in (19) is harmless.

**R409–415.** For $m$ choosing centers their pair values are the larger of their two $a_i$ by (12) and R366–367. Summing the arithmetic means counts each $a_i$ with coefficient $(m-1)/2$. Splitting the penalty equally gives $b_i(m)$. The singleton baseline is the option of doing nothing, so it has score zero even though a singleton is ineligible as an actual contraction. There is no contribution for no choosing center. Every other center in the block takes up one digit two, leaving the indicated $4-f$ noncenter columns.

**R417–424.** With one center, a present two dominates any one. Splitting the payoff into $13/18$ for some positive partner and the increment for some two gives $T_i$ exactly. All eligible partners are distinct vertices. With two choosing centers, adding one positive-to-both partner earns at least $2(13/18)-1=4/9$. For $f=2$ and one or two qualifying positions, presence has probabilities $1/4,7/16$ respectively, at least $7/32$ times the number of positions. For $f=3$ there is at most one position and for $f=4$ none. In a listed column the sign sums can be $2,0,-2$, with $2$ possible only for two positives. In an unlisted column the sum is nonpositive. Availability is a property of the column, so there is no case of a mixed listed and unlisted positive in one column. Summing signs and multiplying by $(2/9)\gamma_f$ gives a valid lower bound, even when it is negative. Ignoring partners for $m\ge3$ is safe.

**R426–444.** For a named center the event that it chooses this block alongside exactly $m-1$ of its $f-1$ companions has probability $\binom{f-1}{m-1}2^{f-m}/3^f$. The probabilities sum to $1/3$. Noncenter draws remain independent conditional on this event and the lists. The rebate counts all $A_i+B_i-t-u$ omitted positive pairs, whether or not this center chooses the block. The nonlinear terms are positive multiples of $1-(3/4)^t$ and $1-(3/4)^{t+u}$, both separately concave. Holding one coordinate fixed allows moving the other to an endpoint without increasing the minimum. Repeat for the second coordinate. Degenerate intervals are allowed.

I recomputed all 16 printed minima by trying every listed-position pattern for each word, explicitly averaging three-way center draws and four-way noncenter draws for the solo term, with the two-center sign bound as given. R436–442 match entry by entry. The smallest excess over a price was $77/432000$ for $111$ at $f=1$.

**R448–460.** I also tested (20) directly with a third implementation. I tried all $3^6$ weightings of the six unordered pairs for each $f$, fixing center-center edges to two and irrelevant noncenter-noncenter edges to zero, then tested the sorted word at every center. I tried every availability vector. I used equally likely outcomes with three slots per center and four per noncenter, including dummy slots for unavailable vertices. A vertex was present only in its designated slot and if eligible. In units of $1/36$ I used for each relevant edge
\[
 36w-2w(4+w)+\mathbf 1_{\{w=2,\ \text{some center endpoint has word other than }222\}} .
\]
For each outcome I tried every admissible subset of the four positions, subtracted $18(k-1)(k-2)$ for size $k$, maximized against zero and averaged. I added $1/15$ per omitted positive center–noncenter pair and subtracted the sum of the prices. No pruning by putative realizability of the arrays was used.

| Centers | Arrays | Inequalities | Minimum slack | Rows at a minimum, all noncenters listed |
|---:|---:|---:|---:|---|
| 1 | 20 | 160 | $77/432000$ | 111 |
| 2 | 64 | 256 | $103/81000$ | 211, 211 |
| 3 | 27 | 54 | $89/20250$ | 220, 221, 221 up to order |
| 4 | 1 | 1 | $11/10125$ | Four copies of 222 |

For the tightest case the expected value is $(1/3)(13/18)(1-(3/4)^3)=481/3456$. Subtracting $139/1000$ gives the stated slack. For four centers the favorable multiplicities for sizes two, three, four are $24,8,1$ out of 81 and the maxima are $4/3,3,5$. This yields $61/81$ as claimed.

**R464–476.** Summing (20) and applying (19) subtracts each zero-weight center incidence once and each omitted positive center-to-noncenter incidence once. Consistency prevents duplicate blocks for these pairs. There is no center-center zero. At $S\cup R$ the charges concern disjoint categories of edges and total at most $(s+5|R|)/15$. At eligible noncenters of degree at most ten, (12) forbids a zero and (13) permits every incident block. For $d\ge11$, using $d$ as an upper bound on the positive incidence count even after charging up to $d-6$ zeros is conservative. Linearity requires no independence within the list. Dividing by $d-10$ gives the upper bound
\[
 \frac1{15}\left(\frac{d-6}{d-10}+\frac d{d-6}\right)
 \le\frac{5+11/5}{15}=\frac{12}{25}<\frac12 .
\]
Both ratios are decreasing and attain the listed maxima at 11. Summing over $A$ costs at most $X_A/2$. This gives (11) in expectation. A finite distribution has an outcome at least as large as its mean. Every possible outcome respects the size and disjointness constraints of the deterministic upper bound. This closes the contradiction.

## 11. Source-code review and reproduction, R478–512

### Search and reduction

**V1–65.** The imports are standard-library modules. V14–15 prevents a false success under optimized Python. The bit iterator removes exactly the low bit each time. The sum-based mask constructor is used with distinct indices. The graph builder sets both directions by bitwise union and rejects loops, so repeated path edges do not inflate adjacency. Complementation toggles exactly the off-diagonal bits. The clique recursion takes the least remaining vertex and restricts the tail to its remaining neighbors, producing each increasing clique once. Relabeling works both for permutations and for the ordered induced subgraphs needed in the appendix.

**V67–126.** Refinement splits cells by invariant neighbor-count vectors in a fixed order. With no split, cells are unchanged. The next cell is the first of minimum nonsingleton size. V93 discards a candidate only if its adjacency outside the candidate pair agrees with a previously tried one. This is a genuine transposition automorphism in an undirected simple graph. Every terminal key is an actual relabeling, so distinct isomorphism types cannot merge. The empty graph is seeded directly. In the generation step a degree-four old vertex cannot be used, every vertex too low must be used, and the proposed neighborhood must hit every old independent set of size $\alpha$ to prevent a new one of size $\alpha+1$. The upper endpoint for $k$ is included. The empty-to-singleton step allows $k=0$.

**V129–201, L1–2.** Deleting a maximum-degree vertex of degree $k$ leaves old maximum at most $k$, and every chosen neighbor has old degree strictly below $k$. The loop visits the full corresponding range including $k=0$ where needed. The include-or-exclude independence test checks the old nonneighbors of the new vertex. Cardinality is checked before the size-one base case. The signature is isomorphism-invariant, and the actual match checks injectivity and both edges and nonedges against all earlier images. Every extension must match, every representative must be reached, and the empty starting layer is asserted. The respective 178 and 11,347 counts are for this restricted extension method across layers. My unrestricted extension counts above measure a different search.

**V204–247.** The independent set size is exactly $d-6$. Every neighbor of its members belongs to the complement terminal set. The Cartesian product permits repeated owners, and an isolated member has the single unused option. Contact tests inspect all pairs of members of the two bags. The matching routine pairs the first free vertex in all ways and is used only for the descriptive table. The stripping loop recomputes degrees on the remaining mask. V241 tests a degree sum of at most 12. V243–246 require a nonadjacent hub pair and an independent remainder, precisely containment in the required bipartite graph.

**V250–353, V394–397, L3–15.** The nine hard-coded graphs are checked against the actual survivors. They are never used to remove upstream candidates. The degree-eight patterns are verified by set equality. The nine-vertex first and second tests run without the matching restriction. The matching test at V303–309 determines the table only. The three-triangle search uses three distinct triples with union of size nine, hence genuine disjoint coverage, and asserts uniqueness before checking (7). The local union bound uses open masks, counting both ends of a local edge. In V329–339 a four-clique all of whose local degrees are three is exactly an isolated component. The exceptional graph must have disjoint four-cliques. My independent class distribution above also rules out a hidden assumption of uniqueness in these 14 raw survivors.

### Numerical and structural checks

**V356–391.** The preliminary inequalities have the correct signs. The three codes 4, 6, 7 classify values below five, from five through six, and at least seven. The tests at V373 are necessary consequences of the row and column sums and therefore admit a superset of the needed matrices. The two opposite diagonals implement the required selection. The cut test tries all $0\le l\le28$, skipping only the capacity impossibility $d>32$. The floor of the negative rational, multiplied by $-3$, rounds up to a multiple of three. The $m=9,10$ arguments remain mathematical, as R494 indicates.

**V400–457, L16–26.** The price dictionary matches the printed seven values. The routine takes weights from actual degrees in the partition, counts zeros, and checks every position of the nine graphs. It verifies both triple conditions separately for each independent pair. For codegree four an actual independent triple must omit the opposite endpoint, meet the common graph twice and leave a nonedge. The product of two five-bit masks tests the entire possible private-neighbor coverage at degree ten. The four lower-bound pairs in V450–452 agree with R293–295.

**V460–502, L30.** The possible values of $f$ run through one more than the number of twos, inclusive. The program checks the presence bounds for every feasible column count, all column signs with a common listing status, the center probability mass, the entire integer rectangle and its corners, and all 16 displayed fractions against the price dictionary. There is no floating-point comparison.

**V505–566, L31–35.** In the pair loop the smaller index is a center whenever the pair is eligible, so no needed pair is skipped at V514. The forced leading twos sort correctly. The extra unit for weight two uses the logical union of the two endpoint tests and only reads the other word for a center. Subset deletion strictly decreases the mask and brings the zero option along recursively. An eligible whole mask adds its actual score with penalty in units of 36. Every unavailable subset is visited and the rebate counts just its positive incidences. Successive adjacent even–odd pairs integrate the lowest remaining bit, matching the probability order. The score array is rebound in each averaging pass, never mutated by averaging across availability cases. The permitted row counts are $20,8,3,1$, whose $f$th powers are $20,64,27,1$. Multiplication by $2^{4-f}$ gives $160+256+54+1=471$.

**V569–633, L36.** Permuting the seven words and requiring the first $f-1$ digits to be twos gives every admissible ordered suffix. The set removes only repetitions from equal digits. Each direction derives its charge from the candidate count, retaining the larger net value. The search uses explicit subsets with at most one noncenter. States containing unavailable vertices are skipped because they have probability zero. The mass for a specified state with $u$ centers and $v$ listed noncenters present among $l$ listed ones is $2^{f-u}3^{l-v}/(3^f4^l)$, without a binomial multiplier. Mass one, each inequality, total count and minimum are checked. The common dictionary is a real shared input, so I additionally read the prices from R for my own computation.

**V636–675, L29.** Rows with an incident edge and occupied columns give the two support sizes. The product of the two directional row differences counts the induced cross matchings, including either orientation without double counting. All 74,896 graphs in the declared size range are tested. For the individual test, a four-clique supplies two intrinsic common neighbors per edge so weight starts at two. Exterior masks 1 through 14 are the nonempty proper subsets. Uncontracted clique vertices are included in the loss. All $11\cdot2^{14}=180224$ cases are visited. The equality refinement counts an extra unit when an external vertex sees exactly three contracted members. Multiplicity and full exterior neighborhoods are handled by the written inequality, which does not rely on this restricted equality test.

**V678–715, L27.** The recursion extends an increasing family, carrying forward only options intersecting every earlier choice. The empty family has the full mask of possible common points. The count is $1+21+7(2^6-1-6)+35=456$. The no-common-point case and cyclic order, the boundary slope, the $d=11$ endpoint, the $r$ comparison and the reserved gain are all tested. The general ratio monotonicity and the existence of robust regions come from the proof.

**V718–736, L28.** The component simulation merges equivalence classes of endpoints and counts isolates. Representing every loop at zero is exact for this test because loop positions affect neither components nor forests. Complementing the four-bit keep mask implements joint deletion. Testing complementary label allocations is sufficient, since unused labels can be allocated arbitrarily and any subgraph preserving component counts contains a spanning forest of the original components. The program tests $4^4\cdot4^4=65536$ pairs. The general theorem rests on R60.

### Routing controls and entry point

**V739–800, R498.** Every connected set containing its own root and no other root can be grown by adding nonroots along a spanning tree. The frontier grows even from a set failing the boundary-size test. At least one distinct external vertex per required disjoint neighboring bag is necessary. A recursive choice filters every remaining bag for disjointness and required contact, keeping earlier constraints because the lists shrink along the branch. The candidate lists accumulate across sizes. The second traversal begins at the root and equality of its reachable set with the bag checks membership and connectivity. All required links and disjointness are checked again. Exhaustion is valid for a negative result.

**V803–840, R500–502, L37.** The negative instance agrees with [Kriesell–Mohr, Section 3, pp. 7–9](https://arxiv.org/pdf/1911.09998). The base graph is the six-cycle with the extra vertex joined to opposite vertices. Of the four possible edges between two copy pairs only the root-root edge is omitted. For the positive controls, the part index is integer division by two. Each specified long support uses two independent order bits per edge. Additional copies are allocated once per incident color. Every path is tested for distinctness and alternation, and all bits must be consumed. The $64+256+1024=1344$ checks have the limited scope stated. They are unnecessary for the theorem.

**V1003–1016, L38–39.** The top-level block actually calls the preliminary, local, star, cut, boundary, forest, gain, hand-price, both exhaustive, routing and appendix checks before printing success. I found no assertion bypass, stale external certificate, or branch using the first-stage data. The final success message concerns the implemented finite checks. The universal mathematical assertions still require the reasoning above.

## 12. Six-color appendix, R514–543 and V843–1000

**R516–518.** The hypothetical graph has chromatic number seven by vertex deletion, is noncomplete by exclusion of $K_7$ and is seven-connected. The star bound becomes $\alpha(H_v)\le d(v)-5$. At an uncovered seven-vertex $x$, the nonneighbors of a neighbor $y$ in $H_x-y$ form a clique of size at most three. Hence the common set has size at least three. A triangle there would give a five-clique with the endpoints. Take a nonadjacent common pair at $y$ and a nonadjacent pair among the remaining four neighbors at $x$. Both exist and the sets are disjoint. With $d(y)=7$ the bounds are at least $(2,1)$. Lower degrees are impossible.

**R520–524.** For $d(y)=8$ the common graph is triangle-free with independence number at most two. If there are at least four members and no two disjoint nonedges, all nonedges meet one vertex or form a triangle. The former leaves a triangle of edges, the latter an independent triple. Two disjoint common pairs give the bounds $(2,1)$ at degrees seven and eight. Thus exactly three common neighbors remain, with either one edge or a two-edge path. For each nonadjacent common pair a triple at $y$ avoiding the pair would give $(1,2)$ using that pair at $x$. A triple containing it has no third common member and is disjoint from a pair chosen among the remaining four at $x$, giving $(2,1)$. Both triple restrictions are necessary.

**R528, V843–859.** The insertion rule rejects exactly a missed old nonedge or a wholly included old triangle, since these create an independent triple or four-clique with the new vertex. No maximum-degree cap is imported. All nine order-seven graphs are obtained. The four-element trials use exactly vertices of local degree three. The counts are $15,1,1$ and six zeros.

**R529, V862–902.** The named positions and seed adjacencies correctly fix $x,L$. A triple of private independent vertices would join $x$ to violate $\alpha(H_y)\le3$. The enumeration of all six possible private edges up to permutation before filling the 12 cross entries is legitimate since every cross assignment is tried afterward. Mask 254 excludes just $x$ on eight vertices. Both forbidden triple relations are tested for each independent pair of $L$. The final quotient fixes all four named positions pointwise. One transport from the standard link to the given labeled one is enough since the complete collection has already been generated with names fixed. The two base masks encode an edge and isolate, and the two-edge path.

**R530–531, V905–986.** The known shared vertices are $x$ and the vertices in the intersection of the two open local rows at $x$, in the same original index order in both signatures. The independent leaves avoid the other center and have size at most three. Equal size and equal trace on the common set suffice since private leaves on different sides cannot be the same vertex. Keeping all permutations on the right while fixing a single one on the left covers every bijection fixing the pinned vertices. Equality of the induced ordered subgraphs tests all edges and nonedges. A disjoint pair gives precisely the two bounds $k-2+(|b|-1)_+$ and $j-2+(|a|-1)_+$ for leaf sizes $k,j$ and common traces $a,b$. One such pair forbids that matching. A single surviving matching suffices to retain the descriptors. Deletion is monotone and cannot remove a genuine realization while its genuine neighbors remain, including within a sequential pass. V984 requires actual empty-domain elimination for every trial.

I independently generated every unrooted eight-vertex graph with $\alpha\le3$ and no four-clique by unrestricted insertions, obtaining 2,079 isomorphism classes. I then chose each possible vertex of local degree three as $x$, tried all six orders of its neighbors, applied the common-pair restrictions, and quotiented only the four private names. Each labeled one-edge link gave 96 templates and each labeled path 285. In the compatibility test I kept the largest independent leaf size for each exact common trace, which dominates smaller sizes with that trace in both bounds. I tried all remaining orders on **both** sides and removed unsupported descriptions simultaneously. All 17 trials lost a domain in the first synchronous round. This corroborates the appendix independently of its seed-and-cross-matrix generation and sequential deletion order.

**R533–541, V987–990.** The uncovered seven-vertices are independent and each needs four neighbors of degree at least nine or covered degree eight. Each other vertex supplies at most $d-5$ incidences. Put $H=\sum_{d(v)\ge9}(d(v)-8)$. Then
\[
 4(n_7-b_7)\le3b_8+4H-3Y,\qquad
 2e-8n=H-n_7 .
\]
Combining gives exactly $e\ge4n+3Y/8-b_7/2-3b_8/8$. When both exceptions vanish, $\lceil3(t-18)_+/8\rceil\ge t-19$ for integer $14\le t\le21$, with the top two cases giving one and two. Thus $e-t+1\ge4n-18$, as required by the last row of the ledger. The appendix makes no inference that absence of a five-clique persists through taking minors.

## Nonfatal editorial recommendations

1. At R62 specify minimum vertex count and explicitly mention erasing repeated subwalks on the other paths. The current argument already permits this.
2. At R177 state the two-case diagonal selection, and at R224 print the exact nonnegative gain difference derived above. These make the two most delicate deterministic comparisons readily checkable.
3. At R369 specify the four local choice indicators as the conditioning data, and at R373 say to fix one endpoint of each unordered reserved edge. This removes possible ambiguity about dependence and orientation.
4. At R488–512 keep the distinction between exact finite computations and unformalized arguments. Pin the version of the rooted-minor preprint and the audited input hashes in any archived submission.

I found no missing case requiring a new lemma, change to a threshold, or change to the verifier. My conclusion is conditional on the cited theorem statements as external inputs. It does not certify their proofs, priority of the result, or the stronger six-color conjecture.

**REFEREE VERDICT: SOUND (NO ERRORS FOUND)**

---

**Archive note by the editor.** The hashes above identify the inputs at review time. In the distributed report and this audit, the local directory prefix was replaced by `./` so links and commands work after extraction. Line numbers are unchanged. The distributed report has SHA-256 `a9f50389f68c25614fcef5f0e3f1bc6b1b7e108a561492f09100142f06a28fda`. The verifier and log are byte-identical to the audited inputs.
