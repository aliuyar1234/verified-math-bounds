# Track 185 · Seven colors for graphs with no $K_7$ minor

**VERDICT: PROVED 7-COLORABILITY**

**Theorem.** Every finite simple graph with no $K_7$ minor admits a proper coloring with at most seven colors.

This is a computer-assisted research proof. It uses the theorems listed below and a finite certificate checked by [verify_r2.py](./verify_r2.py). The [verification log](./R2_VERIFICATION.txt) records the exact checks. The proof has not been independently refereed or formalized. The claim is seven colors. The six-color assertion in Hadwiger's conjecture at $t=7$ and unrestricted abstract octahedron routing are separate questions.

**Idea.** A smallest counterexample would have many degree-nine vertices outside all five-cliques. Each such vertex has three triangles partitioning its neighbors. The key extra step is to contract two disjoint stars and then put back their centers. This proves that two adjacent vertices of this kind have exactly two common neighbors. As a result we can assign vertices to four-cliques independently and shrink disjoint parts of many four-cliques at once. The result has too many edges for its order. Cuts of size seven and extra losses between simultaneous contractions are treated explicitly.

Sections 2–5 reduce the possibilities to nine neighborhoods, one of them three disjoint triangles. Section 6 bounds how much the graph can gain from contractions. Section 7 proves the two-star restriction. Sections 8–10 construct contractions beating the bound, using seven prices. The pricing step has a short hand calculation and a separate exhaustive check of 471 rational inequalities. Section 11 audits the proof. A separate appendix gives structural consequences for the stronger six-color question.

## 1. Inputs and conventions

Write $e(U)$ for the number of edges induced by $U$, $e(U,V)$ for the number between disjoint sets, $N(U)$ for the external neighborhood and $N[U]=U\cup N(U)$. A cut is a vertex set whose deletion disconnects the graph. Its two open sides are any partition of the remaining components into two nonempty unions. A model consists of nonempty pairwise disjoint connected vertex sets, called bags, with contacts (at least one edge) for all required pairs. In a rooted model each specified vertex lies in its own named bag. Contracting a bag suppresses loops and repeated edges. All degrees and common-neighbor counts refer to the original graph unless specified.

### Literature used in the proof

| Source | Statement used | Where the hypotheses are met |
|---|---|---|
| Mader, as stated in [Rolek–Song–Thomas, Theorems 1.3 and 1.8](https://arxiv.org/pdf/2208.07335), also [Lafferty–Liu–Rolek–Yu, Theorem 1.1](https://arxiv.org/pdf/2509.07144) for connectivity | A noncomplete $k$-contraction-critical graph, $k\ge7$, is seven-connected. A $K_7$-minor-free graph of order $m\ge7$ has at most $5m-15$ edges. | The critical graph has chromatic number eight. Orders for subsequent applications of the edge bound are checked below. |
| [Rolek–Song–Thomas, Theorem 1.2(ii)](https://arxiv.org/pdf/2208.07335) | At most one degree-eight vertex in an 8-contraction-critical graph without a $K_7$ minor. | Section 3, after ruling out orders below 19. |
| Kawarabayashi–Toft, as stated in [Rolek–Song–Thomas, Theorem 1.5](https://arxiv.org/pdf/2208.07335) | In a seven-connected graph of order at least 19, three five-cliques covering at least 12 vertices force a $K_7$ minor. | Section 3, using representatives of distinct overlap classes. |
| [Kriesell–Mohr, Definition 1, Theorems 1, 5, 7 and Lemma 1](https://arxiv.org/pdf/1911.09998) | Property $(*)$ passes to subgraphs and componentwise unions, survives adding a leaf, and holds for connected graphs with at most one cycle and for five-vertex graphs with at most six edges. | Section 2 uses one proper coloring and one transversal for all the demands simultaneously. |
| [Dvořák, Theorems 2, 3 and 4 and the target table in Section 2](https://arxiv.org/pdf/2609.13818) | Five distinct prescribed roots in a five-connected graph of order $m$ with at least $4m-10$ edges have a rooted $K_5$. Theorem 3 allows 4-lightness in place of five-connectivity. Theorem 4 gives the more precise thresholds below. | Sections 3, 5 and 6 check ordinary or internal connectivity and count the appropriate edges separately. |

Here is the rooted density convention needed for Theorem 4. In a graph $J$ with five roots $T$, put
$$
h(J,T)=e(J)-e_J(T)-4(|V(J)|-5).
$$
If every nonempty subset of nonroots has at least five external neighbors in $J$, there is no proper separation of order below five with $T$ on one side. This suffices for 4-lightness. Indeed the opposite open side of every such root separation is empty, hence has zero 4-density. For this hypothesis, $h\ge7$ gives a rooted $K_5$ and $h\ge5$ gives any prescribed graph of at most eight edges on the five roots. Both statements allow an arbitrary labeling of the target.

The source statements and parameter ranges were checked in the linked papers. Their proofs are external inputs. The results on excluding $K_7$ with one edge deleted in [Kawarabayashi–Simon](https://arxiv.org/pdf/2612.03262) and [Erginsoy](https://arxiv.org/pdf/2612.04223), and the large-order result in [Erginsoy](https://arxiv.org/pdf/2612.07532), are **not** inputs. Excluding $K_7$ allows the one-edge-deleted minor, and we need to handle all orders.

## 2. Demands and an unbounded routing lemma

Suppose the theorem fails. Take a minor-minimal counterexample $G$. Then $\chi(G)=8$ by coloring after deleting one vertex, and every proper minor admits seven colors. Thus $G$ is 8-contraction-critical and noncomplete. It is seven-connected. There is no six-clique, since the nonempty rest of the graph is connected and meets the neighborhood of each of the six vertices by minimum degree at least seven. This would give a seventh bag.

For a nonempty independent set $I\subseteq N(v)$, contract $\{v\}\cup I$ and seven-color the resulting proper minor. This gives a coloring of $G-v$ in which $I$ is monochromatic. All seven colors must occur on $N(v)$, or we can add $v$. Consequently
$$
\alpha(G[N(v)])\le d(v)-6.
$$
Degree seven would give a clique of neighbors, so $\delta(G)\ge8$. With $n=|V(G)|$ and $e=e(G)$ we have $4n\le e\le 5n-15$, hence $n\ge15$.

Take $d(v)=8$ or 9 and $|I|=d(v)-6$. The six remaining neighbors $T=N(v)\setminus I$ see the six other colors once each. Keep the color class of $I$ fixed and remove it from $G-v$. Every six-coloring of what remains must keep $T$ distinct, or we could put back the fixed class and then $v$. In particular each pair of terminals is joined by a path in their two colors. Otherwise swap those colors in the component of one terminal. The path interiors avoid $N[v]$.

Assign each $i\in I$ to an adjacent terminal of choice, omitting it if it has none. Form initial bags by adjoining the assigned vertices to their terminals. Define the **demand graph** $Q$ on $T$ by putting an edge exactly where the initial bags lack contact. A rooted $Q$ model in the six-color graph extends by the assigned vertices, then by $\{v\}$, to a $K_7$ model. None of the added vertices belongs to the six-color graph.

A graph has property $(*)$ if for any properly colored graph with one specified terminal per color, indexed by its vertices, the existence of a two-color path for each required edge implies the corresponding rooted model. By the Kriesell–Mohr results, strip leaves and isolated vertices from $Q$. A remaining core of at most six edges suffices. For at most five vertices one can pad by isolates, and on six vertices minimum degree at least two then forces a union of cycles. This is the first rejection test.

### A second test. Property $(*)$ for $K_{2,r}$ for all $r$

We prove a packing fact. Two finite multigraphs $A_1,A_2$ have the same edge labels $E$, one edge per label in each, with loops allowed. Write $\kappa_i(D)$ for the number of components after deleting labels $D$ in $A_i$, counting isolated vertices. Suppose
$$
\sum_{i=1}^2\big(\kappa_i(D)-\kappa_i(\varnothing)\big)\le |D|
\qquad (D\subseteq E). \tag{1}
$$
Then the two graphs have spanning forests, spanning every original component, with disjoint label sets.

Induct on $|E|$. With at most one label the claim follows directly from (1), since the single label cannot be a nonloop in both. If a nonempty proper $D$ is tight, solve first on $E\setminus D$ using (1) for $D\cup L$ minus equality for $D$, for every $L\subseteq E\setminus D$. Contract the components of these two forests in their respective graphs. For the remaining labels $D$, deleting $L\subseteq D$ has exactly the original component counts for deletion of $L$, so induction applies again. Expanding the component trees gives the two forests and the labels remain disjoint. If no such $D$ is tight and all edges are loops, we are done. Otherwise choose a nonloop in one graph, contract it there and delete its label in the other. The strict singleton inequality says this deletion leaves the component count unchanged. For any nonempty subset of the remaining labels, the original inequality was strict, the contraction preserves its component count and the extra deletion increases the other count by at most one. Thus (1) persists. Induct and lift by adding the contracted edge to its own forest. This proves the fact.

Now suppose a smallest bad instance for $K_{2,r}$ exists. Denote the two hub colors by $a,b$ and the remaining colors by $j$. Keep just one simple path for each demand, with the terminals. A terminal is never internal to a path, by its color and simplicity. Any internal vertex on just one path has degree two in this union. Contract it together with its two same-colored neighbors to one vertex of their color. This is proper, identifies at most one terminal, and the paths shorten to suitable walks and hence paths. A model lifts, contradicting minimality. Thus every internal vertex occurs on at least two paths.

In particular every internal vertex of color $j$ occurs on **both** the $aj$ and $bj$ paths. Use the individual such vertices as labels. For each hub $i\in\{a,b\}$ make a multigraph on the vertices of color $i$, root included. Each label on the $ij$ path gives an edge between its flanking hub-colored vertices, oriented along the path away from the root of color $i$. These graphs are connected. After deleting any labels $D$, every component missing the root has at least two different deleted edges oriented into it. Indeed choose a vertex in it, follow two different original paths to that vertex and take their last entrances. Those paths have different other colors. Each deleted edge enters only one component, so $2(\kappa_i(D)-1)\le |D|$ for each hub. Summing gives (1).

Realize the two disjoint-label spanning trees by their hub vertices and the selected intervening vertices. They give disjoint connected hub bags. Each terminal of color $j$ is a singleton with a neighbor of each hub color along its two paths, including the case of direct edges. This proves the lemma with no length bound. The second rejection test is therefore a core that is a subgraph of $K_{2,r}$.

## 3. Degree and clique counts

Let $c(xy)=|N(x)\cap N(y)|$ for an edge. If
$$
e-d(x)-d(y)+1\ge 4(n-2)-10,
$$
then $c(xy)\le4$. Indeed $G-x-y$ is five-connected. With five common neighbors as roots, Dvořák's Theorem 2 would supply five bags complete to the adjacent singletons $x,y$.

For $15\le n\le18$ we have $\sum(d-8)\le2n-30\le6$. For an edge $xy$, $d(x)+d(y)\le22$ and $2e\ge8(n-2)+d(x)+d(y)$. Thus $e-d(x)-d(y)+1\ge4n-7-(d(x)+d(y))/2\ge4n-18$, as required.

**Finite generation, used throughout.** Generate open neighborhoods with maximum degree at most four, since the degree of $x$ in $G[N(v)]$ is $c(vx)$. Impose the independence bound from Section 2. Both conditions are hereditary. Other restrictions are applied to the full list at the target order. Adjoin a vertex of minimum degree $k$ to each smaller graph. If the smaller graph has minimum degree $m$, necessarily $k\le m+1$ and every vertex of old degree below $k$ must be a neighbor. Try all subsets satisfying these conditions and the hereditary bounds. This includes the result of deleting and reinserting a minimum-degree vertex of any candidate. To remove isomorphic copies, refine ordered cells by neighbor counts to the cells, individualize each possible vertex of a fixed nonsingleton cell, and take the least final adjacency tuple. The one shortcut skips a vertex only when its transposition with an already tried vertex is an automorphism. The proof only requires that no nonisomorphic graphs be identified, which also follows since each key is an actual relabeling.

On eight vertices with independence number at most two there are eight graphs under the degree cap. Trying the first test of Section 2 over every tight independent set and assignment leaves $2K_4$ and $K_3\sqcup K_5$. The latter gives a six-clique with the center. In the small-order interval there are at most six vertices of higher degree, so some two degree-eight vertices are adjacent. They belong to a five-clique $L$. By $2K_4$, an exterior neighbor of either cannot meet any other vertex of $L$. Each pair among the three others already has three common neighbors in $L$, so has at most one more. Collapsing $L$ loses its ten edges and at most three more, since $k-1\le\binom{k}{2}$ for each positive number $k$ of contacts of an exterior vertex with $L$. The increase in $e-5n$ is at least $20-13=7$. The new order is at least 11, and Mader allows an increase of at most $5n-15-e\le n-15\le3$. This excludes the small orders.

Now $n\ge19$, and Rolek–Song–Thomas give $a=n_8\le1$, with $n_i$ denoting the number of degree-$i$ vertices. Set
$$
D=5n-15-e,\qquad X=\sum_{v}(d(v)-10)_+,\qquad u_+=\max(u,0).
$$
Degree counting gives
$$
n_9=30-2a+2D+X,\qquad n\ge30-a+2D+X,\qquad e-4n\ge15-a+D+X. \tag{2}
$$
In particular $d(x)+d(y)\le20+X$ gives $e-d(x)-d(y)+1\ge4n-5$. Thus **every edge has codegree at most four**, and the degree-eight classification applies here too.

Distinct five-cliques intersect in zero, one or four vertices. For intersection size $i\ge2$ an edge in the intersection has at least $8-i$ common neighbors. Equality of cliques or overlap in four defines an equivalence relation, since two four-subsets of a five-set meet in at least three. In a class, three distinct cliques would share an edge, so their union would have size at most six by the cap. Three distinct five-subsets of six points cover every pair, giving a forbidden six-clique. Hence each class has at most two cliques and covers at most six vertices. Three class representatives would cover at least $15-3=12$ vertices, contrary to Kawarabayashi–Toft. There are at most two classes.

Let $F$ consist of the degree-nine vertices in no five-clique. At most 12 degree-nine vertices are covered when $a=0$. When $a=1$, the degree-eight vertex lies in two five-cliques meeting only at that vertex. These occupy both classes, whose combined union has size at most 11 including that vertex. At most ten degree-nine vertices are then covered. In both cases
$$
|F|\ge18+2D+X. \tag{3}
$$

## 4. Local list and density reserve

The generation in Section 3 on nine vertices with independence number at most three gives 1,240 graphs. Of these 929 have no four-clique, a requirement for $v\in F$. The first demand test leaves 25. Number them by increasing edge count, breaking ties by the canonical adjacency tuple as in the checker. Every one has minimum degree two, at least three vertices of degree two, and a degree-two vertex in a triangle.

Here are **all** the demand isomorphism classes minimizing the number of edges among assignments with a perfect matching in the complement of the demand. A six-tuple gives the adjacency masks with vertex 0 in the low bit. “First” minimizes the labeled tuple before taking its canonical form, as in Stage 1. The tied column includes that choice. Neither this minimization nor a matching requirement restricts either rejection test.

| Edges | Canonical $Q$ | Neighborhood numbers including ties | First |
|---:|---|---|---|
| 8 | (0,56,56,38,38,30) | 6,9,10,14,19,20,23 | 6 |
| 8 | (32,24,56,38,38,29) | 3,9,10,13,14,19,20,21,23 | 3,10,13,20 |
| 8 | (32,48,24,52,46,27) | 9,10,19,21 | 9 |
| 8 | (48,12,50,50,13,13) | 3,10,14,19,20,23 | 14,23 |
| 8 | (48,48,40,20,43,23) | 13,19,20,21 | 19,21 |
| 8 | (48,48,48,48,15,15) | 5,8,11,16,17,18,22,24,25 | 5,8,11,16,17,18,22,24,25 |
| 9 | (32,56,56,22,46,23) | 12 | — |
| 9 | (48,40,24,54,45,27) | 12 | 12 |
| 9 | (48,48,56,52,15,15) | 7,15 | 7,15 |
| 10 | (48,56,56,54,15,15) | 2,4 | 2,4 |
| 12 | (60,60,51,51,15,15) | 1 | 1 |

The $K_{2,4}$ row removes exactly nine neighborhoods by the second test. All sixteen others have a unique partition into three triangles. For number 1, each independent triple picks one vertex from each triangle, so the 27 triples give the same unlabeled demand $K_{2,2,2}$. The argument below permits this demand without restrictions.

### Density needed below

The **gain** of a minor operation is the increase in $e-5n$. The gain on a single edge is $4-c(xy)$, and the gain of any sequence leaving at least seven vertices is at most $D$. Since (3) gives a member of $F$, contract an edge from it of codegree two, using the local list. The order remains at least 18, so $D\ge2$. In particular by (2),
$$
n\ge33+X,\qquad e-4n\ge16+X. \tag{4}
$$
This weaker part of the Stage 1 density reserve suffices. Deleting any set of $k\le3$ vertices leaves at least $4n+16-10k$ edges since their degree sum is at most $10k+X$. This is at least $4(n-k)-10$. Connectivity must still be checked each time.

## 5. Cuts and four-cycles

For a cut $S$ of size $k$, open sides $Y,Z$, and a set $C\subset S$ leaving five roots $S\setminus C$, write
$$
h(Y,C)=e(Y)+e(Y,S\setminus C)-4|Y|.
$$
This is the rooted density on $G[Y\cup(S\setminus C)]$. Always
$$
h(Y,C)+h(Z,C)=e(G-C)-4(n-k)-e(S\setminus C). \tag{5}
$$
Call a vertex **robust** if it belongs to no cut of size seven.

**Gluing observation.** Suppose four vertices of $S$ form a cycle, with opposite pairs $P_0,P_1$. Chords are allowed. Keep the same three other vertices $W_0$ in both root sets, and in column $i$ keep $W_0\cup P_i$. Form a two-by-two matrix with sides as rows and columns as above, with entries the corresponding $h$. Suppose all four side graphs are internally five-connected relative to their roots, each column sum is at least 13 and each row sum at least 9. Then $G$ has a $K_7$ minor.

In fact each column has an entry at least seven, and each row one at least five, by integrality. Choose entries in distinct rows and columns, one at least seven and one at least five. If the large column entries are in the same row, choose the other row's entry first. Dvořák's Theorem 4 gives a complete five-root model from the first side, and all seven contacts except those internal to $W_0$ from the other. Unite the two bags at each common root of $W_0$. These unions are connected and all seven resulting bags are disjoint, since the side graphs intersect just in $W_0$. The four cross-contacts $P_0$ to $P_1$ are edges of the original cycle. All required contacts are present.

### No seven-cut contains a four-cycle

Every vertex of a seven-cut meets both sides, or a smaller cut would suffice. Each side $Y$ has $m=|Y|\ge7$. Indeed there must be a vertex of degree at least nine there (a singleton would have degree at most seven). It has at least two neighbors there, hence a neighbor there of degree at least nine as well. For any adjacent $x,y$ of these degrees,
$$
|N[x]\cup N[y]|=d(x)+d(y)-c(xy)\ge14. \tag{6}
$$
These neighborhoods lie in $Y\cup S$.

Given the cycle, use $W_0=S\setminus(P_0\cup P_1)$. For any nonempty subset of $Y$, its external neighborhood before omitting a pair lies in $Y\cup S$ and has size at least seven, as $Z$ is on the other side. Thus at least five remain in the side graph. By (4) and (5) each column sum is at least $16+28-20-10=14$. The two entries for $Y$ sum to
$$
\sum_{y\in Y}(d(y)-8)+e(Y,W_0)\ \ge\ m-1+3\ \ge\ 9.
$$
The gluing observation is a contradiction.

**First consequence. No edge of codegree four lies on an induced four-cycle.** Delete its ends $x,y$ and contract the opposite edge. The new graph is five-connected. A cut of order at most four avoiding the merged vertex would lift with $x,y$ to a cut of order at most six. A cut containing it would lift to one of order at most seven containing the cycle. Both are impossible. The contraction loses at most five edges by the codegree cap. The remaining edge count is at least $4n+16-20+1-5\ge4(n-3)-10$. There are five distinct common contacts for the deleted pair, the original four common neighbors and the opposite bag, distinct because the cycle was induced. Dvořák's Theorem 2 gives the rooted model, which lifts and combines with $x,y$.

**Second consequence.** No set of 14 vertices contains six vertices of degree at least nine whose entire neighborhoods lie in that set. Among six such vertices two must be adjacent, since otherwise each has only eight possible neighbors. For any adjacent two $x,y$, equality holds in (6), their degrees are nine and $c(xy)=4$. There are four vertices private to each end, meaning neighbors of that end other than the other end and the common neighbors. No edge joins the two private sets by the first consequence. A private vertex misses the other end and its four private vertices, so if its neighborhood lies in the set it has degree at most eight. Every other one of the six must therefore be common to $x,y$. Applying this to each edge from $x$ to another of the six makes all six a clique, impossible. In particular every open side of a seven-cut has **at least eight** vertices. A side of seven would give six such vertices in its union with the cut.

**Third consequence.** In $H=G[N(v)]$ at any $v\in F$, one has
$$
|N_H(x)\cup N_H(y)|\le6\quad(xy\in E(H)). \tag{7}
$$
Both $x,y$ are counted in this union. Otherwise at least five other vertices see $x$ or $y$. Among the seven vertices of $H-\{x,y\}$ select five such roots meeting every nonempty residual part of the triangle partition from Section 4. A partially deleted part consists entirely of candidates, and an untouched part of three cannot be missed by all candidates because at most two vertices are noncandidates. We can select one per part and fill to five.

The graph $G-\{v,x,y\}$ is internally five-connected for these roots. If a nonempty root-free set had at most four external neighbors there, at least one root would remain beyond that boundary. In $G$ its boundary must then be a seven-cut consisting of those four vertices and $v,x,y$. No root can belong to the cut, since a root sees $v$ and at least one of $x,y$ and would complete a four-cycle with their triangle. Yet the set must meet $N(v)$, since $v$ belongs to its boundary. Each remaining neighbor of $v$ is a root or adjacent to a root by construction. This is impossible. By (4) and Dvořák's Theorem 3 there is a rooted $K_5$. Adjoin $\{v\}$ and $\{x,y\}$ as two bags for a contradiction.

Of the sixteen neighborhoods in Section 4, numbers $6,9,10,12,19,21,23$ fail (7). This leaves nine types, explicitly listed in Section 7.

### Robust vertices and the choice of a region

If $G$ has no seven-cut, take $A=V(G)$ and $S=B=\varnothing$. Otherwise start with any seven-cut and choose, inside each of its two open sides, an inclusion-minimal nonempty set that is itself an open side of some seven-cut. We show that both chosen sets consist of robust vertices.

Write $A_0,S_0,B_0$ for such a minimal open side, its cut, and its opposite side. If another seven-cut $T$ meets $A_0$, take its open sides $U,V$. Each of $A_0,B_0,U,V$ has at least eight vertices. In the two-by-two array of intersections of $A_0,B_0$ with $U,V$, every row and column has a nonempty cell since no side fits in the opposite cut. Relabel to have $A_0\cap U$ and $B_0\cap V$ nonempty. The first corner has boundary contained in
$$
(A_0\cap T)\cup(S_0\cap T)\cup(S_0\cap U)
$$
and the other in the analogous union with $B_0,V$. The sizes of these two containing sets sum to 14, since together they count all of $S_0$ and all of $T$, including their intersection twice. Both boundaries have size at least seven by connectivity and the nonempty opposite corner. Hence $A_0\cap U$ is a strictly smaller open side of a seven-cut, a contradiction.

A five-clique cannot meet both original open sides. If two cliques from one class met opposite sides, their four common vertices would lie in the initial cut, giving a four-cycle there. Thus no class meets both chosen sets. Since there are at most two classes, choose one of the sets, denoted $A$, meeting at most one class. Write $S=N(A)$ and $B=V(G)\setminus(A\cup S)$. We have $|S|=7$, $|A|,|B|\ge8$. Each vertex of $S$ has at least two neighbors in $A$. With a unique such neighbor one could replace that cut vertex by its neighbor, producing a seven-cut meeting the robust set $A$. In particular $s=e(A,S)\ge14$ in this case.

In either choice of $A$, **any two disjoint connected adjacent bags on a total of three vertices, at least one vertex in $A$, have at most four common exterior contacts**. Deleting their union leaves a five-connected graph. Any cut of order at most four there lifts to a cut of order at most seven hitting a robust vertex, impossible. Now apply (4) and Dvořák's Theorem 2 if there were five contacts. In particular (7) holds for the open neighborhood of any vertex in $A$ regardless of degree, using the center and the edge as bags.

## 6. The upper bound for contractions inside the region

Write $P=A\cap F$, and $X_A=\sum_{v\in A}(d(v)-10)_+$. The vertices of $P$ will be called centers. If $A=V(G)$ the upper bound on gain is $D$ and (3) gives
$$
D\le (|P|-18-X_A)/2. \tag{8}
$$
In this case put $r=0$ for the later accounting and do not set aside any clique.

Now suppose $A$ is proper. No degree-eight vertex lies in $A$, since it would meet two five-clique classes. Let $r$ be the number of degree-nine vertices in $A\setminus P$. All are in five-cliques from a single class if $r>0$.

First we choose two vertices $C$ of $S$ that are inexpensive to omit on the $A$ side and still leave a rooted $K_5$ on the $B$ side. Call a pair bad if $h(B,C)\le6$. For two disjoint bad pairs and their three leftover vertices $W\subset S$ we would have, with $m=|B|$,
$$
12\ \ge\ \sum_{v\in B}(d(v)-8)+e(B,W)\ \ge\ m-1+e(B,W).
$$
This is impossible for $m\ge11$, since all three vertices meet $B$.

For $m=8$ it gives $t=e(B,W)\le5$. Put $l=e(B)$. Of the degree sum at least $9\cdot8-1=71$ on $B$, there must be at least $d=66-2l$ incidences to the other four cut vertices. Hence $d\le32$ and $l\ge17$. Sum the codegrees of all edges inside $B$. The contribution from $B$ itself is three times the number of internal triangles. Each edge $uv$ has at least $d_B(u)+d_B(v)-8$ internal common neighbors, so this contribution is at least
$$
\sum_{u\in B}d_B(u)^2-8l\ge l^2/2-8l.
$$
Each of the other four cut vertices with $b$ neighbors in $B$ contributes at least $\binom b2-(28-l)$ because $B$ has $28-l$ missing edges. By the sum-of-squares inequality their total is at least $d^2/8-d/2-4(28-l)$, using that $d\ge10$ and the quadratic is increasing in this range. Subtracting $4l$ from the sum of the two lower bounds gives
$$
(l-20)^2-\tfrac12.
$$
Only $l=20$ could respect the codegree cap. There the internal bound is 40, which rounds up to 42 since the actual contribution is a multiple of three. This again exceeds the cap after adding the exterior bound.

It remains to consider $m=9,10$. Let $Z$ be the vertices in $B$ of degree at least nine with no contact to $W$. Then $|Z|\ge m-1-(13-m)$. Their neighborhoods are contained in $B\cup(S\setminus W)$.

* For $m=10$ this gives six such vertices on 14 points, forbidden by Section 5.
* For $m=9$ there are at least four on 13 points and they are independent by (6). Thus there are exactly four, each seeing all nine other points outside $Z$ in that set. Among the five vertices of $B\setminus Z$ there must be one degree-eight vertex with no contact to $W$ and four others with one contact each, since at most four contacts are available. For $y\in B\setminus Z$ and $z\in Z$ we have $c(yz)=d(y)-4-d_W(y)\ge4$, hence equality. Pick $z'\in Z\setminus\{z\}$. Among the nine neighbors of $z$ there is a vertex $u$ other than $y$ missing $y$, since only four are common. Then $y,z,u,z'$ give an induced four-cycle containing an edge of codegree four, impossible.

So the bad pairs intersect pairwise. They either all meet one vertex (including the empty family by convention), or are the three pairs on a triple. Indeed two pairs meeting at $x$ force a pair avoiding $x$ to join their other ends, and no further pair is possible in that case. In the first case choose the two least expensive among the other six, with cost $d_A(z)$ per vertex. Their total is at most $(s-2)/3$ since every cut vertex has at least two neighbors in $A$. In the second case arrange the seven vertices cyclically with no two of the triple consecutive. Some consecutive pair has cost at most $2s/7\le(s-2)/3$ by $s\ge14$. Thus a good pair $C$ satisfies
$$
e(A,C)\le (s-2)/3.
$$
The side graph on $B\cup(S\setminus C)$ is internally five-connected as in the seven-cut argument, and $h(B,C)\ge7$. Its rooted $K_5$ makes the graph on $A\cup(S\setminus C)$ with the five retained boundary vertices completed to a clique a minor of $G$. No two retained roots are identified. Every original edge from $A$ to a retained vertex is preserved.

Consider any disjoint contractions entirely in $A$ with groups of size at most five. The completed graph after these contractions has order at least $5+\lceil|A|/5\rceil\ge7$. Its gain is at least the gain of the same contractions in $G$, since omitting contacts to the missing pair can only reduce the number of edges lost, and new edges within the boundary are unchanged. Initially the completed graph has $e(A)+s-e(A,C)+10$ edges and $2e(A)+s=10|A|-|P|-r+X_A$. Mader therefore bounds the gain in $G$ by
$$
\frac{|P|+r-X_A}{2}-\frac{s}{2}+e(A,C)
\ \le\ \frac{|P|+r-X_A}{2}-\frac{s}{6}-\frac23. \tag{9}
$$

**Covered vertices.** For a degree-nine vertex in $A$ on a five-clique, impose (7), require a four-clique but no five-clique in its neighborhood, and apply both demand tests. There are 14 remaining graphs. In 13 at least one four-clique is a component of the neighborhood. In the other there are two disjoint four-cliques, giving two distinct five-clique classes through the center, impossible for proper $A$. For each of the $r$ vertices the clique from an isolated component must be its only five-clique. Any other four-clique in the open neighborhood would be disjoint from that component, giving a second five-clique class through the vertex.

In a class of two five-cliques only the two nonshared tips can then be among these $r$ vertices. It follows that if $r\ge3$, there is just one five-clique $L$ in the class, $3\le r\le5$, and for each of the $r$ vertices its four mates in $L$ are an isolated component of its neighborhood. Set apart these $r$ vertices as a single extra group $R$ to be contracted. An exterior vertex outside $L$ seeing one of $R$ sees no other vertex of $L$. The gain on collapsing $R$ alone is therefore
$$
5(r-1)-\binom r2-(5-r)(r-1)=\binom r2. \tag{10}
$$
There are at most $5r$ edges from $R$ to $P$. If $r\le2$ put $R=\varnothing$ and make no extra contraction. This convention also applies in (8).

Here is the bound we will construct on the gain of contractions entirely in $A$, using groups of size at most four in addition to $R$.
$$
\boxed{\quad \text{gain}\ \ge\ \frac{|P|-X_A}{2}
 -\frac{s+5|R|}{15}+\frac49\binom{|R|}{2}.\quad} \tag{11}
$$
In (8), $s=0$, $R=\varnothing$, and at least $\lceil n/4\rceil\ge9$ vertices will remain, so (11) contradicts (8). For proper $A$, subtract (9) from (11). The difference is
$$
\frac{s}{10}+\frac23-
\left(\frac r2+\frac{|R|}{3}-\frac49\binom{|R|}{2}\right)>0.
$$
The first two terms total at least $31/15$ at $s=14$, and the parenthesis is at most $7/6$ for $r=0,1,\ldots,5$. Thus (11) suffices even for $P=\varnothing$.

## 7. Contracting two stars to force a coloring

The following argument is separate from shrinking groups to gain edges. It uses criticality directly.

**Two-star lemma.** Suppose a graph does not admit a coloring with $k$ colors but every proper minor does. Let $x,y$ be adjacent, and let $I\subseteq N(x)\setminus\{y\}$, $J\subseteq N(y)\setminus\{x\}$ be disjoint nonempty independent sets. Define
$$
b_x=k-d(x)+|I|+(|N(x)\cap J|-1)_+,\qquad
b_y=k-d(y)+|J|+(|N(y)\cap I|-1)_+.
$$
It is impossible that $\min(b_x,b_y)\ge1$ and $\max(b_x,b_y)\ge2$.

Indeed contract the two disjoint stars with centers $x,y$ and leaves $I,J$ to two vertices, keeping the edge between them. Color this proper minor with $k$ colors. Give the leaves the color of their respective contracted vertex, leaving $x,y$ uncolored. This is proper on the other vertices because each leaf set is independent and all edges between distinct contracted parts were retained. At $x$ there are $d(x)-1$ colored neighbors. Identifications among the colors save at least $|I|-1$ from $I$ and $(|N(x)\cap J|-1)_+$ from the disjoint set $J$. Thus at least $b_x$ colors are free, and similarly at $y$. Color first an end with the smaller bound, then use a different available color at the other. This gives the forbidden coloring.

### The nine neighborhoods

Write $H_x=G[N(x)]$ for each vertex $x$. For a center choose a labeling from the following table. A word of three digits is a triangle and a word of two digits an additional edge on the vertices $0,\ldots,8$. For any edge $xy$, define its **weight** by $w_{xy}=4-c(xy)$. For each of the three partition triangles sort the weights of its three edges **to the center** in decreasing order. These give the three words in the fourth column. The final column is used in Section 10.

| No. | Triangle partition | Extra edges | Weight words, as a multiset | Adjusted price |
|---:|---|---|---|---:|
| 1 | 234 156 078 | — | 222 222 222 | $141/250$ |
| 2 | 456 237 018 | 87 | 222 221 221 | $133/250$ |
| 3 | 056 347 128 | 76 85 | 221 221 211 | $1/2$ |
| 4 | 345 067 128 | 86 87 | 222 220 211 | $811/1500$ |
| 7 | 234 156 078 | 76 85 | 222 211 211 | $1/2$ |
| 13 | 456 237 018 | 76 84 85 | 221 220 111 | $1523/3000$ |
| 14 | 145 237 068 | 76 84 85 | 221 211 210 | $1529/3000$ |
| 15 | 234 157 068 | 76 85 87 | 222 210 210 | $827/1500$ |
| 20 | 056 347 128 | 75 76 83 84 | 220 211 110 | $1573/3000$ |

Let $M(xy)=N(x)\cap N(y)$. The following three facts are checked from this table by `star_checks`, by trying every vertex $y$ in each neighborhood. Here $M(xy)$ is just the set of neighbors of $y$ in $H_x$.

* In the 48 positions with $c(xy)=2$ the two common neighbors are adjacent.
* In the 26 positions with $c(xy)=3$ the common neighbors induce a three-vertex path or an edge and an isolate. For **every** independent pair $D_0\subseteq M(xy)$, the graph $H_x-y$ has an independent triple containing $D_0$ and also an independent triple disjoint from $D_0$.
* In the seven positions with $c(xy)=4$ the common neighbors induce $2K_2$ or a four-vertex path. There is an independent triple $I$ in $H_x-y$ meeting $M(xy)$ in two vertices and leaving an independent pair $J_0=M(xy)\setminus I$.

**Consequences.**
$$
\begin{aligned}
x,y\in P,\ xy\in E(G)&\quad\Longrightarrow\quad c(xy)=2,\\
x\in P,\ xy\in E(G),\ c(xy)=4&\quad\Longrightarrow\quad d(y)\ge11.
\end{aligned} \tag{12}
$$

For codegree three with both ends in $P$, choose an independent pair $D_0$ of common neighbors. At $x$ choose a triple $I$ containing it, and at $y$ a triple $J$ avoiding it. Since the common-neighbor graph has independence number two, $I$ meets it in exactly $D_0$. Thus $I,J$ are disjoint, and the two-star lemma with $k=7$ gives bounds at least one at $x$ and two at $y$, a contradiction.

For codegree four with $x\in P$ suppose $d(y)\le10$. Choose $I,J_0$ as above. If $d(y)\le9$, use $J=J_0$. If $d(y)=10$, there are five vertices in $N(y)\setminus(\{x\}\cup M(xy))$. Each member of $J_0$ has at most four neighbors in $H_y$ by the codegree cap. These already include $x$ and at least one vertex of $M(xy)$. Hence the two members together see at most four of those five vertices. Extend $J_0$ by one they both miss, giving $J$. This new vertex misses $x$, so $I,J$ are still disjoint. Now both leaf sets contribute a repeated color at the other end. We have $b_x\ge2$ and $b_y\ge1$ in all cases. This proves (12).

## 8. Assignments to four-cliques

At each $x\in P$ take the three four-cliques consisting of $x$ and a partition triangle of $H_x$. Let $\mathcal C$ be the family of all the resulting four-cliques, without repetitions. We use the word **block** only for a member of $\mathcal C$. Each neighbor $z$ of $x$ is in exactly one of the three blocks chosen at $x$, denoted $C(x,z)$.

A useful consistency follows from (12). If two centers $x,y$ are adjacent, the unique four-clique containing their edge consists of $x,y$ and their two common neighbors. It must be $C(x,y)=C(y,x)$. In particular **every center in a block has that block among its three choices**. Indeed, if the block came from another center, their shared edge determines it uniquely. Also, for any noncenter $z$ and adjacent centers $x,y$ in its neighborhood, $C(x,z)=C(y,z)$, since $z$ is one of their two common neighbors.

For each noncenter $z$ put $\mathcal C_z=\{C(x,z):x\in P\cap N(z)\}$. Choosing one center representing each distinct block gives an independent subset of $N(z)$ by the preceding observation. Thus
$$
|\mathcal C_z|\le d(z)-6. \tag{13}
$$
We will also need the bound
$$
h_z:=|\{x\in P\cap N(z):c(xz)=4\}|\le d(z)-6. \tag{14}
$$
Indeed, were two such centers $x,y$ adjacent, each of $M(xz)\setminus\{y\}$ and $M(yz)\setminus\{x\}$ would have size three. Their intersection is contained in $M(xy)\setminus\{z\}$ of size one. This would give at least five common exterior contacts of the bags $\{z\}$ and $\{x,y\}$, contrary to the three-vertex bound of Section 5. The centers counted by $h_z$ are therefore independent.

Every block lies in $A\cup S$. For each noncenter $z$ make a list of blocks where it is available. Vertices of $S\cup R$ have empty lists. For any other $z$, keep all blocks in $\mathcal C_z$ when there are at most four, and otherwise keep a uniformly random four-element subset. Make these list choices independently across vertices. For a particular incident block the probability that it is omitted from the list of $z\in A\setminus(P\cup R)$ is zero if $d(z)\le10$, and otherwise at most
$$
1-\frac4{d(z)-6}=\frac{d(z)-10}{d(z)-6} \tag{15}
$$
by (13). Availability is specific to the block. The entries in a single list need not be independent.

Now fix all these lists. **Conditional on the lists**, make independent choices across vertices as follows.

* Each center chooses one of its three blocks uniformly.
* Each noncenter chooses each block on its list with probability $1/4$, mutually exclusively, and does nothing with the remaining probability. This is feasible because its list has at most four entries.

In each block use only vertices that chose it. Select either no group or one group of at least two such vertices with at most one noncenter. Section 10 gives a local rule maximizing a score, with ties settled in a fixed order. The rule only observes the lists and which members chose this block. It does not inspect the destinations of other choices. All selected groups are disjoint cliques in $A$ because each vertex chooses at most once. We contract them all, and also $R$ if nonempty.

## 9. Paying for simultaneous contractions

### One group and two groups

For a single group $U$ of order $k\in\{2,3,4\}$ in a block, its gain if contracted on its own satisfies
$$
g(U)\ge\sum_{e\in\binom U2} w_e-\binom{k-1}{2}. \tag{16}
$$
In fact the edge loss is $\binom k2+\sum_z(m_z-1)_+$, with $m_z$ the number of neighbors in $U$ of $z\notin U$. In the sum of codegrees the internal contribution is $\binom k2(k-2)$ and the exterior contribution is $\sum_z\binom{m_z}{2}$. Consequently $g(U)-\sum w_e$ is respectively $0,-2,-3$ for $k=2,3,4$, plus the nonnegative sum of $\binom{m_z}{2}-(m_z-1)_+$. For $k=3$ the fourth member of the block contributes one to this sum. This proves (16).

For two disjoint groups let $m$ be the number of cross edges, incident with $a_1,a_2$ vertices on the two sides. If $m>0$, counting the two individual contractions charges $(m-a_1)+(m-a_2)$ lost edges for these contacts. The actual loss is $m-1$. Thus the extra loss is
$$
a_1+a_2-m-1. \tag{17}
$$
For $m=0$ it is zero. This pairwise correction is exact for any family, because contacts between two final bags depend only on those bags.

A positive (17) is at most the number of induced four-cycles with one pair in each group as opposite edges. Indeed discard isolated vertices from the bipartite graph of cross edges. If it has $l$ components then $m\ge a_1+a_2-l$, giving extra loss at most $l-1$. Choose one cross edge in each component. Each two chosen edges supply such an induced cycle because both groups are cliques and neither other cross edge exists. There are $\binom l2\ge l-1$ of them.

### A bound for the opposite edge

Say an edge is merged when its ends belong to the same selected group. First consider only the ordinary groups, excluding $R$. Every merged edge has a center endpoint. Its block is uniquely determined by that endpoint and the other end, by Section 8.

Fix the availability lists throughout this count. In a block $C$ fix an edge $e=vu$ with $v\in P$. Consider induced cycles with edges
$$
vu,\ ub,\ by,\ yv
$$
and missing diagonals $vb,uy$. The vertices $y,b$ are both outside $C$ since each misses one end of $e$. There are $8-c(e)=4+w_e$ choices for $y$, the neighbors of $v$ other than $u$ missing $u$. For each $y$ there are **at most $w_e$ choices for $b$**. In fact the two disjoint connected adjacent bags $\{u\}$ and $\{v,y\}$ meet $A$ in their union. Their common exterior contacts include $M(e)$ and all such $b$, disjointly. Now use Section 5.

Conditional on which members of $C$ chose it, the probability of an ordinary merge of any specific opposite edge $yb$ is at most $1/9$. If neither is a center it is zero. Otherwise the center must choose its unique block for that edge, and the other end must choose the same block. Both choices are outside $C$ and independent of the choices in $C$. Each has chance at most $1/3$. When $y$ is a noncenter the product is at most $1/12$. These are necessary events, so the estimate does not need independence of the final groups.

For an edge merged in $C$, charge half the resulting upper bound on the expected number of opposite ordinary merges. For weight zero there is no candidate. For weight one the charge is at most $5/18$, and for weight two it is at most $6\cdot2/18=2/3$.

There is one useful improvement for weight two. If the weight word of $v$ in $C$ is different from $222$, a mate in the partition triangle at $v$ has degree at least three in $H_v$. It has a neighbor $y$ outside the triangle. That $y$ has its own two triangle mates in $H_v$ and this extra neighbor, so $c(vy)\ge3$ and $y\notin P$ by (12). Moreover $y$ misses $u$, since $c(vu)=2$ and both common neighbors are in $C$. Thus one of the six possible $y$ admits the improved bound $1/12$ for each of its at most two candidates. This decreases the half-charge by $1/9-1/12=1/36$. If both ends are centers we may use the better direction, since both count the same cycles.

Subtracting these half-charges from the weights gives the following lower values $a_e$ for use in (16).

| Condition in the block | $36a_e$ |
|---|---:|
| $w_e=0$ | 0 |
| $w_e=1$ | 26 |
| $w_e=2$ and every center endpoint has word $222$ | 48 |
| $w_e=2$ and some center endpoint has another word | 49 |

For clarity, let $I_e$ be the indicator that the pair is merged in $C$, and $Z_e$ the number of opposite ordinary merges forming these cycles with $e$. Conditional on the lists and the input to $C$, $I_e$ is fixed, while $\mathbb E Z_e\le2(w_e-a_e)$ under that conditioning. Summing $\mathbb E[I_e Z_e]/2$ counts every actual cycle between ordinary groups once, from its two directions. Thus the expected positive extra losses between ordinary groups are covered by the expected sum of $w_e-a_e$ over their merged pairs. This justifies using the displayed values before maximizing the local score.

### The reserved group

Handle interactions with $R$ separately, when it is present. For each of its edges $vu$, we have $c(vu)=3$ by the isolated component in Section 6, and $d(v)=9$. There are five private neighbors $y$ at $v$, and for each at most one $b$ by the same three-vertex argument, now using robustness of $v\in R\subset A$. Each opposite ordinary edge has merge probability at most $1/9$ conditional on the lists. Charge the **full** $5/9$ per edge of $R$ here, with no corresponding charge to the ordinary groups. Thus (10) supplies a net expected gain of at least $\frac49\binom{|R|}2$ after these interactions.

## 10. The certificate and its sum

For each block $C$ use the group $U$ maximizing the score
$$
L_C(U)=\sum_{e\in\binom U2}a_e-\binom{|U|-1}{2}
$$
among the groups permitted in Section 8, including the option of doing nothing at score zero. Write $L_C$ for the maximum. By Section 9, conditional on any fixed lists the expected gain of all contractions is at least
$$
\sum_{C\in\mathcal C}\mathbb E[L_C\mid\text{lists}]
+\frac49\binom{|R|}{2}. \tag{18}
$$

The following seven prices $\pi$ are given in units of $1/1000$ in the second row.

| Weight word | 222 | 221 | 220 | 211 | 210 | 111 | 110 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $1000\pi$ | 188 | 172 | 130 | 156 | 115 | 139 | 105 |

For each $x\in P$, denote its word at $C$ by $\sigma(x,C)$ when $x\in C$. By the table of Section 7,
$$
\sum_{C\ni x}\pi(\sigma(x,C))+\frac{\#\{z\in N(x):c(xz)=4\}}{15}\ \ge\ \frac12. \tag{19}
$$
The left side is the adjusted price in that table, since each weight zero occurs in exactly one of the three words.

Let $b_C$ be the number of positive-weight pairs $xz$ in $C$ with $x$ a center and $z$ a noncenter whose list omits $C$. The entire local certificate is the assertion
$$
\mathbb E[L_C\mid\text{lists}]+\frac{b_C}{15}
\ \ge\ \sum_{x\in C\cap P}\pi(\sigma(x,C)). \tag{20}
$$

### A short calculation of (20)

One can check (20) from a table with 16 entries. Here is a derivation, followed by two exhaustive checks of the original inequality.

Fix a block with $f$ centers. For each center $i$ in it put $a_i=48/36$ for word $222$ and $a_i=49/36$ otherwise. Suppose $m\ge1$ centers choose the block. First take these $m$ together, allowing a singleton to have score zero. For any two of them $a_{ij}=\max(a_i,a_j)\ge(a_i+a_j)/2$. Thus the score of this group is at least the sum over its members of
$$
b_i(m)=\frac{m-1}{2}a_i-\frac{\binom{m-1}{2}}m.
$$
We now give lower bounds for the expected improvement from a noncenter.

For center $i$, remove $f-1$ copies of two from its word, corresponding to the other centers. Suppose the remaining digits comprise $A_i$ twos, $B_i$ ones and $c_i$ zeros. Of the twos and ones, let $t,u$ respectively count those at noncenters listing this block. Each listed position chooses it with probability $1/4$ independently.

* For $m=1$ the best partner of $i$ gives expected score
$$
T_i(t,u)=(a_i-13/18)\big(1-(3/4)^t\big)
        +(13/18)\big(1-(3/4)^{t+u}\big).
$$
Indeed, a present two gives $a_i$, otherwise a present one gives $13/18$.
* For $m=2$, if a noncenter with positive weight to **both** chosen centers chooses the block, adjoining it improves the score by at least $2\cdot13/18-1=4/9$. Let $\gamma_2=7/32$, $\gamma_3=1/4$, $\gamma_4=0$. Each of the qualifying listed positions can be credited with probability $\gamma_f$ toward the event that at least one appears. For $f=2$ there are at most two such positions and $1-(3/4)^2=2\cdot7/32$. For $f=3$ there is at most one, and for $f=4$ none. In each column give a chosen center a sign $+1$ for a listed positive digit, $-1$ for a zero (even if unlisted), and zero for an unlisted positive digit. The sum of the two signs is at most twice the indicator of a qualifying listed position. Therefore a valid additive lower bound on the expected improvement is the sum over the two chosen centers of $(2/9)\gamma_f(t+u-c_i)$, with $t,u$ local to each center.
* For $m\ge3$ ignore any improvement from noncenters. Take $\gamma_1=0$ for convenience.

The probability that $i$ is selected and exactly $m$ centers are selected is $p_{fm}=\binom{f-1}{m-1}2^{f-m}/3^f$, taken to be zero for $m>f$. The contribution from $i$ to a lower bound for the left side of (20) is therefore
$$
\frac{A_i+B_i-t-u}{15}
+\sum_{m=1}^{f} p_{fm}b_i(m)
+p_{f1}T_i(t,u)+p_{f2}\frac29\gamma_f(t+u-c_i).
$$
Only $T_i$ is nonlinear, and it is concave in each argument separately. For instance the successive differences of $1-(3/4)^t$ are positive and decreasing. A minimum on the integer rectangle $0\le t\le A_i$, $0\le u\le B_i$ is attained at a corner by minimizing in one coordinate at a time. At most four substitutions therefore give each minimum below. A dash means the word has fewer than $f-1$ twos.

| Word | $f=1$ | $f=2$ | $f=3$ | $f=4$ | Required price |
|---|---:|---:|---:|---:|---:|
| 222 | $1/5$ | $28/135$ | $47/243$ | $61/324$ | $188/1000$ |
| 221 | $209/1080$ | $1217/6480$ | $169/972$ | — | $172/1000$ |
| 220 | $2/15$ | $887/6480$ | $127/972$ | — | $130/1000$ |
| 211 | $743/4320$ | $203/1296$ | — | — | $156/1000$ |
| 210 | $137/1080$ | $25/216$ | — | — | $115/1000$ |
| 111 | $481/3456$ | — | — | — | $139/1000$ |
| 110 | $91/864$ | — | — | — | $105/1000$ |

Every entry meets its required price. Summing over the centers proves (20).

### Exhaustive check of (20)

There are four positions. Put the $f$ centers first, $1\le f\le4$. The center-center weights are all two by (12). Fill the $f$ by $4-f$ array of center-to-noncenter weights with entries in $\{0,1,2\}$. Each row, together with $f-1$ copies of two, must sort to one of the seven words. **No other restriction on the arrays is used.** Noncenter-to-noncenter pairs never occur within a permitted group.

For each array try every subset of the noncenters as unavailable in this block. Given the lists, each center independently chooses the block with probability $1/3$, each listed noncenter with probability $1/4$, and each unlisted noncenter with probability zero. For each subset $T$ of the four positions, compute the largest score among eligible subsets of $T$, including zero. A direct recurrence takes the maximum of zero, the score on $T$ if eligible and the previous values for $T$ with any one member removed. This includes every proper subset by induction. Average the 16 values with the product probabilities and check (20).

| Centers $f$ | Arrays | Subsets of unavailable noncenters per array | Inequalities | Minimum slack |
|---:|---:|---:|---:|---:|
| 1 | 20 | 8 | 160 | $77/432000$ |
| 2 | 64 | 4 | 256 | $103/81000$ |
| 3 | 27 | 2 | 54 | $89/20250$ |
| 4 | 1 | 1 | 1 | $11/10125$ |
| **Total** | **112** | | **471** | |

For example, with four centers every word is $222$. The maximum scores with two, three and four positions present are $4/3,3,5$. Thus the expectation is $(24\cdot4/3+8\cdot3+5)/81=61/81$, exceeding $4\cdot188/1000$ by $11/10125$. The verifier computes every entry by exact fractions, and checks (20) again by direct subset enumeration. The prices were found with the aid of numerical optimization, but only the displayed rational data enter this proof.

### Summation over the lists

By (18)–(20), before accounting for omitted entries and zero weights, we have $|P|/2$ and the contribution from $R$. More precisely, subtract $1/15$ for each center edge of weight zero and $1/15$ for each positive center-to-noncenter edge whose block was omitted at the noncenter. Each such pair occurs in just one member of $\mathcal C$ by Section 8. We now take expectations over the lists.

* At $S\cup R$ the two categories are disjoint, and the total cost is at most $(s+5|R|)/15$ by Section 6.
* At any other noncenter $z\in A$ with $d(z)\le10$ the cost is zero by (12), (13) and the list rule.
* At $z\in A$ of degree $d\ge11$ there are at most $d-6$ zero-weight edges to centers by (14). Each of at most $d$ positive edges to centers has omission probability at most $(d-10)/(d-6)$ by (15). Thus the expected cost here is at most
$$
\frac1{15}\left((d-6)+\frac{d(d-10)}{d-6}\right)
\le \frac{5+11/5}{15}(d-10)
=\frac{12}{25}(d-10)<\frac{d-10}{2},
$$
where $(d-6)/(d-10)\le5$ and $d/(d-6)\le11/5$.

There are no zero-weight center-center edges. The total expected cost is at most $(s+5|R|)/15+X_A/2$. This gives the expected gain in (11), so some outcome in this finite probability space achieves (11). The contradiction with (8) or (9) proves the theorem. $\square$

## 11. Adversarial audit and reproduction

### What the checker does

Run the following command with Python 3.10 or later, without optimization.

```sh
python3 ./verify_r2.py
```

The script takes no inputs, uses only the standard library, refuses to run with assertions disabled, and reads no Stage 1 data. Random choices occur only in the mathematical existence proof. All expectations in the verifier are finite sums with integer or rational arithmetic.

* **Neighborhood coverage.** At every order, `independent_generation` checks the list again by adjoining a maximum-degree vertex of degree $k$. The old maximum is at most $k$, and the neighbors chosen must have old degree strictly below $k$. All such choices are tried. This second check uses set intersections, a separate include-or-exclude independent-set recursion, and direct backtracking over bijections preserving all pair adjacencies. Every admissible extension matches a listed graph, and every listed graph is reached. Starting at the empty graph proves coverage by induction, independently of the minimum-degree search and its canonical labeling. Across all layers there are 178 and 11,347 extension checks for the searches ending at eight and nine vertices.
* **Star contractions.** For the codegree-three case, the two vertices of the chosen pair need not be symmetric in either link. The checker verifies the containing and avoiding triples for each independent pair separately. For codegree four, it insists that the two unused common neighbors are nonadjacent. It also checks all pairs of subsets of the five private vertices of size at most two each. No such pair covers all five.
* **Checks of (20).** In addition to verifying every substitution in the hand calculation, the checker evaluates the original block inequality twice. The first enumeration uses arrays with entries $0,1,2$ and a recurrence on subsets. The second, `independent_blocks`, permutes each of the seven words in every order, retaining the forced twos in center positions. It recomputes the directional costs from the private-neighbor counts and $1/9,1/12$ bounds, then takes the better direction. It tries every allowed group directly. For fixed lists, an outcome in which exactly $u$ centers and $v$ listed noncenters choose this block has probability $2^{f-u}3^{l-v}/(3^f4^l)$ for that specified subset, with $l$ listed noncenters. This second computation sums over the subsets, checks total mass one, and verifies all 471 inequalities again. Both derive the minimum slack $77/432000$.
* **Contraction accounting.** `gain_audit` checks (17) against induced-cycle counts for all 74,896 bipartite cross graphs with each side of size two to four. Two disjoint cross edges really cost one extra edge. All four edges between two pairs instead save one. It separately checks (16) on 180,224 collapses. For each of the $2^{14}$ choices of exterior vertices with distinct nonempty proper neighborhoods in a four-clique, it tries all 11 nonsingleton subsets to collapse and compares the bound with the actual loss of edges. The general identities in Section 9 allow arbitrary multiplicities. They apply also to the possibly larger group $R$.
* **Boundary and tree checks.** `boundary_audit` enumerates all 456 pairwise intersecting families of pairs on seven points, including the empty family. It checks the cycle construction for families without a common point, the slope and endpoint for the cost bound, and the strict final comparison for every $r$. `cut_check` tries every possible $e(B)$ at $m=8$ in Section 6. `tree_audit` checks (1) against existence of disjoint spanning forests on all 65,536 pairs of multigraphs with three vertices and four labels per graph, allowing repeated edges and representing any loop by a loop at vertex zero. The unbounded assertion uses induction in Section 2.

### Routing controls, independent of the coloring proof

`rooted_search` grows every connected bag from its own root by adjoining nonterminals, layer by layer. It discards a candidate from the choice list only if its external neighborhood is too small to touch all required disjoint bags, and still grows its supersets. At each size bound it backtracks over the lists enforcing disjointness and required contacts. Any positive model is checked by a second connectivity traversal and direct contact tests. Exhaustion of all sizes certifies a negative.

As a negative control the doubled graph of the six-cycle with an extra length-two path between opposite vertices, rooted at the independent copies, fails its seven-terminal demand, as in [Kriesell–Mohr, Section 3](https://arxiv.org/pdf/1911.09998). For each original edge put all three edges between the two pairs of copies except the root-to-root edge. This gives a length-three path in the two required colors.

For the octahedron with parts $01,23,45$ the checker also tests three families of cyclic supports of length-five paths. The supports are $02,24,04$ and $02,12,13,03$ and $02,24,04,25,05$. Every other path has length three. Use one internal copy per color throughout, with a second copy for colors incident to the support. A long path uses both copies of each endpoint color, in either order independently. All $64+256+1024=1344$ systems have rooted models. This is a stress test of cyclic sharing only. There is no inference to arbitrary octahedron paths from these samples.

### Failure modes addressed in the proof

1. **Order and connectivity.** The codegree argument for $15$ through $18$ is independent of the order-19 theorem. Deleting three vertices is used with either a proof of internal connectivity for specific roots or a robust vertex. Contracting an opposite edge when lifting a cut costs two vertices if the merged vertex belongs to the cut. In that case the lift has order at most seven and contains the cycle.
2. **Roots and gluing.** The seven contacts asked of the weaker side of a cut include the edge inside its opposite pair. The other three contacts on its roots are already supplied by the strong side. It would be invalid to compare a side's full edge count including edges within the roots to the thresholds seven and five. Formula (5) removes those edges.
3. **Exceptional clique incidence.** The unrestricted assertion that every surviving covered degree-nine neighborhood has an isolated four-clique component is false. One of the 14 cases has two disjoint four-cliques and meets two classes. Only the chosen proper region excludes that case. When the region is the entire graph, covered vertices are ordinary noncenters and (8) pays for them.
4. **Coloring after a contraction.** A contracted star as a whole cannot be expanded monochromatically. We color only its independent leaves and leave its center uncolored. The two chosen leaf sets are disjoint, including inside the common neighborhood. The two available-color bounds permit sequential reinsertion even when the smaller list is a singleton contained in the larger list.
5. **Assignment capacity.** Independent offers of probability $1/4$ to every block at a high-degree noncenter could use it several times. Here a list has at most four entries, and the vertex chooses at most one. For the probability estimate of an opposite merge, we fix the lists first and use independence of choices at distinct vertices. The two opposite vertices are outside the current block by the missing diagonals. Final group decisions are never assumed independent.
6. **Simultaneous contraction.** Other contractions may increase the codegree of a surviving edge. Formula (17) counts the possible cost rather than extrapolating a sum of single-edge gains. The half-charge for an ordinary interaction is taken on both edges. For an interaction with $R$ the full bound is charged once, on $R$.
7. **Scope.** The tests verify finite reductions and numerical inequalities. The cuts, lifting arguments, probability bounds and the reduction to finite cases are mathematical arguments, not formally checked derivations. The strongest external ingredient is the rooted theorem of Dvořák, including its 4-light target table. Independent review of those applications and Sections 7–10 is particularly important for a result of this scope.

## Appendix. What the two-star lemma gives for six colors

A separate application of the two-star lemma gives a restriction on a minor-minimal non-six-colorable graph without a $K_7$ minor. Such a graph is 7-contraction-critical. For any degree-seven vertex $x$, the argument of Section 2 with six available colors gives $\alpha(G[N(x)])\le2$. If $x$ lies in no five-clique, **all its neighbors have degree at least eight**.

Indeed suppose a neighbor $y$ has degree seven. In $G[N(x)]$ the nonneighbors of $y$ other than $y$ form a clique, since two nonadjacent ones together with $y$ would be independent. This clique has size at most three because $G[N(x)]$ has no four-clique. Hence there are at least three common neighbors of $x,y$. They cannot form a clique, as a triangle among them with $x,y$ would give a five-clique. Use an independent pair of them as the leaves at $y$. Four neighbors of $x$ remain after omitting $y$ and this pair. They too contain an independent pair since $x$ lies in no five-clique. Use that pair at $x$. The available-color bounds for $k=6$ are at least two at $x$ and one at $y$, a contradiction. Degrees below seven are impossible by seven-connectivity.

Here is a further restriction. Call a vertex **uncovered** if it is in no five-clique, still working only in this appendix's 7-contraction-critical graph. Each uncovered degree-seven vertex $x$ has **at most three uncovered degree-eight neighbors**. We give the exact reduction and finite check, implemented by `six_color_appendix`. No edge density or codegree cap from the seven-color proof is assumed.

Write $H_v=G[N(v)]$ as before. Let $y$ be an uncovered degree-eight neighbor of $x$ and $L=N(x)\cap N(y)$. Again the nonneighbors of $y$ in $H_x$ other than $y$ form a clique of size at most three, so $|L|\ge3$. The graph on $L$ has no triangle, and no independent triple because $\alpha(H_x)\le2$. If $|L|\ge4$ there are two disjoint independent pairs in $L$. Otherwise the nonedges intersect pairwise, so all meet one vertex or form a triangle by the same elementary pair argument as in Section 6. The first would leave a clique of size at least three, and the second an independent triple. Use the two disjoint pairs as leaf sets at $x,y$. The bounds in the two-star lemma with $k=6$ are two and one. Consequently $|L|=3$ and $G[L]$ is an edge and an isolate or a three-vertex path.

For each independent pair $D_0\subseteq L$, an independent triple in $H_y-x$ may neither avoid $D_0$ nor contain it. If it avoids $D_0$, take it at $y$ and $D_0$ at $x$, giving at least one free color at $x$ and two at $y$. If it contains $D_0$, take it at $y$ and choose an independent pair at $x$ among the four vertices of $N(x)\setminus(\{y\}\cup D_0)$. Such a pair exists since $H_x$ has no four-clique. It is disjoint from the triple since $L$ has independence number two. The bounds are now at least two at $x$ and one at $y$.

The following finite elimination uses just these facts, adjacency consistency and the two-star lemma.

1. Enumerate the graphs $H_x$ of order seven with independence number at most two and no four-clique, by trying all vertex insertions respecting these two hereditary conditions. There are nine. Try each four-element subset $U$ of vertices of local degree three as proposed uncovered eight-neighbors. Three graphs admit such trials, giving 15, one and one respectively.
2. For each $y\in U$ list possible $H_y$. Put $x$ first, then the three members of $L$ in their known order in $H_x$, then four private vertices. The first four positions have known adjacency. The four private vertices have no independent triple, as they all miss $x$ and $\alpha(H_y)\le8-5=3$. They have no four-clique. Try all 64 graphs on these four, up to permutations, and all $2^{12}$ choices of contacts from them to $L$. Require no four-clique, independence number at most three, and the triple tests above. Up to permutations fixing the first four positions pointwise there are 96 possibilities when $G[L]$ is an edge and an isolate, and 285 for a three-vertex path. The checker uses one labeling of each link and transports every possibility along an isomorphism to the given labeled link.
3. For each adjacent $y,z\in U$ test pairs of descriptions for $H_y,H_z$. The neighbors of $z$ in the first must match the neighbors of $y$ in the second. Try every bijection of these sets preserving their induced edges and fixing the identities of $x$ and all their common neighbors already named in $H_x$. For each matching, try all nonempty independent leaf sets at both ends avoiding the other end. Sizes at most three suffice by the independence bound. The two sets can intersect only on the matched common neighbors. For every disjoint pair, if the two bounds in the two-star lemma are both at least one and one is at least two, reject the matching. Keep a pair of descriptions only when at least one matching survives.
4. Delete any description at $y$ with no remaining compatible description at some adjacent $z\in U$. Iterate until a list is empty or no deletion is possible. Genuine descriptions could never be deleted, by induction over the deletions using the actual common vertices as the matching. In all **17** trials a list becomes empty.

This proves the restriction. To translate it into a density bound, let $b_7,b_8$ count covered vertices of degrees seven and eight respectively, and put $Y=\sum_v(d(v)-9)_+$. The $n_7-b_7$ uncovered seven-vertices form an independent set and each has at least four neighbors of degree at least nine or covered neighbors of degree eight. Every vertex of degree $d$ sees at most $d-5$ members of that independent set. Hence
$$
4(n_7-b_7)\le 3b_8+\sum_{d(v)\ge9}(d(v)-5).
$$
Since $d-5=4(d-8)-3(d-9)$ for $d\ge9$, the degree sum gives
$$
e\ge4n+\frac38Y-\frac12 b_7-\frac38 b_8.
$$
In particular, if $b_7=b_8=0$, then $e\ge4n$. Every edge with $d(x)+d(y)\le21$ then has codegree at most four. To see the last two degree sums explicitly, write $t=d(x)+d(y)$. We have $Y\ge(t-18)_+$ and $\lceil3(t-18)_+/8\rceil\ge t-19$ for $t\le21$. Thus $e-d(x)-d(y)+1\ge4(n-2)-10$. Mader's seven-connectivity leaves a five-connected graph after deleting the two ends, so Dvořák's Theorem 2 applies as in Section 3.

This appendix concerns properties of a minor-minimal counterexample. Absence of a five-clique as a subgraph is not preserved by taking minors, and the last bound does not settle six-colorability. The main seven-color theorem has no restriction on five-cliques or on the lengths of any routes. It does not assert unrestricted abstract octahedron routing or property $(*)$ for every proper subgraph of the octahedron.

