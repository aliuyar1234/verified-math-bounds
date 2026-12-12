# Six colors cannot avoid a whole interval around the unit chord

**Theorem.** For every $\varepsilon>0$, any six-label assignment on the unit two-sphere has two distinct points of one label whose Euclidean distance is in $(1-\varepsilon,1+\varepsilon)$. No measurability is required.

Equivalently, **there is no cover by six closed independent sets** for the *exact* unit chord. Indeed a closed cover has a positive distance gap by compactness, and a coloring with a positive gap gives a closed cover by taking closures. The closed sets here can be highly disconnected. There is no assumption on distances between separate patches of the same label. The conclusion also applies when the closures of the six classes are independent. Independence of the classes alone need not survive closure.

This result does **not** give the corresponding lower bound for exact-distance measurable colorings. A single contact between closures can be harmless in a measurable coloring. Also the compactness theorem for graph colorings allows a *different* finite witness for every positive tolerance. It gives no fixed finite witness at zero tolerance.

## Overview

Use a finite map with small polygonal tiles. At a three-color vertex the unit-neighbor circle uses the three other colors. The order of these colors forces a local configuration of neighboring three-color vertices. In the plane the analogous circle step is exactly one sixth of a turn. On this sphere it is larger, and the plane counting argument loses a crossing. The proof below uses oriented counts to handle that loss. They force a particular incidence structure with twelve lifted labels and twenty signed triples. Sixty actual points from these triples would violate a degree-four spherical harmonic inequality. The last step is an integer certificate.

The circle and two-circle arguments are adaptations of the cyclic coloring and bicycle methods in [Voronov, Sections 3–6](https://arxiv.org/abs/2304.10163). We give the arguments here for the sphere. The certificate [map_flags.json](map_flags.json) and its [isolated checker](map_check.py) cover the numerical comparisons, finite incidence checks, matrix signs and polynomial extrema in this proof. As with the other results the analytic and topological arguments are written proofs, not formalized code.

Distances in the rest of the proof are **angular**. Write $a=\pi/3$. Say that points are near if their angular distance is $<a$, and far if it is $>a$. Use the usual orientation of the sphere. A unit-neighbor circle is
\[
 C_p=\{x:p\cdot x=1/2\},\qquad D_p=\{x:p\cdot x\ge1/2\}.
\]
On $C_p$ the unit chord corresponds to a longitude step
\[
 \theta=\arccos(1/3),\qquad \pi/3<\theta<2\pi/5.
\]
Indeed two longitudes differing by $s$ give dot product $(1+3\cos s)/4$, and $\cos(2\pi/5)=(\sqrt5-1)/4<1/3$. In particular $5\theta<2\pi$.

## 1. Reduction to a finite map

Assume a coloring with positive tolerance. Take a fine spherical polygonal tiling, trivalent at its vertices, and assign each closed tile the color of a point in it. A sufficiently fine mesh preserves a positive tolerance, even on the boundaries where all incident colors are retained. For existence one can subdivide faces of a polyhedral sphere into a fine triangulation, radially project, and take the dual cells by joining triangle centers to edge midpoints by short segments. Valence-two corners are allowed on arcs. Merge adjacent tiles of one color. At a trivalent vertex any two incident tiles share a side, so no additional isolated contacts of distinct same-color components occur. A point has a **palette**, the set of all incident labels, and points at distance $a$ have disjoint palettes.

Each closed connected monochromatic region has diameter strictly less than $a$ by connectedness. We may fill its holes with its color. To check this, such a region $R$ lies in an open cap of radius $a$ about any of its points. Its geodesic convex hull still has diameter $<a$ by normalizing convex combinations and using the strict dot product bound. In the containing hemisphere use central projection to a plane. Every bounded complementary component lies in the convex hull, by separation, and its boundary is contained in $R$. The component outside the hull is the exterior. If a point outside the filled region of the same color acquired a forbidden neighbor inside a hole, its unit-neighbor circle would have to meet the hole boundary, since this circle is connected and has diameter $2a$. This was already forbidden. Compactness of finitely many closed regions keeps a positive gap. Filling uses the original tiles and decreases the number of regions. Repeat until all regions are disks. In this argument the polygonal boundaries are disjoint simple closed curves for each region, by local trivalence. At a corner of a single color the incident sectors of that color are consecutive.

The interface graph is now connected. For example, each disk attaches to just one component of its boundary graph, and the union of graph and disks is connected. A graph with no triple vertex would be a circle separating two disks, which cannot both have diameter $<a$ and cover the sphere. Suppress corners of degree two. Each edge carries the unordered pair of its two neighboring colors. Its endpoints are triple vertices, and each triple vertex has its three different color pairs as incident edges. Use the sign of a triple vertex given by its cyclic color order relative to increasing label order. An edge contributes opposite induced orientations at its two ends on the common color pair. This follows by following its two sides from one end to the other.

We can and do take each $C_p$ based at a triple vertex transverse to the boundaries and missing all other vertices, including polygonal corners. Small generic perturbations of the finite polygonal map suffice. Alternatively, in each argument about the crossings of a *single* such circle, use $C_{p'}$ with $p'$ arbitrarily close to $p$, preserving which vertices are inside and which colors are absent on the circle. This works since every triple except the complementary one shares a color with $p$ and a complementary vertex has distance $>2a$ as shown next. The centers producing a hit or a tangency to a fixed finite set of points and geodesic segments form a finite union of circles and points. The perturbation is only for counting crossings. All distance comparisons between vertices refer to their actual locations.

## 2. Clusters of equal triples

Complementary triples are at distance $>2a$. Otherwise their circles have a common point, leaving no color for that point. More explicitly, two caps' boundaries of angular radius $a$ have a common point when their centers have distance $\le 2a$ by the spherical cosine rule.

Two vertices of the **same** triple cannot have separation $a<d\le 2a$. Here are details of the two-circle argument. Both circles would use the same three remaining labels. Map their union continuously to the boundary of the triangle of these labels, with disjoint supports at unit chords. This is possible by thickening the three closed classes slightly, using the positive distance gap, and normalizing the distances to the complements of the thickenings. The image is on the triangle boundary since every point has a unit neighbor in its own circle. Give the boundary a perimeter coordinate modulo 1 with edges of length $1/3$. At unit chords the difference of coordinates lies in $[1/3,2/3]$ modulo 1. This follows from disjoint supports on a three-element set.

Call the centers $p,q$. For $x\in C_p$ the distance $r$ from $q$ ranges from $d-a$ to $d+a$ since $d+a\le\pi$. Move $x$ continuously along a branch on which $r$ decreases from $2a$ to $a$. Let $\alpha$ be a continuous lift of its longitude about $q$. Its two unit neighbors in $C_q$ have longitudes
\[
 \alpha\pm\beta(r),\qquad
 \cos\beta(r)=\tan(r/2)/\sqrt3.
\]
Thus $\beta$ runs from zero to $\theta$. Lift the triangle coordinate along the real longitude line of $C_q$ to a continuous function $F$. The difference of $F$ at these two longitudes has absolute value at most $1/3$ throughout. Indeed both differences from a continuous lift of the coordinate of $x$ remain in the same interval $[n+1/3,n+2/3]$, since the two points agree at the start. At the end, however, the difference is a sum of two forward $\theta$ increments of $F$. All such increments lie in **one** interval $[k+1/3,k+2/3]$ by continuity, hence have the same sign and magnitude at least $1/3$. This is a contradiction.

For a fixed triple the near relation is therefore an equivalence relation, by the triangle inequality. Call its classes clusters. Distinct clusters of the same triple have all distances $>2a$. There are at most two such clusters, since three points at these distances would have a sum vector of negative squared norm. Also, two such clusters preclude any complementary triple, by the same calculation. Write $z_H$ for the sum of the signs in a cluster $H$.

## 3. Oriented crossings on one circle

Fix a triple vertex $p$ with palette $A$. Let $B$ be the other three labels. Its transverse circle as in Section 1 uses only $B$. Between crossings read its colors in a chosen cyclic order of these three labels. Count each forward change as $+1$, each backward change as $-1$. The sum around the circle is $3w$ for an integer $w$. For a step of longitude $\theta$ starting and ending away from crossings, the sum is never zero modulo 3 by properness. As the step slides, the sum changes by one at a time. Two crossings cannot be a step apart since two two-element subsets of $B$ intersect. Hence the sum always lies in $\{3k+1,3k+2\}$ for one integer $k$. Choose the cyclic order so that $k\ge0$. The mean sum is $3w\theta/(2\pi)$ by counting the fraction of starting points that see each crossing. In particular
\[
 w\ge (k+1/3)2\pi/\theta,\qquad w\ge 2 .
\]
For each of the three directed consecutive color pairs, the net crossing count around the circle is $w$. Over a single step it is $k$ or $k+1$, since the color path lifts to consecutive integer levels and its net change is $3k+1$ or $3k+2$. Also any arc of length $>3\theta$ contains a crossing of any specified pair. Otherwise its color path stays on the path obtained by deleting that edge of the triangle, so the net change over three steps is at most two, although each step contributes at least one.

Fix one pair $j,l\in B$. Trace each crossing of that pair along the interface into the disk until it meets another boundary crossing or a triple vertex. Call the latter crossings attached. An attached endpoint must have palette $\{j,l,i\}$ with $i\in A$, since a complementary triple is impossible there. For each fixed $i$, the attached endpoints lie in one cluster since they are inside the disk and cannot be more than $2a$ apart. The corresponding attached crossing positions are pairwise near. Indeed one can move independently along both attaching paths from their endpoints, and equality at $a$ is forbidden throughout by the common color. Thus the positions are contained in an arc of longitude length $<\theta$. To see this, lift around one position to $(-\theta,\theta)$ and compare the two extremes, using $3\theta<2\pi$.

**Crossing claim.** If at most two choices of $i$ are possible, then there are exactly two. Each contributes net $+1$ in the directed order and $w=2$.

We justify the handling of paths between two circle crossings carefully. The endpoints of such a path are near, so they bound a short arc $I$ of longitude length $<\theta$. Both translates $I\pm\theta$ have only the third color. In fact for a point at a translated interior longitude, the two endpoints have angular distances on opposite sides of $a$ from that point, by the chord formula on the circle and $2\theta<\pi$. Its unit circle therefore meets the connecting path. At translated endpoints use the endpoint itself. This forbids both $j,l$ there. Thus on $I$ only $j,l$ occur. For all such arcs of this pair take the inclusion-maximal ones. They are disjoint since the interior paths are disjoint and alternating endpoints in a disk would force intersection. The arcs are short, so overlapping arcs with nonalternating endpoints must be nested. Every paired path contributes opposite crossing signs at its ends, by the two sides of the path in the disk.

On a maximal arc, keeping the outside colors, remove all switches if the outside colors agree and otherwise keep one switch of the required sign from the attached ones. Such a switch exists by the signed count, since every paired path inside contributes zero. This change preserves properness on the circle, including the two-color values at switches, since the translated arcs keep only the third color. It preserves $w$ and hence $k$. Now only attached positions remain for the pair. They cannot all lie in an arc of length $\le2\theta$, since the remaining arc has length $>3\theta$. In particular there must be two groups, occupying disjoint short arcs. Nor could any maximal arc have contained attached positions of both groups before the change. Every point of that maximal arc is within longitude $\theta$ of **all** the attached positions of either group in this case. For each group start with one of its positions inside the maximal arc and use that no pair crossing can occur on the two translates of the arc. This would put all positions in a single arc of length $\le2\theta$. Thus each group's signed count has been preserved separately.

One further cancellation has to be excluded before assigning the two groups’ net counts to the two third colors separately. Suppose there were vertices $q,r$ with these two different third colors in the count on this pair, joined inside the disk by a path of the interface of colors $j,l$. Here $b$ denotes the remaining third color of $B$. This includes the possibility that their interface never reaches the circle. Every retained switch position is within angular distance $a$ of **both** $q,r$. Move along its attached path to the endpoint, which is in the cluster of one of these vertices, and along the proposed interior path. All comparisons stay near by the common color and the distance gap.

For a point $q$ at distance $0<d\le a$ from $p$, its closed radius-$a$ cap cuts $C_p$ in a longitude interval centered at its bearing of half-width $\arccos(\tan(d/2)/\sqrt3)<\pi/2$. Consequently all retained switches are in the intersection of two distinct intervals each shorter than $\pi$. The intervals are distinct since the center and half-width determine the point. The intersection must be a nontrivial interval, since the retained switches cannot fit in length $2\theta$. At at least one endpoint, just outside the intersection, one cap contains the circle strictly and the other misses it strictly. This is impossible for a point of color $j$ or $l$ because the connecting path has both colors throughout and would straddle its unit circle. Hence that open interval uses only $b$ up to a null set. The modification of switches of $j,l$ never changes an open interval of $b$.

The complementary interval has length greater than $\pi>2\theta$, with no switch of $j,l$ in the modified word. Its lift therefore lies in three consecutive integers with $b$ the middle one. Two consecutive positive steps from that middle value, or two positive steps ending at it, are impossible. Choose their initial or final point in the just-described interval sufficiently close to its endpoint. This contradiction proves that no such hidden cancellation is possible.

For either group take a step of length $\theta$ containing its entire short arc and avoiding the other group's arc. This is possible because the two intervening gaps together exceed the extra length required. Endpoints can avoid the finitely many crossings. Each net count is therefore $k$ or $k+1$. Consequently $w\le2(k+1)$, incompatible with $w\ge(k+1/3)2\pi/\theta$ for $k\ge1$. Thus $k=0$, $w=2$, and each group contributes one. This proves the claim.


## 4. Local signed counts and an essential cluster

In the open disk about $p$ count signed triple vertices as oriented triangles in the label simplex. Denote the resulting chain by $Z$. Orient the triple $A$ by increasing order and orient $B$ compatibly with the circle count, adjusting the common sign convention for induced boundaries if needed. The boundary of $Z$ is the circle's color walk. One proof is to sum the signed boundaries at all interior triple vertices. The two contributions along each interior edge cancel, and a path from the circle back to the circle contributes zero. The same cancellation holds separately for each chosen pair, with the contribution at an attached crossing equal to that at its interior endpoint up to the common orientation convention.

Let $\alpha_i$ be the oriented edge opposite $i$ in $\partial A$, with its boundary sign included. Define $\beta_b$ correspondingly for $B$. Here $[b]*\alpha_i$ denotes putting $b$ first in the oriented triangle. Since $B$ cannot occur in the disk, write
\[
 Z=z_H A + \sum_{i\in A,b\in B} X_{ib}\,[b]*\alpha_i
                  +\sum_{i\in A,b\in B} Y_{ib}\,[i]*\beta_b .
\]
Indeed the occurrences of $A$ in the disk are exactly the cluster $H$ of $p$. Say that a position of $X$ is **occupied** if the corresponding triple occurs anywhere in this disk, even with zero net sign. Its triple and the corresponding $Y$ triple are complementary, so occupancy forbids that $Y$ triple anywhere in the disk. In particular there is at most **one** occupied position per column $b$. Two would leave just one possible third color at crossings of the pair $B\setminus\{b\}$, contrary to the crossing claim. For a column with an occupied position the other two $Y$ coefficients are nonzero, again by that claim and cancellation along paths of the pair.

Two elementary boundary identities will be useful.
* For every $i$, $\sum_b X_{ib}=-z_H$, by taking the coefficient on $\alpha_i$.
* If the $X$ coefficients outside row $i$ vanish, the three $Y_{ib}$ in row $i$ are equal. Indeed the mixed edges joining $i$ to $B$ have zero boundary coefficient. The $X$ terms in row $i$ do not use $i$, so $\sum_b Y_{ib}\beta_b$ is a cycle on a triangle, whose three coefficients must agree.

Suppose $z_H=0$. Occupied positions can use at most one row. Otherwise there are two or more occupied rows and at most three occupied positions. The zero row sums allow at most one row with a nonzero coefficient. Choose that row if it exists, and otherwise any occupied row. Its $Y$ coefficients are constant, and one is zero by occupancy. But a column with a different occupied row requires a nonzero $Y$ coefficient in the chosen row. This is impossible.

For clarity, if an edge of the actual map joins a vertex in $H$ to a different triple, that endpoint is near **every** vertex of $H$. Start at its endpoint in $H$ and travel along the edge, keeping a common color with any fixed vertex of $H$. Thus that other triple occupies an $X$ position at every $p\in H$. An edge between two vertices of the same type always stays within one cluster at the level of its endpoints.

There must be a cluster with $z_H\ne0$. Otherwise all actual edges from each cluster to other types use a single color pair at that cluster, by the one-row assertion. The connected interface graph then has all triples containing one fixed pair. Indeed on a path of clusters each successive edge must keep the same pair. If there is only one type, choose any pair in it. At a triple vertex the three remaining labels would have no pair appearing in *any* triple, contradicting the nonzero circle count after canceling the paired paths. This proves existence.

## 5. The forced finite incidence structure

Call a cluster essential if its signed count is nonzero. Let $H$ be essential with type $A$. Each row must have a nonzero $X$ coefficient, by the first boundary identity. The three occupied positions therefore form a bijection from the removed colors $i\in A$ to the added colors $b\in B$. For each of the three pairs in $A$ there is an actual edge along this pair to a different triple. Otherwise at that pair the contributions of $H$ would cancel internally, giving zero signed count. These three neighboring types are exactly the occupied positions, independent of which vertex of $H$ we use. All neighbors reached on a fixed pair have their endpoints in a **single** cluster $J$, since their endpoints are near every chosen vertex of $H$ and have the same type.

For the same pair, the only clusters joined to $J$ along it are $H$ and $J$ itself. Indeed take an actual edge $h_1 j_1$ and another $j_2 v$ on that pair, with $h_1\in H$ and $j_1,j_2\in J$. Since $j_1,j_2$ are near, the whole two edges are mutually near by connectedness and the common pair. At $h_1$ the only other type on this pair is the type of $J$, so $v$ is in $H$ or $J$. Summing the boundary coefficient of this pair over the two clusters now gives cancellation. In particular $|z_J|=|z_H|\ne0$, and their signed orientations induce opposite orientations on the common pair. By connectedness every cluster is essential.

Here are full details of how we use the small finite checks. Regard each triple type as a triangle with abstract labels. The preceding bijection fixes the neighbors of one triangle, up to renaming the six labels. At a neighboring triangle the edge back is given, and the two other possible matchings of removed to added labels are distinguished by a complementary-pair exclusion. Any two successive edges in the cluster graph have actual representatives whose outside endpoints are near, by moving along the two edges from the two near middle endpoints. For a length-two walk from $H$ through $J$ this puts the new endpoint near some $h_1\in H$. At that $h_1$ every neighbor type of $H$ already occurs nearby. The new endpoint cannot be complementary to any of these types.

For example with root $123$ and neighbors $234,135,126$, the other neighbors of $234$ must be $245,346$. The option $246,345$ conflicts with $135,126$. The function `incidence` in the checker verifies this propagation at every oriented adjacency of a fixed ten-triple model, as follows.

1. Project the supplied twenty faces by identifying six pairs of opposite vertices. Check that the resulting set $P$ consists of ten distinct triples of six labels with no complementary pair. Two types are adjacent when they share two labels. Check connectedness, three neighbors per type and the bijection of removed to added labels. Thus the start of the actual construction can always be renamed to a chosen root of $P$ with these neighbors.
2. For every directed adjacency $t,u$ of $P$ enumerate all six possible local bijections at $u$ keeping a return to $t$ and excluding complements of the neighbors of $t$. Verify that precisely the listed neighbor set of $u$ survives. This forces the actual type graph to follow this model by induction on walks. Every model neighbor occurs at each step, so all ten types occur.
3. For each type take its two possible orientation signs. The next sign is forced by opposite induced orientations at the shared pair. Check that this twenty-state graph is connected. Consequently all twenty signed states occur, since the actual graph follows every walk. There are at most two clusters of any type, so **each state represents exactly one cluster**.
4. Check that the supplied twenty faces on twelve vertices realize exactly this signed graph by matching neighbors and propagating signs. The two faces of opposite signs of a type are exchanged by the supplied involution. Common edges keep the same two lifted labels. Each lifted vertex has a link which is a five-cycle. For each triangle $t$ the six lifted vertices outside $t$ and its opposite induce a six-cycle in the edge graph.

We now use these twelve lifted labels on the actual map. At a triple vertex identify its three original colors with the vertices of its signed face. Along a boundary edge the two lifted labels agree at both ends, either by adjacency or because the endpoints represent the same cluster. The boundary of each disk is connected so its color has a consistent lifted label. At every boundary different incident labels are joined in the lifted graph.

## 6. Sixty flags on the sphere

For each lifted vertex $v$ there is a tile of lifted color $v$ whose boundary sees **every** incident signed face. Fix one face $t$ containing $v$. The sum of signs at its occurrences is nonzero. Partition these occurrences by their incident tile of label $v$. Some such tile has a nonzero signed sum on $t$. Read the neighboring lifted labels around that tile. They give a closed walk in the five-cycle link at $v$. The signed sum just found, up to a fixed sign, is the net traversal count across the link edge opposite $v$ in $t$, because the relative order of the two neighboring labels determines the sign of the outgoing triple. A walk on a cycle with a nonzero net count across one edge traverses every edge. This proves the assertion.

Choose one such tile $R_v$ per lifted vertex. It is near every point of every tile of lift $v$. Any such tile has a triple vertex, and $R_v$ has one of the same signed face. The two vertices are in the same cluster, hence near. The two tiles are connected, and their common original color prohibits equality at $a$ throughout their product.

For each **flag** $(t,v)$, meaning a face and one of its three vertices, take $x_{t,v}$ to be an occurrence of that face on the boundary of $R_v$. There are sixty unit vectors, possibly with repetitions. Write $-t,-v$ for the abstract opposite face and vertex. This notation does not presume geometric antipodes. The following restrictions apply to $s=x_{t,v}\cdot x_{u,w}$.

* If $v\in u$ or $w\in t$ then $s\ge1/2$ by the property of $R_v,R_w$.
* If $u=-t$ then $s\le-1/2$ by the distance between two different clusters of the same type.
* If $u$ contains the opposite of any $i\in t$ then $s\le1/2$. Indeed $x_{-u,i}$ is near $x_{t,v}$ and has distance $>2a$ from $x_{u,w}$.
* If $t$ and $u$ share a lifted label $i$, then $s\ge-1/2$. Any point of $R_i$ is near both.
* If $v$ has original color outside the original triple of $u$, then $s\ge-1/2$. On the circle based at $x_{u,w}$, the lifted neighboring labels give a closed walk in the six-cycle of Section 5. Projected to original labels this walk has nonzero winding by Section 3. It must visit all six lifted vertices, since a walk omitting a vertex is a walk in a path and has zero net count after projection. In particular this circle meets a tile of lift $v$. That contact is near $x_{t,v}$ and has distance $a$ from $x_{u,w}$. If the circle was perturbed, let its center tend to the vertex to get the weak inequality. The same conclusion holds with the two flags exchanged.

## 7. Exact contradiction

Write $P_\ell$ for the Legendre polynomial with $P_\ell(1)=1$. For any sixty unit vectors in three dimensions the matrix $(P_\ell(x_i\cdot x_j))_{ij}$ is positive semidefinite by the spherical harmonic addition theorem. Hence for positive semidefinite real symmetric weights $Z_\ell$ the sum
\[
 \sum_{i,j=1}^{60}\sum_{\ell=1}^{4}(Z_\ell)_{ij}P_\ell(x_i\cdot x_j)
\]
is nonnegative, by the trace product inequality.

Order the flags by the face list, then increasing lifted label. The four matrices in the certificate have integer entries. The checker uses exact leading principal minors to prove each positive definite. For each ordered pair it derives a closed interval for the dot product from Section 6, using exactly 1 on the diagonal. It bounds the corresponding polynomial from above by the largest degree-four Bernstein coefficient on each of 32 equal subdivisions and then takes the maximum of these upper bounds. Specifically the coefficients in powers of $s$ for eight times the polynomial with weights $a_1,a_2,a_3,a_4$ are
\[
 (3a_4-4a_2,\ 8a_1-12a_3,\ 12a_2-30a_4,\ 20a_3,\ 35a_4).
\]
On each subinterval use the affine parameter $r\in[0,1]$. If $p_k$ are power coefficients in $r$, the Bernstein coefficient of index $i$ is $\sum_{k\le i}p_k\binom ik/\binom4k$. The basis is nonnegative and sums to 1. No grid inference is used. The sum of the upper bounds is at most
\[
 -8312122038588885/2097152<0.
\]
This contradicts nonnegativity and proves the theorem.
