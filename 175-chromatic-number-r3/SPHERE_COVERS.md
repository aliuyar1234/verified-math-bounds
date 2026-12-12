# A seven-color obstruction for separated pieces on the unit sphere

All distances below are Euclidean chords, so a unit edge subtends $60^\circ$. Here is a restricted geometric result from the Stage 2 search. The separation hypothesis matters.

**Theorem.** A finite cover of $S^2$ by closed geodesically convex sets of diameter at most one needs at least seven labels if distinct sets with the same label have distance at least one. Overlaps, boundary contacts and equality at distance one are allowed. The same conclusion holds for arbitrary finite closed covers of diameter strictly less than one with the same separation condition.

In particular, none of the six-color constructions obtained by covering with convex pieces of diameter at most one and separating repeats by at least one can succeed, even with arbitrary boundary rules. This excludes separated geodesic Voronoi polygons, separated round caps and separated curved convex patches, including rotated copies of the four-patch example in [the sphere note](SPHERE_PROOF.md). It also excludes arbitrary closed pieces with diameter at most one and **strict** separation of repeats. For countably many pieces satisfying the separation assumption with finitely many labels, compactness already forces finiteness by picking one representative per piece per label. One can take closures of pieces before applying the convex version.

A proper measurable coloring does **not** imply this hypothesis. Two disjoint components of one label can have every cross-distance below one. More generally, the relation “has the same label and lies at distance below one” need not be transitive. The theorem does not rule out six measurable colors.

## 1. Two geometric facts

Remove empty sets. Write $A$ for a member of the cover. For all $x,y\in A$ one has $x\cdot y\ge1/2$. Let $v$ be the nearest point to the origin in its Euclidean convex hull. This compact convex hull misses the origin since dotting with a fixed member of $A$ gives at least $1/2$. Also $x\cdot v\ge |v|^2$ by differentiating squared norm along a segment. Write $v$ as a convex combination of members of $A$. Every term of positive weight lies in the supporting plane of equality. At most three points in this plane suffice, by removing affine dependences. If their weights are $\lambda_i$, then
\[
 |v|^2 \ge \tfrac12(1+\textstyle\sum_i\lambda_i^2)\ge 2/3.
\]
Use $c_A=v/|v|$ as representative. The whole set lies in the cap $c_A\cdot x\ge\sqrt{2/3}$.

Any spherical triangle with vertices $c_A,x,y$, $x,y\in A$, bounded by short geodesics, has area **less than $\pi/15$**. To see this, project stereographically from $-c_A$ with $c_A$ sent to the complex origin. The images $u,v'$ of $x,y$ have moduli at most $\tan(\frac12\arccos\sqrt{2/3})$. Its area is $2|\arg(1+\overline u v')|$. This follows also from the [standard solid-angle formula](https://web.cels.anl.gov/projects/sigma/docs/moab-develop/IntxUtils_8cpp_source.html) of van Oosterom and Strackee. For a direct derivation the area form in the chart has primitive $2\,\mathrm{Im}(\bar z\,dz)/(1+|z|^2)$. The two radial edges give zero. The rotation $z\mapsto (z-u)/(1+\bar u z)$ makes the remaining edge radial and subtracts $2\,d\arg(1+\bar u z)$ from this primitive, by differentiation. All three sides stay in the cap. The disk of possible values of $1+\bar u v'$ has center 1 and radius at most
\[
 \frac{1-\sqrt{2/3}}{1+\sqrt{2/3}} < \sin(\pi/30).
\]
The tangent from 0 to this disk proves the asserted strict bound. The numerical comparison is checked by rational inequalities in [sphere_check.py](sphere_check.py).

Let $G$ have the cover members as vertices. Join $A,B$ when $A\cap B$ contains **at least two distinct points**. If $B$ is a neighbor of $A$, its label is different from the label of every other set meeting $A$, including one meeting $A$ in just a point. Indeed take two distinct $x,y\in A\cap B$. In the convex case the normalized midpoint belongs to $A\cap B$ and has dot product at least $1/|x+y|>1/2$ with every point of $A$. Thus another set meeting $A$ cannot share the label of $B$. For diameter strictly below one, any point of the intersection works. For strict separation use the weak bound instead. Meeting sets themselves always have distinct labels.

## 2. A finite cycle with nonzero degree

Assume at most six labels. Use as possible faces simple chordless cycles in $G$ of length at least three with a point common to all the corresponding sets. Mark the face with one such point $p_F$. The same boundary with different marks can be treated as distinct faces. The graph and any finite selection of these faces form a two-dimensional cell complex. Map vertices to $c_A$. For each edge $e=AB$ choose $r_e\in A\cap B$ and map the edge along the broken geodesic $c_A,r_e,c_B$. Map a face by joining $p_F$ to its boundary paths. More explicitly, on each resulting triangle use normalized barycentric combinations. Each triangle lies in the cap at the respective representative, so normalization is defined. We use homology over $\mathbb F_2$.

We justify that a finite selection has a 2-cycle mapping to the nonzero class of $H_2(S^2;\mathbb F_2)$. The following construction handles isolated contacts, so no regularity or general position of a tiling is needed.

* There are finitely many points which occur as an entire pairwise intersection. Excise small disjoint open disks around these points. Use radii less than $1/100$ in chord distance, small enough that every set meeting a closed disk contains its center. Finiteness and closedness give that choice.
* Triangulate the compact surface with these holes very finely, including each boundary as a polygonal cycle in the triangulation. The triangles can be curvilinear. Label each vertex by a set containing it. Any distinct labels of a triangle have a common point, and each two distinct labels form an edge of $G$. Indeed, otherwise a sequence of finer and finer violating triangles, after passing to fixed labels and a limit point on the compact surface, would have that point in the intersection. A singleton contact cannot be on this surface. Take the mesh also below $1/100$.
* Map a triangle with three distinct labels to its marked triangular face. For one or two labels use the simplicial collapse to the vertex or edge followed by the stated map. Edge maps agree. All image vertices of the subdivisions have positive dot product with every point of the original small triangle. Each image vertex is either a representative or a contact in a set assigned to one of the triangle's vertices. The representative and contact estimates in Section 1 and the mesh bound give this positivity.
* Around a hole the closed boundary walk lies in the graph on the members containing its center $p$. Delete constant steps and backtracks, split walks at repeated vertices and split simple cycles along chords until only chordless cycles remain. Use $p$ as the mark for each such face. This fills the walk by a disk in the complex, with collapsed parts mapping into the graph. Explicitly, a split at a repeated vertex pinches the disk to two disks at that vertex, a split along a chord divides it into two disks with that common edge, and a backtrack is filled in its edge. Every resulting image in the sphere is in the cap $p\cdot x\ge1/2$ since the representatives and every contact involved are there, and normalized convex combinations preserve the inequality.

The resulting map of the sphere to itself, through this finite complex, is homotopic to the identity by normalized straight-line interpolation. Its value has positive dot product with the source point everywhere. Thus its mod-two degree is one. Equivalently, the faces used an odd number of times form the desired cycle. This uses only the fundamental class of a triangulated sphere, cancellation of shared edges modulo two, and homotopy invariance of degree.

Choose an inclusion-minimal subset of the faces forming a cycle with nonzero image. Restrict to its vertices and edges. Let the counts be $v,e,f$. The edge graph is connected, since otherwise some component has nonzero image. The boundary vectors of the faces have rank $f-1$. Any additional dependence would give a nonempty proper subcycle, and either it or its complement would have nonzero image. All boundaries lie in the graph cycle space of dimension $e-v+1$, so
\[
 v-e+f\le 2.
\]
Every used edge has an even number of incident faces, at least two. Every used vertex has degree between two and five by the neighbor-label property. No manifold assumption about this smaller cycle is needed.

## 3. Count triangular areas

For each used edge take $r_e$ to be the mark of one of its incident faces. This change is allowed. Move each old mark continuously along the short geodesic to the new one. The path lies in the caps about both representatives, whether or not it stays in the original sets. All triangles stay well defined throughout, giving a homotopy of the map on the complex.

At vertex $A$ write $d$ for its degree and $t$ for the number of incident faces. Define
\[
 \kappa_A=1-d/2+\sum_{F\ni A}1/|F|.
\]
Then $\sum_A\kappa_A=v-e+f$. A face at $A$ has length at most $8-d$. Besides $A$ and its two neighbors on the face, all remaining vertices share the face point and have different labels from one another. They cannot use any of the $d$ neighbor labels by Section 1 and chordlessness. This leaves at most $5-d$ further labels.

There are $2t$ triangles at $A$, each of the form $(c_A,r_e,p_F)$. At least one per edge is degenerate by the choice of $r_e$. Also $t\ge d$ by counting edge incidences. We claim the number $w_A$ of nondegenerate triangles is at most $30\kappa_A$.

* For $d=2,3,5$, the inequality $2t-d\le30(1-d/2+t/(8-d))$ holds at $t=d$ and its right side grows faster thereafter. It also holds for $d=4,t\ge5$.
* For $d=t=4$ every edge at $A$ has exactly two incident faces, of length three or four. If $s$ faces are triangles then $\kappa_A=s/12$. For $s\ge2$ the bound $w_A\le4$ suffices.
* For $s=0$ or $1$, consider an edge $AB$ shared by two quadrilaterals. Their vertices opposite $A$ must both have the only remaining label outside $A$ and its four neighbors. Both are neighbors of $B$, hence they are the **same vertex** $X$. Since the quadrilaterals are chordless, $A\cap X$ has at most one point. Both marks lie in this intersection and therefore coincide. The two triangles for this edge at $A$ are degenerate. There are at most $2s$ edges at $A$ incident to a triangle, so $w_A\le 2s\le30\kappa_A$.

Consequently $\sum_A w_A\le60$. The union of the image triangles must cover $S^2$ since missing even one point makes the image homology class zero. Degenerate triangles have zero area, and each of the at most 60 others has area strictly less than $\pi/15$. Their total is less than $4\pi$, a contradiction.

## Scope check

The graph-degree argument relies on the distinct labels of separated neighbors. Simply subdividing the components of a general coloring into convex pieces destroys that guarantee. Shrinking closed pieces to make diameters strict may destroy coverage. Neither operation extends the theorem to general measurable colorings. This is a geometric obstruction to a family of primal constructions. It does not activate the unrestricted comparison theorem for ten colors in space.
