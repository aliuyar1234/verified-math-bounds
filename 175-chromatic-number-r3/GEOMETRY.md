# Geometric checks for the scout

## A. A local obstruction for shifted hexagonal layers

Take a triangular lattice $\Lambda$ of nearest-neighbor distance one with basis $(1,0),(1/2,\sqrt3/2)$. Its closed Voronoi hexagon $H$ has inequalities
$$
 |2x+y|,\ |x+2y|,\ |x-y|\le1
$$
in lattice coordinates. Tile each slab of height $h>0$ with translates of $H$ times the slab, shifted by an arbitrary horizontal offset that may change at every layer. Give each prism interior a single color. Put $D^2=4/3+h^2$, the squared prism diameter.

**Claim.** At least 15 colors are necessary to exclude any distance $s$ with
$$
 D^2\le s^2 < D^2+3\min(1,h^2).
$$
Smaller positive distances occur inside one prism. This includes the natural scale $s=D$ and an interval beyond it. This claim makes no assumption of periodic colors or periodic shifts.

Fix a central prism. Choose its six horizontal neighbors. In the layer above, a center at horizontal displacement $v$ gives a contact exactly when $v\in2H$, with contact point $v/2$ on the central top face. For each of the four parity classes of the translated lattice modulo $2\Lambda$, choose a representative in $2H$. Such a choice exists because $2H$ tiles by $2\Lambda$. Repeat on the bottom face.

Choose a nonvertex midpoint whenever possible. The vertices of $H$ split into two triples modulo $\Lambda$, represented by $\pm(1/3,1/3)$ in lattice coordinates. Doubling these still gives two distinct residues modulo $\Lambda$. Thus at most one class per face is forced to use a vertex. In such a class there are three choices, so choose the top and bottom points to avoid antipodes. The six side contacts may be chosen at mid-height. Any pair of chosen contact points is now strictly closer than $D$, because equality would require opposite heights and diametrically opposite hexagon vertices. The central prism also has distance zero to every chosen neighbor.

For the other direction, two prisms in different layers have points separated vertically by at least $2h$ in their closures. Choose opposite horizontal vertices and the better of the two signs to obtain squared distance at least $4/3+4h^2$. Two in the same layer have horizontal displacement of norm at least one. Opposite vertices of $H$ contribute squared distance $4/3$ and cross term at least two by the inradius $1/2$. Taking opposite heights gives squared distance at least $D^2+3$. Both estimates are strictly greater than $s^2$ in the stated interval. Approximate the lower and upper witnesses by interior points. Continuity on the product of the two convex interiors now gives distance exactly $s$. All 15 prism interiors must have distinct colors. No tie-breaking rule can help.

The separate [layer check](layers.py) samples all $60^2$ shifts with denominator 60 modulo the lattice. The search box suffices since $v\in2H$ implies $|v_x|,|v_y|\le4/3$ in lattice coordinates. The proof covers all real offsets.

## C. Exact 47-vertex graph

This is a reconstruction of the [de Grey–Haugstrup 47-vertex construction](https://mathworld.wolfram.com/deGrey-HaugstrupGraphs.html), using the [attachment pattern and scaffold](https://math.stackexchange.com/questions/4509123/chromatic-6-spindle-in-3d-space). The decimal approximations in the latter source are unnecessary. The coordinate formulas below specify an algebraic realization. Edges need unit length, and the graph need not be induced.

The eleven scaffold vertices are the integer triples in [graph_check.py](graph_check.py) divided by $\sqrt{162}$. Use all scaffold pairs whose unscaled squared distance is 162. For each of the four ordered triples of anchors $(A,B,C)$ listed there, attach nine vertices in an orthonormal chart centered at $C$. The first five are
$$
 (5/3,0,0),\quad(4/3,\sqrt{23}/6,\pm1/2),\quad(1/3,\sqrt{23}/6,\pm1/2).
$$
The last four are $(5/6,\sqrt{23}/24-3t\sqrt2/16,s(1/8+t\sqrt{46}/16))$, $s,t\in\{-1,1\}$. All inner edges are found by exact multiplication in $\mathbb Q(\sqrt2,\sqrt{23})$. The last six points have norm one and join $C$.

For the other three edges write $a=|A-C|^2$, $b=|B-C|^2$, $c=(A-C)\cdot(B-C)$. In the local chart take $A'=(a_x,a_y,0)$ and $B'=(b_x,b_y,b_z)$. Set $(u,v)=(4/3,\sqrt{23}/6)$, $e=u^2+v^2=29/12$, $h=(a+5/3)/2$. The formula
$$
 (a_x,a_y)=\big(h(u,v)+\sqrt{ea-h^2}(-v,u)\big)/e
$$
gives norm squared $a$ and dot product $h$ with both of the second and third vertices. These have squared norm $8/3$, so their distances to $A'$ are one. Set $b_x=3(b+16/9)/10$, $b_y=(c-a_x b_x)/a_y$, $b_z=\sqrt{b-b_x^2-b_y^2}$. Then $B'$ has unit distance to vertex one, squared norm $b$, and dot product $c$ with $A'$. These are algebraic identities. The matching Gram matrices determine a unique orientation-preserving isometry taking the local anchors to the global anchors. The code applies the inverse two-by-two Gram matrix in their span and maps their cross product to the global cross product. Rational enclosing intervals prove all radicals and denominators admissible and separate every pair of vertices. They are never used to infer equality of edge lengths.

Each nine-vertex piece has no four-coloring, by exhaustive search. If its three anchors all received one common color, every vertex in the piece would lose that color. A five-coloring would thus have to avoid all four monochromatic anchor triples. Exhausting scaffold colorings with those constraints fails. A six-coloring of the entire graph succeeds. The search tries every used label and one fresh label, which is complete by permuting unused labels. Vertex selection uses saturation and degree. The only other pruning is a vertex with no available label or an already monochromatic forbidden triple.

## B2 and C. Larger search family

Let $\phi=(1+\sqrt5)/2$. For the retained sample each vertex has three coordinates $(x+y\phi)/\sqrt8$ with integer pairs. Let $H$ consist of numerator triples of squared norm 8. The sum of that norm and its algebraic conjugate is 16. Each coordinate contributes $2x^2+2xy+3y^2\ge x^2+2y^2$, making the verifier's box exhaustive. Generate $H\cup(H+H)$ and restrict the trace of the squared numerator norm to at most 16, 18 or 20. Equality of integer tuples detects coincidences, and the difference lies in $H$ exactly on unit edges. [The data](golden_colors.json) give labels in lexicographic tuple order. All edge counts and conflicts are recomputed. Positive conflict counts describe particular search outputs and imply no lower bound.

**Stage 2.** The trace-20 instance has 583 vertices and 5,478 edges. [A six-color assignment](golden_six.json) in the same vertex order gives zero conflicts in the [exact graph check](graph_check.py). This decides six-colorability and gives no claim about the minimum. The earlier attempts are retained for comparison.

## B1. A check on the lower end of the density interval

Take an FCC lattice of nearest distance $s=1+a$ with $a=183/200$. Its cell volume is $s^3/\sqrt2$ by scaling the even-sum integer lattice. At each center keep the open ball of radius $1/2$ cut by the twelve open half-spaces $x\cdot u<a/2$ in the unit directions toward nearest neighbors (in local coordinates). Distances inside one piece are strictly below one. Between nearest pieces the projection on their line of centers is strictly larger than $s-a=1$. Other centers are at least $s\sqrt2>2$ apart. The removed caps have disjoint interiors since the twelve directions are at least $60^\circ$ apart and $a>\sqrt3/2$.

Integrating disk areas for a spherical cap gives the exact density
$$
 \frac{\pi\sqrt2}{6(1+a)^3}\left(1-3(1-a)^2(2+a)\right)>0.098778 .
$$
For the last inequality use $\pi>3.1415926$ and $\sqrt2>1.4142135$ and rational arithmetic. The former follows from the alternating series for $16\arctan(1/5)-4\arctan(1/239)$, the latter by squaring. This recovers the published scale and makes no optimality claim.
