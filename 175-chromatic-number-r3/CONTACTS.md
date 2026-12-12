# Complementary triples and circular edges

Consider a six-color list of disjoint independent open sets with dense union on the unit sphere, and the closed supports $S_i$ of [the extremal argument](EXTREMAL.md). This includes the support reduction of any hypothetical measurable cover up to area zero. Write $a=\pi/3$ and $C_p=\{y:p\cdot y=1/2\}$.

For a three-element set $A$ of labels, call $p$ a center for $A$ here if for each of its three pairs $e=\{i,j\}$ the set $S_i\cap S_j$ has a nontrivial compact connected subset $K_e$ containing $p$. We can use the entire component through $p$ for $K_e$. This definition allows additional incident labels at $p$.

**Proposition.** Suppose $p,q$ are centers for complementary triples $A,B$, with
\[
 0<d(p,q)<2a .
\]
Then each of the two intersections $y,y'$ of $C_p,C_q$ belongs to at least two supports of each triple. For each of $y,y'$ at least one of the three pair components through $p$ lies **entirely** in its circle of unit neighbors, as does a pair component through $q$. The two required components at a given center use different pairs.

In particular, for a given $p$ there are **at most three** such $q$, or at most one if fewer than three pair components at $p$ lie in unit-neighbor circles. Each of these $q$ is isolated among the centers for $B$, and likewise for $p$ among the centers for $A$. If $p$ has at most one such circular pair component, there can be no such $q$ at all. The statement concerns actual components. It does not use a limiting tangent in place of exact membership in a circle.

## 1. Two ways to exclude three labels

Fix a center $p$ and a point $y\in C_p$. We use the strict straddling rule. If $p,x$ are in the connected set $K_e$, and
\[
 (z\cdot p-1/2)(z\cdot x-1/2)<0,
\]
an entire neighborhood of $z$ misses both closed supports of $e$. In fact if a point of either open color were that close to $z$, its circle would intersect $K_e$, a contradiction.

Mark each edge $e$ with every strict sign of $x\cdot y-1/2$ attained on $K_e$. If two edges have the same mark, there is a neighborhood of $y$ whose whole open side of $C_p$ opposite that sign is free of the three closed supports of $A$. Indeed fix the two witnessing $x$'s. Their inequalities remain strict on a small neighborhood and two distinct pairs cover all three labels. In particular this happens whenever all three edges have a mark. An edge without marks has $K_e\subset C_y$.

There is also a weaker assertion with **no** condition on marks. On the tangent plane at $y$, let $d$ be either unit tangent direction along $C_p$. There is an arbitrarily narrow nonempty open sector of directions close to $d$ in which all sufficiently short positive rays from $y$ avoid the three supports of $A$. To see this take a point $x_e$ on every edge continuum. On a marked edge take a strict witness as above. On an unmarked edge choose $x_e$ so that $d\cdot x_e\ne0$, possible since a plane through the origin meets $C_y$ in at most two points. For a point $z$ going out in a direction close to $d$, the comparison $z\cdot x_e-1/2$ has a fixed strict sign for all small positive distances. For an unmarked edge this follows by differentiating at $y$. Two of the three resulting signs agree. Move the tangent direction slightly to the side where $z\cdot p-1/2$ has the opposite strict sign. Take a small open sector with closure on this side, still preserving the other signs. Straddling now excludes all three labels, uniformly on sufficiently short rays.

## 2. At a transverse intersection

The distance hypothesis makes the intersections of the circles transverse. One can see this by taking the sum and difference axes for $p,q$. The two common neighbors have prescribed equal projections on the sum axis and opposite nonzero components normal to the plane of $p,q$. Tangency occurs at distance $2a$.

At $y$, if two edges at $p$ share a mark, their half-neighborhood of Section 1 misses $A$. Of the two tangent directions of $C_q$ one points strictly into this half-neighborhood. The sector assertion applied at $q$ in that direction gives an open set missing $B$ as well, a contradiction to coverage. Thus **neither** center has a repeated strict mark. Each needs an unmarked edge. This applies at $y'$ too. An edge component cannot be unmarked at both since $C_y\cap C_{y'}$ consists of just $p,q$ and the component is nontrivial.

Using the two tangent directions of $C_q$ separately gives two sectors of $A$ on strictly opposite sides of $C_p$, arbitrarily close to $y$. There must be at least two labels of $A$ incident at $y$. Otherwise both sectors, shortened if necessary, would lie in the same closed support containing $p,y$. Their union with the tip would strictly straddle $C_p$ in that support. This is impossible. The argument for $B$ and at $y'$ is identical. If exactly one edge is unmarked at $p$ for $y$, the other two have opposite strict marks. Their shared label is then absent from both open sides of $C_p$ near $y$, and hence also absent in closed support there by density of its own open set in that support. Thus at such an intersection the two incident $A$ labels are exactly the unmarked pair.

## 3. Counting and isolation

A nontrivial component lies in at most one unit-neighbor circle, since distinct such circles have at most two common points. For $p$ this gives a list of at most three possible $y$'s. Each $q$ requires two distinct members of the list and is determined by that pair, because $p$ is already one of their common neighbors. This proves the bounds. All points of a sufficiently small neighborhood of an admissible $q$ satisfy the same strict distance conditions to $p$, and there are only finitely many admissible centers in it. Interchange the centers for the other isolation assertion.

This gives a more restrictive alternative to a failed complementary-separation step in the [circle proof](CIRCLE_COVER.md). It still permits isolated centers where two or three of the pair components are exact circular arcs. It gives no separation for arbitrary points of threefold support lacking the continua in the hypothesis.
