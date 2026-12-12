# Local structure forced by six dense open colors

We continue the proposed [multiplicity argument](MULTIPLICITY.md). Its proof after the initial regularization uses just disjoint open independent classes with dense union. Thus suppose that such a list exists on the unit two-sphere with six labels. A measurable covering up to area zero would imply this hypothesis by [the support reduction](REGULARIZATION.md). The open sets need not cover every individual circle. This note treats the resulting exceptional centers, including possible accumulation.

Use $O_i$ for the open color classes, $S_i=\overline{O_i}$, $P(p)=\{i:p\in S_i\}$, $C_p=\{y:p\cdot y=1/2\}$, angular distance $d$, and $a=\pi/3$. Replacing $O_i$ by $\operatorname{int}S_i$ is allowed. Indeed $C_x$ misses $S_i$ for $x\in O_i$ by the persistence of a chord into an open set. This also proves independence of the enlarged interiors. Distinct interiors cannot overlap since the original open sets would both be dense on the overlap. In particular a connected subset of $S_i$ cannot have points strictly on both sides of $C_z$ for any $z\in S_i$.

Choose a list minimizing $m=\max_p|P(p)|$ among all such lists. By the multiplicity proof $4\le m\le6$. Write $H=\{p:|P(p)|=m\}$. For a point $p$ of this set, form the graph on $P(p)$ joining $i,j$ when $p$ belongs to the closure of the union of nonsingleton components of $S_i\cap S_j$. Thus if an edge is missing there is a neighborhood of the point in which the closed intersection contains no nontrivial continuum. A label $i\in P(p)$ is active here if some open arc of $C_p$ is contained in $S_i$.

**Conclusion.** The nonempty set $H$ is compact and totally disconnected. There is a point in it satisfying all of the following.

1. For every $i\in P(p)$ the circle $C_p$ meets $S_i$.
2. Every active vertex of the graph has at least two neighbors. This holds even for any vertex having two contacts on $C_p$ at longitudes different modulo $\pi$.
3. On a dense open set of longitudes the palette of $C_p$ is locally constant, with at most three labels. Some open interval has its entire palette in $P(p)$. Any such interval of constant palette has at least two labels. The labels of that interval do not contain both ends of a graph edge when the interval has just two labels.
4. If $m=4$, every such interval without an exterior label has exactly two labels. All these pairs belong to a **single matching** on the four labels. If both disjoint pairs occur, the graph is a four-cycle. For each of the two pairs there are opposite open cones at $p$ occupied by different labels of the other pair, one on each cone.

In particular the exceptional fourfold configuration cannot involve arbitrarily many different pairs on the missing arcs. The single-pair and two-pair alternatives here are necessary conditions. Neither is asserted to be realizable.

## 1. Exceptional centers and choices of boundaries

If $|P(p)|\ge4$, the open colors can cover only a nondense part of $C_p$. Otherwise they give a dense open word in at most two colors, alternating at step $\theta=\arccos(1/3)$. This is impossible by the irrational-rotation argument in Section 2 of the support reduction. In fact even the closed supports outside $P(p)$ cannot cover $C_p$. If they did, remove the boundaries of their longitude sets and at every remaining longitude take the first available exterior label. A label chosen this way persists on an open arc of its closed support. Thus a step cannot have equal choices at its ends, since one of those arcs would strictly straddle the other point's unit circle. This is the same impossible dense open alternation. On any arc without exterior supports there are at least two incident labels everywhere, because a singleton palette would belong to an open color of $P(p)$.

Put $F=S^2\setminus\bigcup O_i$ and let $K$ be the set of centers with a nondegenerate open arc of their unit-neighbor circle contained in $F$. It contains every point with at least four incident labels. By Section 3 of the support reduction it is a countable union of totally disconnected compact sets. The closed set $H$ is therefore compact and totally disconnected. For instance, a nontrivial continuum in it would have a nonempty relatively open subset inside one of those compact sets by Baire category. Such a subset contains a nontrivial continuum, by taking a sufficiently small closed ball about one of its points and using the component meeting the boundary, as in that same Section 3.

We use the following elementary choice. Given a compact set $D$ in an open neighborhood $V$, we can choose an open set containing $D$, with closure in $V$, whose boundary misses $K$. In the uniform norm on continuous real functions consider the open conditions of being strictly negative on $D$ and strictly positive on $S^2\setminus V$. They are simultaneously possible by distance functions. For each compact totally disconnected piece of $K$, missing zero on that piece is an open dense condition. Approximate the restriction by a locally constant nonzero function using a finite clopen partition and extend the small difference without increasing its uniform bound by the Tietze extension theorem. Baire's theorem now gives the desired negative set.

## 2. Two local changes

If a label $j\in P(p)$ has $C_p\cap S_j=\varnothing$, a small disk about $p$ can be assigned entirely to $j$. For purposes of simultaneous changes choose a disk of radius $r$ with $4r<a$ and
\[
 4r < \min_{y\in S_j}|d(p,y)-a|.
\]
We may shrink any of our neighborhoods so that no labels outside $P(p)$ occur there.

Here is a different change. Suppose $i\in P(p)$ has two contacts as in item 2 and has at most one graph neighbor. Let $j$ be that neighbor, or any other label of $P(p)$ in the case of degree zero. Take a small open disk $D_p$ at $p$ whose closure has diameter less than $a$ and in which every intersection $S_i\cap S_h$ for $h\notin\{i,j\}$ is totally disconnected, also on the closure. We claim:

* Every connected open region in $D_p\setminus S_j$ which meets $S_i$ lies entirely in $O_i$.
* For some smaller neighborhood $V_p$ of $p$, if a circle $C_z$ meets $O_i\cap V_p$, then that same circle also meets $S_j$ in $D_p$.

For the first assertion the union of the indicated intersections on the closed disk is a compact totally disconnected set, by the continuum argument of Section 1. Its removal cannot disconnect a connected open region of the sphere. One proof uses Alexander duality for a compact totally disconnected set on the sphere, whose first Čech cohomology vanishes by the finite clopen partitions. To apply the statement locally, in an open disk identify the disk with the plane and add the point at infinity to the relatively closed exceptional set. This one-point compactification is still totally disconnected, since each finite point has arbitrarily small compact clopen neighborhoods away from infinity. The complement in the disk is therefore connected. A chain of overlapping open disks in any connected open region gives the same conclusion there, using the density of the complement. Off the removed set, support $S_i$ and the union of all remaining supports are disjoint closed alternatives. An open region meeting $S_i$ meets its dense interior, so only $S_i$ occurs off the exceptional set. Take closures in the region to obtain the first assertion.

If the second assertion failed there would be circles through points of $O_i$ tending to $p$, avoiding $S_j$ in $D_p$. A fixed length interval on either side of the indicated point on each circle would lie entirely in $O_i$, by the first assertion applied to the open component containing it. Take a limit to obtain a two-sided arc of $C_z$ through $p$ contained in $S_i$, for some $z\in C_p$. Two contacts at longitudes distinct modulo $\pi$ cannot both have circles tangent there to $C_z$. The transverse one is strictly straddled by the arc, a contradiction. This proves both assertions.

We may thus change the open portion of $i$ inside $V_p$ to $j$. A point there cannot have a chord into the old $O_j$. Indeed the second assertion would make the circle centered at that old point meet $S_j$. In fact it cannot have a chord to *any* old point of $S_j$, since it is in an open portion allowing the other endpoint to be moved slightly into $O_j$. This argument applies on open subregions of $V_p$.

## 3. Simultaneous changes

Assume every point of $H$ permits one of the two changes. Take a finite clopen partition of $H$ with each piece in an indicated neighborhood, and choose pairwise disjoint open regions around these compact pieces with disjoint closures still in those neighborhoods. Choose their boundaries disjoint from $K$ by Section 1. Each region inherits a single change. For the first kind it is contained in its original small disk, centered at a point of the old $S_j$.

Off the boundaries, perform the indicated changes on the open sets and retain the old sets elsewhere. Omit the finitely many boundaries for now. This produces disjoint open sets with dense union. We check independence for the same target label $j$ even in different regions.

* Two changes of the first kind cannot conflict. Both centers were in $S_j$, so their distance has gap greater than four times the larger radius from $a$. The same gap estimate at one center excludes conflicts with old $S_j$.
* An open portion changed by the second rule avoids all old $S_j$ as proved above. Two such portions cannot have a mutual chord. For a chord from a new point $z$ to the other changed portion, the second assertion at that other portion supplies a point of old $S_j$ on $C_z$, impossible.
* A chord between a point in a first region and a portion changed by the second rule would similarly give an old $S_j$ on the circle about the point in the first region. Its entire disk avoids these contacts.

Inside each region at most $m-1$ labels remain, since no other labels were present nearby and at least one has been removed. Outside their closures the old maximum was not attained. At a boundary of a change of the second kind a new support could arise only at a point of old $S_i$ outside old $S_j$. By the first assertion of Section 2 it was interior to $S_i$, so its new palette has at most two labels. At a boundary of a first change, if at least four labels occurred in the new list, the old open colors on the circle about this boundary point could use at most two labels. Indeed all the new incident labels except possibly $j$ were already incident in old support, and $j$ was free throughout that disk. The point would therefore belong to $K$, excluded by choice of boundaries. Taking the new interiors of the new closures preserves the list of closures. We have reduced the maximum, a contradiction. This proves items 1 and 2 at some common point.

## 4. The matching

For this point $p$, omit the boundaries of the six closed longitude sets on $C_p$. The remaining open set is dense. An interval with four or more incident labels would be a continuum in $K$, impossible by Section 1. This gives the first parts of item 3.

Suppose an interval has just the labels $i,j$ and both are incident at $p$. A small band over a shorter interval is covered by their two supports alone. For any $q\in S_i\cap S_j$ sufficiently close to $p$, the corresponding part of $C_q$ lies in $F$, since it can use neither open color. The set of such $q$ is contained in $K$, so has no nontrivial continuum. This rules out the edge $ij$.

When $m=4$ and three labels of $P(p)$ persist along an interval, the two opposite open cones at $p$ constructed in Section 1 of the multiplicity proof avoid all three. The remaining label is then free by connected straddling, contrary to item 1. Thus every interval without an exterior color uses exactly two active labels. Each has degree at least two among the four vertices, so it can have at most one missing neighbor. This proves the matching assertion.

If both disjoint pairs occur, the four edges between them are present by the degree bound. Take an interval of the first pair and the corresponding short opposite open cones avoiding it. In a sufficiently small disk the intersection of the other two labels is totally disconnected, since they too form a missing edge. Each cone is therefore occupied by just one of these two labels, by the nonseparation argument of Section 2. If the two cones had the same label, the tip and short opposite rays in its closed support would make it free, contradicting item 1. This proves item 4.
