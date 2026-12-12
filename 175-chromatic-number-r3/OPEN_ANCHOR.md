# An alternative proof of the great-circle obstruction

Here is a second proof of exactly the part of [the three-label argument](ANCHOR_PROOF.md) used for [the octahedron](OCTA_PROOF.md). It works with **open classes whose union is dense** and exact independence of each open class. It does not require full arclength coverage on any of the circles. One can pass from a measurable almost-everywhere coloring to these hypotheses by minimizing the closed supports as in [the regularization proof](REGULARIZATION.md). Start with the given essential supports as allowed sets. The smaller supports remain inside the given ones.

Use disjoint open classes $O_i$ with dense union, closed supports $S_i=\overline{O_i}$, and the unit-neighbor circles $C_x$. One may take $O_i=\operatorname{int}S_i$. A chord from $O_i$ into $S_i$ would persist at a nearby point of $O_i$, so is impossible. A connected subset of $S_i$ cannot strictly straddle $C_x$ for $x\in S_i$, and has chord diameter at most one. Let $B$ be the three designated labels, numbered cyclically. The remaining labels are called special. Put
\[
 U=S^2\setminus\bigcup_{i\text{ special}} S_i,\qquad
 V=\{y\in U:C_y\cap U\ne\varnothing\}.
\]
An open set on which only the three $B$ classes have support lies in $U$. A colored point in this proof means a point of one of the open classes.

We show that the long-arc comparison rectangles of Section 5 of the three-label argument have a compact connected left-to-right crossing **inside the union of the special supports**. If the crossing involves two or more labels and there is only one possible meeting point $c$ of distinct special supports, its parts in the separate special supports are connected sets through $c$. These statements give the same contact counts and the same endpoint conclusions used in the octahedral argument.

## 1. Local integer representatives

We recall two elementary facts used below.

* Write $K$ for the poles $x$ such that a nondegenerate open arc of $C_x$ misses the open colors. This is a countable union of compact totally disconnected sets by [Section 3 of the regularization proof](REGULARIZATION.md). It contains no nontrivial continuum. Indeed a nonempty relatively open subset of a nontrivial continuum contains a nontrivial continuum, by taking a sufficiently small closed neighborhood of a point and the component of the point in it. The component must hit the neighborhood boundary, by separation with clopen subsets of the compact neighborhood. Apply Baire category. The same assertion holds on adjoining finitely many compact totally disconnected sets to $K$.
* A relatively closed set with no nontrivial continuum does not disconnect any connected open surface region. Locally this follows by identifying a coordinate disk with the plane and adjoining the point at infinity to the relatively closed set. The compactification is totally disconnected since the finite points have arbitrarily small compact clopen neighborhoods. Alexander duality gives connected complement, as explained in [the extremal note](EXTREMAL.md). Patch by connectedness using overlapping disks. In particular if finitely many relatively closed sets cover a connected open region and the union of their pairwise intersections contains no nontrivial continuum, only one of them can have interior. This follows by removing the intersections, then using density.

For any $y\in V$ there is a small disk $O$ about $y$ with closure in $U$ on which the intersection of **some pair** of $B$ supports, even on the closure, is totally disconnected. Otherwise every pair $i,j$ has nontrivial continua in its intersection arbitrarily near $y$. For $v\in C_y\cap U$ the remaining label $k$ must then be incident at $v$. If it were absent, a small neighborhood of $v$ would have just $i,j$. Every point of $S_i\cap S_j$ sufficiently near $y$ would be in $K$, since its unit circle cuts this neighborhood and cannot have either open color there. This rules out the continua. Applying the assertion to all pairs puts $C_y\cap U$ in all three supports. But every point of this arc set would then itself be in $K$ since its circle cuts $U$ near $y$. This is impossible.

In each such small round disk use three consecutive integers $F$ representing the three residues, with the indicated pair at the extremes. This gives a function on its colored points. On any connected overlap of two disks the functions differ by a fixed multiple of three. Indeed a change of that difference requires a change by two in at least one chart. The closures of two different values of the difference can meet only on the union of the two indicated pair intersections, by passing to fixed labels on subsequences. Apply the second fact above to those closures. All nonempty values occur on open subsets.

## 2. Comparing two lifted values

Take a colored $B$ point $x$ anywhere on the sphere such that $C_x$ meets a disk $O$ above. The arc $C_x\cap O$ is connected by the linear inequality defining the round disk. There is a well-defined integer
\[
 g_O(x)=F(i)-\sigma(x,i)
\]
where $i$ is **any** label whose support meets this arc and $\sigma(x,i)\in\{1,2\}$ represents the residue of $i$ minus the label at $x$. Indeed the label of $x$ cannot occur on the arc even in support. If the two remaining representatives are consecutive they give identical integers. If they are extremes, the whole arc has a connected open neighborhood in $O$ missing the support of the middle label, by taking the component of that open complement containing the arc. On this neighborhood only one of the extremes occurs in support, by nonseparation and density of each open class in its support.

Each anchor in $O$ therefore uses an integer in $\{g_O(x)+1,g_O(x)+2\}$. In particular, if two different constant values of $g_O$ on colored $B$ points approach a point $w$ with $C_w\cap O\ne\varnothing$, and they differ by at least two, then $w\in K$. For every point of the limiting arc is a limit of points on each sequence of arcs, and is thus incident to labels in two disjoint sets of representatives. None of the limiting arc lies in an open class. This proves the assertion. It also shows the local constancy of $g_O$ at a colored point of any one $B$ class, since its values there are congruent modulo three and there are only finitely many possibilities in the chart. More explicitly, on two sequences from a single open $B$ class the only possible distinct values differ by three and would require different extreme labels. At a colored limit point the arc on its unit circle has either consecutive labels, or a connected open neighborhood in which a single extreme occurs, as just proved. A fixed subarc in that neighborhood precludes those two sequences.

The same definition works on a connected overlap of anchor charts with matched representatives. Use a point of the common arc, whose incident labels on the overlap have matching integer representatives by density. The difference of two anchor values, or of an anchor value and the representative at $x$ in a base chart, is a multiple of three. In any open patch where the two charts apply, the closures of two different values of this difference on colored $B$ points can meet only in $K$ or in the exceptional pair intersection of the base chart. Indeed pass to subsequences with fixed individual values. One of them must differ by at least two. Thus on a connected open patch in $U$ the difference is constant at all colored points, by the nonseparation argument again. Where special labels are also allowed the statement about the **meeting of closures** still applies.

## 3. Equator and tangency

Let $J$ be a connected open arc of length greater than $\pi$ in a great circle and contained in $U$. Then $J\subset V$. Use equatorial longitude on this arc, latitude $b$, and put $a=\pi/3$. For the full circle one can delete one point. Along $J$ patch the integer representatives of Section 1 by adding multiples of three on overlaps. This is possible on an interval, using a locally finite chain of disks and choosing the shifts successively. On any compact subinterval it suffices to do this in a narrow neighborhood, without identifying longitudes a full turn apart.

At colored $B$ points of longitude $s$ and $|b|<a$ with both equatorial neighbors in the lifted interval, put
\[
 N=g_+-g_-,\qquad \cos\beta(b)=1/(2\cos b),\qquad
 g_\pm=g_{\text{chart at }s\pm\beta(b)}.
\]
Use the domain where the entire intervening longitude segment lies in the interval. These are local definitions with equality on overlaps, since the base circle meets the common anchor charts near its equatorial neighbors. They have the following properties.

* Near an equatorial point admitting both steps along $J$, $N$ is a nonzero odd multiple of three on colored points. Indeed $g_+-F$ is constant locally, hence constant along the interval admitting a forward step, with a value $c_+$ divisible by three. Likewise $g_--F$ gives $c_-$. On a colored chord close to a forward equatorial chord the two formulas give $c_++c_-=-3$, since the two opposite residues sum to three. Such chords exist since each endpoint projection of a chord neighborhood is open. The preimages of the dense open colors are dense open, and both endpoints stay in $U$. Thus $c_+-c_-$ is an odd multiple of three.
* Near latitude $a$ on the interior side, at each fixed longitude in $J$, $N=0$ on colored $B$ points since both neighbors are in the same chart. The same holds at $-a$. Compact longitude subintervals give uniform neighborhoods.
* Inside the comparison domain, the two closed sets obtained by closing the colored $B$ points with $N=0$ and with $N\ne0$, respectively, meet only in $K$. Locally this follows from Section 2 by passing to fixed values in the chosen charts.

## 4. The crossing

Use a compact interval $[l,r]$ contained in $J$ of length greater than $\pi$. Choose $b_0<a$ sufficiently near $a$ for the preceding tangency conclusion uniformly on that interval. Consider the closed rectangle in curved coordinates
\[
 0\le b\le b_0,\qquad l+\beta(b)\le s\le r-\beta(b).
\]
In a neighborhood of the rectangle let $T_0,T_1$ be the two closed sets of Section 3, respectively the zero and nonzero alternatives. Together with the special supports they cover the rectangle. On the bottom $T_0$ is absent and on the top $T_1$ is absent. Thus
\[
 (T_0\cap T_1)\ \cup\ \bigcup_{i\text{ special}} S_i
\]
blocks every bottom-to-top path. Its intersection with the rectangle contains a compact connected left-to-right crossing, by the elementary grid and Hausdorff-limit argument of [Section 5 of the three-label proof](ANCHOR_PROOF.md). This crossing has no point outside the union of special supports. Otherwise a nonempty relatively open part of the nontrivial crossing continuum would be in $K$, contrary to Section 1.

If only one special label is used the crossing has chord diameter at most one. If there is a unique possible contact $c$ and the crossing is in no single support, it contains $c$ and each of its parts in the special supports is connected or empty. Indeed if a nonempty part did not contain $c$, it would be disjoint from the other closed parts and disconnect the crossing. For any one of the nonempty parts, collapse all the other parts to $c$ and fix it pointwise on the chosen part. This gives a continuous retraction by the closed pasting lemma. Hence that part is connected. Each part through $c$ has diameter at most one and is contained in the corresponding $D(c)$ of the octahedral proof, by strict straddling and connectedness.

All remaining comparison-rectangle calculations in Sections 5 of the three-label argument and 2–4 of the octahedral proof are geometric and apply verbatim, using the new smaller closed supports throughout. For the latter application minimize the six supports after combining the two orientations of each special class. The original opposite oriented supports are disjoint, so the new supports still split unambiguously by orientation and their points satisfy the original weak sign inequalities. The five-label exclusion ensures that each of the six classes still has positive area. A connected part of a new special support therefore stays in one orientation. This gives the entire contact argument a second route, independent of the estimates on pairs of small separation used in the first route.
