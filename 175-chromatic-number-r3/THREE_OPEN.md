# Three measurable colors on an open part of the sphere

Let $U$ be open in the unit sphere. Assume it is covered almost everywhere by three measurable sets avoiding chord one, with labels $0,1,2$ taken cyclically. We prove a local way of transporting the integer change of a label along paths. Two consequences are as follows.

* An open neighborhood of two great circles making angle at least $\pi/3$ needs at least four measurable colors. A more local version below uses only an arc on one great circle and a path to tangency.
* There is a sharp criterion for an equatorial band. For $0<h\le1$, the open band $|x_3|<h$ admits three such labels if and only if
\[
 h^2\le H=\frac{\cos(2\pi/9)-1/2}{1+\cos(2\pi/9)}.
\]

The work here concerns the **single exact forbidden distance**. No regularity of boundaries of color classes is assumed. The construction below does not assert that a measurable coloring extends to a continuous one. The motivation for the first application is the two-circle argument for colorings with positive tolerance, as in [Voronov](https://arxiv.org/abs/2304.10163). We use the angular trace argument of [Pelleriti, Sections 5 and 6](https://lemmata.iol.berlin/three-space-nine).

## 1. Local alternative

Disjointify and take Borel independent subsets of full relative measure. Write $C_p=\{y:p\cdot y=1/2\}$ and $V=\{p\in U:C_p\cap U\ne\varnothing\}$, an open set. A label is present in essential support at a point if it has positive measure in each neighborhood. For every $p\in V$ at least one of the following holds.

1. Some pair $i,j$ has, in a fixed neighborhood of $p$, measure $o(r^3)$ of ordered pairs in colors $i,j$ at chord distance less than $r$.
2. There is a label $c$ absent in essential support at **every** $y\in U\cap C_p$.

Indeed suppose all three pairs are persistent, meaning that the first case fails. Partition the rest of the sphere into finitely many additional independent Borel classes by small caps. At $p$, for each pair take a limiting angular trace avoiding both its labels by [Pelleriti, Corollary 1](https://lemmata.iol.berlin/three-space-nine). In brief, the unit-circle average of a fixed indicator has integrated squared difference $o(r^3)$ on pairs at distance below $r$. On a pair $i,j$, the average of $j$ vanishes at the $j$ endpoint. Persistence gives $i$ centers tending to $p$ with the $j$ average tending to zero. Use weak subsequences of the restrictions on the corresponding circles, with parametrizations converging to the same frame at $p$.

For almost every $u\in U\cap C_p$, each of the three traces is supported on the original labels and has mass one, by openness. Their union has at least two labels, since it escapes each pair. A positive trace label at $u$ is absent at arclength-almost every point of $C_u$. This is the trace exclusion in the proof of [Pelleriti, Theorem 14](https://lemmata.iol.berlin/three-space-nine), which works for any finite palette. One disintegrates the incident chord by the other endpoint's height and longitude offset. The fixed indicator on the other endpoint converges strongly under the varying frames, allowing the weak limit on the first endpoint. The original classes cover a.e. on $C_u\cap U$ for almost every such $u$, because the two angular parameters give a surface density. Explicitly, as $u$ ranges uniformly on $C_p$ and $z$ uniformly on $C_u$, the height $p\cdot z$ has law $1/4+(3/4)\cos t$ with $t$ uniform, and the law is rotation invariant around $p$. As $C_u\cap U$ contains an arc around $p$, almost all of that intersection has one label. There is a fixed such label $c$ for a positive-length set of $u$.

For **each** $y\in U\cap C_p$, choose such a $u$ for which $C_y,C_u$ cross transversely at $p$. Only two choices are excluded. For $z$ near $y$, the nearby intersection $w(z)\in C_z\cap C_u$ is in $U$ and varies as a submersion onto an arc of $C_u$. Indeed in the equation $z\cdot w=1/2$ the derivative with respect to the arc coordinate is nonzero and the tangential derivative with respect to $z$ is nonzero as well. Hence $w(z)$ has color $c$ for almost every such $z$, excluding $c$ near $y$. This proves the alternative.

## 2. Finite path transport

Orient each chord $ab$ and write $\sigma(a,b)\in\{1,2\}$ for the positive residue of the label of $b$ minus that of $a$ modulo 3. At actual endpoints below the labels are read after a **single common generic rotation**, as small as necessary. This makes all finitely many endpoints and auxiliary anchors density points of their assigned classes.

For any finite collection of paths in $V$, with any finite collection of specified concatenations, reversals, homotopies relative to endpoints in $V$ and paths of ordered unit chords in $U$, one can assign integer increments $I$ with these properties.

* The increment of a path from $a$ to $b$ is congruent to their label difference modulo 3. It adds under concatenation, negates under reversal, is zero on constants and is unchanged by the specified homotopies.
* If $(a(t),b(t))$, $0\le t\le1$, is a path of unit chords, then
\[
 I(b)-I(a)=\sigma(a(1),b(1))-\sigma(a(0),b(0)).
 \tag{1}
\]
Here paths on either coordinate can also be substituted by those homotopic to them with the same endpoints.

The finiteness is important. We give details of the construction.

A basic move changes $x$ to $x'$ along an arc of $C_y\cap U$ while keeping the anchor $y\in U$ fixed. Assign it increment
\[
 \sigma(y,x')-\sigma(y,x).
 \tag{2}
\]
It is the signed unit step between the two available labels, or zero. On a path of ordered chords in which the moves alternate, (1) follows by telescoping, using $\sigma(x,y)=3-\sigma(y,x)$.

We can approximate arbitrary paths of chords by finitely many such moves with endpoints preserved and to any prescribed uniform accuracy. Ordered chords form a copy of $SO(3)$ by using a fixed reference pair $(x_0,y_0)$ of independent unit vectors. In group coordinates the allowed moves are right multiplications by rotations about $x_0,y_0$. To see local reachability with small excursions, let $X,Y$ denote these axis rotations with the angle as argument. For a fixed sufficiently small nonzero $d$, the map
\[
 (s,t,u)\longmapsto X(s)Y(t)X(d)Y(u)X(-d)
\]
has invertible derivative at zero, since the axes $x_0,y_0,X(d)y_0$ are independent. First make $d$ small, then use a small parameter neighborhood by the inverse function theorem. Subdivide a path so that successive relative displacements are in the resulting identity neighborhood. All intermediate moves can be kept close to the given path by continuity. The same procedure approximates ordinary paths in $V$ by projected moves. Near each point choose a local smooth section of the first-endpoint projection into ordered chords in $U$, for instance by a small rotation of one chosen chord. Subdivide into such neighborhoods. Changes of auxiliary anchor at subdivision points entail no motion or increment of the first endpoint.

Here is the local zero-sum property that permits choices of different approximations. All auxiliary anchors can be confined to a fixed compact subset $B$ of $U$. For any compact portion of $V$ under consideration, each $p$ there has a neighborhood $O_p$ such that a closed sequence of projected moves lying in $O_p$ has total increment zero, simultaneously for any finite list of such sequences, for suitable common rotations.

* In case 2 of Section 1 take $O_p$ so small that every anchor in $B$ of any point of $O_p$ misses $c$ in essential support, even after any sufficiently small rotation. This follows by compactness, since the possible limiting anchors are in $C_p\cap B$. Every move in the rotated list therefore uses an edge of the label triangle containing $c$, or has zero increment. These two edges form a path, so (2) sums to zero.
* In case 1 take $O_p$ relatively compact in the neighborhood of that case and in $U$. Use the common small-rotation fractions $f_i^r$ of the three classes, thresholded at a fixed $\alpha\in(0,1/3)$ and normalized as in [the five-color argument, Section 1](FIVE_PROOF.md). For sufficiently small $r$ these fractions before thresholding sum to one on the compact regions used. Simultaneous threshold occurrence of the exceptional pair in a slightly larger region is covered by disks of arbitrarily small total radii as $r\to0$, by the disjoint-ball argument there. For a finite list of cases choose one sequence $r_n\to0$ with summable total radii. For almost every sufficiently small common rotation, every one of the finitely many arcs avoids these disks for all large $n$. Indeed the measure of rotations making a fixed rectifiable arc hit a disk of radius $s$ is $O(s)$, by the area of its $s$-neighborhood. Summability suffices. Thus the threshold map along the loop lies in the label triangle with one edge deleted. At each endpoint of a move the map is eventually its pure label. Along the move the label of the rotated anchor is absent from the threshold map, because its fraction at the anchor tends to one and its fractions at the two ends of any unit chord sum to at most one by common rotation. Consequently its signed increment along the edge equals (2). The whole loop has sum zero since it maps into a path. All statements hold for almost every sufficiently small rotation of the finite list, with $n$ sufficiently large depending on that rotation.

We explain precisely how to use this local property. Take a compact neighborhood in $V$ of the given path and homotopy images. Cover it by finitely many smaller section neighborhoods whose closures have sections with image in the ordered chords in $U$. Use a compact $B\subset U$ containing a small neighborhood of all corresponding second endpoints, of both projections of the prescribed chord paths and of the relevant first endpoints. Thus the small-move constructions use only anchors in $B$. Take a finite cover by the $O_p$ and a Lebesgue number. Subdivide each specified path, and triangulate every homotopy rectangle so finely that every cell image has diameter much smaller than the Lebesgue number. Use a common refinement on identified path boundaries, also marking all concatenation points. Replace each edge by projected moves close to its image with endpoints fixed, reversing the same replacement on reversed edges. Use the paired move construction for every specified chord path. When two replacements are needed on the same small segment, keep both. Traversing one and reversing the other is a small closed loop, so these replacements have equal increments. The boundaries of all small cells are small closed loops as well. Choose the common rotation after all these finite choices. Summing the local zero increments cancels internal edges and gives homotopy invariance. Constants, subdivision and addition follow by the same argument. This proves (1) and the assertions about $I$.


## 3. Exchanging the endpoints

Suppose a path of ordered chords from $(a,b)$ to $(b,a)$ has projected paths $\xi,\eta$ such that $\xi$ followed by $\eta$ is contractible in $V$. Then $I(\xi)+I(\eta)=0$. But (1) makes $I(\eta)-I(\xi)=3-2\sigma(a,b)$ odd. This contradiction rules out the coloring. The same proof works when the projected loop is homotopic to twice a loop.

For example, suppose a whole great circle $\Gamma$ lies in $U$ and a path in $U$ runs from $x\in\Gamma$ to a point of angular distance $\pi/3$ from $\Gamma$. Stop on first attaining this distance. Let $s$ be longitude around $\Gamma$, with $s(x)=0$, and $b$ signed latitude along the path. Write $a=\pi/3$. The points at chord one on $\Gamma$ have longitudes
\[
 s\pm\arccos\big(1/(2\cos b)\big).
\]
Go out on the path and return, tracking one of these points out and the other back, starting with the plus sign. They merge at the turn. This changes the ordered chord from $(0,a)$ to $(0,-a)$ in longitudes on $\Gamma$. Now rotate both entries by $a$ on $\Gamma$. The endpoints have been exchanged. The projected loop contracts, since the out-and-back portion of the first projection retraces, and on $\Gamma$ the total change of lifted longitude is $a-2a+a=0$. All points used have a unit neighbor in $U$. This proves the claim on two great circles by following the second one. Only the portions of $\Gamma$ actually traversed are needed if the contraction stays in $V$. In particular the meridian version just uses the longitude interval $[-a,a]$ and a meridian of length $a$ from its midpoint.

## 4. Sharp equatorial band

Put $\gamma=2\pi/9$, $c=\cos\gamma$ and $H=(c-1/2)/(1+c)$. For heights $s,t$ inside the band, a unit chord must have longitude difference $\delta$ with
\[
 \cos\delta=\frac{1/2-st}{\sqrt{1-s^2}\sqrt{1-t^2}}.
\]
If $h^2\le H$, the upper bound $(1/2+h^2)/(1-h^2)$ is at most $c$ and the lower bound $1/2-h^2$ is above $\cos(2\gamma)$. Indeed $3/4<c<4/5$ by $4c^3-3c=-1/2$, strict monotonicity on $(1/2,1)$ and $c>1/2$. Thus $H<1/6$ and $\cos(2\gamma)=2c^2-1<7/25$. Divide longitude into nine half-open intervals of length $\gamma$ and repeat the three labels in order. Within one interval the difference is below $\gamma$ and between different intervals of the same label the shorter separation is at least $2\gamma$. This proves sufficiency everywhere.

Suppose $h^2>H$ and there were three measurable labels. Work in a slightly narrower band with cutoff still above $\sqrt H$ but below $1/2$, so all the following chords exist near the heights we use. At equal nonzero heights the positive step is greater than $\pi/3$. At opposite heights approaching $\sqrt H$ in absolute value the step decreases to $\gamma$, and then decreases further. By continuity choose a positive height $s$ with equal-height step $\delta_+>\pi/3$ rational in turns, and a positive height $t$ with opposite-height step $\delta_-<2\pi/9$ rational in turns. Use heights in the narrower band, where each point has a neighbor there.

In the cylinder coordinates (longitude, height), join the ends of each such positively directed chord by the path obtained by linearly interpolating height and lifting longitude with the small positive change $\delta$. For the finitely many chords used below, the quantity
\[
 I(\text{joining path})-\sigma(\text{chord})=3k
\]
is the same integer. In fact each ordered chord can be continuously moved to a fixed positive equatorial chord by scaling both heights to zero with the prescribed positive step, and then rotating. The joining paths vary continuously. Their swept rectangles give the needed homotopies of the boundary paths. Equation (1) makes the difference constant. All these relations can be imposed simultaneously by Section 2. Reversing the cyclic order of the labels if necessary makes $k\ge0$, since it negates $I$ and replaces $\sigma$ by $3-\sigma$, hence $k$ by $-1-k$.

Let $3w$ be the increment around the positively oriented equator. Take successive steps $\delta_+$ at fixed height until closing, and separately steps $\delta_-$ alternating heights $t,-t$, using an even multiple of the period in the latter case. If $N$ steps traverse $m=N\delta/(2\pi)$ turns then the total increment is $3mw$, by the elementary cylinder homotopies (use a path to the common base point and its reverse). These loops and the required homotopies are finite data. Since each increment lies between $3k+1$ and $3k+2$ one obtains
\[
 w\le (3k+2)\frac{2\pi}{3\delta_+}<6k+4,\qquad
 w\ge (3k+1)\frac{2\pi}{3\delta_-}>9k+3.
\]
No integer $w$ satisfies both. This proves necessity.

The [finite checks](transport_check.py) verify the label arithmetic and the rational comparisons isolating the algebraic threshold. They do not formalize the measure and homotopy arguments above.
