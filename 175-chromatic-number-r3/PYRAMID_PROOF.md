# Excluding the pentagonal and hexagonal suspensions

We continue the [spatial link reduction](SPATIAL_LINKS.md). We use the five-label obstruction proved in the [spherical argument](FIVE_PROOF.md), and the angular trace lemmas recalled there. The [integer checker](pyramid_check.py) covers the finite sign table, angle comparisons and coloring counts. The measure and geometry arguments are written out below.

## 1. The angular coloring

Let the cycle have $n=5$ or $6$ vertices numbered modulo $n$. Faces $T_i,U_i$ consist of the base edge $e_i=\{i,i+1\}$ with the top and bottom pole respectively. Work on the unit sphere of directions at the spatial center. Use the assignment in the link reduction. It has the following classes.

* There are $7-n$ exterior labels $E_j$.
* A class $P$ consists of the pair of poles. Its two orientations are denoted by $P^+$ (top used on the inside) and $P^-$.
* The remaining classes, collectively $A$, are ordered base nonedges $(i,j)$, for inside $i$, outside $j$. Two classes with a common vertex, and also each class with itself, are forbidden to meet across a unit chord. This applies to the two orientations of $P$ as well.

Every unordered pair in this description is used on positive area. Retain the density points of the individual classes. All the indicated prohibitions then hold pointwise by common small rotation, even between different classes. Discard points outside the respective closed essential supports. Statements about coverage are up to null sets. Below, “support” means closed essential support, including for unions. Write $C_x$ for the unit-neighbor circle of $x$ on the angular sphere.

Recall the geometric constraint from the link. For each face $F$ let $D_F$ be the set of all $2w/|w|^2$ for nonzero $w$ in its continuation translated by the negative center. On the support of a class using an inside vertex of $F$, $u\cdot v\ge1$ for every $v\in D_F$. For an outside vertex the inequalities are reversed. We call these requirements positive and negative. The sets $D_F$ have arbitrarily large norms. Choose a limiting unit tangent $d_F$ from each, that is, a limit of $v/|v|$ as $|v|\to\infty$. The corresponding inequalities against $d_F$ have right side zero.

For $P^+$ the requirements are positive on all $T_i$ and negative on all $U_i$, with the reverse for $P^-$. For $(i,j)$ they are positive on both faces at each base edge incident to $i$ and negative at those incident to $j$. In particular **any intersection of the supports of $P$ and $A$ is in a fixed finite set**. Indeed opposite requirements at a face force equality against two distinct members of $D_F$, giving at most two points of the unit sphere. Apply this to all finitely many faces.

For later use the two tangents $d_{T_i},d_{U_i}$ at one base edge are linearly independent. A pole orientation on positive area requires opposite signs against them, and a base pair incident to the edge on positive area requires equal signs. These signs are strict off great circles. Thus two prescribed oriented states with opposite requirements on **both** faces of that edge have at most one common support point. A common point must annihilate both tangents. The two possible points are antipodal, and equality against any single $v\in D_{T_i}$ with right side one excludes having both.

## 2. A circle using only base states is impossible when $n=5$

We prove the following statement for every $x$. There is no measurable choice on almost all of $C_x$ of ordered base nonedges from their respective supports for which states a unit step apart are disjoint almost everywhere. Here the unit step on longitude is $\theta=\arccos(1/3)$ and $5\theta<2\pi<6\theta$.

Read just the five signs of $u\cdot d_{T_i}$ along $C_x$. Each changes at most twice. No function is identically zero because $C_x$ is a small circle. Disregard the finitely many zeros and use the following cyclic table, in which subscripts of words and states are taken modulo ten. The positive coordinates of $W_{2h}$ are $h,h+1$, and those of $W_{2h+1}$ are $h,h+1,h+2$ modulo five. Put
\[
 a_k=\big(1+\lfloor k/2\rfloor,\ 3+\lceil k/2\rceil\big)\pmod5 .
\]
The only admissible words are $W_k$. The possible states at $W_k$ are $a_k,a_{k+1}$. States at indices differing by two or three in either direction are exactly the disjoint ones. The Hamming distance of words is the cyclic distance of their indices. Every five consecutive edges of the word cycle change five different coordinates. Finally $a_k,a_{k+2}$ have opposite requirements at both faces over some one base edge. These are direct finite tests in the checker.

Interpolate the jumps of the word index by shortest paths in its ten-cycle, allowing length zero and choosing either shortest path in a tie. Every changed coordinate is used once at that jump. The resulting cyclic walk has length at most ten. Up to the choice of a lift denote the index along the longitude line, away from jumps, by $k(t)$. Set $m(t)=k(t)+b(t)$ with $b(t)\in\{0,1\}$ specifying the chosen state.

If the walk winds nontrivially it goes exactly once monotonically around the ten-cycle. Reverse longitude if necessary. At any step the index increase is between zero and ten. In fact to use disjointness with an increase above five we give the following argument, which matters on a small circle. At increase $r\in[0,10]$ the lifted change of $m$ belongs to $\{2,3,7,8\}$, since it is in $[-1,11]$ and has one of these residues. In particular it is at least two. But $m(t)-10t/(2\pi)$ is periodic and integrable, so its mean increase at a step is $5\theta/\pi<2$. This is impossible.

In the zero-winding case take a periodic lift with minimum zero, shifting the state and word table cyclically as necessary. Let its maximum be $w\le5$, by the length bound. Every unit cut between consecutive levels from zero to $w$ is crossed exactly twice in the interpolated walk. Indeed it is crossed in both directions and uses a coordinate which changes at most twice. Thus the index goes monotonically from a minimum to a maximum and monotonically back. Zero length is impossible by disjointness. Here $0\le m\le w+1\le6$, hence each step has ordinary signed change in $\{\pm2,\pm3\}$, with the same strict sign as the change of $k$.

The positive steps form one interval of starting longitudes, and the negative steps its complement, up to endpoints and null sets. For precision, cut the longitude line at a minimum and then at a maximum. As the start runs along the increasing part, an endpoint still on that part before the maximum gives a positive difference, an endpoint on the decreasing part gives a nonincreasing difference, and an endpoint already beyond the next minimum gives a negative difference. Ties on an interval are impossible. The signs reverse in the corresponding description on the decreasing part. The minimum starts a positive step and the maximum a negative step if the cuts are chosen in their constant intervals, with the same conclusion by one-sided limits. Extrema in the interpolated walk occur at actual words, since jumps were interpolated monotonically. This proves the interval assertion.

Write the positive interval as $(0,p)$ and the negative one as $(p,2\pi)$. Neither length can exceed $3\theta$, since four consecutive steps of one sign are impossible. Both lengths therefore exceed $2\theta$, since $2\pi>5\theta$. Write
\[
 2\pi=5\theta+\delta,\qquad p=2\theta+b,\qquad \delta\le b\le\theta.
\]
There are three consecutive positive steps for starts in $(0,b)$ and three negative ones for starts in $(p,3\theta+\delta)$. The range forces $w=5$, and the values at the four points in either run are respectively $0,2,4,6$ and $6,4,2,0$ almost everywhere. The positive runs force $m=0$ on $(0,b)$ and $m=2$ on $(\theta,\theta+b)$. The negative runs force $m=0$ on $(b-\delta,\theta)$ and $m=2$ on $(4\theta+b,2\pi)$. Thus $m=0$ on $(0,\theta)$, with $m=2$ immediately to the left and right of this arc. The two distinct endpoints belong to the supports of both corresponding states $a_j,a_{j+2}$ in the original cyclic indexing. This contradicts the last assertion of Section 1.

This proves the circle statement. It also shows that an assignment by $P,A$ only, respecting disjointness and support, must have at least **two** points of joint $P,A$ support on the circle. Otherwise the complement of at most one point is connected and the assignment is forced into just one of these two closed supports there. The all-$P$ choice is impossible by the unit step. In this application use the finite set of actual intersections of the two closed supports, so the two supports are disjoint on the indicated complement.


## 3. The exterior supports meet only finitely often for $n=5$

Denote their intersection by $S$. We first prove it is finite. We spell out the trace input here because the angular sphere uses more than five classes when the directed states are counted separately.

For any $x\in S$ take an angular trace at $C_x$ avoiding $E_1$, and another avoiding $E_2$. Such traces exist by using centers of the respective colors approaching $x$, choosing full arclength coverage by Fubini, and taking weak limits. Use all the individual angular classes as coordinates. As in [Pelleriti, Theorem 13 and the proof of Theorem 14](https://lemmata.iol.berlin/three-space-nine), positive coordinates across either trace obey the prescribed exclusions a unit step apart, and a positive coordinate at $y\in C_x$ rules out its own class at almost every point of $C_y$ for almost every such $y$. Theorem 13 explicitly allows any two classes with no chord between them. The second assertion here just uses the one-coordinate exclusion in the proof of Theorem 14. We do not use that theorem's upper count of two for a five-class palette. Positive coordinates are supported on the closed essential supports, by the initial discard.

Almost nowhere on $C_x$ can both exterior labels occur among the positive coordinates. Otherwise on a positive-length set of $y$ the actual coloring on $C_y$ uses only $P,A$ almost everywhere. The coverage here follows from the absolute continuity of the law of a random neighbor of a random neighbor of $x$ (its height about $x$ is $1/4+(3/4)\cos t$ with $t$ uniform). Section 2 requires two distinct points from the fixed finite $P,A$ intersection on each such $C_y$. Only finitely many $y$ in the whole sphere can do this, since two distinct points have at most two common unit neighbors.

Consequently almost everywhere on $C_x$ at least one of the two traces has a positive nonexterior coordinate. Selecting one gives a $P,A$ assignment satisfying Section 2. Hence $x$ too must be a common neighbor of two of those finitely many intersection points. This proves finiteness of $S$.

Take now the face consisting of the top and the base edge $01$. Its complementary states are $E_1,E_2$ and $24$. The [face-circle argument](FACE_PROOF.md) rules this out by the just-proved finiteness.

## 4. The hexagonal suspension

Here there is only one exterior label $E$. Fix almost any $z$ of this label. Almost all of $C_z$ is covered, cannot use $E$, and thus uses $P,A$ only. The circle misses the finitely many intersections of their closed supports, since we chose $z$ generically. By connectedness of the circle, the closed supports cover all of it and just one type can occur. The all-$P$ choice violates the unit step. Thus for almost every $z$ in $E$, almost all of $C_z$ is in $A$.

It follows that almost no unit chord has one end in $E$ and one in $P$. The density-point argument by common rotation therefore makes $E\cup P$ a single independent class after a null-set discard. All the base pairs can be colored with four labels. Assign each pair a vertex it contains from the complement of the fixed edge $45$. This gives five independent measurable classes covering almost all of the sphere, contrary to the five-label obstruction.

Thus neither of the two larger suspensions can occur.
