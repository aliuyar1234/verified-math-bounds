# Local exclusion of a square on the sphere

This supplies the local step attributed to [Pelleriti, Sections 9 and 10](https://lemmata.iol.berlin/three-space-nine) in the [five-label proof](FIVE_PROOF.md). The square method, including the two restrictions on pure arcs, is Pelleriti's. For the metric calculation below we use the speed of a circle inversion. That gives the two arc restrictions from one monotonicity inequality. We include the argument to isolate the hypotheses, in particular to make clear that this step needs no assumption about a rainbow circle elsewhere.

## 1. Hypotheses and local contact

Use the notation of Sections 1–3 of the five-label proof. We are given a point $p$ with a four-cycle of label pairs $01,12,23,30$. Color 4 is absent from a neighborhood of $p$ up to a set of area zero. Each of the four pairs has a continuation through $p$ with the stated straddling exclusion. The joint angular state includes limiting traces from both sides of $C_p$ and escapes all four edges. Its size is at most two almost everywhere. All positive labels obey the individual and step exclusions of [the trace argument](TRACE_PROOF.md). Consequently the states, with color 4 given precedence whenever present, are
\[
 D=\{0,2\},\qquad E=\{1,3\},\qquad X=\text{a state containing 4}.
\]
Each has positive length and at almost every step the states differ. We write $\theta=\arccos(1/3)$ and use $\pi/3<\theta<2\pi/5$. Let $y(t)$ be the unit neighbor of $p$ at longitude $t$. All angular supports below are closed essential supports in longitude.

Pick a tangent from each continuation. Its sign at $t$ is the sign of its dot product with $y(t)$. A strict sign excludes both labels of the edge in an open strip on one side of the latitude, in a whole longitude neighborhood. Opposite signs exclude on opposite sides. For a diagonal to occur, the two edges through one endpoint must have one sign and the two through the other the opposite sign. Otherwise both diagonal labels are excluded from one of the two one-sided traces. These implications hold almost everywhere and therefore at all support points where the signs in question are strict, by openness.

Here is the contact rule. A point of a diagonal support with all four signs strict cannot have a point of the same support at step $\pm\theta$ with at least three signs strict. Indeed the four signs provide either of the two diagonal labels $i$ as the only option besides 4 in a suitable one-sided open strip. Of three specified signs at the other end, two through a single endpoint agree, leaving only 4 and the opposite endpoint on one side. Choose matching options $\{i,4\}$ in the two strips.

The open family of unit chords between these sides has a connected local parametrization by the two heights and one longitude, choosing the branch close to the given step. The assignment on this family is constant almost everywhere by the two-axis argument of [the ordered-chord proof](FACE_PROOF.md). At the end assigned color 4 this gives a full one-sided open strip colored 4 almost everywhere, after shrinking the longitude interval. Indeed the projection onto that endpoint has positive smooth local density there, by solving for either longitude since $\sin\theta\ne0$. Take the two original side traces along heights for which arclength-almost every sampled point is a density point of its class in area. This is possible by Fubini, and such samples on an open patch of full color 4 have only that color. Thus an angular neighborhood lacks the diagonal in the joint state, contrary to support. We are free to include these two traces in the initial family.

## 2. A length test for two arcs

Let $F(a,b)$ be the second common unit neighbor of $y(a),y(b)$, the first being $p$. Off the coincident and diametrically opposed longitudes the formula is
\[
 F(a,b)=\frac{y(a)+y(b)}{q(a-b)}-p,\qquad
 q(s)=\frac{5+3\cos s}{4}.
\]
Indeed $q(a-b)=1+y(a)\cdot y(b)$. Direct substitution verifies the three equations for a unit vector at chord one to both. Its height is $1/q(a-b)-1$ and its horizontal direction is the direction of the horizontal sum. Thus the map of the two longitudes to the sphere is locally nonsingular off differences $0,\pi$ modulo $2\pi$, by differentiating the height in the difference and the bearing in a common rotation.

For almost every $a$ of one diagonal and $b$ of the other, $F(a,b)$ must have label 4. For fixed $a$ the map $b\mapsto F(a,b)$ runs on $C_{y(a)}$ with positive speed, as calculated below. Hence the trace exclusion at $a$ applies for almost every $b$. Use the other exclusion with $a,b$ interchanged, then Fubini. Coverage follows by the nonsingular map just described. In particular
* the two diagonal supports have no antipodal coincidence, since at a difference of $\pi$ the formula gives $p$, and a neighborhood of $p$ is free of 4 in area,
* if two open longitude intervals are pure for opposite diagonals, meaning up to null sets, each transverse pair of their parameters gives a point $F(a,b)$ with a neighborhood of full area for label 4.

No two points with such full neighborhoods can form a unit chord, by a small common rotation.

For fixed $a$, inversion $z\mapsto2z/|z|^2$ at $z=y(a)+y(b)$ followed by translation by $-p$ gives $F(a,b)$. The differential multiplies lengths by $2/|z|^2=1/q(a-b)$ since its remaining factor is an orthogonal reflection. The source and target circles have the same radius $\sqrt3/2$. Consequently the **longitude speed** around the target circle is
\[
 h(s)=1/q(s),\qquad s=b-a.
\]
It is positive, even, bounded by 2, and strictly increasing from $0$ to $\pi$ in the argument. Its integral from $\theta$ to $2\theta$ equals $\theta$. In fact inversion multiplies the chord between the two corresponding endpoints by $1/\sqrt{q(\theta)q(2\theta)}=1$, since the two factors are $3/2,2/3$. The swept angle is at most $2\theta<\pi$ and a unit chord on this circle means angle $\theta$. These algebraic and angle comparisons are checked by [five_check.py](five_check.py).

We need the following two exclusions for pure intervals. Labels $D,E$ can be exchanged.

1. For arbitrarily small positive $\epsilon$ we cannot have $D$ throughout $(0,\epsilon)$ and $(\theta-\epsilon,\theta)$, with $E$ throughout $(2\theta,2\theta+\epsilon)$. Choose $a$ just above $2\theta$ in the $E$ interval. For $b=0,d=\theta$, the angle swept from $F(a,b)$ to $F(a,d)$ is $\int_b^d h(a-u)\,du>\theta$, by strict increase. At $a=2\theta$ and a fixed small inward move of both $b,d$ into their $D$ intervals it is strictly below $\theta$, which persists for $a$ close enough. The first strict inequality also persists for very small inward moves. Interpolate between these two interior choices. The intermediate angle $\theta$ gives a unit chord between two locally full points of color 4. All differences used here stay strictly between zero and $\pi$.
2. Let $\theta<l<\pi-\theta$. The interval $(0,l-\theta)$ cannot be pure $D$ if both $(l,\pi-\theta)$ and $(2\theta,l+\theta)$ are pure $E$. Fix $a\in(0,l-\theta)$. For $(b,d)=(l,l+\theta)$ the angle $\int_b^d h(u-a)\,du$ is strictly greater than $\theta$, by comparing to $[\theta,2\theta]$. For $(b,d)=(\pi-\theta,2\theta)$ it is at most $2(3\theta-\pi)<\theta$. Along the segment between these endpoint choices all interior pairs lie in the stated $E$ intervals, and each argument of $h$ stays in $(0,\pi)$. There is again an impossible intermediate unit chord.

## 3. Sector lengths

Start in a strict sign pattern for $D$. Over a half-turn each sign changes exactly once. To have a pattern for $E$, a particular pair of opposite edges must have changed and the other two must still be unchanged, or the reverse. Since each diagonal has positive length, the two changes in one such pair precede the two changes in the other pair, with strict separation between these two groups. Thus modulo $\pi$ the possible longitudes consist of one open sector for $D$ and one for $E$, together with up to two gaps and their finitely many endpoints. A gap of positive length has one sign change at each of its ends. The sectors describe necessary sign conditions. They do not assert occurrence throughout.

On a sector $(a,b)$ of one diagonal of width $>\theta$, consider $(a,b-\theta)$ and its translate $(a+\theta,b)$. One is pure for that diagonal, the other pure $X$. Indeed on the first interval the diagonal support and the translate back of that support are disjoint by the contact rule. They are relatively closed and together cover it since $X$ cannot occupy both ends of almost any step. Connectedness gives the assertion.

If both gaps have zero length take the four consecutive sectors on a full turn to have lengths $l,\pi-l,l,\pi-l$, starting with $D$ at longitude zero. If $l\le\theta$, the long $E$ sector $(l,\pi)$ has the two pure blocks just described. An initial $E$ block gives a terminal $X$ block. Its forward translate forces $D$ just before $\pi+l$, contradicting the antipodal exclusion at $l$. A terminal $E$ block forces $D$ just after zero by translating the initial $X$ block back, again impossible. Exchange the diagonals to conclude that both lengths are $>\theta$.

An initial diagonal block of one sector prohibits a terminal diagonal block of the next, because their two indicated endpoints are antipodal. Iterating around the four sectors, either every initial block is diagonal or every terminal block is. Reverse longitude if necessary and reset the origin at the beginning of a $D$ sector. Then $D$ occupies $(0,l-\theta)$ and $E$ occupies $(l,\pi-\theta)$. The terminal $X$ block $(\theta,l)$ forces $E$ throughout $(2\theta,l+\theta)$, which lies in the $E$ sector since $l<\pi-\theta<2\theta$. This is exclusion 2 of Section 2.

There is therefore a positive gap. Choose the longitude direction so that a sector under consideration, denoted $(0,l)$ for $D$, has a positive gap following it. This can be done separately for each sector modulo $\pi$. If $l>\theta$, its terminal block cannot be diagonal. Otherwise $l$ is in the diagonal support, and translating the following $X$ gap back forces diagonal support at $l-\theta$, where all signs are strict. This violates the contact rule at the simple change at $l$. Thus $D$ occurs just after zero and $X$ just after $\theta$, in the sense of pure intervals. Also $l\le2\theta$ because the opposite pure blocks cannot overlap. If $l=\theta$ the same two pure intervals are forced by the gap. This works also after shifting by $\pi$. Hence diagonal support at $\pi$ excludes $E$ near zero. Just before zero only $X$ remains, forcing $D$ just before $\theta$. The $X$ just after $\theta$ forces $E$ just after $2\theta$, since $l\le2\theta<\pi$. This is exclusion 1 of Section 2. Thus each diagonal sector has width strictly below $\theta$.

## 4. Final order

Each diagonal support misses its own step translate. Its sector is too short and the two copies are separated by more than $\theta$. The two diagonal supports can meet at only one longitude on a full turn. They can meet only at a zero gap, of which there is at most one modulo $\pi$, and the antipodal exclusion disallows both copies.

Order the three states by $D<X<E$. The sets of starting angles admitting a strictly increasing or a strictly decreasing step in the closed supports cover the circle and are closed. To belong to both requires either a common diagonal position at an endpoint or a diagonal in the supports at both ends. In the latter possibility without a common diagonal position, the only way for both orders is to have the **same** diagonal available at both ends, impossible by the first assertion. Indeed if the two ends respectively exclude $E$ and $D$, then only increasing steps are available, and interchanging the ends reverses this conclusion. Thus after deleting at most one contact and its backward translate, the order is locally constant. The remaining set has an arc of length at least $2\pi-\theta>2\theta$. Choose three successive starting points of steps in this arc at generic longitudes. They force four strictly ordered states out of three, the contradiction.

This concludes the local proof. Its only inputs from the rest of the five-label proof are the hypotheses in Section 1. Either method of producing the continuations supplies them.
