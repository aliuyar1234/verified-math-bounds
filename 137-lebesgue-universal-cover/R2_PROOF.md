# A smaller convex universal cover from a two-segment cut

There is a convex universal cover of area strictly less than
$$
 \frac{844090146848736}{10^{15}}=0.844090146848736.
$$
This meets the $0.8440930$ target. The certified area is $0.00000014684873\ldots$ above the $0.844090$ stretch target.

Use $\sigma=157/100$ degrees, $t_L=t_R=21/50$, $\kappa=-2/25$ and $d=59/200000$. All are exact rational parameters. The outward-rounded enclosures are

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| Original Gibbs area at $1.5494^\circ$ | 0.84409359438648873749 | 0.84409359438649083149 |
| Starting Gibbs area at $1.57^\circ$ | 0.84409360208358511890 | 0.84409360208358734561 |
| Area cut from the $1.57^\circ$ cover | 0.00000345523485218493 | 0.00000345523485309726 |
| Net area saved against Gibbs at $1.5494^\circ$ | 0.00000344753775357681 | 0.00000344753775880984 |
| Area of the new cover | 0.84409014684873202165 | 0.84409014684873516068 |

The net saving is more than **32,078 times** R1's geometric saving, whose certified upper endpoint was $0.00000000010747076624$. Measured instead against Gibbs's published decimal $0.8440935944$, the two rational upper bounds improve it by $0.000003447551264$ and $0.000000000120979$, respectively, a factor of **28,497.10**. The slight increase in starting area at the new slant is already charged in the net figure. [Gibbs, 2018](https://arxiv.org/abs/1810.10089)

A body that enters one of the new cuts contains a point on the cut. If its reflection also fails, it contains a second point on a short list of boundary segments. The two points, plus six compulsory contacts with a hexagon, bound how far the whole body extends in every direction. An exact finite calculation proves that every such body has another placement inside the trimmed cover.

## The starting cover

A compact planar set of diameter one extends to a body of constant width one. A set of smaller diameter can first be closed, convexified and enlarged to diameter one about one of its points. That enlargement contains the original set. Singletons and the empty set are immediate. It therefore suffices to cover all bodies of constant width one. For such a body $K$, write $h_K(u)=\max_{x\in K}x\cdot u$. Then $h_K(u)+h_K(-u)=1$ in every unit direction. [Vrećica, 1981](https://github.com/PhilipGibbs/Lebesgue/blob/master/Library/1981-Vrecica.pdf)

We use Gibbs's Theorem 1 for the starting placement. The following definitions specify the whole starting cover $G_\sigma$. Orient the regular hexagon $H$ counterclockwise from $F=(-1/2,1/(2\sqrt3))$, rotating by $60^\circ$ to obtain $E,D,C,B,A$ in order. On $FE$ the first two points have heights $\frac12\tan(15^\circ-\sigma/2)$ and $-\frac12\tan(15^\circ+\sigma/2)$. Rotate the ordered pair successively by $60^\circ$ to obtain $z_0,\ldots,z_{11}$. Write $m,b$ for the lists at slants $-\sigma,0$. The slanted octagon excludes the open triangles at $E,C$ beyond the lines $z_1z_2,z_5z_6$.

For an oriented line $ab$ of unit direction $e$, set
$$
 D(ab,c)=a+e\big((c-a)\cdot e+\sqrt{1-\det(e,c-a)^2}\big).
$$
Write $\pi_{ab}$ for orthogonal projection. For $J(x,y)=(-y,x)$ put
$$
 T(a,b)=(a+b)/2+J(b-a)\sqrt{|b-a|^{-2}-1/4}.
$$
This is the left intersection of the unit circles about $a,b$. Let $\rho$ reflect in the perpendicular bisector of $ED$. Set
$$
 M=(E+D)/2,\quad Q=m_5,\quad O=T(M,b_5),\quad G=D(DC,z_0),\quad
 R_0=z_0z_{11}\cap m_0m_{11},\quad S_0=D(z_7z_6,R_0).
$$
Put $U=D(b_2b_1,z_6)$ and $T_0=T(S_0,z_8)$. For $w=Q-O,\ k=|w|^2$ put $A_*=O+((k-1)w+\sqrt{k-1}\,Jw)/k$. Define
$$
 \begin{split}
 X(t)&=O+t(A_*-O),\qquad N(t)=D(z_2z_3,X(t)),\\
 L(t)&=D(z_5z_4,X(t)),\qquad D_0(t)=D(z_1z_0,L(t)),\\
 \gamma(t)&=\rho\,T(D_0(t),N(t)).
 \end{split}
$$
In particular $\gamma(0)=O$. At zero the two side contacts are $M,b_5$ and the third is $\rho b_5$. These identities follow from the regular hexagon, the forward-circle branches, and $O=T(M,b_5)$.

Here is the counterclockwise boundary of $G_\sigma$. All circular arcs in the table are counterclockwise minor arcs of radius one.

| Index | Point | Path to next vertex |
|---|---|---|
| 0 | $F$ | segment |
| 1 | $m_1$ | arc about $z_6$ |
| 2 | $U$ | segment |
| 3 | $T_0$ | arc about $z_8$ |
| 4 | $\pi_{z_1z_2}(z_8)$ | segment |
| 5 | $z_2$ | segment |
| 6 | $D$ | segment |
| 7 | $G$ | arc about $z_0$ |
| 8 | $\pi_{z_5z_6}(z_0)$ | segment |
| 9 | $z_6$ | segment |
| 10 | $B$ | segment |
| 11 | $m_9$ | arc about $z_2$ |
| 12 | $T(z_2,Q)$ | arc about $Q$ |
| 13 | $A_*$ | segment |
| 14 | $O$ | $\gamma$ from 0 to 1 |
| 15 | $\gamma(1)$ | arc about $G$ |
| 16 | $P=\pi_{AF}(G)$ | segment back to $F$ |

We use two intermediate conclusions from the starting theorem. Every width-one body in the slanted octagon satisfies the three unconditional reductions and the Sprague reductions of Lemma 1. Entry into the additional removed region $E_H$ forces avoidance of $B'$ by Lemmas 4–5. Here a prime means the opposite slant, and entering means lying strictly beyond the corner line. Thus a body in the octagon entering $B'$ can violate $G_\sigma$ only at the further reduction at $A$, on the upper boundary chain between vertices 11 and 16. The exact program repeats the starting slant, branch, support-sign and curved-boundary checks. The external geometric inputs are the completion theorem and the stated results of Gibbs. [Gibbs, Definitions 4–10, Lemmas 1, 4–5 and Theorem 1](https://arxiv.org/abs/1810.10089)

## The cut and all ways the two placements can fail

Use the parameters in the result table. Take $R=X(t_R)$, $W=(1-d)X(\kappa)$ and $L_*=\gamma(t_L)$. Intersect $G_\sigma$ with the closed half-planes to the left of $RW$ and $WL_*$. Denote the intersection by $\Omega$. The program verifies that $W$ lies strictly inside a triangle with vertices the origin and two consecutive old boundary points. It checks the strictly positive turn at $W$ and that the origin lies on the retained side of both lines. The two new segments therefore form the boundary from $R$ to $L_*$. In detail, the directed line $RW$ starts on the old boundary and passes through its interior. Since $L_*$ is strictly to its left, its other intersection with the old boundary is on the discarded arc from $R$ to $L_*$. The corresponding argument backwards from $L_*$ applies to $WL_*$. Both segments stay inside the old cover and satisfy the other half-plane. The retained old arc and these two segments bound a convex body.

For a third placement, inscribe a polygon $B_*$ in $\Omega$. Retain the vertices in the table, replace $O$ by the new path, and divide the remaining image curve into four equal parameter intervals. Insert circular-arc midpoints on all six arcs and quarter points on the arc starting at vertex 11. Join successive retained points by segments. Circular midpoints are obtained by normalizing the sum of the two radii. All these vertices lie on the known boundary or at $W$. Therefore $B_*\subset\Omega$ by convexity. The exact checker additionally verifies strict polygon convexity by testing every nonincident vertex against each edge and verifies that the origin is strictly inside.

A width-one body $K\subset G_\sigma$ contains the origin in its interior, since $h_K(u)\ge1-1/\sqrt3>0$ in every unit direction. If $K$ leaves $\Omega$, join the origin to a violating point. Its exit supplies a point $p\in K$ on one of the two new segments. Endpoints are allowed. The body $K'=\rho K$ is in the same regular hexagon and contains $y=\rho p$. Both endpoints of each possible segment for $y$ satisfy the strict $B,B'$ corner inequalities. These inequalities are affine, so the entire segments satisfy them. The backward root of the unit circle about $y$ on the oriented line $EF$ is strictly above $z_0$ throughout, verified on 256 subintervals of each segment.

The body touches $EF$, and its contact must lie in that unit disk. It therefore enters $F$. Entering $B,F$ excludes $E,C$, respectively, by width one and the opposite corner lines, which are one unit apart. Consequently $K'$ is in the slanted octagon. Its $B'$ entry excludes $E_H$. The only remaining possible failure is on the upper boundary described above, including the new cut.

Replace that upper boundary by a second inscribed chain. From vertex 11 to 12 take two chords, then single chords to $A_*,R,W,L_*$. Take four chords to $\gamma(1)$ and sixteen equal-angle chords from there to $P$. The chain has 26 segments. The origin lies strictly on the inside of every directed segment. Each segment spans the angular sector between its endpoints as seen from the origin. A ray leading to a violating point of $K'$ exits $\Omega$ along the upper boundary. In that same sector it crosses an inscribed segment no farther from the origin. Thus some actual $q\in K'$ lies on one of these 26 segments. This includes violations of the old $A$ boundary, joint entries into either of the two cut pieces, and violations below the old straight segment. The checker uses all $2\cdot26$ pairs. The argument does not assume that $q$ is above $OA_*$ or that either witness is a support point.

## A finite enclosure for every body in a pair of segments

Let $l,d_0,n$ be the contacts of $K'$ on $DC,EF,ED$. The five points $q,l,d_0,y,n$ run on five specified segments. The opposite contacts
$$
 d_0+(1,0),\qquad n+(1/2,\sqrt3/2),\qquad l+(-1/2,\sqrt3/2)
$$
also belong to $K'$. Indeed the normal coordinates of two opposite contacts already differ by one. Diameter one forces their tangential coordinates to agree and makes each contact unique.

Set $S=10^{10}$. A segment is parameterized by $s_i/S$ for a **real** $0\le s_i\le S$. Its scaled start $a_i$ and end are rounded with coordinate error at most two grid units. Write $d_i$ for the difference of the rounded endpoints. Opposite contacts share exactly the same parameter. For an integer vector $u$, the diameter constraint implies
$$
 (u\cdot d_i)s_i-(u\cdot d_j)s_j
 \le S\big(S\lceil |u|\rceil-u\cdot(a_i-a_j)+4(|u_x|+|u_y|)\big).
$$
Using $\lfloor\sqrt{u\cdot u}\rfloor+1$ on the right is valid. The code bounds each variable by taking the most permissive endpoint of the other, rounds upper bounds up and lower bounds down, and excludes a box only when the relaxed bounds are inconsistent. It also uses supporting half-planes of the reflected original cover, and those straight or circular supporting lines of $K'$ already guaranteed by its octagon, unconditional reductions or $E_H$ exclusion. Normals to circular arcs are their radii, and the image curve normal is $-J\gamma'/|\gamma'|$. These lines bound every point by convexity. Four grid units cover normal rounding on the unit ball. Additional diameter directions chosen from the current midpoints sharpen the bounds. Stopping propagation early enlarges the enclosure. Each subdivision covers both closed halves of the widest remaining segment interval, so every feasible real five-tuple survives or is certified in some leaf.

For any witness $c\in K'$ and any vector $u$, the entire body satisfies $h_{K'}(u)\le c\cdot u+|u|$. Subadditivity gives a bound in every nonnegative combination of two such normals. In particular, taking the two unit vectors from the neighbors toward $p_j$ gives the penalties $1-|p_j-p_{j-1}|$ and $1-|p_j-p_{j+1}|$ with their respective cone coefficients. The implementation uses this same inequality for arbitrary integer normals and all eight witnesses. It maximizes the witness dot product at the ends of its possible segment and adds the outward rounding error of three grid units per coordinate.

The code proposes normals using intersections of disks about approximate centers. These proposals affect sharpness only. Each supporting line is justified again from the diameter inequality. A rational polar hull selects neighboring lines. Before applying their intersection to a query vector $v$, the code checks $\det(u,w)>0,\ \det(u,v)\ge0,\ \det(v,w)\ge0$. This proves that $v$ is a nonnegative combination and the denominator is positive. Even redundant supporting lines give a valid upper bound. A direct single-disk bound is also available. The upper bound $H(v)$ in a unit direction gives $1-H(-v)\le h(v)\le H(v)$. The queried normal has coordinate error at most $2/S$. Rounding a line intersection costs at most one grid unit per coordinate. Since the body is inside the unit ball, six added grid units cover both errors.

## The third placement

Let $u_i$ be the three unit normals at $0,120,240$ degrees. An orthogonal map $A$ takes target normals into the body's frame. Put $f_i=h(Au_i)-1/2$. When $F=\sum_i f_i=0$, the translation
$$
 t=-\tfrac23\sum_i f_i u_i
$$
centers $A^{-1}K'$ in the hexagon, since $t\cdot u_i=-f_i$. Width handles the opposite sides. For an extra polygon side with outward unit normal $n$ and offset $b$, its excess is $h(An)+t\cdot n-b$. At a zero any multiple of $F$ may be added to this expression. Optionally extrapolate from a nearby hexagon normal $u$. If $kn=(k-1)u+|kn-(k-1)u|m$, the support at the centered normal $u$ equals $1/2$, so an upper bound on the centered support at $m$ suffices. The exact rearranged offset in direction $m$ is $(kb-(k-1)/2)/|kn-(k-1)u|$.

Base rotations have half-angle tangents $i/256$. Rational cosine and sine follow from the half-angle identities. The twelve hexagon symmetries permute the six normals and change the mismatch to $F$ or $-F$. A fixed hexagon symmetry may fit directly. Otherwise a strict sign change gives a zero by continuity. The verifier checks every intervening angular cell, including a cell it bisects further when needed.

Between two unit vectors with angular separation $\delta$, each intermediate unit vector is $\lambda u+\mu v$ with nonnegative coefficients and $1\le\lambda+\mu\le\sec(\delta/2)$. Applying subadditivity at the direction and at its negative gives, for the centered support $f=h-1/2$,
$$
 |f(\theta)-\lambda f(\theta_0)-\mu f(\theta_1)|\le(\lambda+\mu-1)/2.
$$
For a cell of index width $w\le1$, $\delta\le2w/256$ and $\lambda+\mu-1\le w^2/(2\cdot256^2-w^2)$ by $\cos x\ge1-x^2/2$. The mismatch interpolation error is at most $3(\lambda+\mu-1)/2<w^2/256^2$. If both endpoint bounds clear this allowance on the same side of zero the cell can be skipped.

For an extra side, the coefficient of its own centered support is one. The three translation coefficients have magnitudes at most $2/3$, and the optional mismatch multiplier has magnitude at most $2/3+2/S$. The offset tested is in $[0,1]$, including in the extrapolated tests. The resulting interpolation error, including the constant term, is less than $2w^2/256^2$. Strict negative endpoint excesses beyond the outward-rounded allowance therefore certify the side at any root in that cell. The same side test, extrapolation and multiplier are used at both endpoints. All extra sides pass. Thus the guaranteed zero gives a placement inside $B_*\subset\Omega$. This proves universality.

## Area and reproduction

Write $[a,b]=\det(a,b)/2$. The exact expression for the area shaved from the selected Gibbs construction is
$$
 D=[R,O]+\frac12\int_0^{t_L}\det(\gamma,\gamma')\,dt-[R,W]-[W,L_*].
$$
The net saving against Gibbs at $1.5494^\circ$ is $D+|G_{1.5494^\circ}|-|G_\sigma|$. The displayed intervals enclose these expressions.

For each counterclockwise unit arc, add $\arctan(v/\sqrt{1-v^2})-v\sqrt{1-v^2}$ to its chord area, where $v$ is half its chord length. For the image curve use $f=\det(\gamma,\gamma')/2$. The integral on a parameter cell of midpoint $c$ and radius $h$ is enclosed by
$$
 2h\{f(c)+f''(c)h^2/6+f^{(4)}([c-h,c+h])h^4/120\}.
$$
This follows by integrating Taylor's formula with a fourth-order interval remainder. Fifth-order normalized derivatives are obtained from the explicit coordinate formulas. They also verify monotonicity and positive turning of the image curve. The whole baseline uses 512 cells and the removed image portion uses 192. The coordinate arithmetic uses outward grid intervals with mesh $10^{-38}$, integer square roots and bounded Taylor series. The slant uses Machin's identity. All proof predicates use integers and rationals. The program is standalone and rejects optimized Python.

The exact placement tree visited **762 boxes** across the 52 ordered segment pairs. It split 355 boxes, excluded 49 by necessary constraints, and certified all remaining 358 leaves by a sign-changing rotation bracket. The greatest subdivision depth was 18. The reported count satisfies $52+2\cdot355=762$.

At 131,072 subdivisions per curved boundary piece, the independent vertical-slice area was **0.844090146848715**. The 54 test bodies include the disk, regular Reuleaux 3-, 5-, 7- and 9-gons, the $E$-pressure heptagon, pressure pentagons across $[0,1]$ including zero and both sides of the cut parameters, pentagons constructed through the two cut endpoints and the bend, smooth odd Fourier bodies, and Minkowski mixtures. Eight perturbed asymmetric mixtures were checked to enter the cut in both the original and reflected placements. Every body fit an inscribed polygon, with maximum floating-point excess $2.22\cdot10^{-16}$. The three stress corruptions lower the claimed area, move the bend to the origin and translate an otherwise fitted disk, respectively.

**Where the improvement stops.** The slant and cut parameters were varied on both sides of $1.5494^\circ$. Shifting the bend along the extension of $OA_*$ before moving it inward gave a larger certified cut. Trials with smaller areas, including candidates below $0.844090$, left simultaneous-failure boxes without a verified alternative placement. Finer inscribed arcs and angular subdivision are included in the certified variant. A further trial on the arc from $\gamma(1)$ to $P$ did not yield an additional certified gain. The numerical $E$-pressure heptagon has active extra-edge constraints in its best placements; no additional $E$ cut is used. These searches give no optimality claim.

The final exact run exited 0 in **26.714 seconds**. The independent stress run exited 0 in **0.892 seconds**. All three stress corruptions exited 1, as did their exact-checker counterparts and an optimized-Python invocation.

Run the exact proof and independent floating-point stress test with the commands below. The stress program reconstructs the geometry separately, using a quadratic line intersection, a reflection formula, vertical area slices, and analytic support functions for its test bodies. Each deliberate corruption has to exit nonzero.

~~~sh
python3 -IBS r2_cert.py
python3 -B r2_stress.py
python3 -B r2_stress.py --corrupt-area
python3 -B r2_stress.py --corrupt-cut
python3 -B r2_stress.py --corrupt-placement
~~~
