# A certified two-stage cut for Lebesgue’s universal covering problem

The construction below gives a convex universal cover of area strictly less than
$$
C_{13b}<\frac{844087886357655}{10^{15}}=0.844087886357655.
$$
It applies to all planar sets of diameter at most one, allowing reflection. The slant is $\sigma=157/100$ degrees. The two endpoints have $t_L=t_R=21/50$. The bend parameter is $\kappa=-2/25$ and its final inward displacement factor is $d=27/50000$. An intermediate cover uses $d_0=59/200000$.

| Quantity | Certified lower endpoint | Certified upper endpoint |
|---|---:|---:|
| Gibbs area at $1.5494^\circ$ | 0.84409359438648873749 | 0.84409359438649083149 |
| Gibbs area at $1.57^\circ$ | 0.84409360208358511890 | 0.84409360208358734561 |
| Area removed at $1.57^\circ$ | 0.00000571572593249661 | 0.00000571572593340894 |
| Net area saved against Gibbs at $1.5494^\circ$ | 0.00000570802883388849 | 0.00000570802883912152 |
| Final cover area | 0.84408788635765170997 | 0.84408788635765484900 |

The exact net saving is the integral expression in the area section. Comparing its lower endpoint with the previous certified upper endpoints gives a gain greater than **53,112.38 times R1** and **1.6556827 times R2**. The previously certified R2 upper bound drops by exactly **0.000002260491081**. Gibbs published the rounded bound $0.8440935944$ in 2018. [Gibbs, *An Upper Bound for Lebesgue’s Covering Problem*](https://arxiv.org/abs/1810.10089)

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

We use two intermediate conclusions from the starting theorem. Every width-one body in the slanted octagon satisfies the three unconditional reductions and the Sprague reductions of Lemma 1. Entry into the additional removed region $E_H$ forces avoidance of $B'$ by Lemmas 4–5. Here a prime means the opposite slant, and entering means lying strictly beyond the corner line. Thus a body in the octagon entering $B'$ can violate $G_\sigma$ only at the further reduction at $A$, on the upper boundary chain between vertices 11 and 16. The exact program checks the selected coordinate branches, supporting signs and curved boundary. The external geometric inputs are the completion theorem and the stated results of Gibbs. [Gibbs, Definitions 4–10, Lemmas 1, 4–5 and Theorem 1](https://arxiv.org/abs/1810.10089)

## Two cuts and the exhaustive cases

Write $R=X(21/50)$, $L=\gamma(21/50)$ and $W_e=(1-e)X(-2/25)$. Define $\Omega_e$ by intersecting $G_\sigma$ with the two closed left half-planes of $RW_e$ and $W_eL$. The checker exhibits a triangle from the origin to two old boundary points whose interior contains $W_e$. It verifies positive turning at $W_e$, the retained sign at the origin and the discarded signs on the old upper arc. Convexity now identifies the new boundary with the segments $RW_e,W_eL$ and the retained old arc. This argument applies separately to $e=d_0,d$. In both cases the origin is strictly interior.

Every width-one $K$ inside the hexagon contains the origin in its interior, since $h_K(u)\ge 1-1/\sqrt{3}$ for unit $u$. If its starting placement fails a new cut, its segment from the origin to a violating point gives an actual point on one of the two new edges. Reflect to $K'=\rho K$ and call the reflected point $y$. The verifier checks the strict $B,B'$ corner signs at both endpoints of each possible segment for $y$. It verifies on 256 subintervals that the backward unit-circle intersection on $EF$ about $y$ is above $z_0$. Thus $K'$ enters $B,B',F$. Width excludes the opposite corners $E,C$, and Gibbs’s Lemma 5 excludes $E_H$. Any failure in this placement must occur at the remaining upper boundary.

For either old outline form a chain from vertex 11 to $P$. Use two chords to vertex 12, single segments to $A_*,R,W_e,L$, four chords to $\gamma(1)$ and sixteen equal-angle chords to $P$. All 26 segments have the origin strictly to their left. The ray from the origin to a violating point crosses an inscribed chord before or at the boundary, in the sector between the same endpoints. The intersection supplies an actual witness $q\in K'$.

1. **First stage.** Start in $G_\sigma$ by Gibbs. If both placements fail $\Omega_{d_0}$, $y$ is on one of two reflected cut segments and $q$ is on one of the 26 upper-chain segments of $\Omega_{d_0}$. These 52 pairs establish that every body can be placed in $\Omega_{d_0}$.
2. **Second stage, reflected body outside the old cover.** Start in the now proved $\Omega_{d_0}$. If the starting placement fails $\Omega_d$, $y$ is on a reflected new edge. If $K'$ leaves $\Omega_{d_0}$, $q$ is on its old upper chain. These 52 pairs can use the two reflected old cut half-planes throughout.
3. **Second stage, both bodies in the old cover.** If the reflection also fails $\Omega_d$, $q$ lies on one of the two new edges. Both placements satisfy all old supporting planes. Exchanging the placements exchanges the two edge indices. The three unordered pairs suffice, including both equal-index cases. When both points use edge two, choose the order so that the segment parameter of $y$ is at most that of $q$. Swapping the two body placements exchanges these parameters. The verifier applies the corresponding linear constraint $s_3-s_0\le0$ only in this case.

For an alternative placement it suffices to check a short list of half-planes. The six hexagon sides and the two slanted corner lines give the octagon. Gibbs’s Lemma 1 then enforces the circular bounds on arcs 1, 3, 7, 11 and 15 in the boundary table. Each is part of the corresponding unconditional reduction, so every tangent along it already bounds this placement. For the other boundary pieces the verifier tests their actual lines or the chords of an inscribed convex chain. It checks every nonincident vertex lies strictly to the left of every edge of the complete auxiliary inscribed polygon. The finite chord constraints imply the intervening curved bounds within the corresponding radial sectors. Equivalently, on each sector use either the unconditional supporting tangents or the stricter inscribed chords. This proves inclusion in $\Omega_e$ without requiring a positive clearance from its tangent arcs.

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
Using $\lfloor\sqrt{u\cdot u}\rfloor+1$ on the right is valid. The code bounds each variable by taking the most permissive endpoint of the other, rounds upper bounds up and lower bounds down, and excludes a box only when the relaxed bounds are inconsistent. It also uses the applicable old cut planes, supporting half-planes of the reflected starting cover, and those straight or circular supporting lines of $K'$ already guaranteed by its octagon, unconditional reductions or $E_H$ exclusion. Normals to circular arcs are their radii, and the image curve normal is $-J\gamma'/|\gamma'|$. These lines bound every point by convexity. Four grid units cover normal rounding on the unit ball. Additional diameter directions chosen from the current midpoints sharpen the bounds. Stopping propagation early enlarges the enclosure. Each subdivision covers both closed halves of the widest remaining segment interval, so every feasible real five-tuple survives or is certified in some leaf.

For any witness $c\in K'$ and any vector $u$, the entire body satisfies $h_{K'}(u)\le c\cdot u+|u|$. Subadditivity gives a bound in every nonnegative combination of two such normals. In particular, taking the two unit vectors from the neighbors toward $p_j$ gives the penalties $1-|p_j-p_{j-1}|$ and $1-|p_j-p_{j+1}|$ with their respective cone coefficients. The implementation uses this same inequality for arbitrary integer normals and all eight witnesses. It maximizes the witness dot product at the ends of its possible segment and adds the outward rounding error of three grid units per coordinate.

The code proposes normals at intersections of two witness disks and, in the second stage, at intersections of a disk with an active split line. These proposals affect sharpness only. Each supporting line is justified again from the diameter inequality. A rational polar hull selects neighboring lines. Before applying their intersection to a query vector $v$, the code checks $\det(u,w)>0,\ \det(u,v)\ge0,\ \det(v,w)\ge0$. This proves that $v$ is a nonnegative combination and the denominator is positive. Even redundant supporting lines give a valid upper bound. A direct single-disk bound is also available. The upper bound $H(v)$ in a unit direction gives $1-H(-v)\le h(v)\le H(v)$. The queried normal has coordinate error at most $2/S$. Rounding a line intersection costs at most one grid unit per coordinate. Since the body is inside the unit ball, six added grid units cover both errors.

## Branching on a support value

Let $u\ne0$ be any integer vector, $H(u)=\max_{x\in K'}u\cdot(Sx)$, and $N=\lfloor\sqrt{u_x^2+u_y^2}\rfloor+1$. Width one gives $H(u)+H(-u)=S|u|\le SN$. If $H(u)\le M$, retain the plane $(u,M)$. Otherwise $H(-u)<SN-M$, so retain $(-u,SN-M)$. These two closed children cover every possible body.

Every split checks $0<M<SN$ and both offsets are strictly positive. Each child plane constrains all eight witnesses as well as the polar hull. For a segment with rounded start $a$ and displacement $d_i$, its scalar rule is
$$
(u\cdot d_i)s_i\le S\,[M-u\cdot a+2(|u_x|+|u_y|)].
$$
All descendants inherit the constraint. Threshold selection and choices of witness disk tangents guide the search. Only the displayed inequalities decide a branch. No approximation of the space of constant-width bodies is assumed.

## The third placement

Let $u_i$ be the three unit normals at $0,120,240$ degrees. An orthogonal map $A$ takes target normals into the body's frame. Put $f_i=h(Au_i)-1/2$. When $F=\sum_i f_i=0$, the translation
$$
 t=-\tfrac23\sum_i f_i u_i
$$
centers $A^{-1}K'$ in the hexagon, since $t\cdot u_i=-f_i$. Width handles the opposite sides. For a required side with outward unit normal $n$ and offset $b$, its excess is $h(An)+t\cdot n-b$. At a zero any multiple of $F$ may be added to this expression. Optionally extrapolate from a nearby hexagon normal $u$. If $kn=(k-1)u+|kn-(k-1)u|m$, the support at the centered normal $u$ equals $1/2$, so an upper bound on the centered support at $m$ suffices. The exact rearranged offset in direction $m$ is $(kb-(k-1)/2)/|kn-(k-1)u|$.

Base rotations have half-angle tangents $i/256$. Rational cosine and sine follow from the half-angle identities. The twelve hexagon symmetries permute the six normals and change the mismatch to $F$ or $-F$. A fixed hexagon symmetry may fit directly. Otherwise a strict sign change gives a zero by continuity. The verifier checks a partition of the whole intervening angular interval. It may choose a different hexagon symmetry on each cell. At a root, the successful symmetry on the cell containing that root supplies the placement.

Between two unit vectors with angular separation $\delta$, each intermediate unit vector is $\lambda u+\mu v$ with nonnegative coefficients and $1\le\lambda+\mu\le\sec(\delta/2)$. Applying subadditivity at the direction and at its negative gives, for the centered support $f=h-1/2$,
$$
 |f(\theta)-\lambda f(\theta_0)-\mu f(\theta_1)|\le(\lambda+\mu-1)/2.
$$
For a cell of index width $w\le4$, $\delta\le2w/256$ and $\lambda+\mu-1\le w^2/(2\cdot256^2-w^2)$ by $\cos x\ge1-x^2/2$. The mismatch interpolation error is at most $3(\lambda+\mu-1)/2<w^2/256^2$. If both endpoint bounds clear this allowance on the same side of zero the cell can be skipped.

For an extra side, the coefficient of its own centered support is one. The three translation coefficients have magnitudes at most $2/3$, and the optional mismatch multiplier has magnitude at most $2/3+2/S$. The offset tested is in $[0,1]$, including in the extrapolated tests. The resulting interpolation error, including the constant term, is less than $2w^2/256^2$. Strict negative endpoint excesses beyond the outward-rounded allowance therefore certify the side at any root in that cell. Each recorded side uses the same extrapolation and multiplier at both endpoints of its cell. At a root, the hexagon, the tested sides and the unconditional circular boundaries therefore contain the transformed body. This proves universality at each stage.

## Exact area and certificate

For $[a,b]=\det(a,b)/2$, the removed area at the selected slant is exactly
$$
 D=[R,O]+\tfrac12\int_0^{21/50}\det(\gamma,\gamma')\,dt-[R,W_d]-[W_d,L].
$$
The exact net saving is $D+|G_{1.5494^\circ}|-|G_{1.57^\circ}|$. Each starting area is the sum of its oriented chord areas, the image integral and the six unit circular-segment corrections $\arctan(v/\sqrt{1-v^2})-v\sqrt{1-v^2}$ for chord half-length $v$. The verifier evaluates the integrand $f=\det(\gamma,\gamma')/2$ on parameter cells with midpoint $c$ and radius $h$ using
$$
 2h\left(f(c)+f''(c)h^2/6+f^{(4)}([c-h,c+h])h^4/120\right).
$$
Integration of Taylor’s formula gives this enclosure. Fifth-order interval jets provide the derivatives and check the monotone coordinates and positive turning. The full image uses 512 cells and its removed part uses 192. Intervals use a $10^{-38}$ mesh, integer square roots and bounded Taylor series. The slant angles use Machin’s identity.

The embedded compressed JSON is a preorder list of proposed proof steps for each initial case. A node tagged `w` names a witness interval to halve, `s` gives an integer normal and threshold, `e` claims infeasibility and `f` supplies the placement tests. Angular cell endpoints are integers in units of $1/128$ of one angular-grid index. The verifier regenerates the geometry, exhausts every root case, contracts each witness box, checks both children at every split and proves the angular inequalities at every placement leaf. It rejects missing or trailing nodes. After the first stage, independent subtrees can be checked in up to four local processes. Their input boxes, inherited rules and active planes are the ones established by their parent. A platform without process forking replays them serially. Core computations use only Python integers and rational intervals. Optimized Python is rejected.

| Tree statistic | First stage | Second stage | Total |
|---|---:|---:|---:|
| Initial cases | 52 | 55 | 107 |
| Visited nodes | 522 | 49,369 | 49,891 |
| Witness-interval splits | 220 | 6,939 | 7,159 |
| Support-value splits | 15 | 17,718 | 17,733 |
| Excluded leaves | 49 | 49 | 98 |
| Rotation-bracket leaves | 238 | 24,663 | 24,901 |
| Maximum depth | 13 | 29 | 29 |

## A rigorous obstruction for the deeper straight chord

At this same slant the single symmetric chord with endpoint parameter **0.427 fails**. Take $t=0.42698$ and let $p_0,\ldots,p_4$ be $X(t),L(t),D_0(t),T(D_0(t),N(t)),N(t)$, with indices modulo five. Consecutive points are exactly one unit apart by construction. Around $p_j$ draw the counterclockwise minor unit arc from $p_{j-1}$ to $p_{j+1}$. The determinant and dot product checks give each arc a normal turn in $(0,\pi/3)$. Traverse the arcs by adding two to their center index. At $p_j$ the gap between incoming and outgoing normals is exactly the antipode of the normal interval of the arc centered at $p_j$. All ten turns are positive and total less than $4\pi$, hence this closed normal cycle turns exactly once. The connected closed curve with these increasing normals bounds a convex body. In an arc normal direction $u$ its support is $1+p_j\cdot u$ and its opposite support is $-p_j\cdot u$. The arc and corner normal intervals cover the circle, proving width one.

Any placement in the proposed cover must put this pentagon in its hexagon and satisfy its two slanted corner lines, the line $UT_0$ and the proposed chord. The checker uses only these four necessary lines. It searches half-angle tangents $i/256$ for $0\le i\le148$, covering a full $60^\circ$ period, together with all twelve symmetries. It evaluates exact interval supports from the five vertices and the applicable arc normals. If arc membership is uncertain the candidate arc enlarges only the upper bound. The same angular interpolation estimate either excludes a mismatch zero throughout a cell or proves a strictly positive excess on at least one of the four lines for every symmetry at any zero. The verifier excludes a root on 187 cells and all twelve modes on each of the two remaining cells. The area of this obstructed chord cover lies in $[0.84408608843546255074, 0.84408608843546578163]$. As the symmetric parameter increases, the discarded arc and its convex cap grow. Thus the same obstruction also rules out **0.43 and 0.44**.

At the other end, the symmetric chord at $t=0.3643$ contains the certified cover. Its discarded old boundary arc lies between $R$ and $L$, and the verifier checks that $R,W_d,L$ all lie strictly on the retained side of its line. Thus the supremum of universal symmetric chord parameters at this slant is at least 0.3643 and at most 0.427. An asymmetric straight chord with $t_R=0.38$ and $t_L=0.42$ has area in $[0.84408696997732386493, 0.84408696997732700397]$. Its placement search left an unresolved case. The exact transition, universality of the symmetric 0.42 chord, and a universal area below 0.844087 remain open here. The certified positive result uses the two-segment cut above.

## Independent tests and reproduction

The independently coded stress program reconstructs the boundary and integrates it by vertical strips with 8,192, 32,768 and 131,072 subdivisions per curved boundary piece. The finest result is **0.844087886357634**. It checks 825 constant-width bodies, including 201 evenly spaced pressure parameters with a denser grid near the transition, all pairs from eight critical pressure bodies at five weights, all 56 triples at four weights, 150 seeded three-body mixtures, 15 reflected mixtures, 25 off-curve pentagons, eight verified double-entry examples, the $E$-pressure heptagon, regular Reuleaux polygons and smooth odd Fourier supports. The largest numerical placement excess was $2.22\times10^{-16}$. The numerical program separately detects the obstruction.

~~~sh
python3 -IBS r3_cert.py
python3 -B r3_stress.py
python3 -B r3_stress.py --corrupt-area
python3 -B r3_stress.py --corrupt-cut
python3 -B r3_stress.py --corrupt-placement
~~~

On the recorded exact run the verifier exited successfully in **49.754 seconds**, including the straight-chord obstruction. The independent stress run took **17.775 seconds**. All three stress corruptions exited 1. Changing the exact checker’s area, cut or recorded placement also exited 1, as did optimized Python. The stress program uses NumPy and SciPy. The proof checker needs only the Python standard library.
