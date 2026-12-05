# A smaller convex universal cover for sets of diameter one

**Computer-assisted bound.** There is an explicit convex universal cover of area less than
$$
  \frac{844093594279021}{10^{15}}=0.844093594279021.
$$
It is obtained by replacing 22 short portions of one curved boundary of Gibbs's cover by their chords. The outward enclosures at the same slant $7747/5000$ degrees are

| Quantity | Lower endpoint | Upper endpoint |
|---|---:|---:|
| Gibbs's area | 0.84409359438648873749 | 0.84409359438649083149 |
| Area removed | 0.00000000010747072698 | 0.00000000010747076624 |
| Area of the new cover | 0.84409359427901797125 | 0.84409359427902010450 |

The rational upper bound improves the reported decimal $0.8440935944$ by $120979/10^{15}$ and $0.8441153$ by $21705720979/10^{15}$. The middle row measures a geometric improvement independently of either reported decimal. Gonzalez had already certified Gibbs's area using the original geometry. [Gibbs, 2018](https://arxiv.org/abs/1810.10089) · [Gonzalez, 2026, §7](https://f-keys.com/papers/pdf/rigorous-areas-classical-lebesgue-universal-covering.pdf)

## Why the cuts work

Start with a body of constant width one placed inside Gibbs's cover. If it enters one of the proposed cuts, reflect it. If that placement also fails, five particular points of the body must lie near the vertices of a particular Reuleaux pentagon. Those five points give bounds on how far the *whole body* extends in any direction. The bounds guarantee a third placement by rotation and translation into an explicit polygon inside the new cover. The rotation angle can depend on the body. An intermediate value argument proves that a suitable angle exists for every body satisfying the five point constraints.

We use the planar completion theorem to pass from constant-width bodies to arbitrary sets. Any set of diameter at most one with two distinct points can be closed and scaled up to diameter one, then extended to a constant-width body of width one. The scaled copy contains a translate of the original set if one first takes its convex hull and scales about a point in it. Singletons and the empty set cause no difficulty. [Vrećica, 1981, pp. 289–291](https://github.com/PhilipGibbs/Lebesgue/blob/master/Library/1981-Vrecica.pdf)

## Coordinates and the starting cover

Orient the regular hexagon counterclockwise, starting at its upper-left vertex. Its vertices $v_0,\ldots,v_5$ have Gibbs's labels $F,E,D,C,B,A$. Put $v_0=(-1/2,1/(2\sqrt3))$ and rotate successively by $60^\circ$. Write $z(\sigma)$ for the vertices of the intersection of this hexagon with its rotated copy. On $FE$ the two points in order have heights
$$
  \tfrac12\tan(15^\circ-\sigma/2),\qquad
  -\tfrac12\tan(15^\circ+\sigma/2).
$$
Rotate this pair successively by $60^\circ$ to produce $z_0,\ldots,z_{11}$. Write $m=z(-\sigma)$, $b=z(0)$, and let $P_\sigma$ be the original hexagon with the two open triangles at $C$ and $E$ cut off along $z_5z_6$ and $z_1z_2$. The slanted Pál theorem guarantees a placement in $P_\sigma$. One proof first centers three width-one strips by an odd continuous support mismatch. Of the six secondary corners at least one of each opposite pair is empty. Among three such choices there are two separated by $120^\circ$, since three pairwise adjacent vertices of a hexagon do not exist and opposite vertices can be excluded from the three choices. Rotating the hexagon sends the two empty corners to the prescribed pair. [Baez, Bagdasaryan and Gibbs, 2015](https://jocg.org/index.php/jocg/article/view/2995)

Here are formulas specifying the starting cover without drawing any arcs to scale. A directed line in the following formulas has starting point $a$ and unit direction $e$. Its forward intersection with the unit circle about $c$ means the root with the larger line parameter,
$$
 D(a,e,c)=a+e\left((c-a)\cdot e+\sqrt{1-\det(e,c-a)^2}\right).
$$
Write $T(a,b)$ for the unit-circle intersection on the left of the directed segment $ab$,
$$
 T(a,b)=\tfrac12(a+b)+J(b-a)\sqrt{|b-a|^{-2}-1/4},\qquad J(x,y)=(-y,x).
$$
Write $\pi_{ab}$ for orthogonal projection onto the line $ab$, and $\rho$ for reflection in the perpendicular bisector of $ED$. In the table $D(ab,c)$ uses the line oriented from $a$ to $b$. Set
$$
 R=z_0z_{11}\cap m_0m_{11},\quad S=D(z_7z_6,R),\quad G=D(v_2v_3,z_0),
 \quad M=(v_1+v_2)/2,\quad Q=m_5 .
$$

| Index | Boundary point $p_i$ | Boundary to the next point |
|---|---|---|
| 0 | $v_0$ | segment |
| 1 | $m_1$ | unit arc about $z_6$ |
| 2 | $U=D(b_2b_1,z_6)$ | segment |
| 3 | $T_0=T(S,z_8)$ | unit arc about $z_8$ |
| 4 | $\pi_{z_1z_2}(z_8)$ | segment |
| 5 | $z_2$ | segment |
| 6 | $v_2$ | segment |
| 7 | $G$ | unit arc about $z_0$ |
| 8 | $\pi_{z_5z_6}(z_0)$ | segment |
| 9 | $z_6$ | segment |
| 10 | $v_4$ | segment |
| 11 | $m_9$ | unit arc about $z_2$ |
| 12 | $T(z_2,Q)$ | unit arc about $Q$ |
| 13 | $A_*=p_{13}$, the tangent point defined below | segment |
| 14 | $O=T(M,b_5)$ | image curve $\gamma$ |
| 15 | $\gamma(1)$ | unit arc about $G$ |
| 16 | $P=\pi_{v_5v_0}(G)$ | segment back to $v_0$ |

All circular arcs traverse the minor arc counterclockwise. For the tangent point put $w=Q-O,\ k=|w|^2$. Then $A_*=O+((k-1)w+\sqrt{k-1}\,Jw)/k$. The certificate checks the sign selecting this tangent branch. Define
$$
 \begin{aligned}
 V&=A_*-O,& X(t)&=O+tV,\\
 N(t)&=D(z_2z_3,X(t)),& L(t)&=D(z_5z_4,X(t)),\\
 D_0(t)&=D(z_1z_0,L(t)),&
 Y(t)&=T(D_0(t),N(t)),\qquad \gamma(t)=\rho Y(t).
 \end{aligned}
$$
In particular $\gamma(0)=O$. The five centers or points $X,L,D_0,Y,N$ form a cycle in that order. Each consecutive distance, including the last to the first, is exactly one by construction. The notation $D_0$ denotes a point on $FE$, distinct from vertex $D$. These conventions follow the author's released coordinate construction. [Gibbs's companion source](https://github.com/PhilipGibbs/Lebesgue/blob/master/Lebesgue.java)

## Placement and convexity of the starting cover

We use Gibbs's Theorem 1 at this fixed slant. The following gives the details of the placement tests used here and the boundary cases in the source argument. A width-one body in the original hexagon meets each pair of opposite sides in points differing by their unit normal. More generally, if it avoids a slanted corner with outward unit normal $u$, it meets or crosses the parallel line on the opposite side. This follows from $h(u)+h(-u)=1$ for the support function. The origin lies inside every width-one body in the hexagon, since $h(u)\ge 1-1/\sqrt3>0$. Thus reaching across such a line gives a crossing within the hexagon.

**The three unconditional exclusions.** A body in $P_\sigma$ meets the segment $z_{11}z_0$ opposite the removed $C$ corner. Near $p_7p_8$ a nearest point of that segment is $z_0$, which gives the unit arc about $z_0$. At $E$, the contacts on $CB$ and on the segment $z_7z_8$ give the two analogous arcs about $z_6$ and $z_8$. The remaining contacts on $CD$ and $DE$ now lie between $G,D$ and $D,z_2$, respectively. They give the two Sprague arcs around the top corner, about $G$ and $z_2$. In each case a forbidden point is farther than one from every point of the required contact segment. This proves Gibbs's Lemma 1. Denote the resulting cover by $\mathcal S$. The additional exclusions are called $A_H,E_H$ in the source.

**The paired test at A.** Primes on corner names indicate the opposite slant $-\sigma$. Inside $A_H$, a point $p$ is outside the unit circles about $m_3$ and $m_5$, the corresponding limiting contact positions in Gibbs's rectangular contact parameter region. This is the side of each endpoint circle on which the near-$A$ intersections of the allowed disks run. Such $p$ has $p_x\ge P_x,\ p_y\ge P_y$. If $p_x\le-115/1000$, projection onto the closed $D'$ triangle has nearest point $m_3$. Both incident edge directions have negative dot product with $p-m_3$. For larger $p_x$, the slanted line cutting off $D'$ itself is farther than one. Likewise the contact on $CD$ must lie strictly toward $C$ from $m_5$, because the opposite ray has nearest point $m_5$. This forces entry into $C'$. Consequently the body has strictly negative excess support at $D'$ and $F'$. These are Lemmas 2 and 3. The projection signs are checked in `baseline_checks`.

For clarity about the reflection argument, parametrize $DE$ and $DC$ by horizontal coordinate increasing towards $D$ and $C$, respectively. At any test point $p$ inside the contact parameter region, its unit circle gives the largest possible first contact $n(p)$ and smallest possible second contact $\ell(p)$. A body reaching $p$ has actual coordinates $n\le n(p)$, $\ell\ge\ell(p)$. On the joining curve $p_{12},A_*,O,\gamma(1),P$ the pairs $(n(p),\ell(p))$ form a nondecreasing graph $\ell=f(n)$. Indeed the first circular piece has constant second coordinate. On the straight piece $N_x(t)$ decreases and $L_x(t)$ decreases up to its horizontal derivative zero at the tangency $t=1$. The certificate checks $N_x'<0,\ L_x''>0$ across 64 intervals, and the zero endpoint derivative follows by tangency. Reflection takes $n$ to $2M_x-n$ and takes the limiting $\ell$ to $\psi(\ell)$. Here $\psi$ sends the $DC$ point first to the highest unit-distance point on $FE$ and then reflects that point to $DC$. This decreasing involution gives the rest of the same graph, including its constant end piece. Its decrease also follows by differentiating $y_{DC}+\sqrt{1-(x_{DC}+1/2)^2}$ with $dy_{DC}/dx_{DC}=1/\sqrt3,\ x_{DC}>0$.

On the open removed side of this graph $\ell(p)>f(n(p))$. This follows either in the two contact coordinates of Definition 8, or by moving a point upwards at fixed horizontal coordinate. Its $DE$ upper limit decreases and its $DC$ lower limit increases. Thus entry implies $\ell>f(n)$. An actual reflected contact satisfies $\ell'\le\psi(\ell)$ because the $DC$ and $FE$ contacts are at distance at most one. Since $f(2M_x-n)=\psi(f(n))$, both placements cannot enter $A_H$. Relevant values of $n$ lie between $z_{2,x}$ and $m_{3,x}$ by exclusion of $E,D'$, and $\ell$ lies between $m_{5,x}$ and $G_x$ by the $C'$ and Sprague tests. Equality on the joining graph is retained. The reflection in the bisector of $ED$ preserves feasibility in $P_\sigma$ when the first body enters $A_H$, as it avoids $D',F'$.

**The tests at E.** A body entering $E_H$ contains a point beyond the line $UT_0$. The part of $P_\sigma$ beyond that line is a triangle at $z_1$. Its vertices lie strictly inside $E'$. Throughout this triangle the nearest permissible $CB$ contact is bounded by the endpoint $z_6$, and the nearest point of $z_7z_8$ is $z_8$. The outward normal of $UT_0$ is a positive combination of $U-z_6$ and the unslanted $E$ cut normal. It is also a positive combination of $T_0-S$ and $T_0-z_8$. The first combination shows that entering $E_H$ requires positive unslanted $E$ excess. The second shows that the $CB$ contact must lie below $S$. Otherwise its unit disk bounds the body at least as tightly there as the disk about $S$. Both positive-cone tests, the three triangle vertices and the nearest-point signs are checked by the certificate.

The $CB$ contact below $S$ has distance greater than one from all of $z_0R$. At $S$ the nearest point of $z_0R$ is $R$, at distance exactly one. The whole segment is higher than $S$. Thus the required crossing of $z_0z_{11}$ must occur on the other side of $R$, inside $F'$. Entry into $E_H$ forces positive $F'$ excess, negative $C',B'$ excess, and is incompatible with entry into $A_H$. These are Gibbs's Lemmas 4 and 5 and Proposition 8.

The placements below exhaust the possibilities. A corner is entered only for *strictly* positive excess. A reflected $A_H$ placement has $F'$ excess equal to its original $C$ excess, hence cannot enter $E_H$.

| When the body enters $E_H$ | Motion | Reason the image avoids the two cuts |
|---|---|---|
| $A'$ is avoided | Reflect about $FC$ | The image avoids $C,E$ and has nonnegative $F'$ excess. The original crossing on $Rz_{11}$ lies strictly beyond the $F'$ line. Joining it to the origin crosses that line on its same side of $FC$. After reflection this supplies a point on $z_0R$, precluding $E_H$. |
| $A'$ is entered and $D$ is avoided | Reflect in the line through the midpoints of $FA,CD$ | $D'$ is also avoided. The image avoids $C,E$, has nonnegative $F'$ excess and has negative unslanted $E$ excess. |
| $A'$ and $D$ are entered | Rotate $120^\circ$, sending $A$ to $E$ | $D'$ and $A$ are avoided. The image avoids $C,E$, has positive $D'$ excess and negative $F'$ excess. |

This recovers Lemma 6 and both cases labeled Lemma 7, with zero excess handled by the weak side of each test. The certificate also enumerates the three signs of each of the six independent slanted excesses. The opposite sign is fixed exactly by width one.

The starting cover is convex by Gibbs's construction. In boundary coordinates the six unit arcs turn counterclockwise, the two connections to the straight path are tangent by construction, and the image of the tangent connection at the far end is tangent to the arc about $G$. At $O$ the map on paired contact coordinates reverses both coordinates, so the two boundary pieces have the same directed tangent. The certificate additionally checks that $x_\gamma',y_\gamma'<0$ and $\det(\gamma',\gamma'')>0$ over the whole curved piece. The line $UT_0$ provides the supporting join at $E$, as checked above. For the historical argument and diagrams see Definitions 4–10 and Theorem 1. [Gibbs, 2018](https://arxiv.org/abs/1810.10089)

## The 22 new chords

Take $t_j=(118+6j)/1000$ for $0\le j<22$ and $h=3/1000$. For each $j$ replace the arc from $\gamma(t_j-h)$ to $\gamma(t_j+h)$ by its chord. Equivalently intersect the starting cover with the 22 closed half-planes to the left of the directed chords. Call the result $\Omega$. Convexity follows from intersection. The open caps have disjoint interiors. Their parameters lie strictly between 0 and $1/4$.

Let $K$ be any constant-width body of width one in the starting cover. If $K\subset\Omega$ we are done. Otherwise take a point in an open removed cap. Since $\gamma_x'<0$, its horizontal coordinate is $\gamma_x(t)$ for some $t$ in that cap's interval. Its vertical distance from $\gamma(t)$ is at most
$$
 e=\tfrac18 |\Delta x|^2\sup |d^2\gamma_y/d\gamma_x^2|.
$$
This is the linear interpolation error bound for a graph on an interval. The whole cap lies between chord and graph. The function `graph_clip` encloses this quantity for the actual chord. Now work with $K'=\rho K$. It contains a point within distance $e$ of $Y(t)$. Below write $x,l,d,y,n=X(t),L(t),D_0(t),Y(t),N(t)$, respectively.

### Contact rays forced by the first failure

Write $e_n,e_l,e_d$ for the unit directions $E\to D,\ C\to D,\ E\to F$ on the three sides. A width-one body in the regular hexagon touches all three. From the point near $y$ we get a **lower** endpoint for the $DE$ contact along $e_n$, within $e_n^*$ of $n$. We also get a **lower** endpoint on $EF$ along $e_d$, within $e_d^*$ of $d$. They use the backward line-circle roots. The latter endpoint is strictly above $z_0$, which forces entry into the $F$ corner and hence avoidance of $C$. The point near $y$ itself enters both $B$ and $B'$, excluding $E$ and $E'$. Therefore $K'\subset P_\sigma$, then $K'\subset\mathcal S$ by Lemma 1, and $K'$ avoids $E_H$.

Every $CD$ point is below the positive lower $EF$ endpoint. Moving an $EF$ point up only increases its distance to a fixed $CD$ point. Consequently the largest possible $CD$ horizontal contact coordinate is bounded by the forward $D\to C$ root about the lower $EF$ endpoint. This produces a **lower** endpoint along $e_l$ within $e_l^*$ of $l$.

Here and below the code checks the signs selecting each root. To propagate an endpoint error $r$, the Euclidean Lipschitz bound for the line-circle root map $D(a,e,c)$ is
$$
 \left(1-(|\det(e,c-a)|+r)^2\right)^{-1/2}.
$$
It follows by differentiating the displayed formula for $D$ in orthonormal coordinates along and perpendicular to the line. All square roots used for this bound are strictly positive. In `tight_geometry`, the three endpoint errors are `en`, `ed` and `el`.

### Where a second failure can occur

If $K'$ still fails, a point $q$ must be above the new upper boundary between $P$ and $p_{11}$. All other exclusions have already been established. Use two polygonal chains below that upper boundary, in order of increasing horizontal coordinate,
$$
 P,\gamma(1),\gamma(3/4),\gamma(1/2),\gamma(1/4),O
 \qquad\text{and}\qquad A_*,p_{12},p_{11}.
$$
Each segment joins retained points of a convex set, so remains inside $\Omega$. A violating point above the first chain would have distance greater than one from the whole feasible $CD$ ray. Above the second chain the same holds for the $DE$ ray. Here is the precise finite test. For a chord $[a,b]$, ray endpoint $c$ and ray direction $v$, verify $(a-c)\cdot v,(b-c)\cdot v<0,\ v_y<0$, and both chord endpoint heights above $c_y$. Verify also $\operatorname{dist}(c,[a,b])>1$, using distance to the whole line or to an endpoint whose perpendicular projection lies beyond the segment. Then every point vertically above the chord has nearest ray point $c$ and is farther than one from it. The tests use enclosures of the *moving* ray endpoints. See `far_segment`.

It follows that $q=x+sV+(0,w)$ with $w\ge0$, above the straight segment $OA_*$. The ray projections there again have nearest point at the two respective lower endpoints. Hence $|q-l|\le1+e_l^*,\ |q-n|\le1+e_n^*$. Set $u=x-l,\ v=x-n$. These are unit vectors. Dotting the last two ball constraints in directions $u,v$ gives
$$
  s V\cdot u + w u_y\le e_l^*,\qquad
  s V\cdot v + w v_y\le e_n^*.
$$
The checks give $u_y,v_y>0,\ V\cdot u<0<V\cdot v$. They give explicit upper and lower bounds on $s$ and then an upper bound on $w$. These are `minus`, `plus` and `rise` in the checker. In particular $q$ is close to $x$.

The point $q$ supplies the other endpoints for the two contact intervals on $DE$ and $CD$, by their forward line-circle roots. For accuracy the same root derivative is evaluated separately in the $V$ and vertical directions. For a moving center $x$ and line contact $c(x)$ along unit direction $a$, implicit differentiation of $|x-c|^2=1$ gives
$$
 dc=a\,\frac{(x-c)\cdot dx}{(x-c)\cdot a}.
$$
The denominator is bounded away from zero throughout the enclosure. The $CD$ contact in turn bounds the $EF$ contact from above by the upper $EF$ circle root. Thus $K'$ contains five actual points close to $x,l,d,y,n$, respectively. Each chord interval is divided into four closed subintervals. On each, first derivative bounds allow these five reference points to be replaced by their values $p_j^*$ at its midpoint, enlarging the errors to a single radius $\eta$. This is a covering of a continuum of parameters. It includes all endpoints.

### Getting a third placement from those five points

For any unit direction $u$ and each reference point $p$, the presence of a point of $K'$ within $\eta$ of $p$ gives
$$
 h_{K'}(u)\le 1+p\cdot u+\eta .
$$
There are sharper bounds where two diameter constraints meet. If $r,p,s$ are consecutive reference vertices, set $a=p-r,\ b=p-s$. Both have length one. For $u=\lambda a+\mu b$ with $\lambda,\mu\ge0$,
$$
 h_{K'}(u)\le p\cdot u+(\lambda+\mu)\eta.
$$
Indeed the first inequality at center $r$, in direction $a$, gives $h(a)\le p\cdot a+\eta$, and analogously for $b$. Positive homogeneity and subadditivity finish the argument. Cramer's rule computes the two coefficients. The minimum of the applicable upper bounds is still an upper bound. The lower bound is $1-h_{\rm upper}(-u)$. These inequalities apply to the entire body. They require neither smoothness nor a hypothesis that the body itself is a Reuleaux polygon.

Let $u_0,u_1,u_2$ have arguments $0,120,240$ degrees, let $R_\theta$ be rotation and define
$$
 f_i=h_{K'}(R_\theta u_i)-1/2,\quad m(\theta)=\sum_i f_i,\qquad
 t(\theta)=-\tfrac23\sum_i f_i u_i .
$$
Whenever $m(\theta)=0$, the body $R_{-\theta}K'+t(\theta)$ lies in the original regular hexagon. In fact $t\cdot u_i=-f_i$ follows from the Gram matrix of the three normals, and the opposite support equalities follow from width one.

Let $B$ be the polygon with the ordered vertices $p_0,\ldots,p_{16}$ of the boundary table. Its edges are six original hexagon sides and eleven extra edges. Every vertex is retained by all 22 cuts. Thus $B\subset\Omega$. The function `reserve_fit` supplies two rational values of $k=\tan(\theta/2)$, with rigorously opposite signs for $m$, uniformly for the allowed bodies in that subinterval. By continuity each such body has a root between them. The program subdivides the $k$-interval, discards subintervals on which $m$ excludes zero, and on every remaining subinterval proves
$$
 h_{K'}(R_\theta a)+t(\theta)\cdot a < b
$$
for each of the eleven extra polygon inequalities $a\cdot X\le b$. Here $\cos\theta=(1-k^2)/(1+k^2)$, $\sin\theta=2k/(1+k^2)$. The signs at the two original ends are checked independently of the search that proposes the bracket. Subdivision only verifies inequalities and cannot create a root. Thus the root gives a placement inside $B$. This proves universality of $\Omega$.

## Exact areas and reproducibility

Run the two commands in this directory.

```sh
python3 -IBS r1_cert.py
python3 -B r1_stress.py
```

The first command requires only the Python standard library. All predicates affecting the proof use integer or rational arithmetic. The interval endpoints are integers in units of $10^{-38}$, with floor/ceiling on products and reciprocals and integer square root on radicals. Decimal parameters are parsed as fractions. Machin's identity, alternating arctangent series, and Taylor enclosures for sine and cosine certify the initial slant. The separate floating-point geometry mode is used only by the stress program. Disabling assertions is rejected.

For an arc with unit radius and chord half-length $a$, its area in excess of the chord is $\arctan(a/\sqrt{1-a^2})-a\sqrt{1-a^2}$. The remaining curved piece contributes the Green integral $\tfrac12\int \det(\gamma,\gamma')\,dt$. For a parameter cell with midpoint $c$ and half-width $r$, let $f$ be this integrand. A degree-three Taylor expansion with fourth-order interval remainder gives
$$
 \int_{c-r}^{c+r} f(t)\,dt\in
 2r\left(f(c)+\frac{r^2}{3}\frac{f''(c)}{2!}
             +\frac{r^4}{5}\frac{f^{(4)}([c-r,c+r])}{4!}\right).
$$
Fifth-order normalized derivative arithmetic on the explicit map $\gamma$ supplies those derivatives. The baseline uses 512 cells. Each cap uses four cells and subtracts the exact directed chord integral. The interval result verifies every individual gain is positive before summation. The same jets check strict convexity of the image curve. Areas printed above are rounded outwards.

The final standard-library certificate run took 110.944 seconds. The numerical stress suite took 2.265 seconds. Both exited 0 on the test machine.

The three deliberate corruptions can be reproduced individually. Each command must exit nonzero.

```sh
python3 -IBS r1_cert.py --corrupt-area
python3 -IBS r1_cert.py --corrupt-arc
python3 -IBS r1_cert.py --corrupt-placement
```

They respectively assert a false baseline bound, move a circular-arc endpoint, and enlarge the five-point uncertainty until the claimed orientation bracket fails. The normal certificate run also exercises the first two rejection paths internally.

The numerical stress test uses NumPy and SciPy. It computes the true support of each test body in every direction normal to an **inscribed** polygon, allowing $4\times10^{-12}$ numerical tolerance. This tests each whole body, including its circular arcs. The 20 examples include a disk, regular Reuleaux triangles and 5-, 7- and 9-gons, asymmetric and boundary-contact pentagons, a heptagon constructed at $E$, two smooth odd Fourier perturbations and an asymmetric Minkowski mixture. The reported worst positive support excess was below $4\times10^{-16}$. An independent vertical-strip integration with 65,536 subdivisions per curved piece gives $0.844093594278937$ and measures a gain of approximately $1.07470\times10^{-10}$.

## Other directions tested

| Direction | Result |
|---|---|
| Alternative rotations at $A$ | For the reference pentagon at $t=0.17$, a distinct frame occurs near $75.7347^\circ$. It has room at all eleven extra edges of $B$. The universal argument above turns this observation into 22 cuts. |
| $E$ | At the endpoint $T_0$, reflection about $FC$ yields an explicit pressure heptagon with diameter cycle $T_0,S,R,\rho_{FC}S,\rho_{FC}T_0,\rho_{FC}z_8,z_8$. It has placements with active extra-edge constraints. The bound uses the original $E$ geometry. |
| Unequal Pál slants | Holding one slant at $1.5494^\circ$ and moving the other to $1.4494^\circ$ changes the pre-reduction polygon area by about $-3.28010\times10^{-6}$. At $1.6494^\circ$ the change is $+3.49898\times10^{-6}$. These are polygon areas only. The empty-corner rotation proof uses one common slant. Moving either cut strictly inside the centered unit disk loses that disk, whose center is fixed by the original width-one strips. |
| Nonregular frame | The three-normal mismatch with positive balancing weights does give a universal hexagon, by continuity and oddness under a half-turn. Changing one of the three side-pair directions by $0.1^\circ$ or $1^\circ$ increases the hexagon area by approximately $5.86237\times10^{-7}$ or $5.86281\times10^{-5}$. This follows by summing tangency triangles with inradius $1/2$. Universality of the subsequent asymmetric corner cuts remains open. |
| $B,D,F$ | These three points are compulsory for every universal subset of $P_\sigma$. For an equilateral unit triangle with centroid $g$, its vertices satisfy $\sum |x_i|^2=1+3|g|^2$. Every hexagon point has $|x|^2\le1/3$, with equality only at a vertex. Thus $g=0$ and all three are alternating hexagon vertices. The other alternating triple uses the excised $C,E$. |
| Repeating the six original side-contact updates | The feasible full side segments on opposite sides already translate exactly into each other. Their corresponding endpoint pairs are $(m_1,z_6)$, $(m_9,z_2)$, $(P,G)$ and the alternating hexagon vertices. Repeating this endpoint intersection gives zero further gain. |
