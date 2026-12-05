# A rational upper bound for the flatness constant in dimension three

**Theorem.** Every three-dimensional convex body with lattice-free interior has lattice width at most $R=391/100=3.91$. This improves the round-two bound $63/16$ by $11/400$.

The geometric observation is about the four sides of a shadow's bounding rectangle. In a wide hollow shadow, two adjacent sides meet near the same vertex of an enclosing triangle. Moving either side inward also restricts how far the other side can move. Applying the same observation to the third integer coordinate of a contact triangle bounds the opposite sides as well. Six points attaining the coordinate extremes of one solid must meet all these restrictions simultaneously.

The published comparison is $1+2/\sqrt3+\sqrt[3]6<3.972$ from Averkov, Codenotti, Macchia and Santos. The known lower example has width $2+\sqrt2$. [ACMS, Theorem 5.2](https://arxiv.org/abs/1907.06199) · [Codenotti and Santos](https://arxiv.org/abs/1812.00916)

## 1. Lattice normalization and hollow projections

Use a lattice basis to identify the lattice and its dual with $\mathbb Z^3$, paired by the dot product. The bodies are compact, convex and full-dimensional. If $K$ has width at least $R$, contraction about any interior point gives a hollow body of width exactly $w=R$. Write $C=K-K$, let $C^\circ$ be its polar and $h_D$ the support function of $D$. The gauge $\|v\|_C=h_{C^\circ}(v)$, by separation. The width is the least $h_C(u)$ over nonzero integer dual vectors. Set $B=wC^\circ,\ U=B/2$. The translates of $U$ by integer vectors have disjoint interiors, since $B$ has no nonzero interior lattice point. Integrating their indicator functions in a fundamental domain gives $|U|\le1$.

Choose $v_i$ greedily to minimize the gauge outside the span of the earlier choices. Write $\lambda_i=\|v_i\|_C$. These equal the successive minima because each choice supplies $i$ independent vectors by that level, and every independent $i$-tuple contains a vector outside the preceding span. If $v_i=k v'$ for integer $k>1$, then $v'$ is outside the same span and has smaller gauge. All three are primitive. Write $x_i=w\lambda_i,\ s_i=w-x_i$, so $x_1\le x_2\le x_3$. Minkowski's second theorem gives $\lambda_1\lambda_2\lambda_3|C|\le8$. The three-dimensional symmetric Mahler inequality gives $|C||C^\circ|\ge32/3$. Combining them yields
$$
             x_1x_2x_3\le 6|U|\le6.                                      \tag{1}
$$
The two theorems apply to every origin-symmetric convex body. [Minkowski's second theorem, stated in a modern treatment](https://link.springer.com/article/10.1007/s00605-022-01713-1) · [Iriyeh–Shibata, Theorem 1.1](https://arxiv.org/abs/1706.01749)

For any primitive $v=v_i$ with $\lambda=\lambda_i<1$, complete it to a lattice basis and project along it to the quotient lattice. Write $P=\pi K$. A longest chord in direction $v$ has endpoints differing by $v/\lambda$. If its projection is $y_*$, put $T=(1-\lambda)P+\lambda y_*$. Each interior point of $P$ has an interior lift in $K$, by extending a segment from the projection of an interior point and interpolating with a lift of the far endpoint. Interpolating such a lift with both ends of the longest chord puts a closed segment of lattice length one in $\operatorname{int}K$ above each interior point of $T$. Thus $T$ is hollow. Every integer covector of the quotient lifts, hence its width is at least $s=w(1-\lambda)$. With the natural dual pairing,
$$
                Q=B\cap v^\perp=w(P-P)^\circ=s(T-T)^\circ.                 \tag{2}
$$
Planar volumes use quotient or dual lattice coordinates in which a fundamental cell has area one.

Use $H=2154701/10^6>1+2/\sqrt3$, $X=1817121/10^6>\sqrt[3]6$, and $a=R-H$. Since $x_1^3\le6$, the first projection exists. Hurkens's planar flatness theorem gives $s_1<H$, hence $x_i>a$ and $x_3\le M_x:=6/a^2<2$. Thus all three contracted projections exist. A triangle argument below is used only at indices for which $s_i>2$. [Hurkens](https://www.sciencedirect.com/science/article/pii/002437959090010A)

## 2. Wide hollow triangles and their polars

We use the published planar classification in the following form. A hollow planar body of width greater than two lies in a hollow triangle $M$, with one relative-interior lattice contact $p_i$ opposite each vertex $q_i$. The contact triangle is unimodular. In cyclic order one may take
$$
 p_i=(1-t_i)q_{i+1}+t_iq_{i+2},\qquad 0<t_i<1,\quad t_i+t_j>1\ (i\ne j).
$$
Here indices are modulo three. This is the wide-triangle case of the Averkov–Wagner classification. For the reduction, a maximal hollow planar set is a split, triangle or quadrilateral. Four relative-interior contacts form an empty unimodular parallelogram, and a hollow set containing a unimodular parallelogram has width at most two. In the triangle case the three contacts form an empty integer triangle, hence unimodular by the fundamental-parallelogram argument. The three points $p_{i+1}+p_{i+2}-p_i$ must all be excluded, for otherwise the triangle contains a unimodular parallelogram. Each facet excludes at most one, since two of them average to its contact and the remaining one is strictly inside that halfplane. The assignment is cyclic. Checking the barycentric coordinates gives the displayed pair sums after reversing the order if necessary. [Averkov–Wagner, §§3–5](https://arxiv.org/abs/1003.4365)

Write $f_i$ for the barycentric affine coordinate of the contact $p_i$, and $D=1-\sum t_i+\sum_{i<j}t_it_j$. The determinant of the contact matrix is $D$, so $|M|=1/(2D)$. Inverting that matrix gives the differences of $(f_0,f_1,f_2)$ along $q_1-q_0,q_2-q_1,q_0-q_2$, multiplied by $D$, as the rows of
$$
\begin{pmatrix}
1-t_1&-t_0&t_0+t_1-1\\
t_1+t_2-1&1-t_2&-t_1\\
-t_2&t_0+t_2-1&1-t_0
\end{pmatrix}.                                                           \tag{3}
$$
In particular $f_i$ is minimized at $q_i$. Its other two values exceed the minimum by $(1-t_{i+1})/D$ and $t_{i-1}/D$, in increasing order. Since the width of $T\subset M$ is at least $s$, we have $sD\le m=\min t_i$. If $m\le1/2$, the two other parameters exceed $1-m$, and monotonicity of $D$ in them gives $D\ge m(1-m)$, contradicting $s>2$. Write the sorted parameters as $m,m+\alpha,m+\beta$ and $p=\alpha+\beta$. Then
$$
 D=d(m)+(2m-1)p+\alpha\beta,\qquad d(m)=1/4+3(m-1/2)^2.
                                                                            \tag{4}
$$
In particular $s\le m/d(m)\le1+2/\sqrt3$, by $d(m)/m=3m-3+1/m\ge2\sqrt3-3$.

**Section area.** Let $A=|Q/2|$, which is at most one by planar packing. For each $i$ choose a point of $T$ minimizing $f_i$. Its total barycentric weight away from $q_i$ in $M$ is at most
$$
 e_i=(t_{i-1}-sD)/(1-t_{i+1}).
$$
Indeed the minimum cannot exceed $\max_M f_i-s$, and each unit of weight costs at least the smaller gap in (3). The three rows of weights give a stochastic matrix $Z$. In $I-Z$ each off-diagonal entry is nonpositive and has magnitude at most its row's diagonal entry. Its principal two-by-two minors are nonnegative and its determinant is zero. Expanding $\det Z$ therefore gives $\det Z\ge1-\sum e_i$. When positive, this is a lower bound for the fraction of $|M|$ in the triangle $N$ formed by the three chosen points. For a triangle $N$, $|(N-N)^\circ|=3/(2|N|)$, since the coordinate triangle has polar difference hexagon of area three and linear changes scale the two areas reciprocally. Since $N\subset T$, if $E\ge\sum e_i$ and $E<1$ we obtain
$$
                       A\le \min(1,3ms/[4(1-E)]).                        \tag{5}
$$

**Recognition of the quotient basis.** Each integer displacement has unique contact coordinates $\sum k_i p_i$ with integer $k_i$ and $\sum k_i=0$. Its barycentric displacement in $M$ has entries $t_{i+1}k_{i+1}+(1-t_{i-1})k_{i-1}$. The gauge in $M-M$ is the positive mass of these entries, equivalently their largest absolute value. Indeed a difference of probability vectors has positive mass at most one, and adding the same missing mass to the positive and negative parts proves the converse. If a $k_i$ vanishes, the vector is a multiple of a contact edge, which itself has gauge one of the $t_j$ by the displayed entries. A multiple of magnitude at least two has gauge at least $2m$. If all $k_i\ne0$, two of the same sign contribute to one entry with magnitude at least $1-(\max t_i-m)\ge1-p$. Thus every nonzero non-edge has gauge at least $\min(2m,1-p)$.

For a lift $v_j$ of $e=\pi_i v_j$, (2) gives $x_j=h_B(v_j)\ge s_i\|e\|_{T_i-T_i}\ge s_i\|e\|_{M_i-M_i}$. Call $i$ oriented if $s_i\min(2m_i,1-p_i)>M_x$. Then the other two minima project to independent signed contact edges. Two independent edges of a unimodular triangle form a lattice basis, so together the three $v_j$ form a lattice basis. This argument only needs one oriented index. In the dual coordinates of its two quotient edges, the corresponding primal coordinate forms are, up to independent signs, two distinct $f_i$ with constants omitted, since each dual basis form annihilates one edge and takes value one on the other. Thus (3) applies in each oriented plane, including all reflected and interchanged coordinate choices.

## 3. How much the three slabs miss

Put $d_i=2-x_i,\ d_*=2-a$. In lattice basis coordinates $U$ fits between the two planes $z_i=\pm x_i/2$. In the torus slab $S_i=\{|z_i|<d_i/2\}$, only shifts with zero $i$-th component contribute. The area of any parallel slice of $U$ is at most its central area $A_i$. Indeed, half the difference of a slice with itself lies in the central section. For a planar convex set $V$, $|(V-V)/2|\ge |V|$ by centering its vertical range and integrating the average of its horizontal chord lengths at opposite heights. Thus the uncovered measure in $S_i$ is at least $d_i(1-A_i)$.

For an oriented index the central section contains the explicit hexagon $J_i=(s_i/2)(M_i-M_i)^\circ$, by reversed inclusion under polarity. In either of the transverse coordinate directions let $l(y)$ be its chord length at displacement $y$. With $s=s_i$ we have
$$
 l(0)\ge c=\frac{sD}{\max t_i},\quad
 l(y)=l(0)\quad (|y|\le b),\qquad
 b=\frac{s}{2}\min(2m-1,1-\max t_i).
$$
Its transverse radius is at least $r=sm/2$. To see the chord assertion, for the standard triangle's difference hexagon its polar is its quarter-turn. A planar linear transformation $L$ satisfies $L^{-T}J=JL/\det L$ for the quarter-turn $J$, hence $J_i$ is $sD/2$ times a quarter-turn of $M-M$ in unimodular quotient coordinates. By (3) all vertex abscissae in absolute value are $s/2$ times one of $t_j,1-t_k,t_j+t_k-1$. There is no vertex in $(-b,b)$, so the chord length is affine there and constant by symmetry. Its value at zero is $sD/t_j$ by the coordinate width in (3). The abscissa radius follows either from the contact-edge gauge or the same list. Concavity of chord lengths bounds $l$ below by $c$ on the plateau and by the chord from $(b,c)$ to $(r,0)$ afterwards. Consequently for $d\le d_*<r$,
$$
 \frac1d\int_0^d (1-l(y))\,dy\ \le\
 \ell=1-c+c\,\frac{(d_*-b)_+^2}{2d_*(r-b)} .                            \tag{6}
$$
The piecewise linear lower bound increases with each of $b,c,r$, so lower estimates for those parameters suffice. A trivial upper bound for the mean missing fraction is one.

For an oriented pair $i,j$, fix $|z_i|<d_i/2, |z_j|<d_j/2$. In the remaining coordinate, the midpoints of the chords of $J_i$ at $2z_j$ and $J_j$ at $2z_i$ give an interval in $U$ by convexity. Its length is the arithmetic mean of their lengths. It projects to a torus interval of the same length, up to null sets, by packing. Thus the uncovered measure common to both slabs is at most $d_id_j(\ell_i+\ell_j)/2$. This estimate uses the actual transverse coordinate in each plane, allowing displaced chord midpoints.

Apply the first two inclusion–exclusion terms to the uncovered parts of any subset of the oriented slabs. Since each index occurs in at most two pairs, the result, choosing just the positive summands, is
$$
 1-|U|\ \ge\ \sum_i D_i,\qquad
 D_i=\big[d_i(1-A_i-d_*\ell_i)\big]_+
                                                                            \tag{7}
$$
for oriented indices with valid bounds, and $D_i=0$ otherwise. With no oriented index (7) is trivial. Every slab charged with an overlap correction has a certified transverse radius greater than the largest doubled displacement.


## 4. Scalar profiles and recognition

A single slab gives $d_i(1-A_i)$ without any orientation or common basis requirement. Complete its primitive normal to any lattice basis. With two recognized slabs, the coefficient of $d_*\ell_i$ in (7) is $1/2$, since that index has only one possible partner. With three slabs the coefficient is one. Discarding negative individual contributions is legitimate by selecting the retained subset before applying inclusion–exclusion.

For $s\in[l,h]$ and $m\in[j,k]$, put $q=\max_{[j,k]}(m-ld(m))$. The maximum occurs at $1/2+1/(6l)$ clamped to the interval. Discard if $q<0$. When $j>1/2$, $p\le P=q/[l(2j-1)]$. Set $g=1-k-P$. If $g>0$ the sum of the three off-vertex weights in §2 is bounded by
$$ E=(3q+[1-3l(2j-1)]_+P)/g. $$
Indeed all denominators exceed $g$ and the sum of numerators is $3m+p-3sD$. Use (5) with $m\le k$, $s\le h$ whenever $E<1$. For (6) use $c=\min(1,ld(j)/(k+P))$, $b=l\min(2j-1,g)/2$, $r=lj/2$. Orientation for the overlap estimate follows if $l\min(2j,1-P)>6/a^2$. If an estimate is unavailable its corresponding penalty is zero. Each nonnegative penalty uses $d_i\ge2-R+l$. The code takes the minimum over the parameter bands before combining different slabs.

For each ordered triple of closed $s$ intervals the verifier multiplies the three lower bounds on $x_i=R-s_i$. It tests (1) with the largest of the single-slab penalty, the sum of the largest two two-slab penalties, and the sum of the three three-slab penalties. All penalties round down. The projection of width at most two contributes zero. The initial cover uses $s_1\ge R-X$, $x_1x_2^2\le6$, and $R-6/a^2\le s_i<H$. Closed intervals can meet on their boundaries. Sorting their integer indices covers all ordered triples, including equal successive minima. The final bins may extend outward beyond $H$.

When a first index passes the primal orientation test of §2, the successive axes form a unimodular basis. In a different quotient the other two projected axes are now a primitive lattice basis. There is also a dual recognition test below. Every recognized projected edge gives a bound for the width in the *other* coordinate of that plane. Its primitive dual coordinate form annihilates this edge and is one of the contact forms up to sign. This only uses the recognition of that one edge. Bounds can therefore be passed from one plane to the next until no further edge is recognized.

## 5. The four sides of a normalized shadow

Put $K'=K/R$ and denote by $W_i\ge1$ its coordinate widths in the unimodular frame. Translate and divide by these three widths to obtain $V$ in the unit cube. Physical lattice calculations below explicitly undo this scaling.

Let $s_0\le s_i$, $s_0>2$. A translate of $M/s_0$ contains the shadow of $K'$ since $T_i$ is a translate of $s_i\pi_iK'$. Enlarging about a triangle vertex gives the claimed inclusion at $s_0$. In contact coordinates $(f_0,-f_1)$ the triangle, translated to its joint lower corner, has vertices
$$ O=(0,0),\quad A=(X,U),\quad B=(V_0,Y), $$
where $Z=s_0D$ and
$$ X=t_2/Z,\quad U=(t_0+t_2-1)/Z,\quad V_0=(1-t_1)/Z,\quad Y=t_0/Z. $$
The symbol $V_0$ here is a scalar. Write $u=U/X$, $v=V_0/Y$ and $k=(Y-U)/(X-V_0)$. These are positive, with $u,v<1$. The physical width in each of $x,y,x-y$ is at least one, because each is a nonzero lattice covector. The outer triangle spans in those directions are $X,Y,H_d=t_1/Z$, respectively. These statements in contact coordinates hold independently of the recognition of any particular global coordinate system.

Let the actual lower corner of the bounding rectangle be $(a_0,b_0)$ and let its spans be $W_x,W_y$. Write $r_x=X-a_0-W_x$. Every point satisfies $y\ge ux$, $x\ge vy$, and $y\le U+k(X-x)$. Since the rectangle's four sides are attained,
$$ ua_0\le b_0,\qquad vb_0\le a_0,\qquad
a_0\le D_a=\min(X-1,(Y-1)/u),\quad b_0\le D_b=\min(Y-1,(X-1)/v). $$
At the leftmost face, the normalized ordinate is between zero and $D_a(1/v-u)$. At the bottom face interchange the two axes. This uses the shared translation of the two ends of the shadow.

The inequalities $x-y\le(1-u)x$ and $y-x\le(1-v)y$ imply
$$ (1-u)r_x+(1-v)r_y\le H_d-1,\qquad r_y=Y-b_0-W_y. $$
Here $(1-u)X+(1-v)Y=H_d$ and the actual diagonal width is at least one. Thus $r_x\le D_r=\min(X-1,(H_d-1)/(1-u))$. On the rightmost face put $z=u\max(1,X-D_r)$. Its physical ordinate lies between $z$ and $U+kD_r$. Its normalized ordinate is in
$$ \left[\max\{0,1-Y+z,(z-D_b)/Y\},\ \min\{1,U+kD_r\}\right]. $$
For the lower bound write the normalized ordinate as $1-(b_0+W_y-y)/W_y$, or use $(y-b_0)/W_y$ when $z-D_b$ is positive. Transposition exchanges $u$ with $v$, $X$ with $Y$, $U$ with $V_0$ and $k$ with $1/k$. This proves all four intervals used by the verifier.

A second enclosure keeps an upper halfplane bound for points away from the rectangle sides. For a physical outer coordinate $0\le t\le X$, its normalized value lies between $1-X+t$ and $t$, and the outer extrema $0,X$ normalize to values at most zero and at least one, respectively. This follows from $1\le W_x\le X$ and $0\le a_0\le X-W_x$. Thus with a common upper span $L$, the possible normalized vertices are in $[1-L,0]^2$, $[1,L]\times[1-Y+U,U]$, and $[1-X+V_0,V_0]\times[1,L]$. The verifier encloses these rectangles by finitely many supporting halfplanes. Independently, the normalized width in $x-y$ is at most $L$. For any displacement for which the two contributions to $\Delta x-\Delta y$ have like sign, restoring the physical widths can only increase the absolute difference. In the other sign case the normalized absolute difference is at most one. These two types of inequalities may tighten the face rectangles, also after a split.

### The dual recognition test

A possible primitive projected basis edge $e$ has absolute values in each of the three contact coordinate forms bounded by $x_jL$, since $e/x_j\in\pi_i(K'-K')$. If $x_jL<3$, its three integral contact coefficients sum to zero and have absolute values at most two. A primitive non-edge must have coefficients $(1,1,-2)$ up to sign and permutation. Its primitive annihilating dual is a difference of two contact forms, which can be written $x+y$ in a cyclic chart. The verifier covers all permutations of the triangle parameters within each sorted-minimum band.

For the coordinate choice with annihilator $x+y$, the triangle gauge of this edge is
$$ g_\Delta=\frac{\max(X+U,V_0+Y)}{XY-UV_0}
=s_0\max(t_0+2t_2-1,1+t_0-t_1). $$
Indeed the gauge of $(1,-1)$ in the triangle difference body equals the width in the perpendicular covector divided by twice the area. This follows from the quarter-turn identity in §3, or by mapping the standard triangle linearly. A shape with $g_\Delta>x_j$ cannot furnish the edge.

There is a chord of the physical projected body with first component exactly one, by convexity and its width in $x$. Its second component is at least $U-(X-1)/v$. The line through the vertices $A$ and $A-B$ supports the difference hexagon and has slope $1/v$. Interchanging coordinates gives a chord with second component one and first component at least $V_0-(Y-1)/u$. Consequently the width in $x+y$ is at least
$$ 1+\max\{U-(X-1)/v,\ V_0-(Y-1)/u\}. $$
For each prospective upper cutoff on $x_j$, the verifier minimizes this bound over shapes whose lower triangle gauge does not already exceed the cutoff. If this lower width exceeds the known upper width of the other global coordinate, $e$ must be a contact edge. An empty set of shapes also excludes a non-edge.

### Rational enclosure of the triangle parameters

All bounds use the integer grid $G=100000$. For every closed $m$ band $[j,k]$, the maximum $q$ from §4 bounds $p$. Divide its outward-rounded interval into twenty parts. Write the two spreads as $\alpha=tp$, $\beta=(1-t)p$ with $0\le t\le1/2$ and use five equal bands for $t$. All six placements of the sorted parameters are considered. For a lower bound on $D$ use $d(j)+(2j-1)p_{\rm lo}+\alpha_{\rm lo}\beta_{\rm lo}$. Each partial derivative of $D$ in the original three parameters is nonnegative, so inserting their upper endpoints gives an upper bound. Intersect this with $D\le k/s_0$.

For tighter upper span bounds, if $t_i=m+\eta p$ then
$$ t_i-s_0 D\le q+[\eta_{\rm hi}-s_0(2j-1)]p-s_0\alpha_{\rm lo}\beta_{\rm lo}. $$
Choose the upper or lower $p$ endpoint according to the sign of its coefficient. Divide by the lower bound on $s_0D$ to bound the excess of the span over one when this numerator bound is nonnegative. A negative upper bound rules out the shape by its mandatory width of one. In the latter case the code tests the resulting integer upper span against one. Every actual span has a nonnegative numerator, so only the former case can represent a body. The remaining operations substitute outward endpoints in the displayed inequalities. For example $u=1-(1-t_0)/t_2$, $v=(1-t_1)/t_0$, and $k=(1-t_2)/(t_1+t_2-1)$. Unions of parameter bands take the larger upper and smaller lower bounds. A positive gap or exclusion always uses a strict final comparison. The scalar calculation uses width steps of $2/1000$, minimum-parameter steps of $1/1000$, and floors the penalties to millionths. For the geometric tables it rounds each lower width down to a multiple of $5/1000$, capped at $2.150$. A level below $2.010$ contributes the full square. The minimum-parameter step in these tables is $1/2000$. The optional branches cover the four closed minimum-parameter bands with endpoints $0.500,0.555,0.575,0.595,1.000$. The spread and ratio partitions above are applied within each band.

## 6. The three-dimensional certificate

Assign the ordered projected widths $s_1,s_2,s_3$ to planes $01,12,20$. The omitted axes are $2,0,1$. Accordingly axes $2,0,1$ are the first, second and third successive directions, respectively. If the third component in this *ordered basis* is nonzero, a vector is outside the real span of the first two axes. If the second component is nonzero it is at least outside the first axis. Thus an integer vector $v$ has gauge at least the largest of the available lower $x$ bounds at its nonzero components. This remains true when successive minima coincide.

In a recognized plane, its two coordinate forms are contact forms up to signs and a swap. On the unit square a sign change acts by $z\mapsto1-z$. Independent global coordinate reflections fix both signs in plane $01$ and the sign of axis 2 in plane $12$. With bits for the first reflection, second reflection and swap, the representatives are $\{0,1\}\times\{0,1,4,5\}\times\{0,\ldots,7\}$. This also covers a plane contributing no triangle restriction by assigning it arbitrary dummy bits.

On each of the six coordinate faces of $V$ there must be a point $P_j$ attaining the coordinate extremum. Its other two coordinates belong to intervals from the two adjacent shadows. A plane not recognized contributes the full unit interval. The other enclosing halfplanes, and the upper bound on the range of the short diagonal, may contract these rectangles. For a constraint $a x+b y\le h$, bounding $b y$ below gives the new bound on $x$, and conversely. For a common width upper bound $L$ on $a x+b y$, let $m$ be the largest of the individual lower bounds over the six witnesses and $M$ the smallest of their upper bounds. Every witness then has $m-L\le ax+by\le M+L$. In grid units, an upper endpoint is rounded up and a lower endpoint down. Witness coordinates can lie strictly between grid points. An empty interval is a contradiction.

Let $n$ belong to the physical polar $(K'-K')^\circ$. A positive lower bound $\tau$ for the gauge of an integer $v$ implies the existence of such an $n$ with $v\cdot n\ge\tau$. Write $t_i=W_i|n_i|$ and fix the signs $\sigma_i$ of $n_i$. If $W_i\le L_i$ and $x_i\le X_i$, then $0\le t_i\le L_i X_i$: the physical difference body contains the axis chord $e_i/x_i$. For every pair of witness rectangles $F_p,F_q$,
$$
 \sum_i t_i\left(\min_{z\in F_p}\sigma_i z_i-\max_{z\in F_q}\sigma_i z_i\right)\le1 .
$$
Each follows from the actual witness displacement and the polar condition. Dropping coordinatewise dominated left sides preserves all necessary inequalities.

For the signed cube vectors in the verifier, put $b_i=\sigma_iv_i$ when this is nonnegative and $b_i=\sigma_iv_i/L_i$ otherwise. Then $\sum b_it_i\ge v\cdot n\ge\tau$. Downscaling $t$ gives equality and preserves all the inequalities. At least one $b_i$ is positive. Eliminate one such coordinate and clip a bounded two-dimensional rectangle by the resulting linear inequalities. Vertices use homogeneous integer coordinates with positive denominators, and closed segment and point intersections are retained. Empty feasible polygons in every relevant orthant prove $\|v\|_{K'-K'}<\tau$, contradicting the rank lower bound. If a single $v$ does not suffice uniformly, the certificate may bisect an interval for one face witness. Both closed halves are checked. The vector or a planar obstruction can differ between the children.

The finite transcript chooses parameter branches, witness cuts and primitive vectors. The verifier recomputes every leaf inequality. The initial profile grouping uses the third and second width-bin indices. Further subdivisions, when used, divide a finite list into complementary parts. All retained profile cells and all 64 orientations per group must be exhausted before the verifier succeeds. This excludes every hypothetical body of width $R$ and proves the supremum bound.

## 7. Reproduction, margins and remaining cases

From the track directory, run the two commands below. The first is a standalone verifier using Python standard-library integer and fraction arithmetic. The second uses the earlier track's stress-test geometry to compute independent reference values.

```sh
python3 -IBS r3_cert.py
python3 -B r3_stress.py
```

Both commands exited zero. In a consecutive run on the working machine, the verifier took 65.97 seconds elapsed (18.87 seconds of user CPU time), and the stress suite took 13.49 seconds elapsed (4.51 seconds of user CPU time).

| Exact certificate coverage | Count |
| --- | ---: |
| Scalar minimum-parameter boxes evaluated | 3,686 |
| Ordered width boxes tested after the initial one- and two-width filters | 56,019 |
| Width boxes retained for geometric exclusion | 22,505 |
| Initial width groups | 60 |
| Group and orientation cases | 3,840 |
| Width-profile tree nodes | 3,894 |
| Triangle-shape tree nodes | 4,085 |
| Face-witness tree nodes | 9,808 |
| Leaves excluded by an integer-vector gauge | 4,521 |
| Leaves excluded by an empty geometric enclosure | 2,371 |
| Witness-inequality clips in the successful gauge tests | 88,159 |
| Permuted triangle-parameter boxes across 25 cached width levels | 3,007,674 |

The compressed transcript contains choices of cuts. Digits select a projected triangle whose minimum-parameter bands are to be split, capital letters A–L select a witness coordinate to bisect, and lowercase letters select a lattice vector to try first. A Z leaf requires a provably empty triangle-parameter range. An exclamation mark tries all 13 vector directions. On a nonempty leaf, a vector is accepted only after the closed polar feasibility region disappears in every relevant orthant. The 13 directions are all nonzero vectors in $\{-1,0,1\}^3$ up to overall sign.

The stress run checks the width $2+\sqrt2$ of the Codenotti–Santos tetrahedron in $\mathbb Q(\sqrt2)$. It compares rank thresholds against 1,488 direct gauges on 12 random solids and another 496 on four solids reconstructed from their plane constraints. It checks 120 planar enclosures, 48 successful polar exclusions against direct three-dimensional gauges, 80 earlier planar fixtures, 54 direct slab-penalty comparisons, and 12 exact torus integrations. Deliberately false rank, strictness, orbit, enclosure-rounding and scalar-constant claims must fail, as must a transcript with a profile group removed. A half-grid witness checks outward rounding on both sides of a continuous feasible set.

The exact gains are $63/16-391/100=11/400=0.0275$ and $3.972-3.91=31/500=0.062$. Subtracting from the unrounded ACMS bound gives $2/\sqrt3+\sqrt[3]6-291/100=0.061821131211391\ldots$. The verifier brackets $1+2/\sqrt3$ and $\sqrt[3]6$ separately between consecutive multiples of $10^{-8}$ by squaring and cubing. [ACMS, Theorem 5.2](https://arxiv.org/abs/1907.06199)

**Where the method loses information.** At the trial value $3.908$, the final exploratory search left one unresolved group and orientation. Its group contains 778 width boxes with coordinatewise lower corner $(2.106,2.080,2.060)$ and upper corner $(2.156,2.096,2.070)$, in orientation $(1,1,0)$ of §6. The upper corner is an outward grid endpoint. The six face rectangles retain only partial information about their shared triangle parameters and translations. At $3.900$ even recognizing enough coordinate widths becomes a separate obstruction in some groups. For example, 128 scalar boxes occupy the group from $(2.122,2.056,2.050)$ to $(2.156,2.064,2.060)$. These are surviving enclosures, and their feasibility as hollow solids is unknown. The certificate uses the nonlinear product, one-, two- and three-slab estimates, and rank-dependent chord tests. It omits separate three-dimensional parity and interior-point tests. Neither exploratory trial is a certified upper bound.

## Appendix. The elementary planar classification step

Here is a proof of the planar facts invoked at the start of §2. Order the closed convex hollow supersets of a given planar body by inclusion. The closure of a chain union is hollow, since an interior lattice point would lie strictly inside a small triangle with vertices in some one chain member. Zorn's lemma now gives a maximal member. If an unbounded maximal set had width greater than two, a sequence going to infinity would supply a limiting ray direction. By convexity and closedness the ray from each point in that direction is in the set. Sweeping an interior disk along an irrational ray meets the lattice by density of irrational rotation. For a rational ray, the projection onto a primitive integer normal has interior length greater than two. One interior point therefore lies on an integer lattice line parallel to the ray, yielding the same contradiction. Thus the set is bounded.

In a strictly enclosing box, separate each of its finitely many lattice points from the open body by a halfplane. Intersect these closed containing halfplanes with the box. Maximality identifies the resulting hollow polygon with the body. An edge without a relative interior lattice point could be displaced slightly outward while its endpoints remain excluded from the interior by adjacent supporting lines. Maximality therefore supplies a contact on every edge. Contacts on distinct edges have different parities because the open chord between them is interior. There are thus three or four edges. Any lattice triangle whose only lattice points are its three vertices is unimodular, since a nonzero lattice class in the half-open fundamental parallelogram of two edges supplies a fourth point in the triangle after reflection in its parallelogram center if necessary. Four contacts in cyclic order form an empty integer quadrilateral. Its primitive diagonal, normalized to run from $0$ to $e_1$, triangulates it into two unimodular triangles. The other vertices are $(a,1),(b,-1)$, and their joining segment crosses the open diagonal, so $a+b=1$. This is a unimodular parallelogram.

Lastly suppose a hollow body contains the unit square. No point lies strictly past it in two coordinate directions, as the intervening corner would become interior. Write the left, right, top and bottom extrema as $(-a,l),(1+b,r),(t,1+c),(u,-d)$, with $a,b,c,d\ge0$, $l,r,t,u\in[0,1]$. For zero protrusion choose a point on the edge. Testing the four joining segments at the square corners gives $ac\le(1-l)t,\ ad\le lu,\ bc\le(1-r)(1-t),\ bd\le r(1-u)$. If $c+d>0$, the first pair and Cauchy–Schwarz give
$$
 a\le [c/t+d/u]^{-1}\le(ct+du)/(c+d)^2 .
$$
The other pair gives $b\le[c(1-t)+d(1-u)]/(c+d)^2$, with zero denominators handled by a positive perturbation and a limit. Thus $(a+b)(c+d)\le1$, also when $c+d=0$. One coordinate width is at most two, as required.
