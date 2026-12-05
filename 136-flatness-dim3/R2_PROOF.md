# A three-projection upper bound for the flatness constant in dimension three

**Theorem.** For the supremum of lattice widths of three-dimensional convex bodies with lattice-free interior,
$$
                     \mathrm{Flt}(3)\le R=\frac{63}{16}=3.9375 .
$$

The proof uses the fact that three planar shadows must come from the same solid. A hypothetical body of width $R$ has three wide, hollow shadows after suitable contractions. Their enclosing triangles restrict the locations of six points of the original solid, one on each face of its coordinate bounding box. Those locations force a lattice chord longer than the definition of its first successive minimum allows. The last implication is a finite rational computation.

The earlier local bound was $247777/62500$. Averkov, Codenotti, Macchia and Santos (ACMS) give the published upper bound $1+2/\sqrt3+\sqrt[3]6<3.972$. The known example of Codenotti and Santos still gives $2+\sqrt2$ as a lower bound. [ACMS, §5](https://arxiv.org/abs/1907.06199) · [Codenotti–Santos, Theorem 1.1](https://arxiv.org/abs/1812.00916)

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

Use $H=2154701/10^6>1+2/\sqrt3$, $X=1817121/10^6>\sqrt[3]6$, $a=R-H$, and $M_x=6/a^2$. The rational bracket checks are in the verifier. By (1), $x_1<X<w$. The planar flatness theorem of Hurkens applied to $T_1$ gives $s_1<H$. Thus $a<x_1\le x_i\le M_x<2$. All three projections exist and $s_i\ge R-M_x>2$. We also recover the planar flatness bound in §2. [Hurkens, 1990](https://www.sciencedirect.com/science/article/pii/002437959090010A)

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
for oriented indices with valid bounds, and $D_i=0$ otherwise. With no oriented index (7) is trivial. Every slab retained by the verifier has a certified transverse radius greater than the largest doubled displacement.

## 4. Scalar certificate

Combining (1) and (7), and expanding $\prod x_i$ about $a$, gives
$$
 \sum_i F_i\le1-a^3/6,\qquad F_i=a^2(x_i-a)/6+D_i.                       \tag{8}
$$
All omitted product terms are nonnegative. On the full root interval $s\in[R-M_x,H]$ a rational subdivision proves $F_i\ge 1207/100000$ for each index.

For a box $s\in[l,h]$, $m\in[j,k]$, let $q=\max_{j\le u\le k}(u-l d(u))$, computed at $1/2+1/(6l)$ clamped to the interval. Discard if $q<0$. For $j>1/2$ put $P=q/(l(2j-1))$, so $p\le P$ by (4). Orientation holds throughout if $l\min(2j,1-P)>M_x$. Put $g=1-k-P$. When $g>0$, the bound in (5) uses
$$
 E=\{3q+[1-3l(2j-1)]_+P\}/g .
$$
This follows by summing the three numerators in $e_i$, obtaining $3m+p-3sD$, and bounding all denominators below by $g$. Use $A=1$ when the area test is unavailable. In (6) use $c=\min(1,l d(j)/(k+P))$, $b=l\min(2j-1,g)/2$, $r=lj/2$. The verifier can drop an index from (7) whenever a necessary condition fails. On the box $x_i\ge R-h$, $d_i\ge 2-(R-l)>0$. If the resulting lower bound for $F_i$ reaches the threshold, discard the box. Otherwise bisect the first interval if $4(h-l)\ge k-j$, and the second interval otherwise. Each pair of closed children covers its parent.

Write $f=1207/100000,\ c_0=a^2/6,\ b_0=1-a^3/6$. We have $F_i\ge\max(f,c_0(H-s_i))$. The four rows below give rational lower bounds for the projected widths in descending order. Each terminating decimal is exact.

| Condition | Lower bound for $s_1$ | Lower bound for $s_2$ | Lower bound for $s_3$ |
|---|---:|---:|---:|
| $s_3$ at least 2.110 and $s_2$ at least 2.118 | 2.1203 | 2.118 | 2.110 |
| $s_3$ at least 2.110 and $s_2$ at most 2.118 | 2.1251 | 2.1136 | 2.110 |
| $s_3$ from 2.104 through 2.110 | 2.1245 | 2.1172 | 2.104 |
| $s_3$ at most 2.104 | 2.1275 | 2.1232 | 2.0953 |

For an upper endpoint $u$ on $s_3$, put $P_3=\max(f,c_0(H-u))$, taking $P_3=f$ in the first two rows. Then $s_3\ge H-(b_0-2f)/c_0$. Since $s_1\ge s_2\ge s_3$, (8) gives
$$
 s_2\ge\max\{H-(b_0-f)/(2c_0),\,H-(b_0-f-P_3)/c_0\},\qquad
 s_1\ge\max\{R-X,\,H-(b_0-P_3)/(2c_0)\}.
$$
In the second row, $x_3\ge x_2\ge R-2.118$, so (1) also gives $s_1\ge R-6/(R-2.118)^2$. These rational inequalities verify the table. The calculation in §5 verifies orientation at each table threshold, so every row supplies one common unimodular basis with contact-edge coordinates in all three planes.

## 5. Which planar triangles can be shadows of the same body?

Let $K'=K/w$ in the basis just found. Its three coordinate widths $W_j$ are at least one, since each coordinate form is an integer covector. Translate and divide coordinate $j$ by $W_j$ to obtain a body $V$ with bounding box $[0,1]^3$. All statements involving the lattice below explicitly undo this diagonal scaling.

**A containing polygon for each shadow.** Fix a table threshold $s_0\le s_i$. A translate of $M_i/s_i$ contains $\pi_i K'$, by the definition of $T_i$. After independent reflections and a possible interchange of the two axes, its coordinates are those of $(f_0,-f_1)$, up to a cyclic permutation of the parameters. Subtract the joint lower corner. By (3) the vertices are
$$
 O=(0,0),\quad A=(X_0,(t_0+t_2-1)/(s_iD)),\quad
 B_0=((1-t_1)/(s_iD),Y_0),\qquad
 X_0=t_2/(s_iD),\quad Y_0=t_0/(s_iD).
$$
Here $X_0,Y_0\ge1$. If the outer coordinate span is $X_0$, its actual span is $1\le W\le X_0$, and the actual lower endpoint is offset by $0\le b\le X_0-W$. For any outer coordinate $0\le u\le X_0$,
$$
                  1-X_0+u\ \le (u-b)/W\ \le u.                           \tag{9}
$$
Thus one can enclose the transformed outer triangle even though its position relative to $V$ is unknown.

Here are the exact polygon construction and its error bounds. Divide $1/2\le m\le1$ into 1000 closed bands of length $1/2000$. In each band $[j,k]$, use $q=\max(m-s_0d(m))$ and $P=q/(s_0(2j-1))$ as in §4. Empty bands are discarded. The verifier checks $j>1/2$ and $s_0\min(2j,1-P)>M_x$ on every surviving band. Divide $[0,P]$ into twelve closed intervals $[p_0,p_1]$. Put $z=s_0(d(j)+(2j-1)p_0)$. Then
$$
 L=(k+p_1)/z,\qquad B=(1-j)/z,\qquad A_s=(2k+p_1-1)/z
$$
bound, respectively, either coordinate span, the large intermediate numerator $1-t_\nu$ divided by $s_iD$, and the small intermediate numerator $t_\nu+t_\mu-1$ divided by $s_iD$ for distinct indices. The sum of either two distinct $t_i$ is at most $2m+p$. Consequently $G=(2k+p_1)/z-2$ bounds $X_0+Y_0-2$.

Round these four upper bounds upward on the grid $1/10000$. A box with $L<1$ is infeasible. By (9), $O$ is in $[1-L,0]^2$ above the line $x+y=-G$. For convenience the verifier replaces $G$ by $\max(L-1,\min(2L-2,G))$, using the square for the upper cutoff. The other vertex rectangles are
$$
                      [1,L]\times[1-B,A_s],\qquad
                      [1-A_s,B]\times[1,L].
$$
For example, the small ordinate of $A$ is $Y_0-(1-t_2)/(s_iD)$. Taking the convex hull of all these polygons over all bands gives $E(s_0)$. The greatest recorded $L$ bounds both physical coordinate widths of this projection. This construction uses only the threshold $s_0$ and rational comparisons.

**Six witnesses.** Relabel axes to assign the three thresholds to the planes $01,12,20$, in the order of the table columns. This permutation is possible because coordinate planes are identified by their omitted axes. In each plane the choices consist of a possible interchange followed by either sign of each axis, acting on the unit square by $z\mapsto1-z$. Simultaneous global reflections allow the joint corner of the first plane to be its lower corner and the second plane's coordinate $2$ to have its lower orientation. Thus there are $2\cdot4\cdot8=64$ cases per row. The three bits of a code, from high to low, reflect the first coordinate, reflect the second, and interchange the coordinates before the reflections. The allowed triples are
$\{0,1\}\times\{0,1,4,5\}\times\{0,\ldots,7\}$.

Intersect the three resulting polygonal cylinders with the unit cube. On each face of the cube this yields a polygon $G_j$, allowing a segment or point. Each must contain a point $P_j\in V$ attaining that coordinate extremum. An empty face excludes the orientation. To compute each face, clip the remaining plane's polygon to its unit square and to the two coordinate intervals cut out by the other two polygons on that face. The verifier uses exact closed halfplane clipping. Write $L_i$ for the lesser of the span bounds from the planes containing coordinate $i$, so $1\le W_i\le L_i$.

**Test for a forced lattice chord.** Fix one nonzero vector $v\in\{-1,0,1\}^3$. In the normalized box the displacement corresponding to $v/a$ in $K'$-coordinates is
$$
                      y=(v_i/(aW_i))_{i=0}^2 .
$$
For each normal $n$, the width $h_{V-V}(n)$ is at least
$$
 \min_{P\in G_j}n\cdot P-\max_{P\in G_k}n\cdot P                         \tag{10}
$$
for any fixed witness pair $j,k$. Also $V$ has an axis chord of length $1/(x_iW_i)\ge1/(M_xL_i)$ in coordinate $i$, by the definition of $x_i=\|v_i\|_{K'-K'}$ in its own basis (with the same relabeling). Thus a second lower bound is $|n_i|/(M_xL_i)$. An upper bound for $a|n\cdot y|$ is the convex function
$$
 T_v(n)=\max_{\epsilon=\pm1}\sum_i\max\{\epsilon n_iv_i,\,\epsilon n_iv_i/L_i\}.
$$
If one of the lower bounds, multiplied by $a$, exceeds $T_v(n)$ in every direction, separation puts $y$ in $\operatorname{int}(V-V)$. Undoing the diagonal scaling gives $\|v\|_{K'-K'}<a<x_1$, contradicting the first lattice minimum. The widths in (10) concern the actual three-dimensional points realizing the extrema. Bounding the three planar areas separately would lose this information.

The normal test covers $\|n\|_\infty=1$. Central symmetry allows the three square faces $n_i=1$, since the width and $T_v$ are even. On a given rectangle the axis lower bound is constant. For a fixed witness pair (10) is concave in $n$. The difference from the convex upper bound is therefore concave, so strict positivity at all four corners suffices. The **same** witness pair must work at all four corners. The verifier bisects a longest side if neither test succeeds. Polygon vertices are rounded outwards to surrounding grid boxes of side $1/100000$ for these support calculations. The integer dot products give lower minima and upper maxima. Both the unrounded proof and this outward test allow boundaries.

The forced vector may depend on the locations of the witnesses. The table HINTS in the verifier is a collection of finite proof trees. Lowercase letters select a nonzero vector from $\{-1,0,1\}^3$ up to sign, in lexicographic order with first nonzero entry positive. An uppercase letter partitions a witness polygon at the midpoint of its extent in one free coordinate. Both closed halves are checked recursively, including their common boundary. Each hint selects a test, and every successful leaf must pass the rational normal test. An empty witness face requires no hint. This covers all hypothetical choices of the six points, and hence rules out width $R$. Taking the supremum proves the theorem.

## 6. Reproduction and limits

Run the following commands in this directory.

    python3 -IBS r2_cert.py
    python3 -B r2_stress.py

The verifier checks 3,247 scalar rectangles, 256 orientation cases, 386 witness-tree nodes and 15,661 normal rectangles. The fixed grid of §5 separately checks 12,000 parameter bands and 23,400 spread intervals, counting repeated thresholds as executed. No optimization package, external data file or floating-point operation enters the certificate. The stress suite reuses exact geometric primitives from the unchanged first-round stress file. Its observations are independent checks of the lemmata and do not enter the proof.

**Why the third-dimensional step matters.** Set all $t_i=m=589/1000$, $s=m/d(m)$, $x=79/20-s$, $A=3ms/4$. The planar triangle has this polar section area. Direct rational substitution gives
$$
             x^3<6[1-3(2-x)(1-A)].
$$
Thus even at width $3.95$, the three calibrated single-slab deficits, charged with zero pairwise overlap, allow these numbers. Section 5 tests whether the scalar inputs can come from the same solid. Even multiplying the right side by $1/(1+4/25^3)$ leaves the inequality strict. That factor is the cubic parity-hole estimate for four extra classes with normalized excess $1/25$.

The bound leaves a gap to $2+\sqrt2$. The computation forgets the common triangle parameters when it takes the hull of the vertex rectangles, and it retains just six extreme points of the solid when it tests a chord. At smaller trial widths the parameter and witness sets enlarge. In particular at $r=3.919$ the initial lower bound $r-6/(r-H)^2$ is already below two, the threshold of the contact-triangle argument. The certified round ends at $3.9375$. The stronger target of $3.92$ remains open in this work. This manuscript awaits independent review.

The reductions from $3.964432,\ 3.972,\ 3.97182$ are exactly $0.026932,\ 0.0345,\ 0.03432$, respectively. For comparison with the full ACMS expression, $215470053/10^8<1+2/\sqrt3$ and $181712059/10^8<\sqrt[3]6$ by squaring and cubing. The improvement over the exact expression exceeds $0.03432112$.

## Appendix. The elementary planar classification step

Here is a proof of the planar facts invoked at the start of §2. Order the closed convex hollow supersets of a given planar body by inclusion. The closure of a chain union is hollow, since an interior lattice point would lie strictly inside a small triangle with vertices in some one chain member. Zorn's lemma now gives a maximal member. If an unbounded maximal set had width greater than two, a sequence going to infinity would supply a limiting ray direction. By convexity and closedness the ray from each point in that direction is in the set. Sweeping an interior disk along an irrational ray meets the lattice by density of irrational rotation. For a rational ray, the projection onto a primitive integer normal has interior length greater than two. One interior point therefore lies on an integer lattice line parallel to the ray, yielding the same contradiction. Thus the set is bounded.

In a strictly enclosing box, separate each of its finitely many lattice points from the open body by a halfplane. Intersect these closed containing halfplanes with the box. Maximality identifies the resulting hollow polygon with the body. An edge without a relative interior lattice point could be displaced slightly outward while its endpoints remain excluded from the interior by adjacent supporting lines. Maximality therefore supplies a contact on every edge. Contacts on distinct edges have different parities because the open chord between them is interior. There are thus three or four edges. Any lattice triangle whose only lattice points are its three vertices is unimodular, since a nonzero lattice class in the half-open fundamental parallelogram of two edges supplies a fourth point in the triangle after reflection in its parallelogram center if necessary. Four contacts in cyclic order form an empty integer quadrilateral. Its primitive diagonal, normalized to run from $0$ to $e_1$, triangulates it into two unimodular triangles. The other vertices are $(a,1),(b,-1)$, and their joining segment crosses the open diagonal, so $a+b=1$. This is a unimodular parallelogram.

Lastly suppose a hollow body contains the unit square. No point lies strictly past it in two coordinate directions, as the intervening corner would become interior. Write the left, right, top and bottom extrema as $(-a,l),(1+b,r),(t,1+c),(u,-d)$, with $a,b,c,d\ge0$, $l,r,t,u\in[0,1]$. For zero protrusion choose a point on the edge. Testing the four joining segments at the square corners gives $ac\le(1-l)t,\ ad\le lu,\ bc\le(1-r)(1-t),\ bd\le r(1-u)$. If $c+d>0$, the first pair and Cauchy–Schwarz give
$$
 a\le [c/t+d/u]^{-1}\le(ct+du)/(c+d)^2 .
$$
The other pair gives $b\le[c(1-t)+d(1-u)]/(c+d)^2$, with zero denominators handled by a positive perturbation and a limit. Thus $(a+b)(c+d)\le1$, also when $c+d=0$. One coordinate width is at most two, as required.
