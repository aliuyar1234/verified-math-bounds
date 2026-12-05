# A polar section bound for three-dimensional lattice flatness

**Theorem.** Every convex body in three dimensions whose interior misses the lattice has lattice width at most
$$
                  R=\frac{247777}{62500}=3.964432 .
$$
Here width is the minimum of the directional widths over nonzero dual lattice vectors. This bound improves the exact ACMS upper bound $1+2/\sqrt3+\sqrt[3]6$ by more than $0.007389$, and its published rounded bound $3.972$ by $0.007568$. The hollow tetrahedron of Codenotti and Santos still gives the lower bound $2+\sqrt2$. This manuscript has not undergone independent peer review. [ACMS, §5](https://arxiv.org/abs/1907.06199) · [Codenotti–Santos, Theorem 1.1](https://arxiv.org/abs/1812.00916) · [Problem 73a](https://teorth.github.io/optimizationproblems/constants/73a.html)

The argument uses the longest chord in a lattice direction twice. It gives a hollow planar projection after shrinking. In the dual body it gives a height below two, so part of a fundamental cell can receive only one layer of a lattice packing. The polar of the shrunken projection determines how much of that layer can be filled.

## 1. Normalization and the hollow projection

An affine lattice basis change reduces the problem to the integer lattice. Write $w=w(K)>0$, $C=K-K$, and $C^\circ=\{u: u\cdot c\le1\ (c\in C)\}$. The gauge of $C$ is $\|v\|_C=\min\{t\ge0:v\in tC\}=h_{C^\circ}(v)$, where $h$ denotes the support function. The last identity follows by separating a boundary point from the exterior of a dilation. Put
$$
 \lambda=\min_{0\ne v\in\mathbb Z^3}\|v\|_C,\quad
 x=w\lambda,\quad s=w-x,\quad B=wC^\circ .
$$
The minima exist since the bodies are bounded with the origin in their interiors. A shortest $v$ is primitive. Complete it to an integer basis of determinant $\pm1$ (the Euclidean algorithm), and use that basis so $v=e_3$. Dual coordinates use the transpose pairing. The width is the minimum of $h_C(u)$ at nonzero integer $u$. Consequently neither $\lambda C$ nor $B$ has a nonzero interior integer point. Translates of half of either body by integer vectors have disjoint interiors, since an interior overlap gives a nonzero integer interior difference. Integration over a unit cell gives volumes at most $8$ for the full bodies. This is the packing proof of Minkowski's first theorem.

We use the **published three-dimensional symmetric Mahler inequality** $|C||C^\circ|\ge32/3$, valid for every origin-symmetric convex body. Hence
$$
  (32/3)x^3\le |\lambda C||B|\le 8|B|,\qquad x^3\le6.
  \tag{1}
$$
No equality classification or stability constant is required. [Iriyeh–Shibata, Duke Math. J. 169 (2020), Theorem 1.1](https://arxiv.org/abs/1706.01749) · [Fradelizi–Hubard–Meyer–Roldán-Pensado–Zvavitch, American Journal of Mathematics, Theorem 1](https://arxiv.org/abs/1904.10765)

It suffices to rule out $w\ge R$. By (1), $\lambda=x/w<1$. Write $P=\pi K$, where $\pi$ drops the last coordinate. Some vertical chord above $y_*\in P$ has length $1/\lambda$, since $e_3/\lambda\in K-K$. Let
$$
             T=(1-\lambda)P+\lambda y_* .
$$
For $y\in\operatorname{int}T$, its preimage point in $\operatorname{int}P$ lifts to an interior point of $K$. Indeed, fix an interior point of $K$ and extend the segment from its projection through the desired point a little further inside $P$, then lift the far endpoint and interpolate. Interpolating the interior point above the preimage with both chord endpoints puts a **closed** vertical segment of length one above $y$ inside $\operatorname{int}K$. Thus $T$ is hollow. Every nonzero planar integer covector lifts to a three-dimensional one, giving $w(T)\ge (1-\lambda)w=s$. Directly from polarity,
$$
 Q=B\cap\{z=0\}=w(P-P)^\circ=s(T-T)^\circ,\qquad h_B(e_3)=x .
 \tag{2}
$$
The planar polars in (2) use the ordinary pairing in the quotient coordinates.

## 2. The single-layer volume bound

Set $A=|Q|_2/4$. Since $B/2$ packs, the central section $Q/2$ packs in its integer plane, because an overlap of relative interiors would be an interior overlap in space. Thus $A\le1$. If $1\le x<2$, the volume of $B/2$ satisfies
$$
       |B|/8\le 1-(2-x)(1-A).
       \tag{3}
$$
In a unit torus cell use heights $[-1/2,1/2)$. At $|z|<1-x/2$ only translates with vertical shift zero can contribute. Their covered area fraction equals the area of that section of $B/2$, at most $A$. Indeed the midpoint sum of the sections at $z,-z$ lies in the central section, and the two sections are negatives. For completeness, any planar convex set $U$ of positive area satisfies $|(U-U)/2|\ge|U|$: translate its height interval to $[-a,a]$, and at height $t$ take the half-difference of the horizontal intervals at $t,-t$. Its length is the arithmetic mean of their lengths. Integrate in $t$. Zero-area sections satisfy the conclusion directly. On the other heights the packing covers fraction at most one. Integrating gives (3). Boundary planes have zero volume. From (1),
$$
       x^3\le6[1-(2-x)(1-A)].
       \tag{4}
$$

## 3. Planar geometry needed for (2)

The following development includes the planar facts used in the proof. The contact-triangle coordinates are due to Averkov and Wagner. The additional estimate needed here is an **upper bound on polar area for an arbitrary hollow subset** of a wide contact triangle. [Averkov–Wagner, §§3–5](https://arxiv.org/abs/1003.4365) · [Hurkens, original planar bound](https://www.sciencedirect.com/science/article/pii/002437959090010A)

### 3.1. Enclosing a wide hollow body

A planar hollow convex body of width greater than two lies in a bounded maximal hollow polygon $M$. To see existence, use inclusion on closed convex hollow supersets. The closure of the union of a chain is hollow. If an integer point were interior to that closure, one could choose a small triangle enclosing it strictly with vertices in the union, by approximation and convexity. A single chain member would then contain the whole triangle. Zorn's lemma gives a maximal closed set. An unbounded such set contains from every interior point a ray of a common direction $v$: take a sequence tending to infinity, pass to a limiting unit direction, and use convexity and closedness. Its interior contains the sweep of the original interior along that ray. In a rational direction an integer primitive normal has projection width greater than two, so its open projected interval contains an integer. The corresponding lattice line has points arbitrarily far along the ray. In an irrational direction even a swept open disk meets the lattice, by density of irrational rotation on the circle. Explicitly, intersect the ray with successive integer coordinate lines. The other coordinates modulo one advance by an irrational step. Pigeonholing the first $N+1$ multiples gives a nonzero step modulo one of absolute size at most $1/N$, whose successive forward multiples form a $1/N$-net before one revolution, in either orientation. The same holds for every tail. Both cases contradict hollowness.

Enclose $M$ strictly in a large box. For each of the finitely many integer points in the box choose a containing halfplane for $M$ excluding that point from its open halfplane, by separation. Their intersection with the box is a hollow polygon containing $M$, hence equals $M$. If an edge had no integer point in its relative interior, move just its supporting line out by a sufficiently small distance. Old lattice points on its endpoints remain excluded from the interior by the adjacent edges, and finitely many lattice points in the box suffice to control new ones. This would strictly enlarge $M$, so every edge has a relative interior contact. Chords between relative interior contacts on distinct edges are interior except at their endpoints. Two contacts of equal parity are therefore impossible. There are three or four edges.

An integer triangle with no integer points other than its vertices is unimodular: a nontrivial lattice class in the half-open fundamental parallelogram of its two edge vectors would give another point in the triangle, after reflection in the parallelogram center if needed. Four relative interior contacts on a quadrilateral form an empty integer quadrilateral. Its diagonal triangulates it into two unimodular triangles. Its primitive diagonal can be taken from $0$ to $e_1$ in lattice coordinates. The other vertices are $(a,1),(b,-1)$; their segment crosses the open diagonal, so $a+b=1$. The four vertices thus form a unimodular parallelogram.

Any hollow body containing a unimodular parallelogram has width at most two. Normalize the parallelogram to the unit square. Write its left, right, top and bottom protrusions as $a,b,c,d\ge0$, with extreme points $(-a,l),(1+b,r),(t,1+c),(u,-d)$, all four offset parameters $l,r,t,u\in[0,1]$. A point outside the square in two coordinate directions would put the intervening corner in the interior of its hull with the square. For zero protrusions choose a point on the respective square edge. The corner conditions give
$$
 ac\le(1-l)t,\quad ad\le lu,\quad
 bc\le(1-r)(1-t),\quad bd\le r(1-u).
$$
For example, the segment joining the left and top extremes cannot cross $x=0$ above height one if $a>0$, by hollowness. For $c+d>0$ these inequalities imply
$$
 a\le \frac{1}{c/t+d/u}\le\frac{ct+du}{(c+d)^2},
 \quad b\le\frac{c(1-t)+d(1-u)}{(c+d)^2}.
$$
The second inequality is Cauchy–Schwarz. For zero denominators add $\epsilon>0$ to $t,u,1-t,1-u$ in the estimates and pass to the limit. Thus $(a+b)(c+d)\le1$, also true when $c=d=0$. One coordinate width is at most two.

### 3.2. Coordinates of an enclosing triangle

We may now take $M=\operatorname{conv}(q_0,q_1,q_2)$. Choose one relative interior integer point $p_i$ opposite each $q_i$. Their triangle is empty and unimodular, by the chord argument. With subscripts modulo three write
$$
 p_i=(1-t_i)q_{i+1}+t_iq_{i+2},\qquad 0<t_i<1.
$$
None of $r_i=p_{i+1}+p_{i+2}-p_i$ lies in $M$, since otherwise $M$ contains a unimodular parallelogram. For facet $i$, $r_i$ has strictly positive $q_i$-coordinate, whereas $r_{i+1},r_{i+2}$ average to $p_i$. At most one is strictly excluded there. All three must be excluded, so the facet-to-excluded-point assignment is a fixed-point-free permutation on three symbols, hence cyclic. The $q_i$-coordinate of $r_{i+2}$ is $t_{i+1}+t_{i+2}-1$. Thus all pair sums exceed one, or all are below one. Reversing cyclic order replaces the parameters by permuted complements. Choose the former orientation.

Let $D=t_0t_1t_2+\prod_i(1-t_i)=1-\sum_i t_i+\sum_{i<j}t_it_j$. Write $f_i$ for barycentric coordinate $i$ of the unimodular contact triangle. Its linear part is a nonzero integer covector. For clarity, if $V_{ji}=f_i(q_j)$ then $V$ is the inverse of the matrix with rows $(0,1-t_0,t_0),(t_1,0,1-t_1),(1-t_2,t_2,0)$, whose determinant is $D$. Direct multiplication gives the rows $D(V_{1*}-V_{0*}),D(V_{2*}-V_{1*}),D(V_{0*}-V_{2*})$ as
$$
 \begin{pmatrix}
 1-t_1&-t_0&t_0+t_1-1\\
 t_1+t_2-1&1-t_2&-t_1\\
 -t_2&t_0+t_2-1&1-t_0
 \end{pmatrix}.
$$
In particular, $f_i$ is smallest at $q_i$, and its two gaps above this minimum are $(1-t_{i+1})/D$ and $t_{i-1}/D$, in ascending order. The area of $M$ is $1/(2D)$ by the affine determinant. If $w(T)\ge s>2$, the preceding three widths give $sD\le m=\min_i t_i$.

If $m\le1/2$, the other two parameters exceed $1-m$. With $m$ fixed, $D$ increases in each of the other parameters in that range, by the pair-sum condition, so $D\ge D(m,1-m,1-m)=m(1-m)$. This would give $s\le2$. Thus $m>1/2$. Write the parameters in increasing order as $m,m+a,m+b$, and set $p=a+b$. Then
$$
 D=d(m)+(2m-1)p+ab,\qquad d(m)=1/4+3(m-1/2)^2.
 \tag{5}
$$
In particular $s\le m/d(m)\le H=1+2/\sqrt3$, since $d(m)/m=3m-3+1/m\ge2\sqrt3-3$. This proves the planar bound used here from the contact geometry.

### 3.3. Recovering a triangle inside the actual projection

Choose $z_i\in T$ minimizing $f_i$. Since the oscillation of $f_i$ on $T$ is at least $s$ and its maximum is at most the maximum on $M$, the $M$-barycentric weight of $z_i$ away from $q_i$ is at most
$$
          e_i=\frac{t_{i-1}-sD}{1-t_{i+1}}.
$$
Indeed each unit of that weight costs at least the smaller gap just computed. Let $Z$ be the matrix of the three rows of barycentric weights. The matrix $L=I-Z$ has zero row sums, nonnegative diagonal and nonpositive off-diagonal entries. Each diagonal entry dominates the magnitude of every off-diagonal entry in its row. Thus its three principal two-by-two minors are nonnegative and its determinant vanishes. Expanding $\det(I-L)$ gives $\det Z\ge1-\operatorname{tr}L\ge1-\sum_i e_i$. When that lower bound is positive, the triangle $N=\operatorname{conv}(z_0,z_1,z_2)\subset T$ has area at least $(1-\sum_i e_i)/(2D)$.

For any planar triangle $N$, $|(N-N)^\circ|=3/(2|N|)$. For the coordinate unit triangle its polar difference body has inequalities $|u_1|,|u_2|,|u_1-u_2|\le1$, cutting two triangles of area $1/2$ from a square of area four. A linear change multiplies primal and polar areas by reciprocal determinants. By inclusion and (2) we have
$$
            A\le\min\left(1,\frac{3 m s}{4(1-\sum_i e_i)}\right)
            \quad\text{if }\sum_i e_i<1 ,
            \tag{6}
$$
using $sD\le m$. This is where the proof uses the size of the polar section in addition to the planar width bound.

## 4. Exact arithmetic and conclusion

Use the rational outward endpoints $X=1817121/10^6>\sqrt[3]6$, $S=2154701/10^6>H$. If $w\ge R$, then $s\ge R-X>2$, so §3 applies and $s\le H<S$. Also $x\ge R-S>\sqrt2$ and $x<2$, as required for (3).

Here is the arithmetic test for a closed box $[l,h]\times[j,k]$ in the $(s,m)$ plane. Let $q$ be the maximum of $u-l d(u)$ on $[j,k]$. This concave quadratic peaks at $1/2+1/(6l)$, clamped to the interval. Discard if $q<0$, by (5), or if $R-h>X$. Otherwise, for $j>1/2$, define
$$
 P_0=\frac{q}{l(2j-1)},\quad g=1-k-P_0,\quad
 E=\frac{3q+\max(0,1-3l(2j-1))P_0}{g}.
$$
Use $E$ only for $g>0$. Indeed $p\le P_0$ by (5), every $1-t_i\ge g$, and
$$
 \sum_i(t_{i-1}-sD)=3m+p-3sD
 \le 3q+[1-3s(2m-1)]p .
$$
Thus when $E<1$, $A\le U=\min(1,3kh/[4(1-E)])$ by (6). Discard the box if, with $L_0=R-h$,
$$
            L_0^3>6[1-(2-L_0)(1-U)] .                 \tag{7}
$$
This contradicts (4), because $x\ge L_0>\sqrt2$ and the difference between the two sides is strictly increasing as a function of $L_0$ on that range, where its derivative is $3L_0^2-6(1-U)>0$.

Start with $[R-X,S]\times[1/2,1]$. For an undiscarded box bisect the first interval if $4(h-l)\ge k-j$, and the second otherwise. The accompanying verifier implements those rules with exact rational arithmetic. It visits **1,927 boxes** including the root and every discarded leaf, with no remaining boxes. Every split covers the parent, including its boundary. Hence there exists no body of width at least $R$. Taking the supremum gives the claimed uniform bound. The strict decimal consequence is $\mathrm{Flt}(3)<3.96444$.

Run `python3 -IBS r1_cert.py` from this directory. The script also checks both root brackets, the comparisons with the old bound and lower example, and the following obstruction.

## 5. What limits the estimate

Even if the shrunken projection is taken to be the entire enclosing triangle, the scalar inequalities used here allow $m=t_0=t_1=t_2=29/50$, $s=m/d(m)$, $x=9/5$. They give $A=3ms/4$, $x+s>3.95$, and strict slack in (4). These are feasible numbers for the inequalities, without any assertion that a hollow three-dimensional body realizes them. To reach $3.95$, one must use additional three-dimensional information. For example, (3) allows complete coverage at every height where two different layers can contribute. It does not test whether the shapes of the two sections actually permit that coverage.

## Appendix. The proposed planar diameter constraint

For $\alpha>0$, let $F_2(\alpha)$ be the supremum of widths of hollow planar bodies with $\lambda_1(T-T)\le\alpha$. The exact answer is
$$
 F_2(\alpha)=
 \begin{cases}
 (1-\alpha)^{-1},&0<\alpha\le1/2,\\
 \alpha/(1-3\alpha+3\alpha^2),&1/2\le\alpha\le1/\sqrt3,\\
 1+2/\sqrt3,&\alpha\ge1/\sqrt3 .
 \end{cases}
$$
This calculation is separate from the three-dimensional certificate.

For the first range, shrink the one-dimensional projection along a longest lattice chord just as in §1. The resulting hollow interval has length at most one. This gives $w(T)\le1/(1-\lambda_1(T-T))$. Equality at $\alpha$ is attained by the triangle with vertices $(0,0),(1/\alpha,0),(0,1/(1-\alpha))$. Its row at height one has length one and begins at zero, and no other positive integer row meets its interior. Each nonzero integer covector sees at least the smaller of the two leg lengths, also attained by a coordinate. The horizontal chord supplies the required upper bound on the minimum.

For the other ranges, width at most two is already sufficient, so take a maximal hollow triangle as in §3. Every nonzero integer displacement in the contact triangle's coordinates has the form $\sum k_i p_i$ with integers $\sum k_i=0$. Its barycentric displacement in the $q$-triangle has coordinates $t_{i+1}k_{i+1}+(1-t_{i-1})k_{i-1}$. The gauge in $M-M$ is the sum of the positive displacement coordinates, equivalently the largest absolute coordinate for three numbers of sum zero. Indeed a difference of two probability vectors has positive mass at most one, and every zero-sum vector of positive mass at most one is such a difference, by adding the same missing mass to its positive and negative parts. If all $k_i$ are nonzero, two have the same sign and their combined coordinate has magnitude at least $m$. If one vanishes the vector is a multiple of $p_{i+1}-p_i$, whose gauge is exactly $t_{i+1}$ from its three coordinates $t_{i+1},-(1-t_i),1-t_{i+1}-t_i$. Here all $t_i>1/2$. Consequently
$$
 \lambda_1(M-M)=m\le\lambda_1(T-T)\le\alpha .
$$
By (5), $w(T)\le m/d(m)$. The derivative of $m/d(m)$ has the sign of $1-3m^2$. This gives the two asserted upper bounds.

For attainment take every $t_i=t$ with $1/2<t\le1/\sqrt3$ and prescribe $p_0,p_1,p_2$ as the vertices of the standard integer triangle. The invertible contact matrix defines $M$. A lattice point has integer affine coordinates $k_i$ of sum one in the $p$-triangle. Its $q$-coordinates are the same linear combinations as above. If at least two $k_i$ are nonpositive, their combined coordinate is nonpositive. Otherwise either the lattice point is a contact or exactly one $k_j$ is negative and both others are positive and at most $-k_j$. The coordinate with coefficient $t$ on $k_j$ is then at most $(2t-1)k_j<0$. Hence $M$ is hollow.

For the standard triangle's difference hexagon $D_0$, the polar is its quarter turn $J D_0$, by the inequalities in §3.3. For a linear image $D'=L D_0$, the identity $L^{-T}J=JL/\det L$ gives $(D')^\circ=J D'/|\det L|$ as centrally symmetric sets. The quarter turn preserves the integer lattice. Thus for any triangle $M$, $w(M)=2|M|\lambda_1(M-M)$, and for this family $w(M)=t/d(t)$. Take $t=\min(\alpha,1/\sqrt3)$; the endpoint $1/2$ was handled by the right triangle. In particular the Hurkens triangle has $\lambda_1(T-T)=1/\sqrt3$. An upper constraint on its minimum above that threshold cannot improve its width bound.

## Checks on the other suggested routes

**The tetrahedron calculation.** For the coordinate three-simplex, its difference body is given by $\sum_i x_i^+\le1$ and $\sum_i x_i^-\le1$, where $x_i^-$ denotes the magnitude of the negative part. This follows by decomposing a vector into its positive and negative parts. The volume is $\sum_{k=0}^3\binom3k/[k!(3-k)!]=10/3$ by the eight orthants. The polar is given by $\max(0,u_1,u_2,u_3)-\min(0,u_1,u_2,u_3)\le1$. Where zero is the minimum the volume is one. Where a specified coordinate is the minimum $t\in[-1,0]$, each other coordinate ranges through $[t,t+1]$, also giving volume one. Ties are null, so the polar has volume four. The product is $40/3$ for all tetrahedra by affine invariance.

**Central symmetry does not halve the chord term.** The $\ell_1$ ball of radius $3/2$ centered at $(1/2,1/2,1/2)$ is hollow, because all integer points are at $\ell_1$ distance at least $3/2$ from the center. Its width is $3$ and its first difference-body minimum is $1/3$. Halving the chord term in the ACMS inequality would imply $3\le H+1/2$, contradicted by $H<5/2$. This body also has an exactly conical chord-length profile along a coordinate axis despite being centrally symmetric.

**Qualitative transference.** One can separately show that the supremum of $\lambda_1(C,\Lambda)\lambda_1(C^\circ,\Lambda^*)$ over all symmetric three-bodies and lattices is strictly below $\sqrt[3]6$. This argument supplies no numerical gap for the certificate. If a sequence approached $\sqrt[3]6$, rescale each body to first minimum one and send a triple of its points of maximum absolute determinant to the coordinate vectors, transforming the lattice with the body. The normalized body lies between the unit cross-polytope and the unit cube. The inner inclusion follows by symmetry and convexity, the outer one by replacing one column of the maximizing triple. The same inclusions hold for its polar. The primal lattice has no nonzero vector of Euclidean length less than $1/\sqrt3$. Its determinant is bounded below by $|C|/8\ge1/6$ by the packing proof of Minkowski's theorem, and above by $6$ since eventually the dual minimum exceeds one and the same packing argument gives $\det\Lambda^*\ge1/6$.

Mahler's lattice compactness criterion gives a convergent subsequence of lattice bases. The bodies also subconverge: their support functions are uniformly bounded and uniformly Lipschitz on the unit sphere. By Arzelà–Ascoli, a uniformly convergent subsequence is the support function of the intersection of its limiting supporting halfspaces. To see the latter, in any given direction select maximizing points of the bodies and take a converging subsequence of these points. Its limit satisfies all halfspaces and attains the limiting value in that direction. The common inscribed ball turns support-function convergence into multiplicative inner and outer inclusions with factors tending to one, so polars converge as well. The first minima converge: in converging basis coordinates only finitely many integer vectors can achieve a bounded gauge. In the limit equality must hold in (1), with the determinant factors for the dual lattices canceling. Thus Mahler's equality classification makes one of the two bodies a linear octahedron, and both half-bodies scaled by their respective first minima would lattice-pack with density one. The octahedron's optimal lattice-packing density is $18/19$, giving a contradiction. [Mahler, compactness theorem](https://carmamaths.org/resources/mahler/docs/087.pdf) · [Fradelizi et al., equality classification](https://arxiv.org/abs/1904.10765) · [Betke–Henk, octahedron entry](https://arxiv.org/abs/math/9909172)

## Reproduction

The rational certificate checks the scalar proof. The separate stress suite reconstructs geometric quantities from vertices, including the affine-lattice change for the Codenotti–Santos tetrahedron, and computes in the exact quadratic fields for the two irrational fixtures. It tests the named bodies, 2,400 randomized planar cases, 2,048 randomized rational prisms and pyramids, 64 additional perturbed tetrahedra, and four deliberate certificate corruptions. Sections 1–4 prove the universal statement. Run the scripts separately.

- `python3 -IBS r1_cert.py`
- `python3 -B r1_stress.py`

The final local runs both exited zero. Wall-clock times were 0.30 seconds for the certificate and 17.71 seconds for the stress suite.
