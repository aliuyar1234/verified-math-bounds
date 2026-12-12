# Small weighted drawings cannot force ten colors

[Pokutta's criterion, Theorem 12 in the live article](https://lemmata.iol.berlin/three-space-color-bounds) compares the minimum monochromatic edge weight $M$ in a nine-label assignment with $\sum w_eD(r_e)$, where
\[
 D(r)=\begin{cases}
 (7/12)(1/r-1),&0<r\le1,\\
 (3/4)(1-1/r),&r\ge1 .
 \end{cases}
\]
The strict inequality $M>\sum w_e D(r_e)$ would force at least ten colors in ordinary three-space. We show that **no drawing on at most 14 vertices satisfies it**, allowing arbitrary real coordinates and nonnegative real weights. This is an obstruction to a method, not an upper bound on the chromatic number. The accompanying [checker](weighted_check.py) uses exact rational arithmetic, positive matrices, polynomial subdivision and a short graph enumeration.

Merge coincident vertices, pooling edge weights. Positive lengths of the original edges preclude a loop at such a merger, and any assignment lifts with the same cost. Fill in missing edges with weight zero. Let $F(P)=\sum_{x<y} D(|x-y|)$ on any finite set of distinct points, using any ordering.

## 1. Geometric estimate

For $m$ points and $b,t>0$, set
\[
 s(r)=D(r)-a-b\,{\sin(tr)\over tr},\qquad
 B_m(a,b)=\tfrac12\left[m(m-1)a-mb\right].
\]
The sinc matrix is positive semidefinite because it averages the rank-one matrices of plane waves of frequency $t$ over the unit sphere. Summing all entries gives
\[
 F(P)\ge B_m(a,b)+\sum_{x<y}s(|x-y|).
\]
Use the two following parameter choices, with decimals denoting exact rationals.

| choice | $a$ | $b$ | $t$ |
|---|---:|---:|---:|
| I | 0.1931 | 0.893 | 4.4 |
| II | 0.1979 | 0.92555 | 4.32 |

For both choices $s\ge0$. At choice I we also have
\[
\begin{array}{ll}
 s(r)\ge .078(1-r^2)^2 & (r\le1),\\
 s(r)\ge .091(r^2-1)&(1\le r\le1.3),\\
 D(r)+s(r)\ge .23 &(r\ge1.3).
\end{array}
\]
At choice II we have
\[
 s(r)\ge .095(r^2-1)\quad(1\le r\le1.3),\qquad
 s(r)\ge .047+.095(2-r^2)\quad(r\ge1.3).
\]

To verify each inequality up to $r=3$ multiply by $r$. On either side of 1 the only nonpolynomial term is $-(b/t)\sin(tr)$. Use its Taylor polynomial through degree 72 and subtract $(b/t)(t r_{\max})^{73}/73!$, a valid uniform debit by the derivative bound on real sine. Convert exactly on each interval to Bernstein form and subdivide as needed until every coefficient is nonnegative. At $r\ge3$ use $D\ge1/2$ and $\sin(tr)\le1$. The last quadratic charge is then negative. The checker verifies these comparisons.

### Seven points cost at least one

Suppose $F(P)<1$ for seven points. Call a pair long if $r\ge1.3$. At choice I the total residual is below $P_0=1-B_7=0.0704$. Since five long pairs would give $F(P)+\sum s\ge5\cdot .23>1+P_0$, the long-pair graph has at most four edges.

There is no subset of five with every pair short. Otherwise take a nonzero affine dependence $z$ of these five points in three-space and normalize by $\sum z_i^2=1$. Thus $\sum z_i=0$ and $\sum z_i x_i=0$. Expanding squared distances gives
\[
 1=2\sum_{i<j}(r_{ij}^2-1)z_i z_j.
\]
Let $X$ be the sum of $(1-r_{ij}^2)^2$ over distances below 1 among these five and let $Y$ be the sum of $r_{ij}^2-1$ over distances above 1. The favorable terms below 1 contribute at most $\sqrt X$, by Cauchy–Schwarz and $2\sqrt{(\sum_{z_i>0}z_i^2)(\sum_{z_j<0}z_j^2)}\le1$. For same-sign products $z_i z_j>0$, the other three coordinates have sum $-(z_i+z_j)$. Thus
\[
 1\ge z_i^2+z_j^2+(z_i+z_j)^2/3\ge (10/3)z_i z_j.
\]
Consequently $1\le\sqrt X+3Y/5$. But then the residual on these five is at least
\[
 .078 X+.091Y
 \ge \min_{x\in\mathbb R}\left[.078x^2+\tfrac53(.091)(1-x)\right]>P_0.
\]
This is impossible.

Every graph on seven vertices with at most four edges and no independent five has two disjoint edges forming an induced matching. The checker tries all $\sum_{k=0}^4\binom{21}k=7547$ possibilities. For these two long edges of lengths $r_1,r_2$, all four cross lengths are short. Write $Y'$ for the sum of their positive squared surpluses over 1. The sum of the four cross squared lengths is $r_1^2+r_2^2$ plus four times the squared distance between the two edge midpoints. Hence $r_1^2+r_2^2\le4+Y'$. At choice II these six edges alone have total residual at least
\[
 2(.047)+.095(4-r_1^2-r_2^2+Y')\ge .094>1-B_7.
\]
This final contradiction gives $F(P)\ge1$.

## 2. Arbitrary weights through order 13

For $n\le9$ use distinct labels. For $10\le n\le13$ greedily choose $k=n-9$ disjoint pairs, taking at every step a least-weight remaining pair. Use one fresh label for each pair and each leftover singleton. The cost is $\sum_{i=1}^{k} a_i$, where $0=a_0\le a_1\le\cdots\le a_k$ are the successive weights. Let $P_i$ be the remaining $n-2i$ vertices just before choosing pair $i+1$. Then
\[
 \sum_e w_eD(r_e)\ \ge\ \sum_{i=0}^{k-1}(a_{i+1}-a_i)F(P_i).
\]
Indeed each edge is charged at most its weight times $D$, since it survives an initial segment of the rounds. At each step $F(P_i)\ge k-i$ by choice I or, when seven vertices remain, by the sharper seven-point argument. The checker verifies the ten required comparisons. Telescoping now gives the claimed cost bound. This particular greedy rule stops at 13 because the next case would require at least one on a final six-point set, which is false for a regular octahedron of edge one. Its sum is $9(1-1/\sqrt2)/4<1$.


## 3. Fourteen vertices

We will prove in Section 4 that for **any eight points** $P$ and any triple $T\subset P$,
\[
 F(P)\ge 2,\qquad F(P)-\tfrac12 F(T)\ge \tfrac32. \tag{1}
\]
First consider using six colors on these eight points. We can group two disjoint pairs, or group one triple, and use fresh labels elsewhere. Let $m$ be the cheapest of these options. We claim the cost of the weighted drawing on these points covers $m$. The case $m=0$ is immediate. Otherwise divide all weights by $m$. Now the weights of any two disjoint edges sum to at least 1, and so do the weights of any triangle.

Choose a cheapest edge $ab$ of weight $c$. If $c\ge1/2$, (1) gives the result. Otherwise write $S=P\setminus\{a,b\}$ and let $u,v$ be the respective minimum weights from $a,b$ to $S$. Both are at least $c$. Edges internal to $S$ have weight at least $1-c$.

* If $u+v\ge1$, choose $c\le U\le u$, $c\le V\le v$, $U+V=1$. The drawing cost is at least
\[
 c F(P)+(U-c)F(S\cup\{a\})+(V-c)F(S\cup\{b\})
 \ge 2c+(U-c)+(V-c)=1 .
\]
The three coefficients add up to $1-c$ on internal edges of $S$.
* Otherwise, the minimizing neighbors for $a,b$ coincide at some $y$ by the disjoint-edge condition. Swap $a,b$ if needed so $c\le u\le v$. Then $c+u+v\ge1$. On the triangle $aby$ use weights $c,u,v$. From $a$ to $S\setminus\{y\}$ use $1-v$ and from $b$ use $1-u$. Keep $1-c$ on internal edges of $S$. All are lower bounds for the actual weights. The resulting cost is affine in $(c,u,v)$, which is a convex combination of
\[
 (0,0,1),\quad (0,1/2,1/2),\quad (1/2,1/2,1/2),\quad(1/3,1/3,1/3)
\]
with respective coefficients $v-u,\,2(u-c),\,2(c+u+v-1),\,3(1-u-v)$. At the first three corners use the preceding case with $U=u,V=v$. At the last corner the cost is exactly $\tfrac23(F(P)-\tfrac12 F(\{a,b,y\}))\ge1$.

For fourteen points use the greedy rule only for three pairs, with weights $a_1,a_2,a_3$. On the final eight points $P_3$ solve the six-label problem just considered, with residual weights $w_e-a_3\ge0$. This uses at most **three** monochromatic edges there. The drawing cost is at least
\[
 \sum_{i=0}^2(a_{i+1}-a_i)F(P_i)+
 \sum_{e\subset P_3}(w_e-a_3)D(r_e).
\]
At orders $14,12,10$ choice I gives at least $6,5,4$ respectively. The first sum thus pays for $a_1+a_2+a_3+3a_3$. This covers even the extra edge arising if the last step uses a triple. The residual sum covers the corresponding residual coloring cost as proved above.

## 4. Eight-point geometry by triples

The [eight-point data](weight8.json) have two cases. In case 0 all vertices have type zero. In case 1 mark the three vertices of $T$ as type one, leaving five of type zero. Give an edge weight $w=1$ unless both ends have type one, in which case $w=1/2$. For both cases let $d$ be the positive integer denominator in the data.

Use knots
\[
 .5,\quad .81,\quad 1,\quad 1.28,\quad 1.62,\quad 2.11,\quad 2.6 .
\]
For length $r$ within the closed range and endpoint type $j$, let $b(r,j)$ be the unit basis vector indexed by $(j,r)$ at a knot, interpolated linearly between consecutive knots. Outside the knot range take $b=0$. At an ordered pair $i,j$ of vertices write $b_{ij}=b(r_{ij},\mathrm{type}(j))$. For each root type and each $l=1,\ldots,4$ use the corresponding symmetric matrix from **blocks**, divided by $d$, denoted by $H_{i,l}$ at root $i$. They are positive definite by exact fraction-free elimination.

On any three vertices, let $h$ count the type-one vertices. The [checker](weight8_check.py) proves the following inequality for all triangles including straight ones, with $a_h$ taken from **a** divided by $d$.
\[
 \sum_{\{i,j\}} w_{ij}D(r_{ij})-
 \sum_i\sum_{l=1}^4\left[
 P_l(\cos\angle jik)\, b_{ij}^T H_{i,l} b_{ik}
 +\frac{b_{ij}^T H_{i,l} b_{ij}+ b_{ik}^T H_{i,l} b_{ik}}{12}
 \right]\ \ge\ a_h . \tag{2}
\]
Here $j,k$ are the other two vertices at each root. In the sum of (2) over all triples, each ordered pair occurs in six triangles, so each diagonal term contributes with total coefficient $1/2$. Every cross term at a root occurs once per unordered pair of its other vertices. For each fixed $i,l$ the total in brackets therefore gives one half the sum of all entries of the matrix
\[
 \left[P_l(\widehat{x_j-x_i}\cdot\widehat{x_k-x_i})\,
           b_{ij}^T H_{i,l} b_{ik}\right]_{j,k\ne i}.
\]
It is positive semidefinite by the addition theorem for real spherical harmonics on $S^2$ and the Gram matrix of tensor products. Its entries sum to a nonnegative number. Each edge occurs in six triangles. The counts by $h$ are $(56)$ or $(10,30,15,1)$, respectively. After division by six the two certified right sides are $300000001/150000000$ and $9000625009/6000000000$, proving (1).

### Verifying a continuum of triangles

Cap each side at $5.2$. This preserves the triangle inequalities and can only reduce the left of (2). In fact each changed side has zero vector before and after capping. At the opposite vertex at least one incident side exceeds $2.6$ and stays above it, so its cross term vanishes too. Diagonals do not change and $D$ increases on that range.

Index lengths in thousandths as $x_0,x_1,x_2$, opposite the corresponding vertices. Split at all the indicated knots including the kink at 1. Use both extensions at a jump of $b$. Sort vertices within each type to remove permutational duplications. With $J$ the least common multiple of the knot spacings in thousandths, multiply the difference in (2) by
\[
 12\cdot128\,J^2 d\,(x_0x_1x_2)^4 .
\]
This is positive for positive sides. The law of cosines and the polynomials $8P_l$ give an integer polynomial of total degree at most 14. End faces with a zero side are checked only after clearing denominators. A direct rational evaluation by the three-term recurrence independently tests the polynomial expansion at the midpoint of each box.

On each product box first try the tensor Bernstein coefficients, using the identity $u^k=\sum_i\binom ik B_{i,n}(u)/\binom nk$ on $[0,1]$. Each axis conversion allows a common positive scale. If all coefficients are nonnegative, the entire box passes. Discard boxes disjoint from the triangle domain and handle a single intersection point directly. Otherwise intersect the box with the three triangle half-spaces. Enumerate vertices by solving triples of boundary planes with independent normals, retaining exactly the feasible intersections. Cone from one vertex to the opposite facets. Each such facet is triangulated by a fan on its planar convex hull, projecting away a coordinate with nonzero normal. This covers the clipped polytope since rays from the apex eventually meet an opposite facet, with boundary points included by closure. Also check the sum of the sixfold tetrahedral volumes. Independently compute this quantity by subtracting three regions $x_i>x_j+x_k$ from the box. They have disjoint interiors. After reflections and translation each is a nonnegative orthant cut by $\sum t_i<b$ and $t_i\le L_i$ with $L_i$ the box lengths. Inclusion-exclusion gives sixfold volume $\sum_S(-1)^{|S|}(b-\sum_{i\in S}L_i)_+^3$.

Homogenize the polynomial to its total degree with an extra coordinate. Substitute the four tetrahedron vertices, each prefixed by 1, as columns of the variable change to barycentric coordinates. The checker reduces this matrix to the identity by elementary row operations, applying each inverse substitution to the polynomial and clearing denominators only by positive factors. It tests agreement at barycentric weights $(1,2,3,4)/10$. Nonnegative coefficients suffice for nonnegativity on the simplex. Otherwise bisect its longest edge, recompute both child polynomials by the binomial theorem and repeat. Each substitution has the form $z_i\gets z_i/2,\ z_j\gets z_j+z_i/2$ or its reverse, scaled by a common $2^n$ at degree $n$. An unresolved leaf fails the check. The replay succeeds at 194 and 1,068 certified pieces, respectively. All arithmetic here uses the Python standard library.
