# Unit chords on the unit two-sphere

Write $\sigma$ for surface probability on $S^2$. A class is independent if no pair in it has dot product $1/2$. Let $m_1(S^2)$ be the supremum of its possible measurable areas. The unconditional density calculations here give
\[
  0.236780515 < 2-\frac9{2\pi}\arccos(1/3)
        \ \le\ m_1(S^2)\ \le\ \frac{2463}{10000}=0.2463.
\]
Thus an upper bound below $1/6$ is impossible. The other results of this note distinguish feasibility of a relaxation from existence of a coloring. For a separate obstruction to actual colorings by separated pieces see [the cover theorem](SPHERE_COVERS.md).

The stronger upper bound uses [symmetric triple moments](BISPECTRUM.md) and is checked by [two](bispectrum_check.py) [programs](bispectrum_replay.py) on the same integer [certificate](sphere_triples.json). Section 2 below gives the simpler two-point bound and the notation used in the triple proof.

## 1. Independent regions with explicit area

Even three **open** caps of angular radius $\pi/6$ with centers at longitudes $0,2\pi/3,4\pi/3$ on the equator suffice to show $m_1>1/5$. The spherical triangle inequality makes within-cap angles strictly below $\pi/3$ and between-cap angles strictly above it. The covered fraction is $\frac32(1-\sqrt{3}/2)>1/5$.

For a larger region take a regular tetrahedron with unit directions $v_i=(\pm1,\pm1,\pm1)/\sqrt3$ whose three signs have positive product. For each vertex $i$ define
\[
 n_{ij}=\frac{v_i-v_j}{|v_i-v_j|},\qquad
 A_i=\{x\in S^2:\ x\cdot n_{ij}>1/2\ \text{for all }j\ne i\}.
\]
If $x\in A_i$ and $y\in A_j$, then $(x-y)\cdot n_{ij}>1$. These four open patches are disjoint and separated across labels $i$ by more than a unit chord for every individual pair.

Fix $i$. The three normals, say $a,b,c$, are unit and have mutual dot product $1/2$ by the explicit coordinates. The closed patch with weak inequalities is a spherical Reuleaux triangle. To verify the boundary description, on $a\cdot x=1/2$ write $x=a/2+(\sqrt3/2)w$ with $w$ a unit tangent direction. The directions $w_b,w_c$ of $b,c$ enclose angle $\theta=\arccos(1/3)<\pi/2$. The remaining inequalities require $w\cdot w_b,w\cdot w_c\ge1/3$, giving precisely the short subarc between them. The other sides follow by symmetry. The patch lies in an open hemisphere, is geodesically convex and has nonempty interior, for instance in direction $a+b+c$.

For $y$ in the open patch, minimize $x\cdot y$ on the closed patch. The antipode is excluded, so a minimum lies on the boundary. On the displayed arc, if the tangential component of $y$ is nonzero, a possible interior minimum of the linear functional of $w$ points opposite that component. Then $b\cdot y\le (a\cdot y)/2\le1/2$ since $w\cdot w_b>0$, impossible. If the component vanishes the functional is constant on the arc. In either case it suffices to test the endpoints. All three vertices have dot product strictly above $1/2$ with $y$. This proves independence inside each patch. Open inequalities are important.

Each side has length $\sqrt3\,\theta/2$ and inward geodesic curvature $\cot(\pi/3)=1/\sqrt3$. This curvature follows by differentiating the small-circle parametrization by arclength and removing the normal component. At a vertex the two inward tangent-plane normals make angle $\theta$, so the exterior turn is $\theta$. Gauss–Bonnet on the unit sphere gives area $2\pi-3\theta-3\theta/2$ for the patch. Its boundary has zero area. Multiplying by $4/(4\pi)$ gives the stated lower bound. The checker uses $\theta=2\arctan(1/\sqrt2)$, Machin's formula and alternating series. It also checks the strict upper enclosure $0.236780516$ for this particular construction.

## 2. A spectral upper bound for one class

For a measurable independent set of positive area $\delta$ we may take a Borel core of equal area. Write $X$ for its indicator. Rotate a pair of unit vectors at dot product $x$ by a common Haar-uniform orthogonal transformation $g$. Set
\[
 f(x)=\delta^{-1}\mathbb E[X(gu)X(gv)]
     =\sum_{\ell\ge0}a_\ell P_\ell(x),\qquad
 a_\ell=\|\Pi_\ell X\|_2^2/\delta .
\]
Here $\Pi_\ell$ projects onto degree-$\ell$ spherical harmonics with respect to $\sigma$ and $P_\ell(1)=1$. This is the [spherical harmonic addition theorem](https://dlmf.nist.gov/14.30#E9) applied after rotation, or equivalently the eigenvalue formula for averaging on a latitude. The result holds at every prescribed $x$ by $L^2$ approximation since each endpoint is uniform. In particular $a_\ell\ge0$, $\sum a_\ell=1$, $a_0=\delta$, $f(1/2)=0$, and $|P_\ell(x)|\le1$.

The [spherical upper certificate](sphere_upper.json) uses integer data. Each configuration gives points $p_i=(x_i,y_i,z_i)/q_i$ exactly on $S^2$, and a Boolean inequality
\[
 b+\sum_i r_i u_i+\sum_{j<i}w_{ij}u_i u_j\ge0
 \qquad(u\in\{0,1\}^n)
\]
with $b\ge0$. Check every possible assignment. Suppose $\delta\ge U=2577/10000$. Substitute $u_i=X(gp_i)$, average and divide by $\delta$. Increasing the constant from $b/\delta$ to $b/U$ preserves nonnegativity. Multiply by the recorded weight $v\ge0$ and sum. With common scale $D$, subtract these quantities from $DU+\lambda f(1/2)$. The result is a sum against $a_\ell$ of
\[
 W_\ell=K+\sum_d C_d P_\ell(d),
 \quad K=DU-\sum v\bigl(b/U+\sum_i r_i\bigr),
 \quad C_d=\lambda\,\mathbf1_{d=1/2}-\sum v\!\!\sum_{p_i\cdot p_j=d,\ j<i}\!\! w_{ij}.
\]
Absorb $d=1$ into $K$. Verifying $W_0\ge D$, $W_\ell\ge0$ for $\ell\ge1$ proves $D\delta\le\sum a_\ell W_\ell\le DU$. The assumption $\delta\ge U$ costs nothing.

### Checking every degree

[sphere_bound.py](sphere_bound.py) checks degrees 1 through 22,000 and all larger degrees. At $d=-1$ use $(-1)^\ell$. For $d=a/b$ strictly internal define the norm
\[
 N_d(p,q)^2=\frac{p^2+q^2-2dpq}{1-d^2}
 =q^2+\frac{(p-dq)^2}{1-d^2}.
\]
It dominates the absolute value of either entry. The Legendre step $(p,q)\mapsto(q,((2j+1)dq-jp)/(j+1))$ is nonexpanding, since the new second entry minus $dq$ is $j(dq-p)/(j+1)$. Use scale $R=10^{32}$, starting with $(R,\lfloor Rd\rfloor)$ and flooring the new entry once per step. Each floor has norm cost below $c=1+\lfloor\sqrt{b^2/(b^2-a^2)}\rfloor$. At degree $j$ the pair error is bounded by $jc$, including the initial floor. The verifier debits this error pointwise. After the last step the norm of the computed pair rounded up, plus $(j+1)c$, bounds all later exact values at scale $R$. The weighted absolute tail is less than $KR$. This calculation and the lower construction stand independently of any spatial transfer result.

## 3. What adding colors requires

The following construction of a relaxation averages the full labeled problem. Suppose there is a proper measurable $k$-coloring, and apply both a random rotation and a uniform permutation of the labels. Null changes do not affect any prescribed finite pattern after rotation, by uniform marginals. Let $f(x)$ now denote the probability of equal labels at dot product $x$. Its spectral weights are the sum of the **unnormalized** squared harmonic norms over colors. Again $f(1)=1$, $f(1/2)=0$ and all weights are nonnegative. Now
\[
 a_0=\sum_c \sigma(A_c)^2\ \ge\ 1/k.
\]
We even impose equality in the witnesses below. Unequal area colorings need not satisfy this extra restriction.

Select pole $p$ and a finite list of heights $z_i\in(-1,1)$, including the last height $1/2$. Write
\[
 y_i(\phi)=z_i p+\sqrt{1-z_i^2}\,(\cos\phi\,e_1+\sin\phi\,e_2),\quad
 x_{ij}(u)=z_i z_j+\sqrt{1-z_i^2}\sqrt{1-z_j^2}\,u
\]
where $u=\cos(\phi-\psi)$ and $p,e_1,e_2$ are an orthonormal frame. Let $F_i=f(z_i)$ and $H_{ij}(u)$ be the probability that the pole and the two endpoints have one common color. Write $T_m,Q_m$ for the cosine coefficient matrices of $f(x_{ij}(u))$ and $H_{ij}(u)$ with basis $\cos(m(\phi-\psi))$, i.e. Chebyshev polynomials in $u$. Reflection invariance permits this real convention. For just one color, divide the triple indicator expectation by $\delta$ and define $f$ as in Section 2. Projection of the latitude indicators onto the real circle harmonics gives $0\preceq Q_m\preceq T_m$, $Q_0-FF^\top\succeq0$, and zero $Q_m$ row at height $1/2$. This is the circle version of the occupied-center test.

For the coupled problem, condition on label 1 at the pole. Symmetry implies the probability of endpoint label 1 is $F_i$. The two endpoints have conditional same-label probability $f(x_{ij}(u))$, since the original event is invariant under relabeling. Denote this value by $f_*$ and abbreviate $H_{ij}(u)$ to $H$. Their joint label probabilities under the condition are
\[
\begin{array}{c|c}
\text{ordered labels} & \text{probability per ordered choice}\\ \hline
(1,1)&H\\
(1,b),\ b>1 &(F_i-H)/(k-1)\\
(b,1),\ b>1 &(F_j-H)/(k-1)\\
(b,b),\ b>1 &(f_*-H)/(k-1)\\
(b,c),\ b,c>1,\ b\ne c &(1-F_i-F_j-f_*+2H)/((k-1)(k-2)).
\end{array}
\]
They must be nonnegative and sum to one. The pole color is absent all along its unit-neighbor circle. If a third height $z_d$ equals $x_{ij}(u)$, then the all-equal probability agrees under every permutation of the three side parameters. A Gram matrix of three unit vectors determines their orbit under $O(3)$, including degenerate triangles.

The conditional joint covariance kernels are positive semidefinite. In the label directions there are three parts. The all-ones sum is deterministic. The distinguished-label part reduces to the covariance for label 1. The contrasts among the other $k-1$ labels have zero mean, are uncorrelated with label 1, and give the difference of the last two rows. Positivity on each circle frequency therefore requires
\[
 Q_m-\mathbf1_{m=0}FF^\top\succeq0,\qquad
 (k-1)T_m-kQ_m
  +\mathbf1_{m=0}(F\mathbf1^\top+\mathbf1F^\top-\mathbf1\mathbf1^\top)
 \succeq0 .
\]
For the contrast calculation multiply the difference by $(k-1)(k-2)>0$. These conditions imply $Q_m\preceq T_m$ as well, since $T_m-\mathbf1_{m=0}(F\mathbf1^\top+\mathbf1F^\top-\mathbf1\mathbf1^\top)$ is positive semidefinite by including the pole in the unconditional same-label Gram kernel and subtracting the pole vector from each latitude vector. Equivalently, the Gram matrix for the remaining labels sums to $T_m-Q_m$. The cosine coefficient convention scales the ordinary positive and negative complex frequencies by the same positive factor for $m>0$.

## 4. Exact feasible moment data

The [six-label data](sphere_six.json) and [five-label data](sphere_five.json) are rational feasible points of **this relaxation**. In the six-label case there are nine free latitudes and the forbidden latitude. The spectrum ends at degree 52 and $Q_m$ vanishes for $m>16$. The other case uses seven free latitudes, the forbidden one, degree 46 and $m\le14$.

* Store positive rational $t$ with $z=(1-3t^2)/(1+3t^2)$ and $\sqrt{1-z^2}=\sqrt3\,2t/(1+3t^2)$. All the dot products are affine polynomials in $u$ over the rationals. Each consecutive list of $Q$ coefficients corresponds to one lower-triangular shell pair, in row order, excluding the zero row.
* [sphere_check.py](sphere_check.py) forms $f$ in the power basis from the exact Legendre weights. It checks $f(1/2)=0$, $0\le f\le1$ everywhere, exact normalization, the spectrum and the chosen value of $a_0$. It forms each $H$ in the Chebyshev basis and checks $H_{ii}(1)=F_i$ and every required zero and permutation equality. These are 132 unordered triangle types in the six-label case. All five types of label probability are checked for every real $-1\le u\le1$, including shell pairs involving the forbidden circle.
* To check a polynomial on $[-1,1]$ one may first divide out a verified double root. Substitute $u=2v-1$. For a polynomial $\sum_j a_j v^j$ of degree $d$ the Bernstein coefficients are $\sum_{j\le i} a_j\binom ij/\binom dj$. The checker clears denominators and multiplies by $d!$. Nonnegative coefficients suffice, with exact de Casteljau subdivisions where needed.
* Recover $T_m$ by expanding $\cos^j\phi$ with the binomial theorem in complex exponentials and grouping equal absolute frequencies. Check both displayed matrices, dropping just the prescribed zero row of the first. Floor at scale $10^{17}$ and subtract the matrix size on the diagonal. The difference to the true scaled matrix is positive semidefinite by diagonal dominance. Fraction-free elimination certifies strict positivity of the reserved matrices. At all higher frequencies the contrast matrix is simply $(k-1)T_m\succeq0$, by the nonnegative Legendre expansion and the addition theorem. No untested Fourier tail or angle grid remains **within the selected latitudes**.

A full coloring would have to provide compatible moments for arbitrary choices of latitudes and all higher-order joint distributions. The two witnesses supply only the stated constraints. They do not define label functions, and in particular their finite spectral support is a modeling device. For example, a nonconstant indicator on the connected sphere cannot coincide almost everywhere with a finite spherical polynomial. Applying all Boolean triangle inequalities at arbitrarily small distances to a nonconstant finite spectrum would also fail by its quadratic behavior at zero angle. This is why the precise latitude restriction is part of the result.

## 5. An explicit eight-color upper bound

There is a cover by eight closed classes avoiding **every** Euclidean chord in
\[
  \left(\sqrt{2-2/\sqrt3},\sqrt{159048/123895}\right)
  \supset [23/25,1133/1000].
\]
This construction is useful as a check on possible obstructions. It also gives an everywhere Borel coloring by breaking ties in a fixed order.

Take $a=(4,7,-13)$ and its orbit of 24 sites under the group of determinant-one signed permutation matrices. Let $R$ be cyclic coordinate shift by one. Give the three sites $ga,gRa,gR^2a$ one color for each left coset of the subgroup generated by $R$. These eight triples partition the sites. For each point $x$ use the color of a site $b$ maximizing $x\cdot b$, retaining all maximizing colors for the closed cover.

By symmetry it suffices to study the cone of points for site $a$. It has inequalities $(a-b)\cdot x\ge0$ over the other sites. Every nonzero member has $a\cdot x>0$, since the sites span and sum to zero. The plane $a\cdot x=1$ therefore cuts out a bounded convex polygon, with interior by strict maximality at a positive multiple of $a$. Its vertex rays are exactly
\[
 (-3,11,-15),\quad (0,0,-1),\quad(1,1,-1),\quad(3,15,-11),\quad(11,3,-15).
\]
The [integer check](eight_check.py) enumerates intersecting pairs of bounding planes in both directions. The unit vectors along any two listed rays have dot product at least $1/\sqrt3$. All normalized nonnegative combinations inherit the bound by bilinearity and the triangle inequality. Hence the diameter of a single cell is at most the lower endpoint above.

For $b=Ra$ or $R^2a$ put $n=(a-b)/|a-b|$. Every normalized ray of the cell at $a$ satisfies $2n\cdot x\ge\sqrt{159048/123895}$, again checked by sign and squaring. This extends to the entire cell. The corresponding cell at $b$ satisfies the reversed, negative bound, by applying the same test to the inverse cyclic shift. The projection of the chord onto $n$ therefore bounds its length below by the upper endpoint above. This proves the claimed avoidance interval.

Eight is optimal in the separated disk tiling model when one inequality is strict or all junctions are trivalent, by the [tiling proof](TILING_PROOF.md). The latter case allows curved nonconvex tiles and equality on both kinds of boundary. For the other direction see the [six-color interval obstruction](SPHERE_INTERVAL.md) and the [five-color argument for the exact distance](FIVE_PROOF.md). The closed-cover and measurable versions of the problem have different hypotheses.
