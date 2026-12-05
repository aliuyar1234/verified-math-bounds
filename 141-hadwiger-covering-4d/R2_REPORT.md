# Round 2 · Illuminating convex bodies in dimensions four through eight

4 December 2026. **The general four-dimensional bound falls from 93 to 92.** Four lights cover neighborhoods of four sharp contacts, after which a slightly smaller cube needs only 88 skeleton boxes. The symmetric four-dimensional bound stays at 32.

A light is a direction in which a boundary point can move a positive distance into the interior. Write $H_n$ for the least universal upper bound on the number of lights, and $H_n^s$ for the centrally symmetric class. All new inequalities below are local research results. The cited mathematics and the analytic arguments are separate from the exact finite computations. No claim of publication priority or outside review is made.

| Dimension and class | Prymak–Shepelska 2020 | ABP 2025 tables | Gorodzha Prop. 3, evaluated here | Prymak Dec. 2026 | Local R1 | Best established in this report |
|---|---:|---:|---:|---:|---:|---:|
| 4 general | 96 | 96 | 351 | — | 93 | **92** |
| 4 symmetric | ≤96 by inclusion | 72 | 351 | 32 | 32 from Prymak | **32** |
| 5 general | 1,091 | 933 | 917 | — | 405 | **403** |
| 5 symmetric | ≤1,091 by inclusion | 305 | 917 | — | 234 | **233** |
| 6 general | 15,373 | 6,137 | 2,277 | — | 1,094 | **1,091** |
| 6 symmetric | ≤15,373 by inclusion | 1,292 | 2,277 | — | 965 | **724** |
| 7 general | — | 41,377 | 5,469 | — | — | **2,760** |
| 7 symmetric | — | 3,954 | 5,469 | — | — | **2,182** |
| 8 general | — | 284,096 | 12,811 | — | — | **6,780** |
| 8 symmetric | — | 9,370 | 12,811 | — | — | **6,130** |

**An important historical correction.** Zong's blocking-number comparison and Hadwiger's translative kissing bound already imply $H_n^s\le 3^n-1$, giving **242, 728, 2,186 and 6,560** for $n=5,6,7,8$. The equality characterization of Groemer and an antipodally paired greedy construction sharpen this elementary comparison to $3^n-3$ for $n\ge2$ (with the parallelotope handled by $2^n$). In particular R1's 965 was already above an older consequence. In dimensions six and seven the new cylinder argument saves two more lights relative to 726 and 2,184. The 2025 table alone would overstate the improvement. The general 7D and 8D figures of 2,767 and 6,794 in the brief were extrapolations, not theorems stated in the R1 file. [Wu, introduction and Corollary 16](https://doi.org/10.7153/mia-17-93) · [Talata on the kissing bound and equality](https://library.slmath.org/books/Book52/files/28talata.pdf) · [ABP, Theorem 1 and Tables 1–2](https://arxiv.org/abs/2404.00547)

## 1. Four dimensions

### Retreating four illuminated caps gives $H_4\le92$

Use an affine position $K\subset[0,1]^4$ with four axis-parallel unit chords and with at most one sharp exceptional contact per pair of facets. Here is the normalization. For $D=K-K$, maximize the absolute determinant of four rows of $D^\circ$. Successively choose extreme maximizing rows, preserving the determinant. Use the rows as coordinates and translate by the lower supports. Their widths are one. Replacing just row $i$ gives $|v_i|\le1$ for every $v\in D^\circ$, so $e_i\in D$ by polarity. Write $b_i-a_i=e_i$ for the four chords. If opposite facet normals were both interior normals, the two support points would persist on a neighborhood and $h_D$ would be linear there. The corresponding row would lie in an open three-dimensional disk in the boundary of $D^\circ$, contradicting extremality.

For a nonzero outward label $v$ let $U(v)=\operatorname{int}K+(0,\infty)v$. This open convex set has $K$ in its closure. If a family of these sets covers the square skeleton of the cube, any facet $F$ with a contact $c$ is covered except possibly at $c$, by extending a segment from $c$ to the boundary of $F$. Two contacts cover the whole facet. If the outward normal $u$ lies on the boundary of the normal cone at $c$, there is $l\ne0$ orthogonal to $u$ with $w\cdot l\ge0$ for every normal $w$ there (support the cone at $u$). The ray $c+tl$ reaches the covered boundary of the facet when $c$ is in its relative interior. A shadow missing $c$ is separated there by a supporting normal $w$, so every point in that shadow has strictly smaller $w$-coordinate than $c$. This rules out a miss for the shadow covering $c+tl$. There are at most four remaining contacts. After covering these, segments from an interior point to the cube boundary cover $K$ as well.

**Theorem.** Every four-dimensional convex body can be illuminated by at most **92** directions.

Call a facet exceptional if it has a unique contact in its relative interior and its normal is interior to the normal cone there. If there are at most three such facets, use the 89 strict boxes certified below and add one light per exceptional facet, giving 92. Otherwise there are exactly four, one per coordinate. Reflect coordinates so their equations are $x_i=1$. Denote their contacts by $c_i$. Add a light from each $c_i$ toward a fixed interior point of $K$. Its open shadow $U_i$ contains $c_i$. Since $K$ is compact and its contact with $x_i=1$ is unique, for every sufficiently small $\delta>0$ the entire cap $K\cap\{x_i\ge1-\delta\}$ lies in $U_i$. Thus all of $K$ outside $Q_\delta=[0,1-\delta]^4$ is already covered.

There are **88 closed boxes of total side length exactly one** covering the square skeleton of the unit cube. Their rational endpoints are quarters: remove the seed from the 89-box list and round the other endpoints to the nearest quarter. The verifier sweeps every one of the 24 squares for these nominal boxes. Scaling these 88 boxes by $1-\delta$ gives boxes of side sum $1-\delta<1$ covering the skeleton of $Q_\delta$. Their interior translates are supplied by the **original full chords of $K$**. For widths $s_i$ and $s=\sum s_i<1$, use $(1-s)o+\sum_i s_i[a_i,b_i]$. Moving an interior translate back gives the required shadow. A zero translation leaves the whole box in the interior, which lies in any nonzero shadow.

The facet argument above also works for $Q_\delta$ with shadows of the original $K$. It needs actual contacts in each facet and convexity of the shadows; it never requires $K\subset Q_\delta$. Each new top facet contains a relatively open three-dimensional subset of $K$: choose an interior point $o$ and the point on $(c_i,o)$ with $i$th coordinate $1-\delta$. This point is interior to $K$ and, for small $\delta$, all its other coordinates are strictly between 0 and $1-\delta$, because $c_i$ was a relative-interior contact. Each original lower contact set stays intact after the cut. In fact it is compact and disjoint from *every* upper facet, since each $c_j$ has all coordinates other than $j$ strictly between 0 and 1. Its supporting normal and its normal cone in $K$ are unchanged. Lower points on the square skeleton are already covered, and any remaining singleton has a non-interior normal by the choice of opposite facets. The facet argument therefore covers all of $\partial Q_\delta$. Fix $o\in\operatorname{int}K\cap\operatorname{int}Q_\delta$, possible by taking $\delta$ small. Extend the ray from $o$ through a point of $Q_\delta$ to its boundary; openness and convexity extend the boundary shadow over the open segment to $o$. These 88 shadows cover $K\cap Q_\delta$, and four cap lights cover the rest. This proves $88+4=92$ without any uniform lower bound on $\delta$.

### A second way to save the seed

**Conditional theorem.** If, in such a position, a translate of a closed coordinate square of side $1/2$ lies in $\operatorname{int}K$, then $I(K)\le92$.

Every axis box of total side length $s<1$ has an interior translate, namely $(1-s)o+\sum s_i[a_i,b_i]$ with $o\in\operatorname{int}K$. Relabel coordinates to put the available square in the $(0,2)$ plane. Start with the explicit 89-box cover in the verifier. Delete the auxiliary seed. Replace the first face box by the rectangle
$$
[1/4-\eta,3/4+\eta]\times\{0\}\times[0,1/2+\eta]\times\{0\},\qquad \eta=1/10000 .
$$
The 88 remaining boxes cover all 24 closed squares. This is a finite rational certificate: on each square sweep consecutive horizontal box endpoints, and merge vertical intervals from boxes spanning each entire slab. Their union reaches from zero to one on every slab, including seams. The other 87 boxes are strict.

One can make the oversized rectangle arbitrarily close to a half-square. Round each endpoint to its nearest quarter and interpolate from that nominal value to the certified endpoint with common parameter $0<\theta\le1$. In each coordinate the order of the certified endpoints agrees weakly with their nominal order, and 0 and 1 are fixed. The resulting strictly ordered finite sets are related by an increasing piecewise-linear homeomorphism fixing 0 and 1. The product map preserves coverage of the entire skeleton. All nominal boxes have total side length one, so the 87 strict sums stay strict. The exceptional rectangle limits to a half-square and hence has an interior translate for sufficiently small $\theta$, by compactness and the hypothesis. Each interior translate supplies one shadow. Adding up to four contacts gives 92. The ordinary 89 strict boxes give 93 without the square hypothesis. The code includes the entire construction. [Prymak–Shepelska, Section 4](https://arxiv.org/abs/1811.08962)

### What the spike examples decide

In the R1 example $K=\operatorname{conv}([0,9/10]^4\cup\{c_i\})$, with $(c_i)_i=1$ and the other coordinates $9/20$, **the existing all-positive corner shadow illuminates all four spikes**. Choose the reference point $(9/20)\mathbf1$ and the four chords $[c_i-e_i,c_i]$. The midpoint of the inscribed corner box has equal coordinates by permutation symmetry. Its translation to the all-positive target corner box is a positive multiple of $\mathbf1$. Subtracting $\mathbf1/5$ moves each spike strictly inside the base cube. More generally the sixteen sign directions illuminate this entire example by moving each coordinate of any $x\in[0,1]^4$ toward $1/2$ by $1/4$ with the matching sign. The result lies in $[1/4,3/4]^4$.

There is also a genuine obstruction to pairing. In coordinates scaled by 12, take tips $c_i$ with entry 12 at $i$ and 4 elsewhere. Add all eight corners of each box $x_i=0$, $3\le x_j\le5$ for $j\ne i$, and take the convex hull. Every tip is a unique sharp upper contact in the relative interior of its facet. Each opposite facet is three-dimensional and contains $c_i-12 e_i$, so all four coordinate chords have full width. The coordinate width normals are extreme in the width polar because the opposite contact facets give difference-body facets. The normalized frame satisfies the single-row maximality and extremality used in the proof. For each $i\ne j$, the functional $x_i-x_j$ attains its maximum 8 at $c_i$ and its minimum $-8$ at $c_j$. Thus **no pair of these four tips shares an illuminating direction**. Their other normalized coordinates are $1/3$, outside the quarter-size corner boxes. This example does not give a lower bound of 93.

For two points of $K$, common illumination is equivalent to their difference lying in $\operatorname{int}(K-K)$: a common sufficiently short step puts both in the interior, and conversely an interior difference admits a representation as a difference of two interior points, giving a common translation. Pairwise compatibility alone would not prove simultaneous illumination of four points.

For symmetric bodies Prymak's position places the coordinate cross-polytope $C$ in $K\subset Q=[-1,1]^4$ and puts all nonvertex points of $C$ in the interior. His 32 edge directions cover $Q$ away from the vertices after resolving facet and square centers. Tilting seven antipodal pairs deals with the remaining vertices. A simple universal deletion fails for the unperturbed list: in $K=\operatorname{conv}E$, where $E$ consists of the 32 edge midpoints of $Q$, each midpoint has three prescribed strict signs at its three active cube facets. Only its own label among $E$ has all three. Yet the verifier finds **eight** different lights for this truncated cube. The obstruction concerns deletion in that frame. It gives no lower bound for adaptive directions or tilts. [Prymak, Sections 2–5](https://hexagonmath.org/pdf/2612.00234v1)

The axis-box area accounting applies directly when one takes exactly one corner box at each vertex and the other boxes miss all vertices: an individual corner box covers less than $3/8$ square area, and a noncorner box covers at most $1/4$ (at an edge it contributes one longitudinal width times the sum of transverse widths). This forces at least 89 strict boxes for that allocation. A count allowing multiple distinct boxes at one corner requires a union estimate there. Neither area calculation applies to a body-dependent oversized square or to rays. For the maximum inscribed simplex, replacing a vertex only gives the barycentric bounds $|x_i|\le1$; the resulting outer region has five barycentric variables with sum one. The ten triangular faces of a four-simplex are not automatically an outer skeleton in this normalization. In the minimum circumscribed simplex position its facet centroids give an inner simplex, but no sub-93 shadow certificate was obtained. Cutting into slabs has a second quantitative issue. Projecting a cover by $m$ translates of $\lambda P$ of a three-dimensional projection back to a four-dimensional body of vertical width and chord length one can require a vertical offset range of length $1+\lambda$: for $x$ and a lift $q$, $x_4-\lambda q_4\in[-\lambda,1]$. Thickening each lift by a chord of length $b<1-\lambda$ consumes ratio $\lambda+b$. The elementary grid needs $\lceil(1+\lambda)/b\rceil$ offsets per projected translate. For $\lambda=2/3,3/4,4/5$ and $b$ just below $1-\lambda$, these are 6, 8, 10. The three-dimensional eight-copy theorem supplies a body-dependent ratio below one; it does not supply these specific universal ratios. [Aiger–Har-Peled–Žužić](https://arxiv.org/abs/2611.32334)

## 2. A smaller shell for the quadratic approximation

Put $K$ in John position, so $B\subset K\subset nB$, where $B$ is the Euclidean unit ball. Write $\kappa_j=|B^j|$, $\kappa_0=1$, and $|K+rB|=\sum_j\binom nj W_j(K)r^j$. We use the elementary lattice geometry below and the classical mixed-volume, John, Brascamp–Lieb and projection inequalities with the normalizations stated here.

**The tile.** In $E=\{x\in\mathbb R^{n+1}:\sum x_i=0\}$ put $N=n+1$ and let $P$ denote orthogonal projection. The lattice $P\mathbb Z^N$ has covolume $1/\sqrt N$, from the Gram matrix $I-\mathbf1\mathbf1^T/N$ of its first $n$ projected coordinate vectors. Its Voronoi cell is the zonotope with generating segments centered at zero and having vectors $(e_i-e_j)/N$, $i<j$. Indeed, the subset-indicator bisectors are $\sum_{i\in S}x_i\le |S|(N-|S|)/(2N)$. Every integer vector modulo constants is a sum of nested positive-level-set indicators. The pairwise scalar products of their projections are nonnegative, so their bisectors imply all the lattice bisectors. The zonotope has these subset supports, attained simultaneously for nested subsets by a consistent ordering of coordinates. Decomposing an arbitrary functional into nested levels proves the claimed equality. The vertices permute $((2i-N-1)/(2N))_{i=1}^N$. Its squared circumradius is $R^2=n(n+2)/(12N)$. Divide the lattice and the cell by $R$, obtaining $C\subset B$ and reciprocal covolume $D=\sqrt N R^n$.

For a uniform rotation $U$, write $D\mathbb E|L+hUC|=\sum_{k=0}^n c_k h^k W_k(L)$. The coefficients used throughout are
$$
c_k=D\frac{\kappa_{n-k}}{\kappa_n}
\sum_{p\vdash N,\ \#p=N-k}
\frac{N!\prod_{s\in p,\ s>2}s^{s-2}}{\prod_{s\in p}s!\,\prod_a m_a!}
\frac{\sqrt{\prod_{s\in p}s}}{(NR)^k},
$$
where $m_a$ counts parts of size $a$. To see this, adding $[0,v]$ adds $|v|$ times the projected volume perpendicular to $v$ by Fubini. Iterate this identity, taking the product of successive perpendicular lengths, which is the Gram volume of the chosen generators. The independent graph edges are exactly forests. A tree with $s$ vertices has incidence Gram determinant $s$, since each row-deleted incidence matrix has determinant $\pm1$ by leaf elimination. Different components are orthogonal. Partitioning the labels and applying the Prüfer-code tree count gives the summand above. Kubota's formula averages the complementary projection of $L$ to $\kappa_{n-k}W_k(L)/\kappa_n$. In particular $c_0=D$, $c_n\kappa_n=1$. The mean support of $C$ is
$$
m_C=\binom N2\frac{\sqrt2\,\kappa_{n-1}}{NR\,n\kappa_n},
$$
because a centered segment contributes half its length times $\mathbb E|u_1|=2\kappa_{n-1}/(n\kappa_n)$ for a uniform unit vector.

**Shell lemma.** Let $t>2h>0$, and set $d=h(1-h/t)(1-m_C)$. There is a rotated, shifted lattice with at most
$$
A_0=\left\lfloor h^{-n}\sum_{j=1}^n b_j W_j(K)\right\rfloor
$$
cells meeting $\partial(K+tB)$, where
$$
b_j=\sum_{k=0}^j c_k\binom{n-k}{j-k}h^kt^{j-k}
-D\binom nj\big[(t-h)^j+j d(t-h)^{j-1}\big].
$$

For a fixed rotation, potential centers lie in the Minkowski sum $K+tB+hUC$, and centers strictly inside the erosion $(K+tB)\ominus hUC$ cannot contribute. Lattice shift averaging divides the difference of these volumes by $h^n/D$. Boundary sets have zero volume. In the outer term use the tile formula above with $L=K+tB$ and expand $W_k(K+tB)$ by Steiner's formula. For the inner term start with $L_0=K+(t-h)B$. At its boundary $q=x+(t-h)u$, where $x$ is the nearest point of $K$ and $u$ the outward unit normal, write $s=h_{UC}(u)\in[0,1]$. Every point $x+ru$ up to
$$
r=t-h+h(1-h/t)(1-s)
$$
on the outward extension is in the erosion. Indeed $|ru+hv|^2\le r^2+2rhs+h^2\le t^2$ for every $v\in UC$. The last bound also follows from the tangent line at $s=1$ to the convex function $-hs+\sqrt{t^2-h^2+h^2s^2}$ giving the admissible positive root. The outward tubes along distinct normals do not overlap, by uniqueness of the nearest point on $L_0$. Their added volume is at least the integral of the extension length against surface area on $\partial L_0$. Formally apply the distance coarea formula on the exterior, and project each distance level back to the base of its surviving normal rays; this projection is 1-Lipschitz and onto that base. Averaging the length over rotations gives $d$. Thus the expected eroded volume is at least $|L_0|+d\,S(L_0)$. Differentiate Steiner's polynomial for the surface area and subtract. This proves the claimed bound. All used $b_j$ for $j\ge1$ are verified positive before substituting upper bounds; the coefficient for $j=0$ cancels identically.

**Transferring the finite cover.** Project the selected lattice centers to nearest points $p$ of $K$, obtaining $A$. For any unit normal $u$ and support point $x$, the point $y=x+tu$ belongs to the outer surface. A cell containing $y$ has center $z$ with $|z-y|\le h$. The nearest-point inequality gives
$$
 t\,u\cdot(x-p)\le -|x-p|^2-(z-y)\cdot(x-p)\le h^2/4 .
$$
As $h_K(u)\ge1$, the convex hull of $A$ contains $(1-\epsilon)K$, $\epsilon=h^2/(4t)$. For $x\in\partial K$ its radial endpoint $sx$ in this convex hull has $s\ge1-\epsilon$. A supporting face expresses it as a convex combination of at most $n$ sites. Let $p$ have weight $\alpha\ge1/n$. If $p\in z'+\lambda K$ where $\lambda<1-n\epsilon$, then
$$
 sx-\alpha z'\in[1-\alpha(1-\lambda)]K\subset\operatorname{int}(sK).
$$
Hence $-z'$ illuminates $x$. The step also shows $z'\ne0$ for this witness.

To cover the sites, let $T=\lambda K$ and minimize $e=\sum\mu_a\mu_b |T\cap(T+a-b)|$ on the probability simplex of $A$. Cauchy–Schwarz on the mixture of the indicators of $a+T$ gives $e\ge |T|^2/|A+T|$. Moving mass toward any one site shows its potential is at least $e$. The measure with density $e^{-1}\sum\mu_b\mathbf1_{b-T}$ assigns mass at least one to each $a-T$, and its total mass is at most $M=|A+T|/|T|\le(1+1/\lambda)^n$. Thus one translate covers at least $\lceil r/M\rceil$ of $r$ uncovered sites. Iterate from $A_0$ to zero; the recurrence is monotone in the starting integer. A finite illuminating cover gives smaller homothets: compactness and convexity give a common small positive inward step for a finite open cover, and compactness then gives a common ratio below one for the resulting translated interiors. [Gorodzha, Proposition 1](https://arxiv.org/abs/2609.23913)

**Mixed-volume inputs.** Ball's volume bound is $V=\sqrt{n^n(n+1)^{n+1}}/n!$ in general and $2^n$ under symmetry. Monotonicity gives $W_j\le V$, and successive Aleksandrov–Fenchel ratio inequalities give $W_j\le\kappa_n w^{n-j}$, $w=W_{n-1}/\kappa_n$. Barthe bounds $w$ by the regular inball simplex value, namely $\sqrt{2n(n+1)}$ times the mean support of a unit-edge simplex. For symmetric bodies the cube bound is $w\le 2\kappa_{n-1}/\kappa_n$. Also when $K\subset rB$, for $i<j<k$ the Bokowski–Heil inequality is
$$
W_j\le B_{ijk}(W_i,W_k)=
\frac{(k-j)(i+1)r^iW_i+(j-i)(k+1)r^kW_k}{(k-i)(j+1)r^j}.
$$
The checker uses $r=n$ or $\sqrt n$ and updates upper bounds in lexicographic triple order. Each update uses nonnegative coefficients. For the numerical certificates below use $\lambda=1-nh^2/(4t)-10^{-9}$. [ABP, Sections 2–4](https://arxiv.org/abs/2404.00547)

| Class | $n$ | $t$ | $h$ | Certified maximum sites | Lights |
|---|---:|---:|---:|---:|---:|
| General | 5 | 2.18 | .355 | 832,894 | 403 |
| General | 6 | 2.53 | .302 | 84,011,627 | 1,091 |
| General | 7 | 2.64 | .262 | 7,911,836,409 | 2,760 |
| General | 8 | 2.93 | .233 | 1,307,574,449,445 | 6,780 |
| Symmetric | 5 | 1.57 | .322 | 251,100 | 367 |
| Symmetric | 6 | 1.69 | .272 | 12,963,772 | 984 |
| Symmetric | 7 | 1.82 | .229 | 1,073,218,538 | 2,503 |
| Symmetric | 8 | 1.99 | .209 | 84,068,542,126 | 6,130 |

The symmetric quadratic method wins here only in dimension eight. The large integers are upper bounds passed to the recurrence; no such sets need to be materialized.

**Integral certification.** The unit-edge simplex bounds used are .4215, .407, .39427 and .38301. In ABP's normal-integral formula the integrand is $g=1-\Phi^{n+1}-(1-\Phi)^{n+1}$ on $[0,\infty)$ and the factor is $\Gamma(n/2)/(2\Gamma((n+1)/2))$. For step $1/M$ with $M=2000$, successive normal-density values have ratio $\exp(-(2k+1)/(2M^2))$ and those ratios have constant ratio $\exp(-1/M^2)$. The alternating cubic and quartic Taylor truncations enclose both starting exponentials. Products are rounded outwards at denominator $10^{22}$. A lower trapezoidal enclosure of $\Phi$ uses $|\phi''|\le1$, and $g$ decreases in $\Phi\ge1/2$. For $m=n+1$, $|g''|\le m((m-1)/6+1/2)=m(m+2)/6$, since $\phi^2<1/6$, $|\phi'|<1/2$ and $p^k+(1-p)^k\le1$ for $k\ge1$. The trapezoid error through 8 is at most $8\sup|g''|/(12M^2)$ and the tail is at most $m\phi(8)$ by Fubini. Gamma factors reduce to multiples of $\sqrt\pi$ or its inverse. Machin's identity with alternating arctangent series encloses $\pi$. All code paths use only integer or rational arithmetic.

## 3. Five symmetric dimensions from two Wills inequalities

For a uniform shift and rotation the expected number of cells $rUC$ meeting $K$ equals $D r^{-n}\mathbb E|K+rUC|$. These cells cover $K$ by translates of $rB\subset rK$. At $r=1$ the mean is $\sum c_j W_j(K)$. Any strict bound below the next integer persists for $r<1$ sufficiently close to one, by continuity. Some shift and rotation then realize the integer bound.

In symmetric John position, for every $t>0$,
$$
\sum_{j=0}^n a_j(t)W_j\le (1+2t)^n,\qquad a_j(t)=\binom nj t^{n-j}/\kappa_j.
$$
Indeed, the John contact unit vectors $u_i$ with weights $q_i$ satisfy $\sum q_i u_i u_i^T=I$, $\sum q_i=n$, and $|u_i\cdot y|\le1$ on $K$. The squared distance to $tK$ dominates the weighted sum of squared distances of $u_i\cdot x$ to $[-t,t]$, by minimizing over $y\in tK$. Geometric Brascamp–Lieb bounds the integral of $\exp(-\pi\operatorname{dist}(x,tK)^2)$ by $(1+2t)^n$. Integrating the Steiner polynomial in the distance variable yields the left side since $\int_0^\infty 2\pi r e^{-\pi r^2}r^j\,dr=1/\kappa_j$. [Alonso-Gutiérrez, Hernández Cifre and Yepes Nicolás, Theorem 1.3](https://arxiv.org/abs/1912.07993)

For $n=5$, add these valid inequalities with the displayed multipliers.

| Inequality | Multiplier |
|---|---:|
| Wills at $t=.726$ | .24694 |
| Wills at $t=.728$ | 2.38367 |
| $W_1-W_0\le0$ | .13366 |
| $W_2-B_{123}(W_1,W_3)\le0$ | .330495 |
| $W_3-B_{134}(W_1,W_4)\le0$ | .335484 |

Subtract their combined left coefficients from $c_j$ and call the residual $e_j$. For $j<5$, $\kappa_5\le W_j\le32$ by mixed-volume monotonicity and the volume bound, and $W_5=\kappa_5$. Add the corresponding endpoint upper bounds for $e_jW_j$ to the sum of right sides. The rational interval computation puts the **upper endpoint of this certificate** between 233.2614 and 233.262. Hence $H_5^s\le233$. A single cube in John position has the exact cell objective $\sum c_j2^{5-j}\kappa_j$, between 230 and 231. This sets a floor of 230 for the integer obtained by any proposed upper bound for this same full-cell average; changing the certificate alone has limited scope.

The same Brascamp–Lieb proof cannot use the intervals $[-t,t]$ for a general body, since a John contact supplies only $u_i\cdot y\le1$. The Gaussian distance factor for the corresponding half-line has infinite one-dimensional integral. John also gives $\sum q_i u_i=0$, so one can instead multiply each factor by a common exponential tilt $e^{a s}$, $a>0$, without changing the product. This yields the valid bound
$$
\mathcal W(tK)\le\left[e^{at}\left(a^{-1}+\int_0^\infty e^{ar-\pi r^2}\,dr\right)\right]^n.
$$
It follows by splitting the one-dimensional integral at $t$. It supplies no sharp simplex equality used here. In particular the coefficientwise simplex maximization suggested in the brief is a conjecture in ABP, Remark 3. The general theorems above use the proved coefficient bounds in Section 2.

## 4. A cylinder excluded by the first pair of lights

**Proposition.** Every origin-symmetric $n$-body, $n\ge2$, admits an antipodally paired illumination with cardinality at most
$$
2\left\lfloor\frac{3^n+1-4\kappa_{n-1}/\kappa_n}{2}\right\rfloor .
$$

Write $\|\cdot\|_K$ for its norm. Choose $x\in\partial K$ and start with lights $\pm x$. If a boundary point $y$ is missed by both, then $\|y-tx\|_K\ge1$ for every real $t$. Consequently the interiors of $y+K/2$ and $[-x,x]+K/2$ are disjoint. Whenever a point $y$ is still missed, add the pair $\pm y$. By symmetry the negative point was missed too. Half-copies about the newly selected points have pairwise disjoint interiors, since meeting interiors would give norm distance less than one and hence illumination by the previously chosen light. The copies at $\pm y$ themselves have centers distance two. Every copy and the initial cylinder lie in $3K/2$. Volume bounds the number of additions independently of the choices, so the construction terminates with complete coverage.

The cylinder has volume $2^{-n}|K|+2^{2-n}|x|\,|K|_{x^\perp}$, by extrusion; here $|K|_{x^\perp}$ means the $(n-1)$-volume of the orthogonal projection. It excludes that volume at the cost of just two lights. Put $b=\max_{x\in K}|x|\,|K|_{x^\perp}/|K|$. Choose a maximizing boundary point. The disjoint-volume count gives at most $3^n+1-4b$ lights, an even integer count.

For the projection body $\Pi K$, $h_{\Pi K}(x)=|x|\,|K|_{x^\perp}$, so $K\subset b|K|(\Pi K)^\circ$. Petty's projection inequality is $|K|^{n-1}|(\Pi K)^\circ|\le(\kappa_n/\kappa_{n-1})^n$, with the constant evaluated on the Euclidean ball. Taking volumes in the inclusion gives $b\ge\kappa_{n-1}/\kappa_n$. This proves the proposition. The resulting even bounds are 240, 724, 2,182 and 6,556. For comparison, without the cylinder the special pair and the origin just give disjoint half-copies, recovering the elementary $3^n-1$. If that upper count is attained, the translative kissing number is maximal, so Groemer's characterization forces a parallelotope; otherwise the paired count is at most $3^n-3$. [Petty inequality, normalization in Böröczky, Theorem 1](https://www.renyi.hu/~carlos/projbody.pdf) · [Kissing-number equality characterization](https://library.slmath.org/books/Book52/files/28talata.pdf)

## 5. Reproduction, comparisons and scope

Run `python3 -B verify_r2.py` from this folder. It imports only Python's standard library. The geometric theorems apply to arbitrary convex bodies. The verifier checks the rational certificates used by the proofs and exercises the geometric steps independently.

- On the cube, cross-polytope, 24-cell, octagon times octagon, doubly truncated symmetric cube $\operatorname{conv}E$ and three seeded symmetric polytopes, it reconstructs integer hulls and verifies strict inwardness against every active facet at every vertex. The resulting example-specific counts are 16, 8, 8, 9, 8, 8, 10 and 9. On a face, an illuminating light for one of its vertices satisfies every active facet of a point in the relative interior. These are certificates for the continuous polytopes.
- For the actual disk times disk the sixteen matching sign directions work: at each active disk factor, the relevant outward scalar product is $|x_1|+|x_2|>0$. Compactness or the explicit squared-distance formula gives a sufficiently short inward step for both factors simultaneously. Rational points on the two circles exercise this formula. The projection inequalities also run on balls and cubes in dimensions four through eight. The 92-light construction is instantiated on the pairwise-incompatible four-tip body at retreat $1/100$; every vertex passes strict active-facet tests. Additional checks include the exact spike witnesses, the 88-box sweep, the maximal equal barycentric weights and the inner-tube inequality.
- For Gorodzha's Proposition 3 the literal comparison is $1+\lceil n((2-2\delta)/(1-2\delta))^n\log(4/\delta+2)\rceil$. Use $\delta=.04722,.03726,.03056,.02577,.02219$ in order. The verifier encloses each logarithm by dyadic range reduction and the positive atanh series with its geometric tail. These are valid substitutions. No assertion of global optimization is needed. [Gorodzha, Proposition 3](https://arxiv.org/abs/2609.23913)
- The body-centered lattice $D_n^*=\mathbb Z^n\cup(\mathbb Z^n+\frac12\mathbf1)$ has covolume $1/2$. Fold a point into $[0,1/2]^n$ and interchange the two cosets so $\sum x_i\le n/4$. The closer coset now gives squared distance $\sum x_i^2$. The maximum on this capped cube occurs at a vertex with $\lfloor n/2\rfloor$ half-coordinates and, for odd $n$, one quarter-coordinate. This gives $R^2=n/8$ for even $n$ and $(2n-1)/16$ for odd $n$. Its normalized reciprocal covolume exceeds the $A_n^*$ value for $n=5,6,7,8$. For $E_7$ in the zero-sum subspace use $A_7$ together with its coset by the vector of four halves and four negative halves. Its dual imposes even lift-sum on $P\mathbb Z^8$, hence has covolume $2/\sqrt8$. The point $Pe_1$ differs from every dual-lattice point by an odd integer lift after projection. At fixed coordinate sum, balancing a pair of integers differing by at least two decreases squared norm. Minimum projected squared norm for sum $k$ modulo 8 is $k(8-k)/8$, at least $7/8$ for odd $k$. This one hole suffices to rule out a density improvement in dimension seven. [Worley, Voronoi region of $E_7^*$](https://doi.org/10.1137/0401015)
- The standard $E_8=D_8\cup(D_8+(1/2)\mathbf1)$ has determinant one in covolume units: $D_8$ has index two in $\mathbb Z^8$ and $E_8$ has two cosets of $D_8$. The point $e_1$ is at distance **at least one** from this lattice, by parity in the integral coset and the eight half-integral coordinates in the other. Thus its unit-covering-radius reciprocal covolume is at least one, whereas for $A_8^*$ it is exactly $3(20/27)^4<1$. This already disproves the proposed density advantage without relying on any tabulated decimal density. Better deformed lattices do exist. Their densities alone do not provide the Voronoi mixed coefficients required by the cell-aware argument here. The density comparisons do not rule out savings from specially adapted tile shapes; the certified mixed coefficients here are for $A_n^*$. [Schürmann–Vallentin](https://ir.cwi.nl/pub/14099/) · [ABP, Section 2.3](https://arxiv.org/abs/2404.00547)

**What remains open.** The universal general four-dimensional bound falls to 92. A route to 91 would avoid one of the four cap lights in the 88-box case or replace that skeleton construction. The pairwise-incompatible tips rule out a universal pair-merging argument. No universal improvement below 32 is proved for symmetric 4D. For symmetric 4D a solution must account for body-dependent changes of direction, since the elementary deletion test fails even on a body that eight other lights illuminate. In the higher-dimensional general proof the factor $n$ in the transfer survives, and the fractional mass is still the worst-case overlap bound. Both are potential sources of larger improvements. None of the numerical upper bounds proves the corresponding optimum.
