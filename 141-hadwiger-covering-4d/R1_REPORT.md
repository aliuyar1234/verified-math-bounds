# Round 1. Illumination in dimensions four through six

**4 December 2026. Every four-dimensional convex body can be illuminated by at most 93 directions.** The previous explicit bound was 96. In a suitable circumscribed four-cube, 89 directions cover its square faces. A facet can still require a direction at a sharp point where it touches the body. The choice of cube guarantees that at most one facet in each opposite pair can have this problem.

| Class | Previously stated bound | Additional consequence of a supplied source | Bound obtained here |
|---|---:|---:|---:|
| General 4D | 96 | | **93** |
| Centrally symmetric 4D | 32 | | 32, existing result |
| General 5D | 933 | 917 | **405** |
| General 6D | 6,137 | 2,277 | **1,094** |
| Centrally symmetric 5D | 305 | | **234** |
| Centrally symmetric 6D | 1,292 | | **965** |

The 917 and 2,277 already follow by substituting the rational parameters 0.034 and 0.029 into Gorodzha's Proposition 3. The four-dimensional conjecture asks for 16. The improvements in the table are local research results. A search of the primary literature found the listed comparisons. Independent review and publication priority remain open. [Prymak–Shepelska](https://arxiv.org/abs/1811.08962) · [Prymak](https://hexagonmath.org/pdf/2612.00234v1) · [Arman–Bondarenko–Prymak](https://doi.org/10.4153/S0008439525000384) · [Gorodzha](https://arxiv.org/abs/2609.23913)

## 1. A cube with at most four exceptional contacts

Write $Q=[0,1]^n$. A convex body is compact, convex and has nonempty interior. Use outward labels for rays. The open convex set $U(a)=\operatorname{int}K+(0,\infty)a$ is the shadow for the illuminating direction $-a$. Its closure contains $K$. Whenever $p\in U(a)$ and $c\in K$, the segment from $p$ to $c$, excluding $c$, lies in $U(a)$. This follows by convexity using a small open ball about $p$ and approximation of $c$ from within the shadow.

**Lemma 1.** There is an affine position $K\subset Q$ with a unit chord parallel to each axis and the following property. For each opposite pair of facets at most one facet normal lies in the interior of the normal cone of a point of contact. The normal cone at $c$ is $N_K(c)=\{w:w\cdot(z-c)\le0\text{ for all }z\in K\}$, and interior here is ambient interior.

**Proof.** Put $D=K-K$ and $L=D^\circ$. A normal $u\in L$ defines a slab of width at most one in the coordinate $u\cdot x$. Maximize the absolute determinant of $n$ row vectors in $L$. Compactness gives a positive maximum. Each row can successively be taken at an extreme point of $L$, because a maximizing face of a linear functional has an extreme point. Keep the maximizing value at each replacement. Every selected row has width exactly one.

Take these rows as coordinates and translate by their lower support values. This puts $K$ in $Q$. In the new coordinates $e_i$ is extreme in $D^\circ$. Replacing row $i$ by $v\in D^\circ$ gives determinant ratio $|v_i|\le1$. Polarity now gives $e_i\in D$, hence $b_i-a_i=e_i$ for some $a_i,b_i\in K$.

Suppose that $u=e_i$ and $-u$ both belong to interiors of normal cones, at $c$ and $d$. In a neighborhood of $u$ the two support points stay fixed, so $h_D(w)=w\cdot(c-d)$ there. On the hyperplane $w\cdot(c-d)=1$ through $u$, a small disk about $u$ thus belongs to $D^\circ$. This contradicts extremality. An interior normal exposes a unique point, since a second support point would force the normal onto the boundary of the cone. This proves the assertion. ∎

**Lemma 2.** Suppose finitely many shadows cover the $(n-2)$-skeleton of $Q$. On a facet $F$, at most one point of $F$ can remain uncovered. Such a point $c$ must be the unique point of $K\cap F$, must belong to the relative interior of $F$, and the outward normal $u$ of $F$ must belong to $\operatorname{int}N_K(c)$.

**Proof.** From any $c\in K\cap F$, extend the segment through any other point of $\operatorname{relint}F$ until it reaches $\partial F$. The shadow covering the endpoint covers the open segment. Two distinct choices of $c$ therefore settle the whole facet. Its relative boundary was covered at the outset.

For the remaining case let $u\in\partial N_K(c)$. A supporting hyperplane of the closed cone at $u$ supplies $l\ne0$ with $u\cdot l=0$ and $w\cdot l\ge0$ for every $w\in N_K(c)$. This also works for a lower-dimensional cone, by taking a vector orthogonal to its span. Choose $p=c+tl\in\partial F$ with $t>0$. If the shadow covering $p$ missed $c$, separation at $c\in\overline{U(a)}$ would give $0\ne w\in N_K(c)$ with $w\cdot a\le0$ and $w\cdot p<w\cdot c$. The strict inequality follows from openness of the shadow. It contradicts $w\cdot l\ge0$. ∎

**Theorem.** $H_4\le93$.

**Proof.** Use Lemma 1. Every axis-parallel box with side lengths $s_i\ge0$ and $s=\sum_i s_i<1$ has a translate in $\operatorname{int}K$. Indeed, for $o\in\operatorname{int}K$,
$$
 (1-s)o+\sum_i s_i[a_i,b_i]\subset\operatorname{int}K
$$
is such a translate. A nonzero translation back to the target box gives one covering shadow. If its translation is zero the box already lies in the interior and can be dropped, or covered by any shadow.

The 89 strict boxes described below cover the entire two-dimensional skeleton. Lemmas 1 and 2 leave at most four points on the facets. At each remaining $c$ add the direction from $c$ to $o$. All of $\partial Q$ is now in the shadows. Extending the ray from $o$ through any point of $Q$ to $\partial Q$ shows that the shadows also cover $Q$, hence $\partial K$. This gives 93. The classical illumination equivalence gives the same number of smaller positive homothets. For clarity, translate $o$ to zero. A finite cover by illuminating directions gives, by compactness, a common sufficiently small step into the interior for at least one direction at every boundary point (take finitely many open neighborhoods and use convexity to reduce the steps). Interior points away from the boundary remain interior under small steps. The resulting translated interiors cover $K$. The maximum over $K$ of the minimum of the translated Minkowski gauges is then strictly below one, giving a common smaller ratio. ∎

### The 89-box certificate

The underlying decomposition is the skeleton construction of Prymak–Shepelska, Section 4. The new ingredient in the theorem is the extremal choice of facet normals and the contact argument. The executable certificate supplies explicit rational perturbations for the earlier decomposition. [Original construction](https://arxiv.org/abs/1811.08962)

The certificate uses 16 corner boxes, 32 edge boxes, 40 face boxes and one seed. Number coordinates from 0 to 3. In a square fixing coordinate 3 and coordinate $i=0,1,2$, label the edges parallel to coordinate $2,0,1$, respectively, as special. In squares fixing 1 and 2 label the edges parallel to 3 as special. All other squares have no special edges. Each edge is special in exactly one of its three incident squares. Sixteen squares have two opposite special edges and receive two face boxes each. The other eight squares get one box each.

The precise endpoints are given by the short algorithm in `strict_skeleton_cover` of [the verifier](/Users/user/Developer/math/141-hadwiger-covering-4d/verify_r1.py). It starts with the middle half of edge $x_1=x_2=x_3=0$, enlarged by $1/64$ in every coordinate. In face step $k=0,\ldots,23$ the perturbation is $1024^{-(k+2)}$. After the face and edge boxes are formed, each is enlarged in all directions by one sixteenth of its unused side-sum allowance. The corner boxes are shortened by one thirty-second of the smallest original allowance. All 89 side sums are checked strictly below one.

There is a direct finite proof of coverage from these endpoints. On each square discard boxes missing either fixed coordinate. Sort the remaining horizontal endpoints together with 0 and 1. On each consecutive closed slab, retain the boxes spanning that whole slab and merge their vertical intervals in lower-endpoint order. In all slabs the resulting interval containing zero reaches one. Closed slabs include every seam and vertex. The verifier performs this proof using rational comparisons. It never substitutes a finite grid of sample points for a continuous square.

## 2. The lattice used in dimensions five and six

Let $B$ be the Euclidean unit ball, $N=n+1$, $E=\{x\in\mathbb R^N:\sum x_i=0\}$, and let $P$ denote orthogonal projection onto $E$. Use the lattice $P\mathbb Z^N$ in $E$. Its basis $Pe_1,\ldots,Pe_n$ has Gram matrix $I-\mathbf{1}\mathbf{1}^T/N$ and covolume $1/\sqrt N$. Its Voronoi cell is
$$
 Z=\sum_{i<j}[-(e_i-e_j)/(2N),(e_i-e_j)/(2N)].
$$
Here is a verification. For each subset $S$ of size $k$, the bisector of $P\mathbf{1}_S$ imposes $\sum_{i\in S}x_i\le k(N-k)/(2N)$. These inequalities suffice. After subtracting a constant, any integer vector is a sum of indicators of nested superlevel sets, and scalar products of their projections are nonnegative. Hence the sum of their squared norms is at most the squared norm of their sum, giving the required bisector inequality for every lattice vector. The displayed zonotope attains all the subset support values. For nested subsets the same ordering of coordinates maximizes all these supports simultaneously. Decomposing an arbitrary functional into its nested superlevel indicators and a constant proves equality of the two bodies.

The zonotope vertices permute $((2i-N-1)/(2N))_{i=1}^N$, by ordering a generic linear functional. Their squared norm is $R^2=n(n+2)/(12N)$. Scale the lattice by $1/R$ to get cell $C=Z/R\subset B$ of circumradius one and reciprocal covolume $D_n=\sqrt N R^n$. A uniform shift modulo the lattice places, on average, $D_n|A|$ centers in a bounded measurable $A$, by integration over a fundamental cell. At additional scale $h$ the density is $D_n/h^n$.

## 3. General bodies in dimensions five and six

There are two savings. Nearest-point projection gives a quadratic bound on the error of an inscribed polytope. Fractional covering and integer rounding then illuminate its sampled vertices with enough margin to illuminate the original body.

**Fractional rounding.** If $A\subset K$ is finite, $0\in\operatorname{int}K$ and $T=\lambda K$, $0<\lambda<1$, there is a covering measure for $A$ by translates of $T$ of mass at most $M=(1+1/\lambda)^n$. Here is Gorodzha's energy argument in the finite case. Let $g(z)=|T\cap(T+z)|$. Minimize $e=\sum_{a,b}\mu_a\mu_b g(a-b)$ over probability vectors on $A$. Cauchy–Schwarz applied to $\sum\mu_a\mathbf{1}_{a+T}$ gives $e\ge |T|^2/|A+T|$. Moving mass infinitesimally toward any single $a$ shows $\sum_b\mu_b g(a-b)\ge e$. The measure with density $e^{-1}\sum_b\mu_b\mathbf{1}_{b-T}$ assigns mass at least one to each $a-T$. Its total mass is $|T|/e\le |A+T|/|T|\le M$. Averaging over this measure covers at least $\lceil r/M\rceil$ of any $r>0$ remaining points in one translate. Iterate $r\gets r-\lceil r/M\rceil$ until zero. Starting from a larger integer upper bound remains valid by monotonicity of this recurrence. [Gorodzha, Proposition 1 and Lemma 2](https://arxiv.org/abs/2609.23913)

**Quadratic approximation.** Work in John's position, $B\subset K$. Fix $t>h>0$ and take cells of the lattice at scale $h$ meeting $\partial(K+tB)$. Their centers lie in the closed shell between $K+(t+h)B$ and $K+(t-h)B$. For the inner exclusion, the open $h$-neighborhood of any interior point of $K+(t-h)B$ stays inside $K+tB$, with a positive margin for the closed $h$-ball. Cell touches on the shell boundaries have no effect on the shift integral. Some shift uses at most
$$
 A_0=\left\lfloor\frac{D_n}{h^n}\big(|K+(t+h)B|-|K+(t-h)B|\big)\right\rfloor
$$
centers. Project each of these centers to its nearest point of $K$, let $A$ be the resulting finite set and $P_A=\operatorname{conv}A$.

For a unit normal $u$, choose a support point $x\in K$ and set $y=x+tu\in\partial(K+tB)$. Choose the center $z$ of any cell containing $y$, and let $p$ be its nearest point on $K$. The projection inequality $(z-p)\cdot(x-p)\le0$ gives
$$
 t\,u\cdot(x-p)\le-\|x-p\|^2-(z-y)\cdot(x-p)\le h^2/4.
$$
As $h_K(u)\ge1$, support-function comparison gives $(1-\epsilon)K\subset P_A\subset K$ for $\epsilon=h^2/(4t)$ in the parameter ranges below.

For $x\in\partial K$, let $s x\in\partial P_A$ be the radial endpoint, so $1-\epsilon\le s\le1$. By Carathéodory in a supporting face, $sx$ is a convex combination of at most $n$ points of $A$. One point $p$ has weight $\alpha\ge1/n$. If $p\in z'+\lambda K$ with $\lambda<1-n\epsilon$, convexity gives
$$
 sx-\alpha z'\in[1-\alpha(1-\lambda)]K\subset\operatorname{int}(sK).
$$
Thus $-z'$ illuminates $x$ with step $\alpha/s$. A zero $z'$ cannot serve as this witness. This step transfers a cover of sampled vertices to the actual body, including every nonsmooth boundary point.

**Bounding the shell.** Use the Steiner convention $|K+rB|=\sum_{j=0}^n\binom nj W_j(K)r^j$, and $\kappa_n=|B|$. We use three classical John-position and mixed-volume inequalities. Ball's volume bound is $W_0\le V=\sqrt{n^n(n+1)^{n+1}}/n!$. Monotonicity gives $W_j\le W_0$. The generalized Urysohn bound is $W_j\le\kappa_n w^{n-j}$, with $w=W_{n-1}/\kappa_n$ the average support, obtained by log concavity of the quermassintegrals between $W_j,W_{n-1},W_n$. Barthe bounds $w$ by the average support of the regular simplex with unit inball. This is $\sqrt{2n(n+1)}$ times the average support of the unit-edge simplex, bounded by 0.4215 and 0.407 in dimensions 5 and 6. These standard analytic inputs and their normalizations are also stated in ABP. [Arman–Bondarenko–Prymak, Sections 2–4](https://arxiv.org/abs/2404.00547)

In the shell formula each difference $(t+h)^j-(t-h)^j$ is nonnegative, so substitute $U_j=\min(V,\kappa_n w_{\rm upper}^{n-j})$ **after** subtracting the Steiner polynomials. Set $\lambda=1-nh^2/(4t)-10^{-9}$.

| $n$ | $t$ | $h$ | Maximum net size | Greedy steps |
|---:|---:|---:|---:|---:|
| 5 | 1.95 | 0.336 | 881,450 | **405** |
| 6 | 2.55 | 0.312 | 76,455,019 | **1,094** |

The checker independently verifies the two simplex-width bounds. In ABP's normal-integral formula, the unit-edge width is $\Gamma(n/2)/(2\Gamma((n+1)/2))$ times the integral of $g=1-\Phi^{n+1}-(1-\Phi)^{n+1}$ on the positive half-line. On $[0,8]$ it uses trapezoids of width $1/1000$, the bounds $|\phi''|\le1$, $|g''|\le2(n+1)^2$, and monotonicity in $\Phi\ge1/2$. For the tail use $g\le(n+1)(1-\Phi)$ and $\int_8^\infty(1-\Phi(x))dx\le\phi(8)$. Decimal exponentials are bracketed by the two neighboring representable numbers and all later rounding is outward. Gamma factors reduce to rational multiples of $\sqrt\pi$ or its reciprocal.

For comparison, directly meshing $\partial K$ gives **497** and **1,322**. At scale $h$, the relevant centers lie in $(1+h)K$ outside $\operatorname{int}((1-h)K)$, and Euclidean projection onto $K$ gives an $h$-net. Cover its centers with $\lambda=1-h-10^{-9}$ and add $hB\subset hK$ to cover the boundary. The checker verifies the counts at $h=0.114,0.098$. The quadratic estimate above improves both integers.

## 4. Centrally symmetric bodies in dimensions five and six

Let $K=-K$ be in John's position. For a uniform random rotation $U$ and a uniform shift of the rotated lattice, count just those cells meeting $K$. With cell $rUC$, $r<1$, their centers supply a cover of $K$ by translates of $rB\subset rK$. The expected number conditional on the rotation is $D_n r^{-n}|K+rUC|$, since $C=-C$. The estimate at $r=1$ below is strictly less than the next integer. Continuity of the volume polynomial permits $r<1$ sufficiently close to one with the same strict inequality. Some rotation and shift use at most its integer part.

**Average cell count.** Adding a segment $[0,v]$ to a convex body adds $\|v\|$ times the volume of its orthogonal projection onto $v^\perp$, by integrating the lengths of its parallel fibers. Iterating this identity over the generating segments of $C$ gives a sum over independent subsets of the generators. A subset of $j$ segments contributes its $j$-dimensional parallelepiped volume times the $(n-j)$-volume of the projection of $K$ onto their orthogonal complement. To see the coefficient, at each extrusion project the remaining segment vectors into the new subspace. The successive length product is their Gram–Schmidt volume. Kubota's projection formula says that averaging the latter projection volume over rotations gives $\kappa_{n-j}W_j(K)/\kappa_n$.

Independent subsets of the vectors $e_i-e_j$ correspond to forests on $N$ labels, since cycles create dependencies and deleting leaves proves independence for forests. For a tree on $s$ vertices the squared Gram determinant of its incidence columns is $s$. Indeed, in Cauchy–Binet each of the $s$ maximal minors obtained by deleting one row has absolute determinant one, by stripping leaves. Components are orthogonal. Consequently the parallelepiped volume for a forest of component sizes $p=(s_1,\ldots,s_b)$ is $\sqrt{\prod s_i}/(NR)^j$ for $j=N-b$. The number of such forests is
$$
 f(p)=\frac{N!}{\prod_i s_i!\,\prod_k m_k!}\prod_{s_i>2}s_i^{s_i-2},
$$
where $m_k$ is the multiplicity of part $k$. The first factor partitions the labels into unordered components, and the second is Cayley's tree count from the Prüfer code. Thus the expected number at $r=1$ is $\sum_{j=0}^n c_jW_j(K)$, with
$$
 c_j=D_n\frac{\kappa_{n-j}}{\kappa_n}
       \sum_{p\vdash N,\ |p|=N-j}
       f(p)\frac{\sqrt{\prod s_i}}{(NR)^j}.
$$
Here $|p|$ is the number of parts. In particular $c_n\kappa_n=1$, the tile-volume term.

**A weighted inequality.** For every $t>0$ the symmetric John-position Wills inequality gives
$$
 \sum_{j=0}^n a_j W_j(K)\le(1+2t)^n,
 \qquad a_j=\binom nj t^{n-j}/\kappa_j .
$$
For completeness the scaling follows directly from the proof of Alonso-Gutiérrez, Hernández Cifre and Yepes Nicolás. John's contact vectors give $\sum_i q_i u_i u_i^T=I$, $\sum_iq_i=n$, and $|u_i\cdot y|\le1$ on $K$. Hence
$$
 \operatorname{dist}(x,tK)^2\ge
 \sum_iq_i\operatorname{dist}(u_i\cdot x,[-t,t])^2 .
$$
Integrate $\exp(-\pi\operatorname{dist}(x,tK)^2)$ and apply the geometric Brascamp–Lieb inequality to the one-dimensional functions $\exp(-\pi\operatorname{dist}(s,[-t,t])^2)$. Each has integral $1+2t$. On the left, integrating the Steiner polynomial in the distance variable gives exactly the displayed sum, because $\int_0^\infty 2\pi r e^{-\pi r^2} r^j dr=1/\kappa_j$. This uses the Wills inequality at the required scale. [Original Theorem 1.3 and proof](https://arxiv.org/abs/1912.07993)

Since $B\subset K$, monotonicity of mixed volumes gives $W_0\ge W_1\ge\cdots\ge W_n=\kappa_n$. Also $W_0\le2^n$, either by the symmetric volume-ratio theorem or the leading coefficient of the Wills bound as $t\to\infty$. For $L>0$ put $b_j=c_j-La_j$. Write $W_j=\kappa_n+\sum_{p=j}^{n-1}(W_p-W_{p+1})$ and collect terms. The nonnegative differences sum to at most $2^n-\kappa_n$. The average cell count is therefore at most
$$
 L(1+2t)^n+\kappa_n\sum_{j=0}^n b_j+
 (2^n-\kappa_n)\max\left(0,\max_{0\le p<n}\sum_{j=0}^p b_j\right).
$$

| $n$ | $t$ | $L$ | Exact-arithmetic enclosure of the last expression | Directions |
|---:|---:|---:|---:|---:|
| 5 | 0.77451 | 2.2132 | (234.73529, 234.73530) | **234** |
| 6 | 0.85235 | 2.4839 | (965.66493, 965.66494) | **965** |

All displayed parameters are exact terminating decimals. The checker enumerates integer partitions, brackets square roots by integer square root, and encloses $\pi$ using Machin's identity and alternating series. The enclosure is for the upper-bound expression. Individual bodies may require far fewer directions.

## 5. What the other approaches establish

**The 3D shadow argument.** Aiger, Har-Peled and Žužić normalize the *half-difference body* $(K-K)/2$. The two opposite rays illuminate the complement of the shadow boundary. For generic directions their remaining 3D problem is a closed curve, which they partition by length. In 4D the corresponding generic surface is topologically a two-sphere. Surface area alone gives no partition into patches known to fit in smaller homothets. Even the dimension statement requires a qualifying choice of direction. For $[-1,1]^4$ and $v=e_4$, the whole facet $x_1=1$ lies in the shadow boundary. The checker exhibits four affinely independent points of that facet. Also, with $K=[-1,1]^3\times[-1,1]$, one direction cannot illuminate both endpoints of a vertical fiber over a projection vertex. Its fourth coordinate would need opposite strict signs. These are specific obstacles to counting one lifted light per projected patch. [3D proof, Sections 3–4](https://arxiv.org/abs/2611.32334)

**The full-ball ABP calculation in 4D.** Continuing the estimates in their proof gives $W_0,W_1,W_2\le V=\sqrt{4^4 5^5}/24$, $W_3\le\kappa_4\sqrt{40}\,w(T^4)$ and $W_4=\kappa_4$. Their neighboring-index Bokowski–Heil interpolation for $W_2$ gives $(V/2+16W_3^{\mathrm{upper}})/6>V$. With the $A_4^*$ covering the resulting expression
$$
 D_4[11V+4\kappa_4\sqrt{40}\,w(T^4)+\kappa_4]
$$
lies in **(167.96951, 167.96952)**, giving 167 after taking the integer part. Here $D_4$ denotes reciprocal lattice covolume as in Section 2. The unit-edge simplex mean support is $w(T^4)=20[1/8+3\arcsin(1/3)/(4\pi)]/(3\pi)$. To derive it, ABP's normal-integral formula gives $w(T^4)=2\mathbb E\max_{i\le5}G_i/(3\sqrt\pi)$ for independent standard Gaussians. Integrating $5x\phi(x)\Phi(x)^4$ by parts gives $\mathbb E\max G_i=(10/\sqrt\pi)\mathbb E\Phi(Y)^3$, $Y\sim N(0,1/2)$. The last factor is the positive-orthant probability of three centered jointly Gaussian variables $Y-G_i$ with pairwise correlation $1/3$. Expand the product of their three sign indicators. Odd sign products vanish by symmetry, and the angular measure of two half-planes gives $\mathbb E[\mathrm{sgn}X\,\mathrm{sgn}Z]=2\arcsin(\rho)/\pi$. The verifier encloses the arcsine by its positive power series. In the symmetric higher-dimensional proof, counting only cells that intersect the body permits the smaller forest expression in Section 4. [ABP, equations (13)–(20)](https://arxiv.org/abs/2404.00547)

**The 24-cell trial.** Each unrotated $D_4$ root has two zero coordinates. Every direction illuminating a cube vertex must have four prescribed, strict coordinate signs. Thus the proposed 24 roots in the coordinate frame already fail on the cube. A generic rotation evades this particular obstruction, but a universal proof for that rotation or a body-dependent choice remains open. Prymak's 32-ray proof uses both an improved cross-polytope position and perturbations selected for the actual body. A deletion based only on the count of cube edges supplies neither. [Prymak, Sections 2–5](https://hexagonmath.org/pdf/2612.00234v1)

**The cube-box optimization.** Prymak–Shepelska announced $C_4\ge95$ for the stronger problem that prescribes eight contacts and the entire square skeleton as a strict-box target. They conjectured equality. The proof here uses their 89-box skeleton construction and illuminates only actual exceptional contacts. Thus $H_4\le93$ implies no improvement for that stronger number. A second trial using permutation-symmetric rays from the facet-barycenter simplex yielded no certificate below 93. Neither that search nor a floating-point optimizer enters any theorem. [Prymak–Shepelska, Introduction](https://arxiv.org/abs/1811.08962)

## 6. Reproduction and the Round 2 barrier

Run `python3 -B verify_r1.py` from this directory. The script uses the Python standard library. The geometric proofs quantify over arbitrary compact convex bodies. Finite tests serve separately as adversarial checks.

For the 4-cube, simplex, cross-polytope, tetrahedron times interval, triangle times triangle, polygonal products, a cylinder, a double cone, a truncated cube, a perturbed parallelotope and three seeded random hulls, the checker constructs exact hulls, recovers exact coordinate chords, builds the actual shadow directions and verifies strict inwardness against every active facet at every input vertex. Vertex coverage suffices for these polytopes because a boundary point is in a face with a vertex whose active facet set contains its own. It also checks the projection inequality with exact nearest-point witnesses and the radial lifting step at the limiting barycentric weight $1/4$. On the true disk times disk and ball times interval, the centered chords produce all 16 sign directions from the corner boxes. Matching the coordinate signs gives strictly positive dot product with every active block normal. The additional rational dot-product checks exercise these curved cases directly.

**The exact bottleneck in the 93 count is $89+4$.** All four exceptional contacts can occur in a valid extremal-row position. For instance take the convex hull of $[0,18]^4$ and the four points with one coordinate 20 and the other three equal to 9, then divide by 20. The positive facets each touch a unique sharp point, the negative facets have three-dimensional contact, and there is a unit coordinate chord for each pair. The coordinate normals are extreme in the width polar because the opposite three-dimensional contact makes the corresponding difference-body face a facet. The box proof only needs single-row determinant maximality and extremality, both of which hold here. The verifier exercises all four charges. The example itself is easy to illuminate because it contains a translated cube of side $18/20$. It shows exactly what an argument based on counting exceptional facets cannot discard.

A concrete next target is 92. It suffices to show that, whenever all four charges survive, one can absorb one in an existing skeleton shadow, illuminate two with a common direction, or choose another valid frame leaving at most three. For two contacts $c,d$, the common-direction test is exactly $c-d\in\operatorname{int}(K-K)$: two points covered by one translate of $\operatorname{int}K$ admit the same inward direction, and a common inward direction gives a common sufficiently small step. Below 89, the current 89-box budget itself has to change or some of its directions must be reused or omitted. No lower bound of 89 or 93 for the actual illumination number follows from this accounting.
