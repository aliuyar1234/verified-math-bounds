# Two refinements of the bounds for the real Grothendieck constant

4 December 2026 · Track 145, round 1

For all finite real matrices and arbitrary real unit-vector dimensions, the two refinements give

\[
\boxed{\quad 1.77301144 < \frac{50000000000000}{28200607564759}
\ \leq K_G^{\mathbb R}\ <\ 1.779706143292.\quad}
\]

The lower proof uses Heilman, Jones and Malavolta’s degree-21 game. A sharper estimate for the interpolation error and a new cover of the scalar parameter improve its certified value. The upper proof uses Ren’s five-variable sign function and Peng’s certified Fourier head. Localizing the **fourth angular derivative** allows Cauchy estimates through order sixteen on arcs where the Gaussian density is holomorphic. The complete omitted coefficient mass is at most **0.00001793421520**. Both changes preserve the original witnesses.

The short verifier uses standard-library integer and rational arithmetic. Its numerical inputs from the two earlier proofs are identified below, down to individual certificate fields. An invocation of the short verifier by itself establishes the two refinements relative to those earlier certified lemmas. Section 6 distinguishes that check from regenerating the earlier Gaussian integrals and finite optimization certificates.

## 1. Comparison

| Source | Lower bound | Upper bound | Evidence |
|---|---:|---:|---|
| Krivine, 1977 and 1979 | | $\pi/(2\log(1+\sqrt2))\approx1.782214$ | Gaussian sign rounding with tensor preprocessing. [Krivine’s account](https://www.numdam.org/item/SAF_1977-1978____A1_0/) |
| Braverman, Makarychev, Makarychev and Naor, 2013 | | Strictly below Krivine’s value | Strict theorem. [Paper](https://arxiv.org/abs/1103.6161) |
| Song and Yue, September 2026 | $1.77128$ | $625000\pi/1102769\approx1.780514$ | Preprint. [Paper](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7469740) |
| Ren, September 2026 source revision | | $1.779754412112$ reported | The author’s package explains which underlying numerical computations were retained. No premise of this report uses Ren’s reported tail enclosure. [Note and reproduction scope](https://github.com/7pocheR/grothendieck_constants/tree/af6990520d97d232433a55c93a5e9b6bc6b56fa7/real/upper/continued) |
| Peng, October 2026 | | $<1.77987164$ | Certified coefficient head and whole-circle derivative bound. [Paper and ancillary files](https://arxiv.org/abs/2610.24417v1) |
| Heilman, Jones and Malavolta (HJM), November 2026 revision | $1.773$ | $<1.779893$ | Their abstract gives the rounded upper endpoint $1.7799$. Appendix B already reports a game norm at most $0.564015352833$, implying a lower bound above $1.77300138$. [Paper](https://arxiv.org/abs/2610.10477v2) |
| This calculation | $>1.77301144$ | $<1.779706143292$ | Exact refinements of the HJM and Peng certificates. |

The upper endpoint improves Peng’s stated endpoint by **0.000165496708** and is **0.000048268820** below Ren’s reported value. The lower endpoint goes beyond the extra digits already present in HJM’s appendix. The comparisons are to the identified primary sources. HJM’s numerical estimate near $1.779$ is a search heuristic.

## 2. A sharper estimate for the HJM game

Use standard Gaussian probability measure $\gamma_n$. The one-dimensional orthonormal Hermites are $\psi_j=\mathrm{He}_j/\sqrt{j!}$. Let $\Pi_m$ project onto the span of products of total degree $m$. Take $Q_n=\sum q_m\Pi_m$ with the exact coefficients of HJM (4.1), in order of increasing odd degree from 1 to 21,

```
1, -0.654509751718, -0.159925966134, 0.047785078787,
0.086465878916, 0.076371662489, 0.072282834573, -0.004420811526,
-0.058106583958, -0.041412929910, 0.016668224599.
```

All other coefficients vanish. Write $v_n=\sup_{|f|,|g|\le1}|\langle f,Q_ng\rangle|$ and $v_\infty=\sup_n v_n$. In particular, solving one or two original Gaussian dimensions would bound only those dimensions’ sign optima.

### 2.1 Transfer to finite matrices

Let $U(X)=X/\|X\|$ and $L(X)=X/\sqrt n$. The zero set may be assigned any value. In Gaussian vector-valued $L^2$, $\|U\|_2=\|L\|_2=1$ and

\[
\|U-L\|_2^2=\mathbb E(1-\|X\|/\sqrt n)^2
\le\mathbb E(1-\|X\|^2/n)^2=2/n.
\]

The diagonal action of $Q_n$ has operator norm one and $Q_nL=L$. Thus $\langle U,Q_nU\rangle\ge1-2\sqrt{2/n}$. Approximate $U$ in $L^2$ by its conditional expectations on finite Gaussian partitions. Each resulting vector value belongs to the unit ball. For a partition $(A_i)$ the matrix $M_{ij}=\langle 1_{A_i},Q_n1_{A_j}\rangle$ has sign optimum at most $v_n$. Its vector optimum is at least the payoff of the simple vector function. Unit-ball vectors can be padded to unit length in distinct orthogonal left and right directions, preserving all cross products. Continuity, first in the partitions and then in $n$, gives $K_G^{\mathbb R}\,v_\infty\ge1$.

### 2.2 Precisely which prior estimates are used

HJM Proposition B.2 and its proof give, for every pair of optimizing sign functions, a scalar $x\in[0,1]$ and, for each certified row $i$, the inequality

\[
\langle f,Q_ng\rangle\le C_i+B_i+c_{h,i}+c_{k,i}+3\epsilon
 +\frac{2(1-\Gamma_{1,i})}{\pi}x^2-t_i\sqrt{2/\pi}\,x,
\qquad \epsilon=10^{-7}. \tag{1}
\]

Here $C_i$ is any uniform bound for the row’s convex quadratic function of the two one-dimensional moment vectors. Every such moment vector comes from a pair $u,v:\mathbb R\to[-1,1]$. The assertion is valid throughout $[0,1]$ for **every** row. The original prescribed row interval enters only in the final scalar comparison, after (B.15). This distinction allows a new cover. For the reduction before that comparison, the dimension-uniform matrix inequalities are those of HJM (B.7)–(B.8). [HJM, Appendix B.1](https://arxiv.org/html/2610.10477v2)

The odd parts of $f$ and $g$ suffice, because the operator kills every even component. Bounded odd functions can be replaced successively by odd sign best responses (ties can be selected on antipodal pairs). The inequalities also apply along a maximizing sequence. For clarity, $h=(f+g)/2$, $k=(f-g)/2$, and the first chaos of $h$ is aligned with the first Gaussian coordinate. Its norm is $\sqrt{2/\pi}\,x$. On a randomly rotated Gaussian plane the signs in the $N$ sampled directions are antiperiodic, $\sigma_{r+N}=-\sigma_r$. With the row’s weights,

\[
 B_i=\sum_{N=7,9}\max_{\sigma}\frac1N\sum_{r=0}^{N-1}\sum_{j=1}^{(N-1)/2}
 w^{(N)}_j\sigma_r\sigma_{r+j},\qquad
 \Gamma_{1,i}=\sum_{N,j}w^{(N)}_j\cos(\pi j/N).
\]

The Hermite covariance of directions separated by $\pi j/N$ in degree $m$ is $\cos^m(\pi j/N)$. Averaging these inequalities for $f,g$ bounds the angular part by $B_i$. The remaining transverse Hermite blocks are dominated by the row matrices of (B.8). Parseval and $h^2+k^2=1$ charge at most $3\epsilon$ over the two affine repairs and the quadratic repair. This gives (1) with the uniform fibre estimate inserted. The verifier recomputes both finite angular maximizations exactly by fixing $\sigma_0=1$, and encloses each cosine by Taylor’s theorem.

### 2.3 A mean-square interpolation estimate

Let $Ip$ be quadratic interpolation at $0,1/2,1$. Put $u=\min(t,1-t)$ and $J(t)=u^2(3-4u)/24$. For $p\in C^3[0,1]$,

\[
\int_0^1|p-Ip|\,dt\le\int_0^1 J(t)|p'''(t)|\,dt. \tag{2}
\]

To see this, choose $g'''=|p'''|$. The three-node divided difference of $g\pm p$ is nonnegative, so with $w=\mathrm{sign}(1/2-t)$ one has $|p-Ip|\le w(g-Ig)$. Now $-J'''=w$ almost everywhere, $J\in C^2$, and $J=J'=0$ at the endpoints. Integrating three times by parts, using $g-Ig=0$ at both endpoints, proves (2). Direct integration gives

\[
 \max J=1/96,\qquad 96^2\int_0^1 J^2=13/35.
\]

On a panel $I=[a,a+d]$, let $M,m$ be the maximum and minimum of the Gaussian density $\phi$ there. Scaling (2) and applying Cauchy–Schwarz gives

\[
\begin{aligned}
\int_I |p-I_Ip|\,d\gamma
&\le Md^3\int_I J((s-a)/d)|p'''(s)|\,ds\\
&\le \frac{M}{m}d^3\|J\|_2\sqrt{\gamma(I)}
\left(\int_I |p'''|^2\,d\gamma\right)^{1/2}.
\end{aligned} \tag{3}
\]

Indeed $\int_I J^2/\phi\le(d/m)\|J\|_2^2$ and $md\le\gamma(I)$. On a larger block $J_0$ tiled by these panels, $M/m\le\exp(d\max_{J_0}|s|)$. Summing (3) and applying Cauchy–Schwarz across the panels gives the original right side of HJM (B.18) for its interior interpolation term multiplied by $s=\sqrt{13/35}$. The term for $|X|>9$ keeps its original bound.

Let $E_i$ be the old allowance for interpolation plus the exterior and $T_i$ the exterior-only allowance. If the underlying old interior and exterior estimates are $I_0,T_0$, then $I_0+T_0\le E_i$ and $T_0\le T_i$. Hence $sI_0+T_0\le sE_i+(1-s)T_i$. In particular, one may replace the old certified fibre bound by

\[
 C_i=C_i^{\rm old}-(1-s)(E_i-T_i). \tag{4}
\]

This step uses the actual certificate assembly: $C_i^{\rm old}$ is the finite integer upper bound divided by its scale plus the graph, input-rounding and interpolation allowances, each charged once. HJM’s graph and matrix certificates therefore apply directly. The optional source check recomputes this identity from the component fields for every row used. [Finite replay code](https://github.com/christophsjones/RealGrothendieck/blob/7ab01d11acbed7dbc729486f0db0294dae082d00/lower/tools/replay.py) · [Original interpolation code](https://github.com/christophsjones/RealGrothendieck/blob/7ab01d11acbed7dbc729486f0db0294dae082d00/lower/tools/analytic.py)

### 2.4 Scalar cover and conclusion

The table `LOWER_ROWS` stores the row index, right endpoint in units of $10^{-10}$, $t_i$, $c_{h,i}+c_{k,i}$, $C_i^{\rm old}$, $E_i$, $T_i$, and the seven angular weights. The previous right endpoint is the next left endpoint, starting at zero. There are 30 strictly increasing intervals ending at one. The verifier forms an upward quadratic majorant of (1) on each interval. Its leading coefficient is positive, so evaluating both endpoints suffices. The resulting bound is

\[
 v_\infty\le 0.56401215129518=28200607564759/50000000000000.
\]

The new cover shares the original game across all rows and across every dimension. The reciprocal gives the asserted lower bound.

## 3. Rounding and the upper-bound inputs

For a real matrix $M$, let $S(M)$ be its sign optimum and $V(M)$ the maximum over real unit-vector cross inner products. Let $f(w,x)=\operatorname{sign}(w+U(\sum_{i=1}^4 B(x_i)))$ with the odd trigonometric graphs $B,U$ and signed odd polynomial $P$ of Peng, Appendix C. With respect to five independent standard normals use coefficients $A_{j,\beta}=\mathbb E[f(W,X)\psi_j(W)\psi_\beta(X)]$. Define

\[
 H(z)=\frac\pi2\sum_{j,\beta} A_{j,\beta}^2 P(z)^j(-z)^{|\beta|}=\sum_{n\ {\rm odd}}c_nz^n. \tag{5}
\]

The verifier includes the exact 41 nonzero-degree slots of $P$ and checks $\|P\|_1=1-10^{-12}$. Parseval gives $\sum A_{j,\beta}^2=1$, so (5) is absolutely summable on the closed unit disk, with real coefficients. Joint oddness gives the displayed parity. Peng (4.10) gives

\[
 c_1-\sum_{3\le n\le403}|c_n|>0.88263349. \tag{6}
\]

Peng §5 establishes four continuous angular derivatives. The second imported upper-bound input is the pointwise enclosure of $|d^4 H(e^{i\theta})/d\theta^4|$ on the first 768 of Peng’s 2048 first-quadrant panels. The verifier uses the ceiling of the largest outward endpoint in each consecutive group of 16. These 48 integers are `ENDPOINT_FOURTH`. The other 1280 panels are covered by the analytic estimates of Section 4. [Peng, §§4–5 and ancillary data](https://arxiv.org/abs/2610.24417v1)

To transfer (5) to matrices, take maximizing vectors $x_i,y_j$ and write $t_{ij}=\langle x_i,y_j\rangle$. Tensor powers realize $t_{ij}^m$, so $|\sum M_{ij}t_{ij}^m|\le V(M)$. Realize $P(t_{ij})$ using direct sums of $\sqrt{|p_m|}\,x_i^{\otimes m}$ on the left and $\operatorname{sign}(p_m)\sqrt{|p_m|}\,y_j^{\otimes m}$ on the right, with orthogonal padding. A shared Gaussian in this feature space and four independent shared Gaussians in the original space produce the five coordinates. Reflect the four auxiliary coordinates on the right. Hermite covariance gives expected sign product $2H(t_{ij})/\pi$. At degenerate correlations the same identity follows by $L^2$ approximation. Since each sign realization has payoff at most $S(M)$, absolute summability gives

\[
 S(M)\ge\frac{2}{\pi}\left(c_1-\sum_{n\ge3}|c_n|\right)V(M). \tag{7}
\]

## 4. Localizing the fourth derivative

Write $h(\theta)=H(e^{i\theta})$ and $g=h^{(4)}$. On the first quadrant put $x=2\theta/\pi$, $a=7/32$, $b=3/8$, and $t=(x-a)/(b-a)$. Define $\chi=1$ on $x\le a$, $\chi=0$ on $x\ge b$, and on the transition take

\[
 \chi=1-\frac{23!}{(11!)^2}\int_0^t y^{11}(1-y)^{11}\,dy.
\]

Extend the cutoff by reflection about the quadrant endpoints and with period $\pi$. In particular its derivatives of orders one through eleven vanish at each join. Put $u=\chi g$, $v=(1-\chi)g$. Both are antiperiodic under a shift by $\pi$. The function $v$ is piecewise smooth, identically zero near the real singularities, and has matching derivatives through order eleven at the joins. Its weak twelfth derivative is its piecewise ordinary derivative, with no point masses. For positive odd $n$, $n^4c_n=\widehat u(n)+\widehat v(n)$. Normalized Parseval and Cauchy–Schwarz yield

\[
 \sum_{n>403}|c_n|\le
 \sqrt{S_4}\,\|u\|_2+\sqrt{S_{16}}\,\|v^{(12)}\|_2,
 \qquad S_m=\sum_{n>403,\ n\ {\rm odd}} n^{-2m}. \tag{8}
\]

Both factors use normalized circle measure. Parseval includes the negative Fourier frequencies introduced by the cutoff. Restricting the coefficient sums to the positive tail needs no extra factor.

### 4.1 Higher derivatives away from the endpoints

For complex $z$ with $|\Re z|<1$ the analytically continued bivariate standard Gaussian density is integrable. Diagonalizing the covariance in coordinates $(s\pm t)/\sqrt2$ gives its absolute integral

\[
 d(z)=\sqrt{\frac{|1-z^2|}{1-(\Re z)^2}}. \tag{9}
\]

Indeed the real parts of $(1\pm z)^{-1}$ are $(1\pm\Re z)/|1\pm z|^2$, and the density normalizer has modulus $(2\pi\sqrt{|1-z^2|})^{-1}$. On compact subsets of the strip, the Gaussian dominates the derivatives of the integrand. Consequently the sign-product integral defines a holomorphic continuation of $h(\theta+w)$ whenever $|\Re P(e^{i(\theta+w)})|<1$ and $|\Re e^{i(\theta+w)}|<1$. It agrees with (5) first for real correlations in the unit bidisk, then there by holomorphic uniqueness in the two coordinates, and finally on the arcs by continuity. Its absolute value is at most $(\pi/2)d(P(z))d(z)^4$ for $z=e^{i(\theta+w)}$. The minus sign in the auxiliary correlation leaves (9) invariant.

Fix a first-quadrant angular panel $[l,h_0]$ and a complex disk $|w|\le r$. Let $E\ge e^r$, $Q=\|P\|_1$, $A=\sum_m |p_m|E^m$. On the original circle, the real part from the first and third powers is $p_1 c+p_3(4c^3-3c)$, $c=\cos\theta$. This is increasing on $[0,1]$, since $p_3<0$ and $p_1+9p_3>0$. It is zero at $c=0$. Thus the following absolute bounds hold on the entire disk,

\[
 |P(z)|\le A,\qquad |\Re P(z)|\le R_P:=p_1+p_3+\sum_{m\ge5}|p_m|+A-Q,
\]
\[
 |\Re z|\le R_z:=1-l^2/2+l^4/24+E-1,\qquad
 |1-z^2|\le 2\min(1,h_0)+E^2-1.
\]

Here $|e^{imw}-1|\le e^{mr}-1$ and $|1-e^{2i\theta}|=2\sin\theta$. The cosine polynomial upper bound holds by Taylor’s theorem on this quadrant. Use only radii with both real-part bounds strictly below one. Equations (9) and Cauchy’s integral formula imply, for $m=0,\ldots,12$,

\[
 \frac{|h^{(4+m)}(\theta)|}{403^m}\le
 \frac{\pi}{2}\sqrt{\frac{1+A^2}{1-R_P^2}}
 \left(\frac{2\min(1,h_0)+E^2-1}{1-R_z^2}\right)^2
 \frac{(4+m)!}{403^m r^{4+m}}. \tag{10}
\]

Each $m$ may use a different radius. We take the smallest available upper bound from $r=j/500$, $j=6,8,\ldots,60$. Every panel on which the far piece contributes has an admissible radius. For $m=0$ an available Peng endpoint bound may also be used. This step controls all required sixteenth derivatives using only the boundedness of the sign function, the analyticity of the Gaussian density, and the explicit polynomial $P$.

### 4.2 Interval integrals and coefficient sums

Partition the first quadrant into 512 equal panels in $x$. Both cutoff joins are grid points. The near contribution on a panel is bounded by the maximum of $\chi$ there times the supplied fourth-derivative bound. Write $D_m$ for the right side of (10) after taking the minimum. The far contribution to $|v^{(12)}|/403^{12}$ is bounded by the Leibniz sum

\[
 \sum_{i=0}^{12}\binom{12}{i}
 \frac{|(1-\chi)^{(i)}|}{403^i}\,D_{12-i}.
\]

For order zero the extrema of the cutoff are at the panel endpoints. For positive order the verifier evaluates the exact Taylor polynomial of each derivative at the panel midpoint in $t$, and sums absolute terms at the panel half-width. The transformation to $\theta$ contributes $(2/(\pi(b-a)))^i$. Squaring and averaging panel upper bounds gives the required squared circle norms by conjugation and half-period symmetry.

For $S_m$, sum the 100 odd indices from 405 to 603 exactly. Since $s^{-2m}$ is convex, its value at each subsequent odd integer is bounded by its mean on the surrounding interval of length two. The remaining sum is bounded by $604^{1-2m}/(2(2m-1))$. The verifier rescales the far norm and the corresponding weight by reciprocal powers of 403. The individual contributions in (8) are at most $0.00001736410862$ and $0.00000057010658$. The jointly rounded tail upper bound is $0.00001793421520$. Combining (6)–(8) proves the stated upper endpoint.

## 5. How much further these witnesses can go

The interval width certified here is exactly $1.779706143292-50000000000000/28200607564759$, less than $0.006694697167$. Achieving $1.774$ on the lower side requires an additional improvement of more than $0.00098855$. HJM’s own fixed-row obstruction at $x=381/400$ bounds what its auxiliary row relaxations can establish, even with exact fibre optimization, by $10000/5639<1.773365$. A new game or tighter dimension-uniform auxiliary inequalities are needed to cross $1.774$. [HJM frozen-row certificate](https://github.com/christophsjones/RealGrothendieck/blob/7ab01d11acbed7dbc729486f0db0294dae082d00/lower/recorded_replay/FROZEN_ROW_LIMIT.json)

Using the fixed head threshold $0.88263349$ in (6), even a zero tail allowance would give $\pi/(2\cdot0.88263349)\approx1.77966998147$. More strongly, the upper endpoint of the computed linear coefficient plus the **entire** analytic head allowance gives $\pi/(2c_1)>1.77966027$. The `--published` check verifies this last inequality exactly. Thus $1.7795$ requires a change to the rounding scheme or to the transfer inequality (7). Reoptimizing $P$ together with the sign function is one concrete next step. HJM’s suggested value near $1.779$ does not give a rigorous stopping criterion.

### A rank and size screen for finite-matrix searches

Every matrix capable of beating this report’s lower endpoint has **at least 7,260 rows and columns combined**. This follows from two finite-rank checks of the classical spherical-harmonic rounding construction. It applies to arbitrary finite configurations, including spherical or Grassmannian configurations embedded as real unit vectors.

For $d=118,119$ let $Z_\ell(t)$ be the unit-normalized zonal spherical harmonic, $Z_\ell(1)=1$. This polynomial is a unit-vector inner product. Indeed, take an orthonormal basis of the real degree-$\ell$ harmonic polynomials restricted to the unit sphere, form its evaluation vector, and divide by its constant norm. Rotation invariance gives a polynomial in the cross inner product $t$. Its diagonal is one. The homogeneous extension in the second variable has the form $r^\ell Z_\ell(t)$. Applying the Euclidean Laplacian gives

\[
 (1-t^2)Z_\ell''-(d-1)t Z_\ell'+\ell(\ell+d-2)Z_\ell=0.
\]

For example this follows from $\nabla r\cdot\nabla t=0$, $|\nabla t|^2=(1-t^2)/r^2$, $\Delta t=-(d-1)t/r^2$ and $\Delta r^\ell=\ell(\ell+d-2)r^{\ell-2}$. Coefficient comparison uniquely determines the polynomial up to scale. The verifier constructs the monic polynomial downwards from its top term and accounts for its value at one when normalizing.

Expand the degree-eleven Taylor polynomial of $\sin(ct)$ in $Z_1,Z_3,\ldots,Z_{11}$ by triangular elimination. The absolute coefficient sum of the remaining monomials is at most $c^{13}/(13!(1-c^2/210))$. For each of the following $c$, the resulting feature budget is below one.

| Vector rank $d$ | Exact $c$ | Upper bound on feature budget | Upper bound on $K_G(d)$ |
|---:|---:|---:|---:|
| 118 | $0.885955$ | $0.999953194988$ | $1.772997868735$ |
| 119 | $0.88595$ | $0.999999868446$ | $1.773007874931$ |

Using the direct-sum construction of Section 3 on these spherical kernels and the tail monomials realizes $\sin(ct)$ as a cross inner product. For any finite family the resulting Gram matrix has a finite-dimensional realization. A shared Gaussian hyperplane gives expected cross sign $(2/\pi)\arcsin(\sin(ct))=2ct/\pi$, since $c<\pi/2$. The sign identity follows by rotational symmetry in the plane of the two vectors. Thus $K_G(d)\le\pi/(2c)$. All smaller ranks embed into that rank.

Finally choose an extreme optimal Gram matrix for an $m$-by-$n$ objective. If its rank is $r$, its $m+n$ outer products must span the symmetric $r$-by-$r$ matrices. Otherwise take a nonzero symmetric $A$ orthogonal to them. The two forms $I\pm\varepsilon A$ are positive definite for small $\varepsilon$, preserve the unit diagonals and give distinct Gram matrices averaging to the original, contradicting extremality. Hence $r(r+1)/2\le m+n$. Surpassing $1.77301144$ requires $r\ge120$, which proves the size screen. Low Gaussian domain dimension alone places no such restriction on the rank of the vector field. The lower proof in Section 2 is asymptotic in rank.

## 6. Reproduction and arithmetic scope

Run `python3 -B verify_r1.py` in this directory. The script requires only Python’s standard library. All values entering a proof comparison are integers or `Fraction`s. Rational square roots are enclosed by integer square root after scaling. Machin’s identity and the alternating arctangent series enclose $\pi$. For $e^r$ the verifier sums through order 64 and bounds the remainder by the first omitted term times $1/(1-r/66)$. The cosine in the lower calculation uses a degree-39 Taylor formula, an explicit order-40 remainder and the real Lipschitz bound for the argument enclosure. Fixed-denominator rounding always expands an upper bound or interval. The timer never enters a proof comparison.

The source audit takes an HJM checkout at `7ab01d11acbed7dbc729486f0db0294dae082d00` and an extracted Peng ancillary directory. Run `python3 -B verify_r1.py --published HJM_REPO PENG_ANC`. It checks every embedded row against its source, reconstructs the integer-plus-error fibre assembly, checks all 41 polynomial coefficients, verifies the finite head from 404 coefficient intervals with one analytic-error subtraction, and checks all 768 contributing original circle panels against the 48 group bounds. The choice of cover endpoints, cutoff parameters and radii can be treated as arbitrary proposed witnesses. Their adequacy is tested by the verifier. [HJM source](https://github.com/christophsjones/RealGrothendieck/tree/7ab01d11acbed7dbc729486f0db0294dae082d00) · [Peng sources](https://arxiv.org/src/2610.24417v1/anc)

The accompanying `refs/R1_evidence.tar.xz` contains the pinned source packages, all twelve Peng dependency modules, and the final regenerated enclosures. `python3 -B verify_r1.py --audit-bundle` checks the published and freshly regenerated inputs offline. With the upstream build dependencies installed, `python -B verify_r1.py --rebuild-bundle NEW_DIRECTORY` regenerates both sets of scientific inputs offline, including the independent integer pair calculation in Section 7. The SHA-256 digest recorded in the verifier binds the 6,593,892-byte archive. Hashes identify the files, while the component mathematical verifiers establish their inequalities.

The HJM upstream command `python verify.py --lower --workers 4` regenerates its Gaussian interpolation and matrix inequalities, discrete graphs, flows and branch certificates. Peng’s upstream `python -B reproduce.py full --workdir NEW_DIRECTORY --workers 4` regenerates the Gaussian primitives, Fourier pair products, mixed-energy integrals and circle panels using outward ball arithmetic. The companion verifier accepts rebuilt data via `--fresh-hjm HJM_REPO HJM_OUTPUT` and `--fresh-peng PENG_ANC HEAD_JSON CIRCLE_JSON`. These comparisons also work when equivalent rigorous backends produce slightly different Peng coefficient enclosures, provided they establish the specified thresholds.

To regenerate the mathematical inputs and run the new arithmetic in sequence, use `python -B verify_r1.py --rebuild HJM_REPO PENG_ANC NEW_DIRECTORY` in an environment with the union of the authors’ build dependencies. The full path needs Python 3.12, `python-flint==0.8.0`, NumPy, Cython, setuptools, a C++17 compiler and GMP/MPFR development files. The direct two-directory mode downloads twelve modules pinned by hash. The bundled mode takes the same twelve modules from its local cache.

## 7. Independent reconstruction of the Fourier head

The full computation also evaluated (6) from freshly generated primitive enclosures. The sum over all 295,296 frequency pairs uses integer fixed point. This provides a second implementation of Peng’s most expensive polynomial calculation. It substitutes exact integer arithmetic with an explicit error budget for the original 512-bit polynomial compositions. The upstream Gaussian quadrature, its analytically certified lattice and truncation allowances, and the zero-frequency conventions are those of Peng §§4.1–4.3 and Appendix A. [Peng’s proof and code](https://arxiv.org/abs/2610.24417v1)

Write $N=404$ for the number of degree slots, $F=768$ for the number of positive frequencies, $\Delta=\pi/20$, $S=2^{58}$ and $\eta=1/S$. For node $u$ let $p_u=(\tilde p_k(u))_{k=0}^{403}$ and $v_u=(\widetilde V_j(u))_{j=0}^{403}$ be the finite spatial-quadrature and modified profile arrays of Peng (4.4). These are different from the preprocessing coefficients $p_m$ of $P$. The reconstructed intervals enclose the finite arrays. Round each entry to a multiple of $\eta$ and explicitly check both endpoints lie within $\eta$ of that value. The checked Euclidean norm ceilings for both original and rounded arrays are

\[
 \|p_u\|_2\le1.01,\qquad \|v_u\|_2\le a_u\le3,\qquad \sum_u a_u\le100.
\]

Each $a_u$ is obtained by integer square root of the squared rounded norm and a charge of $22/S$, covering both the square-root floor and $\sqrt{404}/S$. The primitive receipts also bind the ledger entry to its node index and the exact physical input.

For a pair $u,v$ let $K_k=(-1)^kp_{u,k}p_{v,k}$ and $W_j=v_{u,j}v_{v,j}$. The pair polynomial is $C K^4$ with $C=\sum_j W_jP^j$. All polynomial operations below take place modulo $z^{404}$. Truncation and the odd-degree projection are contractions in coefficient $\ell_1$. Rounding a vector of 404 coefficients to nearest at scale $S$ costs at most $202\eta$ in that norm.

1. Form rounded pointwise products $K^*,W^*$ from the rounded arrays. Cauchy–Schwarz bounds the two product perturbations by the operand norms times $\sqrt{404}\,\eta$ for each operand. Including product rounding gives $\|K-K^*\|_1\le250\eta$ and $\|W-W^*\|_1\le(204+21(a_u+a_v))\eta$. Both $K$ norms are at most $1.03$.
2. Square $K^*$ twice, rounding after each square. The error for the first square is at most $(2\cdot1.03\cdot250+202)\eta\le718\eta$. Both squared norms are at most $1.062$. The resulting fourth-power error is at most $(2\cdot1.062\cdot718+202)\eta<1730\eta$, and both fourth-power norms are at most $1.13$.
3. Precompute $P^j$ by repeatedly multiplying by the **exact** rational $P$ and rounding each coefficient at scale $2^{180}$. Since $\|P\|_1\le1$, the cumulative $\ell_1$ error through level $j$ is at most $202j/2^{180}$. At the coarser scale $S$ each stored power coefficient therefore differs from the exact coefficient by at most $\eta$. Its coefficient vector has norm at most $1+404\eta$. Use the rounded powers and rounded $W^*$, then round the composition once. Since $\|W\|_1\le a_ua_v$, the error is at most

\[
 \big[(204+21(a_u+a_v))(1+404\eta)+404a_u a_v+202\big]\eta
 \le (408+22(a_u+a_v)+404a_u a_v)\eta.
\]

4. Multiply the rounded composition and fourth power. Round each retained odd coefficient once. The $\ell_1$ error per pair is bounded by

\[
 \big[1.13(408+22(a_u+a_v)+404a_u a_v)+1730a_ua_v+202\big]\eta
 \le (670+25(a_u+a_v)+2190a_ua_v)\eta.
\]

Summing diagonal pairs once and off-diagonal pairs twice, then restoring the factor $4\Delta^2$ in Peng (4.5), gives a **single** total coefficient error

\[
 E_{\rm pairs}\le 4\Delta^2\eta\big(670F^2+50F\cdot100+2190\cdot100^2\big)
 \le 0.000000000144132429. \tag{11}
\]

All signed products use a 128-bit accumulator. The norm bounds above imply every pre-rounding dot product, including any partial sum in absolute value, is below $12S^2$. The absolute sum over all stored pair contributions in one degree is below $12F^2S$. These bounds fit signed 128-bit integers, and each individual rescaled coefficient is below $12S<2^{63}$. The native loop checks that it visited 295,296 pairs with total multiplicity 589,824.

The zero-node terms are evaluated separately with outward dyadic intervals at scale $2^{180}$. In Peng’s notation they are $\sum_{j\,\mathrm{odd}}(2\alpha_j z_j+z_j^2)P^j-4\sum_{k\,\mathrm{odd}}(2\eta_k t_k+t_k^2)z^k$. Each frequency sum, both cross terms, both squares, and the factor of four are included. For this correction the higher-precision powers use the error $202j/2^{180}$ from step 3. Multiplication of signed intervals uses all four corner products, followed by outward division. The head objective is 1-Lipschitz in the coefficient $\ell_1$ norm. Subtract the freshly regenerated quadrature allowance and (11) once each. The independent result is

\[
 c_1-\sum_{3\le n\le403}|c_n|\ \ge\ 0.882633490955880\ >\ 0.88263349.
\]

This component can be run separately as `python3 -B verify_r1.py --recompute-head PRIMITIVES NEW_JSON`. It uses the embedded C++20 integer loop and the standard-library Python code. The scientific inputs are the 768 regenerated node enclosures, zero node, and analytic-error record.

## 8. Observed verification

The standalone command exited **0** in **0.994525875 seconds** on the recorded run. The offline archive audit exited **0** in **5.087928083 seconds**. The principal output was

```text
Peano ratio squared 13/35, scalar intervals 30
game norm <= 0.56401215129518; K_G >= 50000000000000/28200607564759 > 1.77301144
near tail <= 0.00001736410862; far tail <= 0.00000057010658
full tail <= 0.00001793421520; K_G < 1.779706143292
```

The full scientific inputs were regenerated locally in stages. HJM’s directed MPFR computation regenerated all 35 fibres, checked 1,820 matrix inequalities, and rejected all 32 negative controls. The data link and all 70 rotation-tail checks passed. Peng’s analytic error plan and all 768 lattice primitive vectors were regenerated. The primitive stage took 1,614.738436958054 seconds on this machine. All 126 mixed-energy enclosures and all 2,048 circle panels were also regenerated. The 295,296 pair products were evaluated independently by the embedded integer implementation. The combined command that rebuilt the head from fresh primitives, compared both sets of regenerated endpoints, and ran the new proof exited **0** in **67.729360250 seconds**. Its finite-head lower bound was **0.882633490955880**. The original, slower Arb pair loop was superseded by this complete integer sum. These timings distinguish a compact certificate check from an integral-by-integral rebuild.

A second run using the packaged audit and the final integer-head code reproduced the head file byte for byte and exited 0 in 75.747045417 seconds. Lowering the first grouped angular ceiling by one was rejected at original panel 15. Deleting the first scalar cover interval was also rejected.
