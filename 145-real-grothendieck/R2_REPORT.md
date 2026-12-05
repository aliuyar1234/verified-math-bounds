# A perturbed Hermite game and a radial rounding scheme for the real Grothendieck constant

Track 145 · Round 2 · 4 December 2026

The new degree-21 game gives

\[
 \boxed{\quad 1.77321150574 < \frac{100000000000000}{56394851756937}
 \le K_G^{\mathbb R} < 1.779706143292.\quad}
\]

The lower endpoint increases by **0.00020005961** when the gain is rounded down. The upper endpoint comes from R1. The independent R2 radial construction proves **$K_G^{\mathbb R}\le1.781081905488803$**. The requested thresholds 1.774 and 1.77960 remain open in these calculations.

| Stage | Certified lower endpoint | Certified upper endpoint |
|---|---:|---:|
| R1 | $50000000000000/28200607564759$ | $<1.779706143292$ |
| R2, taking the strongest proved endpoint on each side | $100000000000000/56394851756937$ | $<1.779706143292$ |

The remaining interval has width below 0.006494637551. The new game still has an explicit response of at least 0.563840295611600, so the best possible result from fully solving this particular normalized game is below 1.7735518511. The gap to 1.774 therefore also requires a change to the new game. [Verifier](verify_r2.py) · [Rational witness and finite proof instructions](refs/R2_witness.json)

## 1. The lower-bound game

For standard Gaussian measure on $\mathbb R^n$, let $\Pi_m$ be the orthogonal projection onto normalized probabilists’ Hermites of total degree $m$. Our witness is $Q_n=\sum_{m=1,3,\ldots,21}q_m\Pi_m$. The eleven rational coefficients are `lower.q` in the witness. Write $v_n=\sup_{|f|,|g|\le1}|\langle f,Q_ng\rangle|$ and $v_\infty=\sup_n v_n$.

Since $q_1=1$ and $|q_m|\le1$, the vector function $L(X)=X/\sqrt n$ has $\langle L,Q_nL\rangle=1$. Its normalized version $U(X)=X/\|X\|$ satisfies $\|U-L\|_2^2\le\mathbb E(1-\|X\|^2/n)^2=2/n$. Hence its vector payoff is at least $1-2\sqrt{2/n}$. Approximate $U$ in $L^2$ by finite-partition conditional expectations. Their vector values are in the unit ball and may be padded to unit length in distinct orthogonal left and right directions. For a partition $(A_i)$ the real matrix $M_{ij}=\langle1_{A_i},Q_n1_{A_j}\rangle$ has sign optimum at most $v_n$. Passing to the two limits gives $K_G^{\mathbb R}\ge 1/v_\infty$. Conversely the vector payoff of this operator is at most one by its Hilbert-space operator norm, so its asymptotic vector value is exactly one.

### 1.1 A dimension-independent row with a fixed mean coordinate

Only the odd parts of $f,g$ contribute. Taking successive odd sign best responses suffices to bound the supremum. Put $h=(f+g)/2$, $k=(f-g)/2$. Then $h^2+k^2=1$. Rotate the first chaos of $h$ to the first coordinate $S$ and write $Y$ for the remaining independent coordinates. Put $a=\mathbb E[Sh]=\sqrt{2/\pi}\,x$, where $0\le x\le1$. The upper endpoint follows from $|h|\le1$.

For $N=7,9$ and a row’s rational weights $w_l$, let $B_N$ be the maximum of $N^{-1}\sum_{i,l}w_l\sigma_i\sigma_{i+l}$ over sign words with $\sigma_{i+N}=-\sigma_i$. Let $B=\sum B_N$ and $\Gamma_m=\sum_{N,l}w_l\cos^m(\pi l/N)$. On a Gaussian plane, evaluate an odd sign along the directions $i\pi/N$. The samples give an admissible sign word, and the degree-$m$ covariance at lag $l$ is $\cos^m(\pi l/N)$. Averaging for $f,g$ gives $\sum_{m\ \mathrm{odd}}\Gamma_m(\|\Pi_m h\|^2+\|\Pi_m k\|^2)\le B$. The first cosine dominates each subsequent positive cosine. The verified inequalities $w_1\ge\sum_{l>1}\max(0,-w_l)$ give $\Gamma_m\ge0$ for every positive $m$, including the infinite tail.

Set $d^h_m=q_m-\Gamma_m$ and $d^k_m=-q_m-\Gamma_m$ at retained odd degrees. Move the first $h$ coefficient outside the sum as $(1-\Gamma_1)a^2$ and set $d^h_1=0$. Set both sequences to zero elsewhere. For parity $p=0,1$, form the eleven-vector $u^h_p(Y)=(\mathbb E_S[\psi_{2j+p}(S)h(S,Y)])_{j=0}^{10}$, and define $u^k_p$ likewise. In a transverse Hermite multi-index of degree $r$, the remaining form is diagonal with entries $d_{2j+p+r}$. Only odd $p+r$ contribute. This follows by expanding in the product Hermite basis. The discarded degrees above 21 have nonpositive residual before truncation.

Each row may be multiplied by its positive rational `scale`. In the formulas below $C,B,\Gamma,H,K,l_h,l_k,t$ include this factor. For a row take the positive definite matrices $H_0,H_1,K_0,K_1$, vectors $l_h,l_k$ and scalar $t$ recorded in the source fibre. Its certified one-dimensional maximum $C$ bounds

\[
 F=\sum_p \big[(u^h_p)^T H_p u^h_p + (u^k_p)^T K_p u^k_p\big]
       +t(u^h_1)_0-2l_h^Tu^h_1-2l_k^Tu^k_1
\]

for every pair of bounded functions of $S$. Thus $\mathbb E_Y F\le C$. The calculation below proves the residual bound for the new $q$ using these fibre forms.

For each $r=1,\ldots,21$, check that $H_p+\eta_{h,p} I-\operatorname{diag}(d^h_{2j+p+r})$ and the corresponding matrix using $K_p,\eta_{k,p},d^k$ are positive definite on the required coordinates. **For $h,p=0,r=1$ omit coordinate zero.** This is an exact consequence of the first-chaos alignment. For $r>21$ positivity of the original matrices suffices. Bessel bounds each repair by its multiplier times the squared norm of the corresponding even or odd part in $S$.

The four repair charges admit a joint bound using the Boolean values at $S$ and $-S$. Write $(e_0,e_1,e_2,e_3)=(\eta_{h,0},\eta_{h,1},\eta_{k,0},\eta_{k,1})$ and $u=(h(S,Y)-h(-S,Y))/2$. At either point $(h,k)$ belongs to $\{(\pm1,0),(0,\pm1)\}$. If $|u|=1$, the local weighted sum of the four squared parity components is $e_1$. If $|u|=1/2$, all four squares equal $1/4$. If $u=0$, the local sum is at most $\max(e_0,e_2,e_3)$. Therefore it is at most $e_1+D(1-|u|)$, where

\[
D=\max\big(0,e_0-e_1,e_2-e_1,e_3-e_1,(e_0+e_1+e_2+e_3)/2-2e_1\big).
\]

Since $\mathbb E[Su]=a$, $\mathbb E[|S|(1-|u|)]\le\sqrt{2/\pi}(1-x)$. Among weights between zero and one with a specified Gaussian mass, the centered interval $[-b,b]$ of that mass minimizes the integral against $|S|$. Subtract the interval indicator and multiply by $|S|-b$ to prove the assertion, including weights depending on $Y$. The interval integral equals $\sqrt{2/\pi}(1-e^{-b^2/2})$. Consequently $\mathbb E(1-|u|)\le p(x)=\operatorname{erf}(\sqrt{-\log x})$, with $p(0)=1$. This gives the dimension-uniform charge $e_1+Dp(x)$.

For $r=0,p=1$, let $M_h=H_1+\eta_{h,1} I-\operatorname{diag}(d^h_{2j+1})$ and $M_k=K_1+\eta_{k,1} I-\operatorname{diag}(d^k_{2j+1})$. Partition $M_h=\left(\begin{smallmatrix}m&g^T\\g&D\end{smallmatrix}\right)$ and $l_h=(l_0,l')$. The verifier proves $D,M_k\succ0$ by interval $LDL^T$. The first coordinate of the mean $h$ vector is exactly $a$. Completing the square over its ten other coordinates gives

\[
 \sup_{z_0=a}\big(2l_h^Tz-z^TM_hz\big)
 = (l')^TD^{-1}l'+2(l_0-g^TD^{-1}l')a
   +(-m+g^TD^{-1}g)a^2.
\]

The $k$ contribution is at most $l_k^TM_k^{-1}l_k$. Add these expressions to $C+B+e_1-ta+(1-\Gamma_1)a^2+Dp(x)$. On each scalar subpanel, majorize $p$ by its tangent at the midpoint. Indeed $p'(x)=-\sqrt{2/\pi}/\sqrt{-2\log x}$ is decreasing. Continuity covers both endpoints. This leaves a quadratic majorant $P_i(x)$ on the subpanel. All inverse forms use triangular solves. For an interval $[L,R]$ and quadratic coefficient $b_2$, a safe maximum is $\max(P_i(L),P_i(R))+\max(0,-b_2)(R-L)^2/4$, by subtracting the chord. The rational intervals in `lower.cover` meet exactly and cover $[0,1]$. This proves the claimed global norm bound.

### 1.2 The one-dimensional fibre certificates

The archived HJM file `frozen_rows.json` contains the optimizer’s output, its sampled fibres and its dual matrices. The published `lower_rows.json` transcribes the frozen numbers as rationals. The verifier reads the same frozen decimal strings for both the new matrix checks and the inherited continuous fibre problems. It regenerates the Gaussian integrals and validates the integer graphs. An optimizer’s objective or a stored success flag cannot supply $C$.

Write the fibre form in the two original sign coordinates as $F(M)=M^TRM+\ell^TM$. For $\xi=2RM+\ell$, convexity bounds $F(M)-F(V\sigma)$ by $\xi^TM-\|V^T\xi\|_1$ with $\sigma=\operatorname{sign}(V^T\xi)$. Here $V$ consists of integrated quadratic Bernstein columns on $[-9,9]$. On each panel use the controls $p(a),2p((a+b)/2)-(p(a)+p(b))/2,p(b)$ with the positive Bernstein basis. Its triangle inequality bounds the last difference by the interpolation and exterior errors for the two Hermite polynomials represented by $\xi$.

Specifically, on $[0,1]$ put $J(t)=u^2(3-4u)/24$, $u=\min(t,1-t)$. Choosing $g'''=|p'''|$, the divided-difference remainder for $g\pm p$ gives $|p-Ip|\le\operatorname{sign}(1/2-t)(g-Ig)$. Three integrations by parts give $\int|p-Ip|\le\int J|p'''|$, since $J=J'=0$ at the endpoints and $-J'''=\operatorname{sign}(1/2-t)$. Direct integration gives $96^2\int J^2=13/35$. Cauchy–Schwarz on each scaled panel and then across the panels in a half-unit block gives the R1 factor $s=\sqrt{13/35}$ on the interior error. The density ratio on a panel of length $d$ in block $J_0$ is at most $\exp(d\max_{x\in J_0}|x|)$. If $E$ bounds interior plus exterior and $T$ bounds exterior alone, the new allowance is $sE+(1-s)T$.

For clarity, the derivative bound on block $J_0$ is computed from $D_{J_0}=\int_{J_0}\psi'''(\psi''')^T\,d\gamma$ and $G_I=\int_I\psi\psi^T\,d\gamma$ for every half-unit block and the two exterior intervals. For a sign moment $m$ and linear map $A$, $\|Am\|\le\sum_I\sqrt{\gamma(I)\operatorname{tr}(A G_I A^T)}$ by Cauchy–Schwarz. Apply this to $D_{J_0}^{1/2}(2RM+\ell)$ in the two channels. For the exterior apply the same bound with the exterior Gram matrix. Gaussian polynomial integrals reduce to $\Phi$, the density, and $\int_a^b\psi_j\,d\gamma=[\phi(a)\psi_{j-1}(a)-\phi(b)\psi_{j-1}(b)]/\sqrt j$ for $j>0$. This explains the error ledger regenerated by the verifier.

The discrete objective has scale $2^{44}$. The checker charges the actual errors of rounding the integral columns at $2^{42}$, the quadratic and linear forms at $2^{40}$, and each graph coefficient. The finite upper bound $U$ contributes exactly $U/2^{44}$. For a rectangle coordinate $u=v^T\sigma/\|v\|_1\in[L,R]$, adding a nonnegative multiple of $(u-L)(R-u)$ gives an unconstrained quadratic upper bound on the rectangle. Both children of every added subdivision are included. Cap rounding contributes half a unit per nonintegral coefficient contribution, rounded up.

For completeness, double each variable into positive and negative copies. An edge of weight $|b_{ij}|$ joins like copies when $b_{ij}>0$ and unlike copies otherwise. Terminal edges encode the linear coefficients. On a consistent cut the quadratic value equals its constant plus the sum of absolute coefficients less the cut capacity. A feasible flow therefore gives an upper bound. The code checks capacities, conservation and equality to a cut. A minimum cut and its sign-swapped reflection have equal capacity. For a consistent cut $z$, sort these two cuts and $z$ coordinatewise into a minimum, median and maximum. Sorting cannot increase the sum of the three cut capacities, edge by edge. The minimum and maximum each cost at least the optimum cut, so the median costs at most $z$. Its signs are consistent, and it respects every opposite pair in the minimum cut. Thus these pairs can be fixed in an optimizing assignment of the unconstrained quadratic. The remaining branches check both signs. A search limit returns an already proved upper bound. The new leaves and splits are in `lower.refinements`. The final checker uses the proposed branching decisions and proves the row ceiling that enters the theorem. The integer core bounds the coefficient absolute sum of every flow graph by $2^{60}$, bounds matrix-product intermediates by $2^{126}-1$, and checks each narrowing conversion. The branch heuristic selects a variable using integer row sums covered by the same graph budget.

## 2. A dimension-uniform obstruction for the old game

Use independent Gaussians $W,Y$, with grades 1 and 3. On $y\ge0$, let $b(y)$ be constant on the half-open intervals specified in `response`, including the last infinite interval, and extend it oddly. The strategy is $f(w,y)=\operatorname{sign}(w+b(y))$ and $g(w,y)=f(w,-y)$. If $A_{jk}=\mathbb E[f(W,Y)\psi_j(W)\psi_k(Y)]$, its score for any game in Section 1 is exactly

\[
 \sum_{j+3k\le21,\ j+k\ {\rm odd}}q_{j+3k}(-1)^k A_{jk}^2. \tag{1}
\]

To realize the graded coordinate in ordinary Gaussian spaces, use $N^{-1/2}\sum_{i=1}^N X_{i1}X_{i2}X_{i3}$ with disjoint triples, independent of $W$. Two copies built from coordinatewise $t$-correlated Gaussians converge by the bivariate central limit theorem to a standard pair of correlation $t^3$. For $|t|<1$ the jump boundaries of the strategy have limit probability zero. The corresponding noise correlations converge to the graded noise correlation. Each ordinary series has sum of absolute coefficients at most one by Hermite Parseval and Cauchy–Schwarz. Any coefficientwise convergent subsequence therefore represents the same limiting function inside the disk. Uniqueness of Taylor coefficients gives convergence at every individual degree. This proves that (1) is a lower bound for $v_\infty(q)$.

For a threshold $b$, the $W$ integrals are $\operatorname{erf}(b/\sqrt2)$ at $j=0$ and $2\phi(b)\psi_{j-1}(-b)/\sqrt j$ at $j>0$. Multiply by the corresponding bin integrals of $\psi_k(Y)$, and use reflection on the negative half-line. No tail estimate in Hermite degree occurs in (1). The old game has score at least **0.563848928428599**, so its best possible lower-bound conclusion $1/v_\infty$ is **below 1.773524698**. In particular the dimension-uniform asymptotic transfer for the original degree-21 game has a ceiling below 1.774. The distinct R1 ceiling of 1.773365 concerned the relaxation obtained from a particular finite row family. There is also a quantitative restriction on any replacement game. If $w_m$ are the signed weights in (1), a change of size $\delta=\max_{m\ge3}|q_m^{\rm new}-q_m|$ moves this score by at most $\delta\sum_{m\ge3}|w_m|$. The verifier gives the necessary change **$\delta>0.001604750912$** to reach 1.774 with $q_1=1$ and the same degree support.

## 3. An independent radial rounding map

Let $W,V,X_1,X_2$ be independent standard Gaussians, $s=(X_1^2+X_2^2)/2$, and $I_i$ the 46 bins in `radial.edges`, ending at infinity. For the listed rational half-angle parameter $u_i$ set $a_i=(1-u_i^2)/(1+u_i^2)$ and $b_i=2u_i/(1+u_i^2)$. In bin $i$ output $\operatorname{sign}(a_i W+b_i V)$. For cross inner product $z$ use correlations $P(z),-z,\rho z,\rho z$ in the four channels, with $\rho=999/1000$. Here $P$ is the degree-51 signed odd polynomial in `radial.poly`, with exact coefficient norm $9999999987/10^{10}$. Tensor powers and orthogonal direct sums realize its correlations because $\sum|p_j|\le1$. Independent private normal noise realizes the radial attenuation. Equivalently, integrating away that noise on each side gives a bounded rounding map on the original variables.

Conditioned on the two radial bins, the plane angle of a Gaussian gives cross sign correlation $(2/\pi)h_{ij}(z)$, where $h_{ij}(z)=\arcsin(a_i a_jP(z)-b_i b_jz)$. The radial variable has density $e^{-s}$ on $s\ge0$. Let $L_k$ be the ordinary Laguerre polynomials, orthonormal for this measure, and $d_{ik}=\int_{I_i}L_k(s)e^{-s}\,ds$. For a Gaussian radial pair of coordinate correlation $t$, its Laguerre correlation is $\mathbb E[L_k(s)L_l(s')]=\delta_{kl}t^{2k}$. Indeed the generating function is $(1-u)^{-1}\exp[-su/(1-u)]$. The Gaussian integral for the two radial Laplace variables is $\mathbb E e^{-As-Bs'}=((1+A)(1+B)-ABt^2)^{-1}$. Substituting the two generating functions gives $1/(1-uvt^2)$. At $t=1$ this gives orthonormality. Completeness follows from density of polynomials for the exponential measure, for example by uniqueness of the Laplace transform. Hence the normalized rounding kernel is

\[
 H(z)=\sum_{i,j} h_{ij}(z)\sum_{k\ge0}d_{ik}d_{jk}(\rho z)^{2k}.
\]

Its coefficient norm is finite. Each bin series has norm at most $\sqrt{p_i p_j}$ with $p_i=d_{i0}$, and $\|h_{ij}\|_1\le\pi/2$ by the nonnegative Taylor coefficients of arcsine and $|a_ia_j|+|b_ib_j|\le1$. For a matrix attaining vector optimum $V$, shared Gaussian rounding gives sign payoff $(2/\pi)\sum M_{ij}H(z_{ij})$. Each odd tensor power of the optimum vectors has absolute payoff at most $V$. Thus if $H(z)=\sum c_nz^n$, then $K_G^{\mathbb R}\le\pi/[2(c_1-\sum_{n\ge3}|c_n|)]$ whenever the denominator is positive.

### 3.1 Regenerating the head and both tails

Truncate the radial expansion after $G=2700$ and each arcsine expansion in $z$ after order $L=670$. Multiply the two finite polynomials fully and sum the signed products **before** taking absolute values. All terms entering this head are generated from the rational bin edges, slopes and preprocessing coefficients. The default and quick runs execute the same computation.

For a rational edge $t=a/b$, $k!b^k L_k(t)$ satisfies the integer recurrence $v_k=((2k-1)b-a)v_{k-1}-((k-1)b)^2v_{k-2}$, $v_0=1$, $v_{-1}=0$. The integral from $t$ to infinity for $k\ge1$ is $e^{-t}(L_k(t)-L_{k-1}(t))$ by the Laguerre derivative identity. At $k=0$ it is $e^{-t}$. The checker takes differences of these outward-enclosed half-line integrals. This integer recurrence avoids loss of precision in high-order Laguerre evaluation.

For each pair let $D_{ij}=a_i a_jP-b_i b_j z$. On the circle of radius $R=26/25$, the verifier encloses $|\Re D_{ij}|$ by checking the 513 equally spaced first-quadrant points and adding half a mesh width times $|a_ia_j|\sum k|p_k|R^k+|b_ib_j|R$. Oddness and conjugation cover the other quadrants. The harmonic maximum principle extends the enclosure to the disk. With pairwise real bound $d<1$ and $V=|a_i a_j|\sum|p_k|R^k+|b_ib_j|R$, the integral $\arcsin w=\int_0^1 w(1-t^2w^2)^{-1/2}dt$ gives $|h_{ij}|\le V/\sqrt{1-d^2}$. Here $|1-t^2w^2|\ge1-t^2(\Re w)^2$. Cauchy’s formula gives pairwise omitted coefficient norm $e_{ij}\le V R^{-L}/[(R-1)\sqrt{1-d^2}]$. The arc charge is $\sum_{ij}\sqrt{p_i p_j}\,e_{ij}$.

For the remaining radial terms put $E_{ik}=\sum_{p\ge i}d_{pk}$ and $\tau_i=E_{i0}-\sum_{k=0}^G E_{ik}^2$ for the half-line starting at edge $i$. Parseval identifies this with its omitted squared coefficients. For $k>0$, $E_{0k}=0$. Summation by parts in both bin indices gives

\[
 \sum_{ij}d_{ik}d_{jk}h_{ij}
 =\sum_{i,j\ge1}E_{ik}E_{jk}(h_{ij}-h_{i-1,j}-h_{i,j-1}+h_{i-1,j-1}).
\]

Compute the coefficient norm of each finite four-term difference and add the four corresponding arc charges $e_{ij}$. If this bound is $D^*_{ij}$, Cauchy–Schwarz bounds the full radial tail by $\rho^{2(G+1)}\sum_{i,j\ge1}\sqrt{\tau_i\tau_j}D^*_{ij}$. The arc charge above covers the retained radial levels. These estimates give the following outward bounds.

| Quantity | Certified value |
|---|---:|
| Maximum of $|\Re D_{ij}|$ on the contour | $\le0.955951351047$ |
| Radial tail | $\le0.0000041105009046$ |
| Arcsine tail on retained radial levels | $\le0.0000000030579591$ |
| Full $c_1-\sum_{n\ge3}|c_n|$ | $\ge0.881933796505447$ |
| Upper bound from this map | $\le1.781081905488803$ |

This four-channel construction improves on Krivine’s $\pi/(2\log(1+\sqrt2))$. R1 supplies the stronger global upper endpoint. No Peng coefficient interval, primitive, or circle panel enters this computation.

## 4. Search results and remaining headroom

The archived lower optimizer used a sampled fibre pool, rotation orders 7 and 9, and a final integer certification pass. At the old bottleneck its stored angular weights are around $10^{-6}$. We tested additional orders 3, 5, 11 and 13, anisotropic angular sampling in the distinguished and transverse coordinates, and a common perturbed multiplier across all rows. The certified gain comes from the changed game, the parity-sensitive estimates, conditioning on the first mean coordinate, and tighter bounds on the sign graphs. Every rotation inequality used in the final proof is specified in Section 1.1.

The upper search compared one through eight auxiliary coordinates and also tested 10, 12, 16 and 24, reoptimized the graph profiles in four through six auxiliary dimensions, and tested a separate grade-three channel. We also optimized a mixture of graph thresholds, hyperplanes, and two-variable sign tables. The following numbers are **floating-point search results for the same 18-component mixture**. The all-degree upper-bound theorem does not follow from these numbers.

| Last odd degree included | Estimated $c_1-\sum_{3\le n\le N}|c_n|$ | Head-only ratio |
|---:|---:|---:|
| 37 | 0.882668221774 | 1.779599953919 |
| 51 | 0.882663994070 | 1.779608477686 |
| 95 | 0.882657546644 | 1.779621476944 |
| 155 | 0.882654361871 | 1.779627898134 |

Adding coefficients through degree 51 already consumes the apparent margin at 1.77960. The degree-155 estimate leaves room below R1, but the infinite tail and the Gaussian quadratures for this particular mixture have not been certified. The candidate is retained for that reason. Its evaluator never participates in `verify_r2.py`.

In the exploratory data, graph components use $B(x)=\ell x+\sum b_k\sin(3kx/4)$, $U(s)=s+\sum u_k\sin(2ks)$, and $\operatorname{sign}(w+U(\sum B(x_i)))$ with reflected auxiliaries on the right. Every component’s stored odd polynomial defines the correlation of its first Gaussian. Each two-variable table uses the finite cutpoints $-6+j/15$, $0\le j\le180$, with two unbounded outer bins. Its second Gaussian has correlation $z^{\text{y_grade}}$. Each stored signed-byte table is row-major, zlib-compressed and base64-encoded. The evaluator takes the odd part on each side, normalizes the rational mixture weights to sum to one, and scales each polynomial by the larger of one and its coefficient norm. Reproduce the head calculation with `OPENBLAS_NUM_THREADS=1 python3 -B refs/estimate_r2_head.py --degree 95 --frequencies 260`. [Exploratory candidate](refs/R2_head_candidate.json.gz) · [Numerical evaluator](refs/estimate_r2_head.py)

## 5. Reproduction and formalization

Run `python3 -B verify_r2.py` in this directory. The full command rebuilds the Gaussian moments in 384-bit outward Arb arithmetic, constructs the integer sign graphs, verifies their rectangle and binary proofs, checks the new matrix inequalities and cover, and regenerates the radial proof and actual game responses. The finite searches use checked signed-integer arithmetic. Wall-clock time never enters a proof comparison. A C++17 compiler, Python 3.12 or newer, python-flint and NumPy are required for the full check. The script declares its Python dependencies in PEP 723 format. If the invoking interpreter lacks python-flint and `uv` is available, the script can fetch those dependencies into a temporary local directory. With the dependencies preinstalled, the scientific calculation runs offline.

`python3 -B verify_r2.py --quick` regenerates the entire upper proof and the two game responses. It verifies all lower matrix and coverage inequalities relative to the stored per-fibre rational receipts. Only the full invocation establishes those fibre ceilings from the continuous Gaussian problems and finite sign certificates. `--upper-only` needs no Round 1 evidence. The verifier embeds the proposed rational witness, so this mode can also be run from a copy of the script alone. The readable JSON next to the archive supplies the same proposed values. Use `--workers N` to control parallelism in the full replay.

The immutable archive supplies the original one-dimensional fibre data and sign-graph code. Its SHA-256 is `18db5dd06db94c455c7d9a0cd92193b401fc7f15d366ff8863e337bf2c57fcd7`. The verifier changes five binding conventions in its temporary copy of HJM’s analytic code to use public python-flint with rational strings and outward balls. The original source, report and verifier stay in place. The archive digest identifies the code being executed. The inequalities follow from the mathematical checks. [HJM’s paper](https://arxiv.org/abs/2610.10477v2) · [HJM’s certificate source](https://github.com/christophsjones/RealGrothendieck/tree/7ab01d11acbed7dbc729486f0db0294dae082d00/lower) · [Peng’s R1 comparison source](https://arxiv.org/abs/2610.24417v1)

The parity repair, constrained Schur complement and elementary Gaussian rearrangement are ready for a Lean implementation. Formalizing the numerical lower endpoint also requires checked Gaussian enclosures, Hermite projection identities, and an integer flow and branching checker. The independent radial map has a smaller formalization surface, with one Laguerre generating function, Gaussian sign rounding, Cauchy estimates and polynomial arithmetic. The exploratory mixture still needs an analytic tail and certified coefficient enclosures. No Lean proof is claimed here.

The final full command exited **0** in **571.841 seconds** and the quick check exited **0** in **64.390 seconds**. The cover used **22** distinct continuous fibres, **22** row intervals and **607** scalar subpanels. The receipt contains **100** replaced rectangle leaves and **1** whole binary graph refinement. The verifier proves every terminal bound from a feasible integer flow, or by substitution and exhaustive branching. A false preprocessing budget and a deliberately incompatible degree-three coefficient were both rejected.

The largest certified scalar upper endpoint occurred in row **9**. Its error ledger is below. Decimal ceilings are rounded outward. The rational interpolation input and exterior allowance are combined once, as shown in Section 1.2.

| Critical-row quantity | Certified value or outward ceiling |
|---|---:|
| Finite integer bound | $16551140648458/2^{44}$ |
| Reduction in the old finite integer bound | $1179163828/2^{44}$ |
| Fixed-point input error | 0.000000003033862 |
| Graph rounding error | 0.000000008142218 |
| Original interpolation plus exterior allowance $E$ | 0.000018829792817 |
| Exterior-only allowance $T$ | 0.000000000511383 |
| Global game norm after all charges and the scalar cover | $56394851756937/100000000000000$ |

The ordinary game response, the radial Gaussian integrals, its signed Taylor head, both analytic tails and the new game inequalities all use rational or outward arithmetic. The R1 archive audit was also rerun and reproduced its reported endpoints. A standalone copy of the R2 verifier passed `--upper-only` with neither a witness sidecar nor the R1 archive present. [Full run output](refs/R2_verification.txt)
