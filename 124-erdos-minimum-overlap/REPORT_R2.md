# Erdős’s minimum overlap problem, round 2

**Certified lower bound, December 4, 2026**

\[
\boxed{\displaystyle \mu\ge \frac{380635951724713}{10^{15}}=0.380635951724713.}
\]

The gain over R1 is **0.000000000716259**. The requested 0.380650 is **0.000014048275287** higher. The working proof combines Samar’s 500-cell matrix, R1’s variance bound, inequalities between different smoothing widths, and a positive remainder extracted from the matrix by integer arithmetic. The joint SDP experiments did not establish the requested jump.

| Comparator | Difference |
|---|---:|
| R1, 0.380635951008454 | +0.000000000716259 |
| Samar, 0.380635941855416 as quoted in the brief | +0.000000009869297 |
| Samar, replayed 25-place lower floor 0.3806359418554163650082545 | +0.0000000098692966349917455 |
| White, 0.379005 | +0.001630951724713 |
| Gap from this lower bound to the upper comparator 0.3808556290331312 | 0.0002196773084182 |

Using the shortened comparator 0.3808556 gives 88.130970%. Using all of its quoted digits closes **88.129587%** of the interval from White’s lower bound to the stated upper comparator. The upper comparator is taken from its separate submission. The theorem here concerns the lower bound. External review of the refinement is outstanding. [White](https://arxiv.org/abs/2201.05704) · [Samar’s lower submission](https://github.com/teorth/optimizationproblems/pull/526) · [Upper submission](https://github.com/teorth/optimizationproblems/pull/494)

## Reproduction

Run in this directory. The theorem verifier uses Python’s standard library. The builder uses HiGHS through SciPy to propose numbers. The verifier derives the bound again from the witnesses. The builder was reproduced with Python 3.13.13, NumPy 2.5.5, SciPy 1.18.1, CVXOPT 1.3.3, and threadpoolctl 3.8.0.

~~~sh
uv run --python 3.13 r2_verify.py
uv run --python 3.13 r2_stress.py
uv run --python 3.13 r2_solve.py --out regenerated-r2.json.gz
cmp r2_certificate.json.gz regenerated-r2.json.gz
~~~

The verifier checks the SHA-256 digests of the decompressed source certificate and both upstream checkers before reading their mathematics. It interprets the legacy JSON decimals as the exact dyadic rationals of their original binary64 representation. Decimal parsing and round-to-nearest, ties-to-even are implemented with integers. The matrix factorization, final inequalities, and interval-endpoint comparisons use only integers and rational numbers. The certificate contains 70 exact interval witnesses. [Verifier](r2_verify.py) · [Builder](r2_solve.py) · [Certificate](r2_certificate.json.gz) · [Stress suite](r2_stress.py) · [Upstream attribution and license](r1_source/NOTICE.md)

## 1. The source inequality and its positive remainder

Let \(f:[0,2]\to[0,1]\) have integral one and let \(g=1-f\) on this interval. Extend both functions by zero. Write \(C(x)=\int f(t)g(t+x)\,dt\), \(\Omega=\sup_x C(x)\), and \(a=f-g\). The problem asks for a lower bound uniform in \(f\). Set \(h=-\int_0^2(t-1)a(t)\,dt\). Then \(|h|\le1\). Reflection reverses its sign and preserves the peak, so the cover \([0,1]\) suffices.

Put \(\Delta=2/n\), \(T_d(x)=(1-|x|/d)_+/d\), \(S_j=(T_\Delta*C)(j\Delta)\), and \(s=S_0\). For a uniform offset \(u\) in \([0,1]\), set \(Z_i=\Delta^{-1}\int_{[(i-u)\Delta,(i+1-u)\Delta]}a\) and let \(c_i\) be the length of the portion inside the support in units of \(\Delta\). The indices are \(0,\ldots,n\). The endpoint lengths are \(1-u,u\), the interior lengths are one, \(|Z_i|\le c_i\), and \(\sum Z_i=0\). The probability of a given pair of points falling in cells separated by \(j\) is the corresponding linear tent. Integration of the two cell masses gives
\[
 S_j=\frac1{2n}\mathbb E\sum_i(c_i+Z_i)(c_{i+j}-Z_{i+j}),\qquad
 \mathbb E\sum_i Z_i^2=n-\tfrac13-2ns .
\]
Out-of-range subscripts contribute zero.

The source supplies signed weights \(\mu_j\), nonnegative \(\lambda_i,\alpha\), and a symmetric matrix \(M\) on \(v=(1,u-1/2,Z_0,\ldots,Z_n)\). Let \(I_{\pm n}=1/2\), other \(I_j=1\), \(N=\sum_j I_j(\mu_j)_+\), \(\Phi=\sum_j\mu_j S_j\), and let \(L\) be the smaller exact endpoint bound before v4’s scalar correction. For this matrix,
\[
 4\Phi\ge4NL+\mathbb E[v^TMv]+\alpha G+\sum_i\lambda_i\mathbb E(c_i^2-Z_i^2).
 \tag{1}
\]
Here \(H=\sum_i[-2(2i+1-n)/n^2]Z_i\), \(\mathbb EH=h\), \(Q=(Z_0+Z_n)^2+\sum_{i=1}^{n-1}Z_i^2\), and \(G=V-\operatorname{Var}H-b\mathbb E Q\). The source uses rational \(V\ge4/(\pi^2n^2)\) and \(0\le b\le4/(\pi^2n^3)\).

To see (1), expand the cell product. Its quadratic spin term is \(-Z^TWZ\), where \(W_{ik}=(\mu_{k-i}+\mu_{i-k})/n\). Its linear term is \(2Z^TKc\), with \(K_{ik}=(\mu_{k-i}-\mu_{i-k})/n\). The source matrix adds \(\alpha H^2-\beta H+\alpha bQ+\sum\lambda_i Z_i^2\), the offset polynomial, the balance equality, and the negative of its weighted cut polynomials. Take expectations. Balance vanishes, and the offset has first two centered moments zero and \(1/12\). The lower endpoint calculation subtracts \(\alpha(h^2+V)\) and \(\sum\lambda_i\mathbb E c_i^2\). Restoring their exact deficits gives (1). Discarding the other cut slacks is valid. The odd signed clique cuts follow by multilinearity and the fact that an odd integer square is at least one. The boundary and RLT cuts follow from products of nonnegative cell masses or their bounds. The endpoint quadratic is concave in \(h\). [Pinned matrix derivation](https://raw.githubusercontent.com/Okidoki9903/unsolved-science/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/source-proof.md)

On leaf zero the R2 verifier proves
\[
 M-4\gamma\,\operatorname{diag}(0,0,1,\ldots,1)\succ0,\qquad
 \gamma=7/10^{13}.
\]
This pays \(\gamma(n-1/3-2ns)\) on the right of (1) after division by four. Flash631 previously extracted a spectral margin from a different source matrix. Here the margin applies to the spin block of the pinned v4 matrix and its payment retains the actual trace. [Earlier margin extraction](https://raw.githubusercontent.com/Okidoki9903/unsolved-science/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md)

For each integer matrix \(A\) at positive scale \(d\), the checker constructs an integer triangular factor \(B\) at scale \(K=2^{80}\) using floor division and integer square roots. It then verifies symmetry and, in every row of \(R=K^2A-dBB^T\), the strict inequality \(R_{ii}>\sum_{j\ne i}|R_{ij}|\). Gershgorin proves \(R\succ0\) and \(BB^T\succeq0\). The factor-generation accuracy is immaterial once these integer inequalities pass.

## 2. Lag inequalities on several grids

Let \(D(x)=(C(x)+C(-x))/2\) and \(E_j^d=(T_d*D)(jd)\). For \(x,y\ge0\), \(D(x+y)\le D(x)+D(y)\). On the common intersection of all three shifted supports, take independent Bernoulli labels with the three local probabilities. If the two outer labels differ, at least one adjacent pair differs. Integrate and enlarge the domains of the two terms on the right. When the outer supports are disjoint the inequality follows from nonnegativity.

For positive integers \(j,k\), take three independent uniforms \(U,V,W\) of width \(d\). The two displacements \(jd+U-W\) and \(kd+W-V\) are nonnegative. They sum to \((j+k)d+U-V\). Expectation gives
\[
 E_{j+k}^d\le E_j^d+E_k^d.
\]
There is also a cross-scale inequality. Applying subadditivity \(m-1\) times to \(m(jd+U-V)\) gives \(E_j^{md}\le m E_j^d\) for integers \(j\ge1,m\ge2\).

For the inherited bound \(E_j^d\le3jE_0^d\), write the random displacement as \(j-1\) intervals of length \(d\) and the sum of two independent uniforms. Split each full interval at two independent uniform points. Each of its three spacings has density \(2T_d\) on \([0,d]\). For the two remaining uniforms \(U,V\), decompose their sum as twice their minimum plus \(|U-V|\). All three terms have that same marginal density. The expected cost of each spacing is \(E_0^d\). Subadditivity gives the claim.

Finally set \(d=\Delta/L_f\) where the integer refinement factor is \(L_f=24\). The exact refinement identity is
\[
 E_j^\Delta=\sum_{r=1-L_f}^{L_f-1}\frac{L_f-|r|}{L_f^2}
                      E_{|jL_f+r|}^d .
\]
Indeed, split each of the two independent full-width uniforms into its uniform fine-bin index and independent position within that bin. The difference of the two bin indices has the displayed triangular probabilities. Evenness accounts for the absolute value. No numerical quadrature enters.

## 3. Variance and the rational contradiction

Write \(z=1-\mathbb E Q/n\). The endpoint bound \(|2\mathbb E Z_0Z_n|\le1/3\) gives \(2s\le z\le 2s+2/(3n)\). The R1 estimate is \(\operatorname{Var}H\le z^2/(3n^2)\). For completeness, if a periodic primitive has slopes in \([-a,b]\), let \(r=ab/(a+b)\) and let \(R\) be its range. Traversing the range both ways gives \(R\le r\). The same two traversals show that its occupation integral of any nonnegative continuous function dominates \(r^{-1}\) times that function’s integral over the range. Apply this to \((x-\min)(\max-x)\) and use the squared deviation about the midrange. The variance is at most \(R^2/4-R^3/(6r)\le r^2/12\).

At a fixed grid phase let \(B_i\) be the \(n\) wrapped bin means. A centered periodic primitive in each bin of the spin minus \(B_i\) has slope bounds \([-1-B_i,1-B_i]\), so its \(L^2\) norm is at most \((1-B_i^2)/\sqrt{48}\). Differentiating the moving bins gives \(H'(u)=-(4/n^2)\sum_{i=1}^n a((i-u)\Delta)\). Since \(\sum B_i=0\), the centered \(H\), up to a common phase shift and reflection, is \(4/n^2\) times the sum of these primitives. The triangle inequality and then averaging over the fixed grid phase give \(\sqrt{\operatorname{Var}H}\le z/(\sqrt3 n)\). Zero slope on one side yields a constant primitive. The independent source Bessel bound gives \(G\ge0\). It follows by applying periodic Poincaré to \(H\) and Jensen to the wrapped bins after removing the average spin at each phase. Thus
\[
 G\ge \max\{0,V-bn+bnz-z^2/(3n^2)\}.
\]
The linear secant used in the diagnostic SDP follows from \((z-l)(z-r)\le0\) on \([l,r]\).

Assume \(\Omega\le t\), with \(t\) the stated rational theorem value. For the source threshold \(\theta\ge0\), set \(P_\theta=\sum (\theta-\lambda_i)_+\mathbb E c_i^2\). The diagonal term in (1) is at least \(2n\theta s-P_\theta\). Put \(x_p=E_p^d/t\in[0,1]\). The central normalized value \(s/t\) is an exact weighted sum of the \(x_p\) by refinement.

The checker retains the first 18 coarse lag pairs. For each such pair it keeps its common positive coefficient, or the larger of its two negative coefficients when both are negative. The remaining positive coefficients cost their cap. Remaining negative contributions have an upper bound of zero. It bounds unretained pairs by their individual caps. The central coefficient is \(\mu_0-n\theta/2\). This gives an explicit constant cap cost and a linear form in \(x\).

On a certified branch \(l\le s/t\le r\), add nonnegative multiples of \(r-s/t\), \(s/t-l\), and the three valid lag inequalities from Section 2 to that linear form. Bound its resulting coefficients \(v_p\) by \(\sum_p (v_p)_+\) on the unit box. Call the total upper coefficient \(D_*\). This operation needs no optimality claim about the supplied multipliers. Concavity bounds the variance polynomial below by its smaller value at \(z=2lt\) and \(z=2rt+2/(3n)\). Calling the resulting nonnegative lower bound \(G_*\), the necessary inequality is
\[
 0\ge NL-P_\theta/4+\alpha G_*/4+\gamma(n-1/3-2nrt)-tD_*.
\]
All 70 branches give a strictly positive right side. The verifier checks shared endpoints from 0 to 1 in \(s/t\). The smallest margin exceeds \(6.8359\times10^{-16}\).

This handles \(h\in[0,0.000375]\). The next four source leaves already exceed the theorem threshold. The 14 outer leaves, from \(h=0.006\) to 1, use their pinned certificates. The verifier replays all 19 matrices and checks the exact contiguous cover. The lower bound with the same fine-grid witnesses and the spectral payment disabled is 0.380635951386048 at 15 decimal places. R1’s value without either R2 refinement was 0.380635951008454.

## 4. What changed when the constraints were optimized jointly

The following are independently certified lower bounds on the **same** strip \(|h|\le0.0015\). They come from five separate 80-cell SDP searches. Replay all five with the standard-library command below. The differences measure the improvement of the shipped certificates. They do not establish the exact optima of the corresponding SDPs.

| Constraints in the 80-cell solve | Exact lower floor |
|---|---:|
| Symmetric lag caps, positivity, diagonal bounds, Bessel variance | 0.380594158223981 |
| Add small-lag subadditivity inside the SDP | 0.380620050097144 |
| Use the sharp variance secant on \([0,1]\) | 0.380620445868488 |
| Also add the smoothed lag triangle rows | 0.380620445927704 |
| Small-lag subadditivity, sharp secant, 200 separated weighted hypermetrics | 0.380621641938404 |

The first joint subadditivity step gained **0.000025891873163** at this resolution. The result on that grid still falls below R1. At 40 cells the corresponding four numerical values, before weighted cuts, were 0.3804811093, 0.3804811093, 0.3804834798, and 0.3804834797. The small nonmonotonicity in solver output illustrates why the main theorem uses exact replay.

~~~sh
python3 r2_joint.py
uv run --python 3.13 r2_solve.py --sdp 80
R2_SPLIT=1 uv run --python 3.13 r2_diagnostic.py --n 80 --mode b,s,sv,svt --hmax .0015
R2_SPLIT=1 uv run --python 3.13 r2_diagnostic.py --n 80 --mode svW --hmax .0015 --cuts 2
~~~

For these witnesses put \(U_{ik}=\mathbb E Z_i Z_k\). The symmetric lag is \((k_j-\sum_i U_{i,i+j})/(2n)\), with \(k_0=n-1/3\), \(k_n=1/6\), and \(k_j=n-j\) in between. Start from a nonnegative weighted sum of cap rows and subtract nonnegative multiples of the valid slack rows. What remains is a scalar plus \(\mathbb E Z^TMZ\). The certificates supply a rational \(\epsilon\ge0\). The checker eliminates \(Z_n=-\sum_{i<n}Z_i\), proves \(M+\epsilon I\) positive on that subspace by integer residuals, and charges at most \(\epsilon(n-1/3)\). Reflection-averaging each row is valid for this symmetric lag model. For the Bessel row the checker rounds its coefficient upwards to 0.405286, using \(\pi>3.14159\). [Exact joint checker](r2_joint.py) · [Five witnesses](r2_ablation.json.gz) · [Checked output](r2_joint_checked.log)

For the three \(z\) intervals \([0,.25],[.25,.5],[.5,1]\), the 80-cell joint numerical proposals were **0.38062185, 0.38062990, and 0.38080330**. The first interval remained binding. These values include the interval constraints as well as their variance secants.

The first-harmonic search used rationalized even weights \(b_i\) within \(5\times10^{-11}\) of \(-\cos(2\pi i/n)/n\). For \(Y=\sum b_iZ_i\), differentiation of the moving bin integrals gives \(|Y'|\le L_b=\sum_{i=1}^n|b_i-b_{i-1}|\). Two independent uniforms give \(\operatorname{Var}Y\le L_b^2/12\). Also \(|Y(u)-\mathbb EY|\le L_b/2\) by integrating \(L_b|u-v|\). Reflection followed by complementation sends \(Z_i(u)\) to \(-Z_{n-i}(1-u)\), preserves \(h,C\), and negates this even-weighted mean. This gives its nonnegative sign alongside \(h\ge0\). The branches here use the discrete harmonic mean. For \(\mathbb EY\in[l,r]\), its second moment is at most \((l+r)\mathbb EY-lr+L_b^2/12\). The box constraints also give the nonnegative products \((Y-l+L_b/2)(1\pm Z_i)\), \((r+L_b/2-Y)(1\pm Z_i)\), and \((1\pm Z_i)(1\pm Z_k)\).

| First-harmonic interval | Exact conditional 60-cell lower floor, two RLT separation rounds |
|---|---:|
| \([0,.35]\) | 0.382413110272964 |
| \([.35,.385]\) | 0.380641853538654 |
| \([.385,.395]\) | **0.380607016822318** |
| \([.395,.45]\) | 0.380723238194459 |
| \([.45,1]\) | 0.388306153079308 |

These five exact witnesses use harmonic secants and pair RLT separation. A numerical variant also using the harmonic range products reached roughly 0.38060874 with further separation in the middle interval. The exact checker verifies the shared weights and checks both the harmonic cover and the three-piece variance cover. A high conditional value elsewhere cannot determine the global minimum. Most diagnostic runs returned a nonoptimal termination flag. Only the exact witness evaluations enter theorem statements. [Conditional witnesses](r2_conditionals.json.gz) · [Exact conditional output](r2_conditionals_checked.log)

For conditional witnesses the quadratic can include a linear term in the spins. The checker homogenizes it with a leading constant coordinate, eliminates the balance equality, and checks the resulting matrix by integer residuals. The spectral repair then pays for the constant coordinate as well. To reproduce the conditional check run `python3 r2_joint.py --file r2_conditionals.json.gz`.

### Additional valid cuts tested

* **Weighted hypermetrics.** For distinct bounded spins and integer coefficients \(b_i\), the quantity \(\sum_{i<j} b_i b_j Z_iZ_j\) is at least \(((\sum b_i\bmod 2)-\sum b_i^2)/2\). The minimum of the multilinear expression on the cube occurs at a corner. At that corner complete the square and use the parity of the signed integer sum. The exact ablation includes a coefficient of magnitude two.
* **Subcell enumeration.** Split each of several interior cells into \(m\) pieces and average the \(m\) possible alignments with a common fine offset. For fixed fine offset, each coarse spin is the mean of \(m\) successive fine spins. For a proposed upper quadratic with nonnegative diagonal coefficients, the alignment average is convex in each fine spin separately. Within each alignment the selected coarse cells are disjoint, so cross terms cannot introduce negative squares. Successive maximization over the coordinates puts all fine spins at cube corners. The finite maximum can therefore be enumerated as an integer divided by \(m^3\). The numerical hull proposes coefficients. Enumeration evaluates their maxima. Up to six alignments of pairs and three alignments of triples were tested. On the 80-cell run the six separation rounds still gave less than 0.380623. [Subcell enumerator](r2_subcell.py)
* **Local variation.** The sliding unit-bin spin mean \(B(t)\) is 2-Lipschitz and \(|B|\le1\). For \(x,y\in[-1,1]\), \((x-y)^2\le3|\int_x^y(1-v^2)dv|\). At a given distance \(d\) that integral is smallest against an endpoint, where it is \(d^2-d^3/3\). The chain rule and the speed bound imply \(\mathbb E(Z_i-Z_j)^2\le6\sum_{r=i}^j d_r\), with \(d_r=1-\mathbb E Z_r^2\) for interior cells. Integration over the offsets covers each intervening cell with weight at most one. For a cross moment use \(P(x)=(3x-x^3)/2\). Since \(|P(x)-x|\le(1-x^2)/2\), the same argument gives \(|\mathbb E[(Z_i-Z_j)Z_k]|\le(d_i+d_j)/2+3\sum_{r=i}^j d_r\).
* **Physical cap and neighboring tents.** At displacement \(x\ge0\) each pair’s disagreement probability is at most one, the sum of its two success probabilities, and the sum of its two failure probabilities. Integration gives \(2D(x)\le\min(2-x,F_L+F_R,2(2-x)-F_L-F_R)\), where \(F_L,F_R\) are the two integrals of \(f\) over the paired intervals. The elementary signed-tent inequality \(E_1^d-b E_0^d\le\Omega(1+b)/(1+2b)\) for \(b\ge0\) follows by integrating the positive part of the signed kernel. In units of \(d\), its zero on the first unit interval is \(2b/(1+2b)\), and the second interval contributes \(1/2\). Neither diagnostic produced a winning certificate.
* **Spectral energy.** For wrapped grid spins \(B_i\), the Fourier energy of the averaged cells in residue class \(k\pmod n\) is \(\sum_{j\equiv k}\operatorname{sinc}^2(\pi j/n)|\widehat a_j|^2\), using \(\operatorname{sinc}(t)=\sin(t)/t\) and Fourier coefficients normalized by the period. Integrating a Fourier exponential over a cell gives the sinc factor, and averaging over the offset kills cross terms between distinct aliases. This identity extends from trigonometric polynomials by \(L^2\) convergence. Bound the sinc magnitude by its value at the least absolute residue and apply Parseval, \(\sum|\widehat a_j|^2\le1\). The positive Taylor series of \((\arcsin\sqrt{x})^2/x\), with \(x=\sin^2(\pi k/n)\), gives for any \(p\) the rigorous polynomial inequality
\[
 \sum_{r=0}^{p}\frac{2\,\mathbb E\sum_i |\nabla^rB_i|^2}
 {(r+1)^2\binom{2r+2}{r+1}}\le n .
\]
Here \(\nabla\) is the cyclic first difference. The coefficients follow by expanding \((\arcsin y)^2\); equivalently they follow from \((1-y^2)F''-yF'=2\), \(F(0)=F'(0)=0\). The additional 12th-order row had negligible effect in the tested solves.

### Transferring information about asymmetry between grids

Let \(A(x)=(C(x)-C(-x))/2\). Then \(|A|\le\Omega-D\), and \(A(x)=\tfrac14\int_0^x[a(t)-a(2-t)]dt\). Positive paired source coefficients give a piecewise-linear nonnegative weight \(W\) and a budget \(B=N(t-L)\) such that \(\int_0^2 W|A|\le B\) under \(\Omega\le t\). Specifically \(W=2\sum_{j\ge1}\min(\mu_j,\mu_{-j})_+ T_\Delta(x-j\Delta)\), omitting the end lag. This just retains the common part of the paired cap deficits in (1). One can reserve the first 32 pairs for the sharper R1 scalar calculation and use the remaining budget on the other lags.

On a different grid of size \(n\), choose odd weights equal to one on the left before index \(j\), decreasing linearly to zero over \(k\) intervals, and extend by negative reflection. Denote the resulting statistic by \(Y\). The random-grid expected weights interpolate linearly between adjacent nodal values. Integration by parts gives \(\mathbb E Y=(n^2/k)\int_{2j/n}^{2(j+k)/n} A(x)dx\). These weights have total variation two, so \(\operatorname{Var}Y\le1/3\). If \(w_*\) is a positive lower bound for \(W\) on this interval, then \(\mathbb E Y^2\le1/3+[n^2 B/(kw_*)]^2\). This row bounds genuine profile asymmetry. The stress suite checks its signed mean identity by independent rational integration. [Transfer calculation](r2_odd.py)

A related diagnostic used a half weight at each cutoff of an odd prefix, with normalization \(1/(2n)\). At any offset its difference from \(A(j\Delta)\) is at most \(\Delta/4\): each cutoff replaces the integral over a partial unit cell by half the full cell, whose error is at most one half. Since \(A\) is \(1/2\)-Lipschitz, triangular smoothing introduces at most \(\Delta/6\) more. Set \(e=5\Delta/12\). With \(U\ge\Omega\), the squared moment of that normalized prefix is at most \((U/2+2e)(U-E_j^\Delta)+e^2\), since the absolute smoothed signed lag is bounded by both \(U/2\) and \(U-E_j^\Delta\). It produced no measurable improvement at 80 cells.

## 5. Scaling and the remaining gap

| Grid | Numerical proposal | Search conditions |
|---:|---:|---|
| 40 | 0.38048348 | Joint small-lag and variance rows |
| 80 | 0.38062045 | Same families |
| 140 | 0.38062873 | Also included the transferred odd-prefix rows |
| 200 | 0.38063041 | Same transferred rows |
| 250 | 0.38063065 | Same transferred rows |
| 300 | 0.38063027 | Joint small-lag and variance rows |
| 500 | 0.38063593–0.38063595 | Perturbations of the existing matrix on its binding strip |

The 40- and 80-cell rows use \(|h|\le0.0015\). The 140-cell transferred row uses the same strip. The 200-, 250-, and 300-cell runs use \(|h|\le0.000375\). The 500-cell perturbations used several parameterizations, including signed changes to the first lags, spatially grouped diagonal weights, longer-range changes, and optional odd-prefix rows. An exact evaluation on a real feasible 500-cell primal point gives \(s=0.2240909412\), \(q=0.5518181176\), and \(\operatorname{Var}H=1.8799850\times10^{-11}\) for the balanced Haugland profile. Its peak is \(0.38092685343308697\ldots\). The moment solver’s optimal 500-cell primal matrix was not recovered. [Feasible-profile calculation](r2_profile500.py) · [Haugland](https://arxiv.org/abs/1609.08000)

The high harmonic branch is comparatively easy to exclude. Combining the hard first-harmonic interval \([.385,.395]\) with two \(z\) branches at 120 cells gave numerical proposals of **0.38062907** for \([0,.25]\) and **0.38064948** for \([.25,.5]\). Their verified lower floors are respectively **0.380629066657958** and **0.380649478093463**. The smaller energy-deficit branch controls this comparison.

Removing the first four sine directions from the 80-cell moment matrix raises a diagnostic objective to 0.38065138. Removing all odd directions gives 0.38087877, above the known upper comparator. Neither modification is admissible. Even an exactly symmetric profile relates opposite cells at offsets \(u\) and \(1-u\). Symmetry alone does not make their values equal at the same offset. The valid variance and signed-lag constraints leave enough freedom for a substantially lower objective. This identifies a limitation of the tested restrictions. A theoretical ceiling for the joint relaxation or the underlying problem remains open.

For the high-resolution comparison we optimized a 64-group piecewise-linear parameterization of the lag and diagonal weights, then verified the three resulting matrices separately. The certified 15-place floors were **0.380629184042677** at 250 cells, **0.380628932384607** at 500, and **0.380627201838536** at 700. They all apply to the binding strip \(|h|\le0.000375\). Increasing the number of cells while holding this parameterization restricted gave no improvement. The largest grid used 298 independent search variables. These results concern this parameterization, and give no upper ceiling on the unrestricted SDP. [Large-grid builder](r2_pooled.py) · [Scaling witnesses](r2_scaling.json.gz) · [Exact scaling replay](r2_scaling_checked.log) · [Search logs](r2_search.log)

The comparisons use exact proofs where a witness is supplied, and solver proposals elsewhere. In particular these experiments do not establish that finer grids, additional moments, or other hypermetric families cannot reach 0.380650 or 0.3808.

~~~sh
R2_SPLIT=1 uv run --python 3.13 r2_diagnostic.py --n 140 --mode svO --hmax .0015
R2_SPLIT=1 uv run --python 3.13 r2_diagnostic.py --n 250 --mode svO --hmax .000375
R2_SPLIT=1 uv run --python 3.13 r2_diagnostic.py --n 120 --mode svcR --cbox .385,.395 --zbox 0,.25 --hmax .000375 --cuts 2
R2_CAP=.380650 uv run --python 3.13 r2_matrix_search.py 0 16 24 .000375 candidate.json
uv run --python 3.13 r2_pooled.py --n 700 --groups 64
python3 r2_joint.py --file r2_scaling.json.gz
~~~

## 6. Verification and stress checks

The proof witness occupies 155,605 compressed bytes. A separate builder run reproduced its SHA-256 digest, `ace99792966226517bfe09c2cfbb7c85bd14be0394b36be6c6d8f15857c98c70`. Besides comparing every inherited leaf with its exact lower floor, the checker proves the stronger diagonal-shifted matrix on leaf zero. The two original checker files, their license, and all R1 deliverables remain available with the pinned input.

The stress suite constructs 105 balanced step functions, including Haugland’s published rounded heights with the middle cell set by the exact mass constraint, its asymmetric perturbations, indicators, alternating binary profiles, random balanced profiles, and a constant profile. It computes the lag curve from the step heights and integrates its product with each tent directly using exact piecewise quadratics. It independently integrates the affine moving bins and their quadratic moments. It also checks all **5,626 distinct lag rows** in the winning certificate on every profile, giving 590,730 row/profile checks. It checks lag addition, cross-scale dilation and refinement, variance secants, physical caps, local cell cuts and mean identities. Its seven rejection controls cover an increase of one unit in the last reported decimal, the requested 0.380650, a gap in the central cover, a negative multiplier, two out-of-domain cuts, and an indefinite matrix. On the recorded run, the full verifier exited **0** in **75.303 s** and the stress suite exited **0** in **77.720 s**. [Full verification log](r2_verified.log) · [Stress log](r2_stressed.log) · [Builder log](r2_rebuilt.log)

| Supplemental standard-library replay | Exit | Wall time |
|---|---:|---:|
| Five 80-cell joint ablations | 0 | 2.072 s |
| Ten harmonic and energy-interval witnesses | 0 | 4.422 s |
| Three pooled-grid witnesses through 700 cells | 0 | 76.226 s |

The global theorem requires only the main certificate. These three replays allow separate inspection of the search results. The 700-cell certificate establishes a lower floor for the indicated strip. It supplies no upper bound on the relaxation.
