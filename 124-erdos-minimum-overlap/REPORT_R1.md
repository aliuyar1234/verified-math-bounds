# Erdős’s minimum overlap problem, round 1

**December 4, 2026. For every admissible measurable profile,**
\[
\boxed{\displaystyle \mu\ \ge\ \frac{190317975504227}{500000000000000}
      =0.380635951008454.}
\]

The strongest previous public lower bound I located was J. P. Samar’s December 3 certificate, whose exact rational floor is \(0.3806359418554163650082545\). I replayed it and strengthened its binding interval. The increase over that floor is \(9.1530376349917455\times10^{-9}\). The increase over White’s \(0.379005\) is \(0.001630951008454\), or 87.54% of the historical gap to \(0.380868\). The present result has a local machine-checkable certificate and a written mathematical proof. An independent external review of this refinement is pending. [Samar’s pinned release](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint) · [December 3 submission](https://github.com/teorth/optimizationproblems/pull/526) · [White](https://arxiv.org/abs/2201.05704)

There are two independently runnable proofs here. The requested continuous Fourier proof alone gives **\(0.380600\)** with **21 certificates covering 58 boxes**. The stronger theorem uses the **19 intervals** in Samar’s certificate, including 18 that already clear the new threshold. On the binding interval, a sharper variance estimate and **33 exact subintervals** suffice. Its proof uses the numerical data of Samar and Sonny. The two lower bounds do not add.

The supplied record comparison also missed Kim and Pilanci’s \(0.37912\), and continuous noninteger Fourier certificates appear in Eriksson’s work on \(0.3805\). A newer public upper-bound submission gives \(0.3808556290331312\), leaving \(0.0002196780246772\) above the present result. This run checked the lower-bound input and used that upper bound as a literature comparison. [Kim and Pilanci](https://arxiv.org/abs/2606.31182) · [Eriksson](https://github.com/lluiseriksson/erdos-36-minimum-overlap) · [Upper-bound submission](https://github.com/teorth/optimizationproblems/pull/494)

## Reproduction

Run these commands from this directory. The first verifies both lower bounds and all three ceilings described below. The second runs the adversarial examples. The pinned source and witnesses are included for offline replay once the Python dependencies are available.

~~~sh
uv run --python 3.13 r1_verify.py
uv run --python 3.13 r1_stress.py
~~~

To replay just the strongest theorem, Python’s standard library suffices. The last three commands search for the record threshold, new Fourier certificates, and feasible points of the Fourier relaxations, respectively. Solver output can vary with its version. The shipped certificates determine the stated results.

~~~sh
python3 r1_record.py
python3 r1_record.py --search
uv run --python 3.13 r1_solve.py --build --out regenerated.json
uv run --python 3.13 r1_ceiling.py --output regenerated_relaxed.json
~~~

The Fourier certificate is 21,775 bytes. The three ceiling witnesses together are 15,184 bytes. The inherited 19-interval certificate is 718,247 bytes compressed. Three SHA-256 checks pin the uncompressed original and both upstream checkers. Some upstream coefficients are encoded as binary floating-point numbers. Each denotes an exact dyadic rational. A floating-point Cholesky factor is only a suggested factor. Strict diagonal dominance of the reconstructed **integer residual** proves the matrix positive definite. The new comparison in the binding interval uses rational arithmetic throughout. The Fourier verifier imports FLINT/Arb and uses 144-bit balls. Neither verifier imports a numerical optimizer.

## Proof of the stronger bound

Write \(g=1-f\) on the support. Extend both functions separately by zero. Translate the support to \([0,2]\) for this proof. Let \(C(x)=\int f(t)g(t+x)\,dt\), let \(\Omega=\sup C\), and set \(T=0.380635951008454\). We show that assuming \(\Omega\le T\) contradicts an exact inequality on the binding interval. The other intervals already have lower bounds greater than \(T\).

### The signed inequality supplied by the source matrix

For the grid parameter \(n\), set \(\Delta=2/n\), \(T_\Delta(x)=(1-|x|/\Delta)_+/\Delta\), \(S_j=(T_\Delta*C)(j\Delta)\), and \(s=S_0\). The source weights are \(\mu_j,\lambda_i,\alpha\), with \(\lambda_i,\alpha\ge0\). Set \(\Phi=\sum_j\mu_jS_j\) and \(N=\sum_j I_j(\mu_j)_+\), where \(I_{\pm n}=1/2\) and the other \(I_j=1\).

Write the spin \(a=f-g\) in units of \(\Delta\), so its physical support becomes \([0,n]\). For uniform \(u\in[0,1]\), \(Z_i(u)\) is its integral over the part of \([i-u,i+1-u]\) inside the support, and \(c_i\) is the length of that part. The \(n+1\) indices are \(0,\ldots,n\). Define
\[
H=\sum_{i=0}^n\frac{-2(2i+1-n)}{n^2}Z_i,\qquad
Q=(Z_0+Z_n)^2+\sum_{i=1}^{n-1}Z_i^2,\qquad q=\mathbb E Q/n .
\]
Here \(\mathbb EH=h=\int xC(x)\,dx\). Write \(V=4/(\pi_{\rm lo}^2n^2)\), and let \(b\) be the source’s downward dyadic rounding of \(4/(\pi_{\rm hi}^2n^3)\). The original Bessel inequality gives \(G=V-\operatorname{Var}H-b\mathbb E Q\ge0\). Let \(L\) be the **exact smaller endpoint value of the base matrix certificate**, before Samar’s v4 scalar improvement. The signed inequality, with its previously bounded terms retained, is
\[
4\Phi\ \ge\ 4NL+\alpha G+\sum_i\lambda_i\,\mathbb E(c_i^2-Z_i^2).
\]
The lag-zero identity gives \(\sum_i\mathbb E(c_i^2-Z_i^2)=2ns\). Both statements follow by writing the product of the two cell masses as \((c_i+Z_i)(c_{i+j}-Z_{i+j})/4\) and averaging over the offset. The positive-semidefinite source matrix certifies the signed inequality after taking expectations. Its scalar endpoint calculation replaces \(\mathbb E H^2\) and the diagonal terms by upper bounds. Retaining their exact deficits gives the displayed signs. The original matrix, admissibility of its cuts, both endpoints, and the interval cover are replayed. [Matrix-to-integral derivation](https://github.com/Okidoki9903/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/source-proof.md) · [Sonny’s original framework](https://doi.org/10.5281/zenodo.24592093)

### A sharp variance bound for the moving grid

The new estimate is
\[
\boxed{\ \operatorname{Var}H\ \le\ \frac{(1-q)^2}{3n^2}.\ }
\]
It holds for every balanced measurable spin, including asymmetric profiles. The constant \(1/3\) is attained when every cell repeats the same balanced two-step pattern.

To prove it, first consider an absolutely continuous, period-one function \(F\) with \(-a\le F'\le b\), \(a,b>0\). Let \(m,M\) be its extrema, \(R=M-m\), and \(r=ab/(a+b)\). Traversing from a minimum to a maximum and back takes at least \(R/b+R/a\) units of time, so \(R\le r\). For any continuous \(\psi\ge0\), the same two arcs and the chain rule give
\[
\int_0^1\psi(F(t))\,dt\ \ge\ (1/a+1/b)\int_m^M\psi(v)\,dv .
\]
Use \(\psi(v)=(v-m)(M-v)\) on the range. Since variance is at most the mean square deviation from the midrange,
\[
\operatorname{Var}F\le R^2/4-R^3/(6r)\le r^2/12.
\]
The last polynomial is increasing on \([0,r]\). A zero derivative bound on either side forces a periodic \(F\) to be constant.

Now periodically extend the spin solely for this step. At a fixed phase \(u\), put \(X_i(v)=a(i-u+v)\) for \(0\le i<n\), \(0\le v\le1\), and \(B_i=\int_0^1 X_i(v)\,dv\). These \(B_i\) are the wrapped cell means, with \(\sum B_i=0\) and \(\sum B_i^2=Q(u)\). Let \(F_i\) be the mean-zero periodic primitive of \(X_i-B_i\). Its derivative lies between \(-1-B_i\) and \(1-B_i\). The lemma gives \(\|F_i\|_2\le(1-B_i^2)/\sqrt{48}\).

Differentiating the original moving cell integrals telescopes to \(H'(u)=-(4/n^2)\sum_{i=1}^n a(i-u)\) almost everywhere. Consequently the centered \(H\), up to a phase shift and reflection, equals \((4/n^2)\sum_i F_i\). The triangle inequality in \(L^2\) yields \(\sqrt{\operatorname{Var}H}\le(1-Q(u)/n)/(\sqrt3\,n)\) **for every phase \(u\)**. Averaging this inequality before squaring proves the estimate.

### The remaining rational calculation

Let \(z=1-q\). The endpoint lengths are \(1-u,u\), and \(|2\mathbb E Z_0Z_n|\le 1/3\). The zero-lag identity therefore gives
\[
nz=2ns+1/3-2\mathbb E Z_0Z_n,\qquad 2s\le z\le 2s+2/(3n).
\]
In particular, \(G\ge V-bn+bnz-z^2/(3n^2)\). The original inequality \(G\ge0\) can be used on any subinterval.

Use the source threshold \(\theta\ge0\) and let \(E_\theta=\sum_i(\theta-\lambda_i)_+\mathbb E c_i^2\), with endpoint expectations \(1/3\) and interior expectations 1. Then \(\sum_i\lambda_i\mathbb E(c_i^2-Z_i^2)\ge 2n\theta s-E_\theta\). Set \(b_0=n\theta/2+(-\mu_0)_+\) and \(w_j=\max(0,\min(\mu_j,\mu_{-j}))\).

The signed lag bound \(S_j+S_{-j}\le 6j s\) follows from subadditivity of \(D(t)=C(t)+C(-t)\) on \(t\ge0\). Three independently sampled Bernoulli labels with the local probabilities give the triangle inequality for disagreements. For the triangular smoothing, divide each full grid interval at two independent uniform points. Each of the three spacings has density \(2T_\Delta(t)\) on \([0,\Delta]\). For the two remaining uniform lengths \(U,V\), use \(U+V=2\min(U,V)+|U-V|\). Each of these three lengths has the same density. Together they give the factor \(6j\). [Flash631’s smoothing proof](https://github.com/Okidoki9903/unsolved-science/blob/83d2c4fc87114209e88684c0e25f2a7adbd0f649/submissions/solutions/MATH-10332/artifacts/flash631-continuum-lower/README.md)

Under \(\Omega\le T\), each positive interior weight pays at least the deficit between \(T\) and its smoothed overlap. Keeping both signs in each of the first 32 pairs gives the necessary inequality
\[
0\ \ge\ N(L-T)-E_\theta/4+b_0s
+\sum_{j=1}^{32}w_j(2T-6j s)_+ +\alpha G/4 .
\]
This sign is important. A strictly positive *lower* bound on the right contradicts \(\Omega\le T\).

Split \([0,T]\) at the distinct interior knots \(T/(3j)\) with \(w_j>0\). On each piece the terms preceding \(G\) are affine. The variance polynomial is concave in \(z\), so its minimum is at one of the two displayed affine endpoints in \(s\). Each substitution gives a concave quadratic in \(s\). Its minimum is again at an endpoint. The verifier takes the larger of this four-corner lower bound and the bound obtained from \(G\ge0\). The minimum over all 33 pieces exceeds \(7.4\times10^{-16}\), using exact fractions. The affected source interval is \(0\le h\le0.000375\), at \(n=500\). Reflection covers negative \(h\).

## The standalone continuous Fourier proof

Let \(F(\omega)=C_\omega+iS_\omega=\int e^{i\omega t}f(t)\,dt\) and \(s_\omega=2\sin(\omega)/\omega\). Changing variables to \(y=t+x\) gives
\[
\int e^{i\omega x}M(x)\,dx=\overline{F(\omega)}(s_\omega-F(\omega)).
\]
Thus the real part is \(s_\omega C_\omega-C_\omega^2-S_\omega^2\) and the imaginary part is \(-s_\omega S_\omega\) for every nonzero real \(\omega\). Integrating powers of \(y-t\) gives mass one,
\[
h=-2\int t f(t)\,dt,\quad \int x^2 M(x)\,dx=2/3+h^2/2,\quad
\int x^3 M(x)\,dx=-2\int(t+t^3)f(t)\,dt.
\]
For example, the density moments of \(f\) and \(g\) at order two add to \(2/3\), and their first moments are negatives of one another. White’s supplied v1 text has a factor \(-4/(m\pi)\) in Eq. (3.6) and \(-8/(m\pi)\) in Eqs. (5.6)–(5.7), with the same sine factor. Our Fourier formula fixes its own normalization independently. The alleged numerical cost of the discrepancy in White’s implementation was not established here. [White, arXiv v1](https://arxiv.org/abs/2201.05704v1)

Write \(c=C_\pi,d=S_\pi\). Reflection maps \((h,c,d)\) to \((-h,c,-d)\), and complementation maps it to \((-h,-c,-d)\). Each reverses \(M\). Their composition sends \((h,c,d)\) to \((h,-c,d)\) and preserves \(M\). We may therefore take \(h,c\ge0\) simultaneously. At positive \(h,c\) this group does not supply an independent sign change of \(d\). Since \(h=-\int t(2f(t)-1)\,dt\), \(|h|\le1\). Also \(|c|,|d|\le2/\pi<1\) by integrating the positive part of the corresponding sinusoid. We certify the larger box \([0,1]\times[0,1]\times[-1,1]\), which includes all feasible normalized triples. In particular \(h=2,c=1,d=\pm1\) are infeasible physical extremities.

For each row, let \(a,e,b,\gamma,\lambda_0,\lambda_1,\lambda_2,\tau\) be its scalar entries, and \(\mu_k,\nu_k,\bar c_k,\bar s_k\) its mode entries. The frequencies are \(\omega_k=\pi v_k\). Here \(\gamma,\tau,\mu_k\ge0\). Write
\[
\begin{aligned}
P(x)&=a+(b+\lambda_0)x-\gamma x^2
       -\sum_k\mu_k\cos(\omega_kx)+\sum_k\nu_k\sin(\omega_kx)+\tau\cos(\pi x),\\
R(t)&=e+2bt+\sum_k\mu_k(s_k-2\bar c_k)\cos(\omega_kt)
       +\sum_k(\nu_k s_k-2\mu_k\bar s_k)\sin(\omega_kt)
       +\lambda_1\cos(\pi t)+\lambda_2\sin(\pi t),\\
D(h,c,d)&=a+e-2\gamma/3-\sum_k\mu_k(\bar c_k^2+\bar s_k^2)
      +\lambda_0h-\gamma h^2/2+\lambda_1c+\lambda_2d-\tau(c^2+d^2).
\end{aligned}
\]
Direct substitution gives the exact difference
\[
\int PM+\int Rf-D=\sum_k\mu_k[(C_{\omega_k}-\bar c_k)^2+
(S_{\omega_k}-\bar s_k)^2]\ge0 .
\]
The data encode all input decimals as integers divided by \(10^{10}\). The separable concave quadratic \(D\) attains its minimum on each box at a corner. If \(\Omega\le t_0=0.380600\), then \(M(x)\le\min(t_0,2-|x|)\). The latter support bound is the length of intersection of the two unit-radius intervals. Consequently it suffices to check
\[
\min_{\rm box}D-\int_{-1}^1R_+ -\int_{-2}^2 P_+(x)\min(t_0,2-|x|)\,dx>0.
\]
The smallest certified margin exceeds \(5.63\times10^{-7}\). The net contribution of the tail cap depends on the individual certificate.

The verifier starts from the fixed full box. Each internal node splits its designated axis exactly at its rational midpoint and must supply both children. Each leaf checks a certificate at both endpoints of every coordinate. Shared faces cause no exclusions. This covers all 58 boxes with 21 rows. Their frequency lists have either 10 or 38 half-integer multiples of \(\pi\).

### Rigorous integration of the positive parts

On any segment of length \(\ell\), linear interpolation of a twice differentiable integrand \(p\) has error at most \(K\ell^2/8\), where \(K\ge\|p''\|_\infty\). The checker uses \(2|p_2|+\sum_k\omega_k^2(|A_k|+|B_k|)\) for \(p=p_0+p_1x+p_2x^2+\sum(A_k\cos+B_k\sin)\). If both endpoints, with this allowance, certify one sign, the checker integrates exactly on that segment or returns zero. Otherwise it bisects. On an unresolved segment shorter than \(2^{-27}\), the upper bound is its length times the maximum nonnegative endpoint-plus-error bound times the largest weight. This argument also covers arbitrarily small undetected positive pockets.

The weight is affine on the initial segments, which are split at the two cap transitions and at zero. For \(w(x)=u+vx\), the trigonometric antiderivative is
\[
w(x)\frac{A\sin(\omega x)-B\cos(\omega x)}{\omega}
+v\frac{A\cos(\omega x)+B\sin(\omega x)}{\omega^2}.
\]
Differentiation cancels the two \(v(A\sin-B\cos)/\omega\) terms and leaves \(w(A\cos+B\sin)\). The polynomial contribution integrates powers exactly. All sign decisions, primitives and positive-part bounds use outward enclosures. The checker computes both the unweighted and cap-weighted integrals of \(P_+\). The search grid does not appear in this proof.

## What limits the Fourier approach

The following are certified **upper bounds on the indicated relaxations**. Each uses an explicit symmetric pair \(f,M\). \(M\) is an independent relaxed variable. Those values do not supply upper bounds on the original overlap problem.

| Frequencies, with \(v=\omega/\pi\) | Certified feasible relaxed cap |
|---|---:|
| \(v=j/2,\ 1\le j\le38\) | 0.3806049255 |
| \(v=j/4,\ 1\le j\le76\), plus four off-grid modes | 0.3806081823 |
| \(v=j/8,\ 1\le j\le152\), plus the same four modes | 0.3806098968 |

The four additional \(v\)'s are \(0.371,1.337,4.715,7.823\). Each witness satisfies the **exact** cosine identities at both \(\pi\) and \(2\pi\), the remaining cosine upper inequalities, all sine identities, both density box constraints, the physical tail cap and the exact second moment. Symmetry gives the exact first and third moments and \(d_1=d_2=0\). Consequently even arbitrarily fine branching on \(c_2,d_2\), together with the cubic identity, cannot reach \(0.380610\) on these tested systems. The first system’s global relaxation value is bracketed between \(0.380600\) and \(0.3806049255\). The full infinite-frequency relaxation and unrestricted higher-moment relaxations have no proved ceiling here.

The profiles are step functions on half-intervals, reflected about zero. Given exact rational \(f\), integrate its trigonometric moments analytically. Keep all but four of the \(M\) heights rational and define those four as the unique solution enforcing mass, second moment, and the two exact cosine identities. Arb certifies the determinant is nonzero and encloses the exact solution, then checks all bounds and every remaining Fourier inequality. This is a feasible continuum witness, so a finer search mesh cannot remove it.

The gap to \(0.3807\) is \(0.000064048991546\). The tested finite Fourier systems cannot bridge it. In the stronger argument the only interval requiring improvement is near \(h=0\), and the upstream moment matrix there has grid parameter 500. The exact variance argument extracts a small further gain from that certificate. A larger improvement must supply a stronger inequality or stronger underlying certificate on that binding region.

## Adversarial checks

The numerical smoke test covers **105 feasible profiles** against every Fourier row. It includes asymmetric profiles, indicators, constant and symmetric cases, mass-preserving perturbations near the bottleneck, and Haugland’s 51-cell construction with its central cell adjusted to give exactly unit mass. Its peak was \(0.3809268534331\). All lags of such a profile are linear between neighboring grid knots, so the maximum occurs at a knot. The tests check mass, the first three moments, arbitrary-frequency real and imaginary identities, both symmetry maps, completion of squares, cap domination and box assignment. A separate exact-rational stress test checks the variance estimate on **72 offset examples**, including equality. Corrupt multipliers and an inflated record target are rejected. [Haugland’s step heights](https://arxiv.org/html/1609.08000)

## Local run results

| Check | Result | Elapsed wall time |
|---|---|---:|
| Full verifier, including both lower bounds and three relaxation ceilings | Exit 0 | 58.42 s |
| Fourier box proof within that run | 21 certificates, 58 leaves | 39.457 s |
| Strongest bound within that run | 19 source intervals, 33 additional pieces on the first | 14.694 s |
| Stress suite | Exit 0 | 7.32 s |

A second search reproduced both JSON deliverables byte for byte. The Fourier search took 67.1 s on that run. The SHA-256 values are `c8c4a375e7ea32875170c12071424ec74f088ffe7f4c0ee23a115fa61a7f23e8` for the Fourier/record certificate and `7545bddc7bbbaebda5637a6bd7ed56cc21ff93b7307022704535434dbf771ef0` for the relaxation witnesses. The solver reported inaccurate-optimum warnings on some proposals. Every reported bound above passed the independent checker.

[Full verifier](r1_verify.py) · [Record calculation](r1_record.py) · [Search](r1_solve.py) · [Stress suite](r1_stress.py) · [Ceiling search](r1_ceiling.py) · [Fourier/record certificate](r1_certificate.json) · [Relaxation witnesses](r1_relaxed.json) · [Verification output](r1_verified.log) · [Stress output](r1_stressed.log) · [Source attribution](r1_source/NOTICE.md)
