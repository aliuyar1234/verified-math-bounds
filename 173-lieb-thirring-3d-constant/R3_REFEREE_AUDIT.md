VERDICT: SOUND (NO ERRORS FOUND)

# Track 173 · Round 3 referee audit

**Reviewed 12 December 2026.** The claim concerns the full spinless negative trace on \(\mathbb R^3\), with no symmetry, rank or support restriction on \(0\le V\in L^{5/2}\). I found no mathematical or certificate error invalidating either proof. This is a referee judgment. The exact code checks finite computations. The infinite-dimensional implications rely on the analysis below.

| Route | Interval for the proved upper factor | What it needs |
|---|---|---|
| §4.5 | \(1.141811640259993<R_{\rm short}<1.141811640259994\) | (4)–(6), elementary directional averaging, §4 and §5, A and D |
| §4.4 | \(1.131839427930977<R_{\rm base}<1.131839427930978\) | Adds the matrix and angular estimates in §§2–3, B and C |
| E | \(1.131230807106688<R_E<1.131230807106689\) | Changes the gradient estimates and dilations |
| J | \(1.129971171275824<R_{\rm cert}<1.129971171275825\) | Uses E.2 and the first estimate in E.3, with another family and a cubic trace comparison |

The last number bounds the optimum from above. The only lower endpoint claimed here for the unrestricted optimum is 1. The proof gives a relative reduction between 0.021416260131078 and 0.021416260131079 against \(2/\sqrt3\). The squared comparison \(3(1.13)^2=3.8307<4(0.9787)^2=3.83141476\) is strict. The gap below 1.13 is about \(2.883\times10^{-5}\). The short proof stands independently of the angular tables, E and J. E.1's perturbation does **not** enter J. F–I and K–M are unnecessary for either headline bound.

**Source snapshot.** All line references are to [R3_REPORT.md](R3_REPORT.md) and [verify_r3.py](verify_r3.py). The respective SHA-256 digests are `f6c87bfaa734da805c8d7faf0b71f285559a6e9763811b7a4bcd1d321972bb50` and `018863cd04100c5547e61b9b5b2e3b48aec1c56d4b58bbb36388574da93eea9b`. I read the prose and derivations throughout, checked the numerical witness tables against the executable data, ran both modes and did the further calculations recorded below. No source was changed.

## 1. Public comparison and citations

The best **public general** upper bound I could verify as of the date above is \(R_{1,3}\le 2/\sqrt3=1.1547005383792515\ldots\). [Read and Schulz, arXiv:2609.10478v2, Theorem 2 and §2](https://arxiv.org/pdf/2609.10478v2) explicitly state it for every \(d\ge1\). Their Proposition 4 supplies the Hilbert-valued line inequality. The scalar one-dimensional coefficient \(4/(3\sqrt3\pi)\) divided by \(2/(3\pi)\) equals \(2/\sqrt3\). Sharpness holds in dimension one. In dimension three lifting gives an upper bound. [The arXiv record](https://arxiv.org/abs/2609.10478) shows v2 dated 14 September 2026. I found no journal version of that result in the search. [The author's research page](https://sites.google.com/view/marvin-schulz/lieb-thirring-inequality) describes the higher-dimensional consequence.

The strongest **journal** bound I located for the unrestricted problem is \(1.44655\) in [Corso and Ried, CMP 406, 50 (2025), Corollary 1.7 and the discussion immediately following it](https://link.springer.com/article/10.1007/s00220-024-05216-y). That discussion explicitly extends the ordinary-Laplacian bound to all dimensions. The two older attributions in the review brief would give the wrong history. The report itself credits Read and Schulz correctly at lines 32 and 1206.

I searched arXiv and publisher records, the higher-dimensional and sum-of-eigenvalues literature, the 2026 DataCite title records including Zenodo, and the [recent public stability question](https://mathoverflow.net/questions/518450/quantitative-stability-of-the-sharp-operator-valued-lieb-thirring-inequality). I found no earlier publicly documented **strict** improvement on \(2/\sqrt3\) for the full, nonradial, exponent-one problem in three dimensions. A negative search cannot establish priority or exclude an unindexed result. I would omit any absolute “world first” claim.

### Citations to carry into a submission

* [Lieb and Thirring, PRL 35, 687–689 (1975)](https://doi.org/10.1103/PhysRevLett.35.687), [erratum](https://doi.org/10.1103/PhysRevLett.35.1116), and [their 1976 chapter in Studies in Mathematical Physics, pp. 269–303](https://collaborate.princeton.edu/en/publications/inequalities-for-the-moments-of-the-eigenvalues-of-the-schr%C3%B6dinge/) for the kinetic and spectral inequalities and conjecture.
* [Laptev and Weidl, Acta Math. 184, 87–111 (2000)](https://arxiv.org/pdf/math-ph/9903007) for the operator-valued \(3/2\) endpoint and dimension lifting. Credit the Aizenman–Lieb moment integration in (16) and its weighted use in (16t).
* [Dolbeault, Laptev and Loss, JEMS 10, 1121–1126 (2008), Theorems 1–2](https://ems.press/content/serial-article-files/31653?nt=1) give \(2/(3\sqrt3)\) on the line, hence relative factor \(\pi/\sqrt3=1.813799\ldots\). [Frank, Hundertmark, Jex and Nam, JEMS 23, 2583–2600 (2021), Theorem 1](https://ems.press/content/serial-article-files/32567) give \(1.456\) in every dimension.
* [Hundertmark, Kunstmann, Ried and Vugalter, Invent. Math. 231, 111–167 (2023)](https://link.springer.com/article/10.1007/s00222-022-01144-7) develop the CLR method behind the related variational problem. The zero-moment counting problem has different constants. Cite Corso–Ried and Read–Schulz above for the subsequent bounds.
* [Frank, Gontier and Lewin, CMP 384, 1783–1828 (2021), Theorems 1–2](https://arxiv.org/pdf/2002.04964) imply a strict rank-two gain over rank one here. Their three-dimensional disproof for exponents strictly between \(1/2\) and 1 excludes the endpoint 1. The value 0.8627 is a numerical crossing exponent. [Their separate periodic paper, Conjecture 1.2 and discussion](https://arxiv.org/pdf/2010.02981) discusses onset at 1 in three dimensions. [Frank, Laptev and Weidl (2022)](https://doi.org/10.1017/9781009218436) give the broader spectral and normalization background.
* For the gradient terms cite [Nam](https://arxiv.org/abs/1704.07188) and [Seiringer and Solovej](https://arxiv.org/abs/2303.04504). For the single-state argument retain [Cordero-Erausquin, Nazaret and Villani](https://doi.org/10.1016/S0001-8708(03)00080-X). Identify the Araki–Lieb–Thirring trace comparison in E.2 and I.6 even though the report proves the needed version.
* The [October 2026 matrix-potential manuscript](https://github.com/openai/math/tree/main/preprints/Sharp-one-dimensional-Lieb-Thirring-inequalities-for-matrix-potentials-October-5-2026) and [Corso–Garrigue, arXiv:2610.30887](https://arxiv.org/abs/2610.30887) concern one dimension. [Baur, arXiv:2611.21347](https://arxiv.org/abs/2611.21347) treats one particle in dimension two as the exponent tends to zero. None supplies the competing general theorem.
* I checked the following public Zenodo records via the repository API and DataCite. [Yi Yu, 25062986, 10 December](https://doi.org/10.5281/zenodo.25062986) treats bounded radial wells with \(r^2V\le1/2\), giving \(432\pi/(625\sqrt5)\) for that restricted class. [Yi Yu, 25021395, 9 December](https://doi.org/10.5281/zenodo.25021395) concerns radial potentials in Dirichlet wedges and half-spaces. [Zixuan He, 24914312, 7 December](https://doi.org/10.5281/zenodo.24914312) gives a dimension-independent remainder for the **line** inequality and explicitly leaves a uniform improvement after lifting open. Only the first two are radial notes. I used the records to establish scope, without refereeing the separate manuscripts.

## 2. Analytical audit of the general estimates

### 2.1. Constants and Fourier calculations, lines 34–115, 426–462, 1038–1059

With a single scalar state per momentum cell and kinetic operator \(-\Delta\), the multiplier measure is \(dp/(2\pi)^d\). In three dimensions
\[
 (2\pi)^{-3}4\pi(1/3-1/5)=1/(15\pi^2),\qquad
 (2\pi)^{-3}4\pi/3=1/(6\pi^2).
\]
The dual coefficient is \(K_{\rm cl}=(3/5)(6\pi^2)^{2/3}\). Maximizing \(Vq-K_{\rm cl}kq^{5/3}\) gives \(k^{-3/2} V^{5/2}/(15\pi^2)\). A free spin degeneracy \(q_s\) would multiply the spectral constant by \(q_s\) and scale the kinetic constant by \(q_s^{-2/3}\). No such multiplicity enters the report. The finite row space labels orbitals. The fiber in a slice stores variables integrated out.

I recover \(2/(3\pi),1/(8\pi),3/16,8/(15\pi),5/32\) for the other classical coefficients at \((1,1),(1,2),(3/2,1),(2,1),(5/2,1)\). The relevant products for lifting agree. The line Gram transform is a compression of a unitary, including for complex orbitals. Thus its singular values are at most one. Orthogonal slicing preserves the global identity Gram matrix. It need not preserve orthogonality at an individual base point.

In (4) there are six sectors after fixing the three frequencies to sum to zero. The coefficient is \((\pi^2/4)6/(2\pi)^2=3/8\). The mixed term in the norm square in (5) is \(\int\mathrm{tr}\,M Q'\), with the negative sign on \(M'\) after integration by parts. The half-line field is defined directly by the integral. The positive and negative modes give two copies of the real part against \(Q\). In (6) the two same-sign products carry the minus sign. Splitting each opposite-sign integral at the diagonal yields the two different orderings \(G_z^*G_s F_t\) and \(G_z^*F_sG_t\), with coefficient \(1/2\) after conjugate pairing. An arbitrary permutation of the matrices would be invalid. Ordinary Fubini applies by Schwartz decay and bounded \(h(r)/r\).

For a scalar projection with kernel \(\gamma\), \(\mathrm{tr}\,Q(x)Q(y)=|\gamma(x,y)|^2\). Independently, the Fourier transform of \(|x|^{-2}\) in dimension three is \(2\pi^2/|k|\), obtained by integrating the Gaussian transform in \(|x|^{-2}=\int_0^\infty e^{-t|x|^2}dt\). Hence
\[
 \iint\frac{|\gamma(x,y)|^2}{|x-y|^2}\,dx\,dy
 =\frac1{4\pi}\int\frac{\|F(k)\|_{\rm HS}^2}{|k|}\,dk
 =\bar B=2\pi\,\mathbb E_e C_e .
\]
The last equality follows also in real space from the two signs of the line separation, giving \(4\pi/2\). The diagonal singularity is locally integrable in three dimensions. In the plane the same polar calculation gives \(\bar B=2\pi\int\mathrm{tr}\,Q^2\). Averaging directional kinetic energy gives \(T/d\), so the exchange assertion reads \(D\le 2 R_X T/3\), exactly the amount needed in (14a). The average applies to the whole inequality. It cannot be imposed on every fixed plane.

In (15), \(G'=-2Q\), the two limits are \(D,-D\), and \(-(\mathrm{tr}\,G^3)'/6=\mathrm{tr}\,G^2Q\) gives the boundary term \(+\mathrm{tr}\,D^3/3\). Completing the square pointwise gives \(3/16\). The beta factors \(3\pi/8\) and \(16/15\) give \(8/(15\pi)\). A slice diagonalization occurs only on the finite span of the slices. The integrated pre- and post-comparison expressions are measurable without choosing eigenvectors measurably. There is no transverse derivative of a selected eigenvector.

### 2.2. The local matrix inequality, Appendix A

I checked (17) including its remainder. The two derivatives of \(Q\) in \(\Phi'\) together contribute \(\mathrm{Re}\,\mathrm{tr}\,U'^* M U\). Differentiating the analytic series for the left-right average gives the stated divided differences, with radius strictly larger than \(1/2\) for \(\eta<\pi\). This handles eigenvalue collisions. The equation \(C-PCP=D_1QD_1\) gives \(C\ge0\) by norm convergence since \(\|P\|<1\). Individual real cubic cycles can be negative. Cyclic averaging of the fourth differences gives \(2\mathrm{tr}(KCK)\), which is nonnegative.

For the fourth-power representation, \(h_0''=(2/t^2-1)h_0\) and the cosine integral give \(0\le 2/t-h'_0/h_0\le t/4\), hence \(0\le4/t^2-(h'_0/h_0)^2\le1\) on the stated range. The cusp contributes \(d/2\) on one side. The derivative of the weighted cosine quotient in line 1233 gives the total variation bound and Schur factor \(\pi/4<1\). Integrating \(-r_{xy}=k\) from the diagonal gives the **plus** double integral in line 1235. The step functions divided by \(\sqrt2\) have squared distance \(r\). The sign fourth moment gives the asserted combination for \(r^2\). Compact support removes the boundary term before \(\eta\uparrow\pi\). No singular field is evaluated at the limiting parameter.

### 2.3. Short proof, matrix Nash inequality and weighted lift

Taking \(h(r)=ar\) gives a cost \(a^2H/2\) and (4) gives \(H\le8T/3\). At \(a=\sqrt3/2\) this yields \(T\ge\sqrt3 B/4\). This alone supplies (14a) with \(R_*=2/\sqrt3\).

For (16a), \(C(r)\ge0\) because the trace of the product of two positive matrices is a squared Hilbert–Schmidt norm. The difference \(dr-d\mu\) is a positive measure even with the atoms present. Autocorrelation takes the transform \(\|\widehat B\|_{\rm HS}^2\) with precisely one inverse Fourier factor. The \(L^1\) and \(H^1\) assumptions justify integration of the mass, the quadratic frequency term and the finite signed measure. Under \(B(cy)\) the derivative, mass square and \(L^2\) square scale by \(c,c^{-2},c^{-1}\), giving \(c=b^{-1/3}\). I independently certified the scalar multiplier below.

In (16c) put \(w=\rho+\delta\). Directly differentiating in the new coordinate gives the old-coordinate density \(w^{-1}\|Q'-\rho' Q/(3w)\|_{\rm HS}^2\). At positive density the limiting expression is
\[
 \tfrac{16}{9}|(\sqrt\rho)'|^2+
 2\rho\big(|v'|^2-|v^*v'|^2\big)
 \le 2|u'|^2-\tfrac29|(\sqrt\rho)'|^2 .
\]
This sign survives division by two. The phase term is favorable. The two prelimit terms are bounded by \(4|u'|^2\) and \(2|u'|^2\). The norm has zero derivative almost everywhere on its zero set. Thus the regularization, global coordinate inverse and dominated convergence are legitimate. The trace term has the same positive eigenvalues whether formed on orbitals or on the fiber. Its coefficient \(b/2=2\pi/R_X\) consumes \(2T/3\) after averaging. The remaining line supplies \(T/3\) and the positive term is \(W_0/27\). Throughout, \(W_0=\int|\nabla\sqrt\rho|^2\le T\). Replacing the whole kinetic energy by \(W_0\) would destroy the proof.

In (16w) the two powers of \(A\) cancel in the cross term before integration by parts. No derivative of the weight appears. The gain on a transverse slice uses \(\mathrm{Tr}\,AS^2-\mathrm{Tr}(A^{1/4}SA^{1/4})^2=\|[A^{1/2},S]\|_{\rm HS}^2/2\). The weights change by \(a\mapsto a^{3/4}\) and \(v\mapsto a^{-1/4}v\). This preserves the other derivatives and the last norm gradient. The one-dimensional substitution has speed \(a\). The transverse power becomes \(a^{-4/3}\rho_v^{5/3}\), with \(K_N=\kappa4^{2/3}/2\). Maximization gives \(r_N/(15\pi)\) in (16e).

The shifted weights \(\sqrt{(4s_i-t)_+}\) with \(dt/(2\pi\sqrt t)\) integrate to \(s_i\). The two costs integrate to \(2s_i^2\), and the power contributes \(5/32\). Although this measure has infinite total mass, the quadratic-over-linear expression for the norm gradient is homogeneous and subadditive under integration by Cauchy–Schwarz. This gives the needed direction in (16t) with no probability normalization. Substitution of \(a^{1/2}V\) and \(a^{3/4}\) gives \(a^3 V^3\). Maximizing this cubic comparison yields (16f).

Compression of \(a^2\) and scalar Jensen in its eigenvectors give the upper penalty bound \(\mathrm{tr}D_v^3\le\int a^6\rho\). With the density exponent \(1/9\) the extra cost per coordinate is \((1+\xi_j/9)^2-1\), reduced in the last coordinate by \((1+\xi_3/9)^2/9\). The finite regularizations are smooth and bounded away from zero. Products containing logarithmic derivatives are dominated by kinetic energy densities via \(\rho|\partial\log(\rho+\delta)|^2\le4|\partial\sqrt\rho|^2\). The averaged cost is \(c=0.137217078189300\ldots>0\). The weighted sum of the two lower bounds cancels \(W_0\) exactly. With \(g=1/27\), I obtain
\[
 k_1=(r_N R)^{-2/3},\quad k_2=(8\pi/r_N)^{2/3}/K_{\rm cl},
 \quad R_{\rm out}=\big((c+g)/(c k_1+g k_2)\big)^{3/2}.
\]
Using \(R_*\) and \(R_X\) separately gives the first two rows of the opening table.


### 2.4. The stronger exchange bound, lines 115–424 and Appendices B–C

I tried to invalidate the angular gain independently of the short route.

1. **Three frequencies.** The extra quadratic form \(A-gg^T/W\) is positive. Each of its real rank-one summands contributes a nonnegative integrated field cost. That statement need not hold pointwise in frequency. With the three isometries at \(z,t,0\), the common component in (7) is obtained by inserting \(YY^*\). Both perpendicular squared norms and the residual inner product enter. Expansion of the three ordered products cancels the mixed smaller-frequency terms and gives precisely (8), including the \(-3c/4\) subtraction. For (9b) the second block acts on the two arrays with a minus sign on the rotated second one. Undoing the change costs \(2\mu r-2\mu\,\mathrm{Re}\langle a^\perp,b^\perp\rangle\). The first block controls either sign. Unitarity gives both column sums, including null singular directions. The functions \(B_1,B_2\) must be common to all \(i\) at fixed band. The maxima in (11) achieve this.
2. **Directional projection.** Since \(\partial_e U\) lies in the first harmonic, projection changes only the cost. The operators in (9f) are bounded by the uniform absolute angular integrals. In two dimensions the successive odd multipliers have increments \((-1)^j/j\) and minimum \(\log2-1\). In three dimensions integration of the Legendre difference gives the stated increments. In particular \(b_3=\log2-5/8>0\). The ratio of successive prefactors is exactly \(N/D\) in line 228. The polynomial in line 232 has positive coefficients \(72,486,964,736,192\) in ascending powers of \(j\). The separate \(j=2\) and central-binomial bounds suffice. The minima decrease to zero since bounded angular truncations are compact and converge in norm. Thus no hidden negative harmonic survives in 3D.
3. **Triangle signs.** Flipping a field frequency also flips the odd angular kernel. All four terms give the same ordered trace. The cyclic changes preserve volume, trace order, and the parallelogram area. The sum of adjusted interior angles equals \(\pi\) or zero on acute or obtuse triangles, respectively. I get \(h_2=1/(6\pi), h_3=1/(12\pi^2)\). The original radial decay and angular integrability justify cycling before discarding null sets. The level decomposition into partial isometries proves (9c) even for a signed or complex trace. The reflected order uses the other intermediate projection. Diagonalizing the two-dimensional spans of the principal vectors gives the positive eigenvalues \(f_a(r_i)/2\) and the top \(n\) eigenvalues \(1+r_i(2l-k)\) in the two factors. The extra average divides by two again. Coinciding vectors lose only a zero direction. This gives (9d) without assuming simultaneous diagonalization.
4. **Costs.** On each half-region the Jacobian is \(k\). Substituting \(xk\) and \((1-x)k\) gives the two inverse squares and the stated \(\omega_j\). The first band has identically zero \(B_1\), essential at \(p=0\). The two factors of \(1/2\) give \(Z/4\). In 2D the extra identity term from (9f) costs \((4/3)\alpha\theta\tau^2\bar T\), with the other changes in line 319. This yields (13a).
5. **Level assignment.** In both dimensions \(3h_d s_ds_{d-1}=2\). The factor \(d\omega=2\,dp\,d\phi/\sin\phi\) and the radius measure \(|k|\,d|k|\) follow. Restoring all three choices of longest side before truncating the product is important. The three telescoping errors cost at most \(\epsilon\int r^2 d\mu_d\int d\omega/p\). The latter angular integral equals \(4\sum_{j\ge0}(2j+1)^{-2}\le6\). The allowance \(8\epsilon\) suffices. For each positive level assignment the largest length divided by level length selects a single surviving indicator. The longest side can be a different vector, leading to the factor two on \(\mathcal W_1\). The reflected vector is uniform in direction after averaging over the frame, and the radius substitution contributes \(v^{-2}\). The exponents in the restrictions are \(j-i\) for \(\mathcal P\) and \(i-j\) for \(\mathcal R\). The law of the vectors requires no radial assumption on \(r\).
6. **Interpolation.** The initial interval uses conjugation by \(\mathrm{diag}(t,t,1,1)\) with \(h=d=b=\mu=0\). Ordinary linear interpolation down to zero would have been unsafe. The maxima divided by \(y^2\) are nondecreasing there. The \(D/y^2\) test includes both endpoints and the only possible stationary point \(-2b/a\) per linear segment. Coefficients in (12b) increase with level, and the derivative of \(f_a\) increases on the upper piece. Convexity holds separately on the two sides of \(0.465\), an exact knot. The chord majorizes the true cost even if a rounded endpoint is artificially enlarged. The mixed Bernstein coefficient bounds every polynomial participating in each maximum. Dividing by the corresponding positive coefficient \(x^2,xy,y^2\) is legitimate. At zero both sides vanish. The certified minimum exceeds \(1/(2R_X)=0.437896624867974\ldots\).

### 2.5. Refinement E, lines 1711–1964

* In (E1) the derivative of the signed integral contributes \(-2\) times the slice. Symmetrizing the two weights gives exponent \((1-e+2+e)/2=3/2\) on each side. The compression error (E2) bounds the symmetric kernel integral by inserting the original orthogonal projection between two multiplications by \(a^2\). Bessel applies at fixed \(x\) to the scalar function of \(y\) including its sign. With \(t=\exp v\) the displayed hyperbolic ratio has exactly the factor \(\sinh^2(ev/2)\). Convexity in the squared parameter bounds \(\cosh((1+e)v)\) using weights \(1/4,1/2,1/4\) at \(0,1,4\). Cauchy–Schwarz then gives \(\nu=1+3e^2/4\).
* On the rectangle, \(\mathcal V\) is bounded multiplication for fixed regularization. The Dirichlet form has compact resolvent by norm equivalence and compact embedding. Diagonalization, scalar completion and Bessel reduce (E4) to \(\sum\sigma_i^2/8\). The three-lines argument is applied on the support of the finite-rank factor. At \(z=1/3\), \(p_i^{5/6}s_i\) sums to \((\sum s_i^6)^{1/6}\). The bound on the other edge is a Hilbert–Schmidt norm. This proves the claimed direction of the trace comparison.
* Multiplying the first set of rows by \(fb^{-1/2}\) with \(A=bf^2/h_y\) gives the compressed multiplier \(f^4/h_y\). Its cube yields \(M\). The next speed \(b^{3/4}F h_z^{-1/2}\) preserves the Gram matrix and gives exactly the \(h_z\)-weighted derivative and \(b^{-4/3}\omega\) in (E6). The \(1/9\) norm term changes both the mixed and square terms. Slicing and extension on bounded intervals use zero trace and positive Lipschitz speeds. Testing the weak equations by \(H\phi_i\) is permitted for each \(t>0\). There is no differentiated jump at the switches.
* Subtracting the two derivative budgets reduces the condition to a negative semidefinite quadratic in \(\partial_j\sqrt{q_j}\) and \(Z_j\sqrt{q_j}\). Its Schur complement is (E7). At \(r=1\) the linear coefficient vanishes and \(b_j^2+d_jP=d_j^2+P^2/4\). All three slope regimes give the tabulated bounds. The endpoint \(x>1\) obeys \(M\le H_0w_0^2\zeta^{-13/4}<4H_0-2\).
* With \(2dt/(\pi\sqrt t)\), the added \(2t\rho_t\) integrates to \(\sum\sigma_i^2/2\). Reversing the \(\tau_t\) integral gives the negative convolution in \(\mathcal B\). The singularity at zero is integrable since \(p<1/2\). On the upper interval \((\mathcal B/\sqrt t)'<0\), and it starts at zero. On the lower interval the change \(x=u^{16}\) gives weight \(16u^6\). The factor of four between \(\sum\sigma_i^2/2\) and \(\sum\sigma_i^2/8\) yields (E8). A separate quadrature gives \(1.00112440184466\), below the exact upper certificate \(1.001126069766012\).
* On recombination, the two transverse Gram costs cancel. With \(\partial\log V=\partial\log Y\) the mixed term gives \(+2d_j(1+\xi_{j+1}/9)W^0_{j+1}\) on the right, and the square contributes \(-k_j W^0_{j+1}\). This verifies each sign of (E9), including the negative \(C_3\). On the gain side the factor \(l_3\) multiplies the line inequality **before** averaging, with \(b=4\pi/(l_3R_X)\). The exchange charge remains unchanged. On the cost side the dilation preserves mass and multiplies \(I\) by \((\prod m_j)^{1/3}\). Averaging permutations divides by \(\sum m_j/3\). These distinct operations justify (E10).

### 2.6. Added states J, lines 2741–2914

This is the most delicate new step. It would be false to simply infer \(A^2\le W^2\) from \(A\le W\). The concrete example at line 1180 already violates the corresponding trace bound.

**Cubic error.** Put \(e=\mathrm{Tr}\,ERR^*\) and \(g=\mathrm{Tr}\,GR^*R\) temporarily. Block multiplication gives \(\Delta=2e+g,\ I_0=e+g\) and \(\iint b\,\mathrm{Re}\,\overline P B=(g-e)/2=3I_0/2-\Delta\). The kernel identity for \(X\) follows from \(2PWP=PW+WP-B\). In its squared norm the \(B\) term is \(I_0/4-\iint b|B|^2/(4s)\). Moving \(I_0/4\) into the \(P\) term gives exactly \(1-6\alpha\) after subtracting \(\alpha\Delta\). Completion of the square yields (J2), with all four Bernstein coefficients strictly positive. The dual norm of \(Y\) is \((\mathrm{Tr}\,WY^2)^{1/2}\) by kernel symmetry. Thus \(3\sqrt{\alpha\Delta}\sqrt{\mathrm{Tr}\,WY^2}\le\Delta+(9\alpha/4)\mathrm{Tr}\,WY^2\). The terms \(AY^2,Y^3\) admit the stated trace bounds by positivity. This proves (J1), including for noncommuting \(P,Q,W\).

**Continuum family.** The Fourier projections compressed to the box are contractions. With \(dt/t\), \(f_t^2\) gives the gamma density \(s^3e^{-s}/3!\) times \(\delta_0 h\). The third and fifth moments are \(6!/3!\) and \(8!/3!\). They give \(B_0=0.017915904\) and \(D_0=0.005201058594816\) with the factors \(1/(6\pi^2)\) and \(3/5\) accounted for. Thus \(Q\le\delta_0 I\) and \(\mathrm{Tr}Q=B_0\mathrm{Tr}P\). The enlarged \(P+Q\) need **not** be a contraction. The only inequality applied to it, (J5), accepts arbitrary positive finite-energy ensembles.

For the quadratic penalty the two Hilbert–Schmidt bounds follow by dropping either Fourier projection. The choice of \(\omega\) depends on \(t,v\) alone because \(w=C\sigma^{2/3}\). Under the density weighted by the cubed minimum, the sum of the scaled radii has shape 11. The minimum ratio is \(11/32\), and the hyperbolic cosine estimate uses mean 11 and mean reciprocal \(1/10\), giving \(1931/1890\). With \(h^2\le h\) this gives exactly (J3). Differentiating \(f_t\) at fixed momentum cutoff gives the bracket in line 2854. Under the density measure the law is shape 7, so the bracket has mean 1 and second moment \(1+7h^2/9\). The real-amplitude and imaginary phase derivatives have zero real cross term. In particular \(16B_0/9\) has to be charged in the limit.

**Passages to limits.** At fixed \(\delta>0\) the family is square integrable with values in \(H_0^1\) by the two moments and gradient bound. Finite simple approximation controls the integrated quadratic forms, trace norm of the density operator, and by telescoping the cubic cost. The derivative of the summed density converges in \(L^1\) by the product rule and Cauchy–Schwarz. This does not require the approximants themselves to meet the occupation bound. Use (J3) on the limiting operator at fixed \(\delta\), then take \(\delta\downarrow0\) on the fixed box. The remaining gradient terms are dominated as in §4. The density gain is \((1+B_0)^2/M^{1/3}\). The kinetic subtraction \(D_0\) occurs **inside** the dilation factor. This recovers (J6) and (J7). In particular
\[
  k_a\simeq0.91519695127944,\quad k_b^+\simeq0.94927656295321,\qquad
  g_*\simeq0.03762492651382,\quad c^+\simeq0.15750204539918.
\]
Both cancellation weights are positive. Their weighted kinetic coefficient is in \((0.921768276977133,0.921768276977134)\). I also evaluated the formulas independently at 72 decimal digits and obtained \(1.12997117127582458155907185227545\ldots\).

### 2.7. General potentials, contractions and lower endpoint, lines 650–669

Smooth nonnegative approximation in \(L^{5/2}\) works first for fixed smooth orbitals. Testing the normalized one-state bound with \(tW\) and scaling back gives the displayed \(L^{10/3}\) estimate. Density of smooth test functions extends it to \(H^1\). Taking \(t\) large gives arbitrarily small relative form bound for a fixed \(V\). The closed form and its self-adjoint operator are thus well defined. Finite Gram correction preserves convergence and gives orthonormal trials in the limit. The bounded negative spectral interval lies in the operator domain in the sense that the entire negative spectral subspace is contained there. Partial orthonormal bases realize the trace from below even before knowing it is finite. Trace class follows, hence discrete negative spectrum away from zero. No finite-rank assumption on the actual negative projection is used.

For positive contractions, integration of finite spectral projections and then approximation by \(\gamma^{1/2}P_N\gamma^{1/2}\) preserves the order bound. Kinetic trace and density pass monotonically. Pointwise duality has the stated exponent and coefficient. The cube lower test counts the positive octant with spacing \(\pi/A\) and no degeneracy. Both boundary grids give the same limit. The relative error bound \(30\sqrt3(1+\pi/A)^3/A\) follows from the volume and a Lipschitz constant of two. This yields \(1\le R_{1,3}\) and leaves the question of equality open.


## 3. Exact arithmetic and verifier correspondence

The script rejects optimized execution. I found no binary floating-point coefficient in the certificate. Integer scaling in the fixed-point routines is accompanied by separate error estimates. A decimal pair printed for a **bound** encloses the calculated bound, which can differ from the actual integral or optimal constant. For example, the number printed for (E8) is the integrated majorant.

| Verifier lines and routines | Independent check of coverage and rounding |
|---|---|
| 9–83, 93–134, 1554–1567, decimal, show, up, roots, atan_inv, pi_interval, log_normal, log_bounds, logfast, primitive | Floor and negative-floor ceilings are correct also at signed arguments. Integer square and cube roots bracket the scaled rational because an integer power below a real number is below its floor. Both Machin doublings stay on the correct tangent branch. Alternating sums straddle each arctangent. For the logarithm \(u\le1/3\), the normal tail is \(2u^{2n+1}/((2n+1)(1-u^2))\). In logfast the maintained power after 32 terms is \(u^{65}\). The factor \(9/(4\cdot65)\) covers the tail. The sign of the extracted binary exponent is handled by min/max. Width \(1000/10^{26}\), half-width times 100 and one floor unit cost under \(10^{-21}\). The zero primitive is exact. |
| 136–267, disk_table, reflection_lens, angular_budget | I differentiated C and H in (C1) and the two reflected primitives. The acute cosine interval has upper endpoint \(\min(p,1/p)\) and the stated lower endpoint. The reciprocal substitution reverses limits in \(\mathcal R\). Tests use squared rational radii for the absent pieces. Floor perturbations of at most \(10^{-30}\), even through a zero of \(x\log\lvert x\rvert\), cost under \(10^{-27}\) per primitive by integrating the logarithm. Twelve terms fit the \(10^{-19}\) allowance. All subtractions in \(\mathcal W_1\) use the opposite enclosure, including the half factors. Other weights are nonnegative. The level primitive is accumulated from the smallest levels upwards. I independently checked all 8,281 ordered disk pairs and 91 values of each reflected function with 72-digit decimal logarithms. The smallest measured positive-disk distance to either enclosure endpoint was about \(1.26\times10^{-19}\). |
| 269–762, pd, cov_data, polarize, cov_calibrate | I matched the 48 knot data, 3,960 table integers in 15 blocks, the 47 levels and 31 atom pairs to the report. I recomputed leading principal determinants by expansion using rational entries read from the report. The outer determinant is \(327448094579853937/10^{30}>0\). The minimum full determinant over 360 four-by-four matrices is about \(1.025\times10^{-15}\), and over 345 nonzero two-by-two matrices about \(1.130\times10^{-15}\). All leading minors passed. The other 15 two-by-two blocks are zero. The code tests 737 vertex and 736 mixed coefficients, with no end-panel omission. The zero first-band charge is explicitly checked. The worst pair is (140,141). |
| 765–852, angular_checks, normalization_checks | Correct spherical and polar prefactors, finite-sum polynomial test with enough distinct arguments for the degree, positive logarithm reserve, plane denominator in (13a), classical constants, moment identities, cube error and orientation of the spectral interval. The short branch does not depend on these sample identities. |
| 853–1084, check_matrices | The Laurent test deliberately removes the zero Fourier coefficient. It cannot alone justify discarding a diagonal mode in a discrete model. The continuum diagonal is null. The 30 signed-block tests and 225 reflected examples are diagnostics. At line 1038 the script tests \(+2\mu\,\mathrm{outer}\le\mathrm{orth}\), while undoing the replacement uses the negative sign. Both follow from the same PSD block by flipping one vector. Line 1048 checks the combined inequality directly. I also ran the example in memory with the absolute value instead, and all 30 cases passed. This is an optional strengthening of the example, with no missing step in the universal proof. |
| 1087–1210, exact_int, radial, transport_checks, gaussian2, weighted_line_trial, joint_obstruction | Integer radial exponents, the telescoping interpolation and cancellation of \(\pi^2\) check out. Negative exponents reverse log endpoints. Contributions are floored/ceiled before summing, then compared with opposing log endpoints. The signed plane Gaussian calculation is rational. The two interval Gaussian mixtures have positive coefficients and logarithms, and all denominators use the opposite endpoints. |
| 1213–1445, shell_trials, bubble_checks, triangle_checks, coulomb_obstruction, exchange_obstruction, check_trials | The shell polynomial degrees and integer sums suffice. The determinant test uses \(t>0\) with at most one positive eigenvalue. Twelve bisections return upper endpoints. The classical square root is lower. The \(1/512\) interpolation error is smaller than the grid margin. The triangle grid is illustrative. The Coulomb polynomial and exchange logarithmic moments are exact. Positive Gram pivots and multiplication back verify the projection lower test. The sech, Gaussian, and rational one-state scales are consistent. |
| 1450–1551, nash_check | All frequencies are covered, as detailed below. The support, total mass, depth and two recursive children are checked. The returned lower bound includes the original interval error after subdivision. |
| 1570–1655, gradient_checks | Correct exponents, beta factors, spectral conversion, \(R_*^2=4/3\) and \(R_X^2\). The short branch returns after the non-angular calculation. The rational interval for a positive weighted mean uses matching low and high endpoints. The reciprocal cube and root reverse endpoints. |
| 1658–1772, tilt_certificate and refined_checks | All three regimes of (E7) and the \(r=1\) exception checked. For (E8), \(0<J<16\) makes \(\mathcal P\) nonnegative. Each chosen \(t>0\) gives \(\sqrt{\mathcal P}\le(\mathcal P+t^2)/(2t)\). The code integrates \(\mathcal P^3+t^2\mathcal P^2\) with weight \(u^6\) exactly on 512 adjoining panels, ceilings each at \(10^{-22}\), uses the upper \(\sqrt K\) and lower \(\pi\). It correctly uses \(27\prod m_j/(\sum m_j)^3=A(m)^3\) and the factor \(\nu\) in the denominator of the cube. |
| 1775–1971, radial_channels, radial_all | The 49 common tangent triples agree with the source. Square roots for \(\beta_i\) round down. \(K^+\) is upper and \(c\) lower. The four coefficients must pass with the **same** tangent. The polynomial patches cover the whole needed range including the constant extension. The lower bound for \(H/(9z^3)\) uses \(x^3\) for a negative numerator and \(y^3\) otherwise. Both extreme tails have separate proofs. All 590 leaves with depth at most 18 cover the middle interval. |
| 1974–2078, distance_obstruction and ball_checks | Exact polynomial moments for the first check. For the ball the degree-17 odd sine sum bounds sine above on the entire angle grid. Adding \(1/(2\cdot128^2)\) covers the Taylor error. The numerator is rounded down, denominator up. The minimum over angles is safe because at least one angle is close. Root inclusion uses the right endpoint, with equality harmless. The code compares an upper bound at \(b\) to the lower classical cost at \(a\). It counts multiplicities in all three cumulative sums. The two \(R\)-ranges meet at 8, the grid and large-depth estimate meet at 216. The cube root and both appearances of \(\pi\) in the large-depth error use the conservative ends. |
| 2081–2137, conditional_checks | The expression cleared by \((1-r)^2\) has the derivative \(2b+4rb'\) and the correct \(r b(4-b)\) term. The substitution \(r=(i+t)/32\) and degree-specific Bernstein conversion cover closed panels. The lower determinant margin exceeds 0.0015. |
| 2140–2413, radial_cumulative, radial_cubic_trial, radial_matrix_test, angular_channel_checks | All 745 s-wave table integers and 26 trial values and derivatives agree with the report. The diagonal reserve uses an upper square root. Nonpositive left sides are accepted before squaring. For the secants the script checks positive differences before clearing the square, with zero at shared corners. All 43,365 positive separations were included. The Hermite kinetic integral includes \(1/h\), with \(h\) in the other integrals. Inverse roots in the matrix example and the axial upper factor have the correct directions. |
| 2416–2522, occupation_checks | The four Bernstein coefficients of (J2) are \(23/256,115/768,1/32,7/64\). Five evaluations suffice for the cleared identity. Moments, the \(11/32\) minimum ratio, \(\eta=1931/1890\), \(M\), the subtraction of \(D_0\), and the combined gradients agree with the analysis. The quantities entering the root products are positive. Decreasing powers and relative reductions reverse endpoints correctly. The final assertion checks the \(213/10000\) comparison after squaring positive sides. |
| 2525–2662, rank_checks, phase_space_checks, periodic_gap_checks | The cubed residual in K increases in \(s\) and decreases in \(\pi\). Both endpoints must agree in sign before a bisection. The correction \(1/(4J^2)\) equals three coordinate variances. The finite convolution and downward derivative of the ball ratio check out. The logarithm bracket implies the required coefficient ratio for M. The quartic margin is bounded by the quadratic Taylor lower bound at \(4/5\). |
| 2664–2701, main | The default calls every cited check. The short mode calls the scalar Fourier proof and the elementary gradient calculation only. Unexpected arguments fail. |

### Independent audit of the narrowest Fourier step

The atoms have total unsigned weight \(s=48.627517509\). Thus \(m(0)=3.372482491\) and for \(|\xi|\ge8\), \(m(\xi)\ge64-1/4-s=15.122482491\). Both exceed \(3.37248\). At the origin the report never divides by zero. The degree-six Taylor centers are positive, and the first closed panel extends to zero.

For the supplied code I checked the fixed-point exponential induction, the floor of a negative component, and both sign cycles for cosine and sine derivatives. With unit \(10^{-56}\), each positive exponential term loses under two units, the fundamental modulus error is below 110 units, and \(416(2\cdot110+2)<10^5\). Differentiating \(xI(x)=\sin(26x)\) gives the recurrence in line 1537. Using \(x\ge1/128\) gives the claimed coefficient allowance \(10^{-30}\). The total variation times \((26/128)^7/7!\) bounds the Taylor remainder. The conversion \(z=2u-1\) is correct. The de Casteljau left and reversed right lists cover both children and retain the parent error. All 533 leaves passed, maximum depth seven. The weakest certified lower value is between 3.372480146893051 and 3.372480146893052.

I also ran a separate integer proof from the atoms in the Markdown, without calling the supplied Fourier routine. This uses endpoint chords and a second derivative bound
\[
 |m''|\le 2+2\cdot26^3/3+49\cdot26^2<45000 .
\]
On an interval of width \(h\) the lower bound is the lesser endpoint minus \(45000h^2/8\) and the endpoint error. I used denominator \(2^{24}\) for frequencies and scale \(10^{33}\) for values. A degree-28 Taylor sum at \(\xi/16\) has complex error below 60 scale units including rounding. For the eight subsequent squarings the error obeys \(e'\le3e+2\) while the absolute error is below one. This yields under \(5\cdot10^5\) units for each binary power. Combining at most nine of them by multiplication costs under \(10^8\) units by the triangle inequality, bounding the previously computed modulus by two. With \(2/\xi\le2^{25}\), total atom weight below 49 and three scalar floors, \(10^{-12}\) is more than enough absolute error. All **86,356** leaves passed, with 86,357 distinct evaluations, shortest width \(256/2^{24}\), and a lower bound rounded down to **3.3724800002039565**. This independently covers the continuum including very narrow minima.

## 4. Other results in the report

I also examined the material outside the two proof paths. None is needed as an unproved premise for (1).

* **§6.** The triangular rearrangement uses matching of two power norms and a Jacobian exponent \((P-1)/(2P)\). The cutoff term is bounded by a vanishing gradient supremum times two finite norms. The six norm iterations close with gradient exponent \(3/5\). The periodic second variation controls the high block using the negative projection and bounds the remaining crossings by an integrable two-energy singularity. For nonzero \(k\) the Jacobian \(2|k|\) in three dimensions is essential. Unfolding gives \(1/(8\pi^2)\) times the stated response, with value \(1/2\) in the response integral at length 2. This tests each fixed trigonometric direction.
* **§7.** The stereographic map multiplies volume by \(\Omega^3\). The conformal shift \(3/4\) produces \(\lambda+1/4-n^2\) with multiplicity \(n^2\). The coupling squared is \((1-\ell(\ell+1)/(n(n+1)))/4\). In the large-shell bound the negative correction from \(m>m_0\) is included, and \([s^4]\ge1/9\) suffices. The small-shell signed Gram determinant has the mixed term \(-8abcqr\). The maximum positive eigenvalue is convex in the interpolated variable. The grid margin exceeds the chord error. For the general radial reduction, the half-line change gives \(-3A/16\) in the derivative. The cross traces are bounded by Bessel separately in each channel. Multiplicities and the two endpoint criteria agree with the Hardy and point evaluation squares.
* **§8 and the report's own adversarial tests.** The Gaussian-line and joint-field calculations bound the capabilities of specified relaxations. The flat-density Hölder factor goes in the unfavorable direction for nonuniform density. The partition derivative adds energy. I checked the flux constants in the Coulomb and exchange examples, the rational logarithmic moments after splitting at the diagonal, the two ordered limits in the matrix Nash upper tests, and the \(3\pi\) moment in the squared-distance example. The report correctly treats the variable-speed endpoint substitution there as hypothetical. The two sech cases give equality at the claimed line constants.
* **F and G.** The derivative of the normalized marginal is orthogonal in the real inner product. The cubic Gram bound, diagonal completion by distant bumps and Cauchy–Schwarz give (F3). On each component \(h^2=o(\mathrm{distance})\) and \(ha\) has zero end limits, which removes the poles. In G, combining the two derivative contributions yields \(7/36\) after the primitive square. The tail \(\ell\ge3\) is controlled since \(b_{33}<1\) and the root term increases. The simplex check uses tangent lower bounds throughout the allowed \(A\) range.
* **H.** Interlacing fixes the phase offset, including the initial cosine roots for the s-wave. The exterior variational derivative is at least \(\sqrt{\ell^2+e}\), and the interior derivative is increasing between poles. Integrating its inverse gives (H2). The Liouville phase has coefficient at least one and asymptotic difference zero, so the zero phase is bounded from below. The large-depth floor correction subtracts \(J/4\) and cancels the continuous \(R^4/8\) term. The sawtooth primitive lies in \([-3/32,1/32]\). The exterior correction gives the negative \(3/[7(R+2)]\) term. The remaining majorant decreases after multiplication by \((R+3)/R^5\).
* **I and K.** The derivative of the matrix functional at a persistent corner causes no residual because the positive \(P=D'\) vanishes on that constant cluster. Compression of the resolvent gives the lower bound for the inverse square root. The scalar tangent minimizes at \(b=ct^{2/3}\). Rearrangement is used for one state only. The planar radial optimizer has a compact \(L^4\) tail and its equation gives \(F'=k_*+\omega/b\) and \(H'=2\omega-F^2\). In (I7) the positive-index calculation, exponent-\(3/2\) trace inequality and \(C=R^2/4\) give \(1/12\). The radial centrifugal shift is \(7/12-5/36=4/9\). The rank bound follows from optimizing \(u=T/(T-W_0/9)\) and applying the one-state estimate to \(\sqrt{\rho/n}\). Its necessary violation window is consistent with the final two gradient lines.
* **L and M.** The periodic truncation has a uniform Gram correction on the compact quasimomentum cell. In the reverse implication the ensemble contraction follows by Plancherel, with a negligible cutoff energy per volume. The coplanar case gains \(4/3\) from integrating out a dimension. The two added dimensions in (L4) supply \(\pi\) times the positive trace. Positivity, truncation and five-dimensional capacity give (L5) in a common eigenbasis. The rational projection test uses the integrated variance, and its converse uses uniform approximation of the fourth root. In M the Fourier gap forces \(LVL=mL\) even with several low modes. The square in (M4) uses only \(S^*S\le m(1-m)L\). Angular integration gives \(15r/16\) in (M5). The entropy bound follows by the symmetry \(h(t)=t h(1/t)\), and the final remainder \(z(\sqrt z-1)^2(\sqrt z+1/2)\) is nonnegative. These restricted sharp statements leave the unrestricted optimum open.


## 5. Independent falsification tests

I ran separate Python calculations from standard input. The scripts are embedded below to keep a single output file. They read the printed data where needed. All tests are numerical diagnostics except the separate fixed-point proof and exact data checks. The values in the trial table are lower tests on trial states or ratios of functionals. They do not measure the full optimum.

The first five frames use unit-width Gaussians, the oscillator ground and first excited shell, two translates at \(\pm2.8\), five modulated Gaussian packets with momentum spacing 1.45, and a complex shifted and modulated three-state span. I used analytic Fourier overlaps with Cholesky normalization. I integrated real-space powers and derivatives on \([-8,8)^3\) at spacing 0.20. The exchange integral uses 24 polar and 48 azimuthal points and a 94-node radial rule on \([0,19]\). The six-sector and field checks use both \(h(r)=r\) and \(h(r)=r^3\). The maximum difference across the checks of (4)–(6) was \(2.1\times10^{-9}\) on this mesh. The initial coarser mesh and frequency rule gave \(1.38\times10^{-5}\) for the oscillatory case, so I refined both. I did not use this quadrature as a rigorous enclosure.

| Frame | Rank | \(T\) | \(W_0\) | Exchange \(D\) | \(3D/(2T)\) | \((K_{\rm cl}I/T)^{3/2}\) |
|---|---:|---:|---:|---:|---:|---:|
| Gaussian | 1 | 1.5 | 1.5 | 1 | 1 | 0.852426 |
| Oscillator | 4 | 9 | 4.311359 | 6 | 1 | 0.931766 |
| Two wells | 2 | 3.000002 | 2.998177 | 2.000001 | 1.000000 | 0.852426 |
| Modulated packets | 5 | 32.006917 | 6.722118 | 8.986376 | 0.421145 | 0.305820 |
| Complex overlaps | 3 | 8.129345 | 3.488509 | 3.839166 | 0.708390 | 0.556027 |
| Hydrogen \(1s\) | 1 | 1 | 1 | \(2/3\) | 1 | 0.879445 |

For the first two frames the exact squared transform norms are \(e^{-|k|^2/2}\) and \((4+|k|^4/4)e^{-|k|^2/2}\), respectively. These give \(D=1,6\) directly. For \(u=e^{-r}/\sqrt\pi\), the transform of its density is \((1+|k|^2/4)^{-2}\) and the marginal is \((|x|+1/2)e^{-2|x|}\). The Yukawa potential \(V=3.75e^{-r}/r\) is admissible and gives trial ratio 0.25728045. The two shifted Gaussian wells of amplitude 5.3791279491 and exponent \(2/3\) gave 0.85242574. The truncated oscillator \(V=(7.5-|x|^2)_+\) on the first four orbitals gave 0.73052989. All of these ratios use \((\int V\rho-T)/(L_{1,3}^{\rm cl}\int V^{5/2})\).

The Dirichlet sine tests use the cube \([0,\pi]^3\) with all positive triples of squared length below \(R^2\), and depth \(R^2\). At \(R=5,12,24\) the ranks were 38, 735, 6,565. The kinetic trial ratios were 0.784526, 0.909219, 0.954536. The corresponding \(W_0/T\) values were 0.345494, 0.137111, 0.067663. This checks both gradient regimes including a family below the lower endpoint in (K4). The spectral trial ratios were 0.530177, 0.782132, 0.886961.

I probed the following intermediate estimates as well.

* For the scalar Gaussian I obtained \(\|P_1Z\|^2=0.55860191\), \(2\langle Z,G_3 Z\rangle=0.78128329\), and \(\mathcal J_4=0.78779599\). The independently integrated allocation gives \(\int D(r(k))\,d\mu=1.15048471>\mathcal J_4/L_0\) and the net coefficient 0.43797930. An independent floating evaluation of (13) on 17,072 entries had minimum 0.4378971095. Its difference from the certified Bernstein minimum is expected since a mixed coefficient need not be attained at any point.
* I checked the local square identity (17) on 300 complex matrices with some repeated eigenvalues. The largest residual divided by \(\max(1,|\mathrm{RHS}|)\) was \(8.21\times10^{-11}\) or less. I used 450 complex matrix compressions from a finite spatial measure for the three-frequency and reflected comparisons, cycling all 15 bands. The line oscillator tests covered (15), the two spectral moments, (16a) and (16c). The frame tests also directly formed the Gram costs for (16w), (16s), (16e), (16t), (16f), the derivative bounds, (E1)–(E4), (J5) at the original projection, (J6) and (K3).
* A weighted rectangular sine-basis computation with 169 basis functions and nonconstant \(b,V\) gave six positive Ritz values of the sign-reversed operator. Their squared sum divided by eight was 27.89499 against 62.42748 in (E4). At 71 shifts the minima of the integrated right side of (E6) and its reduced form were 0.57864 and 0.62398. The two beta moment errors were below \(3.1\times10^{-13}\). The mixed norm gradient divided by the original gradient was 1.01690. This is a finite-dimensional check of the sign, without assuming the Ritz vectors solve the continuum equation.
* In 600 noncommuting complex tests, the largest \(N(X)^2/\Delta\) was 0.183126 against \(3/16\). The largest left/right ratio in (J1) was 0.990491. The trace-power comparison in E.2 reached 0.999340. For the actual Gaussian added-state kernel I integrated out the momentum ball and the exponential radial parameter explicitly and discretized space at \(9^3\) and \(11^3\) points. The resulting cubic ratios to \(S\) were 0.89837 and 0.90810 against \(M=1.06337\). The quadratic penalty used less than 7.5% of its upper estimate in these tests. Independent Laguerre quadrature gave first and second raw moments 7 and 56 for (J4).

No failed inequality remained. These tests target constants, signs, representative profiles and noncommutation. They cannot exhaust arbitrary functions, domains or operator limits. The mathematical arguments in §§2–4 above provide the universal steps.

## 6. Independent replay

I invoked both commands from the track directory using Python 3.14.9. Elapsed times are wall-clock readings from a monotonic nanosecond timer around each subprocess, including startup. The two subprocesses overlapped. Both had empty stderr. The outputs below are complete. A separate in-memory AST instrumentation of every ordinary division during the full run found zero floating quotients. The sole augmented division at line 78 is on a Fraction.


### Full run

`python3 -B verify_r3.py`

Exit code 0. Elapsed 24.700297041 s. Standard output contained 5797 bytes.

```text
disk levels 46 radius pairs 8281
unit lens, integral [0.863046217355342, 0.863046217355343]
collinear and angular certificate [0.437896889209830, 0.437896889209831]
implied exchange threshold [1.141821310725070, 1.141821310725071]
Bernstein coefficients tested 1473 worst pair (140, 141)
certified exchange ratio [1.141822000000000, 1.141822000000000]
two-dimensional spectral upper ratio [1.142909671045663, 1.142909671045664]
constant-density moment factor [1.095060242512875, 1.095060242512876]
cube ratio at side 10^6 [0.999948037986045, 1.000051962013955]
preliminary spectral upper coefficient [0.007712717103257, 0.007712717103258]
line Fourier certificate, pieces 533 max bisections 7
line Fourier lower certificate [3.372480146893051, 3.372480146893052]
Nash spectral cost factor [1.000204781968309, 1.000204781968310]
Nash upper test relative to certificate [1.000136516653113, 1.000136516653114]
last-line derivative coefficient upper test [0.136353754573693, 0.136353754573694]
3D upper ratio without the angular certificate [1.141811640259993, 1.141811640259994]
weighted moment gradient cost [0.137217078189300, 0.137217078189301]
3D kinetic coefficient divided by K_cl [0.920753660837679, 0.920753660837680]
base 3D upper ratio [1.131839427930977, 1.131839427930978]
base 3D relative reduction from 2/sqrt(3) [0.019798302406926, 0.019798302406927]
base 3D spectral upper coefficient [0.007645287368735, 0.007645287368736]
transverse shift certificate [1.001126069766011, 1.001126069766012]
anisotropic gradient gain [0.037624926513815, 0.037624926513816]
anisotropic gradient cost [0.120925651982878, 0.120925651982879]
refined kinetic coefficient divided by K_cl [0.921083884997469, 0.921083884997470]
refined 3D upper ratio [1.131230807106688, 1.131230807106689]
refined 3D relative reduction from 2/sqrt(3) [0.020325383502033, 0.020325383502034]
refined 3D spectral upper coefficient [0.007641176289915, 0.007641176289916]
cubic PSD polynomial ['23/256', '115/768', '1/32', '7/64']
added occupancy density [0.017915904000000, 0.017915904000000]
added occupancy kinetic [0.005201058594816, 0.005201058594816]
added occupancy cubic penalty [1.063366899122285, 1.063366899122286]
added occupancy gradient cost [0.157502045399182, 0.157502045399183]
added occupancy second coefficient [0.949276562953212, 0.949276562953213]
final kinetic coefficient divided by K_cl [0.921768276977133, 0.921768276977134]
final 3D upper ratio [1.129971171275824, 1.129971171275825]
final 3D relative reduction from 2/sqrt(3) [0.021416260131078, 0.021416260131079]
final 3D spectral upper coefficient [0.007632667770359, 0.007632667770360]
lower W/T threshold [0.073340182749926, 0.073340182749927]
rank 2 ratio [1.096536458385548, 1.096536458385549]
rank 3 ratio [1.107258633014080, 1.107258633014081]
rank 14 ratio [1.129552429431174, 1.129552429431175]
rank 15 ratio [1.130113496469331, 1.130113496469332]
sufficient W / T [0.650639487773085, 0.650639487773086]
constant periodic test, J=32 [0.999378765204279, 0.999378765204280]
off-diagonal periodic test [0.023568810988515, 0.023568810988516]
ball, normalized trace decreases before threshold two
periodic pressure, coefficient for the variance [1.299650963549897, 1.299650963549898]
periodic pressure, polynomial margin [0.001509547794922, 0.001509547794923]
s-wave trace upper factor [1.048304875727420, 1.048304875727421]
radial certificate, panels 590 max bisections 18
all radial wells, upper ratio [1.094984349687444, 1.094984349687445]
unit ball, shallow grid [0.956383296618473, 0.956383296618474]
unit ball, intermediate grid [0.998480492027980, 0.998480492027981]
ball grid, static roots 5847 panels 27456
unit ball, large-depth normalized error ceiling [0.009696906899711, 0.009696906899712]
s-wave matrix calibration, cells 148 secants 43365
s-wave spectral factor [0.929896263648480, 0.929896263648481]
s-wave one-state trial ratio [0.928418562607814, 0.928418562607815]
s-wave matrix inverse-square-root check [50.505939948894774, 50.505939948894775]
s-wave matrix compressed expression [44.961221433998982, 44.961221433998983]
axial constant for r^2 V <= 25/21 [1.099051241390233, 1.099051241390234]
squared-distance line obstruction [1.159551637487524, 1.159551637487525]
conditional determinant lower certificate [0.001543651980838, 0.001543651980839]
conditional plane factor at equal marginals [1.076994396156939, 1.076994396156940]
conditional plane factor at 2% spread [1.098534284080078, 1.098534284080079]
matrix tests, Laurent coefficient 1753395851702256401/4068212890625000000
compression tests, singular vectors times bands 30
four projections, tests 225 strict with both pairs noncommuting 120
3D transport upper for one state [0.96086721737, 0.96086721738]
square times sech potential, upper [1.010199264107396, 1.010199264107397]
2D Gaussian trial [1.073966463749755, 1.073966463749756]
3D explicit one-state ratio [0.923435647165072, 0.923435647165073]
line-method obstruction from 9 Gaussians [1.131467280230954, 1.131467280230955]
joint-method obstruction, line constraint [1.106311746670962, 1.106311746670963]
joint-method obstruction, plane constraint [1.106389781519275, 1.106389781519276]
3D filled shells at rank 333833500 [0.999999750249812, 0.999999750249813]
spherical well, large-shell normalized margin at least [0.000198025173611, 0.000198025173612]
spherical well, small-shell grid margin at least [0.007234067267930, 0.007234067267931]
spherical well, 255 endpoints, tightest grid check at (15, 1)
3D Coulomb-field obstruction [1.106709124671751, 1.106709124671752]
3D exchange obstruction, local square [1.141165296109803, 1.141165296109804]
3D exchange obstruction, vector lower test [1.140365569584579, 1.140365569584580]
PASS: exact scalar certificate, normalizations, matrix and trial checks.
```

### Short run

`python3 -B verify_r3.py --short`

Exit code 0. Elapsed 2.359175875 s. Standard output contained 503 bytes.

```text
line Fourier certificate, pieces 533 max bisections 7
line Fourier lower certificate [3.372480146893051, 3.372480146893052]
Nash spectral cost factor [1.000204781968309, 1.000204781968310]
Nash upper test relative to certificate [1.000136516653113, 1.000136516653114]
last-line derivative coefficient upper test [0.136353754573693, 0.136353754573694]
3D upper ratio without the angular certificate [1.141811640259993, 1.141811640259994]
PASS: independent scalar and gradient certificate in Section 4.5.
```

## 7. Reproduction code for the independent checks

Each block runs separately from the track directory with `python3 -B` on standard input. The first, second, third and last blocks use the standard library. The numerical trial blocks use NumPy 2.4.6 and SciPy 1.17.1. I set `OPENBLAS_NUM_THREADS=1` and `VECLIB_MAXIMUM_THREADS=1`. The table checks and instrumentation read the supplied verifier into memory. No code below writes any files.

### Second integer proof of (16b)

```python
from pathlib import Path
import ast, math
A=ast.literal_eval('('+Path('R3_REPORT.md').read_text().split(chr(96)*3)[7]+')')
assert max(n for n,w in A)<416 and all(w>0 for n,w in A)
s=sum(w for _,w in A)
assert s<49*10**9
# m'' <= 2+2*26^3/3 + 49*26^2 < 45000
assert 3*2+2*26**3+3*49*26**2<3*45000
S=10**33
N=2**24
assert 10**33 < 2**29*math.factorial(29)
import functools
@functools.lru_cache(None)
def val(x):
 if x==0:return 52*S-s*(S//10**9)
 r,u=S,0
 t=S
 for j in range(1,29):
  t=t*x//(16*N*j)
  if j%2:u+=(-1)**(j//2)*t
  else:r+=(-1)**(j//2)*t
 z=[(r,u)]
 for n in range(1,9):
  a,b=z[-1]
  z.append(((a*a-b*b)//S,2*a*b//S))
 def power(n):
  a,b=S,0
  while n:
   i=(n&-n).bit_length()-1
   c,d=z[i]
   a,b=(a*c-b*d)//S,(a*d+b*c)//S
   n-=1<<i
  return a,b
 return ((x*x*S)//(N*N)+(2*N*power(416)[1])//x-
         sum(w*power(n)[0] for n,w in A)//10**9)
# error <10^-12. S units 10^33. dyadic phase input <= 1/2.
stack=[(0,8*N)];cnt=0;worst=10*S;minstep=N
target=3372480*S//10**6
while stack:
 a,b=stack.pop()
 lo=min(val(a),val(b))-S//10**12-(45000*S*(b-a)**2//(8*N*N)+1)
 if lo>target:
  cnt+=1;worst=min(worst,lo);minstep=min(minstep,b-a)
 else:
  assert b-a>=2
  m=(a+b)//2
  stack.extend([(a,m),(m,b)])
print(cnt,val.cache_info(),minstep,"/2^24",worst//10**17,"/10^16")
```

### Source data, both signs and leading minors

```python
from pathlib import Path
import re,ast
v=Path('verify_r3.py').read_text();r=Path("R3_REPORT.md").read_text()
data=r.split(chr(96)*3)[1::2]
for k in (1,5,6):
 t=data[k].strip()
 assert t in v
 print("table",k,len(t.split()),"entries agree exactly")
A={n.targets[0].id:n.value for n in ast.walk(ast.parse(v)) if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name)}
for k,j in [(0,['abscissae','ordinates']),(2,['LEVEL']),(3,['atoms']),(7,['vals','ders'])]:
 a=[int(x) for x in re.findall(r'-?\d+',data[k])]
 b=[int(x) for name in j for x in re.findall(r'-?\d+',str(ast.literal_eval(A[name])))]
 assert a==b
 print(k,j,len(a),'agree')
R={'__name__':'audit'}
exec(compile(v.replace('assert 2*mu*outer <= orth','assert abs(2*mu*outer) <= orth'),"memory-check","exec"),R)
R['check_matrices']()
print("both signs worked")
from fractions import Fraction as f
from itertools import permutations
def det(M):
 n=len(M)
 if n==1:return M[0][0]
 return sum((-1)**i*M[0][i]*det([r[:i]+r[i+1:] for r in M[1:]]) for i in range(n))
def check(M):
 determinants=[det([r[:k] for r in M[:k]]) for k in range(1,len(M)+1)]
 assert min(determinants)>0
 return determinants[-1]
W,th,g0,g1,A,B,C=[f(t,10**10) for t in (6361280733,1034986438,3808232537,6958772844,2279840342,4165882790,7612561577)]
print("outer det",check([[W,g0,g1],[g0,A,B],[g1,B,C]]))
xs,ys=[list(map(int,t.split())) for t in data[0].strip().split('\n\n')]
a=[];b=[]
for band in data[1].strip().split('\n\n'):
 for i,line in enumerate(band.splitlines()):
  l,h,d,e,mu,P,S,T,U,V,Z=[f(int(t),10**10) for t in line.split()]
  x,y=f(xs[i],10**5),f(ys[i],10**5)
  R=(A-3*(1-W-th)/4)*x+2*B*y-mu
  a.append(check([[P,S,R,C*y],[S,T,C*y,-C*x],[R,C*y,U,V],[C*y,-C*x,V,Z]]))
  if i:b.append(check([[d,mu],[mu,e]]))
  else:assert h==d==e==mu==0
print("independent det minima",len(a),float(min(a)),len(b),float(min(b)))
print("sum w",sum(t for n,t in ast.literal_eval('('+data[3]+')'))/1e9)
```

### Independent high-precision disk and final-factor comparison

```python
from decimal import Decimal as D,getcontext
from pathlib import Path
import functools,math
v=Path('verify_r3.py').read_text()
R={'__name__':'audit'}
exec(compile(v,'verifier','exec'),R)
A,B=R['disk_table'](46);P,Q=R['reflection_lens'](46)
getcontext().prec=72
def Z(x):return D(x.numerator)/D(x.denominator)
@functools.lru_cache(None)
def E(x):return x*(abs(x).ln()-1) if abs(x)>D("1e-63") else D(0)
def W(a,b):
 if a>b:return W(b,a)
 if a*a+b*b<=1:return D(0)
 l=max(0,1-b*b)
 t=abs(1-b*b).sqrt()
 def J(p):return E(1+p)+E(1-p)
 def H(p):return E(1+p+b)+E(1+p-b)-E(p-1+b)-E(p-1-b)
 return J(a)-J(D(l).sqrt())-(H(a)-H(t) if b<=1 or a>t else D(0))
def T(y,h):return E(y-h)+E(y+1)-E(y-1)-E(y+h)
p={i:(D(43)/40)**i for i in range(-45,46)}
gap=D(10)
for (i,j),u in A.items():
 q=W(p[i],p[j])*10**17
 assert B[i,j]-D('1e-46')<=q<=u+D('1e-46'),(i,j,B[i,j],q,u)
 if q>0:gap=min(gap,u-q,q-B[i,j])
for i,r in p.items():
 t=D(3).sqrt();v=max(D(1),min(r,t))
 a=T(v,3)-T(D(1),3);b=T(1/v,D(1)/3)-T(1/t,D(1)/3)
 assert a<=Z(P[i])+D('1e-61') and b<=Z(Q[i])+D('1e-61')
print("Decimal check",len(A),len(P),len(Q),"positive disk min endpoint distance",gap/D(10**17))
pi=D('3.1415926535897932384626433832795028841971693993751058209749445923078164')
q=lambda a:D(a)**(D(1)/3)
K=D('.6')*q((6*pi*pi)**2)
rn=(D('1.2')*q((3*pi/2)**2)/D('3.37248'))**D('1.5')
for rx in [2/D(3).sqrt(),D('1.141822')]:
 g=1/D(27); c=(sum((1+i/9)**2-1 for i in [D(1),D('.75'),D('.5625')])-(D(17)/16)**2/9)/3
 k1=1/q((rn*rx)**2);k2=q((8*pi/rn)**2)/K
 print('short/base',((c+g)/(c*k1+g*k2))**D('1.5'))
mm=[D(x) for x in ('1','1.015','1.049')];l=D('1.024')
g=l/(9*(2+l));ka=3*q(l)*k1/(2+l)
b=D('0.017915904');d=D('0.005201058594816')
c1=(D(10)/9)**2-1
c2=(D(13)/12)**2-1-2*D(13)/(12*96)+D(5)/4608
c3=(D(17)/16)**2-1-2*D(17)/(16*8)+D(259)/2048
M=1+3*b+(3+D(27)/64+D('.4'))*1931/1890*11/32*D('.4')*b
cost=(c1+mm[1]*c2+mm[2]*c3)*(1+b)/sum(mm)+16*b/9
kb=3*q(mm[1]*mm[2])/sum(mm)*(q((8*pi/rn/D("1.0011261"))**2/M)*(1+b)**2/K-d)
print("final",((cost+g)/(cost*ka+g*kb))**D('1.5'))
```

### Three-dimensional frames and direct Fourier field evaluations

```python
import numpy as np
from scipy.special import roots_legendre
from scipy.integrate import quad
from math import pi, sqrt, exp
K=.6*(6*pi*pi)**(2/3)
kap=3.37248
rn=(1.2*(1.5*pi)**(2/3)/kap)**1.5
rx=1.141822
rs=1.0011261
R=rn*rs
B0=.017915904
D0=.005201058594816
M=1+3*B0+(3+27/64+.4)*1931/1890*11/32*.4*B0
nu=1+3/4096
xi=np.array([1,.75,.5625])
d=np.array([0,1/96,1/8]); k=np.array([0,5/4608,259/2048])
c0=(1+xi/9)**2-1-2*(1+xi/9)*d+k
cE=c0.copy();cE[0]=(1+31/288)**2-1
cJ=(1+B0)*c0+16*B0/9
a1=(rx*rn)**(-2/3);a2=(8*pi/rn)**(2/3)/K
be=(8*pi/R)**(2/3)/K/nu**(1/3)
bj=be*nu**(1/3)*(1+B0)**2/M**(1/3)-D0
g=1.024/(9*3.024)
m=np.array([1,1.015,1.049])
c=m@cJ/sum(m)
ka=3*1.024**(1/3)/3.024*a1
kb=3*m.prod()**(1/3)/sum(m)*bj
print("independent scalar",rn,ka,kb,g,c,((c+g)/(c*ka+g*kb))**1.5)
print("independent short",((.137217078189300+1/27)/(.137217078189300*(rn*2/sqrt(3))**(-2/3)+a2/27))**1.5)
def adj(a):return a.conj().swapaxes(-1,-2)
def sq(u):return (abs(u)**2).sum(-1)
def tr(a):return np.trace(a,axis1=-2,axis2=-1).real
def hs(a):return sq(a).sum(-1)
def rule(n,a,b):
 t,w=roots_legendre(n);return a+(t+1)*(b-a)/2,w*(b-a)/2
def ge(x,y):assert x+2e-7*max(1,abs(x),abs(y))>=y,(x,y)
def make(kind,C,P):
 C=np.array(C,float).reshape(-1,3);P=np.array(P,float).reshape(-1,3)
 ho=kind=='osc'
 n=4 if ho else len(C)
 mid=(C[:,None]+C[None,:])/2
 dp=P[:,None]-P[None,:]
 dc=C[:,None]-C[None,:]
 def F0(q):
  q=np.asarray(q)
  if ho:
   X=np.broadcast_to(np.eye(4,dtype=complex),q.shape[:-1]+(4,4)).copy()
   X[...,0,1:]=X[...,1:,0]=-1j*q/sqrt(2)
   X[...,1:,1:]-=q[...,None,:]*q[...,None]/2
   return X*np.exp(-sq(q)/4)[...,None,None]
  z=dp-q[...,None,None,:]
  return np.exp(-(sq(dc)+sq(z))/4+1j*(mid*z).sum(-1))
 L=np.linalg.inv(np.linalg.cholesky(F0(np.zeros(3))))
 def F(q):return L@F0(q)@adj(L)
 def U(r):
  if ho:
   f=np.exp(-sq(r)/2)[...,None]*pi**(-.75)
   u=f*np.concatenate([np.ones_like(f),sqrt(2)*r],-1)
   return u,[(sqrt(2)*np.eye(4)[i+1]*f-r[...,i,None]*u) for i in range(3)]
  z=r[...,None,:]-C
  raw=np.exp(-sq(z)/2+1j*(r[...,None,:]*P).sum(-1))*pi**(-.75)
  return raw@L.T,[(raw*(-z[...,i]+1j*P[:,i]))@L.T for i in range(3)]
 return U,F,n
def certificates(name,C,P,step=.20):
 U,F,n=make(name,C,P)
 X=np.arange(-8,8,step);Y,Z=np.meshgrid(X,X,indexing='ij')
 r=np.stack([Z*0,Y,Z],-1)
 T=np.zeros(3);W=T.copy();I=0;ax=[];Cz=0;G=0;PW=0;TE=0;VC=0
 WW=WE=D3=D5=0
 e1=e4=e16=t16=s16=0
 A=np.zeros((n,n),complex);S=A.copy()
 grad=np.zeros(3)
 for x in X:
  r[...,0]=x
  u,du=U(r);rho=sq(u)
  q=u[...,None]*u.conj()[...,None,:]
  ax.append(q.sum((0,1))*step**2)
  D=q.sum(1)*step
  Cz+=hs(D).sum()*step**2
  I+=(rho**(5/3)).sum()*step**3
  def it(y):return y.sum()*step**3
  Y2=rho+1e-10
  a=(8*pi/(R*nu**2)*Y2)**(1/9)
  V=(32*pi/R*Y2)**.5
  lgr=[(u.conj()*v).real.sum(-1)/Y2 for v in du]
  for j,v in enumerate(du):
   T[j]+=it(sq(v))
   W[j]+=it((u.conj()*v).real.sum(-1)**2/np.maximum(rho,1e-300))
  A+=(a[...,None,None]**2*q).sum((0,1))*step**3
  S+=(a[...,None,None]**4*q).sum((0,1))*step**3
  div=[z*2/9 for z in lgr]
  kin=[it(sq(du[j]+(.5*xi[j]*div[j])[...,None]*u)) for j in range(3)]
  c=0
  for j in (1,2):
   c+=it(d[j]*lgr[j]*(2*lgr[j]*Y2+xi[j]*div[j]*rho)-k[j]*lgr[j]**2*rho)
  grad+=kin
  TE+=it(sq(du[0]+(31/64*div[0])[...,None]*u))
  VC+=it(a**1.5*(V*rho-R/(96*pi)*V**3))+c
  PW+=it(a**6*rho)
  Ap=(a[...,None,None]**1.5*q).sum((0,1))*step**2
  G+=2*step*hs(Ap)
  # (16w) and (16s), varying a in the first-coordinate fiber
  B=(q*a[...,None,None]**2).sum((0,1))*step**2
  H=(q*a[...,None,None]).sum((0,1))*step**2
  WW+=step*2*tr(B@H)
  # transverse families psi=a^(3/4)u; (16s),(16e),(16t)
  hz=it((lgr[2]*Y2+rho*xi[2]*div[2]/2)**2/np.maximum(rho,1e-300))
  t16+=it(a**1.5*(V*rho-rn*V**3/(96*pi)))+hz/9
  e16+=it(a**1.5*(V*rho-rn*V**2.5/(15*pi)))+hz/9
  D3+=step*tr(Ap@Ap@Ap)/3
  D5+=it(a**1.5*rho**1.5)*2/(3*sqrt(2*rn/(64*pi)))+hz/9
  s16+=2*hs((q*a[...,None,None]**1.125).sum(1)*step).sum()*step**2
  # line bound with optimized b chosen in (16d)
  WE+=it((lgr[2]*Y2)**2/np.maximum(rho,1e-300))
 Q=np.array(ax)
 assert np.max(abs(Q.sum(0)*step-np.eye(n)))<2e-8
 ge(T.sum(),W.sum());ge(T[0],pi*pi/4*step*tr(Q@Q@Q).sum())
 ge(T[0]+T[1],2*pi*Cz/1.14291)
 ge(T[2]+2*pi*Cz/rx,kap/2*(4*pi/rx)**(2/3)*I+WE/9)
 cub=tr(A@A@A)/3
 ge(PW,tr(A@S));ge(tr(A@S),3*cub);ge(grad[0]+cub,WW);ge(WW,G)
 ge(grad[1]+D3,s16);ge(grad[1:].sum()+D3,e16);ge(grad[1:].sum()+G,t16)
 ge(grad.sum()+cub,D5)
 ge(TE+nu*PW/3,G);ge(grad[1:].sum()+G,VC)
 ge(grad.sum()+cub,VC)
 T0=sum(T);W0=sum(W);D0=I*K
 gains=[T0-(D0*a1+W0/27),T0+.1372170781893*W0-D0*a2,T0+cE@W-D0*be,T0+cJ@W-D0*bj,T0-g*W0-ka*D0,T0+.157502045399182*W0-kb*D0,T0-.921768276977133*D0]
 ge(min(gains),0)
 ge(T0**2*(T0-W0/9),D0**3/(rx*rn)**2)
 p,w=rule(94,0,19)
 ex=np.array([1.,0.,0.])
 f=F(p[:,None]*ex)
 B=w@(p*hs(f))
 z=F((p[None,:]+p[:,None])[...,None]*ex)
 H=w@tr(adj(z)@f[:,None]@f[None,:])@w
 H0=2*pi*pi/3*step*tr(Q@Q@Q).sum()
 ge(T[0],sqrt(3)*B/4)
 errs=[abs(H-H0)]
 for h in (lambda f:f,lambda f:f@adj(f)@f):
  G=h(f);Gz=h(z)
  phase=np.exp(1j*X[:,None]*p)*w
  field=(phase@G.reshape(len(p),-1)).reshape(len(X),n,n)
  field=(field-adj(field))/(2j)
  diff=((phase*p)@G.reshape(len(p),-1)).reshape(len(X),n,n)
  direct=step*tr(field@field@Q).sum()
  cross=step*tr(diff@Q).sum()
  calc=.5*w@tr(adj(Gz)@(G[:,None]@f[None,:]+f[:,None]@G[None,:])-adj(z)@G[:,None]@G[None,:])@w
  errs.extend([abs(calc-direct),abs(cross-w@(p*tr(adj(f)@G)))])
  ge(T[0],cross-direct)
 mu,wm=rule(24,-1,1)
 phi=np.arange(48)*pi/24
 direction=np.stack([np.sqrt(1-mu**2)[:,None]*np.cos(phi),np.sqrt(1-mu**2)[:,None]*np.sin(phi),mu[:,None]*np.ones_like(phi)],-1)
 exchange=sum(b*((hs(F(d[:,None,:]*p[None,:,None]))@(w*p)).mean()) for d,b in zip(direction,wm))/2
 ge(2*rx/3*T0,exchange)
 if name in ('osc','G'): assert abs(exchange-(6 if name=='osc' else 1))<1e-9
 assert max(errs)<2e-6,max(errs)
 print(name,n,*(f'{a:.9f}' for a in (T0,W0,exchange,1.5*exchange/T0,(D0/T0)**1.5,min(gains)/T0)),f'{max(errs):.2e}')
for case in [('G',[0]*3,[0]*3),('osc',[0]*3,[0]*3),('pair',[-2.8,0,0,2.8,0,0],[0]*6),('wave',[0]*15,[j for i in range(-2,3) for j in (1.45*i,0,0)]),('complex',[0,0,0,.2,-.7,.1,-.8,0,.6],[0,.3,0,.6,.8,-.4,-.5,.4,.7])]:
 certificates(*case)
T=1;D0=K*27/125*pi**(-2/3)
D=quad(lambda k:k*(1+k*k/4)**(-4),0,np.inf)[0]
q3=2*quad(lambda r:((r+.5)*exp(-2*r))**3,0,np.inf)[0]
print("H1s",D,(D0/T)**1.5,pi*pi/4*q3, "Yukawa", (4*3.75/9-1)*15*pi*pi/(4*pi*sqrt(pi/2.5)*3.75**2.5))
ge(1/3,pi*pi*q3/4);ge(2*rx/3,D)
ge(1,D0*a1+1/27);ge(1+.1372170781893,D0*a2)
ge(1+cE.mean(),D0*be);ge(1+cJ.mean(),D0*bj)
```

### Noncommuting matrices, line moments, Gaussian triangle integrals and compressions

```python
from pathlib import Path
import numpy as np
from math import pi,exp,sqrt,log
from scipy.integrate import quad
from scipy.special import dawsn,roots_legendre,eval_hermite,factorial
from numpy.linalg import norm,eigvalsh,qr,svd
def rule(n,a,b):
 t,w=roots_legendre(n);return a+(t+1)*(b-a)/2,w*(b-a)/2
def ge(x,y):assert x+2e-8*max(1,abs(x),abs(y))>=y,(x,y)
def tr(a):return np.trace(a).real
def star(a):return a.conj().T
def nc(a):return np.sum(abs(a)**2)
def out(a):return np.outer(a,a.conj())
def cube(a):return tr(a@a@a)
rng=np.random.default_rng(173)
def rand(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
sx=0;sy=0;sz=0
for j in range(600):
 n=2+j%10
 P=qr(rand(n,1+j%(n-1)))[0];P=P@star(P)
 Z=rand(n,n);Q=Z@star(Z);Q*=.4/max(eigvalsh(Q))
 u=np.exp(rng.uniform(-4,4,n))
 W=np.diag(u);a=np.diag(np.sqrt(u))
 A=a@P@a;Y=a@Q@a
 B=P@W+W@P-2*P@W@P
 I=tr(W@B@B)
 S=tr(W@W@W@P)
 X=A@A-a@A@a
 d=S-cube(A)
 lhs=(abs(X)**2/((u[None,:]+u[:,None])/2)).sum()
 ge(3*d/16,lhs)
 ge(d,I)
 rhs=S+3*tr(W@W@W@Q)+(3+27/64+.4)*tr(W@Y@Y)
 ge(rhs,cube(A+Y))
 sx=max(sx,lhs/d);sy=max(sy,cube(A+Y)/rhs)
 H=star(Z)@Z
 ge(tr(W@W@W@H@H@H),cube(a@H@a))
 sz=max(sz,cube(a@H@a)/tr(W@W@W@H@H@H))
print("noncommuting models",sx,sy,sz)
# HO modes on a single line, operators (15), (16), (16a), (16c).
x,w=rule(320,-12,12)
O=np.array([eval_hermite(j,x)*np.exp(-x*x/2)/np.sqrt(sqrt(pi)*2**j*factorial(j)) for j in range(8)])
assert norm((O*w)@O.T-np.eye(8))<1e-10
du=np.sqrt(2*np.arange(8)[:,None])*np.roll(O,1,axis=0)-x*O
U=rand(5,8)/3
D=U@star(U)
f=U@O;fp=U@du;rho=(abs(f)**2).sum(0)
T=w@(abs(fp)**2).sum(0);W=w@(((fp.conj()*f).sum(0).real)**2/rho)
ge(T+cube(D)/3,2*w@rho**2)
for b in [.1,1,4,11,45]:
 ge(T+.5*b*nc(D),3.37248/2*b**(2/3)*(w@rho**(5/3))+W/9)
 V=b*np.exp(-x*x/2)
 E=eigvalsh((O*(V*w))@O.T-(du*w)@du.T).clip(0)
 ge(8/(15*pi)*(w@V**2.5),E@E)
 ge(3/16*(w@V**2),sum(E**1.5))
B=np.array([out(u) for u in f.T])
DB=np.array([np.outer(u,v.conj())+np.outer(v,u.conj()) for u,v in zip(f.T,fp.T)])
b=2*(w@np.array([nc(a) for a in DB]))/nc(D)
print("matrix Nash quotient",((w@np.array([nc(a) for a in DB]))+b*nc(D))/(b**(2/3)*(w@rho**2)))
ge((w@np.array([nc(a) for a in DB]))+b*nc(D),3.37248*b**(2/3)*(w@rho**2))
# Gaussian true angular costs and projection
y,v=rule(128,0,1)
a=.465
def ang(t):
 p=1-t*t
 u=p*(1+y)/2
 q2=1+p*p-2*p*u
 h=p*p+q2
 weight=2*t*p*v/(1-u*u)
 def F(s):
  z=-np.expm1(s*log(a))/s if np.all(s!=0) else -log(a)
  return (1-a**(2+s))/(2+s)+(1-a)*(1-a**(1+s))/(1+s)-a*z
 return weight@(2/(1+h)),weight@(2*(a**(1+h)/(1+h)+a*(1-a**h)/h)+.5*(F(0)+F(2*h-1)))
s,w=rule(400,0,1)
ang0,ang4=w@np.array([ang(u) for u in s])
P1=3*quad(lambda r:4/sqrt(pi)*r*r*exp(-r*r)*(v@(y*2*dawsn(r*y)))**2,0,9)[0]
ge(ang4,ang0);ge(ang0,2*log(2)*P1);ge(.5,.876-.876**2*P1)
print("Gaussian P1 square, G doubled, J4",P1,ang0,ang4)
# complex compressions, triangle calculation
coords=rng.normal(size=(36,3));U=qr(rand(36,5))[0]
def FF(k):return star(U)@(np.exp(-1j*coords@k)[:,None]*U)
def sv(f):return svd(f,compute_uv=False)
def sf(f,fn):
 l,s,h=svd(f)
 return (l*fn(s))@h
blocks=Path('R3_REPORT.md').read_text().split(chr(96)*3)[1::2]
xs,ys=[np.r_[0,np.fromstring(line,sep=' ')]/1e5 for line in blocks[0].strip().split('\n\n')]
data=np.array([np.fromstring(z,sep=' ').reshape(24,11) for z in blocks[1].strip().split('\n\n')])/1e10
def ft(x):return np.interp(x,xs,ys)
def h(x):return (.3808232537*x+.6958772844*ft(x))/.6361280733
w=.6361280733;c=1-w-.1034986438
A=np.array([[.2279840342,.416588279],[.416588279,.7612561577]])
def v(a):return [a,sf(a,ft)]
def cost(X,Y,Z):
 vx,vy,vz=map(v,[X,Y,Z])
 return sum(A[i,j]*tr(star(vz[i])@(vx[j]@Y+X@vy[j])-star(Z)@vx[i]@vy[j]) for i in range(2) for j in range(2))-.75*c*tr(star(Z)@X@Y)
def B0(r,b):
 if r<xs[1]:return b[0,0]*(r/xs[1])**2
 return sum(np.interp(r,xs[1:],p) for p in b.T[:4])+2*r*np.interp(r,xs[1:],b.T[4])
def B1(r,b,j):
 l=b[:,j];d=b[:,j+2];p,q,t=b[:,5+3*j:8+3*j].T
 return max(0,max((p-d)*r**2+2*q*r*ft(r)+t*ft(r)**2-l))
for it in range(450):
 k,l=rng.normal(size=(2,3))*10**rng.uniform(-1.6,.3)
 X,Y,Z=FF(l),FF(k-l),FF(k)
 x,y,z=map(sv,(X,Y,Z))
 ge(sum(x*y*z),abs(np.trace(star(Z)@X@Y)))
 ge(sum(np.minimum(z,a)*x*y+np.maximum(z-a,0)*(1+z)*(1+sv(FF(2*l-k)))/4),tr(star(Z)@(X@Y+Y@X))/2)
 l=rng.uniform(.0001,.5)*k
 X,Y=FF(l),FF(k-l)
 x,y=map(sv,[X,Y])
 b=data[it%15]
 ge(sum(B0(r,b) for r in z)+sum(B1(r,b,0) for r in x)+sum(B1(r,b,1) for r in y),2*cost(X,Y,Z))
print("passed 450 reflected and collinear matrix tests")
```

### Level allocation and scalar cost on an independent grid

```python
from pathlib import Path
import numpy as np
from scipy.special import xlogy
from math import log,sqrt
text=Path("R3_REPORT.md").read_text()
blocks=text.split(chr(96)*3)[1::2]
xs,ys=[np.r_[0,np.fromstring(line,sep=' ')]/1e5 for line in blocks[0].strip().split('\n\n')]
data=np.array([np.fromstring(z,sep=' ').reshape(24,11) for z in blocks[1].strip().split('\n\n')])/1e10
bands=np.array([0,10,30,55,85,120,155,190,230,270,310,350,390,430,465,500])/1000
levels=np.fromstring(blocks[2],sep=' ')/1e7
eps=levels[-1]
a=.465
def f(y):return np.maximum(y-a,0)*(1+y)
def c(y):return np.minimum(y,a)
def l(z):return xlogy(z,np.abs(z))-z
def W(x,y):
 A=np.minimum(x,y);B=np.maximum(x,y);T=np.sqrt(abs(1-B*B))
 def H(z):return l(z+1-B)+l(z+1+B)-l(z+B-1)-l(z-B-1)
 def C(z):return l(z+1)+l(1-z)
 return np.where(A*A+B*B<=1,0,C(A)-C(np.where(B<=1,T,0))-np.where((B<=1)|(A*A>B*B-1),H(A)-H(T),0))
def V(z,d):return l(z-d)+l(z+1)-l(z-1)-l(z+d)
def lens(x):
 u=np.clip(x,1,sqrt(3))
 return V(u,3)-V(1,3),V(1/u,1/3)-V(1/sqrt(3),1/3)
dm=-np.diff(levels);dc=-np.diff(c(levels));df=-np.diff(f(levels))
powers=1.075**np.arange(len(dm))
b=[];g=[];e=[]
for length in powers:
 x=powers[:,None]/length;y=x.T
 unit=W(1,1)
 W0=W(np.minimum(1,x),np.minimum(1,y))
 W1=np.where(x<=1,0,np.where(y<=1,W(x,y)-W(1,y),np.where(x<=y,(W(x,x)-unit)/2,W(x,y)-(W(y,y)+unit)/2)))
 b.append(dm@W0@dm);g.append(2*dc@W1@dm+df@lens(1/x[:,0])[1]/4)
 e.append(((1+eps)*unit+dm@lens(x[:,0])[0])/4)
u=levels[1:]
b,g,e=map(np.asarray,(b,g,e))
base=np.r_[np.cumsum((b*dc+g*dm+e*df)[::-1])[-2::-1],0]
Y=np.sort(np.r_[np.geomspace(1e-7,.03,1000),np.linspace(.03,1,16001),xs[1:],levels])
j=np.searchsorted(-u,-Y,'left').clip(0,len(dm)-1)
D=(8*eps*Y**2+np.where(Y<eps,0,base[j]+b[j]*(c(Y)-c(u[j]))+g[j]*(Y-u[j])+e[j]*(f(Y)-f(u[j]))))/.69314718
Z=np.zeros_like(Y);F=np.interp(Y,xs,ys)
for p,q,bank in zip(bands,bands[1:],data):
 l,h,d,b1,m,P,S,T,U,V0,X=bank.T
 I=np.interp(Y,xs[1:],l+h+d+b1)+2*Y*np.interp(Y,xs[1:],m)
 I=np.where(Y<xs[1],l[0]*(Y/xs[1])**2,I)
 def cost(A,B,C,G,H):
  return np.maximum(0,np.max((A-G)[:,None]*Y**2+2*B[:,None]*Y*F+C[:,None]*F**2-H[:,None],axis=0))
 one=cost(P,S,T,d,l);two=cost(U,V0,X,b1,h)
 if not p:assert max(one)<1e-14
 Z+=2*(q-p)*(I+(one/(p*q) if p else 0)+two/((1-p)*(1-q)))
delta=Y*(.3808232537*Y+.6958772844*F)+.1034986438*.876*Y**2-Z/4
final=(delta-.1034986438*.876**2*D/2)/Y**2
print(len(Y),"min (13)",min(final),"target",1/(2*1.141822))
print("Gaussian D, integrated delta, net",np.trapezoid(2*D/Y,Y),np.trapezoid(2*delta/Y,Y),np.trapezoid(2*final*Y,Y))
assert min(final)>1/(2*1.141822)
assert np.trapezoid(2*D/Y,Y)>.787796/.69314718
```

### Local matrix identity, tilt conditions and added-state kernel

```python
from pathlib import Path
import numpy as np
from math import pi,log,sqrt
from scipy.special import roots_legendre,roots_genlaguerre
from scipy.integrate import quad
def ge(x,y):assert x+2e-8*max(1,abs(x),abs(y))>=y,(x,y)
def tr(a):return np.trace(a).real
def star(a):return a.conj().T
def nc(a):return np.sum(abs(a)**2)
def out(a):return np.outer(a,a.conj())
def cube(a):return tr(a@a@a)
rng=np.random.default_rng(1733)
def rand(n,m):return rng.normal(size=(n,m))+1j*rng.normal(size=(n,m))
# local matrix square
worst=0
for it in range(300):
 n=2+it%6
 t=2.91
 s=rng.uniform(.03,.97,n)
 if it%3==0:s[0]=s[1]
 D=np.diag(s);U=rand(n,3)/4
 Q=U@star(U);V=rand(n,3)/4
 def phi(x):
  d,p=np.linalg.eigh(D+x*Q)
  X=star(p)@(U+x*V)
  r=X@star(X)
  return .25*np.sum(abs(r)**2*(-t*np.tan(t*((d[:,None]+d[None,:])/2-.5))))
 h=1e-5
 prime=(phi(-2*h)-8*phi(-h)+8*phi(h)-phi(2*h))/(12*h)
 c=t*(s-.5)/2
 M=-t*np.tan(c[:,None]+c[None,:])*Q
 C=Q/np.cos(c[:,None]+c[None,:])
 z=c[:,None]-c[None,:]
 rem=np.sum(((C@C)*C.conj()).real*np.cos(c[:,None]+c[None,:])*(np.sinc(z/pi)-np.cos(z)))*t*t/4
 ge(rem,0)
 rhs=nc(V-M@U/2)+rem
 lhs=nc(V)-prime-t*t/4*cube(Q)
 worst=max(worst,abs(lhs-rhs)/max(1,abs(rhs)))
assert worst<1e-7
print("App A worst normalized residual",worst)
# Tilted derivative losses in E.6--7
worst=-1e9
for x in np.geomspace(.04,4,125):
 p=1/16;w0=63/64;H0=5/6;dy=1/96
 v=min(x,.89**-2)
 H=H0*min(x,1)**(-p)
 if x<=1:
  hy=hz=H;f=(H**2*w0)**(1/6);P=p;by=p/3;bz=3*p/8
 else:
  hy=H0*v**(-.5);hz=H0*v**(-.125);f=(H0**2*w0)**(1/6)*v**dy
  P=0;by=-dy if v==x else 0;bz=-3*dy/4-1/32 if v==x else 0
 for h,d,k,b,alpha in ((hy,dy,5/4608,by,1),(hz,.125,259/2048,bz,8/9)):
  r=alpha*h/H
  A=[[r-1,r*b+d-P/2],[r*b+d-P/2,r*b*b+d*P-k]]
  worst=max(worst,max(np.linalg.eigvalsh(A)))
print("E7 max residual eigenvalue",worst);ge(0,worst)
K=1/(1+(3-w0*w0)/(1-2*p)-2/H0)
J=2*K/H0
print("E8 independent integral",16*sqrt(K)*H0/(5*pi*w0)*16*quad(lambda u:u**6*(1-(1+J)*u**16+J*u**17)**2.5,0,1,epsabs=1e-14,epsrel=1e-12)[0])
# J.3 nonlinear penalty, direct positive-momentum kernel for a single Gaussian.
for size in [9,11]:
 x=np.linspace(-4,4,size);d=x[1]-x[0]
 y=np.stack(np.meshgrid(x,x,x),-1).reshape(-1,3)
 u=np.exp(-np.sum(y*y,axis=-1)/2);u/=np.linalg.norm(u)
 rho=u**2/d**3; eps=1e-6
 h=rho/(rho+eps);sig=.072*(6*pi*pi*(rho+eps))**(1/3)
 r=np.linalg.norm(y[:,None]-y[None,:],axis=-1)
 m=1/(2*sig); z=1/(m[:,None]+m[None,:]-1j*r)
 v=np.sqrt(h)/sig**2
 Q=.4*out(v)*np.imag(6*z**4-24j*r*z**5)/(12*pi*pi*np.where(r>0,r**3,1))*d**3
 np.fill_diagonal(Q,.017915904*u*u)
 a=(rho+eps)**(1/9);w=a*a;S=w**3@(u*u)
 Y=out(a)*Q;A=out(a*u);L=w@np.sum(Y**2,axis=-1)
 lim=1931/1890*11/32*.4*.017915904*S
 print("J3 grid",size, np.trace(Q),L/lim, cube(A+Y)/S)
 ge(lim,L);ge(1.0633669*S,cube(A+Y))
# normalized added distribution
s,w=roots_genlaguerre(24,6);w=w/720
for h in (0,.5,1.):
 bracket=1-h+h*(s-4)/3
 assert abs(w@bracket-1)<1e-12 and abs(w@(bracket**2)-1-7*h*h/9)<1e-12
print("J4 moments",w@s,w@(s*s))
```

### Weighted rectangle and shift mixing

```python
from math import pi,sqrt
import numpy as np
from scipy.special import roots_legendre
from scipy.linalg import eigh
def ge(x,y):assert x+2e-7*max(1,abs(x),abs(y))>=y,(x,y)
x,w=roots_legendre(58);x=(x+1)*pi/2;w=w*pi/2
Y,Z=np.meshgrid(x,x,indexing='ij')
def flat(a):return a.reshape(-1)
y,z=flat(Y),flat(Z);W=flat(w[:,None]*w)
n=13
s=np.sin(x[:,None]*np.arange(1,n+1))*sqrt(2/pi)
c=np.cos(x[:,None]*np.arange(1,n+1))*np.arange(1,n+1)*sqrt(2/pi)
U=np.kron(s,s);du=[np.kron(c,s),np.kron(s,c)]
V=11+8*np.cos(y)*np.cos(z)
b=np.exp(.23*np.cos(y)*np.sin(z))
Z=[-8*np.sin(y)*np.cos(z)/V,-8*np.cos(y)*np.sin(z)/V]
Lb=[-.23*np.sin(y)*np.sin(z),.23*np.cos(y)*np.cos(z)]
def gr(x,y,w):return x.T@(w[:,None]*y)
A=gr(U,U,W*V)
dy,k1,dz,k2=1/96,5/4608,1/8,259/2048
def mats(j,F,D):
 a=[1,.75][j]
 return b[:,None]**(a/2-1)*F,b[:,None]**(a/2-1)*(D+(a/2-1)*Lb[j][:,None]*F)
for j,(d,k,alpha) in enumerate(((dy,k1,1),(dz,k2,.75))):
 f,g=mats(j,U,du[j])
 B=W*b**(-alpha)
 T=gr(f,g,B*Z[j]*d)
 A+=T+T.T-gr(f,f,B*k*Z[j]**2)-gr(g,g,B)
a,P=eigh(A);P=P[:,a>0];a=a[a>0]
f=U@P;df=[D@P for D in du]
kap=3.37248;rn=(1.2*(1.5*pi)**(2/3)/kap)**1.5
bound=rn*1.0011261/(96*pi)*(W@(b**2*V**3))
print("Ritz positives, sum/8, E4 bound",len(a),a@a/8,bound)
ge(bound,a@a/8)
p=1/16;w0=63/64;H0=5/6;K=1/(1+(3-w0*w0)/(1-2*p)-2/H0)
KN=kap/2*4**(2/3)
small=[np.inf]*2
for t in np.linspace(.001,.99*max(a),71):
 r=np.sqrt(np.clip(a-t,0,None));rho=f**2@r;tau=f**2@(r**3)
 x=t/(K*V);v=np.clip(x,1,.89**-2)
 H=H0*np.minimum(x,1)**(-p);hy=H*v**(-.5);hz=H*v**(-.125)
 m=(H**2*w0)**(1/6)*v**dy
 F=m**1.5*hy**(-.25);M=m**12/hy**3;omega=F**(8/3)*hz**(1/3)
 a0=M*tau/3-KN*b**(-4/3)*omega*rho**(5/3)
 a1=a0+H*((V-t)*rho-tau)
 for j,(d,k,alpha) in enumerate(((dy,k1,1),(dz,k2,.75))):
  ff,gg=mats(j,f,df[j])
  u,vv=(p/3,-dy) if j==0 else (3*p/8,-3*dy/4-1/32)
  L=np.where(x<1,u,np.where(x<.89**-2,vv,0))
  q=ff**2@r;q1=2*(ff*gg)@r
  T=gg**2@r;Wj=q1*q1/(4*q)
  delta=j/9
  a0+=b**(-alpha)*[hy,hz][j]*(T-delta*Wj+(1-delta)*(L*Z[j]*q1+L**2*Z[j]**2*q))
 small=[min(small[0],W@a0),min(small[1],W@a1)]
print("min E6 and reduced integrals",small)
ge(min(small),0)
# 16t measure and derivative mixing on unequal rank weights using t=u*sin(theta)^2
s=np.linspace(.09,3.8,len(a))
M=np.array([.0]*len(a));N=M.copy()
nodes,ww=roots_legendre(100)
def J(q,q1):return W@(b**(-.75)*q1**2/(4*q))
ff,gg=mats(1,f,df[1])
tmin=0;mix=0
for tmax in 4*s:
 th=(nodes+1)*pi/4
 u=tmin+(tmax-tmin)*np.sin(th)**2
 weights=ww*(tmax-tmin)*np.sin(2*th)/8/np.sqrt(u)
 r=np.sqrt(np.maximum(4*s[None,:]-u[:,None],0))
 M+=weights@r;N+=weights@(u[:,None]*r+r**3/3)
 for rr,wt in zip(r,weights):mix+=wt*J(ff**2@rr,2*(ff*gg)@rr)
 tmin=tmax
direct=J(ff**2@s,2*(ff*gg)@s)
print("16t beta error, gradient/direct",max(abs(M-s)),max(abs(N-2*s**2)),mix/direct)
ge(mix,direct)
```

### Large Dirichlet frames and specific three-dimensional wells

```python
import numpy as np
from scipy.special import roots_legendre
from scipy.integrate import quad
from math import pi, sqrt, exp
K=.6*(6*pi*pi)**(2/3)
kap=3.37248
rn=(1.2*(1.5*pi)**(2/3)/kap)**1.5
rx=1.141822
rs=1.0011261
R=rn*rs
B0=.017915904
D0=.005201058594816
M=1+3*B0+(3+27/64+.4)*1931/1890*11/32*.4*B0
nu=1+3/4096
xi=np.array([1,.75,.5625])
d=np.array([0,1/96,1/8]); k=np.array([0,5/4608,259/2048])
c0=(1+xi/9)**2-1-2*(1+xi/9)*d+k
cE=c0.copy();cE[0]=(1+31/288)**2-1
cJ=(1+B0)*c0+16*B0/9
a1=(rx*rn)**(-2/3);a2=(8*pi/rn)**(2/3)/K
be=(8*pi/R)**(2/3)/K/nu**(1/3)
bj=be*nu**(1/3)*(1+B0)**2/M**(1/3)-D0
g=1.024/(9*3.024)
m=np.array([1,1.015,1.049])
c=m@cJ/sum(m)
ka=3*1.024**(1/3)/3.024*a1
kb=3*m.prod()**(1/3)/sum(m)*bj
print("independent scalar",rn,ka,kb,g,c,((c+g)/(c*ka+g*kb))**1.5)
print("independent short",((.137217078189300+1/27)/(.137217078189300*(rn*2/sqrt(3))**(-2/3)+a2/27))**1.5)

for R in (5,12,24):
 i=np.arange(1,R);n=4*R+9
 x=(np.arange(n)+.5)*pi/n
 U=np.sqrt(2/pi)*np.sin(x[:,None]*i)
 D=np.sqrt(2/pi)*np.cos(x[:,None]*i)*i
 A=U**2
 S=i[:,None,None]**2+i[None,:,None]**2+i[None,None,:]**2
 mask=(S<R*R)
 def dens(a):return np.einsum("ijk,xi,yj,zk->xyz",mask,a,A,A,optimize=True)
 rho=dens(A);rho1=dens(2*D*U)
 T=S[mask].sum();N=mask.sum()
 I=np.mean(rho**(5/3))*pi**3
 W=3*np.mean(rho1**2/(4*rho))*pi**3
 D0=K*I
 E=(N*R**2-T)*15/(pi*R**5)
 assert T>=W and T>=D0*a1+W/27 and T>=D0*a2-.1372170781893*W and T>=D0*ka+g*W and T>=D0*kb-c*W and T>=D0*.921768276977133 and E<1
 print(R,N,T,(D0/T)**1.5,W/T,E)
# V=sum of two shifted Gaussian wells and V truncated oscillator
from scipy.integrate import quad
from scipy.special import comb
from math import exp
c0=2.8
G=exp(-c0**2)
# two Gaussian mass overlap G and kinetic cross G(3/2-c0^2).
TT=2*(1.5-G*G*(1.5-c0*c0))/(1-G*G)
p=lambda x:exp(-2/3*(x-c0)**2)+exp(-2/3*(x+c0)**2)
den=lambda x:(exp(-(x-c0)**2)+exp(-(x+c0)**2)-2*G**2*exp(-x*x))/(sqrt(pi)*(1-G**2))
vint=.6*quad(lambda x:p(x)*den(x),-14,14)[0]
integ=.6*pi*quad(lambda x:p(x)**2.5,-14,14)[0]
a=5*TT/3/vint
print("Gaussian pair",TT,"depth",a,"ratio",(a*vint-TT)*15*pi**2/(a**2.5*integ))
a=7.5
vint=4/sqrt(pi)*quad(lambda x:x*x*(a-x*x)*(1+2*x*x)*exp(-x*x),0,sqrt(a))[0]
integ=4*pi*quad(lambda x:x*x*(a-x*x)**2.5,0,sqrt(a))[0]
print("truncated oscillator",(vint-9)*15*pi*pi/integ)
```

### Division instrumentation of a separate in-memory run

```python
from pathlib import Path
import ast,collections
V=Path('verify_r3.py').read_text()
seen=collections.Counter()
def div(x,y,line):
 v=x/y
 if isinstance(v,float):seen[line]+=1
 return v
class Rewriter(ast.NodeTransformer):
 def visit_BinOp(self,node):
  self.generic_visit(node)
  if isinstance(node.op,ast.Div):return ast.copy_location(ast.Call(func=ast.Name('div',ast.Load()),args=[node.left,node.right,ast.Constant(node.lineno)],keywords=[]),node)
  return node
tree=ast.parse(V)
print("slashassign",[(i.lineno,ast.unparse(i)) for i in ast.walk(tree) if isinstance(i,ast.AugAssign) and isinstance(i.op,ast.Div)])
env={'div':div,'__name__':'audit','print':lambda *args,**kwargs:None}
exec(compile(ast.fix_missing_locations(Rewriter().visit(tree)),'memory-instrument','exec'),env)
env["main"]()
print("float divisions",seen)
```
