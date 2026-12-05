# Round 2 · The complex Grothendieck constant

For arbitrary finite complex matrices and vector dimensions, the two certificates give

\[
\boxed{1.40078 < K_G^{\mathbb C} < 1.404592370.}
\]

The lower endpoint rises by **0.0007099965** over HJM's \(4000/2857\). The upper endpoint falls by **0.000094264** from Round 1 and **0.000306184746** from HJM's reported upper bound. Haagerup's proposed \(1.404575934663742\ldots\) is inside the interval, about **0.0000164353** below its upper endpoint. The thousandths digit remains open. The result is a computational mathematical certificate from this project. The comparisons are to the two supplied papers and Round 1. [Complex HJM paper](https://arxiv.org/abs/2609.25462) · [Haagerup](https://doi.org/10.1007/BF02790792) · [Round 1](R1_REPORT.md)

There is a separate conclusion about the *lower-bound method*. Even an exact solution of the fixed HJM two-term game cannot reach 1.402. Allowing eight terms still cannot disprove the conjecture from above by the reciprocal-norm method. These are rigorous limitations on specific witnesses.

| Gaussian game, with leading multiplier one | Strict upper bound on the lower bound obtainable as the reciprocal of its uniform scalar norm |
|---|---:|
| Two terms, fixed cubic multiplier \(-37/50\) | 1.401630 |
| Two terms, any cubic penalty \(\varepsilon\ge0\) | 1.402279 |
| Three terms, any remaining real multipliers | 1.403839 |
| Four terms, any remaining real multipliers | 1.404195 |
| Eight terms, any remaining real multipliers | **1.404565** |

Run `python3 -I -B verify_r2.py` in this folder. It contains all witness data and compiles a short C++17 integer program for the lower-bound integrations. Its mathematical comparisons use integers and rational enclosures. The default run also performs two independent numerical falsification checks. `--exact-only` skips those simulations. The optional `search_r2.py` uses NumPy and SciPy.

## 1. From scalar games to a lower bound

Write \(P=P_{1,0}\), \(Q=P_{2,1}\) for the orthogonal complex Hermite projections on standard proper complex Gaussian space, of any finite dimension. Set \(e=37/50\) and \(T=P-eQ\). The Gaussian density in one complex coordinate is \(\pi^{-1}e^{-|z|^2}\). Denote the supremum of \(\Re\langle f,Tg\rangle\) over scalar unit-modulus functions and all dimensions by \(v\). Multiplying by a constant phase handles the absolute value. Then \(K_G^{\mathbb C}\ge1/v\). Indeed, finite measurable partitions turn the bilinear pairing into finite matrices. Conditional-expectation approximation in \(L^2\) extends their inequality to bounded functions, including vector-valued unit functions. In dimension \(n\), \(g(z)=z/\|z\|\) is within \(1/\sqrt n\) in \(L^2\) of \(z/\sqrt n\), by the variance of \(\|z\|^2/n\). The latter is fixed by \(T\), and \(\|T\|_{2\to2}=1\). Thus the vector objective tends to one.

Successively replacing each of the two scalar functions by the phase of the operator applied to the other increases the real pairing. Both resulting functions have charge one, meaning \(f(e^{i\theta}z)=e^{i\theta}f(z)\), except on a Gaussian null set. The zero-polynomial case has zero objective. Set \(h=(f+g)/2\), \(k=(f-g)/2\). They satisfy \(|h|^2+|k|^2=1\), and self-adjointness gives

\[
 S=\Re\langle f,Tg\rangle=t^2-e\|Qh\|^2+e\|Qk\|^2-\|Pk\|^2,\qquad t=\|Ph\|.
\]

Choose a unitary coordinate so \(Ph=tz\) in the first coordinate, and write \(w\) for all others. Then \(0\le t\le\nu=\mathbb E|z|=\sqrt\pi/2\). Put \(H=z(|z|^2-2)/\sqrt2\), \(b=-\Re\mathbb E\bar Hh\), \(c_1(w)=\mathbb E_z k\), and \(r=\|Q_w c_1\|_2\). If \(r>0\), set \(Y=|Q_wc_1|/r\), \(x^2=\mathbb E Y^4-2\). When \(r=0\), set \(x=0\). All scalar profiles below use the **same** \(t,b,r,x\) for any given pair of functions. Maximizing over a fresh residual or discarding the completed square for each profile weakens the final bound.

## 2. A sharper cubic moment estimate

For a normalized charge-one Wick cubic, \(Y\) its modulus, the verifier proves

\[
 \mathbb E Y^2=1,\quad 0\le x^2=\mathbb E Y^4-2\le60,\quad
 \mathbb E Y^6\le 6+9x^2+49.423x^3,\quad \mathbb E Y\le 489/500.
\]

Here are the tensor identities and the checks that make the estimate independent of dimension. For \(X=\sqrt2\Re q\) write \(X=I_3(f)\) with real symmetric tensor \(f\) and \(6\|f\|^2=1\). Flatten it as \(F_{ab,c}=f_{abc}\), set \(G=F^TF\), \(S=\mathrm{sym}_4(FF^T)\), \(D=FG\), \(U=SF\), \(s=\|G\|^2\), \(h_4=\|S\|^2\), \(B_0=\|F^T\mathrm{vec}(G)\|^2\), and \(A_0=\sum f_{abc}f_{dec}G_{ad}G_{be}\). All unmarked norms here are Hilbert–Schmidt. The Wick cumulants satisfy

\[
\begin{split}
 \kappa_4&=1296s+1944h_4,\\
 \kappa_6/46656&=(135/2)\operatorname{tr}S^3-20\|D\|^2+(45/2)B_0
 +(165/2)\langle D,U\rangle+45\|U\|^2+45A_0.
\end{split}
\]

`cubic_check` proves both polynomial identities. Each contracted index is an edge joining two tensors. Enumerating all connected loopless cubic multigraphs on four or six labeled vertices gives exactly the connected Wick pairings with multiplicity \((3!)^n/\prod m_{ij}!\). The code expands the right sides into that same basis and compares the integer coefficients after vertex permutations. This is a finite proof for arbitrary tensor entries.

Symmetrization gives \(h_4\le s\), and \(\|F\|_{\rm op}^2\le\sqrt s\). Diagonalizing \(G\) and using \(2\lambda_a\lambda_b\le\lambda_a^2+\lambda_b^2\) gives \(A_0\le\|D\|^2=\operatorname{tr}G^3\le s^{3/2}\). Also \(B_0\le s^{3/2}\), \(\operatorname{tr}S^3\le h_4^{3/2}\), \(\|U\|^2\le h_4\sqrt s\), and \(\langle D,U\rangle\le s\sqrt{h_4}\). Thus for \(y=\sqrt{h_4/s}\),

\[
\kappa_6/\kappa_4^{3/2}\le
 \frac{95/2+(165/2)y+45y^2+(135/2)y^3}{(1+3y^2/2)^{3/2}}.
\]

Circular symmetry gives \(\kappa_4=3x^2/2\) and \(\kappa_6=5(\mathbb E Y^6-6-9x^2)/2\). Bernstein coefficients on 500 rational intervals prove the square of the last rational expression times \(54/100\) is less than \(49.423^2\). Finally \(s\le(\operatorname{tr}G)^2=1/36\) gives \(x^2\le60\).

For the first absolute moment choose any \(A,d>0\). The polynomial

\[
(y^2-Ay+d)^2(y^2+2Ay+A^2+d)\ge0\quad(y\ge0)
\]

has only one odd-power term, \(-2A^3 d y\). After expectation, its other terms are bounded using moments two, four and six. `moment_rho` chooses rational \(A,d\) on each hundredth of \(0\le x\le7.75\). Its upper expression in \(x\) has the form \(a+bx^2+cx^3\), \(c\ge0\), so its largest value on an interval is at an endpoint. This proves \(\rho=0.978\) even with the older sixth-moment coefficient 50. By duality \(\|Qu\|_2\le\rho\) for \(|u|\le1\). In particular \(0\le r\le\rho\).

## 3. Certifying the scalar profiles

Set \(A=|z|^2-1\), \(B=z^2/\sqrt2\) and \(c_V(w)=\mathbb E_z\bar V k\). Write \(\xi=(c_1,c_A,\bar c_B)\), \(\zeta=(c_z,c_H)\). A profile has scalars \(\ell,\beta,0<\delta<e\) and positive real matrices satisfying

\[
 E\succeq\operatorname{diag}(-1,e,e),\quad E\succeq\operatorname{diag}(e-\delta,0,0),\quad
 R\succeq\operatorname{diag}(-1,e),\quad R\succeq\operatorname{diag}(e,0).
\]

Let \(\mathcal E=\xi^*E\xi+\zeta^*R\zeta+e|c_{\bar z}|^2\). Tensor-product Hermite orthogonality gives

\[
e\|Qk\|^2-\|Pk\|^2\le\mathbb E_w\mathcal E+\delta r^2.
\]

Indeed, the six summands of \(Qk\) have first-coordinate factors \(1,A,B,z,H,\bar z\) and corresponding residual bidegrees \((2,1),(1,0),(0,1),(1,1),(0,0),(2,0)\). The two summands of \(Pk\) use \(1,z\) with residual bidegrees \((1,0),(0,0)\). Apply the matrix inequalities on each residual bidegree, conjugating the \(c_B\) coefficient to put it in the appropriate block. Orthogonal complementary blocks contribute nonnegative forms.

Let \(L=z(\ell+\beta(|z|^2-2))\). Retaining the component of the completed square along \(H\) gives

\[
 -e\|Qh\|^2\le 2\beta\Re\mathbb E\overline{z(|z|^2-2)}h+2\beta^2/e-e(b-\sqrt2\beta/e)^2.
\]

For \(q=\delta Q_wc_1\), the identity \(\delta r^2=2\Re\mathbb E\bar q c_1-\delta r^2\) holds. Define \(\Psi(s)\) as \(2\beta^2/e\) plus the supremum over one-coordinate phase pairs of \(\mathcal E+2\Re\mathbb E(\bar L h+s k)\), with real \(s\). Rotating the coordinate and both outputs shows that the corresponding complex parameter enters only by its modulus. The supremum is a convex, 2-Lipschitz function of real \(s\). Conditional use of the supremum at \(s=|q|\) gives

\[
 S\le t^2-2\ell t+\mathbb E\Psi(\delta rY)-\delta r^2-e(b-\sqrt2\beta/e)^2. \tag{1}
\]

For a check of \(\Psi\), use the real coordinate basis
\(\mathcal B=(1,A,B,i,iA,-iB,z,H,iz,iH,\bar z,i\bar z)\), with \(M=\operatorname{diag}(E,E,R,R,eI_2)\). If \(K_j=\Re\mathbb E\overline{\mathcal B_j}k\), then \(\mathcal E=K^TMK=\sup_v(2v^TK-v^TM^{-1}v)\). Optimizing the two phases leaves the two moduli \(|s+\mathcal Bv\pm L|\). Upper bound each by \((w+|s+\mathcal Bv\pm L|^2/w)/2\), using a positive step price \(w=w_\pm(z)\). The resulting quadratic in \(v\) is globally below the claimed cap precisely when its augmented Schur matrix is positive semidefinite. `price_schur` proves positive definiteness by integer elimination, subtracting an upper bound on the sum of absolute entry errors in each diagonal row first.

The ten profile witnesses include a new midpoint between the two highest published slopes. Its matrices and slopes are rational averages, its squared-price polynomials interpolate the neighboring price recipes, and it has 37 newly fitted and checked moment majorants. The full data also include nine profiles derived from the authors' supporting data. The checker rebuilds **all 1,116 node prices and 257 physical polynomial bounds**. Neither an external results file nor a published scalar cap is assumed. The upstream program's original stored caps missed this machine's outward replay by up to \(3.20\cdot10^{-10}\). The new proof gives each node a \(10^{-7}\) allowance and carries it into (1). [HJM supporting data at the inspected revision](https://github.com/sheilman77/grothendieck_cx/blob/7139f4cb8d0f30c2eb4c1267c46732a9d5229c3f/check_complex_lower.py)

The angular and radial cells have their exact Gaussian moments enclosed. On a radial endpoint \(r\le8\), the base tails are \(J_0=e^{-r^2}\), \(J_1=r e^{-r^2}+\sqrt\pi/2-\int_0^r e^{-u^2}du\), with \(J_k=r^ke^{-r^2}+(k/2)J_{k-2}\). The exponential and its integral use 445 alternating terms on a \(10^{-95}\) grid. Uniformly for \(r^2\le64\), the first omitted exponential term bounds the remainder. Rounding error in an individual term is at most \(e^{64}/10^{95}\) by the forward recurrence. Sines and cosines for the angular integrals use quadrant reduction and 100 Taylor terms with arguments bounded by \(\pi/2\). Machin's formula and alternating arctangent series enclose \(\pi\). These errors, including the radial recurrence, are smaller than one unit of the integration grid \(2^{-59}\). Centers carry two such units of error. The entire radial tail beyond 8 is integrated with constant price \(10^6\).

The embedded C++ program chooses a strictly positive dyadic price on each cell by integer evaluation and integer square root. Any such positive choices are admissible. It encloses reciprocal sums/differences on the \(2^{-44}\) grid and integrates them against the Gaussian moments using checked 128-bit accumulations. For centered intervals \(a\pm e_a,b\pm e_b\), the product error allowance is \(|a|e_b+|b|e_a+e_ae_b\). Python then forms the real Schur matrices as rational intervals. Convex interpolation bounds \(\Psi\) between consecutive price nodes and its Lipschitz bound supplies the infinite affine tail. The verifier checks each physical polynomial against every chord in the Bernstein basis and checks its entire remaining tail by shifting its ordinary coefficients.

For each majorant \(p=a_0+a_2s^2+a_4s^4+a_6s^6\), \(a_6\ge0\), evaluating its expectation in (1) gives

\[
 C_p(r,x)=a_0+(a_2\delta^2-\delta)r^2+a_4\delta^4(2+x^2)r^4+a_6\delta^6(6+9x^2+49.423x^3)r^6+10^{-7}.
\]

All admissible polynomials for a profile bound the same quantity. The verifier intersects their bounds on a complete subdivision of \([0,.978]\times[0,7.75]\). For fixed \(r\), the maximum in \(x\) is at an endpoint by the derivative test in section 2. The elementary profile has \(\ell=\beta=0\), \(C=e\rho^2\). To combine two profiles, average their inequalities with weight \(\lambda\in\{0,1/12,\ldots,1\}\). The two square terms always subtract at least \(2\lambda(1-\lambda)(\beta_i-\beta_j)^2/e\). The resulting upper bound is a quadratic in \(t\) with leading coefficient one. On each residual rectangle the verifier uses integer square roots to prove the union of its strict sublevel intervals covers \([0,.886227]\supset[0,\nu]\). There are 10,531 rectangles visited, including subdivisions and accepted leaves. This proves \(S<1/1.40078\) with uniform strict slack and completes the lower bound.

## 4. The upper bound from radial changes in the phase direction

A pair of bounded scalar outputs defines a valid kernel if the same random construction works simultaneously for every pair in the two lists of vectors in a matrix inequality. Convex mixtures are valid. Write \(K(z)=\sum_{j\ge0}c_j z|z|^{2j}\) with absolutely summable coefficients and positive real \(c_0\). For a matrix whose scalar-phase supremum is one, the objective using \(K\) has modulus at most one. Each monomial is the inner product of tensorized unit vectors \(u^{\otimes(j+1)}\otimes\bar u^{\otimes j}\), so its objective has modulus at most \(K_G^{\mathbb C}\). Isolating the leading term and taking the supremum gives

\[
   (c_0-\textstyle\sum_{j>0}|c_j|)K_G^{\mathbb C}\le1.
\]

Let \(g=(0,g_2,g_3)\) be nonnegative integer grades. Use three independent standard complex Gaussian projections on the corresponding tensorized input vectors. Thus \(\mathbb E X_j\bar Y_j=z|z|^{2g_j}\); different coordinates are independent. This realizes the prescription for all vector pairs simultaneously. For a row choose real unit vectors \(a_0,\ldots,a_m,c\in\mathbb R^3\), a rational \(d\ge0\), and the reflection \(J=\mathrm{diag}(1,-1,-1)\). Define

\[
 v(X)=e^{-d|c\cdot X|^2},\quad F(X)=\sum_{i=0}^m{m\choose i}v(X)^i(1-v(X))^{m-i}\operatorname{phase}(a_i\cdot X),\qquad G(Y)=F(JY).
\]

The coefficients are nonnegative and sum to one on every input. Hence the outputs are in the unit disk, and rotating an input rotates its output by the same phase. The construction permits the phase direction to vary with the observed Gaussian radius. Its largest row uses five directions. All directions are exactly rational on the sphere using two circle parameters, \(C(p)=((1-p^2)/(1+p^2),2p/(1+p^2))\) and \(a=(C_1(p)C_1(q), C_2(p)C_1(q), C_2(q))\). The list `UPPER_ROWS` gives all 20 rows and their integer weights, which sum to 100000000000003.

Expanding the Bernstein weights leaves terms \(e^{-p|c\cdot X|^2}\operatorname{phase}(l\cdot X)\), where \(p=hd\), \(i\le h\le m\), with coefficient \((-1)^{h-i}{m\choose i}{m-i\choose h-i}\). For one pair of terms denote the left phase and gate directions by \(l,c\) and the reflected right directions by \(r,f\). Let their damping coefficients be \(p,q\). For a real input \(t\) put \(s=t^2\), \(S=\mathrm{diag}(s^{g_j})\),

\[
 m=l^TSr,\quad n=c^TSf,\quad u=l^TSf,\quad v=c^TSr,\quad j=l^Tc,\quad k=r^Tf.
\]

The following polynomials give the complete phase correlation:

\[
\begin{split}
 D&=(1+p)(1+q)-pqs n^2,\\
 A&=D-p(1+q)j^2+2pqjsnu-q(1+p)su^2,\\
 B&=D-q(1+p)k^2+2pqksnv-p(1+q)sv^2,\\
 N&=mD-p(1+q)jv+pjqnk+pqs unv-q(1+p)uk,\\
 P&=AB,\qquad H=sN^2.
\end{split}
\]

Indeed, for the pair of gate coordinates the covariance is \(\left(\begin{smallmatrix}1&tn\\tn&1\end{smallmatrix}\right)\). Adding the two damping terms to the Gaussian precision gives mass \(1/D\). The rank-two covariance update subtracts the contraction with \(D^{-1}\left(\begin{smallmatrix}p(1+q)&-pqtn\\-pqtn&q(1+p)\end{smallmatrix}\right)\) between the two covariance blocks of the phase and gate coordinates. Its phase variances and cross covariance are \(A/D,B/D,tN/D\). The verifier also compares these polynomials to direct inverses and determinants of six-by-six rational covariance matrices.

For centered complex Gaussian phases of correlation \(x\), their expectation is \(x\int_0^{\pi/2}\cos^2\theta/\sqrt{1-x^2\sin^2\theta}\,d\theta\) for real \(x\). One derivation inserts \(|Z|^{-1}=\pi^{-1/2}\int_0^\infty y^{-1/2}e^{-y|Z|^2}dy\) on both sides. If the two variances are one, the damped numerator becomes \(x/[(1+y)(1+w)-ywx^2]^2\). Integration in \(w\), then \(y=\tan^2\theta\), gives the formula. Thus the series in \(s\) for a damped term's kernel divided by \(t\) is

\[
 \frac{N}{D}\int_0^{\pi/2}\frac{\cos^2\theta}{\sqrt{P-H\sin^2\theta}}d\theta
 =\frac{N}{D\sqrt P}\sum_{j\ge0}h_j(H/P)^j,\qquad h_0=\pi/4,\quad h_j=h_{j-1}(2j-1)^2/[4j(j+1)].
\]

The coefficient recurrence follows by binomial expansion and integration by parts. Charge one extends the real-axis kernel to every complex correlation. Reflection and interchange of the left and right terms give equal real coefficients, which accounts for the off-diagonal factor two in the checker.

### Exact finite coefficients and infinite tails

The finite sums use integer centers in units \(10^{-58}\) and one outward bound on the total absolute coefficient error. A product costs at most \(\|a\|_1e_b+\|b\|_1e_a+e_ae_b\) before rounding. Truncation decreases this norm. For \(V=p^{d/2}\), the identity \(2pV'=dp'V\) yields successive enclosing coefficients, starting with integer square root or division. Polynomial multiplication uses exact signed integer convolution or a packed equivalent with enough bits to avoid overlap. All coefficients of \((H/P)^j\) vanish below degree \(j\). Several truncation orders are permitted, since each component pays for its own tail before the centers are added.

For the analytic tail, take a rational radius \(R>1\) in the **\(s\)-plane**. The Schur recursion for the reversed real polynomial proves \(D,P\) have no zeros in \(|s|\le R\). If the reversed coefficient sequence is \((a_0,\ldots,a_d)\) written leading first, \(|a_d|<|a_0|\) and the transformed coefficients \(a_0a_i-a_da_{d-i}\), \(i<d\), give the disk-root criterion by Rouché on the unit circle. The verifier then proves \(|D|\ge d_0>0\) and a positive lower bound \(m_0\) on the distance from zero to the entire complex segment \([P,P-H]\) on the circle. Continuity of the zero count gives no zeros of \(P-vH\) inside for any \(v\in[0,1]\). The square root has its analytic branch from zero. The integral is analytic on the disk, with boundary bound

\[
 M\le\frac{\sum_j |N_j|R^j}{d_0\sqrt{m_0}},\qquad
 \sum_{j\ge n}|c_j|\le M R^{-n}/(1-R^{-1}).
\]

The circle test uses rational unit-circle parametrizations of both upper quadrants and conjugation for the lower half. At each node it evaluates both segment endpoints, their exact Euclidean distance to zero after integer enclosure, and a local derivative bound. A global bound on the second derivative covers the gap to the nearest node. This last step resolves near-axis cancellation of the large damping terms.

A second bound uses the Hermite expansion. Under correlation \(t^{2g_i+1}\), a Hermite term of ordinary degree \(d_i\) in coordinate \(i\) contributes \(t^{\sum_i(2g_i+1)d_i}\). This follows by matching coefficients of the Gaussian Wick generating functions; independence multiplies the factors. Grouping by output degree gives Gram matrices, hence Cauchy–Schwarz bounds the sum of absolute cross coefficients in any tail by the geometric mean of the two diagonal tail masses. The full diagonal mass of a damped phase is exactly \(\mathbb E e^{-2p|c\cdot X|^2}=1/(1+2p)\). The verifier subtracts enclosed finite diagonal sums and uses the smaller tail bound. This also proves absolute summability and legitimizes evaluation at the boundary.

For the certified mixture, the linear coefficient is approximately **0.711951779181**, the absolute nonlinear prefix is **0.000001050830**, and the total arithmetic and tail allowance is **0.000000397950**. The coefficient functional is 1-Lipschitz in the sum of absolute errors. The exact reciprocal is less than **1.404592370**.

## 5. What the lower games can prove

The Gaussian rounding rows also give genuine adversaries for the game of section 1. To justify a coordinate of grade \(g\), take a normalized sum of independent products of \(g+1\) ordinary complex Gaussians and \(g\) conjugates, all on disjoint coordinates. For the left and right inputs of real correlation \(t\), the paired sums converge jointly to proper complex Gaussians with correlation \(t^{2g+1}\) by the central limit theorem. Different grades can use independent coordinates. The rounding maps are bounded and continuous except on Gaussian null sets, so their correlations converge pointwise on \((-1,1)\). Each approximating Hermite series has absolute coefficient sum at most one by Parseval and Cauchy–Schwarz. Every subsequence therefore has a coefficientwise convergent subsequence whose power series has the same limit on compact subdisks. Uniqueness of Taylor coefficients gives convergence of each fixed coefficient. Since the maps have charge one, ordinary degree \(2j+1\) is precisely bidegree \((j+1,j)\). Thus a graded response with coefficients \(c_j\) proves \(\sup_n\|\sum q_jP_{j+1,j}\|_{\infty\to1}\ge\Re\sum q_j c_j\) for every finite real list.

### A stronger explicit adversary for two terms

Take independent Gaussian coordinates \(z,w\) of grades zero and one, respectively. Split \(|z|\le8\) into hundredth-wide bins and use their midpoint \(r\). Let \(d\) be \(r[1+\beta(r^2-2)]/\gamma\) rounded to the nearest multiple of \(1/256\) and clipped to \([0,20]\). Use \(F=\mathrm{phase}(d\,\mathrm{phase}(z)+w)\), \(G=F(z,-w)\); on the radial tail both outputs are \(\mathrm{phase}(z)\). This step rule defines the actual adversary exactly.

Conditionally on the radius, after rotating out \(\arg z\), write \(v=d^2/2\). The mean phase is \(a(d)=\nu d e^{-v}(I_0(v)+I_1(v))\), and its coefficient on \(w\) is \(c(d)=\nu e^{-v}I_0(v)\). To derive the first identity, insert the inverse-radius Laplace integral into \(\mathbb E\mathrm{phase}(d+w)\). It gives \((d/\sqrt\pi)\int_0^1 y^{-1/2}(1-y)^{1/2}e^{-d^2y}dy\); putting \(y=(1-\cos\theta)/2\) yields the two Bessel integrals. Gaussian integration by parts gives \(\mathbb E\bar w\,\mathrm{phase}(d+w)=\mathbb E[1/(2|d+w|)]\); the same substitution yields the second identity. The singular derivative is locally integrable and follows also by smoothing the phase.

Let \(A=\mathbb E[|z|a(d)]\), \(B=\mathbb E[|z|(|z|^2-2)a(d)]\), \(C=\mathbb E[c(d)]\), with the specified tail rule. The two coefficients are exactly \(c_0=A^2\), \(c_1=B^2/2-C^2\). These are all the degree-one and degree-three components visible to this graded map. `barrier` encloses the radial moments and uses positive factorial series for \(I_0,I_1,e^v\). Here \(v\le200\); after 720 terms, the discarded exponential tail is at most twice its first term. The Bessel tails are bounded by the corresponding exponential tails using \({2k\choose k}\le4^k\). Fixed-point floor errors are propagated before division.

For \((\beta,\gamma)=(.17346,.1762)\) this proves the fixed game's reciprocal is **less than 1.401630**. For \(\beta=.16917\), the choices \(\gamma=.230,.248\) give lower score lines \(a-\varepsilon b\) with opposite slopes. Their maximum is bounded below by the height of their intersection, proving the ceiling **1.402279** for every \(\varepsilon\ge0\). This explains why the Round 1 optimized-pool score could not be used as the true score of HJM's fixed game.

### A certificate for every choice of three, four or eight multipliers

For each length \(m=3,4,8\), `GAME_ROWS` contains \(m\) signed physical rows. A negative sign reverses one output. Compute their first \(m\) coefficients exactly up to outward rational intervals. Solve the square linear system requiring the mixture weights to sum to one and the coefficients of indices \(1,\ldots,m-1\) to vanish. Interval elimination proves every exact weight is positive and bounds the remaining coefficient below. The exact solution exists even though its weights need not be rational. For any choice of multipliers with \(q_0=1\), at least one of the selected rows attains the mixture score. The reciprocal of the uniform scalar norm is therefore below the corresponding ceiling in the opening table. In particular eight terms can still conceivably certify \(K_G^{\mathbb C}>1.404\), but they cannot give a reciprocal-norm lower bound above Haagerup's proposed value.

The real HJM paper certifies a particular eleven-term real game using a 44-variable one-coordinate criterion. Appendix B combines residual Hermite matrix inequalities with antiperiodic **sign** games of lengths 7 and 9. On complex unit phases a Fourier character \(\sigma_r=\exp(i(2k+1)\pi r/N)\) already attains the largest eigenvalue of any such real symmetric antiperiodic circulant objective. The maximum over signs has a different feasible set. A complex extension needs its own phase inequality and its own residual matrix certificate. Sections 1–3 supply a complex two-term certificate. Section 5 supplies rigorous limitations for longer games. The real paper's general duality theorem is stated for the real constant. [Real HJM paper, Theorem 2.2 and Appendix B](https://arxiv.org/abs/2610.10477)

## 6. Numerical stress tests and the conjecture

The final standalone run passed in **95.645 seconds**, including compilation, 80 independent rational six-by-six covariance checks and both simulations. The largest Monte Carlo prediction error was 0.02453, and the independent phase-ascent score was 0.7116892. The SHA-256 hashes of both Round 1 deliverables matched their pre-run values.

The default verifier draws complex Gaussians independently of the polynomial/kernel derivation. It compares every upper row against its coefficient prediction at three correlations, including two nonreal correlations, with 6,500 samples per row and correlation. It also performs held-out alternating phase ascent on all the modes of the two-term graded \((1,3)\) model. No sample participates in either bound.

`search_r2.py two-term` uses an independent continuous-radius quadrature for the same scalar best-response model. It gives **0.713458464** at fixed \(e=.74\), or reciprocal **1.40162329**. Optimizing the penalty in this response family gives \(e\approx.75637\) and reciprocal **1.40225812**. The rigorous game ceilings above use separate step-function responses.

`search_r2.py games` trains free complex phases against the full visible charge-one Hermite bases in its selected ordinary and graded dimensions. It includes radial spirals, unrestricted Hermitian twists, two simultaneous sine frequencies, asymmetric left/right rules, and random complex initial conditions. Left and right Hermite coefficients of trained phases are evaluated on independent, separately scrambled Sobol samples. It tests ordinary two- and three-coordinate functions as well as coordinates of ordinary degrees \((1,3)\) and \((1,3,5)\). The fixed two-term held-out scores include **0.7134645** and **0.7134665** in those last two spaces. These agree with the separate continuous-radius result at the scale of the sampling error.

`search_r2.py tilts` directly inverts the complex covariance matrices for 500 independent full-Hermitian two-coordinate and 500 three-coordinate trials. It also tests 75 bounded two-frequency pairs and 75 trials with Haagerup's inverse preprocessor in the first coordinate, allowing different left and right phase directions and twists. In this seeded comparison none improved the finite eight-term pool objective. `search_r2.py upper` repeats a local mixture search around the exact witness using 80 Taylor coefficients. The final weights were selected with the verified prefix errors and analytic tail costs included in the objective. The largest numerical gains came from the radius-dependent phase directions in section 4. These finite searches do not optimize the unrestricted adversary.

The eight-term game has a **rigorous** ceiling on the low side of the conjecture. The **all-dimensional constant** has certified endpoints on opposite sides. The expanded sampled eight-term run moved its finite-pool reciprocal from 1.40456469 to 1.40444478. That shift exceeds the distance of the new upper endpoint from the conjecture. Neither the finite degree cutoff nor the sampling search gives a reliable sign for \(K_G^{\mathbb C}-1.404575934663742\ldots\). The available numerical evidence supports working near **1.4046**; the true value and the side of the conjecture remain undetermined.

For Round 3, a lower-bound attempt above the conjecture with these consecutive Gaussian projections must allow at least nine terms. For the two-term branch, the narrow remaining opportunity is a complex residual certificate adapted to \(e\) near .756. On the upper side, the finite nonlinear coefficients now cost substantially more than the enclosed infinite tail. A new phase rule or a more effective cancellation of those coefficients addresses the measured loss directly.
