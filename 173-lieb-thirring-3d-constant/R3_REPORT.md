STATUS: MACROSCOPIC_IMPROVEMENT

# Track 173, Round 3 · The three-dimensional sum of negative eigenvalues

**Result.** For the operator \(-\Delta-V\) with no spin and \(0\le V\in L^{5/2}(\mathbb R^3)\), I obtain
\[
 1\le R_{1,3}\le R_{\rm cert}
   <\boxed{1.13}<(1-213/10000)\,\frac2{\sqrt3}.                             \tag{1}
\]
The bound in (J7) is \(1.1299711713\) rounded to ten decimal places. This is a relative reduction of about \(2.142\%\). The target \(1.10\) and equality \(R_{1,3}=1\) remain out of reach here. This research proof has an exact arithmetic certificate and awaits independent review. There is no priority claim.

**The two stages.** First I get a three-dimensional bound on the integral of the squared projection kernel divided by squared separation. This is the exchange estimate (3) and (14a). The argument also covers Hilbert-space-valued orbitals in the plane and the trace of their squared density. The respective factors are
\[
 R_X=1.141822,\qquad R_\perp=1.14291 .
\]
Then two three-dimensional inequalities account for variation of the square root of the density. A change of variable on the last line and a Fourier inequality for positive matrices give a gain when the density varies. A weighted higher-moment inequality improves it when the density is nearly constant. Combining them eliminates the derivative term exactly. Sections 1–5 and Appendices A–D give a standalone bound of \(1.13184\). Appendix E refines the weights and gives \(1.13124\). Appendix J adds a small number of low momentum states per unit mass to the weighted estimate, controls the resulting cubic penalty without any commutation assumption and proves (1).

**A shorter independent check of a macroscopic improvement.** Section 4.5 gives \(R_{1,3}<1.142\) using only the two line squares (4)–(6), the estimates of Section 4 and the one-variable Fourier certificate in Appendix D. This route skips the singular-value optimization, the angular argument and all refinements in Appendices E–J.

**Two sharp families.** Section 7 proves the classical bound for every depth of the three-dimensional potential \(4\lambda/(1+|x|^2)^2\). Its proof retains the interaction between neighboring spherical harmonics. Appendix H proves the classical bound for every positive constant times a ball indicator, using the exterior energy of each radial eigenfunction. Both results hold for the full negative trace, including arbitrarily many occupied states. Appendix G proves a factor below \(1.095\) for **every radial potential**, with all angular channels. Appendix I proves a factor below \(0.9299\) for the s-wave contribution, however many radial eigenfunctions it contains. The one-state ratio is between \(0.9284185\) and \(0.9299\). The same method proves the sharp radial matrix inequality in the plane and a factor below \(1.077\) for the zero azimuthal mode of every axially symmetric three-dimensional well. For such wells (I6) bounds all nonzero modes together by a classical integral with a centrifugal correction. The full trace has factor at most \(1.099052\) if the squared distance to the axis times \(V\) is at most \(25/21\).

**Two eigenvalues without any symmetry.** Appendix K gives a factor below \(1.096537\) for the two most negative eigenvalues of every potential in the question, counted with multiplicity. It also narrows the possible range of the density gradient in any violation of the \(1.10\) target.

**A condition on the orbitals.** Appendix F gives a separate factor below \(1.098535\) for any number of orbitals if no normalized combination has more than \(102\%\) of the mean mass on each slice perpendicular to one axis. Its proof also gives a two-dimensional one-state upper factor below \(1.077\).

**A finite test for disproof.** Appendix L shows that any strict scalar counterexample must have a witness involving only finitely many rational Fourier coefficients and rational projections, with the classical factor checked by an enclosure of \(\pi\). It also gives a stronger finite matrix problem, proves the sharp factor for coplanar momenta or commuting compressed matrices, and exhibits the failure of monotonicity in the well depth.

**A sharp periodic result.** Appendix M proves the classical bound for all bounded periodic wells of peak \(M\) with no nonconstant Fourier components of length below \(2\sqrt M\). It allows arbitrarily many low modes and gives an explicit strict deficit for every nonconstant well in this class. It includes a finite matrix version for separated momenta.

**The idea.** Average one-dimensional derivative squares over all directions. In one test field I change the *singular values* of the Fourier transform of the Gram matrix. Its cost involves three matrices which are pairwise overlaps of three isometries. This allows signed matrix comparisons by positive semidefinite blocks of sizes 2 and 4. In a second test I average pairs of directions with a weight whose spherical harmonic coefficients are nonnegative in three dimensions. After cycling the three frequencies every obtuse triangle contributes exactly zero. A triangle and its reflection can be treated together by using the spectrum of the sum of two projections. The estimates work for all inputs with no assumption of near equality.

For orientation, [Read and Schulz, Proposition 4 and Section 2](https://arxiv.org/pdf/2609.10478v2) give the one-dimensional local estimate and their higher-dimensional factor \(2/\sqrt3\). The moment-\(3/2\) endpoint is associated with [Laptev and Weidl, Theorem 2.1](https://arxiv.org/pdf/math-ph/9903007). The versions used below are proved in this report.

## 1. Parameters and normalizations

Write \(H_-=\max(-H,0)\) by spectral calculus, with ordinary unnormalized trace. Define \(L_{\gamma,d}^{\rm cl}\) by the integral of \((1-|p|^2)_+^\gamma\) with measure \(dp/(2\pi)^d\), and \(R_{1,d}=L_{1,d}/L_{1,d}^{\rm cl}\) for the best constant in the question. Polar integration gives
\[
 L_{1,1}^{\rm cl}=\frac2{3\pi},\quad L_{1,2}^{\rm cl}=\frac1{8\pi},
 \quad L_{1,3}^{\rm cl}=\frac1{15\pi^2},\quad
 L_{3/2,1}^{\rm cl}=\frac3{16},\quad L_{2,1}^{\rm cl}=\frac8{15\pi}.
\]
For the half-integer integral put \(p=\sin t\) and integrate \(\cos^4 t\). Throughout this report the forward Fourier transform of an integrable function is \(\widehat f(k)=\int e^{-ik\cdot x} f(x)\,dx\). Inversion and the squared Plancherel norm each use \((2\pi)^{-d}\).

All terminating decimals in definitions are exact. The three nonnegative weights of the plane proof are \(W,\theta,c=1-W-\theta\). Set
\[
  \begin{split}
  (W,\theta,g_0,g_1)&=(6361280733,1034986438,3808232537,6958772844)/10^{10},\\
  (A_{00},A_{01},A_{11})&=(2279840342,4165882790,7612561577)/10^{10},
                   \qquad \tau=0.876 .
  \end{split}                                                               \tag{2}
\]
Use the real symmetric matrix \(A=(A_{ij})_{0\le i,j\le1}\) and column \(g=(g_0,g_1)^T\). The block matrix \(\left(\begin{smallmatrix} A&g\\g^T&W\end{smallmatrix}\right)\) is positive definite, as checked by exact Schur complements.

For \(0\le r\le1\) set \(v(r)=(r,f(r))^T\). The function \(f\) is piecewise linear, starting at zero. In order, the other 24 abscissae and ordinates are the following integers divided by \(10^5\).
```
3200 6700 10700 15000 19500 24000 28500 33000
37500 42000 46500 51000 55000 59000 63000 67000
71000 75000 79000 83000 87000 91000 95500 100000

-11 69 256 530 866 1200 1612 2198
2966 3981 5322 7155 9081 11306 13705 16148
18811 21798 24924 28131 31356 34595 38271 41967
```

## 2. Two Fourier estimates

Let \(U\) be a smooth compactly supported map from the line to Hilbert–Schmidt operators \(\mathcal H\to\mathbb C^n\), with \(\mathcal H\) separable. Write \(Q=UU^*\), assume \(\int Q=I_n\), and put \(F(k)=\widehat Q(k)\). Then \(F(-k)=F(k)^*\) and \(\|F(k)\|_{\rm op}\le1\). Indeed, \(z\mapsto U(\cdot)^*z\) is an isometry and \(F(k)\) is its compression of the unitary multiplier \(e^{-ikx}\). Denote its decreasing singular values by \(r_i(k)\). Set
\[
 T=\int\|U'\|_{\rm HS}^2,\quad B=\int_0^\infty k\sum_i r_i(k)^2\,dk,\quad
 H=\int_{s,t>0}{\rm Re}\operatorname{tr}F(s+t)^*F(s)F(t)\,ds\,dt.
\]
Here \(T,B,H\) are line quantities. In dimension \(d=2\) or \(3\), begin with such a family on the full space. Take the coordinate along a unit vector \(e\) as the line variable, including the perpendicular space in the fiber. Bars denote probability averages over the unit sphere of directions. With \(Q(x)=U(x)U(x)^*, F=\widehat Q\) now on the full space, the line Gram matrix is \(\int_{e^\perp}Q(se+y)\,dy\) with transform \(F(ke)\). Write \(T_{\rm all}\) for the full kinetic energy and \(s_d\) for the surface area of the unit sphere in \(\mathbb R^d\), so \(s_2=2\pi,\ s_3=4\pi\). Thus
\[
  \bar T=T_{\rm all}/d,\qquad
  \bar B=\frac1{s_d}\int_{\mathbb R^d}\|F(k)\|_{\rm HS}^2 |k|^{2-d}dk .
\]
I will prove
\[
  \bar T\ge \frac{\bar B}{2R_{\rm dir}},\qquad
 R_{\rm dir}=
 \begin{cases}
 R_\perp & d=2,\\
 R_X & d=3 .
 \end{cases}                                                               \tag{3}
\]
The three-dimensional statement is an exchange estimate. The relation to the kinetic inequality is in Section 4.

### 2.1. The line estimates

First, the local square proved in Appendix A gives
\[
          T\ge\frac{\pi^2}4\int\operatorname{tr} Q^3=\frac38 H .             \tag{4}
\]
For the second equality, Fourier inversion for the three factors gives a double integral with divisor \((2\pi)^2\) over frequencies summing to zero. There are three choices for the negative frequency when the other two are positive. Cyclicity makes their integrals equal. The three opposite regions give conjugates after interchanging \(s,t\).

For a matrix \(X=A\,\mathrm{diag}(r_i)D^*\) in a singular value decomposition and a real function \(f\) with \(f(0)=0\), denote \(A\,\mathrm{diag}(f(r_i))D^*\) by \(f[X]\). This is well-defined even at repeated or zero singular values. For the functions used here the expression equals \(X(f(t)/t)(|X|)\) with the continuous extension at zero, so it is measurable. Take any continuous real scalar function \(h\) on \([0,1]\) with \(h(r)/r\) extending continuously to zero, and put \(G(k)=h[F(k)]\) for \(k>0\). Use the Hermitian field
\[
 M(x)=\frac{1}{2i}\int_0^\infty
      (e^{ikx}G(k)-e^{-ikx}G(k)^*)\,dk .
\]
The Schwartz decay of \(F\) bounds all polynomially weighted norms of \(G\) in \(L^1\). Thus \(M,M'\) are bounded and the following expansions are absolutely integrable. Expanding \(\int\|U'+MU\|_{\rm HS}^2\ge0\) and integrating the cross term by parts gives
\[
 T\ge\int\operatorname{tr} M'Q-\int\operatorname{tr} M^2 Q,\qquad
 \int\operatorname{tr} M'Q
 =\int_0^\infty k\sum_i r_i(k)h(r_i(k))\,dk.                             \tag{5}
\]
There are no inverse-transform factors in the definition of this test field. Abbreviate \(F_s=F(s)\), \(G_z=G(s+t)\) with \(z=s+t\), and similarly for the other matrices. Multiplication and integration in \(x\) give
\[
 \int\operatorname{tr} M^2 Q
 =\frac12\int_{s,t>0}{\rm Re}\operatorname{tr}
 \left[G_z^*G_s F_t+G_z^* F_s G_t-F_z^*G_sG_t\right]\,ds\,dt.              \tag{6}
\]
The two equal-sign exponential products give the minus term. In each mixed product split the two frequencies according to their order and use their positive difference and the smaller frequency as variables. Cyclic rotation and complex conjugation give the first two terms. Their order matters.

### 2.2. Keeping the common origin of three Fourier matrices

Take the square with \(G(k)=h[F(k)]\) for \(h(r)=g^T v(r)/W\), and multiply it by \(W\). We can increase its cost using the positive semidefinite matrix \(A-gg^T/W\). In fact decompose this matrix into a sum of real outer products \(b b^T\). For each add the nonnegative squared-field cost in (6) for the scalar function \(b^T v\). The expression (6) is quadratic in the coefficients of the scalar function. After addition it uses \(A\) in place of \(gg^T/W\). The divergence term is unchanged. Add \(c\) times (4). This subtracts \(3c/4\) times the integrand of \(H\) inside the cost, which has an overall \(1/2\) in (6).

To see the resulting integrand explicitly, let \(s,t>0,\ z=s+t\). The matrices \(F_s,F_t,F_z\) come from three isometries to the same Hilbert space:
\[
    F_s=X^*Y,\qquad F_t=Y^*Z,\qquad F_z=X^*Z .
\]
Indeed \(X,Y,Z\) map \(\alpha\) to \(e^{i\xi x}U(x)^*\alpha\) with \(\xi=z,t,0\), respectively. Use full singular value decompositions, including null columns, as follows:
\[
 F_s=\sum_j r_j u_j w_j^*,\qquad F_t=\sum_k t_k p_k q_k^*,\qquad
 F_z=\sum_i z_i a_i b_i^* .
\]
Here the subscripts on lower-case scalars denote singular values in \([0,1]\). For fixed \(i\) put \(r=z_i\), and write
\[
 \alpha_j=u_j^* a_i,\qquad \beta_k=q_k^* b_i,\qquad R_{jk}=w_j^*p_k .
\]
Then \(\alpha,\beta\) are unit vectors and \(R\) is unitary. If \(a^\perp=(1-YY^*)X a_i,\ b^\perp=(1-YY^*)Z b_i\), orthogonal decomposition gives
\[
 \begin{split}
 r&=\sum_{j,k}\overline{\alpha_j} R_{jk}\beta_k\,r_j t_k
                            +\langle a^\perp,b^\perp\rangle,\\
 |a^\perp|^2&=1-\sum_j|\alpha_j|^2 r_j^2,\qquad
 |b^\perp|^2=1-\sum_k|\beta_k|^2 t_k^2 .
 \end{split}                                                              \tag{7}
\]
Inner products are linear in their second variable. This is the additional constraint used below.

Expanding the three products of (6) in these bases, the cost including the subtraction from (4), **before** its \(1/2\) factor, has integrand \(\sum_i L_i\) with
\[
 L_i=\operatorname{Re}\sum_{j,k}\overline{\alpha_j} R_{jk}\beta_k\,
                  v(r_j)^T K(r) v(t_k),\qquad
 K(r)=\begin{pmatrix}
  (A_{00}-3c/4)r+2A_{01} f(r)& A_{11} f(r)\\
  A_{11} f(r)&-A_{11}r
 \end{pmatrix}.                                                          \tag{8}
\]
Indeed the scalar coefficient with \(x=r_j,\ y=t_k\) is
\[
  y\,v(r)^T A v(x)+x\,v(r)^T A v(y)
                -r\,v(x)^T A v(y)-(3c/4)rxy .
\]
The mixed \(A_{01}\) terms at the two smaller frequencies cancel. The coefficient is signed. The next comparison treats these signs without any commutation hypothesis.

**A sufficient matrix comparison.** Let \(e=(1,0)^T\). For each \(r\in[0,1]\) suppose real symmetric \(2\times2\) matrices \(P,Q_0\) and numbers \(l,h,d,b,\mu\) satisfy
\[
 l,h\ge0,\quad
 \begin{pmatrix}d&\mu\\\mu&b\end{pmatrix}\ge0,\qquad
 \begin{pmatrix}P&K(r)-\mu ee^T\\K(r)-\mu ee^T&Q_0\end{pmatrix}\ge0.        \tag{9}
\]
The index of the frequency band will be suppressed for now. Take nonnegative scalar functions \(B_1,B_2\) such that, for every \(y\in[0,1]\),
\[
  v(y)^T P v(y)-d y^2\le l+B_1(y),\qquad
  v(y)^T Q_0 v(y)-b y^2\le h+B_2(y).
\]
Put \(B_0(r)=l+h+d+b+2\mu r\), which is nonnegative since \(d+b\ge 2|\mu|\). Then
\[
         2\sum_i L_i\le \sum_i [B_0(z_i)+B_1(r_i)+B_2(t_i)] .             \tag{9b}
\]
For a proof replace \(K\) by \(K-\mu ee^T\) in \(L_i\). Twice the modified sum for that \(i\) is at most
\[
    \sum_j|\alpha_j|^2 v(r_j)^T P v(r_j)
         +\sum_k|\beta_k|^2 v(t_k)^T Q_0 v(t_k).
\]
Apply the second block inequality in (9) to the two arrays with entries \(\alpha_j v(r_j)\) and \(-\sum_k R_{jk}\beta_k v(t_k)\), then sum in \(j\) and use unitarity. To undo the replacement, add \(2\mu r-2\mu\operatorname{Re}\langle a^\perp,b^\perp\rangle\) by (7). Its second term is at most \(d|a^\perp|^2+b|b^\perp|^2\) by the first block inequality. The two displayed scalar bounds now give
\[
        2L_i\le B_0(r)+\sum_j|\alpha_j|^2 B_1(r_j)
                          +\sum_k|\beta_k|^2 B_2(t_k).
\]
Both arrays of squared overlaps with \(i\) varying have column sums one. Summation gives (9b). Exchanging the roles of the last two functions is also valid, using \(Q_0,P\) and \(b,d\) in exchanged order, since \(K\) is symmetric. The argument includes repeated and zero singular values.

### 2.3. An angular comparison that keeps only acute triangles

Fix \(d=2\) or \(3\). Take the line field in (5) with \(h(t)=t\) for every direction \(e\), writing the result as \(N_e(e\cdot x)\) on the full space. Write \(Z_e=N_e(e\cdot x)U(x)\), considered as a function of \(e\) with values in the real Hilbert space of square integrable row arrays in \(x\), using the real part of the trace inner product. Then
\[
     \mathbb E_e\|Z_e\|^2=\bar H/2
\]
by (6). The norm here integrates over the whole space, giving the line calculation after integrating out \(e^\perp\). The smooth decay of \(F\) bounds the directional fields uniformly and \(Z_{-e}=-Z_e\). Let \(P_1\) project onto the first spherical harmonics in \(e\), the span of the coordinate functions, separately on all Hilbert coordinates. Since \(\partial_e U\) already belongs to that subspace, expanding the averaged square with test \(\tau P_1 Z\) and using (5) gives
\[
         \bar T\ge \tau\bar B-\tau^2\|P_1 Z\|^2 .                           \tag{9e}
\]

Put \(\widetilde\phi=\phi\) for \(0<\phi<\pi/2\), and \(\widetilde\phi=\phi-\pi\) for \(\pi/2<\phi<\pi\). Use 
\[
    g_2(\phi)=\frac{\widetilde\phi}{\sin\phi},\qquad
    g_3(\phi)=\frac{2\widetilde\phi}{\pi\sin^2\phi}.
\]
Null sets of angles can be given value zero. Let \(G_d\) be integration against \(g_d(\angle(e,e'))\) in the second direction with probability measure. Both are bounded self-adjoint operators by the absolute integral bound, uniform in the first direction, and Cauchy–Schwarz. The following comparisons are in quadratic form sense. Write \(L=\log 2\).
\[
      G_3\ge L P_1,\qquad G_2+(1-L)I\ge P_1 .                              \tag{9f}
\]

**Angular eigenvalues.** In dimension two the ordinary Fourier modes diagonalize the operator by translation invariance in angle. All even eigenvalues are zero, and the eigenvalue at odd frequency \(m>0\) is
\((2/\pi)\int_0^{\pi/2}\phi\,\cos(m\phi)/\sin\phi\,d\phi\).
At frequency 1 this is \(L\), by integration by parts and
\(\int_0^{\pi/2}\log(\sin t)\,dt=-(\pi/2)\log 2\). The latter follows by adding the reflected integral and using the double-angle formula, with integrable logarithmic endpoint singularities. The change from \(m=2j-1\) to \(m=2j+1\) is \((-1)^j/j\), by the cosine difference formula and integration of \(\phi\sin(2j\phi)\). Thus no eigenvalue is below \(L-1\).

In dimension three use the orthogonal decomposition into the spherical harmonics of degrees \(m=0,1,\ldots\). We recall why the angular multiplier is the integral against the Legendre polynomial \(P_m\) with \(P_m(1)=1\), writing \(P_m(t)\) with an argument to distinguish it from a projection. The harmonics are restrictions of homogeneous harmonic polynomials and have spherical Laplacian eigenvalues \(-m(m+1)\), by the polar Laplacian. They span a dense subspace since homogeneous polynomials are sums of harmonics times even radial powers, as in Section 7, and polynomials on the sphere are uniformly dense in the continuous functions. At fixed pole \(e\), averaging a degree-\(m\) harmonic over rotations about \(e\) gives a polynomial in \(t=e\cdot e'\) with that eigenvalue and value equal to the original harmonic at \(e\) when \(t=1\). The equation \(((1-t^2)P_m')'+m(m+1)P_m=0\) determines the polynomial up to scale by the coefficient recurrence. This proves the claimed multiplier rule since \(t\) has measure \(dt/2\). For the polynomial identities used next take the coefficients of \(w^m\) in
\[
        (1-2tw+w^2)^{-1/2}=\sum_{m\ge0}P_m(t)w^m .
\]
Differentiation verifies the equation and normalization, and gives
\((P_{m+1}-P_{m-1})=-(2m+1)(1-t^2)P_m'/(m(m+1))\) for \(m\ge1\). All coefficient calculations can be made near \(w=0\).

Even angular eigenvalues vanish by parity. For odd \(m\) the eigenvalue is
\[
    b_m=\frac2\pi\int_0^1\frac{\arccos t}{1-t^2}P_m(t)\,dt .
\]
Again \(b_1=L\). Put \(c_j=\binom{2j}{j}/4^j\). We have \(P_{2j}(0)=(-1)^j c_j\) and \((2/\pi)\int_0^{\pi/2}P_{2j}(\cos t)\,dt=c_j^2\). For the latter, average the generating function over the whole circle by factoring it as \((1-we^{it})^{-1/2}(1-we^{-it})^{-1/2}\), and use parity. The difference identity above followed by integration by parts gives
\[
 b_{2j+1}-b_{2j-1}
    =\left(\frac1{2j}+\frac1{2j+1}\right)c_j\big((-1)^j-c_j\big),\quad j\ge1 .
\]
The local minima occur at \(b_3,b_7,\ldots\). They decrease to zero. For the decrease compare the positive increment at an even \(j\ge2\) with the absolute value of the next. With \(x=2j,\ N=x(x+1)^2(2x+5),\ D=(x+2)^2(x+3)(2x+1)\), their prefactors before \((-1)^j-c_j\) have next-to-current ratio \(N/D\), and \(c_{j+1}/c_j=(x+1)/(x+2)\). It suffices that
\[
 c_j\ge\frac{D-N}{D+N(x+1)/(x+2)} .
\]
The fraction is below \(3/(4j)\), since \(3[(x+2)D+(x+1)N]-2x(x+2)(D-N)\) is positive by expansion in \(j\). And \(c_2=3/8,\ c_j\ge1/(2\sqrt j)\) for \(j\ge1\) by induction using \((2j+1)^2\ge4j(j+1)\), sufficient for \(j\ge3\). To see the limit, truncate the integrable angular kernel to bounded kernels. The resulting square integrable kernels have eigenvalues tending to zero by Bessel's inequality, and converge in operator norm by the uniform absolute integral bound. Hence \(b_m\to0\), which proves the positivity of all the odd eigenvalues. These scalar calculations give (9f) also for Hilbert-space-valued functions by orthogonal expansion.

**Triangle integral.** Expanding the fields gives
\[
 \langle Z,G_d Z\rangle
 =\frac{1}{s_d^2}\iint
   \frac{g_d(\phi)}{|k|^{d-1}|l|^{d-1}}
          {\rm Re}\operatorname{tr} F(k)^* F(l) F(k-l)\,dk\,dl .
\]
Indeed the two signs of each line field pair with oddness of the angular kernel to give four identical terms that cancel the factor \(1/4\). The original integrals are absolutely convergent by radial decay and angular integrability. Average cyclically over the three vectors \(-k,l,k-l\), which sum to zero. This change preserves the measure and the ordered trace. The three angles in the kernels are the interior angles of the triangle. With \(\mathcal A=|k||l|\sin\phi\), the three denominators after including the sine factors in \(g_d\) are all \(\mathcal A^{d-1}\). The sum of the three numerators \(\widetilde\phi\) is \(\pi\) for an acute triangle and zero for an obtuse triangle. Right and degenerate triangles are null. Thus
\[
 2\langle Z,G_d Z\rangle =
       h_d\iint_{\rm acute}
      \frac{{\rm Re}\operatorname{tr} F(k)^* F(l) F(k-l)}{\mathcal A^{d-1}}
                      \,dk\,dl,\qquad
      h_2=\frac1{6\pi},\quad h_3=\frac1{12\pi^2}.                          \tag{9g}
\]

For three square matrices one has
\[
 |\operatorname{tr} X^* Y Z|\le\sum_i s_i(X)s_i(Y)s_i(Z)                    \tag{9c}
\]
with each list in decreasing order. To see it, decompose each by singular values into a positive integral of partial isometries obtained by keeping singular directions above level \(t\), with coefficients one on those directions. A product at fixed levels has operator norm at most one and rank at most the smallest of the three ranks. In an orthonormal basis adapted to its range its absolute trace is at most that rank. Integrating the minimum of the ranks, written as a sum of simultaneous rank thresholds, proves (9c).

### 2.4. Using the reflected triangle

We will bound (9g) using a fourth frequency. Put
\[
 a=93/200,\qquad c_a(x)=\min(x,a),\qquad f_a(x)=(x-a)_+(1+x).
\]
Let \(\Omega\) be the acute triangles in \(|l|,|k-l|\le |k|\). Define
\[
 {\cal J}_4(r)=3 h_d \iint_{\Omega}
  \frac1{\mathcal A^{d-1}}\left[
    c_a(r(k)) r(l)r(k-l)+\frac{f_a(r(k))}{4}\big(1+r(2l-k)\big)
                                      \right]\,dk\,dl .
\]
Then
\[
              2\langle Z,G_d Z\rangle\le\sum_i {\cal J}_4(r_i).             \tag{9d}
\]
To see this, return to the cyclically averaged cost (9g). By cyclicity we can integrate on \(\Omega\) with coefficient three times as large, since ties for the longest side have measure zero. Average the ordered product \(F(l)F(k-l)\) with \(F(k-l)F(l)\) by changing \(l\) to \(k-l\). Split the singular values of \(F(k)\) into \(c_a(r)\) and \((r-a)_+\). For the first part (9c) gives the first term of \(\mathcal J_4\).

For the second, let \(V_p\) denote the isometry \(\alpha\mapsto e^{ip\cdot x}U(x)^*\alpha\). Take
\(X=V_k,\ Y=V_0,\ C=V_{k-l},\ D=V_l\).
Write \(P_C=CC^*,P_D=DD^*\). We have \(X^*Y=F(k)\) and \(X^*P_C Y,\ X^*P_D Y\) are the two ordered products. Choose orthonormal columns \(x_i,y_i\) of \(X,Y\) in the left and right singular bases of \(F(k)\). Then
\(\langle x_i,y_j\rangle=r_i(k)\delta_{ij}\).
With \(r_i=r_i(k)\), put
\[
 H=\frac12\sum_i(r_i-a)_+(x_i y_i^*+y_i x_i^*).
\]
The term to bound is \(\operatorname{Tr}H(P_C+P_D)/2\). The orthogonal pairs of spans \(\mathrm{span}\{x_i,y_i\}\) show that the positive part of \(H\) has eigenvalues \(f_a(r_i)/2\), padded with zeros, by using \(x_i+y_i\) and \(x_i-y_i\). When \(r_i=1\) the difference vector vanishes and the omitted eigenvalue is zero. In the same way the largest \(n\) eigenvalues of \(P_C+P_D\) are \(1+r_i(2l-k)\), by singular bases of \(C^*D=F(k-2l)\). Dropping the negative part of \(H\) increases the trace. The trace of the product of two positive finite-rank operators is at most the sum of products of their decreasing eigenvalues, by the level decomposition argument of (9c) with two factors. This proves (9d). All four projections are on the same Hilbert space, with no assumed commutation.

## 3. Converting the comparisons into the plane bound

### 3.1. Integrating the line cost

Partition \([0,1/2]\) at the following numbers divided by \(1000\):
\[
                0,10,30,55,85,120,155,190,230,270,310,350,390,430,465,500 .
\]
Use one construction (9) for each consecutive interval \([p,q]\), called a band. At \(s,t>0\) use the band containing \(\min(s,t)/(s+t)\). For \(s\le t\) use (9b) as stated, and for \(s>t\) use the exchanged bound, so \(B_1\) always goes to the smaller frequency. Common endpoints can be assigned either way. All bands have \(B_j(y)=O(y^2)\) at zero, and in the first band \(B_1=0\) identically.

Write
\[
  \omega_0=2(q-p),\quad \omega_1=\frac{2(q-p)}{pq}\ (p>0),\quad
  \omega_2=\frac{2(q-p)}{(1-p)(1-q)} .
\]
For \(p=0\) set \(\omega_1=0\) because its entire term vanishes. Define
\[
     Z(y)=\sum_{\rm bands}\sum_{j=0}^2\omega_j B_j(y),
\]
with each \(B_j\) taken from that band. Indeed, set \(k=s+t,\ x=\min(s,t)/k\). The area element in the two half-regions is \(k\,dk\,dx\) each. Integrating \(B_0\) gives \(\omega_0\). Changing from \(k\) to \(x k\) in the \(B_1\) term gives the integral of \(2/x^2\) on the band, which is \(\omega_1\) for \(p>0\). For \(B_2\) use the integral of \(2/(1-x)^2\). Consequently the cost from (6) is bounded after combination with (4) by \(\int_0^\infty k\sum_i Z(r_i(k))\,dk/4\). One half comes from (6) and the other from (9b). The individual integrands \(L_i\) need not be positive.

Write \(d\mu_d(k)=|k|^{2-d}dk/s_d\). For the three-dimensional proof add \(\theta\) times (9e) to this line estimate averaged over directions. Use (9f) and (9d), with \(L_0=0.69314718<\log 2\). Put
\[
                 \Delta(y)=y g^T v(y)+\theta\tau y^2-\frac14 Z(y).
\]
Here \(Z(y)\) denotes the scalar sum over the bands. Since \(W+c+\theta=1\), we have
\[
   \bar T\ge \sum_i\left[
        \int_{\mathbb R^3}\Delta(r_i(k))\,d\mu_3(k)
                       -\frac{\theta\tau^2}{2L_0}\mathcal J_4(r_i)\right].       \tag{10}
\]
In dimension two add \(\theta/L_0\) times (9e) instead. From (9f),
\(\|P_1 Z\|^2\le\langle Z,G_2Z\rangle+(1-L_0)\bar H/2\).
Pay for the last term by (4), namely \(\bar H\le 8\bar T/3\). With \(\alpha=1/L_0-1\), the left side in (10) is then replaced by
\([1+\alpha\theta(1+4\tau^2/3)]\bar T\), and the right side uses dimension two and has an additional \(+\alpha\theta\tau\bar B\).

### 3.2. The finite matrices in the line estimate

In Appendix B there is one block of 24 rows for each band in increasing order. The rows correspond to the 24 positive abscissae of \(f\), again in increasing order. Their entries, in units of \(10^{-10}\), are
\[
          l,\ h,\ d,\ b,\ \mu,\ P_{11},P_{12},P_{22},
                                   (Q_0)_{11},(Q_0)_{12},(Q_0)_{22}.
\]
Thus the full data for (9) are exact. At the positive knots the verifier uses positive Schur pivots for the \(4\)-by-\(4\) block and for the \(2\)-by-\(2\) block whenever it is nonzero. The Schur test follows by completing a square in the first coordinate, leaving the remaining block minus the outer product of the first column below the pivot divided by the pivot. Iterate. In the first row of each band \(h=d=b=\mu=0\). All \(l,h\) are nonnegative.

Between consecutive **positive** knots, interpolate all entries linearly. This preserves (9) since \(K\) is affine on these intervals. On \(0\le r\le r_1=0.032\), put \(t=r/r_1\). Take the first row with \(P,l\) multiplied by \(t^2\), leaving \(Q_0\) unchanged. This works by conjugation of the \(4\)-by-\(4\) block by \(\operatorname{diag}(t,t,1,1)\), since \(K(r)=t K(r_1)\). This special interval is needed for the cost at zero.

For every band put \(B_0(r)=l+h+d+b+2\mu r\) from these interpolated entries, and set
\[
 \begin{split}
 B_1(y)&=\max\{0,\ \max_i[v(y)^T P_i v(y)-d_i y^2-l_i]\},\\
 B_2(y)&=\max\{0,\ \max_i[v(y)^T (Q_0)_i v(y)-b_i y^2-h_i]\},
 \end{split}                                                              \tag{11}
\]
where the maxima use the positive knots only. These choices satisfy the scalar bounds of Section 2.2 at all \(r\), by linear interpolation at positive knots and the indicated scaling at zero. They are nonnegative, with \(B_j(y)/y^2\) nondecreasing on \((0,r_1]\), because \(v\) is linear through zero there and \(l_i,h_i\ge0\). In particular all costs are \(O(y^2)\). The verification that \(B_1=0\) in the first band appears in Section 3.4.

### 3.3. Allocating the angular integral

For any even nonnegative \(r\le1\) on \(\mathbb R^d\), \(d=2,3\), with finite squared integral in \(d\mu_d\) we will use **the same** scalar bound
\[
          \mathcal J_4(r)/L_0\le\int D(r(k))\,d\mu_d(k).                       \tag{12}
\]
To define \(D\), put \(\epsilon=10^{-5}\), \(\lambda=43/40\). The nonincreasing list \(U_0=1,\ldots,U_n=\epsilon\) is in Appendix C, independent of the number of orbitals. Use length \(d(z)=\lambda^i\) on levels \(U_{i+1}<z\le U_i\). Write \(m_i=U_i-U_{i+1}\) and similarly \(c_i=c_a(U_i)-c_a(U_{i+1}), f_i=f_a(U_i)-f_a(U_{i+1})\) for \(0\le i<n\). Put \(p=|l|/|k|\), \(q=|k-l|/|k|=\sqrt{1+p^2-2p\cos\phi}\). Introduce the following integral on the intersection of two disks with centers one unit apart, restricted to acute triangles,
\[
 \mathcal W(A,B)=\int_{p\le A,\ q\le B} d\omega,\qquad
 d\omega=2\,\mathbf1_{\rm acute}\frac{dp\,d\phi}{\sin\phi},
                   \qquad 0<p,\ 0<\phi<\pi .                              \tag{12a}
\]
In the upper half-plane this is twice planar area divided by height, restricted to acute triangles. Thus \(\mathcal W\) is symmetric. This weight occurs because in polar coordinates relative to \(k\)
\[
 \mathcal A=|k|^2 p\sin\phi,\qquad
 dl=s_{d-1}|k|^d p^{d-1}(\sin\phi)^{d-2}\,dp\,d\phi\,d\eta ,
\]
where \(s_1=2\) and \(\eta\) is probability on the perpendicular unit sphere, including two equally likely signs for \(d=2\). In both dimensions \(3h_d s_d s_{d-1}=2\). Thus \(3h_d \mathbf1_{\rm acute}\mathcal A^{1-d}\,dk\,dl=d\mu_d(k)\,d\omega\,d\eta\).

Write \(\mathcal W_0,\mathcal W_1\) for the integral restricted respectively to \(1\ge\max(p,q)\) and \(p\ge\max(1,q)\). Put \(v=|2l-k|/|k|=\sqrt{2p^2+2q^2-1}\), and define
\[
 {\cal P}(A)=\int_{p,q\le1,\ v\le A} d\omega,\qquad
 {\cal R}(A)=\int_{p,q\le1,\ v>A} v^{-2}\,d\omega .
\]
The following coefficients are used on level interval \(i\), with sums over \(0,\ldots,n-1\).
\[
 \begin{split}
 b_i&=\sum_{j,h}m_jm_h \mathcal W_0(\lambda^{j-i},\lambda^{h-i}),\\
 g_i&=2\sum_{j,h}c_jm_h\mathcal W_1(\lambda^{j-i},\lambda^{h-i})
                         +\tfrac14\sum_j f_j\mathcal R(\lambda^{i-j}),\\
 e_i&=\tfrac14\left[(1+\epsilon)\mathcal W(1,1)
                         +\sum_j m_j\mathcal P(\lambda^{j-i})\right].
 \end{split}
\]
Use \(i=i(z)\) according to \(d(z)\), and set
\[
 L_0 D(y)=8\epsilon y^2+\int_\epsilon^{\max(\epsilon,y)}
           \left[b_i\,dc_a(z)+g_i\,dz+e_i\,df_a(z)\right] .                \tag{12b}
\]
These are ordinary integrals with the derivatives of the continuous functions. Within each of \([0,a]\) and \([a,1]\), \(D\) is convex. Indeed every coefficient is nonnegative and increases weakly as \(z\) increases, since \(i\) decreases, the disk restrictions grow and \(\mathcal R\) is nonincreasing. The factor \(c_a'\) is constant on each of the two interiors and \(f_a'\) is nondecreasing. We do not use convexity across \(a\).

**Term with three factors.** Equivalently, integrate on all acute triangles with the original factor in (9g) and cap just the factor belonging to the longest side. First discard levels below \(\epsilon\) in each factor. Each term in the telescoped difference costs at most \(\epsilon\) times the product of the other two uncapped factors. The three resulting integrals agree by cyclic symmetry and evenness. With the normalization in (12a) the total is thus at most
\(\epsilon\int r(k)r(l)\,d\mu_d(k)d\omega d\eta\).
By symmetry in \(k,l\) and
\[
  2r(k)r(l)\le r(k)^2/p+p\,r(l)^2
\]
this is at most \(\epsilon\int r^2 d\mu_d\int d\omega/p\). At fixed \(p\) the acute condition is \(0<\cos\phi<\min(p,1/p)\). Consequently
\[
 \int d\omega/p
 =4\int_0^1\frac{\operatorname{arctanh} p}{p}\,dp
 =4\sum_{j=0}^\infty(2j+1)^{-2}\le6 .
\]
The series is nonnegative, and its tail from \(j=1\) is bounded by the integral of \((2x+1)^{-2}\) on \(x>0\). We allow \(8\epsilon\) in (12b).

For the remaining product use \((r(w)-\epsilon)_+=\int_\epsilon^1\mathbf1_{\{r(w)>z\}}dz\), with \(dc_a(z)\) in place of \(dz\) for the longest side. Assign the product of indicators to the factor for which vector length divided by its level length \(d\) is **largest**. This may differ from the longest side. Bound the product from above by the chosen indicator. Ties are null, since for fixed levels equality of two such ratios describes the zero set of a nonzero polynomial in \(k,l\). The three choices give equal integrals by cyclic symmetry and evenness of \(r\). When the chosen vector is \(k\) at level \(z\) in interval \(i\), the two other levels in intervals \(j,h\) constrain \(p\le \lambda^{j-i}, q\le \lambda^{h-i}\). If \(k\) is also the longest this gives the term \(b_i\,dc_a(z)\). When \(l\) or \(k-l\) is longest the two contributions agree by reflection through the midpoint of the two centers. These give the first part of \(g_i\,dz\).

**Term from the reflected triangle.** Now \(p,q\le1\). Bound \(1+r(2l-k)\) by \(1+\epsilon+(r(2l-k)-\epsilon)_+\). The constant part contributes the first term of \(e_i\,df_a(z)\). In the remaining product use the same level assignment with two factors, taking \(df_a\) as level measure on \(k\). If the chosen vector is \(k\) at level \(i\) and the other level index is \(j\), the restriction is \(v\le\lambda^{j-i}\), giving \(\mathcal P\). If the chosen vector is \(2l-k\) at level \(i\) and the level on \(k\) has index \(j\), then \(v>\lambda^{i-j}\). At fixed relative \(p,\phi\), averaging over the direction of \(k\) and over \(\eta\) makes \(2l-k\) uniform on the sphere of radius \(v|k|\), by rotation invariance. The radial part of \(d\mu_d\) is \(|k|\,d|k|\), so changing radii gives the factor \(v^{-2}\) in \(\mathcal R\). All level integrations are nonnegative. This proves (12), and the right side is finite since the coefficients are finite and \(D(y)=8\epsilon y^2/L_0\) up to \(\epsilon\).

### 3.4. The finite comparison

The scalar assertion sufficient for (3), by (10) and (12), is
\[
  \Delta(y)-\tfrac12\theta\tau^2 D(y)\ \ge\ \frac{y^2}{2R_X},
                              \qquad 0\le y\le1.                           \tag{13}
\]
On \(0<y\le r_1\) we use an upper bound for the maximum of \(L_0 D(y)/y^2\). For the piecewise affine part \(a y+b\) of (12b) this ratio, less \(8\epsilon\), has derivative \(-(ay+2b)/y^3\). Check endpoints and any interior root on each level interval cut off at \(r_1\), using the upper slopes from Appendix C to build this continuous piecewise affine majorant. Below \(\epsilon\) only the quadratic term occurs. By the monotonicity of \(B_j(y)/y^2\) there and linearity of \(v(y)\), it suffices to check (13) on \([r_1,1]\), using the larger angular bound at \(r_1\).

Subdivide each interval between consecutive positive knots into 32 equal closed panels. On each, with endpoints \(x,y\), use the three Bernstein coefficients of degree two. In particular for two affine functions \(a,b\) their product has coefficients
\[
     a(x)b(x),\quad (a(x)b(y)+a(y)b(x))/2,\quad a(y)b(y).
\]
The three weights are \((1-t)^2,2t(1-t),t^2\) in the affine parameter \(0\le t\le1\), all nonnegative and summing to one. Thus coefficientwise upper bounds for every polynomial in a finite maximum also bound the maximum. Use the maximum of the corresponding coefficients and zero for each of (11). For instance the middle coefficient for the first expression at knot \(i\) is \(v(x)^T P_i v(y)-d_i x y-l_i\). All coefficients for this maximum in the first band are zero, proving the needed vanishing above \(r_1\) and thus also below it. The coefficients of \(B_0\) are exact since its definition on this panel is a sum of affine functions and one product of affine functions. Appendix C bounds \(D\) at each endpoint, keeping the larger value at \(r_1\). Since \(a=0.465\) is a knot, the chord of the upper bounds suffices by convexity on the relevant side of \(a\). Its middle coefficient is the mean of the endpoint bounds.

This gives three lower coefficients for the left side in (13). Divide them by \(x^2,xy,y^2\), respectively. With shared endpoints counted once, `verify_r3.py` verifies all \(2\cdot23\cdot32+1=1473\) such lower bounds by rational operations. Their minimum is in
\[
 [0.437896889209830,0.437896889209831]
\]
at the middle coefficient between points 140 and 141, numbering from zero across the 737 grid points. The reciprocal of twice that minimum is in \([1.141821310725070,1.141821310725071]\), below \(R_X=1.141822\). This proves (13) everywhere, including zero where both sides vanish. Inserting it in (10) proves (3) in three dimensions. In dimension two the comparison immediately after (10) gives the sufficient ratio
\[
  R_X\frac{1+\alpha\theta(1+4\tau^2/3)}
             {1+2\alpha\theta\tau R_X}<1.14291=R_\perp.                   \tag{13a}
\]
This completes (3).

## 4. Two dimensions and the last line

Let \(u_1,\dots,u_n\) be smooth compactly supported orthonormal orbitals on \(\mathbb R^2\) with values in a separable Hilbert space. As above let \(U(x)\) have rows \(u_i(x)^*\), \(Q=UU^*\), \(S=U^*U\). Thus the nonzero eigenvalues of \(Q\) and \(S\) coincide. For any unit vector \(e\), consider the orbitals as functions of \(t=x\cdot e\) with the remaining line included in the Hilbert space. Their row Gram matrix is \(\int_{e^\perp}Q(te+y)\,dy\) with Fourier transform \(\widehat Q(ke)\). The directional energy contributes to the averaged estimate (3). The mean directional energy is half the total \(T_{xy}\), while \(\langle B_e\rangle=2\pi\int\operatorname{tr}Q^2\) by polar coordinates and Plancherel. Consequently
\[
      T_{xy}\ \ge\ \frac{2\pi}{R_\perp}\int\operatorname{tr} S^2 .       \tag{14}
\]
For scalar orbitals this gives the spectral constant \(R_\perp/(8\pi)\) by completing the square against the potential.

We record the other scalar line inequality needed in dimension three. For smooth compactly supported orthonormal functions \(\phi_i\) on the real line, and arbitrary nonnegative numbers \(w_i\), take \(U\) with rows \(\sqrt{w_i}\,\overline{\phi_i}\), \(Q=UU^*\), \(D=\int Q=\mathrm{diag}(w_i)\), \(\rho=U^*U\). Put \(G=D-2\int_{-\infty}^x Q\). Expanding \(\int\|U'-GU\|^2\ge0\), integrating the cross term \(-\operatorname{tr} GQ'\), and using \((\operatorname{tr}G^3)'=-6\operatorname{tr}G^2Q\) gives
\[
             \sum w_i\|\phi_i'\|^2+\frac13\sum w_i^3\ge 2\int \rho^2 .        \tag{15}
\]
Only cyclicity *under the trace* is used. If \(b_i=\int V|\phi_i|^2-\|\phi_i'\|^2\), apply this with \(w_i=(b_i-t)_+^{1/2}\). Then
\[
 \sum (b_i-t)_+^{3/2}
 =\tfrac32\sum w_i(b_i-t)-\tfrac12\sum w_i^3
 \le\int [\tfrac32 (V-t)_+\rho-3\rho^2]\le \tfrac3{16}\int (V-t)_+^2 .
\]
Integrating in \(dt/\sqrt t\) on \(t>0\) uses \(\int_0^1(1-t)^{3/2}dt/\sqrt t=3\pi/8\) and \(\int_0^1(1-t)^2dt/\sqrt t=16/15\), by the cosine substitution and elementary integration. It yields
\[
                    \sum (b_i)_+^2\le\frac8{15\pi}\int V_+^{5/2}.          \tag{16}
\]

Now take scalar smooth compactly supported orbitals in three dimensions and a nonnegative smooth compactly supported \(V\). Apply (14) with fiber \(L^2(\mathbb R_z)\). At fixed \(x,y\) diagonalize \(S=\sum_i |u_i(x,y,\cdot)\rangle\langle u_i(x,y,\cdot)|\) on its finite-dimensional range. Its positive eigenvalues \(\sigma_i\) have orthonormal eigenvectors \(\phi_i\) in the span of the slices. They are smooth and compactly supported in \(z\). For every sesquilinear form on this span, summing its diagonal over the slices agrees with summing it over \(\phi_i\) with weights \(\sigma_i\), by matrix multiplication. This applies to the \(z\) kinetic energy and the potential. Hence the remaining expression after (14) at \(x,y\) is bounded by
\[
 \sum_i(\sigma_i b_i-2\pi\sigma_i^2/R_\perp)
 \le \frac{R_\perp}{8\pi}\sum_i (b_i)_+^2
 \le\frac{R_\perp}{15\pi^2}\int V(x,y,z)^{5/2}\,dz .
\]
No differentiation in a coordinate used to label this diagonalization takes place. The outer integrands before diagonalization and after the bound are measurable. No measurable choice of eigenvectors or line spectrum is needed. Integrating gives a first three-dimensional estimate with the plane factor. The following steps improve it.

**The three-dimensional average.** For a scalar family in three dimensions and a unit vector \(e\), let \(S_e(w)\) be the sum of the outer products of the orbitals restricted to the line \(w+\mathbb R e\), acting on \(L^2(\mathbb R)\), and let \(C_e=\int_{e^\perp}\operatorname{Tr} S_e(w)^2dw\). With the remaining coordinate as fiber, the polar calculation at (14) gives \(2\pi C_e\) as the average of \(B\) for directions in \(e^\perp\). Averaging also over \(e\) gives \(\bar B\) by rotation invariance. Thus (3) yields the stronger averaged statement
\[
         2\bar T\ge \frac{2\pi}{R_X}\mathbb E_e C_e,\qquad
                  T_{\rm all}=3\bar T .                                  \tag{14a}
\]
In particular the proof of the ordinary three-dimensional bound just given also works at \(R_X\) by averaging the integrated last-line comparisons with this coefficient. All integrands before diagonalization are continuous in local orthonormal frames or directly expressed by integrals of the compactly supported family.

### 4.1. A matrix Nash inequality on the last line

A further improvement in dimension three comes from keeping track of
\[
             I=\int_{\mathbb R^3}\rho^{5/3},\qquad
             W_0=\int_{\mathbb R^3}|\nabla\sqrt\rho|^2
\]
for the density \(\rho\) of the original finite smooth family. The goal is to prove two bounds on \(T\), one with a positive coefficient of \(W_0\) and one with a negative coefficient, then eliminate \(W_0\). The derivative of the norm of the vector of orbitals gives \(W_0\le T\). At zeros use the almost everywhere derivative of this Lipschitz norm, zero almost everywhere on its zero set. Equivalently one can approximate by the norms with a small additional constant component.

Put \(\kappa=3.37248\). For any positive semidefinite matrix-valued function \(B\) on the real line with entries in \(H^1\cap L^1\) and any \(b>0\), we have
\[
 \int\operatorname{tr}(B')^2 + b\,\operatorname{tr}\left(\int B\right)^2
                  \ \ge\ \kappa\, b^{2/3}\int \operatorname{tr} B^2.         \tag{16a}
\]
To prove it, first take \(b=1\). The scalar autocorrelation
\(C(r)=\int\operatorname{tr} B(y)B(y+r)\,dy\) is continuous and nonnegative. Continuity follows from continuity of translations in \(L^2\), and the trace of the product is the squared Hilbert–Schmidt norm of \(B(y)^{1/2}B(y+r)^{1/2}\). Also \(\int C=\operatorname{tr}(\int B)^2\) by absolute integrability of the products of entries.

Use the finite even signed measure
\[
 d\mu=\mathbf1_{[-26,26]}\,dr-
       \sum_{(n,w)\in\mathcal A}\frac{w}{2\cdot10^9}
                    (\delta_{n/16}+\delta_{-n/16}),
\]
with 31 pairs in Appendix D. The key scalar estimate is
\[
 m(\xi):=\xi^2+\widehat\mu(\xi)
      =\xi^2+2\frac{\sin(26\xi)}{\xi}
           -\sum_{(n,w)\in\mathcal A}\frac{w}{10^9}\cos(n\xi/16)
              \ \ge\ \kappa\qquad(\xi\in\mathbb R).                         \tag{16b}
\]
The continuous value is used at zero. Appendix D proves this by rational bounds over the whole frequency axis. Since \(C\ge0\), \(\int C\,dr\ge\int C\,d\mu\). By Plancherel, with \(B(y)\) Hermitian, \(C(r)=\int e^{i\xi r}\|\widehat B(\xi)\|_{\rm HS}^2\,d\xi/(2\pi)\). The squared transform is integrable and the signed measure has finite variation. Thus the left side in (16a) at \(b=1\) is at least \(\int m(\xi)\|\widehat B(\xi)\|_{\rm HS}^2\,d\xi/(2\pi)\), as needed. For general \(b\), apply the result to \(B(cy)\), \(c=b^{-1/3}\), and divide by \(c\).

### 4.2. Changing the line coordinate

Take any smooth compactly supported vector \(u(z)\in\mathbb C^n\) on a line, with no normalization, and let \(\rho=u^*u\), \(Q=u u^*\). For \(\delta>0\) define the increasing coordinate and the positive matrix
\[
 y(z)=\int_0^z(\rho(s)+\delta)^{1/3}\,ds,\qquad
 B(y(z))=(\rho(z)+\delta)^{-1/3}Q(z).
\]
The map is a smooth bijection of \(\mathbb R\) with smooth inverse. In particular \(\int B\,dy=\int Q\,dz\), while \(\int\operatorname{tr} B^2\,dy\to\int\rho^{5/3}\,dz\). For \(\rho>0\) put \(v=u/\sqrt\rho\). The derivative of \(vv^*\) is orthogonal in the matrix inner product to \(vv^*\), with squared norm \(2(|v'|^2-|v^*v'|^2)\). The integrand of \(\int\operatorname{tr}(\partial_y B)^2\,dy\) after returning to \(dz\) is
\[
 \frac{(\rho')^2}{\rho+\delta}
       \left(1-\frac{\rho}{3(\rho+\delta)}\right)^2+
 \frac{2\rho^2}{\rho+\delta}\left(|v'|^2-|v^* v'|^2\right).
\]
It is zero at zeros of \(u\) by direct differentiation. The first term is at most \(4|u'|^2\), and the second at most \(2|u'|^2\), using \(|u'|^2=|(\sqrt\rho)'|^2+\rho |v'|^2\). The limiting integral is at most
\[
                   2\int |u'|^2-\frac29\int |(\sqrt\rho)'|^2.
\]
Indeed the limiting coefficient of \(|(\sqrt\rho)'|^2\) in the first term is \(16/9\). Dominated convergence now gives from (16a)
\[
 \int |u'|^2+\frac b2\operatorname{tr}\left(\int Q\right)^2
      \ge \frac{\kappa b^{2/3}}2\int\rho^{5/3}
                            +\frac19\int |(\sqrt\rho)'|^2 .                 \tag{16c}
\]

Apply this on each last line to the vector of scalar three-dimensional orbitals, using conjugates as in the row convention of (14). Its integrated Gram matrix has the same nonzero eigenvalues as the line density \(S_e\) in (14a). Integrate in the perpendicular plane and average over \(e\). At \(b=4\pi/R_X\) the quadratic trace term is paid by (14a). The averaged line component of the gradient of \(\sqrt\rho\) is \(W_0/3\), by the second moments of the sphere. With \(T=T_{\rm all}\) and \(K_{\rm cl}=\frac35(6\pi^2)^{2/3}\), this gives
\[
       T\ge K_{\rm cl} k_1 I+g W_0,\qquad
       k_1=\frac{\kappa}{2 K_{\rm cl}}
                \left(\frac{4\pi}{R_X}\right)^{2/3},\qquad
       g=\frac1{27}.                                                        \tag{16d}
\]
The unmodified last-line estimate would have no gradient gain. The cost in the spectral factor is only \(k_1^{-3/2}/R_X\in(1,1.00021)\).

### 4.3. The complementary weighted moment bound

We use the following weighted identity on an interval, also on the line for compactly supported functions. Let \(U\) have finitely many rows in \(H_0^1\) with values in a separable fiber. Let \(A(x)\) be a measurable bounded positive operator on the fiber with bounded inverse, uniformly in \(x\). Write \(D=\int U A U^*\), \(G=D-2\int_{-\infty}^x U A U^*\), with the lower endpoint in place of \(-\infty\) for an interval. Then
\[
 \int\operatorname{tr} U' A^{-1}U'^*+\tfrac13\operatorname{tr}D^3
 \ \ge\ 2\int\operatorname{tr} U A U^* U U^*.                               \tag{16w}
\]
Indeed expand the square of \(U'A^{-1/2}-GUA^{1/2}\). The cross term is \(-\operatorname{tr}G(UU^*)'\), and the last term is \(-(\operatorname{tr}G^3)'/6\). The products of row functions are absolutely continuous locally with integrable derivatives, and \(G\) is absolutely continuous. The endpoint values of \(G\) are \(D,-D\), and \(U\) has zero endpoint values. There is no derivative of \(A\).

Here and below the weight \(a\) is a positive smooth function bounded above, bounded away from zero and with bounded derivatives. In \(n=1,2,3\) dimensions set \(\xi_j=(3/4)^{j-1}\), and define the weighted kinetic and density gradient forms
\[
 T_a(v)=\sum_{j=1}^n\int a^{-\xi_j}
                 |\partial_j(a^{\xi_j/2-1}v)|^2,\qquad
 F_a(q)=\int a^{-\xi_n}|\partial_n(a^{\xi_n/2-1}\sqrt q)|^2.
\]
The second expression uses just the **last** coordinate. For any finite family of smooth compactly supported scalar functions \(v_i\), write \(D_v\) for its Gram matrix and \(\rho_v=\sum|v_i|^2\). No normalization is assumed.

**One step of slicing.** For \(n=2,3\) use rows \(a^{-1/2}\overline{v_i}\) in (16w) with the remaining variables in the fiber. Take \(A\) to be multiplication by \(a\) there. Thus \(D=D_v\), and the kinetic term is precisely the weighted first derivative in \(T_a\) summed over the family. Write \(S=U^*U\) at each first coordinate. We have
\[
 \operatorname{tr} U A U^* U U^*=\operatorname{Tr} A S^2
       \ge\operatorname{Tr}(A^{1/4}S A^{1/4})^2 .
\]
The difference is \(\|[A^{1/2},S]\|_{\rm HS}^2/2\), by expansion. There is no operator order comparison of squared noncommuting matrices. The new density operator is the sum of the outer products of the transverse vectors \(\psi_i=a^{-1/4}v_i\). Its nonzero eigenvalues are those of their transverse Gram matrix \(D_\psi\). The transverse form is \(T_{a^{3/4}}\) in \(n-1\) dimensions, with potential \(a^{1/2} V\), because \(\xi_j=(3/4)\xi_{j-1}\) and
\(\xi_j/2-1=(3/4)(\xi_{j-1}/2-1)-1/4\) for \(j>1\). This substitution preserves the last gradient form, since \(\rho_\psi=a^{-1/2}\rho_v\). We have proved
\[
 \sum_i T_a(v_i)+\tfrac13\operatorname{tr}D_v^3
 \ \ge\ \int dx_1\left(\sum_i T_{a^{3/4}}(\psi_i)+2\operatorname{tr}D_\psi^2\right),
 \qquad
 F_a(\rho_v)=\int dx_1 F_{a^{3/4}}(\rho_\psi).
                                                                         \tag{16s}
\]

**Two dimensions, retaining the gradient.** In dimension one, use the coordinate \(dy=a\,dx\) and vector \(u_i(y)=a^{-1/2}v_i(x)\) in (16c) with \(b=4\). It preserves the Gram matrix. The kinetic and gradient terms become the weighted forms above, and \(\int |u|^{10/3}\,dy=\int a^{-2/3}\rho_v^{5/3}\,dx\). Combining this with (16s) in dimension two gives
\[
 \sum T_a(v_i)+\tfrac13\operatorname{tr}D_v^3
 \ge K_N\int a^{-4/3}\rho_v^{5/3}+\tfrac19 F_a(\rho_v),
 \qquad K_N=\tfrac{\kappa}{2}4^{2/3}.
\]
Indeed the transverse power factor is \((a^{3/4})^{-2/3}(a^{-1/2})^{5/3}=a^{-4/3}\). Define the common loss factor
\[
  r_N=\left(\frac{(6/5)(3\pi/2)^{2/3}}{\kappa}\right)^{3/2},
 \qquad k_1^{-3/2}=r_N R_X .
\]
For bounded measurable \(V\) with compactly supported positive part, scalar maximization in \(\rho_v\) gives
\[
 \int V\rho_v-\sum T_a(v_i)-\tfrac13\operatorname{tr}D_v^3
                      +\tfrac19 F_a(\rho_v)
 \le \frac{r_N}{15\pi}\int a^2 V_+^{5/2},                              \tag{16e}
\]
because \((2/5)(3/(5K_N))^{3/2}=r_N/(15\pi)\).

The shift from moment \(3/2\) to moment two must preserve the gradient of the **original** density. Diagonalize \(D_v\) by a constant unitary and normalize its nonzero directions, obtaining orthonormal \(\phi_i\) with weights \(s_i>0\). The density \(\rho_v\) is \(\sum s_i|\phi_i|^2\). In (16e) use \(V-t\) and vectors \(\sqrt{w_i(t)}\phi_i\), where \(w_i(t)=(4s_i-t)_+^{1/2}\). Write \(q_t=\sum w_i(t)|\phi_i|^2\). Integrate in \(d\nu=dt/(2\pi\sqrt t)\) for \(t>0\). The needed identities are
\[
 \int w_i\,d\nu=s_i,\quad
 \int(t w_i+w_i^3/3)\,d\nu=2s_i^2,\quad
 \int(V-t)_+^{5/2}\,d\nu=\tfrac5{32}V_+^3 .
\]
For these integrals the substitution \(t=u\sin^2\theta\) at upper endpoint \(u\) gives beta factors \(\pi/2,\pi/8,3\pi/8,5\pi/16\) before the \(1/(2\pi)\) normalization and powers of \(u\). Crucially
\[
             \int F_a(q_t)\,d\nu\ \ge\ F_a\left(\int q_t\,d\nu\right)
                    =F_a(\rho_v).
\]
For example, write \(h_t=a^{\xi_2-2}q_t\). The derivative cost inside the common weight is \(|\partial_2 h_t|^2/(4h_t)\) with value zero at zeros. Cauchy–Schwarz in \(t\) proves the inequality pointwise. Differentiation commutes with integration here by the finite sum. At zeros the norm derivative convention of Section 4.1 applies. All the costs are integrable since the derivative of the norm is bounded by the norm of the differentiated vector, and \(\int w_i\,d\nu=s_i\). Thus
\[
 \int V\rho_v-\sum T_a(v_i)-2\operatorname{tr}D_v^2
                       +\tfrac19 F_a(\rho_v)
       \le \frac{r_N}{96\pi}\int a^2 V_+^3 .                            \tag{16t}
\]

**Three dimensions.** Apply (16s) once more using (16t) on the transverse planes. The weight there is \(a^{3/4}\) and the potential \(a^{1/2}V\), so the total power on the right is \(2\cdot3/4+3/2=3\). All transverse bases were used only to prove a pointwise inequality of forms. The expressions that are integrated are defined using the original smooth functions and bounded weights. Write \(L_*=r_N/(64\pi)\). We obtain
\[
 \sum T_a(v_i)+\tfrac13\operatorname{tr}D_v^3
 \ \ge\ \frac{2}{3\sqrt{2L_*}}\int a^{-3/2}\rho_v^{3/2}
                  +\tfrac19 F_a(\rho_v).                                \tag{16f}
\]
Here we maximized \(V\rho_v-(2/3)L_*a^3 V^3\) over \(V\ge0\), with bounded compactly supported optimizer.

Now put \(v_i=a u_i\) for the original orthonormal family \(u_i\). The bound \(\operatorname{tr}D_v^3\le\int a^6\rho\) follows by diagonalizing the compression of multiplication by \(a^2\) to the original span and using scalar Jensen on each eigenvector. The right side in (16f) involves \(a^{3/2}\rho^{3/2}\). In the derivative sum we obtain
\[
             \sum_{i,j}\int
      |\partial_j u_i+(\xi_j/2)(\partial_j\log a)u_i|^2.
\]
Set \(a=(8\pi/r_N)^{1/9}(\rho+\delta)^{1/9}\) and let \(\delta\downarrow0\). Each \(a\) satisfies the hypotheses just used. The derivative of the norm and Cauchy–Schwarz dominate the new terms by a constant times the kinetic density, as in Section 4.2. The choice at \(\delta=0\) maximizes
\((2/(3\sqrt{2L_*}))a^{3/2}\rho^{3/2}-a^6\rho/3\), with maximum \((8\pi/r_N)^{2/3}\rho^{5/3}\). Expanding the derivative squares using \(\sum_i\operatorname{Re}(\overline{u_i}\,\partial_j u_i)=\partial_j\rho/2\), the extra cost is \(((1+\xi_j/9)^2-1)\int|\partial_j\sqrt\rho|^2\) for coordinate \(j\). Likewise \(F_a(a^2\rho)\) tends to \((1+\xi_3/9)^2\int|\partial_3\sqrt\rho|^2\). Average over permutations of the axes. This proves
\[
 T\ge K_{\rm cl} k_2 I-c W_0,\qquad
 k_2=\frac{(8\pi/r_N)^{2/3}}{K_{\rm cl}},\qquad
 c=\frac13\left[\sum_{j=1}^3((1+\xi_j/9)^2-1)
                     -\tfrac19(1+\xi_3/9)^2\right].                    \tag{16g}
\]

### 4.4. Combining the estimates

Multiply (16d) by \(c\), multiply (16g) by \(g\), and add. Thus
\[
 T\ge K_{\rm cl}\,\frac{c k_1+g k_2}{c+g}\,I,\qquad
 R_{\rm base}=\left(\frac{c+g}{c k_1+g k_2}\right)^{3/2}.                   \tag{16h}
\]
The certificate gives \(0.1372<c<0.1373\) and
\[
  1.131839427930977<R_{\rm base}<1.131839427930978.
\]
To see exactly what is being compared, \(k_1^{-3}=R_X^2(6/5)^3(3\pi/2)^2/\kappa^3\) and \(k_2^{-3}=r_N^2(3\pi/4)^2(3/5)^3\). The verifier uses outward rational intervals for \(\pi\), square roots and cube roots. Pointwise maximization of \(V\rho-K_{\rm cl}R_{\rm base}^{-2/3}\rho^{5/3}\) gives the finite-family spectral bound in three dimensions. Appendix E keeps more of the derivative information in the two estimates and then chooses separate dilations before averaging. This gives the stronger constant \(R_E\) in (E10). Appendix J then proves (J7) using an added family of trial states.

### 4.5. A shorter proof that the improvement is macroscopic

A reader can verify a relative gain above one percent without the angular comparison or the tables of matrix entries. For this purpose retain the definitions of \(T,B,H\), (4)–(6) and Appendix A, and skip Sections 2.2–3.4. Use \(h(r)=a r\) on each line. Equations (5)–(6) read
\[
      T\ge aB-a^2H/2,\qquad
      (1+4a^2/3)T\ge a B
\]
where the second inequality follows from (4). With \(a=\sqrt{3}/2\) this gives \(T\ge\sqrt3\,B/4\). Averaging therefore proves (3) and hence (14a) with \(R_*=2/\sqrt3\) in place of \(R_X\).

In Section 4.2 this changes \(k_1\) to \(k'_1=(r_N R_*)^{-2/3}\). The second inequality (16g) uses neither (3) nor (14a). Thus the same elimination of \(W_0\) gives
\[
 R_{1,3}\le R_{\rm short}
   =\left(\frac{c+g}{c k'_1+g k_2}\right)^{3/2},
 \qquad 1.141811640259993<R_{\rm short}<1.141811640259994<0.99 R_* .
\]
The only finite numerical certificate needed here in addition to the arithmetic in `gradient_checks` is the scalar comparison (16b) of Appendix D. The passage to general potentials below is common to both proofs.

## 5. Domains, general densities and the lower endpoint

Let \(d=2,3\), \(m=1+d/2,\ m'=1+2/d\), and \(\Lambda=R_\perp L_{1,2}^{\rm cl}\) for \(d=2\) and \(\Lambda=R_{\rm cert} L_{1,3}^{\rm cl}\) for \(d=3\). One can first use \(R_{\rm base}\) in place of \(R_{\rm cert}\) throughout this section, then repeat with the improvements from Appendices E and J. With scalar orbitals the finite-family result reads \(-\sum h[u_i]\le\Lambda\int V^m\) for \(h[u]=\|\nabla u\|_2^2-\int V|u|^2\). Approximate \(0\le V\in L^m\) by nonnegative smooth compactly supported functions in \(L^m\), by truncating height and support and mollifying. For fixed smooth test functions Hölder's inequality passes to the limit. Taking one normalized test and optimizing over \(V=tW,\ W\ge0,\ \|W\|_m=1\), then restoring homogeneity, gives
\[
 \|u\|_{2m'}^2\le t^{-1}\|\nabla u\|_2^2+\Lambda t^{m-1}\|u\|_2^2
 \quad(t>0).
\]
The dual norm is attained by a multiple of \(|u|^{2(m'-1)}\) for nonzero \(u\). Approximate \(H^1\) functions by smooth compactly supported ones using expanding cutoffs and mollification. The displayed estimate on differences extends it to \(H^1\) by completion. With \(t\) arbitrarily large, the potential is infinitesimally form bounded. The shifted form norm for a sufficiently large shift is equivalent to the \(H^1\) norm. The closed form representation theorem for a densely defined closed lower semibounded Hermitian form therefore gives a unique lower bounded self-adjoint operator \(H\), with form domain \(H^1\). This is the realization meant by \(-\Delta-V\).

For a finite orthonormal \(H^1\) family, approximate its columns in \(H^1\) and right multiply by the inverse square root of their \(L^2\) Gram matrix, which tends to the identity. Both parts of the form converge. The supremum over finite orthonormal families, including the empty one, equals \(\operatorname{Tr}H_-\) by the spectral theorem. Indeed \(H_-\) bounds the negative form from above, and finite partial bases of the negative spectral space realize increasing partial sums for its trace. This space is in the operator domain because the negative spectral interval is bounded. The upper bound proves trace class and therefore compactness of \(H_-\), giving the eigenvalue interpretation without a prior assumption on the number of eigenvalues.

For a finite positive contraction integrate its projections onto eigenvalues above \(s\) over \(0<s<1\). The spectral bound then implies, by pointwise maximization in \(V\),
\[
 \operatorname{Tr}(-\Delta\gamma)\ge
 (m-1)m^{-m'}\Lambda^{-1/(m-1)}\int \rho_\gamma^{m'} .
\]
Equivalently one can first truncate the maximizing \(V=(\rho_\gamma/(m\Lambda))^{1/(m-1)}\) in height and support. Conversely the scalar Young inequality recovers the spectral bound. For a general positive contraction of finite kinetic energy, take finite partial sums of \(|\gamma^{1/2}e_i\rangle\langle\gamma^{1/2}e_i|\) on an orthonormal basis. They are contractions. The kinetic energies increase to the squared Hilbert–Schmidt norm of \(\nabla\gamma^{1/2}\), the definition of the kinetic trace, as can also be seen by truncating the Fourier multiplier first. Their densities increase pointwise to a basis-independent density, since integrals against bounded compactly supported nonnegative multipliers give the corresponding positive traces. Monotone convergence finishes the argument. In three dimensions the factor is \(\frac35(6\pi^2)^{2/3} R_{\rm cert}^{-2/3}\).

For the lower bound take the indicator of a cube of side \(A\). The Dirichlet sine products extended by zero are admissible \(H^1\) trials. For an upper bound restrict to the cube, discard the exterior kinetic cost and expand in Neumann cosines, using Parseval by even reflection and Bessel after restriction. This brackets the negative trace between sums of \((1-\pi^2|n|^2/A^2)_+\) for all strictly positive and all nonnegative integer triples respectively. After division by \(A^3\) both tend to \(L_{1,3}^{\rm cl}\) by octant symmetry and Riemann summation. The pointwise grid discrepancy is at most \(2\sqrt3\pi/A\) by the Lipschitz bound, and the contributing cells lie in \([0,1+\pi/A]^3\). Relative to the classical integral the error is bounded by \(30\sqrt3(1+\pi/A)^3/A\), less than \(0.000053\) for \(A=10^6\). In particular no universal upper factor less than one is possible.

## 6. What the counterexamples say, and a periodic test

[Frank, Gontier and Lewin, Theorem 2, Figure 1 and pp. 5–6](https://arxiv.org/pdf/2002.04964) compare the best one-state and two-state constants. At \(\gamma>\max(0,2-d/2)\) they obtain \(L_{\gamma,d}^{(1)}<L_{\gamma,d}^{(2)}\). At \(d=3,\gamma=1\) this gives no strict comparison of \(L_{\gamma,d}\) with \(L_{\gamma,d}^{\rm cl}\). Their \(0.8627\) is a numerical crossing exponent for the one-state and classical constants. In [their periodic paper, Conjecture 1.2 and following discussion](https://arxiv.org/pdf/2010.02981) the proposed onset of semiclassical optimality in dimension three is at 1. The one-dimensional periodic examples concern \(\gamma=3/2\), and the numerical periodic study there concerns dimension two. The calculations below check the two relevant comparisons independently of those numerics.

### 6.1. A rigorous one-state upper test

In fact \(R_{1,3}^{(1)}<0.961\). Appendix I will lower this bound to \(0.9299\) by a different argument. Here is a short transport derivation, using the idea of [Cordero-Erausquin, Nazaret and Villani](https://doi.org/10.1016/S0001-8708(03)00080-X). For \(1<P<3\) in the range used below, set \(q=2P,\ r=P+1,\ B=1/(P-1)\) and \(g(x)=(1+|x|^2)^{-B}\). Then
\[
 \|f\|_q\le C\|\nabla f\|_2^\tau\|f\|_r^{1-\tau},
 \quad \tau=\frac{1/r-1/q}{1/r-1/6},\qquad
 C=\frac{\|g\|_q}{\|\nabla g\|_2^\tau\|g\|_r^{1-\tau}}.                     \tag{18}
\]
To prove it, take the modulus, which weakly decreases the gradient norm. By amplitude and spatial scaling match the \(q\) and \(r\) norms to those of \(g\), possible since they scale with different spatial powers. It suffices first to work with a smooth positive \(f\) with Gaussian decay outside a ball. A smooth compactly supported complex input \(u\) is covered by taking \(f=(|u|^2+\delta^2 e^{-2|x|^2})^{1/2}\) before rescaling and letting \(\delta\downarrow0\), since the gradient norm squared is bounded by the sum of those of the components. Smooth compactly supported tests suffice by the \(H^1\) approximation of Section 5, with the smaller exponents obtained by interpolation with \(L^2\).

Map \(f^{2P}dx\) to \(g^{2P}dx\) by a triangular increasing map \(T\). Explicitly match the normalized first-coordinate distribution functions, then the conditional second-coordinate distributions given the matched first coordinates, then the conditional last-coordinate distributions given the preceding two. All marginal integrals and first derivatives are locally dominated by integrable functions in the integrated variables for these inputs. The conditional densities are smooth and strictly positive, so each inverse exists on \((0,1)\) and differentiation gives positive diagonal derivatives. Multiplication of the three conditional density ratios gives the Jacobian \(J=f^{2P}/g(T)^{2P}\). The change of variables follows by the three scalar substitutions.

With \(s=(P-1)/(2P)\) the weighted arithmetic-geometric mean gives \(J^s\le 1-3s+s\operatorname{div}T\) since \(3s\le1\). Hence
\[
 \int g^{P+1}\le(1-3s)\int f^{P+1}
       +s(P+1)\|\nabla f\|_2\left(\int |x|^2g^{2P}\right)^{1/2}.
\]
Indeed integrate \(f^{P+1}\operatorname{div}T\) by parts. With expanding cutoffs the boundary error is bounded by the gradient cutoff supremum times \(\|f\|_2\|f^P T\|_2\), tending to zero. The divergence is nonnegative, so increasing cutoffs and Cauchy–Schwarz justify the limit. Equality holds for \(f=g,\ T=x\), since \(\nabla g=-2B x g^P\). The matched norms now give \(\|\nabla f\|_2\ge\|\nabla g\|_2\), proving (18).

Use six successive \(q_i=2+4/(3\cdot2^i)\), \(0\le i<6\), so \(r_i=q_{i+1}\). Put \(t_0=1,\ t_{i+1}=t_i(1-\tau_i)\) and \(w=(1/2-1/q_6)/(1/2-1/q_0)\). Close by \(\|f\|_{q_6}\le\|f\|_2^{1-w}\|f\|_{q_0}^w\). It follows that
\[
 \|f\|_{10/3}\le D\|\nabla f\|_2^{3/5}\|f\|_2^{2/5},\qquad
 D=\left(\prod_{i=0}^5 C_i^{t_i}\right)^{1/(1-t_6 w)} .
\]
For \(A_n=\pi^{-2}\int(1+|x|^2)^{-n}\,dx\), radial integration gives \(A_2=1,\ A_{n+1}/A_n=(2n-3)/(2n)\), by \(r=\tan\theta\) or integration by parts. The three norm powers in (18), in units of \(\pi^2\), are \(A_{Bq},4B^2(A_{2B+1}-A_{2B+2}), A_{Br}\) respectively for the \(q\), gradient-squared and \(r\) integrals. These subscripts are integers in all six steps. By the one-state duality computation,
\[
 R_{1,3}^{(1)}\le (3/5)^{3/2}\,6\pi^2 D^5 <0.961.                          \tag{19}
\]
The powers of \(\pi\) cancel. The verifier checks the strict rational comparison after taking logarithms by a convergent series with an explicit tail.

### 6.2. Periodic perturbations of the uniform gas

For any **fixed** real trigonometric polynomial \(W\) of zero mean on any period cell in dimension three, the quadratic test at \(V=1+tW\) favors the classical bound strictly unless \(W=0\). Here are details accounting for crossings. Use the reciprocal lattice \(\Lambda^*\) with \(e^{ik\cdot x}\) as its modes and cell-average Fourier coefficients \(W_k\). For quasimomentum \(\xi\) in a bounded fundamental cell of that lattice set
\[
 H_0=\mathrm{diag}_{n\in\Lambda^*}(|\xi+n|^2-1),\qquad H_t=H_0-tW,
\]
where \(W\) acts by convolution in the basis. Define the pressure as the integral of \(\operatorname{Tr}(H_t)_-\) over the cell with measure \(d\xi/(2\pi)^3\). This normalization also follows by putting finitely many copies of the period cell on a torus, grouping Fourier modes modulo \(\Lambda^*\), and taking the Riemann sum per volume. The eigenvalues near zero depend continuously on \(\xi\) by the variational principle since the diagonal form variations are bounded by \(O(|\Delta\xi|)(1+|n|^2)\) uniformly on bounded cells. Only a fixed finite number can contribute by boundedness of \(W\) and growth of the diagonal. Thus the Riemann sums converge.

Write \(P,P_t\) for the strictly negative projections and \(J=P_t-P\). The bounded perturbation has the diagonal domain, compact resolvent and finite negative projection by the diagonal growth. Almost every \(\xi\) has no zero diagonal entry. The first-order term vanishes since \(W_0=0\), and
\[
 0\le \operatorname{Tr}(H_t)_--\operatorname{Tr}(H_0)_-
 =t\operatorname{Tr}WJ-\operatorname{Tr}|H_0|J^2 .
\]
The identity follows on the diagonal from \(P_t^2=P_t\), and the lower bound uses the trial \(P\). For \(|\xi+n|>2\) on both sides, the term of \(t\operatorname{Tr}WJ\) has absolute value bounded by \(|t|\|W\|_{\rm op}\) times the high-frequency diagonal mass of \(P_t\). This mass equals the corresponding diagonal mass of \(J^2\). For \(|t|\|W\|_{\rm op}\le1\) it costs at most half the kinetic term. On all pairs with at least one low index apply the scalar square bound to the linear term using
\(\operatorname{Tr}|H_0|J^2=\frac12\sum_{n,m}(|e_n|+|e_m|)|J_{nm}|^2\), where \(e_n=|\xi+n|^2-1\). The difference divided by \(t^2\) is bounded by the sum of \(|W_{n-m}|^2/(|e_n|+|e_m|)\) over those pairs with nonzero coefficient. Only finitely many pairs occur. This is integrable. In coordinates parallel and perpendicular to \(k=n-m\ne0\), with parallel coordinate \(s\) and squared perpendicular radius \(r\), the two energies are \(s^2+r-1,(s+|k|)^2+r-1\), the volume element after angular integration is \(\pi\,ds\,dr\), and the absolute Jacobian into the two energies is \(2|k|\). The singularity \(1/(|a|+|b|)\) is integrable on bounded rectangles.

At fixed \(\xi\) away from zero energies, the projection derivative is given by the resolvent series around the finitely many negative eigenvalues. More explicitly \(P'_{nm}=W_{n-m}/(e_m-e_n)\) for \(e_n<0<e_m\), with the adjoint entry and zero in the two diagonal blocks. This follows by differentiating \(P_t^2=P_t\) and \([H_t,P_t]=0\). The contour formula gives differentiability into the graph domain, since the bounded perturbation has a norm-convergent resolvent series on a separating contour. The pressure derivative is \(\operatorname{Tr}WP_t\), since the projection derivative is off block diagonal. Thus the second-order coefficient is \(\sum_{e_n<0<e_m}|W_{n-m}|^2/(e_m-e_n)\). The preceding domination justifies integration.

Unfold the lattice sum and average the two orders of the pair. For each nonzero \(k\) the integral is that of the difference of the two occupation indicators divided by the energy difference, times \(1/(2(2\pi)^3)\). In the coordinates just used the integral in \(r\ge0\) gives the divided difference of \((1-s^2)_+\) as a function of \(s^2\), with the positive sign for a drop. It equals the integral of \(\mathbf1_{\{(s+u|k|)^2+u(1-u)|k|^2<1\}}\) in \(0<u<1\), almost everywhere. Integrating \(s\) gives the quadratic coefficient
\[
   \frac1{8\pi^2}\sum_{k\ne0}|W_k|^2
               \int_0^1\sqrt{(1-u(1-u)|k|^2)_+}\,du .
\]
The classical coefficient from \(L_{1,3}^{\rm cl}(1+tW)^{5/2}\) averaged on the cell is \(1/(8\pi^2)\) times the same sum with all integrals replaced by 1. Each integral is strictly smaller than 1. For example at \(|k|=2\) the integrand is \(|1-2u|\), with integral \(1/2\). This establishes local stability along each such direction, with no uniform claim as wavelengths grow, and says nothing decisive about finite-amplitude crystals.

## 7. A sharp three-dimensional result at all depths of a spherical well

For the specific family
\[
 V_\lambda(x)=\lambda\Omega(x)^2=\frac{4\lambda}{(1+|x|^2)^2}
\]
one has the **full classical bound for every depth**, strictly for positive depth:
\[
 \operatorname{Tr}(-\Delta-V_\lambda)_-
       <\frac{\lambda^{5/2}}6=L_{1,3}^{\rm cl}\int V_\lambda^{5/2},
       \qquad 0<\lambda<\infty .                                           \tag{20}
\]
At zero both sides vanish. Translations and simultaneous Schrödinger dilations preserve this claim. This separate result applies to *all* trial states for these potentials. The proof below also gives a family of projections showing sharpness in the large-depth limit.

### 7.1. Spherical coordinates and trial projections

Use the unit sphere \(\mathbb S^3\subset\mathbb R^4\) and its stereographic parametrization
\[
 \Omega=\frac2{1+|x|^2},\qquad \omega=(\Omega x,1-\Omega).
\]
Differentiation gives metric \(\Omega^2 dx^2\) and area measure \(\Omega^3 dx\). The area is \(2\pi^2\), by radial integration in \(x\). For \(n=1,\ldots,N\) use the full space of spherical harmonics of degree \(n-1\), with orthonormal basis \(\phi_{nj}\). Its dimension is \(n^2\), and its eigenvalue for \(-\Delta_{\mathbb S^3}\) is \(n^2-1\). Indeed, apply the four-dimensional Laplacian in polar coordinates to homogeneous harmonic polynomials. To count them, the Laplacian from homogeneous degree \(l\) onto degree \(l-2\) is surjective. Inductively decompose the target into \(|X|^{2j}\) times harmonic polynomials \(H_m(X)\) of degree \(m=l-2-2j\), using
\[
 \Delta(|X|^{2j+2}H_m)=(2j+2)(2m+2j+4)|X|^{2j}H_m.
\]
This gives a preimage divisible by \(|X|^2\). Subtracting such a preimage of the Laplacian gives the decomposition in the next degree, starting with degrees zero and one. The dimension is \(\binom{n+2}3-\binom n3=n^2\). Orthogonality of distinct degrees follows by integration by parts. The sums of \(|\phi_{nj}|^2\) and \(|\nabla_{\mathbb S^3}\phi_{nj}|^2\) in each degree are constant, since rotations preserve the space and both sums are basis-independent. Their integrals are \(n^2\) and \(n^2(n^2-1)\) respectively.

Take \(u_{nj}(x)=\Omega^{3/2}\phi_{nj}(\omega)\). These form an orthonormal family on \(\mathbb R^3\) of rank \(M=\sum n^2\) and density \(\rho=M\Omega^3/(2\pi^2)\). The identity \(-\Delta\Omega^{1/2}=(3/4)\Omega^{5/2}\) and expansion of the derivative of \(\Omega^{1/2}(\Omega\phi)\) give
\[
 \int_{\mathbb R^3}|\nabla u|^2
  =\int_{\mathbb S^3}\left(|\nabla_{\mathbb S^3}(\Omega\phi)|^2+
                                      \frac34|\Omega\phi|^2\right).
\]
The boundary term at infinity vanishes since \(\Omega\phi=O(|x|^{-2})\) and \(\partial_r\Omega^{1/2}=O(|x|^{-2})\). The functions and their derivatives are square integrable. The cross terms vanish upon summing a degree by differentiation of the constant sum of squares. On the sphere \(\Omega=1-\omega_4\), so the mean of \(\Omega^2\) is \(5/4\) and that of \(|\nabla_{\mathbb S^3}\Omega|^2=1-\omega_4^2\) is \(3/4\), by coordinate symmetry. With \(x_0=N(N+1)\), elementary telescoping gives \(M=x_0(2N+1)/6\), \(\sum n^4/M=(3x_0-1)/5\). Thus
\[
 \frac{T}{5M/4}=\frac35(x_0+1/4),\qquad
 \frac{K_3^{\rm cl}\int\rho^{5/3}}{5M/4}
       =\frac35 (3M)^{2/3}.
\]
The squared spectral trial ratio \((K_3^{\rm cl}\int\rho^{5/3}/T)^3\) equals
\((x_0^3+x_0^2/4)/(x_0+1/4)^3\). The denominator exceeds the numerator by \(x_0^2/2+3x_0/16+1/64\) for every \(N\ge1\). These trials approach one from below. At \(N=1000\) the rank is \(333833500\) and the ratio lies between \(0.9999997\) and \(0.9999998\). For the specific depth \(\lambda=x_0\), these trials give \((\lambda\int\Omega^2\rho-T)/(\lambda^{5/2}/6)\to1\), by the same formulas. It remains to prove the upper bound against arbitrary trials.

### 7.2. The exact coupling of consecutive degrees

Use \(z=\omega_4\), \(\omega=(\sqrt{1-z^2}\,\nu,z)\), \(\nu\in\mathbb S^2\). The metric gives measure \(\sqrt{1-z^2}\,dz\,d\nu\) and Laplacian
\[
 (1-z^2)\partial_z^2-3z\partial_z+(1-z^2)^{-1}\Delta_{\mathbb S^2}.
\]
Let \(Y_{\ell j}\), \(1\le j\le 2\ell+1\), be an orthonormal basis of degree \(\ell\) harmonics on \(\mathbb S^2\). The same polynomial argument as above with ambient dimension three gives the dimension and eigenvalue \(\ell(\ell+1)\), with \(2m+2j+4\) changed to \(2m+2j+3\) in the Laplacian formula.

For \(\alpha=\ell+1\), let \(C_m^\alpha(z)\) be the coefficients of \(t^m\) in \((1-2zt+t^2)^{-\alpha}\), \(m\ge0\), with \(C_{-1}^\alpha=0\). They have degree \(m\) by the binomial series. Differentiating the generating function gives
\[
 \begin{split}
 (1-z^2) C_m''-(2\alpha+1)zC_m'+m(m+2\alpha)C_m&=0,\\
 2(m+\alpha)z C_m&=(m+1)C_{m+1}+(m+2\alpha-1)C_{m-1}.
 \end{split}
\]
For the first identity apply the first two differential terms to the series and add \(((t\partial_t)^2+2\alpha t\partial_t)\) of the series. The result vanishes by substituting the generating function. For the second, multiply the first \(t\)-derivative by \(1-2zt+t^2\) and compare coefficients.

With \(n=m+\ell+1\), normalize \((1-z^2)^{\ell/2} C_m^\alpha(z)Y_{\ell j}(\nu)\) to obtain \(\phi_{n\ell j}\). This is smooth even at the poles by homogeneity of the harmonic polynomial. The displayed Laplacian gives eigenvalue \(n^2-1\) for its negative. Orthogonality follows by degree or the \(Y_{\ell j}\), and \(\sum_{\ell=0}^{n-1}(2\ell+1)=n^2\) gives the full degree. These harmonics are complete since the homogeneous decomposition includes restrictions of all polynomials and polynomials are dense on the sphere by Stone–Weierstrass. Equivalently a smooth eigenfunction is orthogonal to the restrictions of all other harmonic degrees by integration by parts.

Multiplication by \(z\) preserves the indices \(\ell,j\) and couples \(n\) to \(n\pm1\). Its two matrix entries linking \(n,n+1\) are the same and positive by symmetry and the recurrence. Their square is the product of the two opposite unnormalized coefficients since their norm factors cancel. Thus, writing \(\phi_n=\phi_{n\ell j}\) within a fixed channel,
\[
 u_n=\frac14\left(1-\frac{\ell(\ell+1)}{n(n+1)}\right)\quad(n>\ell),
 \qquad u_n=0\quad(n\le\ell),\qquad
 A_n=\Omega\phi_n=\phi_n-\sqrt{u_{n-1}}\phi_{n-1}-\sqrt{u_n}\phi_{n+1}.
\]
Terms with zero coefficient are omitted.

Take now any finite smooth compactly supported orthonormal family on \(\mathbb R^3\). Under \(u=\Omega^{3/2}f\) it gives an orthonormal family on \(\mathbb S^3\) vanishing near the north pole. Write \(P\) for its orthogonal projection. The energy identity of Section 7.1, applied to each \(f\), gives its spectral trial sum as
\[
             \sum_{n,\ell,j}(\lambda+1/4-n^2)\,\|P A_n\|^2 .                \tag{20a}
\]
Indeed expand \(\Omega f\) in the harmonics and use Parseval also for the pairing with \(-\Delta_{\mathbb S^3}(\Omega f)\). The series is absolutely convergent for the stated inputs. Since \(\int_{\mathbb S^3}\Omega^2=5\pi^2/2\), the classical comparison is exactly \(\lambda^{5/2}/6\).

For \(\lambda<3/4\) the sum is nonpositive. Otherwise choose an integer \(N\ge1\) so \(N^2\le\lambda+1/4\le(N+1)^2\), and set
\[
 d=N+\tfrac12,\quad X=N(N+1),\quad \lambda=d^2+dx,\quad -1\le x\le1.
\]
Only in this section \(d\) denotes a half-integer and \(x\) a scalar parameter. Bounding the positive terms by replacing \(P\) with the identity and dropping all other terms would give
\[
 G=\frac54\,\frac{Xd}{3}\left(\lambda+\frac14-\frac{3X-1}{5}\right),
 \quad
 \frac{G}{d^3}=\frac{d^2}{6}+\frac{5dx}{12}+\frac5{24}
                               -\frac{5x}{48d}-\frac1{16d^2}.
\]
Here the sum of \(\|A_n\|^2\) in a degree is \(5n^2/4\) by rotational invariance. The correction for keeping a few neighboring terms together will suffice.

### 7.3. All \(N\ge16\) by coupling two degrees

In each channel with \(\ell<N\), keep the two terms \(n=N,N+1\) together. The maximum over projections of their sum is the trace of the positive part of
\[
 d\left((1+x)|A_N\rangle\langle A_N|-(1-x)|A_{N+1}\rangle\langle A_{N+1}|\right).
\]
This operator has at most one positive eigenvalue by restriction to \(A_N^\perp\). Put \(s=4u_N\) and
\[
 m=\frac{(1+x)\|A_N\|^2+(1-x)\|A_{N+1}\|^2}{2}
    =1+\frac s2-\frac{(1-s)(3+2dx)}{4(d^2-9/4)} .
\]
The squared overlap is \(s\). The two-dimensional characteristic polynomial therefore subtracts the following loss from the contribution in \(G\), also valid by continuity at the endpoints:
\[
 d\,L,\qquad L=m-\sqrt{m^2-(1-x^2)s}.
\]
All other terms are bounded separately as for \(G\), which is valid even though the vectors across degrees overlap.

For \(m_0=1+s/2\) the square root is at least one. As a function of \(m\) the loss is decreasing, with derivative of absolute value at most \(s/2\) for \(m\ge m_0\), by \(L/\sqrt{m^2-(1-x^2)s}\le s/2\) there. Replacing \(m\) by \(m_0\) therefore costs at most \(s(1-s)d|x|/(4(d^2-9/4))\) in a lower bound. At \(m_0\) increasing \(x^2\) decreases the loss by at most \(sx^2/2\). Taylor's formula with negative fourth derivative for \(\sqrt{1+y}\) on \(y\ge0\), at \(y=s^2/4\), now gives
\[
 L\ge \frac s2-\frac{s^2}8+\frac{7s^4}{1024}
       -\frac{sx^2}2-\frac{s(1-s)d|x|}{4(d^2-9/4)}.
\]

Use \([f]=d^{-2}\sum_{\ell=0}^{N-1}(2\ell+1)f(s)\). Then
\[
 [s]=\frac12-\frac1{8d^2},\qquad
 [s^2]=\frac13+\frac1{4d^2},\qquad [s^4]\ge\frac{[s^2]^2}{[1]}\ge\frac19 .
\]
The first two identities follow by summing \(s=1-\ell(\ell+1)/X\). The verifier checks them as polynomial identities after multiplying the unnormalized sums by \(X^2\), of degree at most six in \(N\) by finite differences of powers. The last inequality uses \([1]=N^2/d^2\le1\). Also \([s(1-s)]\le1/6\).
The classical value divided by \(d^3\) is \(d^2(1+x/d)^{5/2}/6\). Its constant and linear terms are \(d^2/6+5dx/12\) and its quadratic remainder is at least \(3x^2/10\), since \((5/16)\sqrt{1-1/d}\ge3/10\). Consequently the normalized margin of the classical value over the upper bound \(G/d^3-[L]\) is at least
\[
 \frac7{9216}-\frac1{32d^2}+\frac{x^2}{20}-\frac{3|x|}{20d}
 \ \ge\ \frac7{9216}-\frac{1/32+9/80}{16^2}>\frac1{6000}.
\]
Here \(5/48+1/(24(1-9/(4d^2)))<3/20\) for \(d\ge16\). This proves the large-depth part uniformly.

### 7.4. The remaining 15 intervals by coupling three degrees

Use \(A=A_N,\ B=A_{N+1},\ C=A_{N+2}\), and let \(p,q,r,s=u_{N-1},u_N,u_{N+1},u_{N+2}\) in that order. For fixed \(\ell<N\), set \(a=1+x,\ b=1-x,\ c=3-x+2/d\), and let \(e_\ell(x)\) be the positive part of the largest eigenvalue of
\[
               a|A\rangle\langle A|-b|B\rangle\langle B|-c|C\rangle\langle C|.
\]
As before there is at most one positive eigenvalue. Set \(A_0=1+p+q,\ B_0=1+q+r,\ C_0=1+r+s\), the three squared norms. The off-diagonal inner products in the order \(AB,BC,AC\) are \(-2\sqrt q,-2\sqrt r,\sqrt{qr}\). For \(t>0\), \(e_\ell(x)\le t\) holds exactly when
\[
 (t-aA_0)((t+bB_0)(t+cC_0)-4bcr)
 +4abq(t+cC_0)+acqr(t+bB_0)-8abcqr\ \ge0 .
\]
Indeed the determinant of \(tI\) minus the operator on the three-dimensional span is the displayed cubic, by multiplying the signed diagonal coefficient matrix by the Gram matrix. The vectors are independent, as each has a new highest nonzero degree. The other eigenvalues are nonpositive, proving the sign criterion.

It follows from (20a), treating all other terms separately, that the trial sum divided by \(d^3\) is at most
\[
 U_N(x)=G/d^3+d^{-2}\sum_{\ell=0}^{N-1}(2\ell+1)(e_\ell(x)-a A_0).
\]
This is convex in \(x\), since the top positive eigenvalue is a supremum of affine functions including zero. The verifier takes \(x=j/8,\ -8\le j\le8\), and \(1\le N\le15\). At each point it upper bounds \(e_\ell\) by twelve bisections starting with \([0,3]\), using the rational cubic above. The initial bound follows from \(a A_0\le3\). For all 255 endpoints the classical value divided by \(d^3\), rounded down using the lower square root for \(\sqrt\lambda\), exceeds this upper bound for \(U_N\) by more than \(1/200\). The second derivative of the classical expression in \(x\) is \((5/8)\sqrt{1+x/d}<1\), so the linear interpolation error on an interval of length \(1/8\) is at most \(1/512\), by comparison to a quadratic with second derivative one. This proves strict positivity between endpoints. The finite-family argument and passage to the trace from Section 5 prove (20).

### 7.5. Bounds for general radial wells

There is a second use of the angular variable that works without the special shape in (20). I first give simpler bounds here. Appendix G builds on them to treat the full trace with factor below \(1.095\) at every depth. Write \(V(x)=v(|x|)\), \(0\le V\in L^{5/2}\). Let \(E\) be the negative trace, \(E_0\) its contribution on the rotationally invariant subspace (the s-wave), and
\[
  \mathcal L=L_{1,3}^{\rm cl}\int V^{5/2}
          =\frac4{15\pi}\int_0^\infty r^2 v(r)^{5/2}\,dr .
\]
Then
\[
 \boxed{\quad E_0\le 1.0484\,\mathcal L,\qquad
 E\le \min\{\mathcal L+5E_0/8,\ 1.02\,\mathcal L+0.43 E_0\}.\quad}        \tag{20b}
\]
In particular the trace on the orthogonal complement of the s-wave is bounded by the classical expression. The \(1.0484\) factor, sharpened to \(0.9299\) in Appendix I, applies to the **full trace** whenever no higher angular channel is occupied. Sufficient conditions for this are \(r^2v(r)\le9/4\) almost everywhere or \(\int r v(r)\,dr\le3\). A different sufficient condition for the full factor \(1.10\), allowing all angular channels, is
\[
             \int_0^\infty r^2 v(r)^{5/2}\,dr
                   \ge 16\int_0^\infty v(r)^{3/2}\,dr .                  \tag{20c}
\]
For example, the well of height \(48\) on the unit ball satisfies (20c) with equality.

Here is the proof. In the harmonics \(Y_{\ell j}\) from Section 7.2 use functions \(u(r)Y_{\ell j}/r\). Each radial form has norm \(\int |u|^2dr\) and kinetic energy
\[
  T(u)+\ell(\ell+1)A(u),\qquad
  T(u)=\int |u'|^2,\quad A(u)=\int |u|^2/r^2 .
\]
All single-variable integrals in this section are on the positive half-line. The identity follows by integrating the cross term of \(|u'-u/r|^2\). Smooth functions supported away from the origin suffice. Indeed, first cut off a smooth test inside radius \(\varepsilon\), using a smooth transition up to \(2\varepsilon\) with derivative bounded by a fixed constant times \(1/\varepsilon\). The squared gradient error tends to zero since the volume is \(O(\varepsilon^3)\). On an annulus the spherical expansion converges in form norm by Parseval applied to the function, its radial derivative and its angular Laplacian. This gives a form core and hence the orthogonal sum of the radial operators. For the potential pass by the form continuity of Section 5. Thus \(E\) is the sum over \(\ell\) with multiplicities \(2\ell+1\) of the radial negative traces. For the bounds below it suffices to take finite radial orthonormal families, smooth with compact support in \((0,\infty)\), in finitely many channels, then take suprema as in Section 5. The same family can be repeated in every copy of a channel, since the operators are identical there.

Write \(P_\ell\) for the radial projection in each channel. Denote the sums of \(T,A\) over its family by \(T_\ell,A_\ell\). Change variable to \(y=2\sqrt r\) and replace \(u(r)\) by \(\widetilde u(y)=r^{-1/4}u(r)\). Let \(D_\ell\) be the sum of the outer products of these transformed functions in \(L^2(dy)\) and \(C_\ell=\operatorname{Tr}D_\ell^2\). Direct integration gives
\[
  \int |\partial_y\widetilde u|^2\,dy=T(u)-\tfrac3{16} A(u),\qquad
  \int r v(r)|\widetilde u|^2dy=\int v|u|^2dr .
\]
The cross traces are sums of squared overlaps \(|\langle u_i,r^{-1}u_j\rangle|^2\) of the original radial functions. Bessel gives
\(\operatorname{Tr} D_\ell D_k\le\min(A_\ell,A_k)\), including \(C_\ell\le A_\ell\).

A stronger bound for a single channel, valid for \(h>c>0\), is
\[
                   h C_\ell\le c A_\ell+(h-c)^2T_\ell/h .                 \tag{20d}
\]
To see it, diagonalize the compression of \(1/r\) to \(P_\ell\). For each normalized eigenvector \(u\) put \(m=\int |u|^2/r\). The square of \(u'-a u/r+a m u\) integrates to \(T+a(a-1)A-a^2m^2\). Take \(a=h/(h-c)\), multiply by \((h-c)^2/h\), and sum. The sum of \(m^2\) is \(C_\ell\), as required.

Assign the s-wave a multiplicity \(d_0=\delta\) in the trace and leave \(d_\ell=2\ell+1\) for \(\ell\ge1\). These multiplicities may be nonintegral weights. Put \(D=\sum d_\ell D_\ell\), \(c=3/16\). We will use the budget
\[
  \frac b2\operatorname{Tr}D^2
       \le\sum_\ell d_\ell\big[(g-1)T_\ell+
                                (c+g\ell(\ell+1))A_\ell\big].            \tag{20e}
\]
For the choices \(b=g=1,\ \delta=3/8\) and \(b=g=(51/50)^2,\ \delta=57/100\), charge each cross trace for \(k<\ell\) to \(A_\ell\). For \(\ell\ge1\) the total charge including the diagonal, divided by \(d_\ell\), is at most
\(b(\sum_{k<\ell}d_k+d_\ell/2)A_\ell=b(\ell(\ell+1)+\delta-1/2)A_\ell\).
This is within budget since \(b(\delta-1/2)\le c\). For the s-wave use \(h=b\delta/2\), which equals \(c\) in the first case. In the second case \(h>c\) and \((h-c)^2/h<g-1\), so use (20d). To treat **only** the s-wave take \(\delta=1,\ b=11/4,\ h=b/2,\ g=1+(h-c)^2/h\). Then (20e) is (20d).

For each choice the weighted sum of radial spectral trials multiplied by \(g\) is at most
\[
   \operatorname{Tr}\big[(g r v(r)+\partial_y^2)D\big]
                          -\frac b2\operatorname{Tr}D^2
       \le \frac{L_{2,1}^{\rm cl}}{2b}
                    \int (g r v(r))^{5/2}\,dy
       =\frac{g^{5/2}}b\,\mathcal L .
\]
The first term means a sum of form expectations. The bound is (16) and scalar square completion in the eigenvectors of \(D\), extending the transformed functions and potential by zero to the line. The new potential is in \(L^{5/2}(dy)\), and truncation in height and support justifies (16) by convergence on the fixed smooth tests. Divide by \(g\). The first two choices give factors \(1,1.02\), and the last gives \(g^{3/2}/b<1.0484\). Taking suprema proves (20b).

For the first low-channel criterion use \(T\ge A/4\) by integrating \(|u'-u/(2r)|^2\). For the second, the energies on \((0,R)\) and \((R,\infty)\) in channel \(\ell\) sum to at least \((2\ell+1)|u(R)|^2/R\), by the two derivative squares with multipliers \(-(\ell+1)/r\) on the left and \(\ell/r\) on the right. Integrate the resulting pointwise bound on \(|u(R)|^2\) against \(v(R)\) to exclude negative forms for \(\ell\ge1\). Finally the one-dimensional estimate (4) and its scalar dual give \(E_0\le4/(3\sqrt3\pi)\int v^{3/2}\) by zero extension. Under (20c) this gives \(E\le(1.02+0.43\cdot5/(16\sqrt3))\mathcal L\le 1.10\mathcal L\). None of these radial arguments assumes an ordering of eigenvectors across channels.

## 8. Quantitative limits of the methods tested

### 8.1. Limits of separate line bounds and the plane square

Suppose the averaged inequality (3) is obtained only by averaging a bound \(T\ge\kappa B\) valid on *each line*, with arbitrary fiber. Then the steps from (14) through (16) return \(1/(2\kappa)\). Any scalar test on the line forces that method to return at least \(B/(2T)\). The extra whole-plane square in this report is outside that restriction. This is a lower bound on the best possible *output of those steps*. It gives no lower bound for the actual three-dimensional constant.

Use \(u=\sum_{i=0}^8 c_i e^{-\beta_i x^2}\), \(\beta_i=2^i\), with
\[
 c=(75541,303588,627323,818307,985079,1000000,817942,381759,68714).
\]
For \(s=\beta_i+\beta_j\), sum \(d_s=\sum c_i c_j/\sqrt{s}\) and \(t_s=\sum 2\beta_i\beta_j c_i c_j/s^{3/2}\) over the ordered pairs giving that \(s\). Before normalization, mass and kinetic energy are \(\sqrt\pi\sum d_s,\sqrt\pi\sum t_s\). After normalization \(F(k)=\sum d_s e^{-k^2/(4s)}/\sum d_s\). The Fourier transform follows by completing the Gaussian integral, or by differentiating it in \(k\) and integrating by parts. Thus
\[
 \frac{B}{2T}=\frac{\sum_{s,t}d_s d_t\,2st/(s+t)}
                        {2(\sum d_s)(\sum t_s)}
          >1.1314672.                                                       \tag{21}
\]
The trial is admissible by multiplying by smooth expanding cutoffs and normalizing. This converges in \(H^1\) for the function and for its square, so the weighted Fourier integral converges by Plancherel and \(k\le1+k^2\). Even a sharp solution of the weighted line inequality cannot give \(1.10\) by this reduction.

The linear choice \(h(r)=a r\) in (5)–(6) gives \(T\ge aB-a^2H/2\). Using (4) to eliminate \(H\) gives \(T/B\ge a/(1+4a^2/3)\), maximized at \(a=\sqrt3/2\). Its output is exactly \(2/\sqrt3\). This is why the nonlinear choice in (2) matters.

For this particular obstruction we recall the simpler full-plane test. In two dimensions, keeping exactly the first angular harmonic in (9e) gives
\[
 \bar T\ge \tau\bar B-\tfrac12\tau^2\sum_i\mathcal J(r_i),\qquad
 \mathcal J(r)=\frac{2}{3\pi^2}\iint
   \frac{\sin^2\phi}{|k-l|^2}r(k)r(l)r(k-l)\,dk\,dl .                         \tag{9a}
\]
Indeed \(P_1\) has kernel \(2\cos\phi\) with probability measure on the circle. Expanding \(2\|P_1 Z\|^2\) by the calculation before (9g) produces the scalar coefficient \(k\cdot l/(\pi^2 |k|^2 |l|^2)\). Cyclic averaging gives the nonnegative weight above, since bringing the three terms to denominator \(3\pi^2 |k|^2 |l|^2 |k-l|^2\) gives numerator \(2(|k|^2|l|^2-(k\cdot l)^2)\). Now use (9c).

One can also test the **combined** line and plane method. Consider the following relaxation at the level of (3). Keep the scalar radial transform of a positive mass-one plane density. Allow an unknown isotropic directional energy \(E\). Require all inequalities \(E\ge L(F_e)\) depending only on the line transform \(F_e(k)=F(ke)\) that are valid for normalized scalar Schwartz functions on a line. Require also (9a) with \(\bar T=E\) for every real \(\tau\). Make no further demand that the energy be realized by a single plane orbital. This relaxation includes all the line tests (4)–(6) and the unrefined estimate (9a). It omits the extra inequalities (9d)–(9g). The line squares apply to Schwartz functions by the same integration argument, and (4) by approximation. The following explicit data satisfy all those requirements.

In the notation of (21) take three modes with \(\beta=(1,3.34,10)\) and coefficients \((25,43,24)\). Write \(h_s=d_s/\sum d_s,\ T_*=\sum t_s/\sum d_s\). Use
\[
 F(k)=\sum_s h_s e^{-|k|^2/(4s)},\qquad
 Q(x)=\sum_s h_s \frac{s}{\pi} e^{-s|x|^2},\qquad
 B_*=\sum_{s,t}h_s h_t\,\frac{2st}{s+t}.
\]
Thus \(Q\) is a positive plane density with this transform, \(\bar B=B_*\), and every line transform comes from the same normalized one-dimensional Gaussian sum. Every permitted \(L(F_e)\) is at most \(T_*\). Since \(F\) is scalar and positive, (9c) costs nothing in the field integral. The field \(2\mathbb E_e e N_e\) is \((i\pi)^{-1}\int e^{ik\cdot x}k |k|^{-2}F(k)dk\) by polar coordinates, and its squared norm integrated against \(Q\) gives \(\mathcal J(F)\). It equals
\[
 \frac{2x}{|x|^2}\sum_s h_s(1-e^{-s|x|^2}).
\]
Indeed it is orthogonally equivariant, smooth, and has divergence \(4\pi Q\) by Fourier inversion. Integrating the divergence over a disk gives the expression. Integrate its square against \(Q\), with \(z=|x|^2\), to find
\[
 {\cal J}(F)=4\sum_{s,t,w}h_s h_t h_w\,s
                \log\frac{(s+t)(s+w)}{s(s+t+w)} .
\]
Here \(\int_0^\infty e^{-sz}(1-e^{-tz})(1-e^{-wz})\,dz/z\) gives the logarithm by writing \((1-e^{-tz})/z=\int_0^t e^{-vz}\,dv\). Maximization of (9a) over \(\tau\) yields \(B_*^2/(2{\cal J}(F))\). Hence \(E=\max(T_*, B_*^2/(2{\cal J}(F)))\) is allowed, and
\[
 1.1063 < \frac{B_*}{2T_*} < \frac{{\cal J}(F)}{B_*}<1.1064.
\]
Even the best constant deduced from these constraints alone, followed by (14)–(16) without Sections 4.1–4.4, must therefore return at least \(B_* /(2E)>1.1063\). To reach \(1.10\) one needs a further constraint, a different field or a different lift. The chosen value of \(E\) is a test of the relaxation only. There is no assertion that a plane state has that energy.

### 8.2. The higher-moment calculation

The sharp \(3/2\) moment gives a tempting factor below \(1.10\) for very flat densities. For a finite smooth scalar orthonormal family in dimension three let \(N\) be its size and \(\rho\) its density. The precise consequence is
\[
  T\ge\frac{(\int\rho^{3/2})^{4/3}}{4N^{1/3}(1/(64\pi))^{2/3}} .          \tag{22}
\]
To see this directly, (15) holds with any Hilbert-space fiber if the last integral uses the trace of the squared matrix density. The identical expansion proves it. In dimension \(d\), use this along one axis with weights \(\sqrt{(b_i)_+}\), where \(b_i=\int V|u_i|^2-\int|\nabla u_i|^2\). At each slice diagonalize the resulting positive transverse density on its range, as after (16). For its eigenvalues \(r_j\) and the form expectations \(e_j\) on the transverse eigenvectors, the resulting expression is bounded pointwise by
\(\sum_j(3r_je_j/2-3r_j^2)\le(3/16)\sum_j(e_j)_+^2\).
In dimension two the transverse bound (16) therefore gives \((3/16)L_{2,1}^{\rm cl}\int V_+^{5/2}\) for the sum of the \(3/2\) powers. Shifting \(V\) by \(t\) and integrating in \(dt/\sqrt t\) gives the two-dimensional moment-2 coefficient \(L_{2,1}^{\rm cl}L_{5/2,1}^{\rm cl}\), with \(L_{5/2,1}^{\rm cl}=5/32\) by the cosine recurrence. All steps use only finite form sums and the positive part of the potential in the last scalar completion, so this also applies to the bounded signed shifts of compactly supported nonnegative \(V\). In dimension three the same slice proof now gives \(\sum_i(b_i)_+^{3/2}\le (1/(64\pi))\int V^3\). Hölder bounds \(\sum b_i\) by \(N^{1/3}\) times this right side to power \(2/3\). Set \(V=t\sqrt\rho\) and maximize the resulting quadratic in \(t\) to obtain (22).

Comparing the coefficient of \(\int\rho^{5/3}\) in (22) with the classical kinetic one gives the effective spectral ratio
\[
 \frac{3\pi}4(3/5)^{3/2}
 \left(\frac{N^{1/3}\int\rho^{5/3}}{(\int\rho^{3/2})^{4/3}}\right)^{3/2}.
\]
The prefactor lies in \((1.09506,1.09507)\). Hölder makes the parenthesis at least one, with equality for constant density on its support. The parenthesis is unbounded on actual test families. Keep one fixed normalized smooth orbital and add \(N-1\) mutually disjoint normalized translates of a dilation of it by a linear factor \(N^2\), away from the first. The contributions of these added orbitals to the two power integrals are \(O(N^{-3})\) and \(O(N^{-2})\), respectively. Thus (22) cannot be used with the prefactor alone.

### 8.3. Why the standard localization argument does not fix (22)

For a smooth real partition \(\sum_\nu f_\nu^2=1\) with finitely many terms, expansion gives
\[
 \sum_{\nu,i}\|\nabla(f_\nu u_i)\|^2=T+\int\rho\sum_\nu|\nabla f_\nu|^2.
\]
The \(f_\nu u_i\) are also generally no longer orthonormal. The extra kinetic term occurs on the wrong side for a lower bound on \(T\). For example \(f_1=\sin(kx_1), f_2=\cos(kx_1)\) adds \(k^2 N\). No estimate here absorbs this term while retaining the prefactor. Section 4.3 instead uses weighted forms with an explicit derivative cost and Section 4.2 supplies the compensating positive term. The earlier threshold-difference proof in the problem statement has a conditional intermediate \(23/20\). Inequality (16h) gets below that number unconditionally by another argument.

### 8.4. The direct Coulomb field in three dimensions

A different test would target the desired power without going through the plane. For a finite scalar orthonormal family on \(\mathbb R^3\), write \(Q=UU^*\), \(\rho=\operatorname{tr}Q\) and \(I=\int\rho^{5/3}\). Consider
\[
 M(x)=\frac{1}{4\pi}\int\frac{x-y}{|x-y|^3}\rho(y)^{-1/3}Q(y)\,dy,
 \qquad J=\int\operatorname{tr} Q \sum_j M_j^2.
\]
Use zero at \(\rho=0\). For smooth compactly supported orbitals the source is continuous and bounded by \(\rho^{2/3}\) in operator norm. The field is bounded by local integrability and compact support of the source. Its distributional divergence is the source, by the divergence theorem applied outside small balls and the unit flux through each sphere. Testing against smooth \(Q\) in the derivative squares gives
\[
 T\ge a I-a^2 J\qquad (a\in\mathbb R),
\]
since \(Q^2=\rho Q\). Thus a universal \(J\le c I\) in this argument would give the factor \((4K_3^{\rm cl}c)^{3/2}\).

There is an obstruction even for one scalar orbital. Set \(\rho=A(1-|x|^2)_+^3\), \(A=(4\pi m)^{-1}\), \(m=\int_0^1 r^2(1-r^2)^3\,dr=16/315\). The function \(\sqrt\rho\) is compactly supported and \(C^1\). Mollification and normalization approximate it in \(H^1\) and uniformly on common compact support, hence the sources converge uniformly and so do the fields by the same kernel bound. On \(0<r<1\) the radial component of \(M\) is
\[
 A^{2/3}(r/3-2r^3/5+r^5/7)
\]
by integrating the source over the ball. Put \(p=\int_0^1r^2(1-r^2)^5\,dr=256/9009\) and
\[
 j=\int_0^1r^2(1-r^2)^3(r/3-2r^3/5+r^5/7)^2\,dr
    =\frac{1573888}{2546168625}.
\]
Thus \(J/I=A^{2/3}j/p\). The squared factor from the best possible \(c\) in this route is at least
\[
 (4K_3^{\rm cl}J/I)^3
 =\pi^2\,\frac{285872833497996}{2303592470703125}.
\]
The square root lies between \(1.1067\) and \(1.1068\). The test excludes \(1.10\) from this one-field estimate. It is consistent with the much stronger one-state result (19), which uses other information.

### 8.5. A three-dimensional exchange estimate and its obstruction

A direct alternative to (14) is an estimate on
\[
 D=\iint \frac{\operatorname{tr} Q(x)Q(y)}{|x-y|^2}\,dx\,dy
\]
for the three-dimensional row Gram matrix. All formulas here first concern smooth compactly supported orthonormal families. The sign of the integrand is nonnegative by the squared Hilbert–Schmidt norm of \(U(x)^*U(y)\). Average over all directions \(e\) on the unit sphere with probability measure. At each transverse base point \(w\in e^\perp\), let \(S_{w,e}\) be the line density operator used after (16). Expanding the trace of the square and using \(y=x+te\) gives
\[
 D=2\pi\,\mathbb E_e\int_{e^\perp}\operatorname{tr} S_{w,e}^2\,dw .
\]
Indeed the \(t\)-integral extends over both signs and \(dy/|x-y|^2=dt\,d\sigma(e)\) on \(t>0\). The averaged kinetic energy perpendicular to \(e\) is \(2T/3\), where \(T\) is the three-dimensional kinetic energy. Consequently \(D\le (2R/3)T\) would suffice for the final factor \(R\), by performing the last-line completion and (16) and then averaging. This method **can** distinguish three dimensions from two.

Let \(q_e(t)=\int_{e^\perp}Q(te+w)\,dw\). In the notation of (4), set \(H=(2\pi^2/3)\,\mathbb E_e\int\operatorname{tr}q_e^3\). Alongside this constraint use the vector field
\[
 M(x)=\int\frac{x-y}{|x-y|^2}Q(y)\,dy,\qquad J=6\int\operatorname{tr}Q\sum_j M_j^2.
\]
The divergence of \(x/|x|^2\) is \(1/|x|^2\) distributionally in three dimensions. The flux through a shrinking sphere tends to zero, so there is no atom. Local integrability and compact support justify convolution and testing. The derivative square with \(3aM\), divided by three, and (4) give
\[
              T/3\ge aD-a^2 J/2\quad(a\in\mathbb R),
              \qquad T/3\ge 3H/8.                                        \tag{23}
\]
Suppose a proof of the exchange estimate uses just these constraints on an unknown \(T/3\) and relations between the three functionals that hold for all admissible \(Q\). A scalar density with these values allows the relaxed energy \(\max(D^2/(2J),3H/8)\). The smallest output this argument can yield is at least \(\min(J/D,4D/(3H))\) for any such test.

Take the mass-one radial density \(Q(x)=g(|x|)/(4\pi m)\), with \(g(r)=(1-r^6)_+^4\), \(m=\int_0^1r^2g(r)\,dr=128/945\). Its square root is \(C^1\) and compactly supported. Smooth normalized approximations converge uniformly on common compact support. The quantities \(D,H,J\) converge by local integrability of the kernels and uniform convergence of the marginals. Write \(d\mu(r)=r^2g(r)\,dr/m\) and let \(r,s\) be independent with this law. Angular integration gives
\[
 K(r,s)=\frac{1}{2rs}\log\frac{r+s}{|r-s|},\quad D=\mathbb E K(r,s),
 \quad M(x)=\frac{x}{r} f(r),\qquad
 f(r)=\mathbb E_s\frac{1+(r^2-s^2)K(r,s)}{2r}.
\]
Indeed the angular cosine is uniform on \([-1,1]\), and twice \(x\cdot(x-y)\) equals \(|x-y|^2+r^2-s^2\). Thus \(J=6\int f^2\,d\mu\). The common marginal is \(q(t)=\int_{|t|}^1 r g(r)\,dr/(2m)\) for \(|t|<1\), zero elsewhere. Hence \(H=(4\pi^2/3)\int_0^1 q(t)^3 dt\).

For positive even integers \(u,v\) one has
\[
 \int_0^1\!\!\int_0^1 r^u s^v K(r,s)\,dr\,ds
 =\frac{L_{u-1}+L_{v-1}}{2(u+v)},\qquad
 L_{2n-1}=\frac1n\sum_{j=0}^{n-1}\frac1{2j+1}.
\]
Split at \(r=s\) and substitute the smaller variable divided by the larger. The remaining logarithmic moment \(\int_0^1 t^{2n-1}\log((1+t)/(1-t))\,dt\) is the displayed \(L_{2n-1}\), by the nonnegative odd power series and telescoping. This gives rational integrals despite the logarithmic diagonal.

For \(0\le i,j<5\), form \(v_i=\int f(r)r^{2i+1}\,d\mu\), \(G_{ij}=\int r^{2i+2j+2}\,d\mu\). The polynomial Gram matrix is positive definite since a nonzero polynomial cannot vanish on an interval. Projection onto these five monomials gives \(J\ge 6v^T G^{-1}v\). The exact calculations yield
\[
 1.1403 < \frac{6v^T G^{-1}v}{D}<1.1404,\qquad
 1.1411<\frac{4D}{3H}<1.1412.
\]
Thus (23) by itself cannot reach \(1.14\). As in Section 8.1 this example only obstructs a relaxation. The true kinetic energy of the scalar orbital is not replaced by the relaxed energy in any Lieb–Thirring claim.

### 8.6. A sharpness check on both terms of the last-line method

Here is an upper bound on the best possible constant in (16a) that holds in **all** matrix sizes. Take \(b=1\) and set
\[
 R=(3\pi/2)^{1/3},\qquad f(p)=(R^2-p^2)_+/(2\pi).
\]
Then \(\int f=1,\ \int p^2 f=R^2/5,\ 2\pi\int f^2=4R^2/5\). Approximate \(f\,dp\) by finite probability measures \(\sum_j w_j\delta_{p_j}\) on the same interval, by placing each subinterval's mass at its midpoint. For a nonnegative nonzero smooth compactly supported function \(\chi\), put
\[
  v_j(y)=\sqrt{w_j}e^{ip_jy},\qquad B(y)=\chi(y/L) v(y)v(y)^*.
\]
We have \(\int\operatorname{tr} B^2=L\int\chi^2\). The derivative cost divided by this quantity is
\(L^{-2}\int|\chi'|^2/\int\chi^2+2\operatorname{Var}_{w}(p_j)\), by differentiation entry by entry. For the mass cost, first refine the probability measures at fixed \(L\). The scalar products of the unit vectors converge to the Fourier integral of \(f\) at the difference of the arguments. These products are bounded by one and the window is compactly supported. Thus the normalized mass cost tends to
\[
  \int_{\mathbb R}|\widehat f(r)|^2
       \frac{\int\chi(t)\chi(t+r/L)\,dt}{\int\chi^2}\,dr .
\]
Next let \(L\to\infty\). The quotient is at most one by Cauchy–Schwarz and tends to one by translation continuity. Plancherel and dominated convergence give the limit \(2\pi\int f^2\). This proves the upper bound
\[
           \kappa_{\rm best}\le \kappa_*=\tfrac65(3\pi/2)^{2/3},
      \qquad 1<\kappa_*/\kappa<1.00014.
\]
The two limits in this order produce finite-dimensional tests to any prescribed accuracy.

The derivative gain in (16c) also has a scalar obstruction. If its coefficient \(1/9\) is replaced by \(\eta\) while retaining \(\kappa\), let \(b=1\) and take \(\rho=(2M/\pi)\operatorname{sech}^3 z,\ u=\sqrt\rho\). This trial follows from smooth cutoff approximation by exponential decay. Then \(T=9M/16\) and \(\int\rho^{5/3}=P M^{5/3}\), where \(P=(3\pi/8)(2/\pi)^{5/3}\), using the integrals in the audit below. With \(t=M^{1/3}=2\kappa P/3\), (16c) requires
\[
   1-\eta\ge \frac{16}{9}\left(\frac{\kappa P}2t^2-\frac12 t^3\right)
           =\frac{2\kappa^3}{9\pi^2},\qquad \eta<0.137.
\]
Thus simply sharpening the last-line matrix constant or its gradient correction has limited scope. These examples test that method, without implying a lower bound above one for \(R_{1,3}\).

### 8.7. A direct three-dimensional test using distances along lines

The polar Jacobian in three dimensions suggests a different use of the line argument in (16a). Consider the proposed matrix Nash inequality
\[
 \int\operatorname{tr}(B')^2
    +b\iint |y-z|^2\operatorname{tr}B(y)B(z)\,dy\,dz
                 \ge k(b)\int\operatorname{tr} B^2,\qquad b\ge0.            \tag{24}
\]
Suppose it is to hold for all smooth compactly supported positive rank-at-most-one matrix functions and all finite sizes. With \(a=(10/7)^{1/3}\), it necessarily satisfies
\[
                     k(b)-3\pi b\ \le\ 2a^2/7 .
\]
Indeed use the construction of Section 8.6 for \(f(p)=(15/(16a))(1-p^2/a^2)_+^2\). Its mass is 1, its variance is \(a^2/7\) and \(\int |f'|^2=15/(7a^3)=3/2\). These identities follow by integrating the polynomials. The normalized mass cost in (24) now has the extra squared distance. At fixed window length the first limit still has a bounded integrand on the product of the two compact supports. For the second limit, the integrable majorant for the difference variable is \(r^2|\widehat f(r)|^2\), with integral \(2\pi\int |f'|^2=3\pi\) by Plancherel. This proves the claimed constraint, including for a supremum over \(b\).

Here is why these numbers are relevant to the attempted reduction. Write \(A=(6\pi^2\rho)^{1/3}\), \(v=u/\sqrt\rho\) where \(\rho>0\). On a line in direction \(e\), change the coordinate by \(dy=A\,ds\) and use \(B=A^2 vv^*\). For the derivative calculation, on the positive set
\[
 \frac{\operatorname{tr}(\partial_y B)^2\,dy}{6\pi^2\,ds}
 \le 2|\partial_e u|^2-\frac29|\partial_e\sqrt\rho|^2,\qquad
 \operatorname{tr} B^2\,dy=6\pi^2 A^2\rho\,ds .
\]
This is the computation of Section 4.2 with a different scale. If one formally uses the endpoint distance \(A(x)|x-z|\) for the distance in \(y\) on a ray starting at \(x\), then the mass term averaged over directions and integrated over all base points becomes
\[
 \frac{(6\pi^2)^2}{2\pi}
 \iint A(x)^2\operatorname{tr}Q(x)Q(z)\,dx\,dz
       = 3\pi\int 6\pi^2 A^2\rho .
\]
Here \(Q=u u^*\), \(\int Q=I\), and the factor \(1/(2\pi)\) counts both orientations as in Section 8.5. This endpoint prescription is exact on constant-speed segments. The actual distance is the integral of \(A\) along the segment, so the prescription alone gives no inequality for variable densities.

Even granting that mass budget and dropping the gradient term, the proposed proof would need \(k(b)-3\pi b\ge2/5\) for the classical bound, since the mean of \(2|\partial_e u|^2\) is \(2|\nabla u|^2/3\). Its output could be no better than the factor
\[
             \left(\frac{2/5}{2a^2/7}\right)^{3/2}
                =\frac7{10}(7/5)^{3/2}>1.1595 .
\]
This is an obstruction to the line inequality with just the squared-distance moment. It does not impose that factor on arguments using the joint behavior in multiple directions.

## Adversarial Audit

### Dimension and stress tests

* **One dimension.** On the line there is no polar Jacobian \(k\) relating \(B\) to \(\int Q^2\), and the desired kinetic power is three. The bound being used there is exactly (4). For \(S=\operatorname{sech}x\), put \(I_m=\int S^m\). Then \(I_1=\pi,\ I_2=2,\ I_{m+2}=m I_m/(m+1)\), by \(e^x,\tanh x\) and integration of \((S^m\tanh x)'\). For \(V=3S^2/4\), \(u=\sqrt{S/\pi}\) is normalized with \(T=1/8=(\pi^2/4)\int |u|^6\) and eigenvalue \(-1/4\). The Legendre transform of (4) gives \(4/(3\sqrt3\pi)\int V^{3/2}=1/4\). Independent orthogonal fiber copies preserve equality with arbitrary multiplicity.
* **Two dimensions.** The proof does apply there. It gives the \(1.14291\) upper factor, above the single-state obstruction. Given \(u(x)=\sum_{j=0}^9 c_j e^{-\beta_j|x|^2}\), take \(\beta_j=2^{j-4}\) and
\[
 (c_j)=(85868,588361,1631740,2632469,2949328,1774159,335721,1220,1412,-278).
\]
  In units of \(\pi\), mass, kinetic and fourth-power integrals are
\[
 m=\sum\frac{c_ic_j}{\beta_i+\beta_j},\qquad
 t=\sum\frac{4c_ic_j\beta_i\beta_j}{(\beta_i+\beta_j)^2},\qquad
 p=\sum\frac{c_ic_jc_kc_l}{\beta_i+\beta_j+\beta_k+\beta_l},
\]
  by radial Gaussian integration over all ordered tuples. The one-state ratio \(2p/(mt)\) lies between \(1.0739664\) and \(1.0739666\). This is an exact trial near the Townes value. The rounded display \(1.07397\) in the brief should not be used as a strict certified lower bound. For a single Gaussian the ratio is one. The additional gain in (16h) uses the line density with a quadratic trace penalty supplied by the two-dimensional kinetic estimate. The angular sign test also changes, since in (9f) the eigenvalue at frequency 3 on the circle is negative. In a lift from a single coordinate the trace penalty is cubic, and it cannot pay for (16c). Also the coefficient and gradient cost of (16g) come from a three-axis computation.
* **Three dimensions.** For \(u=(1+|x|^2)^{-3}\) the mass, kinetic and \(10/3\) power integrals in units of \(\pi^2\) are \(m=A_6,\ t=36(A_7-A_8),\ p=A_{10}\). The squared trial ratio is \((3/5)^3\,36p^3/(t^3m^2)=2924207/3429216\), with root in \((0.92,0.93)\), consistent with (19). Each one-state trial corresponds to a potential proportional to \(|u|^{4/d}\) by pointwise duality. Large cubes give the different many-state limit one proved in Section 5.
* **A nonconstant three-dimensional potential.** Take \(V(x,y,z)=\mathbf1_\Omega(x,y)\,2S(z)^2\) on any bounded square of positive area. The last line has eigenvalue \(-1\), with normalized vector \(S/\sqrt2\), \(T=1/3\), and equality in (15) with weight one. For both sech examples, if \(0<\nu\le1\) and \(D=\partial_x+\nu\tanh x\), the operator for \(\nu(\nu+1)S^2\) is \(D^*D-\nu^2\) and \(DD^*-\nu^2=-\partial^2+\nu(1-\nu)S^2\ge0\). The kernel of \(D\) is the span of \(S^\nu\). The closed operator \(D\) on \(H^1\) has these factorizations on \(H^2\) by bounded smooth coefficients. Its polar decomposition identifies the positive spectral parts of \(D^*D\) and \(DD^*\), excluding other negative spectrum of the shifted operator. Hence on every finite orthonormal family the sum of squared positive form expectations along that line is at most 1, by Bessel and the bound of each expectation by the squared ground-state overlap. Repeating (14) with this last bound gives \(R_\perp/(L_{2,1}^{\rm cl} 2^{5/2} I_5)=5R_\perp/(4\sqrt2)<1.011\) for the ratio on this potential. All line data are explicit and measurable. The same form approximation as in Section 5 handles arbitrary tests.

* **Radial limits.** In (I2) the power is \(1+2/d\) and the linear contribution in (I3) is \((d-2)F\). The numerical certificate in (I5) uses the positive linear term at \(d=3\). At \(d=2\) it disappears, and I.5 yields the exact one-state radial ratio, at least the Gaussian-sum value given here. At \(d=1\) the power would be three, which the quadratic matrix comparison (I4) cannot dominate. The three-dimensional compact trial in I.4 comes within \(0.0015\) of the upper bound in I.1. In Appendix G all angular multiplicities are retained. The nonconstant \(f\) used in (G4) is differentiated only through its primitive. In Appendix H the special first channel uses the zeros of \(\cos x\), counting the first root as \(\pi/2\), and the large-depth comparison retains the exterior correction.

* **All-depth spherical well.** Section 7 tests the true spectral upper bound and supplies explicit smooth trials with unbounded rank approaching the classical ratio. The dimension enters through the multiplicity \(n^2\), the curvature shift \(3/4\) and the weights \(2\ell+1\). These identities do not persist in dimensions one and two.

### Trace, Fourier and matrix traps

* The classical phase-space cell is \((2\pi)^d\), the three-dimensional momentum ball of radius one has state density \(1/(6\pi^2)\), and \(1/(8\pi)\) times \(8/(15\pi)\) is \(1/(15\pi^2)\). The forward transform has no factors of \(2\pi\). In (6) the diagonal \(s=t\) in the mixed products has two-dimensional measure zero. In (4) there are six frequency sectors. In (9a) the factor in front of the symmetric triangle integral is \(2/(3\pi^2)\), with ordinary Lebesgue measure on both vectors. The verifier checks the cyclic area identity on 2256 integer pairs in \([-3,3]^2\) and the side-length substitution on a rational grid. For the disk calculation it tests symmetry, two disjoint disks and the case where a large disk contains the unit disk. In (9g) the two coefficients are \(1/(6\pi)\) and \(1/(12\pi^2)\), both leading to \(2\,dp\,d\phi/\sin\phi\) for the acute angles in (12a). The frequency count tests include the angular polynomial comparison and the constant \(\log 2\). In (14) the angular integral is a probability average and the kinetic average is \(T_{xy}/2\). All internal matrices have finite row size, and every trace of \(S\) in a fiber is finite rank. No unrestricted multiplication operator is treated as trace class.
* \(X=\operatorname{diag}(1,0)\), \(Y=X+\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\) satisfy \(X\le Y\) but \(\det(Y^2-X^2)=-1\). The proof never infers order preservation by such powers. In Appendix A use \(C=\left(\begin{smallmatrix}4&1&-1\\1&4&1\\-1&1&4\end{smallmatrix}\right)\ge2I\), by the two-term square inequality, and \(z=(-1,0,2)\). The least individual fourth-power cycle term is \(-81\), but their sum is \(1372=2\operatorname{tr}(K C K)\). The sign check must be made after summation.
* In the line derivative calculation of Section 4.2, take real \(u=(2,0)^T,\ u'=(3,5)^T\) at a point. Then the limiting squared derivative after the change of variables is \(\operatorname{tr}(Q'-(\rho'/(3\rho))Q)^2/\rho=66=2\cdot34-2\cdot9/9\). In the transverse step of (16s) use \(A=\operatorname{diag}(1,16)\) and \(S=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)\). The traces are 37 and 28, differing by exactly \(\|[A^{1/2},S]\|_{\rm HS}^2/2=9\).
* To check Appendix E with noncommuting matrices, take three consecutive unit intervals, on each of which the column \(u\) is respectively \((3/5,0)^T,\ (16/25,3/5)^T,\ (12/25,-4/5)^T\). Then \(\int u u^*=I\). Take \(a=1,(65/64)^{32},(63/64)^{32}\), respectively. These data test the cumulative **cost** calculation, which does not differentiate \(u\). Each squared field is a quadratic on each interval, so the endpoint and midpoint weights \(1/6,2/3,1/6\) integrate it exactly. The script tests (E2), the error estimate using Bessel, the power comparison under the double integral and the final bound \(\nu S/3\). For the cubic trace inequality in Section E.2 take \(B=\operatorname{diag}(4,1)\) and \(C=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)\), giving the two traces 621 and 837.
* To test (I4) set \(B=\operatorname{diag}(1,4)\), \(P=R(3,4,5)\operatorname{diag}(1,8)R(3,4,5)^T\) in the rotation notation below. Its entries are \(137/25, -84/25, 88/25\) in upper triangular order. The uncompressed inverse-square-root form is above \(50.50\), the compressed form below \(44.97\), and \(\operatorname{tr}P^{5/3}=33\). This checks the direction of compression for two noncommuting matrices.
* In (I7) equality holds for a constant projection commuting with \(B\) on \([-2,2]\) and zero elsewhere. For \(B=\operatorname{diag}(1,64)\), take on \((-1,0)\) the projection onto \((3,4)^T/5\) and on \((0,1)\) the projection onto \((1,0)^T\). The left side is \(117698/46875\), the right \(1058/75\). No ordering of the two projections is required.
* In (J1) take \(W=\operatorname{diag}(1,4)\), \(P\) the projection onto the span of \((1,1)^T\) and \(Q=\operatorname{diag}(2/5,0)\). Here \(\operatorname{Tr}A^2Y=1/2>2/5=\operatorname{Tr}W^2Y\). The commutator correction is essential to this step. The script checks \(N(X)^2=241/80<3\Delta/16\) and the cubic bound for these noncommuting data.
* For the radial cross-trace test, replace \(1/r\) by \(\operatorname{diag}(1,2,3)\) on a three-point space and take projections onto \((3/5,4/5,0)^T\) and \((0,3/5,4/5)^T\). These projections do not commute. The test checks the squared cross overlap against both separate squared multiplier norms, as well as both diagonal compressions.
* An exact test of (6) uses the Laurent polynomial with positive modes \(1,2,3\) specified below, negative modes the adjoints and zero constant term. This is an algebra test independent of positivity of the polynomial. Define \(R(m,n,d)=d^{-1}\left(\begin{smallmatrix}m&-n\\n&m\end{smallmatrix}\right)\). For \(F_t=A\operatorname{diag}(r_1,r_2)D^*\) use

| \(t\) | \(A\) | \((r_1,r_2)\) | \(D\) |
|---|---|---|---|
| 1 | \(R(3,4,5)\) | \((1,0.52)\) | \(R(5,-12,13)\) |
| 2 | \(R(8,-15,17)\) | \((0.913,0.38)\) | \(R(7,24,25)\) |
| 3 | \(R(20,21,29)\) | \((0.772,0.52)\) | \(R(0,1,1)\) |

  The first two matrices do not commute and the third is nonnormal. For \(h(r)=r^2,\ G_k=h[F_k],\ A(x)=\sum_{k=1}^3 e^{ikx}G_k\), direct extraction of the constant coefficient of \(-\operatorname{tr}((A-A^*)^2 Q)/4\) agrees with the discrete version of (6), with \(s,t>0,\ s+t\le3\). Both give \(1753395851702256401/4068212890625000000\). The absence of a constant mode in this test is deliberate, since a discrete diagonal can otherwise contribute.
* In (9d) take the four isometries on \(\mathbb R^4\) given by
\[
 X=\binom{I_2}{0},\quad Y=\binom{R_1}{R_2},\quad
 C=\binom{3I_2/5}{4R/5},\quad C_\perp=\binom{-4I_2/5}{3R/5},
 \qquad D=C S_1+C_\perp R_0 S_2 ,
\]
where \(R=R(3,4,5), R_0=R(5,12,13)\) in the rotation notation below. For each of the two pairs of diagonal matrices \((R_1,R_2),(S_1,S_2)\), choose the corresponding diagonal entries in order from \((1,0),(4/5,3/5),(3/5,4/5),(7/25,24/25),(0,1)\), allowing repetition. There are 225 tests. The script checks \(X^*Y=R_1,\ C^*D=S_1\) and the reflected trace comparison, which is strict with both pairs of projections noncommuting in 120 of the tests.
* A separate test of (7)–(9b) takes \(S=\operatorname{diag}(4/5,3/5)\), \(J=\operatorname{diag}(3/5,4/5)\), \(R=R(3,4,5)\) and the isometries
\[
  X=\binom{S}{J},\qquad Y=\binom{I_2}{0},\qquad Z=\binom{RS}{-RJ}.
\]
  The overlaps are \(S,RS\), which do not commute, and \(X^*Z=\operatorname{diag}(21/125,-21/125)\). To mix the repeated singular directions take right singular vectors of \(X^*Z\) from \(R(5,12,13)\), with the second coordinate negated for the left vectors. Both perpendicular terms in (7) are nonzero. The script tests the overlap identity and both block estimates on each of the two singular vectors in each of the fifteen bands. The universal coefficient tests are independent of this example.

## Appendix A. Proof of the local matrix square

This is the cumulative matrix argument of [Read and Schulz, Section 2](https://arxiv.org/pdf/2609.10478v2), included for self-containment. In the notation of Section 2 of this report put \(D(x)=\int_{-\infty}^x Q\), so \(D'=Q\) and \(0\le D\le I\). Choose \(0<\eta<\pi\) and set \(\beta(s)=-\eta\tan(\eta(s-1/2))\). In a fixed basis diagonalizing \(D\) at the point of differentiation write \(s_{ij}=(\lambda_i+\lambda_j)/2\) for its eigenvalue averages. Define \(M_{ij}=\beta(s_{ij})Q_{ij}\), \(\Phi=\operatorname{tr}(QM)/4\). Equivalently \(M=\beta(\mathcal L_D)Q\) where \(\mathcal L_D X=(DX+XD)/2\) is self-adjoint on the matrix Hilbert space. Use the divided difference \(\beta[s,t]\), with the derivative at coincidence. The identity needed is
\[
\begin{aligned}
 \|U'\|_{\rm HS}^2-\Phi'-\tfrac{\eta^2}4\operatorname{tr}Q^3
 ={}&\|U'-MU/2\|_{\rm HS}^2\\
 &+\tfrac14\sum_{ijk}{\rm Re}(Q_{ij}Q_{jk}Q_{ki})
 \left[-\eta^2-\beta(s_{ij})\beta(s_{kj})-\beta[s_{ij},s_{kj}]\right].
\end{aligned}                                                               \tag{17}
\]
Indeed the two \(Q'\) terms in \(\Phi'\) sum to \({\rm Re}\operatorname{tr}(U'^* M U)\). The derivative of \(\beta(\mathcal L_D)\) has entry \(ij,kl\) equal to
\(\beta[s_{ij},s_{kl}](Q_{ik}\delta_{jl}+\delta_{ik}Q_{lj})/2\). The product rule proves this for each power. The series about \(1/2\) and its differentiated series converge absolutely on the operator ball of radius \(1/2\) about that center because the nearest poles have distance \(\pi/(2\eta)>1/2\). Thus the formula includes repeated eigenvalues without differentiating any chosen eigenbasis. The two halves give conjugate cycles after contraction. The square in (17) contributes \(\operatorname{tr}(QM^2)/4\).

Write \(x_i=\eta(\lambda_i-1/2)/2\) and \(C_{ij}=Q_{ij}/\cos(x_i+x_j)\). With \(D_1=\mathrm{diag}(\sec x_i)\), \(P=\mathrm{diag}(\tan x_i)\), we have \(C-PCP=D_1QD_1\ge0\). Since \(\|P\|<1\), iteration gives \(C\ge0\). For \(h_0(t)=\sin(t)/t-\cos t,\ h_0(0)=0\), the bracket in (17) equals \(\eta^2 h_0(x_i-x_k)/(\cos(x_i+x_j)\cos(x_k+x_j))\) by the tangent difference formula. The cycle sum without its prefactor \(1/4\) becomes
\[
 \eta^2\sum_{ik}{\rm Re}((C^2)_{ik}C_{ki})\,g(x_i,x_k),
 \qquad g(x,y)=\cos(x+y)h_0(x-y).
\]
For \(g(x_i,x_k)\) replaced by \((z_i-z_k)^4\) with real \(z_i\), the sum without \(\eta^2\) equals \(2\operatorname{tr}(K C K)\ge0\), where \(K_{ik}=(z_i-z_k)^2 C_{ik}\). Indeed three cyclic differences satisfy \(a+b+c=0\) and \(a^4+b^4+c^4=2(a^2b^2+b^2c^2+c^2a^2)\). Average cyclically before applying this identity.

For completeness \(g\) is a positive combination of those fourth powers on each finite set. Put \(r(x,y)=\sqrt{g(x,y)}\) on \((-\pi/4,\pi/4)^2\). At the diagonal \(r\) has cusp coefficient \(d(x)/2=\sqrt{\cos(2x)/3}\), since \(h_0(t)=t^2/3+O(t^4)\). Off the diagonal, with \(t=|x-y|\), differentiate to obtain
\[
 k(x,y)=-\partial_x\partial_y r
 =\tfrac r4\left(\tan^2(x+y)+4/t^2-(h_0'/h_0)^2\right),\qquad
 0\le k\le\frac{\pi|\sin(x-y)|}{8\sqrt3\cos^{3/2}(x+y)} .
\]
In fact \(h_0''=(2/t^2-1)h_0\) and two integrations by parts give \(h_0=(t^2/2)\int_0^1(1-u^2)\cos(tu)\,du\). This is positive and at most \(t^2/3\). Differentiating and using \(((1-u^2)^2)'=-4u(1-u^2)\) gives \(2/t-h'_0/h_0\) as \(t/4\) times the average of \(1-u^2\) with weight \((1-u^2)\cos(tu)\). Thus \(h'_0/h_0>0\) and the difference of the two squares is between zero and one. Use \(\sin t\ge 2t/\pi\) for \(t\le\pi/2\).

On real compactly supported step functions take the symmetric form with diagonal weight \(d(x)\) and kernel \(k(x,y)\) off the diagonal. Set \(w(x)=\cos(2x)^{-3/4}\). The derivative in \(y\) of \(\cos(2y)^{1/4}/\sqrt{\cos(x+y)}\) is \(w(y)\sin(x-y)/(2\cos^{3/2}(x+y))\). Its total variation over the interval is twice its peak \(\cos(2x)^{-1/4}\), since both end limits are zero. Hence \(\int k(x,y)w(y)\,dy\le(\pi/4)d(x)w(x)\). The inequality \(2|f(x)f(y)|\le f(x)^2 w(y)/w(x)+f(y)^2w(x)/w(y)\) bounds the absolute kernel form by \((\pi/4)\int d f^2\), so the form is an inner product modulo null sets.

For \(y<x\), integrate \(\partial_1r(s,y)=d(s)/2+\int_y^s k(s,t)\,dt\) in \(s\). This gives \(2r(x,y)=\int_y^x d+\iint_{[y,x]^2}k\), with the plus sign. In this inner product the step functions \(v_i=\mathbf1_{(\min_j x_j,x_i]}/\sqrt2\) therefore obey \(\|v_i-v_k\|^2=r(x_i,x_k)\). In orthonormal coordinates on their finite span,
\(\|v\|^4=(2/3)\sum v_l^4+(1/3)\mathbb E(\sum\varepsilon_l v_l)^4\) by expansion for independent uniform signs. This proves the claimed representation. The zero-span case gives zero directly. Hence the remainder in (17) is nonnegative. Integrate, use compact support to drop \(\Phi'\), then take \(\eta\uparrow\pi\). This proves (4) for arbitrary row count and separable fiber.

## Appendix B. Matrix entries for the fifteen bands

Use the row order, common denominator and interpolation in Section 3.2. Consecutive bands are separated by a blank line. The table is a witness. Any entries satisfying the specified matrix inequalities and interval bounds would work.

```
1707609 0 0 0 0 6948370 -16238681 47630008 64233365 -583513647 6691020002
2777352 493420 16883 1132 -230 15552200 -35211824 95362561 365954479 -2331107151 17343167705
7389730 2882094 38013 2052 -392 40668217 -81659158 200411175 568159400 -2853032953 16983662707
13745855 7011020 79150 2315 7 66645410 -128002519 310094965 883126834 -3602092947 17861185687
28100850 9678521 180659 5278 334 115295800 -209492181 504280260 953946211 -3389794587 15256794457
44327800 14376132 296903 4848 -543 167228431 -293502758 702578691 1064664585 -3509865991 15018565146
65709271 22369761 457399 8899 505 230313807 -392881536 940282187 1191976658 -3598097098 14463504847
99525353 36007431 722223 10564 -868 317052594 -517157037 1233546570 1325455756 -3547005014 13139322213
144284188 60769348 1090564 10649 -148 419680338 -653806843 1558295396 1518538610 -3537977781 11956962564
207469121 95414286 1622281 20478 1107 567978333 -854371981 2033831163 1748615529 -3466958854 10445314249
297967458 147953568 2397721 26050 892 792755549 -1164906816 2755699807 2020800426 -3335637543 8753768950
423330835 241478458 3581107 25784 4307 1079577059 -1555755601 3708340827 2387254333 -3120906891 7051492264
574433722 341224343 5203437 28145 10080 1330860552 -1784646297 4239553006 2720152245 -2998152583 6394068705
760197586 469281324 7347742 45974 31732 1746922420 -2332100418 5553044535 3060340935 -2744826944 5258208149
987015580 610928008 10535860 46146 32908 2057963122 -2519068452 5983980753 3398951858 -2653971671 5115481366
1235986688 758978855 14561467 68063 81725 2618632047 -3252696687 7733223609 3676856721 -2403926263 4316006057
1531256604 926442812 20484122 86295 83752 3188291617 -3889350473 9242946560 3960090563 -2215759670 3895840224
1876558037 1134337286 31187018 92328 182088 3655113687 -4162447011 9915236990 4291761750 -2114492917 3891517438
2275408453 1347462379 51768979 125394 250137 4128319032 -4280499400 10172483656 4612582288 -2101179498 4126736581
2682617781 1573726309 100194836 172220 921874 4908644571 -5055466738 12022139941 4864130899 -1902823576 3786459391
3085298711 1806040455 190855627 194573 782554 5582635911 -5489056458 13062798848 5130015380 -1827601165 3809923340
3397554221 2033268417 410929677 365531 3240849 6417547427 -6211876348 14789437139 5342551282 -1693940015 3658553918
3510794160 2277093093 963509125 997706 9904360 7373219034 -6890763665 16379128172 5555171860 -1606164447 3628600141
3226911932 2472475860 1805799197 12299181 117318193 7492036897 -5868946737 14005588459 5878208277 -1951631618 4663565950

1239439 0 0 0 0 7209321 -16759323 45972480 81614266 -795685571 9183704411
2354717 564329 9813 553 -18 15552710 -34199811 88100891 402710463 -2677911037 20483952878
7081985 3066296 33795 1006 -187 40219127 -80031240 193439381 588712969 -2986998987 17873531827
13924411 6830490 78379 1145 571 68568456 -130985320 314408656 871280733 -3578814841 17805136519
28631715 9395563 184533 2652 2134 118390811 -214080551 511627840 937038671 -3349483928 15124146936
45110034 14107920 302551 2424 1894 171473367 -300489320 716260561 1047180058 -3463844783 14830534486
67515937 21435354 484421 4578 7516 242063923 -413963961 984477438 1161661717 -3520853802 14097264784
101325021 35653596 745445 5395 8379 335628470 -554017230 1314118663 1303287343 -3491299423 12761545727
145533144 61373397 1104356 5394 8310 443302231 -704564900 1673266769 1505353053 -3496053000 11565257610
211665071 99708243 1825664 11184 38249 622452888 -964756591 2275618446 1715054504 -3392286645 9880705512
301746468 164205934 2696364 13946 45138 759724892 -1066870919 2499252676 2010729534 -3404231254 9333820743
428659659 256770074 4237808 14701 82423 1185879998 -1779831766 4206678563 2354481436 -3052535832 6573083865
578373862 362834016 5769570 15255 77575 1398317897 -1923766292 4545180541 2698640414 -2954206773 6107073191
767898412 484783269 12591593 34708 374280 1832482974 -2478697492 5839460121 3019408963 -2719426741 5090822948
992945181 633560678 13247162 27271 226617 2118649640 -2628893897 6211943091 3371787083 -2624917146 4960632318
1233188106 775292538 34641459 66615 1048426 2568539790 -3067417188 7232891942 3657038719 -2480024601 4594091045
1452049796 940162330 122466896 216061 4575025 3199859203 -3827558390 9012229179 3916861817 -2253042425 3990950906
1763828487 1158977865 162620982 213793 5201600 4128692449 -5218028403 12363172779 4188135568 -1909585925 3162414453
2047069333 1371975866 296751992 371352 9537391 4227415946 -4450731272 10515725213 4554274981 -2060787392 3960823996
1908149531 1581520021 873194862 1666775 37142798 4576199371 -4239860630 10014629367 4871789913 -2156965155 4485739742
2104743374 1815636104 1159734063 1986554 46748748 5196778643 -4574370675 10828399691 5142652183 -2096842328 4516277099
1548682828 1924571159 2149771019 13672393 170107361 5883810389 -5171585918 12237681131 5202601843 -1921694204 4212500023
1614166689 2101278398 2637461464 28874184 268704906 6741910127 -5900112230 13978305510 5332716734 -1783243015 4046163081
1878617775 2189010625 2795209735 84761689 479741490 6907714607 -5330298168 12718621084 5559149720 -2062729610 4926523564

1131289 0 0 0 0 7187353 -16622843 44832917 87182671 -865258724 10045837879
2458178 528627 8368 440 102 16832832 -36279827 91325120 375508082 -2547293282 19850798050
7024717 3386336 32554 798 -144 40414145 -80350579 193523144 592959630 -3015339847 18041371567
14615560 6631383 84054 933 1463 72625144 -138407727 330705891 830543608 -3424406186 17063009464
30029405 9946430 208146 2239 5267 124926883 -225593485 537456816 893699010 -3202861229 14472714754
46232783 16837103 322206 1997 4634 177954035 -312516445 743270536 1022043491 -3384748259 14454644404
70491755 23030023 660378 4407 23051 254333744 -433364533 1025167989 1112439517 -3388705778 13604412684
104125687 38809033 944069 5005 26154 347363620 -571427154 1347493052 1269212458 -3418960573 12525083838
149116543 64311995 1486025 5454 40976 529953737 -894543302 2109161163 1464352380 -3362411353 10439973211
214526173 104192270 3676976 16065 167008 758889305 -1264756878 2957415124 1675913377 -3265923660 8800920143
304280324 172911025 4001526 15409 136951 908629879 -1399093620 3258858247 1975319704 -3249119498 8067387207
415759512 274398304 24276641 56070 1049168 1260570973 -1919788567 4490122729 2320728119 -3021670875 6362855184
571663764 388829345 20910386 37121 729927 1757583751 -2737048571 6429019512 2635281252 -2752295567 4935802978
474812846 507917883 310364427 1140878 18655536 1700721639 -2121282365 4910897293 2982724911 -2876960726 5790881012
708580976 669736091 307383478 661378 14047774 2427304727 -3310641348 7763914457 3264498245 -2437316848 4114736285
608846567 803356806 656102836 2988129 44057284 2555581208 -3002842194 6982395075 3547975128 -2499283272 4608301612
756107021 991671404 805463667 3342090 51590020 2673630651 -2574457264 5954755802 3961354783 -2766528524 5762903304
615685868 1163685685 1277339133 8699480 105127334 3253137708 -3158054344 7327573450 4163896442 -2476351741 4955914957
796090006 1391979711 1499935909 9515189 119070869 3906566284 -3756356524 8756966608 4429292170 -2260293882 4503176488
736702390 1576950786 1960385681 18336759 189099147 4204235733 -3513545465 8186853981 4735966266 -2432295810 5200981561
782258329 1793252812 2356513740 24446057 239534742 4967086408 -4290753670 10067228414 4892092151 -2142405784 4583834826
649523311 1800397406 2822455297 75815386 461745615 5018033695 -3617281126 8460300166 5106872187 -2596596117 5899220360
710368620 1840072042 3165086610 150886013 686330687 5624983643 -4117537287 9689090562 5145470861 -2446060591 5648810675
1071353717 1893636595 3171335576 266129796 913976973 6077697225 -4378678465 10448319677 5283927367 -2448987803 5846771734

1059935 0 0 0 0 7133786 -16393420 43638856 91031122 -915729218 10709383907
2648811 475883 7768 370 220 18447532 -39132082 96829567 343077583 -2360366424 18646398163
7014537 3680022 31471 661 -95 40951013 -81450382 195653277 593578013 -3023252397 18069219094
15907692 6314882 111630 897 3981 79643917 -151086259 358769993 763255969 -3164422689 15824800654
31498828 10740426 270615 2192 10806 132865016 -240006547 569772997 851443426 -3059461729 13811716479
47784944 17981424 390472 1892 10434 191119088 -338777454 802874602 988433452 -3275535932 13849525425
71843370 25582490 2301247 10268 129024 270944659 -462508252 1086736788 1069539457 -3274726676 13108393656
105630541 44651438 2504379 9094 117204 370637239 -614949610 1440169092 1235723114 -3339680687 12112441497
146485281 73087002 7490218 19737 347090 572878897 -981641073 2299670585 1433396302 -3296572948 10062130906
119558070 111515584 101610679 699641 8387432 553845471 -747386161 1672861500 1675312367 -3668988295 12186477387
222963808 184425857 88569286 364285 5608030 896206220 -1338877849 3060898834 1951525297 -3313945868 8451172449
218866692 288525641 221285516 1004493 14840955 990622274 -1253150501 2846555019 2333872094 -3401405197 8609210446
276174281 398153177 317715051 1528410 21963348 1502843349 -2089900574 4798792717 2595755586 -2940471966 5893908858
268725147 523118918 514191493 4247803 46641621 1393535517 -1362560255 3026427383 3062769947 -3590088057 8907977747
315744504 673170958 695017602 5040173 59086644 1906834347 -2041667112 4642055031 3272255893 -2965926410 6248637595
274073807 783853881 974060275 14309018 117907611 2011001870 -1687096837 3708594438 3675459403 -3566633901 8387957857
371944358 985375435 1166601279 13958176 127440243 2531868977 -2241779091 5043513155 3897855138 -3061974045 6635749624
297023706 1145631235 1555119502 27484826 206570709 2665588584 -1805617979 3986247642 4421070817 -3850438216 9161024735
321023814 1317935789 1893575367 42272530 282718676 3078785767 -1919949027 4242996546 4751179154 -3974438680 9411611471
331279517 1478577835 2247213730 67286171 388558567 3524331081 -2126176407 4762192683 4954949479 -3840626173 9001374918
336293814 1547671024 2578228652 123780407 564318464 4173700297 -2880133480 6576197466 4802992965 -3046961440 6884069686
359557114 1546522251 2846380014 222589985 795126404 4500785326 -2986024256 6878287232 4913893785 -3116895073 7153989228
414097871 1563207013 3137178847 346909683 1040820504 4945288301 -3257263645 7607915197 5009728566 -3047632522 7093910436
706654371 1567445652 3166303700 524471416 1286051743 5573315052 -4056932445 9679524125 4970627868 -2594200255 6191725552

1006911 0 0 0 0 7099258 -16224741 42784182 93355733 -947544272 11143739469
3004286 396998 5738 318 225 22234606 -48016536 119728564 299527826 -2031405073 15682424274
7126282 3897409 29424 563 20 43074797 -85968328 205803291 583882421 -2979097603 17727420967
17188852 6913730 294898 1580 16593 87000898 -164259494 388146770 699839751 -2915175539 14638064424
33008560 11848261 601255 3512 34646 143134208 -259109537 613009186 805209836 -2900005280 13057526508
49481048 19136752 1598136 5365 79644 214188420 -384414898 905924989 932969274 -3097460941 12924190919
48642194 27212446 27994375 181544 2237921 255828438 -415875398 964534049 1027896564 -3242364283 13666124619
87230167 49176805 22509335 84707 1355155 368772834 -602926823 1402625887 1213996879 -3320553148 12216357609
79035562 73066931 78587367 634525 7043389 504653600 -790619581 1797468551 1390134629 -3402337908 11397133047
97854158 121975451 123951006 1467627 13458017 586810652 -805445336 1766051911 1663918190 -3712994202 12155558581
135537240 198097377 176161343 1737267 17452631 768209680 -1002193320 2184123249 1974356823 -3717778756 10811937675
155005844 310260295 285608636 2561511 27004831 982516633 -1205362538 2667520944 2319965426 -3540186009 9184913394
149014183 413720316 443797939 6011846 51612002 1153897445 -1211844054 2589489838 2685487522 -3786982073 9778973066
177576199 548667061 603494909 10405621 79175316 1404310293 -1350990688 2899696410 3012651469 -3726249878 9238010762
177547794 685234247 824452114 17653400 120578072 1706908201 -1522416527 3252950658 3308548801 -3663304448 8719434970
179549806 821742246 1053075370 29409458 175888762 1843537007 -1275637671 2610571375 3880755640 -4663000484 11969182734
196505652 963324338 1301913986 46420810 245674196 2184520278 -1430437883 2921375129 4194057611 -4703112320 11653483872
196543295 1128890099 1602202077 70272568 335393313 2562110793 -1619964345 3385898003 4408402381 -4434439055 10641798742
208126047 1257197468 1912479988 111735892 462103719 2935824147 -1739772530 3662439552 4667946538 -4479699894 10598381806
227035314 1313593446 2187900772 194515081 651928505 3395486241 -2145899423 4659160243 4616396874 -3892931821 8938865936
223011363 1316130550 2462409496 313609548 878277098 3703040425 -2256844521 4977418424 4750722429 -3933369211 9067800741
249027338 1311679964 2699285070 455342425 1108113961 4042266795 -2479637797 5605740485 4814546830 -3778409011 8749912529
281563269 1320370037 2976304301 620541953 1357994128 4400258934 -2647008259 6128379201 4957160761 -3741367934 8757872329
508578480 1303865555 3049864449 843129788 1602328513 5087024409 -3646891245 8700785144 4764422667 -2860506859 6825790051

1015349 0 0 0 0 7793418 -18565891 50941966 85535312 -827814610 9287655915
3504483 563210 4260 319 185 26791794 -58906143 149477734 247543305 -1646560377 12473109130
7562002 4072202 19665 568 217 51174092 -104124754 249658925 539268690 -2737593234 15966287084
15477502 7270632 3420543 22232 271683 89862349 -166501500 391511253 640714969 -2694755833 13797713944
33390443 15158289 1086742 6425 72981 153359530 -280384717 662162754 781242894 -2812348724 12535906336
33743428 20542988 20148828 120722 1550376 197067099 -333353967 776667649 876601977 -2997149365 13318077848
40390731 31140373 38529901 441115 4109946 249815866 -390438037 891312143 993917543 -3235132268 14286656653
62113295 54736871 50124980 409814 4514570 369729373 -588768023 1344803137 1178408629 -3323786565 12618324938
64205286 83739903 94800529 1490545 11873015 457159011 -654423234 1426820091 1394778444 -3660329196 13395028770
80489268 136495715 141036133 3156380 21076472 539390126 -660973037 1346102039 1742201470 -4345891731 15769819941
107218069 217566863 203905017 3460237 26529835 690014948 -787482420 1602493243 2072771061 -4414538906 14494417182
121841156 323377593 318945215 6467262 45386648 952241661 -1083956458 2262711049 2351249867 -3951581439 10882910519
122774005 432318694 469048126 11767625 74260964 1080403785 -995645061 1971722475 2807074361 -4559388560 12866003359
134318575 555863957 642246391 23173082 121945821 1279775294 -1005531814 1935761961 3243824781 -5018113581 14000510967
138742606 687307564 850638571 38447340 180787741 1521877007 -1042381945 1945101922 3718131942 -5537777231 15053070796
161914855 807533190 1048078216 63567498 258013668 1844802984 -1255366779 2379171999 3918090590 -5214566963 13265557587
175371982 965111922 1290683182 86167617 333404579 2155885185 -1377182950 2647300325 4216906141 -5183916916 12788782916
177541209 1040928273 1548491148 157090341 493053215 2477043301 -1512865744 2946544415 4406359608 -5101510139 12230069796
190410910 1087350915 1804839940 257318580 681215419 2830034366 -1713976274 3429307609 4503554884 -4850273999 11334708888
198493167 1099904313 2050410143 394222735 898749338 3168150293 -1946230841 4056573818 4518523862 -4476165018 10320340661
196004801 1098422223 2300769286 550202222 1124828654 3437135362 -2038496091 4376402274 4664519331 -4469347971 10339777112
213493132 1091091127 2529100491 722775513 1351701867 3742059186 -2234295632 4973914575 4728786521 -4250877614 9873248768
237328494 1093800446 2793449074 918552967 1601340390 4077595567 -2411277017 5548514514 4861490211 -4132152416 9685785503
431614383 1073205460 2892483333 1169037417 1837724175 4741876623 -3381954569 8068207213 4620408856 -3080919044 7350469832

829250 0 0 0 0 6892850 -17331603 52208600 77137683 -677009818 7181668807
3631097 1495192 2572 314 72 29161466 -67179224 180033031 214606065 -1354180452 9826248296
8241180 4619863 7421 571 110 60333984 -127036084 314542595 458156762 -2254018285 12743555331
14566295 8817862 5152586 52955 519092 94922866 -174306766 408554519 591957221 -2506106695 12968513859
29227509 17358809 6483051 51564 569461 160744119 -291860810 685846493 737389146 -2676408864 12024721285
29978517 24352914 25988952 299514 2783218 201640176 -333599041 767571462 830732071 -2902199538 13249389493
41134394 38254644 38557113 579649 4716106 271583030 -435144930 989074010 972804894 -3161578377 13633170817
54133114 59595159 60203217 1090218 8088561 371487008 -569319611 1257969899 1154938119 -3413165421 13512368362
63190735 95888754 95620630 2632641 15855247 456931895 -627466854 1302459018 1428375266 -3971336462 15083306243
83113468 152724537 137333922 4691610 25364652 569526143 -704773543 1381528965 1786491006 -4578190603 16360655737
109158760 236455230 201015604 5481311 33166226 764937828 -933285493 1870469569 2052410628 -4307658847 13236951872
110314663 340237145 328687539 12525915 64141087 885389653 -874235453 1636617232 2547669258 -5024816665 15328892347
126652117 452576789 463986863 20445853 97372290 1122911075 -1048946315 1981587079 2817758084 -4773945424 13255727708
142849040 557174718 627104456 43929203 165921231 1338111994 -1086102280 1954882161 3264574327 -5323665997 14412701757
154453304 700442691 824518500 62286779 226580932 1617430317 -1234548335 2263175658 3532100722 -5108298099 13056232473
171168943 788348774 1013758038 109470338 333063970 1872618851 -1309889003 2342664696 3905769568 -5504810814 13716554772
189356146 869060346 1221919918 175997657 463636100 2198950908 -1523526476 2793087528 4031005982 -5177390321 12313283481
192577551 905231577 1451353837 291565342 650353060 2480839146 -1646085907 3097629831 4176564566 -5060302138 11808522530
198689798 926199917 1687934768 432508616 854259624 2785589939 -1815544798 3552847041 4259560621 -4801157040 11026500035
194609709 924066717 1926105355 603025755 1077554111 3033317921 -1894449115 3851439936 4403110441 -4750365124 10927699740
189500166 918151969 2165888836 783590909 1302596468 3281263229 -1980597453 4186649573 4544116211 -4690129080 10833349849
199222037 909506727 2391900379 975051093 1526943483 3553750314 -2131925622 4699130966 4635022747 -4501231175 10456291123
219283997 902683537 2645398683 1194829854 1777537000 3890212241 -2353811008 5399442385 4727851244 -4255830194 9970751369
390572893 886809580 2764690977 1458175112 2006651871 4520087897 -3253761277 7761871411 4500282072 -3198854091 7630964250

677291 0 0 0 0 6201488 -17044452 58764363 70055944 -535031944 5179319531
3236134 1346347 1127 271 19 27780231 -69095946 205892336 188709466 -1076250558 7270394242
8818010 4556901 3125 503 62 67136800 -147015792 386756940 362018078 -1685098921 9206065943
18964551 11100415 23194 851 2522 128233152 -252478803 600662624 551817641 -2268175605 10922527717
27717196 18263516 8851224 136833 1094954 180340021 -328744926 768084728 676627288 -2472651255 11086693738
35712257 27199708 20521851 376987 2776606 247873695 -433780493 996861188 793783479 -2734664790 11760479418
47174678 42453120 32781424 802149 5119574 326182688 -549847940 1240055733 942789702 -3040497536 12411921713
59799666 67784092 53774013 1700052 9551276 414046698 -647056467 1395312576 1152272374 -3452231144 13327948400
75613281 108338770 81021559 3517879 16874496 514398302 -735513869 1491583250 1456422986 -4060474417 14751885346
94632039 168747143 123347185 5827425 26795020 634078221 -831672536 1618609195 1792801408 -4511084138 15211504998
115425524 250893799 191164617 9832788 43337271 784694620 -925789583 1715074757 2194737176 -4975040513 15576483965
123982032 362976015 313329198 18135319 75363432 954379855 -996173996 1829271475 2525117344 -4955513665 14434772615
144869260 464046009 441374712 35661824 125438136 1179468197 -1120340600 1988604382 2880653831 -5151135634 14055264625
162918088 578664524 599635295 64824798 197127143 1423996984 -1245685162 2198594945 3177294496 -5139347377 13257694503
185150325 675264126 773306650 112294196 294644409 1723770247 -1445354398 2560395540 3401845973 -4983515708 12093729458
203797278 729079661 944317435 192458994 426236272 1990276811 -1590620519 2816328932 3620593810 -5022337352 11806441949
214185701 765239596 1136071571 302327109 585962189 2246058903 -1703526290 3049831453 3813012915 -5031684522 11595648533
210115772 776066101 1353883487 455649456 785323655 2470236656 -1752726228 3225053617 3988304051 -5033569684 11546409219
205986437 780704645 1583164990 627227061 996399935 2711923805 -1830285225 3500781090 4135247532 -4946780154 11299779926
196585669 773500686 1816476246 818566696 1219287636 2936741887 -1891489428 3787301789 4276821011 -4865029194 11152848666
187501246 763966136 2051133798 1016103728 1443560280 3165030749 -1961300513 4104587243 4423682846 -4794870499 11052939096
190364941 752512576 2276070155 1221314719 1667109647 3421542368 -2099522240 4600272085 4521253628 -4601158187 10676806840
202798629 740515334 2526713884 1456646650 1918207795 3738721864 -2305901955 5276648727 4621301294 -4353093778 10195586497
338684397 728701430 2674990030 1724103662 2146529743 4309755675 -3084298478 7357437437 4430222310 -3366450732 8030111181

605439 0 0 0 0 6042356 -18541692 75376908 59775532 -385412965 3328539677
2993426 1220842 691 273 17 27745492 -75432445 252093871 165355262 -843555677 5237999576
8877618 4281483 1724 511 41 70901639 -164899813 474484997 293750034 -1257580949 6515235045
19257756 11545286 3654 624 353 139703344 -292707535 754898584 454421345 -1733163867 7910876635
35395349 23088920 31220 2079 4568 235385641 -456872311 1086530941 622860399 -2201621623 9235132661
49656105 35988069 4321459 105765 671789 327913728 -616509086 1427310821 771928407 -2577860832 10246783866
64327844 53018217 14194514 583433 2871005 422575221 -758971373 1708118223 922179074 -2908801419 11057033198
78862901 83930592 31672664 1477162 6832421 508393819 -849971745 1836293400 1153306084 -3362477330 12071523374
95686730 128139006 57479978 3351319 13872283 603822589 -924679030 1892545292 1457033415 -3928216094 13312919356
118074386 189614591 95827555 6868132 25642150 727977823 -1013672054 1956551788 1827421546 -4516978805 14332892744
136572562 273139375 166793209 12011709 44744765 869162643 -1088635257 2020128509 2180170226 -4823715573 14300006223
152187271 376848571 282495691 25799470 85356463 1067925826 -1210522223 2218053430 2470838105 -4736491013 12941958631
178164952 472125838 402942033 51959718 144676915 1305369733 -1359172362 2409666724 2794299033 -4878503956 12501222131
203968110 561440521 547293906 101873926 236096473 1585673131 -1568881124 2783639657 3000562643 -4697797208 11267620309
225638999 620306779 707396866 183752129 360501364 1854947838 -1726153038 3036328966 3221522471 -4703824618 10850215968
236482887 647206518 871990051 296065762 508054234 2072784006 -1804558518 3169225540 3434107903 -4809406648 10939424704
239301809 663772609 1057813823 434142035 677621198 2285176088 -1863529069 3315404590 3625563917 -4855497140 10952547532
230157026 662825050 1271090309 609987571 880487181 2484404081 -1891495077 3476532279 3783444368 -4817607607 10870211881
221038136 659461465 1496101169 799616091 1093696126 2698946423 -1937646797 3704131369 3942663716 -4761609062 10757451598
208810995 647467878 1725861098 1004574666 1316643365 2911793327 -1993230569 3995627352 4080793385 -4662784438 10598390834
197481425 634557216 1956782442 1213314718 1540748676 3129159407 -2056587005 4310210178 4232069955 -4594473599 10526559233
197712937 620280383 2179132671 1428132527 1763946348 3379803859 -2196623322 4818227344 4335984886 -4407168601 10183114234
208205971 602803131 2424694977 1675741543 2015440809 3695348831 -2419126405 5540853299 4436114377 -4150793257 9699877587
329413392 603143863 2586944808 1940389317 2239495930 4219206405 -3088930545 7367987810 4330971352 -3352175993 7995566003

583567 0 0 0 0 6181089 -20497738 95591479 49813638 -278865506 2224071852
2910615 1121420 532 278 22 28620906 -83656263 310336874 139481784 -642681906 3724967226
8950858 4835789 1218 522 41 75077722 -185354427 580162709 247398039 -977195432 4800687595
19557653 11447446 1828 633 185 148977933 -330777612 922429098 383738186 -1359470745 5903531460
35498348 23171016 7042 1584 916 252848364 -520601191 1329907305 536592783 -1772600422 7070204292
52992140 36671485 9775 1567 1391 367624606 -733061780 1790803075 694643799 -2191975189 8248700631
75445429 56481951 32121 4058 6721 494014816 -936784071 2171666261 881760984 -2659546100 9525586225
97810542 90739582 8059876 434162 1863734 598143368 -1052783377 2305818454 1150122375 -3232284184 10913947079
113917342 135763116 34929572 2216416 8792121 688005658 -1115037904 2336291255 1431989172 -3696444586 11788457126
137241599 197926443 72902591 5808030 20565211 813107006 -1202451171 2390566707 1773612993 -4178084101 12490599392
160650534 280191108 139613113 12233437 41311910 977206802 -1319897962 2530149963 2097868517 -4401903469 12204706641
183703208 381916643 248152657 31063117 87783287 1204273101 -1489028692 2794141752 2376999862 -4346313732 11077984510
216641627 474680042 361269271 63733987 151723405 1491094112 -1752320829 3249678632 2601187602 -4213766206 9898525089
244798848 524079919 494584478 144454910 267271016 1740982866 -1887811171 3393326896 2845137693 -4338547253 9848556080
259488201 553283313 650114182 256524022 408351669 1955658515 -1952443049 3448888821 3071868776 -4467021300 9978864707
264344906 567314200 813153411 387971140 561643841 2147484336 -2002644446 3552269187 3253637287 -4518043829 10017249094
262798559 574242973 996489360 541833983 734760988 2341147572 -2045311409 3688193610 3424427661 -4524256683 9991188979
249941622 566387554 1208091782 730420213 939327553 2522887135 -2053048155 3821637032 3581102790 -4489391956 9962716025
238702301 558317403 1430147126 930373045 1153446618 2728351130 -2095634149 4054970688 3735312039 -4421355142 9852864621
225122722 542963298 1657410412 1143481145 1376593506 2935725585 -2151343545 4356284074 3874000939 -4322767719 9718945375
213272100 527017388 1885092621 1359593092 1600832731 3152601072 -2225152005 4702114503 4021361195 -4242784205 9638194541
212101478 510880740 2105510220 1580292749 1823930289 3401446085 -2370177549 5225191672 4135154985 -4076907941 9363554041
221439178 490519421 2347934167 1835221662 2075523813 3716568634 -2603355036 5976708197 4246167416 -3843913509 8954866885
329021960 505712601 2523706033 2091371781 2296486151 4183401002 -3138687597 7486196673 4248419718 -3291635131 7850813602

483339 0 0 0 0 5740751 -18711092 102436834 38301544 -182483962 1476056828
2861881 1416390 467 283 31 29836541 -90496611 364385476 114119227 -485511974 2719762482
8872888 5870482 1009 535 42 79024025 -205946325 695758893 214017394 -784816399 3673943841
20138905 12575993 1325 673 174 159947725 -370330529 1098370754 326737327 -1091478634 4573979720
35155889 25150576 4010 1596 491 262387051 -567906878 1551583287 472743808 -1464914227 5602235663
52358848 38947531 4457 1504 499 381555931 -800542343 2083151318 621280246 -1845463438 6651361101
74210815 58497822 10033 3075 1715 514543528 -1025361167 2523598452 791721318 -2255246551 7747223164
101889883 93530969 23371 4298 4879 637480454 -1173453077 2688568844 1068360214 -2856450641 9239325615
131363059 143274634 11345799 734834 2880864 759044902 -1278818113 2732113507 1410543425 -3507257972 10674134652
155366133 205284491 49499088 3897741 13877651 890792294 -1383603012 2836211470 1718103500 -3857358551 10944861450
188457559 285304681 107787529 11921570 35832299 1085896899 -1543572882 3009384356 2058613797 -4164099505 10959504390
218178866 381314509 210317689 35865904 86838611 1344609875 -1771905988 3379616140 2314173455 -4079868812 9824744716
257371368 457687047 315196321 82665138 161401095 1651582879 -2072230136 3886170592 2516779420 -3972137512 8864602890
279363654 485615277 448666219 185638628 288580387 1867744186 -2154406272 3932912561 2715939014 -4054214538 8866880853
287743679 500417524 604140270 315387269 436487140 2052754026 -2179823711 3933593567 2905630182 -4125482902 8952008670
288969828 506976848 766596575 457927346 592462080 2228877480 -2211974583 4016485687 3070069894 -4147223959 8970198122
284979528 508626748 948606642 620526259 767188505 2408761060 -2235498981 4118212270 3241396390 -4163229439 9007551933
270690228 497217517 1158839635 815972091 972369735 2584461427 -2239413517 4251840901 3393550624 -4119552740 8981375214
258468488 486078448 1378801285 1022116573 1187081793 2785875084 -2282052126 4490960379 3547884298 -4054244439 8901608117
244348778 468724946 1604276880 1240009691 1410357994 2991515414 -2340696179 4802890121 3690225698 -3965625644 8810401311
232266026 451134546 1829875508 1460436430 1634662822 3208398826 -2420929407 5166146627 3840254858 -3892556148 8762587040
230639958 433205673 2048522998 1685241608 1857865050 3460279499 -2578628265 5719748377 3959546873 -3740039690 8533415412
237454903 413468394 2290887482 1942618755 2109311662 3764182130 -2791413576 6423127060 4099263717 -3575223339 8304032526
332549425 443919885 2479290435 2187762140 2328096924 4168969621 -3179165642 7582391457 4197653573 -3246191337 7742172345

416526 0 0 0 0 6085588 -18299810 115910552 27863786 -114443918 1000638248
2785583 1457680 426 289 37 31813699 -98771193 427489447 92801134 -367935803 2019506448
8995583 5656650 891 554 52 85561548 -232871029 836801296 184177792 -635501780 2861969905
20325819 12970102 1138 701 161 170483089 -413700554 1304596637 287274569 -903498176 3634810538
35407172 25542469 2718 1779 438 277072961 -626644643 1811978888 419875404 -1230944462 4534262847
52385030 39693649 3118 1587 321 399547186 -876571246 2409121214 559621028 -1575723433 5466188956
73096931 59483814 6233 3072 858 531957976 -1111879027 2896324876 722776914 -1947674536 6424693404
99734529 93079253 10118 3754 1782 661227349 -1278985067 3109984432 966709019 -2439447107 7573830184
137874498 143511721 27630 4876 6404 808880136 -1421765113 3168615273 1314437858 -3111826305 9087941264
176968875 212080228 21285634 1691925 5988592 973216971 -1572291374 3295481494 1683904730 -3627592061 9819378253
218738903 292676005 73625306 9902556 26988170 1194311137 -1767033520 3502291032 2021768047 -3941849312 9905295517
252741097 387730562 173257302 36740203 79767765 1508869630 -2120291394 4158944999 2229469341 -3731971635 8441690294
295383001 440653667 272371786 102269423 166882999 1805808829 -2384779344 4538273184 2428137692 -3732563366 7987838854
310276806 452540062 408310417 222785255 301585990 1997587595 -2441705519 4576628344 2567451876 -3704848836 7812426222
314390791 458245951 564022451 364127033 453165091 2165447958 -2448208123 4561520141 2725700419 -3717053352 7808009729
313235113 459306446 725787443 514363988 610970048 2328082313 -2460268136 4608098812 2884512431 -3736550705 7859956971
307391631 458195495 906989975 682166915 786549762 2492831458 -2455035753 4643661610 3065792881 -3784331188 8007560589
292634528 445425413 1116026440 881357463 991735489 2664943177 -2454169060 4765471662 3222437941 -3751932949 8023533380
279809466 432939166 1334546849 1091131212 1206661597 2861583277 -2490155793 4988389357 3384985252 -3708960383 8016930782
265462296 414782532 1558722006 1311856512 1429898154 3065542921 -2548302344 5298817683 3534687511 -3639268784 7985778026
253157307 396799828 1783014412 1534688902 1654108935 3280585496 -2627711279 5659920576 3691822815 -3584210884 7995008440
251269950 377654683 2000323214 1762337051 1877407577 3535287142 -2795531353 6236655401 3817551168 -3447932347 7815702147
253517800 361503285 2245424918 2018462983 2128666239 3813674049 -2951466924 6803593386 3996692015 -3377533946 7825663617
337660311 405071881 2444670884 2253237602 2346144053 4160228949 -3201026361 7634297566 4169584328 -3222450309 7685368292

383744 0 0 0 0 7453499 -20569932 146870721 19515256 -70876736 673626325
2572215 1853761 385 297 37 34680135 -111394207 518934192 77031634 -283902522 1510815065
8939620 6529615 812 585 68 94801125 -267895416 1014097104 157654443 -516385395 2248552657
19811246 15395804 1013 738 159 181360919 -460783432 1533895087 259480118 -772628420 2984068777
34881514 28375123 2549 1824 421 290060691 -683697593 2084052059 379589954 -1055889711 3753990732
51947251 42817848 2521 1711 284 417482712 -952533164 2744079530 511818728 -1374931093 4610749260
72223015 62747409 4788 3300 656 551937293 -1201894622 3284166447 666791256 -1712877085 5454568942
98673410 94711926 6786 3888 1116 691681590 -1397103871 3571205406 883815856 -2121435148 6350793988
137239440 141076072 9405 4112 1967 855819241 -1581614602 3737549588 1174517619 -2623147061 7354319417
193187399 215438826 67740 13273 20453 1052144986 -1748288799 3733722342 1623425171 -3385686410 8854031348
242134464 304288506 44407017 6476174 16944808 1302826484 -2004820031 4062940085 1974124097 -3687958381 8841628093
293897811 392616263 130933989 38512126 70991222 1696233802 -2504004628 4994401500 2172375340 -3493428962 7479802603
329246147 422702865 233734999 124148110 170332320 1932643073 -2636375339 5066566733 2355187867 -3559039263 7409987229
336053907 425233973 373649148 256476990 309549613 2085469715 -2628535989 4993868345 2478179666 -3516363969 7271310971
337253437 427468037 529686193 403822757 462473688 2240650157 -2619312952 4961421519 2625880119 -3505925208 7233108160
334412493 426375616 691198731 558005570 621013505 2396052473 -2622536265 4995825752 2780862831 -3517517519 7279030965
328141507 423020359 871032419 729594817 797146210 2562312206 -2627777586 5062716064 2949703374 -3534401523 7357702546
313073195 409025461 1078886232 931589973 1002496944 2732321279 -2625751758 5183035288 3106313333 -3502149196 7383227499
299838303 396423596 1296399324 1143253882 1217365595 2924976681 -2654111071 5384202877 3277089502 -3478454316 7432011532
283835436 379296405 1520961389 1364531063 1440550658 3117355637 -2686616449 5630986929 3444723504 -3452736102 7517784621
271758516 360570874 1743879524 1589399822 1664760056 3336296221 -2777726242 6019213301 3599792712 -3391720166 7517582223
268035169 342733206 1961898287 1817147053 1887981944 3582123618 -2926537165 6549350783 3741987170 -3294842280 7440408555
266289860 330218936 2209669846 2071283828 2139107510 3839630799 -3035448294 7003225797 3946376173 -3283661514 7598569942
343417946 383105059 2415846841 2298662455 2355671894 4152372485 -3204787952 7643143762 4158164229 -3218060721 7674783146

472741 0 0 0 0 9446308 -23453676 181832866 13917116 -46392190 489813697
2595222 2107829 413 353 44 38634071 -126179255 619921697 63788023 -223022075 1170132482
8861107 7265822 860 705 83 103637718 -300139563 1177327171 138850507 -438796177 1869469074
19727673 16632973 1071 901 184 193235278 -506829536 1752055766 236923441 -678765768 2548229609
35158801 29474036 2636 2283 529 308295392 -749618989 2368056365 348133636 -933603453 3229752136
51032843 45527254 2529 2088 297 431212113 -1018238871 3048720995 482010062 -1244705505 4049482453
71093096 65380327 4807 3994 665 568717013 -1283091976 3644096770 630942853 -1557696037 4808298299
98454643 95657410 6189 4710 918 722087542 -1512558719 4022197738 824477536 -1899928920 5512283233
137708836 139635823 7461 5048 1635 905728999 -1744637153 4308393929 1079401070 -2302933644 6235095842
197800927 206229638 21174 11495 6656 1142999858 -1986059349 4452266640 1441117648 -2858428210 7206146291
267961706 315710616 14175639 2220429 5593928 1428808558 -2285063472 4732918555 1930750609 -3452233708 7882484982
332889014 391503690 93805535 42613991 63205445 1865309712 -2833732386 5690861240 2127801159 -3340555663 6896260520
356167816 405758556 203734518 144185059 171378975 2054902392 -2897249388 5672452600 2258950359 -3325720157 6736795044
357966269 404107237 345731552 282958293 312753208 2186112522 -2857183366 5551536326 2371658765 -3265558279 6586797633
357913551 403845367 501071787 434427765 466539929 2336044813 -2843896318 5518630130 2512096984 -3239347090 6523326357
354956961 401097518 661324058 591573861 625445424 2489265467 -2846586553 5555590009 2662067937 -3240213546 6553865644
349003741 396367744 839506739 765820777 801775993 2653569203 -2849005801 5612881071 2830156115 -3256317844 6640176396
333342406 382074191 1046725552 969349832 1007249780 2813957894 -2825040827 5676301035 2996958792 -3251161501 6744377645
319441952 370591709 1263818180 1181492523 1221899194 2993323927 -2820305605 5789137702 3186857325 -3274047189 6915848993
303061223 354140473 1487951768 1403310059 1444926832 3179493660 -2838074577 5996376904 3364154902 -3271235935 7062859997
292451159 334440627 1708747826 1630305278 1668964431 3407576863 -2951710451 6436328639 3514019359 -3196487970 7032852515
285248112 321900941 1929745415 1854546312 1891597482 3621669286 -3024816342 6783024202 3694527104 -3191448022 7185945184
282775559 313852826 2178226612 2106332955 2141694424 3866360548 -3103002023 7163144455 3914671644 -3214802633 7431247075
368939731 387111341 2382174158 2321610951 2350723563 4163295686 -3218831214 7676450759 4159395405 -3209256234 7653625550

433334 0 0 0 0 12149228 -27648064 232135040 10103611 -31021170 357123853
2399389 1969658 389 370 47 44965560 -149214516 758271552 52815757 -178494690 923168539
8526937 7890819 793 745 79 113047919 -336742003 1367338432 124342727 -379238609 1574674271
18953691 17668429 1019 970 208 207391708 -560357699 1994948910 219465654 -609528770 2226547013
33132196 32111461 2548 2327 510 317897574 -800515348 2618168373 334796896 -865432393 2900010217
49587450 47581433 2334 2234 305 447765576 -1089889855 3361124145 461455927 -1154880256 3654633768
69474617 67555826 4451 4243 663 588321755 -1368771528 4005057903 606203370 -1449944881 4352460915
97193131 97010233 5573 5027 868 751595846 -1627956891 4470579457 786643219 -1751276391 4931216345
138409752 138514129 6220 5578 1492 960143843 -1914855008 4887741701 1010503451 -2080059897 5462669579
200501824 202259534 14714 12614 5016 1231080079 -2235476995 5229852504 1318124688 -2496393146 6061957373
289465160 308706975 53708 27970 27080 1583779064 -2608309978 5508332902 1807735349 -3131104003 6911011403
363511169 381422512 66912101 51850603 58888815 1991690017 -3063107829 6159850622 2077171307 -3228252764 6549669601
374567967 389023003 181668941 163964334 172576924 2130528171 -3053984130 6041021331 2192910388 -3186096535 6369757244
373844046 387087528 323877720 305398852 314481835 2249044328 -2995701165 5892304139 2307239939 -3125662130 6223107926
373101148 386366549 478450340 458770830 468485849 2392851269 -2972537618 5838837645 2450299659 -3103889975 6174040430
369754122 383214516 638023796 617308743 627548791 2544916591 -2975831275 5879150689 2599453017 -3101203339 6197677683
363948651 377655684 815035116 793271885 804038133 2710164646 -2983309848 5949652717 2764275494 -3108686624 6266080442
348354009 362785984 1021283126 998145897 1009603098 2870051075 -2959843895 6013455420 2929979838 -3100511710 6366426289
334825291 350124075 1236930749 1212199791 1224439824 3051050878 -2961225520 6140713304 3115472352 -3113321465 6518765028
319847012 333603595 1459257545 1435165962 1447077608 3244711749 -2994164084 6375489945 3291442160 -3103006835 6643178635
305581147 317112596 1682645351 1660000754 1671183548 3444162400 -3040190481 6649771088 3472465955 -3104911128 6807406036
296457976 306719147 1904914829 1882951975 1893727401 3645892880 -3084671139 6926558313 3665896404 -3130242551 7036721149
292029988 300802828 2154626479 2133492523 2143750585 3881685839 -3143039010 7258641560 3895091870 -3173994850 7332868254
373951610 379082561 2362504536 2344550217 2352536668 4160165328 -3215582573 7668680715 4158873115 -3212420222 7661142229
```

## Appendix C. Disk integrals for acute triangles

The levels \(U_i\) in (12b) are these integers divided by \(10^7\).
```
10000000 9722145 9357570 9034605 8586475 8152465 7709777 7128932
6650239 6102378 5763538 5286012 4935598 4436677 3999274 3476586
3069445 2774169 2308527 1956242 1706854 1369256 1004026 972012
770322 703267 640602 537592 421677 328670 250537 187094
136939 97910 68265 46326 30537 19510 12053 7182
4116 2263 1189 596 283 127 100
```

Write \(\ell(x)=x(\log|x|-1)\) with \(\ell(0)=0\), and take \(0<A\le B\) by symmetry. If \(A^2+B^2\le1\) there is no acute contribution. Otherwise let
\[
 t=\sqrt{|1-B^2|},\quad l=\sqrt{(1-B^2)_+},\qquad
 \begin{split}
 C(x)&=\ell(1+x)+\ell(1-x),\\
 H(x,B)&=\ell(x+1-B)+\ell(x+1+B)\\
       &\hspace{9mm}-\ell(x+B-1)-\ell(x-B-1).
 \end{split}
\]
Then
\[
 \mathcal W(A,B)=C(A)-C(l)
           -\mathbf1_{\{B\le1\ \mathrm{or}\ A^2>B^2-1\}}\,[H(A,B)-H(t,B)]. \tag{C1}
\]
Indeed at radius \(p\) the upper bound on \(\cos\phi\) is \(\min(p,1/p)\). The lower bound is \(\max(0,(1+p^2-B^2)/(2p))\). There is a nonempty interval for \(l<p<A\), since \(A\le B\). The angle integral of \(2/\sin\phi\) is the difference of twice the inverse hyperbolic tangents of the upper and lower bounds. The upper term is \(\log((1+p)/|1-p|)=C'(p)\). The lower term, where positive, is
\(\log(((p+1)^2-B^2)/(B^2-(p-1)^2))=\partial_p H(p,B)\).
It enters on \(t<p<A\) when the indicator in (C1) equals one. This proves (C1), including the convergent improper integrals by continuity of \(\ell\).

The two restricted disk integrals satisfy
\(\mathcal W_0(A,B)=\mathcal W(\min(1,A),\min(1,B))\) and, without ordering \(A,B\),
\[
 \mathcal W_1(A,B)=
 \begin{cases}
 0&A\le1,\\
 \mathcal W(A,B)-\mathcal W(1,B)&A>1,\ B\le1,\\
 [\mathcal W(A,A)-\mathcal W(1,1)]/2&1<A\le B,\\
 \mathcal W(A,B)-[\mathcal W(B,B)+\mathcal W(1,1)]/2&A>B>1 .
 \end{cases}
\]
When the upper radii agree and exceed one, removing the unit lens leaves two equal contributions according as \(p>q\) or \(q>p\). If the upper radius for \(p\) is larger, the remaining strip with \(p>B\) and \(p>1\) contributes entirely.

For the other integrals identify the two-dimensional triangle with its copy in the complex plane with vertices \(0,1,p e^{i\phi}\). Write \(2p e^{i\phi}-1=v e^{i\psi}\). The two unit disks give \(|\cos\psi|\le (3-v^2)/(2v)\), and on this lens the acute condition is \(v>1\), since the angle opposite side 1 is the largest. Twice area divided by height becomes \(dv\,d\psi/\sin\psi\). Thus the density in \(1<v<\sqrt3\) is \(2\operatorname{arctanh}((3-v^2)/(2v))\). Define
\[
 B_h(x)=\ell(x-h)+\ell(x+1)-\ell(x-1)-\ell(x+h).
\]
The density is \(B_3'(v)\) by factoring \(2v\pm(3-v^2)\). With the additional weight \(1/v^2\) take the reciprocal variable, obtaining \(B_{1/3}'(1/v)\) as the density in increasing order of that variable. Hence, putting \(w=\max(1,\min(A,\sqrt3))\),
\[
   \mathcal P(A)=B_3(w)-B_3(1),\qquad
   \mathcal R(A)=B_{1/3}(1/w)-B_{1/3}(1/\sqrt3) .
\]

**Rational enclosures.** In `logfast` for positive arguments extract a power \(2^k\) by integer comparisons, leaving \(1\le x<2\). Use \(u=(x-1)/(x+1)\), and evaluate \(2\sum_{j=0}^{31} u^{2j+1}/(2j+1)\) with the input, powers and terms rounded outward at scale \(10^{26}\). The positive remainder is at most \(9u^{65}/(4\cdot65)\) since \(u\le1/3\). Enclose \(\log 2\) by the same series with 33 terms and exact fractions plus the tail bound given under Reproducibility. The sign of \(k\) determines the two endpoints when multiplying. The checker verifies the final logarithm width is at most \(1000\) units for every nonzero primitive argument. The primitive uses the midpoint and rounds down to the same scale. The error is below \(10^{-21}\) because every argument has absolute value at most 100. At zero \(\ell\) is evaluated exactly.

Square roots in the geometry are rounded down in units of \(10^{-30}\). All branching tests for (C1) and the extra integrals use rational comparisons of squares. Taking a minimum or a maximum, or a reciprocal on \([1,\infty)\), does not increase this rounding error. Perturbing a primitive argument by \(h\) with \(|h|\le10^{-30}\) changes \(\ell\) by less than \(10^{-27}\). Indeed integrate \(|\log|x||\) along the interval. Within \([-1,1]\) the integral is at most \(2\cdot10^{-30}(1+30\log 10)\) by splitting at zero and monotonicity on each side. The rest contributes at most \(10^{-30}\log 100\). These bounds use \(\log 10<3\). Thus \(10^{-19}\) covers the total error in any displayed combination with at most 12 primitive terms. The code pads in both directions for (C1) and rounds outward to units of \(10^{-17}\), using lower enclosures for subtracted quantities and the upper ones otherwise. The same padding and upward rounding give upper bounds for \(\mathcal P,\mathcal R\), with exact zeros outside the relevant range. The subsequent sums in (12b) have nonnegative weights. Within a level interval the primitive is a linear combination of \(c_a(y),y,f_a(y)\) and a constant, plus the quadratic term. The chords in (13) use convexity of the true \(D\) separately below and above its knot \(a\).

## Appendix D. A signed measure certificate for the matrix Nash inequality

The pairs \((n,w)\) defining \(\mathcal A\) in (16b) are the following integers.

```
    (42, 506561735), (43, 3423516684), (73, 1278244295), (74, 2522376369),
    (103, 511189509), (104, 3242712465), (133, 864736266), (134, 2857323099),
    (163, 2204660219), (164, 1479784125), (192, 1250713060), (193, 2372075216),
    (221, 2945984695), (222, 528570976), (246, 176994061), (247, 2583507056),
    (263, 1714113446), (282, 2843158981), (301, 158830518), (302, 1695772683),
    (316, 177266604), (317, 2247854651), (339, 71979772), (340, 3017696147),
    (364, 1465547685), (365, 1523298731), (387, 2582076366), (404, 339747287),
    (405, 1447799562), (414, 369958194), (415, 223467052),
```

Here are details of the verification of (16b), including the rounding rules. Write \(s=\sum w/10^9\). For \(|\xi|\ge8\), \(m(\xi)\ge64-2/8-s>\kappa\). By evenness it remains to cover \([0,8]\). Use 512 closed intervals of half-width \(h=1/128\) and centers \(x=(2i+1)h,\ 0\le i<512\). We enclose the degree-six Taylor polynomial of \(m(x+hz)\) at \(z=0\) on \([-1,1]\). The total error budget is
\[
           E=(52+s)(26h)^7/7!+10^{-30}<10^{-6}.
\]
The first term bounds the Taylor remainder by differentiating the finite measure transform seven times. Its total variation is \(52+s\), and its support is contained in \([-26,26]\).

For the coefficient errors use the integer unit \(D=10^{56}\), with stored integers representing multiples of \(1/D\). At each center compute the exponential of \(i x/16\) through degree 50. For positive terms start at \(D\) and at step \(j\) multiply by \(x/(16j)\) and round down in these units. Each term differs from its true magnitude by less than two units by induction, since \(x/16<1/2\). Insert the four successive powers of \(i\) exactly. The remainder is at most \(2^{-51}/51!\) by Taylor's integral remainder, so the error in the complex number is below \(110/D\). Form successive powers up to 416 by complex multiplication and rounding each component down. While the preceding error is less than one, each additional multiplication increases the error by at most \((2\cdot110+2)/D\), by the triangle inequality and unit modulus of the exact factors. Induction therefore gives the uniform bound \(e=10^5/D\). The last power supplies the angle \(26x\).

Write \(I(x)=\sin(26x)/x\). Compute its first seven values \(I^{(j)}(x)\), \(0\le j\le6\), from
\[
 x I^{(j)}(x)=26^j\sin(26x+j\pi/2)-j I^{(j-1)}(x)
\]
with the last term omitted at \(j=0\). The error bound is \(e_j=(26^j e+j e_{j-1})/h\), with the same convention, because \(x\ge h\). The cosine sum's \(j\)-th derivative has error at most \(s\,26^j e\). The coefficient errors on the unit interval are together at most \(\sum_{j=0}^6(2e_j+s\,26^j e)h^j/j!<10^{-30}\). All arithmetic beyond the trigonometric approximations just described is rational.

Set \(u=(1+z)/2\) and write the resulting approximate polynomial as \(\sum_{j=0}^6 p_j u^j\). It is a convex combination of the seven numbers
\[
           B_i=\sum_{j=0}^i p_j\,\frac{\binom ij}{\binom6j},\quad 0\le i\le6,
\]
with weights \(\binom6i u^i(1-u)^{6-i}\). This follows by the binomial theorem applied to each monomial. If every \(B_i>\kappa+E\), the interval passes. Otherwise subdivide at the midpoint. Repeatedly replace the current list by successive pairwise averages, retaining each list's first and last entries. The first entries in forward order and last entries in reverse order are the coefficients for the two halves. Indeed the left list at index \(i\) has entry \(2^{-i}\sum_{j=0}^i\binom ij B_j\), which by binomial expansion gives the original polynomial at \(u/2\). Reversal gives the other half. The original error bound still holds for each subinterval. All 533 final subintervals pass with at most seven subdivisions in depth. This verifies (16b) including the origin and all possible narrow minima.

## Appendix E. Refinement of the two gradient estimates

This appendix improves the \(1.13184\) bound in (16h) to \(1.13124\). The previous proof can be read independently. The improvement uses three changes. First we decrease the exponent in the derivative in the first direction, using the loss in the compression estimate. Second, we change the weight in the integral over energy in the other two directions. Third, we dilate the coordinates by different amounts before averaging.

### E.1. The first direction

Let \(u_i\) be the original smooth compactly supported orthonormal family on \(\mathbb R^3\), \(u\) the column of its entries, \(Q=u u^*\), \(\rho=u^*u\). Write \(x=(x_1,x_2,x_3)\). Take any positive scalar weight \(a\) as in Section 4.3. Set
\[
 e=1/32,\quad s=1-e,\quad \nu=1+3e^2/4,\quad
 G_e(x_1)=\int\operatorname{sgn}(y_1-x_1)a(y)^{2+e}Q(y)\,dy .
\]
We claim, for the transverse family \(\psi_i=a^{3/4}u_i\) at each \(x_1\),
\[
 \int|\partial_1 u+(s/2)(\partial_1\log a)u|^2
       +\frac{\nu}{3}\int a^6\rho
                       \ge 2\int \operatorname{tr}D_\psi^2\,dx_1 .        \tag{E1}
\]
To see this, subtract \(a^s G_e u\) inside the derivative square. Its cross term integrates to \(\int\operatorname{tr}G_e' a^s Q\), by the product rule. Because of the sign, the resulting lower bound for the derivative term plus \(\|a^s G_e u\|_2^2\) is
\[
   2\int_{x_1=y_1} a(x)^s a(y)^{2+e}\operatorname{tr}Q(x)Q(y)
                      \,dx_1\,dx_2\,dx_3\,dy_2\,dy_3 .
\]
Average the two orders of \(x,y\) and use the arithmetic-geometric mean to get at least the right side of (E1). The trace of the product is nonnegative.

Write \(S=\int a^6\rho\), \(D=\int a^2 Q\) and \(L=S-\operatorname{tr}D^3\). As in (16w),
\(\|aG_0 u\|_2^2=(S-L)/3\) by integrating \((\operatorname{tr}G_0^3)'\). Here \(G_0\) denotes the same field with exponent 2 in the integral. The compression of multiplication by \(a^4\) is at least the square of the compression of \(a^2\), by inserting the orthogonal projection onto the original span in the norm square. Hence
\[
  L\ge S-\operatorname{tr}\left(D\int a^4 Q\right)
   =\frac12\iint (a(x)^2-a(y)^2)^2(a(x)^2+a(y)^2)
                            \operatorname{tr} Q(x)Q(y)\,dx\,dy\ge0.       \tag{E2}
\]
This uses \(\int Q=I\) and positivity under a trace.

For the difference \(a^s G_e u-aG_0 u\), use Bessel in \(y\) at each fixed \(x\). The map \(v\mapsto\int u(y)v(y)\,dy\) has norm one because \(\int Q=I\). Thus the squared norm of the difference integrated in \(x\) is at most
\[
 \iint a(x)^2a(y)^4 ((a(y)/a(x))^e-1)^2
                              \operatorname{tr}Q(x)Q(y)\,dx\,dy .
\]
After symmetrizing, its bound by \(e^2 L/4\) follows from (E2) and the scalar inequality for \(t>0,\ t\ne1\),
\[
 \frac{t^4(t^e-1)^2+t^2(t^{-e}-1)^2}{(t^2-1)^2(t^2+1)}
 =\frac{\sinh^2(e v/2)\cosh((1+e)v)}{\sinh^2(v)\cosh v}\le\frac{e^2}4,
 \quad v=\log t .
\]
Indeed \(|\sinh(e v/2)|\le e|\sinh(v/2)|\) by convexity on the positive half-line. Also
\[
 \cosh((1+e)v)\le\frac{1+2\cosh v+\cosh(2v)}4
                      =\cosh^2(v/2)\cosh v .
\]
This follows from \((1+e)^2\le3/2\) and monotone convexity of \(h\mapsto\cosh(v\sqrt h)\) on \(h\ge0\), by its power series. At \(t=1\) the numerator is zero. Finally
\[
 \|a^s G_e u\|_2^2\le
      \left(\sqrt{(S-L)/3}+e\sqrt L/2\right)^2\le \nu S/3 ,
\]
which proves (E1).

### E.2. A weighted moment on the remaining rectangle

We need a variant of (16t). For this section work on a bounded open rectangle in two coordinates \(y,z\), with Dirichlet form domain \(H_0^1\). Take a positive smooth weight \(b\) and potential \(V>0\), both smooth and positive up to the boundary. Put
\[
 \alpha_y=1,\quad \alpha_z=3/4,\quad B_j=b^{-\alpha_j},\qquad
 v_j=b^{\alpha_j/2-1}v,\qquad Z_j=\partial_j\log V ,
\]
where the subscript \(j\) in \(v_j\) indicates multiplication, not a component of a vector. Write \(T_b(v)=\sum_j\int B_j|\partial_j v_j|^2\) as in Section 4.3. Define the potential form
\[
 \mathcal V[v]=\int V|v|^2+
       \sum_j\int B_j\{d_j Z_j\,\partial_j |v_j|^2-k_j Z_j^2|v_j|^2\},       \tag{E3}
\]
\[
 (d_y,k_y)=(1/96,5/4608),\qquad (d_z,k_z)=(1/8,259/2048).
\]
In this appendix \(k_y,k_z\) refer only to these two derivative costs. Integrating by parts shows that \(\mathcal V\) is bounded multiplication by the real function
\(V-\sum_j b^{\alpha_j-2}\{d_j\partial_j(B_j Z_j)+k_j B_j Z_j^2\}\).
With \(r_N\) from Section 4.3 and \(r_S=1.0011261\) we claim for any finite \(H_0^1\) family \(v_i\),
\[
  \sum_i(\mathcal V[v_i]-T_b(v_i))-2\operatorname{tr}D_v^2
             \ \le\ \frac{r_N r_S}{96\pi}\int b^2 V^3 .                   \tag{E4}
\]

Here are the spectral details. The closed form \(T_b-\mathcal V\) is bounded below. With a sufficiently large shift its norm is equivalent to \(H_0^1\), by the bounded coefficients with bounded derivatives and positive minima of the weights. The corresponding self-adjoint operator has compact resolvent. Indeed the inclusion of the form domain into \(L^2\) is compact by the sine series on the rectangle, since the uniform square sum weighted by the Laplacian eigenvalues bounds the unweighted tail. The shifted inverse maps bounded sets into bounded sets in that form domain by testing its form equation. The negative eigenvalues are therefore a finite list \(-\sigma_i\), with orthonormal eigenfunctions \(\phi_i\). The left side of (E4) is at most \(\sum_i \sigma_i^2/8\). To check this, diagonalize \(D_v\) as before, bound each term \(s\langle \phi,(\mathcal V-T_b)\phi\rangle-2s^2\) by the square of the positive part of the expectation divided by 8 on its normalized direction, and apply Cauchy–Schwarz and Bessel on the negative spectral space. The empty case is immediate.

At \(t>0\) set
\[
 r_i=(\sigma_i-t)_+^{1/2},\quad
 \rho_t=\sum_i r_i|\phi_i|^2,\quad
 \tau_t=\sum_i r_i^3|\phi_i|^2=\tfrac32\int_t^\infty \rho_v\,dv .
\]
Here the \(v\) in the integral is an energy variable. Set
\[
 q_j=b^{\alpha_j-2}\rho_t,\qquad
 T_j=\sum_i r_i|\partial_j (b^{\alpha_j/2-1}\phi_i)|^2,\qquad
 W_j=|\partial_j\sqrt{q_j}|^2\le T_j .
\]
Use the constants
\[
 p=1/16,\quad H_0=5/6,\quad w_0=63/64,\quad \zeta=89/100,\quad
 E=1+\frac{3-w_0^2}{1-2p},\qquad K=(E-2/H_0)^{-1}>0.
\]
At each spatial point write \(x=t/(KV)\) and \(v=\min(x,\zeta^{-2})\) when \(x>1\). The following multipliers are positive and continuous across both switches.
\[
 \begin{array}{c|c|c|c|c}
       & H & h_y & h_z & f\\ \hline
 x\le1 & H_0 x^{-p}&H&H&(H^2w_0)^{1/6}\\
 x>1   & H_0&H_0 v^{-1/2}&H_0 v^{-1/8}&(H_0^2w_0)^{1/6}v^{d_y}
 \end{array}                                                              \tag{E5}
\]
They are Lipschitz with positive lower bounds on the rectangle for fixed \(t\), and \(h_y,h_z\le H\). Put
\[
  F=f^{3/2}h_y^{-1/4},\quad g=F^{1/2}h_z^{1/4},\qquad
  M=f^{12}/h_y^3,\quad \omega=F^{8/3}h_z^{1/3}.
\]
In \(x\le1\) these give \(M=H w_0^2,\ \omega=H w_0^{2/3}\). For \(x>1\), \(M\le H_0 w_0^2\zeta^{-13/4}<4H_0-2\).

We will also need the trace inequality
\[
 \operatorname{Tr}(B^{1/2} C B^{1/2})^3\le\operatorname{Tr}(B^3 C^3)
\]
for \(B\ge0\) finite rank and \(C\) bounded positive with bounded inverse. To verify it, let \(s_i>0\) be the singular values of \(C^{1/2}B^{1/2}\) with singular vectors \(v_i,u_i\) so \(C^{1/2}B^{1/2}v_i=s_i u_i\). Put \(S=\sum s_i^6\), \(p_i=s_i^6/S\), omitting the trivial zero case. On \(0\le\operatorname{Re}z\le1\) use the bounded analytic function
\[
 \mathcal F(z)=\sum p_i^{1-z/2}\langle u_i,C^{3z/2}B^{3z/2}v_i\rangle ,
\]
where the inner product is linear in its second argument and \(B^z\) is zero on the kernel. On the imaginary axis its modulus is at most one by the operator norm bound. On the opposite boundary it is at most \(\|C^{3/2}B^{3/2}\|_{\rm HS}\) by Cauchy–Schwarz and invariance under the imaginary powers on the relevant supports. The three-lines estimate gives \(S^{1/6}=\mathcal F(1/3)\le\|C^{3/2}B^{3/2}\|_{\rm HS}^{1/3}\). This estimate follows by dividing by the positive right boundary bound raised to \(z\), multiplying by \(\exp(\varepsilon(z^2-1))\), applying the maximum modulus principle on expanding rectangles and sending \(\varepsilon\) to zero. Raising to the sixth power proves the trace inequality.

**The tilted square.** In (16w) use the \(y\) direction, rows \(\sqrt{r_i} f b^{-1/2}\overline{\phi_i}\) and multiplier \(A=b f^2/h_y\). The boundary matrix in that square has entries obtained by compressing multiplication by \(f^4/h_y\) between factors \(\sqrt{r_i},\sqrt{r_j}\). The trace inequality just proved with \(B=\sum r_i|\phi_i\rangle\langle\phi_i|\), \(C=f^4/h_y\), bounds its trace of the cube by \(\int M\tau_t\). The resulting \(y\) kinetic term is weighted by \(B_y h_y\) and its differentiated rows have log multiplier derivative \(\partial_y\log f\) in addition to the base form derivative.

As in (16s), the right side is at least twice the trace of the square of the transverse Gram matrix for
\(\psi_i=\sqrt{r_i}F b^{-1/4}\phi_i\), integrated in \(y\). Use (16c) with parameter 4 on the \(z\) line after the change of variable with speed \(\widetilde b=b^{3/4}F h_z^{-1/2}\), replacing \(\psi_i\) by \(\widetilde b^{-1/2}\psi_i=\sqrt{r_i}g b^{-5/8}\phi_i\). Extend by zero after the change of variable. This is legitimate for \(H_0^1\) on an interval and positive Lipschitz speed bounded away from zero. Indeed the change of variable and product act boundedly from \(H_0^1\) to \(H_0^1\) by the scalar derivative formulas and approximation. Inequality (16c) extends to these vectors by approximation in \(H_0^1\) with smooth test functions. That convergence gives uniform convergence by the integral of the derivative on a bounded interval, convergence of Gram matrices and weak lower semicontinuity of the gradient of the norm, by its uniform \(H^1\) bound. Slicing \(H_0^1\) functions on the rectangle gives such line functions almost everywhere by Fubini applied to an approximating sequence with summable \(H^1\) errors. The multipliers are Lipschitz for each \(t>0\). The norm derivative conventions used earlier hold by the same argument on almost every line.

In this line estimate the local power is \(\widetilde b^{-2/3}(F^2 b^{-1/2}\rho_t)^{5/3}=b^{-4/3}\omega\rho_t^{5/3}\). Use \(P,b_y,b_z\) for the derivatives of \(\log H,\log f,\log g\) with respect to \(\log V\), respectively. Thus \(\partial_j H=P H Z_j\), for example. Write \(\delta_y=0,\delta_z=1/9\). Combining the squares and expanding their derivatives gives
\[
 0\le \int\left(\frac M3\tau_t-K_N b^{-4/3}\omega\rho_t^{5/3}\right)
   +\sum_{j=y,z}\int B_j h_j
     \left[T_j-\delta_j W_j+
          (1-\delta_j)(b_j Z_j\,\partial_j q_j+b_j^2 Z_j^2 q_j)\right].       \tag{E6}
\]
The term \(-\delta_z W_z\) includes the indicated changes of the cross and square coefficients since it comes from differentiating \(g\sqrt{q_z}\). This accounts for both \(h_y\) and \(h_z\) even in the middle part of (E5).

**Using the eigenvalue equation.** The weak equations tested by \(H\phi_i\) and summed with weights \(r_i\) give
\[
 \sum_j\int B_j H T_j
  =\int H[(V-t)\rho_t-\tau_t]
    +\sum_j\int B_jH\left[
       (d_j-P/2) Z_j\partial_j q_j + (d_j P-k_j)Z_j^2 q_j\right].
\]
The factor \(P/2\) comes from differentiating \(H\) in the kinetic pairing. The multiplier form (E3) paired against \(H\phi_i\) differentiates \(Hq_j\). Both identities follow by taking real parts.

In (E6) replace \(h_j T_j\) by \(H T_j-(H-h_j)T_j\) and use the weak equation. Since \(T_j\ge W_j\), the remaining derivative terms divided by \(B_jH\) are at most
\[
 -(1-r)W_j+(r b_j+d_j-P/2)Z_j\partial_j q_j
                  +(r b_j^2+d_j P-k_j)Z_j^2 q_j,\qquad
 r=(1-\delta_j)h_j/H .
\]
They are nonpositive if
\[
 k_j\ \ge\ d_j^2+P^2/4+\frac{r}{1-r}(b_j+d_j-P/2)^2 ,                     \tag{E7}
\]
by \(|\partial_j q_j|\le2\sqrt{q_j W_j}\) and completing a square. At \(r=1\) the last term is taken to be zero only if \(b_j+d_j=P/2\), which holds wherever it is needed. The slopes, directly from (E5), are
\[
\begin{array}{c|ccc}
 &P& b_y& b_z\\ \hline
 x<1 &p &p/3&3p/8\\
 1<x<\zeta^{-2}&0&-d_y&-3d_y/4-1/16+1/32\\
 x>\zeta^{-2}&0&0&0 .
\end{array}
\]
For the middle row use \(r\le1\) and \(r\le8/9\) respectively. For the last row use \(r=\zeta\) and \(r=(8/9)\zeta^{1/4}<(8/9)\cdot0.972\). The verifier checks all the cases of (E7), including equality in the first row. The switch sets cause no extra term since the functions are continuous, only first derivatives of these multipliers occur, and \(\nabla V=0\) almost everywhere on each level set.

Consequently
\[
 0\le\int [H(V-t)\rho_t-(H-M/3)\tau_t-K_N b^{-4/3}\omega\rho_t^{5/3}].
\]
Integrate in \(d\nu=2\,dt/(\pi\sqrt t)\) and add \(\int\!\int 2t\rho_t\,d\nu=\sum\sigma_i^2/2\), by the beta integral with both parameters \(3/2\). The expression for \(\tau_t\) then yields
\[
 \frac12\sum\sigma_i^2\le
 \iint\left[\mathcal B(t)\rho_t-K_N b^{-4/3}\omega\rho_t^{5/3}\right]d\nu ,
\quad
 \mathcal B(t)=H(V-t)+2t-
     \tfrac32\sqrt t\int_0^t(H(s)-M(s)/3)\frac{ds}{\sqrt s}.
\]
Only a bounded range of \(t\) has nonzero \(\rho_t\) or \(\tau_t\), and the coefficients \(H,M,\omega\) grow at most as \(O(t^{-p})\) at zero, with \(p<1/2\). All exchanges are finite. For instance \(\rho_t^{5/3}\) is integrable uniformly in \(t\) by the two-dimensional \(H^1\) estimate in Section 5 applied to the finitely many eigenfunctions extended by zero, and interpolation.

For \(x=t/(KV)\le1\), direct integration gives
\[
 \mathcal B(t)=V H_0 x^{-p}\mathcal P(x^{1/16}),\qquad
 \mathcal P(u)=1-(1+J)u^{16}+Ju^{17},\qquad J=2K/H_0.
\]
Indeed \(EK=1+J\). This polynomial decreases from 1 to 0 on \([0,1]\) since \(0<J<16\). For \(x>1\), \(\mathcal B(t)/\sqrt t\) has derivative
\(-H_0 V/(2t^{3/2})+(2-4H_0+M(t))/(2\sqrt t)<0\). This range adds no positive term. Now maximize the integrand in \(\rho_t\), at the cost of
\[
    \frac{r_N}{15\pi}\,b^2\frac{\mathcal B(t)_+^{5/2}}{\omega^{3/2}}.
\]
Using \(x=u^{16}\) in the resulting integral and dividing by 4 gives \(\sum\sigma_i^2/8\) bounded by the right side of (E4) provided
\[
    \frac{16\sqrt K\,H_0}{5\pi w_0}\,16\int_0^1 u^6\mathcal P(u)^{5/2}\,du
                         \le r_S .                                       \tag{E8}
\]
For its certificate divide \([0,1]\) into 512 equal intervals. On each choose \(c\) the upper square root of \(\mathcal P\) at its midpoint, rounded up in units of \(10^{-15}\). Since \(c>0\), use \(\mathcal P^{5/2}\le (\mathcal P^3+c^2\mathcal P^2)/(2c)\). Integrate the polynomials exactly and round each interval's integral with weight \(u^6\) up in units of \(10^{-22}\). The resulting upper bound including the factors in (E8) is below \(1.00112607\). This proves (E4).

### E.3. Recombining the three coordinates

Take a rectangular box containing all the original supports in its interior. In (E1) use the transverse functions \(\psi_i=a^{3/4}u_i\). Apply (E4) to these functions in the other two coordinates with
\[
  Y=(\rho+\delta)^{1/2},\qquad R'=r_N r_S,\qquad
  a=(8\pi/(R'\nu^2))^{1/9}Y^{2/9},\quad
  b=a^{3/4},\quad V=(32\pi/R')^{1/2}Y .
\]
For \(\delta>0\) the weights are positive smooth up to the boundary. All integrated quantities from (E4) are defined directly from the original orbitals or weights, with no spectral choices left. The \(2\operatorname{tr}D_\psi^2\) term cancels. The combined lower bound, before the derivative terms of (E3), is
\[
       \int \left[a^{3/2}V\rho-\frac{R'}{96\pi}a^{3/2} V^3
                                     -\frac{\nu}{3}a^6\rho\right].
\]
The integrals here are over the box. In the limit it becomes
\((8\pi/R')^{2/3}\nu^{-1/3} I\), by substitution or successive maximization in \(V,a\). This follows by dominated convergence on the fixed box.

Write \(T_j^0=\int|\partial_j u|^2,\ W_j^0=\int|\partial_j\sqrt\rho|^2\) for the original family. Since \(b^{\alpha_j/2-1}\psi_i=a^{\xi_{j+1}/2}u_i\) for transverse indices \(j=1,2\) denoting \(y,z\), the derivative costs from the transverse kinetic form are as in (16g) before averaging. In (E3) the \(d_j\) term sums to
\[
 d_j\int a^{-\xi_{j+1}}(\partial_{j+1}\log Y)\,
                  \partial_{j+1}(a^{\xi_{j+1}}\rho)
       \ \longrightarrow\ 2d_j(1+\xi_{j+1}/9) W_{j+1}^0 .
\]
The subtracted \(k_j\) term tends to \(k_j W_{j+1}^0\). All gradient limits use \(\rho|\nabla\log Y|^2\le|\nabla\sqrt\rho|^2\) almost everywhere and the domination in Section 4.2. It follows that
\[
 \sum_{j=1}^3(T_j^0+C_j W_j^0)\ge (8\pi/R')^{2/3}\nu^{-1/3} I,\qquad
 \begin{cases}
 C_1=(1+s/9)^2-1,\\
 C_2=(13/12)^2-1-2(13/12)d_y+k_y,\\
 C_3=(17/16)^2-1-2(17/16)d_z+k_z.
 \end{cases}                                                            \tag{E9}
\]
The last coefficient is negative. The extra derivative contribution in (E3) enters with a favorable sign.

For any positive triple \(v\), replace \(u(x)\) by \((\prod v_j)^{1/4} u(\sqrt{v_1}x_1,\sqrt{v_2}x_2,\sqrt{v_3}x_3)\). This preserves orthonormality, multiplies \(T_j^0,W_j^0\) by \(v_j\), and multiplies \(I\) by \((\prod v_j)^{1/3}\). Then average the six permutations of the coordinates and divide by \(\sum v_j/3\). Use
\[
  l=(1,1,1.024),\qquad m=(1,1.015,1.049),\qquad
  A(v)=\frac{3(\prod v_j)^{1/3}}{\sum v_j}.
\]
For the first estimate multiply (16c) by \(l_3\) and use \(b=4\pi/(l_3 R_X)\) before averaging. Then (14a) still pays exactly the quadratic penalty. The energy on the left becomes \((2+l_3)T/3\), while the power term is multiplied by \(l_3^{1/3}\) and the gradient gain by \(l_3\), compared with (16d). Divide by \((2+l_3)/3\). Apply the dilation and permutation procedure with \(m\) to (E9). This gives
\[
 \begin{split}
 T&\ge K_{\rm cl}\,k_a I+g_* W_0,\qquad
  k_a=A(l)(R_X r_N)^{-2/3},\quad g_*=\frac{l_3}{9\sum l_j},\\
 T&\ge K_{\rm cl}\,k_b I-c_* W_0,\qquad
  k_b=A(m)\frac{(8\pi/R')^{2/3}}{K_{\rm cl}\nu^{1/3}},\quad
  c_*=\frac{\sum m_j C_j}{\sum m_j}.
 \end{split}
\]
In particular \(0.0376<g_*<0.0377,\ 0.1209<c_*<0.1210\). Eliminate \(W_0\) as in (16h), obtaining the refined constant
\[
 \boxed{\displaystyle
 R_E=\left(\frac{c_*+g_*}{c_* k_a+g_* k_b}\right)^{3/2}},
 \qquad 1.131230807106688<R_E<1.131230807106689 .                 \tag{E10}
\]
The kinetic ratio to \(K_{\rm cl}\) is between \(0.921083884997469\) and \(0.921083884997470\). This factor also gives a spectral inequality by Section 5.

## Appendix F. A conditional factor below 1.10 for arbitrarily many orbitals

Here is a separate application of the line inequalities. It gives \(1.098535\) in dimension three under an additional, quantitative condition on one marginal. This condition cannot simply be assumed in the main problem.

Take a finite smooth compactly supported orthonormal family \(u_i\), \(1\le i\le n\), in the plane with values in a separable Hilbert space, and let \(U\) have rows \(u_i^*\). Set \(Q=UU^*\), and write the marginal in one direction as
\[
  M(x)=\int Q(x,y)\,dy,\qquad h(x)=\operatorname{tr}M(x)/n .
\]
In three dimensions the remaining scalar coordinate is included in the fiber. A simple sufficient hypothesis is
\[
                   M(x)\le d\,h(x) I_n,\qquad d\ge1 .                    \tag{F1}
\]
It says that on each slice no normalized linear combination has more than \(d\) times the average squared norm. There is no lower bound on the smallest eigenvalue. We will prove, for \(K=5.834\),
\[
             T_{xy}\ge \frac{K}{d}\int\operatorname{tr}Q^2 .               \tag{F2}
\]
Thus (14)–(16) give the factor \(2\pi d/K\) for the corresponding three-dimensional spectral trials. Equivalently, maximizing the potential in those trials gives the kinetic estimate with coefficient \(K_{\rm cl}(2\pi d/K)^{-2/3}\). This factor is below \(1.077\) at \(d=1\) and below \(1.098535\) for \(d\le51/50\). Here \(d\) denotes a ratio, not the spatial dimension. For example, take any \(n\) functions \(f(x)g_i(y,z)\) with \(f\) normalized and the \(g_i\) orthonormal. Their marginal has \(d=1\). For normalized products with mutually disjoint supports in \(x\), on the other hand, (F1) requires \(d\ge n\). In the scalar plane case \(n=1\) this gives a check above the explicit one-state ratio in the audit.

In fact one may use a smaller averaged value of \(d\) in (F2), as shown below. This allows exceptional slices on which (F1) fails.

**Proof.** Put \(s(x)=\int_{-\infty}^x h(t)\,dt\). Since \(\int h=1\), this changes variables to \(0<s<1\). Work on the images of the connected components of \(\{h>0\}\), where the change is smooth. These disjoint intervals have lengths summing to one. Write \(h\) also for the function of \(s\), and \(V(s,y)=U(x,y)/\sqrt h,\ P=VV^*\). Then
\(\int\operatorname{tr}P\,dy=n,\ \int P\,dy\le d I_n\).
With a prime denoting differentiation in \(s\), put
\[
 X=\frac1n\int \|V'\|_{\rm HS}^2dy,\quad
 Y=\frac1n\int \|\partial_y V\|_{\rm HS}^2dy,\quad
 a=\frac1{nd}\int\operatorname{tr}P^2dy,\quad
 B=\frac1{nd^2}\int\operatorname{tr}P^3dy .
\]
Expansion of the horizontal square uses \(\operatorname{Re}\int\operatorname{tr}V'^*V=0\). Thus
\[
 \frac{T_{xy}}n\ge \int_0^1\left(\frac{(h')^2}{4}+h^2 X+Y\right)ds,\qquad
 \frac1{nd}\iint\operatorname{tr}Q^2 dx\,dy=\int_0^1 h a\,ds.
\]
Only a nonnegative derivative integral was dropped on the zero set. At each \(s\), with \(D_3=\operatorname{tr}(M/h)^3/n\) and \(D_\infty=\|M/h\|_{\rm op}^2\),
\[
   D_3 Y/d^2\ge3a^2,\qquad B\le 4 D_\infty Y/(d^2\pi^2),\qquad |a'|^2\le16 X(B-a^2).            \tag{F3}
\]
For the first inequality apply the fiber form of (15) to \(\sqrt t V\), for arbitrary \(t>0\). The trace of the cube of the Gram matrix of \(V\) is \(nD_3\). Hence \(Y\ge2t d a-t^2 D_3/3\), and optimization gives the result. For the second apply (4) to \(V/D_\infty^{1/4}\), completing its integrated Gram matrix to the identity by adding functions on disjoint distant supports. The missing positive matrix is a finite sum of rank-one terms, each realized by a separate smooth unit-mass bump in one fixed fiber direction, scaled in amplitude by the corresponding square root of the eigenvalue. The added derivative energy tends to zero as the bumps are spread out, and their local cubic terms are nonnegative. For the last inequality differentiate the trace of the square and use the real orthogonality just noted to write
\[
 a'=\frac{4}{nd}\operatorname{Re}\int\operatorname{tr} V'^*(P-da I)V\,dy .
\]
The squared norm of \((P-da I)V\) integrates to \(nd^2(B-a^2)\). Cauchy–Schwarz proves (F3).

Use \(z=2s-1,\ r=z^2\), and set
\[
 \begin{split}
 p(r)&=0.3588-0.0456r+0.00597r^2,\\
 b(r)&=3.2255+0.2512r-0.0682r^2-0.0243r^3,\\
 \phi(s)&=z p(r),\qquad \beta(s)=-z b(r)/(1-r),\qquad \gamma=3.454 .
 \end{split}
\]
The following algebraic conditions hold on \(0<s<1\):
\[
  64\phi^2<\pi^2,\quad \gamma>16(12/\pi^2-1),\quad C=3-(4+\gamma)\phi^2>2,
\quad
  -(\beta'+\beta^2) C\ \ge\ (K-2\phi'-2\beta\phi)^2 .                       \tag{F4}
\]
The verifier multiplies the last inequality by \((1-r)^2\) and tests the resulting polynomial on 32 equal intervals of \(0\le r\le1\) by the Bernstein coefficient formula in Appendix D with 6 replaced by the polynomial degree. Explicitly, with \(D=1-r,\ \mathcal D b=2b+4r\,db/dr\), it checks that
\[
 [D\mathcal D b+r b(4-b)] C-
        [D(K-2\mathcal D p)+2r b p]^2
\]
is above \(0.001\). The other polynomial tests use one interval.

The proof through (F4) uses only the definitions and the actual ratios \(D_3,D_\infty\), so we can take any positive constant \(d\) in those calculations. Set \(\sigma=64\phi^2/\pi^2,\ D=(1-\sigma)D_3+\sigma D_\infty\), and assume just
\[
  d^2\ \ge\ \frac{\int_0^1 D Y\,ds}{\int_0^1 Y\,ds} .                     \tag{F5}
\]
The two ratios \(D_3,D_\infty\) are between 1 and \(n^2\), by the mean eigenvalue of \(M/h\) being one. Under (F1) they are both at most \(d^2\), so (F5) follows. The denominator is positive since \(Y=0\) would force \(V=0\) by square integrability in \(y\). Thus in the integrated energy lower bound we may replace \(Y\) by \(D Y/d^2\), leaving the horizontal terms unchanged.

Add the derivative \(2(\phi h a)'\) to this new energy density minus \(K h a\). By (F3) the two terms \(h^2 X+2\phi h a'\) are at least \(-16\phi^2(B-a^2)\). The part \(\sigma D_\infty Y/d^2\) pays for \(16\phi^2 B\). The remainder \((1-\sigma)D_3Y/d^2\) is at least \(3(1-\sigma)a^2\). The result is therefore bounded below by
\[
 \frac{(h')^2}4+2\phi h'a+(2\phi'-K)ha+(3-\gamma\phi^2)a^2.
\]
Subtract the derivative \((\beta h^2/4)'\). The expression becomes
\[
 \frac14(h'-\beta h+4\phi a)^2
    -\frac{\beta'+\beta^2}{4}h^2
    +(2\phi'+2\beta\phi-K)ha+C a^2\ge0
\]
by (F4). The endpoint terms vanish. Indeed \(h\) tends to zero at both ends of each component, and \(h'\in L^2\). Thus \(h^2\) is \(o(\operatorname{dist}(s,\partial J))\) on a component interval \(J\) by Cauchy–Schwarz on the shrinking interval. This also handles the possible simple poles of \(\beta\). The product \(ha\) has integrable derivative since \(h',a\in L^2\) and \(|ha'|\le4(h^2X)^{1/2}B^{1/2}\). A nonzero end limit would contradict \(a\in L^2\) by the same bound on \(h^2\). Integrate first inside each component, take endpoint limits and sum. This proves (F2).

## Appendix G. Every radial potential, with no restriction on the channels

For \(V(x)=v(|x|)\ge0\) in \(L^{5/2}\), I obtain
\[
           E\le (0.9413)^{-3/2}\mathcal L<1.095\,\mathcal L
              \quad\text{if }\mathcal L>0 .                                   \tag{G1}
\]
The case \(\mathcal L=0\) has zero trace. This improves the sufficient condition (20c) to an unconditional bound within the radial class. Keep the notation \(T_\ell,A_\ell,C_\ell,D_\ell,\mathcal L\) from Section 7.5. We again work with smooth finite families away from the origin. Put
\[
 d_\ell=2\ell+1,\quad H_\ell=\ell(\ell+1),\quad
 q_\ell(r)=\sum_i |u_{\ell i}(r)|^2,\quad q=\sum_\ell d_\ell q_\ell,\qquad
 K=\frac35(3\pi/2)^{2/3}.
\]
It suffices to prove
\[
          \sum_\ell d_\ell (T_\ell+H_\ell A_\ell)
                    \ \ge\ 0.9413\,K\int_0^\infty q^{5/3}r^{-4/3}dr .      \tag{G2}
\]
Indeed the potential term is \(\int v q\,dr\), and scalar maximization in \(q\ge0\) gives (G1), since \((2/5)(3/(5K))^{3/2}=4/(15\pi)\). Taking the supremum is justified by the radial form core and identical copies of each channel in Section 7.5.

### G.1. Two simultaneous choices of weights

Use \(\alpha=0.02535\). In the following two rows the last column applies to **all** \(\ell\ge3\):
\[
\begin{array}{c|rrrr}
 \lambda_j & p_{j0}&p_{j1}&p_{j2}&p_{j3}\\ \hline
 .35493&0&.53514&.76869&.87276\\
 .41589&1.59376&1.51302&1.38570&1.32452
\end{array}
\]
Define
\[
  a_\ell=\sum_j\lambda_j p_{j\ell},\quad
  b_{\ell m}=\sum_j\lambda_j p_{j\ell}p_{jm},\quad
  q^{(j)}=\sum_\ell p_{j\ell}d_\ell q_\ell,\quad Q=\sum_\ell a_\ell d_\ell q_\ell.
\]
We have \(0.66<a_\ell<0.862\) and \(b_{33}<1\). These inequalities and the others in the finite calculation below are checked using exact arithmetic. Put \(W(f)=\int|(\sqrt f)'|^2\,dr\) for the nonnegative densities used here.

For each row apply (16c) with parameter \(b=1\) to the concatenated vector of all \(\sqrt{p_{j\ell}d_\ell}\,\widetilde u_{\ell i}\) in the \(y=2\sqrt r\) coordinate, extended by zero. Its density is \(r^{-1/2} q^{(j)}\). Its Gram matrix has the same positive eigenvalues as \(\sum_\ell p_{j\ell}d_\ell D_\ell\). The derivative cost transforms by the formula in Section 7.5 both for individual functions and for the norm of the vector. The latter is a Lipschitz function away from the origin, for which the formula follows by the same integration by parts on its square. In particular
\[
 \int\left|\partial_y \sqrt{r^{-1/2}q^{(j)}}\right|^2dy
     = W(q^{(j)})-\frac3{16}\int q^{(j)}r^{-2}\,dr .
\]
Multiply by \(\lambda_j\) and add. Cauchy–Schwarz on the derivative of the norm gives \(\sum\lambda_j W(q^{(j)})\ge W(Q)\). With \(\kappa\) as in (16b), this proves
\[
 \begin{split}
 \sum_\ell d_\ell a_\ell T_\ell
     +\frac12\sum_{\ell,m}d_\ell d_m b_{\ell m}\operatorname{Tr}D_\ell D_m
 &\ge\frac{\kappa}{2}\sum_j\lambda_j\int(q^{(j)})^{5/3}r^{-4/3}\,dr\\
 &\quad+\frac16\int Q r^{-2}\,dr+\frac19 W(Q).
 \end{split}                                                                \tag{G3}
\]
Here \((1-1/9)3/16=1/6\).

We retain the density derivative in (G3) until after combining the two rows. Let \(f\) be continuous, affine between consecutive entries of this table, and constant after the last one.
```
u           0       .10       .32         1         3          7        15
f(u)  -.24647   -.04346    .16929    .35127    .42126     .53346    .65957
u          32        70       150       360       950       3000     12000
f(u)   .86807    .86295    .97798    .97014    .95537     .94041    .92661
```
Set \(J(u)=\int_0^u f(v)\,dv\), and
\[
                  H(u)=2u f(u)-2J(u)-u f(u)^2 .
\]
Then
\[
         W(Q)\ge\frac14\int Q r^{-2}\,dr+\int H(rQ)\,r^{-3}\,dr .             \tag{G4}
\]
In fact for \(\varphi=1/2-f,\ \Phi(u)=\int_0^u\varphi\), expand the square of
\((\sqrt Q)'-r^{-1}\varphi(rQ)\sqrt Q\).
Use \(\varphi(rQ) Q'/r=(r^{-2}\Phi(rQ))'+2r^{-3}\Phi(rQ)-r^{-2}Q\varphi(rQ)\) and integrate. The boundary term vanishes by compact support inside the positive half-line. The resulting coefficient is \(2\Phi(u)-u(\varphi(u)+\varphi(u)^2)=u/4+H(u)\). This computation uses only the first derivative of the primitive, including at the knots.

### G.2. Angular and radial costs

In (G3) charge each cross trace for \(m<\ell\) to \(A_\ell\) as in Section 7.5. Put
\[
 h_\ell=(\ell+1/2)b_{\ell\ell},\qquad
 t_\ell=1-a_\ell-\alpha\mathbf1_{\{\ell=0\}} .
\]
All \(h_\ell,t_\ell\) are positive. The single-channel square in (20d) with multiplier \(\sqrt{h_\ell/t_\ell}\) gives
\[
          t_\ell T_\ell-h_\ell C_\ell
                        \ge(\sqrt{h_\ell t_\ell}-h_\ell) A_\ell .
\]
Indeed its three coefficients before rearranging are \(t_\ell,\ h_\ell-\sqrt{h_\ell t_\ell},\ -h_\ell\), respectively. Retain the remaining \(\alpha T_0\) using (4) with the s-wave family extended by zero, giving \((\alpha\pi^2/4)\int q_0^3\,dr\). It follows from (G3)–(G4) that the left side in (G2) is at least
\[
 \frac\kappa2\sum_j\lambda_j\int (q^{(j)})^{5/3}r^{-4/3}\,dr
     +\frac{\alpha\pi^2}4\int q_0^3\,dr
     +\sum_\ell d_\ell\beta_\ell A_\ell +\frac19\int H(rQ)r^{-3}\,dr,
                                                                              \tag{G5}
\]
where
\[
 \beta_\ell=H_\ell+\frac7{36}a_\ell-\sum_{m<\ell}d_m b_{\ell m}
                              -h_\ell+\sqrt{h_\ell t_\ell}.
\]
The coefficient \(7/36\) includes \(1/36\) from (G4). For \(\ell\ge3\) the difference \(\beta_{\ell+1}-\beta_\ell\) equals
\((2\ell+2)(1-b_{33})+\sqrt{t_3 b_{33}}(\sqrt{\ell+3/2}-\sqrt{\ell+1/2})\), which is positive. Thus we may use the four indices \(i=0,1,2,3\) with the fourth standing for all higher channels, and \(\beta_3\) a lower bound there. The first four coefficients \(\beta_i\) are positive.

### G.3. A finite check in one positive variable

Where \(q>0\), set \(s_i=d_i q_i/q\) for \(i=0,1,2\), \(s_3=\sum_{\ell\ge3}d_\ell q_\ell/q\). Put \(z=(rq)^{1/3}\) and \(A=\sum_i a_i s_i\). Then \(s_i\ge0,\ \sum s_i=1,\ 0.66\le A\le0.862\). After division of the integrands by \(q/r^2\), it suffices to prove
\[
 \frac\kappa2 z^2\sum_j\lambda_j(p_j\cdot s)^{5/3}
 +\frac{\alpha\pi^2}4 z^6 s_0^3+\sum_i\beta_i s_i+
                  \frac{H(Az^3)}{9z^3}\ge 0.9413\,K z^2.                    \tag{G6}
\]
At \(q=0\) all terms of (G5) vanish pointwise.

Use \(K^+=1.686471>K,\ c=\alpha\,2.467401<\alpha\pi^2/4\). Let \(B_i\) be \(\beta_i\) with just the square root rounded down in units of \(10^{-12}\). For each nonnegative triple \(u_1,u_2,d\), define
\[
 \begin{split}
 C_i &=\frac\kappa6\sum_{j=1}^2\lambda_j(5u_j^2 p_{ji}-2u_j^5)
                +3 c d^2\mathbf1_{\{i=0\}}-0.9413\,K^+,\\
 E_i &= B_i-2 c d^3 .
 \end{split}
\]
By the tangents \(x^{5/3}\ge(5u^2x-2u^5)/3\) and \(x^3\ge3d^2x-2d^3\) on the nonnegative axis, the latter applied to \(z^2s_0\), the difference in (G6) is at least
\[
               \sum_i s_i(C_i z^2+E_i)+\frac{H(Az^3)}{9z^3}.               \tag{G7}
\]
The same triple must work for all four components in each interval. Here are the 49 candidates, in units of \(10^{-5}\).
```
0 116808 10948
0 116808 41642
42448 116526 70750
46612 116434 73799
49054 116372 75725
52319 116278 78461
55192 116185 81020
59282 116035 84906
61393 115949 87021
62678 115894 88345
63561 115803 89577
64554 115682 91076
65501 115565 92505
66405 115452 93869
67270 115343 95171
68097 115239 96416
68889 115138 97606
69647 115040 98745
70373 114946 99836
71070 114856 100881
71738 114768 101883
72379 114684 102844
72994 114602 103766
73585 114523 104651
74152 114447 105500
74698 114373 106317
75222 114302 107101
75726 114233 107855
76211 114167 108580
76678 114103 109277
77559 113980 110594
78377 113866 111814
79135 113759 112945
79839 113659 113995
80493 113566 114971
81389 113436 116307
82194 113319 117505
82917 113213 118582
83770 113087 119851
84681 112951 121207
85586 112814 122553
86432 112685 123811
87264 112558 125047
87831 112395 125965
88373 112281 126868
88801 112189 127581
89183 112108 128217
89568 112025 128856
90022 111926 129611
```
For \(0<z\le0.04\), the function \(f\) is increasing on \([0,Az^3]\) with \(|f|\le|f(0)|\). Thus \(H(Az^3)/(9z^3)\ge-0.862 f(0)^2/9\). The verifier finds a triple with all \(\min(C_i\,0.04^2,0)+E_i\) strictly above \(0.862 f(0)^2/9\). At the other end \(H(u)\ge-4u\) follows from \(-1/4<f<1\). For \(z\ge40\) there is a triple with all \(C_i\ge0,\ C_i 40^2+E_i>4\cdot0.862/9\).

Start on \([0.04,40]\), bisecting a panel \([x,y]\) if it fails the following sufficient test. Bound \(H\) from below by \(m\) throughout \([0.66x^3,0.862y^3]\). To do so intersect this interval with each affine cell of \(f\), including the constant extension. Split every nonempty intersection of positive length into four equal pieces. For a piece \([l,r]\) use the cubic Bernstein coefficients
\[
 H(l),\quad H(l)+(r-l)H'(l)/3,\quad H(r)-(r-l)H'(r)/3,\quad H(r),
\]
with derivatives of the polynomial in that cell. This is the degree-three expansion by endpoint values and slopes. Take the least of all these coefficients for \(m\). In a cell starting at \(t\), with \(f(u)=a+b u\), the polynomial is
\(2ta+bt^2-2J(t)-a^2u+b(1-2a)u^2-b^2u^3\). For each candidate require all four numbers
\[
        \min(C_i x^2,C_i y^2)+E_i+
          \begin{cases}m/(9x^3)&m<0,\\m/(9y^3)&m\ge0\end{cases}
\]
to be positive. Accept the panel if any one candidate passes. The calculation in `radial_all` accepts 590 panels with maximum bisection depth 18. Hence (G7) is positive throughout and the bound is uniform over the simplex, without any sampling of the channel masses. This proves (G6) and (G1). The upper factor is between \(1.094984349687444\) and \(1.094984349687445\).

This step uses spherical symmetry to replace each angular multiplet by identical radial families in its \(2\ell+1\) copies. For a general potential the angular couplings need to be retained. Taking an angular average of the density in the general kinetic inequality would lose control of its \(5/3\) power.

## Appendix H. The classical constant for all three-dimensional ball indicators

For a second family one can reach the sharp constant. For every ball \(B\subset\mathbb R^3\) of positive radius and \(v>0\),
\[
            \operatorname{Tr}(-\Delta-v\mathbf1_B)_-
                    <\frac{|B|}{15\pi^2}v^{5/2}.                         \tag{H1}
\]
The ratio tends to one as \(v\to\infty\) for any fixed \(B\). For the lower limit, use a finite disjoint collection of cubes inside \(B\), the Dirichlet trials of Section 5 with side lengths multiplied by \(\sqrt v\) after rescaling, and then let their total volume tend to \(|B|\) using a refining grid. For the upper bound translate and dilate to the unit ball with depth \(R^2>0\). The right side in (H1) is then \(c R^5,\ c=4/(45\pi)\). Denote the negative trace by \(E(R)\).

### H.1. A correction from the exterior

Use the radial decomposition of Section 7.5. We give the one-dimensional details since small errors in counting near a channel threshold affect this comparison. Define \(w_{-1}(t)=\cos t,\ w_0(t)=\sin t\) and successively \(w_{\ell+1}=(\ell+1)w_\ell/t-w_\ell'\) for \(\ell\ge0\). Differentiation gives
\[
           w_\ell''+(1-\ell(\ell+1)/t^2)w_\ell=0,\quad
           w_\ell'=w_{\ell-1}-\ell w_\ell/t .
\]
They have positive leading terms \(c_\ell t^{\ell+1}\) near zero for \(\ell\ge0\), since the equation gives the relative second term \(-t^2/(2(2\ell+3))\) and hence \(c_{\ell+1}=c_\ell/(2\ell+3)\). The recurrence starts with the sine series and preserves the expansion in even relative powers. At infinity \(w_\ell=\sin(t-\ell\pi/2)+O(1/t)\), with the corresponding cosine for the derivative, by the two recurrences.

Let \(j_{\ell n}\), \(n\ge1\), be the positive zeros of \(w_{\ell-1}\) in increasing order. In particular \(j_{0n}=\pi(n-1/2)\). The zeros are simple by uniqueness for the scalar differential equation away from zero. The first zero of \(w_\ell\) follows the first one of \(w_{\ell-1}\), and there is exactly one between consecutive zeros of \(w_{\ell-1}\). Indeed \((t^\ell w_\ell)'=t^\ell w_{\ell-1}\), and \(w_\ell=-w_{\ell-1}'\) at the zeros of its predecessor. Induction with the sine asymptotic therefore gives, for fixed \(\ell\),
\[
                j_{\ell n}=\pi(n+(\ell-1)/2)+o(1).
\]
The shift is fixed by interlacing since at large \(n\) exactly one zero of the leading sine lies between the two predecessor zeros, asymptotically at their midpoint.

For a negative eigenvalue \(-e\), \(0<e<R^2\), the radial function in the interior is a nonzero multiple of \(w_\ell(kr)\) with \(k=\sqrt{R^2-e}\). The strict bound on \(e\) follows from positivity of the kinetic energy on nonzero functions. Radial elements have zero trace at 0 by the core in Section 7.5. The other independent interior solution, obtained locally by multiplying this one by an integral of its inverse square, behaves as a nonzero multiple of \(r^{-\ell}\) at zero and is excluded, also for \(\ell=0\). The form equation gives the ordinary differential equation on the two open intervals and continuity of the function and first derivative across 1, by the distributional equation with bounded coefficients near 1.

On the exterior, the value at 1 cannot be zero since the Dirichlet exterior form at energy \(-e\) is strictly positive and continuation with zero data gives the trivial solution. Normalize this value to 1. Its inward logarithmic derivative \(\beta_\ell(e)=-u'(1)\) is the infimum of
\[
                 \int_1^\infty\left(|u'|^2+
                          (e+\ell(\ell+1)/r^2)|u|^2\right)\,dr
\]
over \(H^1(1,\infty)\) with trace 1. In fact the solution is orthogonal in this positive form to every zero-trace variation, by approximation with compactly supported tests. Pairing with any compactly supported function with trace 1 gives the claimed boundary derivative by integration by parts. The infimum is nondecreasing in \(e\). Completing the square with \(u'+b(r)u\), \(b(r)=\sqrt{e+\ell^2/r^2}\), gives
\(\beta_\ell(e)\ge b(1)\), since \(b^2-b'\le e+\ell(\ell+1)/r^2\). The boundary term at infinity vanishes by \(H^1\) decay, or by approximation. For \(\ell=0\) the decaying exponential gives equality.

The interior function \(B(k)=-k w_\ell'(k)/w_\ell(k)\) must equal \(\beta_\ell(e)\). It is strictly increasing on each interval between consecutive poles, including the first interval. Its derivative is \(2k\int_0^1w_\ell(kr)^2dr/w_\ell(k)^2>0\), by differentiating the interior equation in \(k\), integrating the Wronskian and using the expansion at zero. It takes value \(\ell\) at \(j_{\ell n}\), so there is at most one matching \(k\) on each such interval, and it lies strictly above \(j_{\ell n}\). The radial eigenfunction is unique up to scale, so the multiplicity to count is \(2\ell+1\).

Write \(j=j_{\ell n}\). We will show below that \(j>\ell\), so \(q=\sqrt{\ell^2+e}\le R\). For \(\ell\le B\le q\), along the inverse branch up to the matching point, use the equation for \(w_\ell\) to obtain
\[
 \frac{d k^2}{d B}=\frac{2k^2}{k^2+B^2+B-\ell(\ell+1)}
                   \ge \frac{2j^2}{R^2+q-\ell}.
\]
Indeed here \(k^2\le R^2-e\) and the denominator is positive by strict increase. Integrating just as far as \(q\) and using \(q-\ell=e/(q+\ell)\) yields
\[
 e\le \frac{R^2-j^2}{1+2j^2/((R+\ell)(R^2+R-\ell))}
   \le (R^2-j^2)\left(1-\frac{j^2}{R^3+2R^2}\right).                       \tag{H2}
\]
For the last inequality use \(2/((R+\ell)(R^2+R-\ell))\ge 1/(R^3+R^2)\) and \(j^2\le R^2\). For \(\ell=0\), \(k=j+\arcsin(\sqrt e/R)\) by the matching condition for the sine solution. Thus \(k\ge j+\sqrt e/R\), and solving a quadratic gives a useful alternative
\[
 e\le \left(\frac{R^2}{R^2+1}
                   \left(\sqrt{R^2+1-j^2}-\frac jR\right)\right)^2.         \tag{H3}
\]
These bounds apply only for \(j<R\). A missing eigenvalue contributes zero.

### H.2. A phase estimate and the bounded range of depths

For \(\ell\ge1\) put \(\nu=\ell-1/2\) and, for \(t\ge\nu\), let
\[
 G_\nu(t)=\frac{\sqrt{t^2-\nu^2}-\nu\arccos(\nu/t)}{\pi}.
 \qquad G_\nu(j_{\ell n})\ge n-1/4 .                                      \tag{H4}
\]
To prove this, first all the zeros are past \(\nu\). For \(\ell=1\) this follows from the sine. Otherwise the regular solution \(w_{\ell-1}\) is positive with positive derivative up to \(t_0=\sqrt{\ell(\ell-1)}\), since it starts this way and is convex while positive there. Up to \(\nu\) it stays positive by the variation-of-constants formula for \(w''+w=t_0^2 w/t^2\), since \(\nu-t_0\le1/2\) and the sine kernel and the free initial-data solution are nonnegative up to a hypothetical first zero, the latter strictly positive.

Set \(Q=1-\nu^2/t^2>0\), \(s=\pi G_\nu(t)\), \(Y=Q^{1/4} w_{\ell-1}\). Using \(ds/dt=\sqrt Q\) one gets
\[
 Y_{ss}+\left(1+\frac1{4t^2Q}-\frac{Q''}{4Q^2}+
                              \frac{5(Q')^2}{16Q^3}\right)Y=0.
\]
The coefficient is at least 1 since \(Q''<0\). For a continuous angle with \((Y,Y_s)=a(\sin\theta,\cos\theta)\), \(a>0\), its derivative is at least 1, by differentiation. Consecutive zeros are thus at most \(\pi\) apart in \(s\). The zero asymptotic above and \(s=t-\nu\pi/2+o(1)\) show \(s(j_{\ell n})-\pi(n-1/4)\to0\). This difference is nonincreasing, proving (H4). Since \(\pi G_\nu(t)\le t-\nu\) by integrating its derivative from \(\nu\), this also gives \(j_{\ell n}\ge\nu+3\pi/4>\ell\).

For \(R\le216\) the following finite arithmetic suffices. Bound each zero from below in units \(10^{-7}\). For \(\ell=0\) use the explicit formula with \(\pi\) rounded down in units \(10^{-10}\). For \(\ell\ge1\) let \(k_*\) solve \(G_\nu(k_*)=n-1/4\). It exists uniquely by the positive derivative for \(t>\nu\), unbounded growth and the value zero at \(\nu\). At \(\theta_*=\arccos(\nu/k_*)\),
\[
 k_*\sin\theta_*=\pi(n-1/4)+\nu\theta_*,\qquad k_*\cos\theta_*=\nu .
\]
For some \(\theta_i=i/64,\ 0\le i\le101\), the distance to \(\theta_*\) is at most \(1/128\). Taylor's bound \(|\sin''|\le1\) then gives
\[
 j_{\ell n}\ge k_*
     \ge \min_i\frac{\pi(n-1/4)+\nu\theta_i}
                       {\sin\theta_i+1/(2\cdot128^2)}.
\]
Round \(\pi\) down as above, and bound the denominators by rounding up in units \(10^{-10}\) after using the sine series through degree 17. This is an upper bound by alternating decreasing terms. Round each ratio down before taking the minimum. The list needs only \(0\le\ell\le216,\ 1\le n\le70\) by (H4) and the explicit s-wave roots. There are 5847 resulting lower bounds below 216, all above \(3/2\), so \(E(R)=0\) for \(R\le3/2\).

Cover \([3/2,216]\) by 27456 consecutive intervals \([a,b]\) of length \(1/128\). Bound \(E(b)\) from above using (H3) for the s-wave and the first bound of (H2) for the other channels when \(b\le8\). Use the second bound of (H2) for all channels when \(b>8\). Each expression is nonincreasing in \(0\le j\le b\), so use the lower bounds just obtained that do not exceed \(b\), with multiplicity \(2\ell+1\). In (H3) round the root upward in units \(10^{-15}\). In the second bound of (H2) one needs only cumulative sums of the multiplicities times \(1,j^2,j^4\) in order of increasing lower bounds. The greatest ratio of the resulting upper bound to \(c a^5\), with the upper enclosure of \(\pi\) in its numerator, is below \(0.957\) for \(b\le8\) and below \(0.999\) for the other intervals. Since \(E(R)\) is nondecreasing by the variational principle, this proves (H1) in the stated range.


### H.3. All larger depths by estimating the sum of phases

For all \(R\ge0\), let
\[
 S(R)=\sum_{\ell,n}(2\ell+1)(R^2-j_{\ell n}^2)_+ .
\]
I will show
\[
 \begin{split}
 S(R)&\le cR^5+D(R),\\
 D(R)&=\frac5{6\pi}R^3+\frac12R^2+(R+1)(R+2)
                  +\frac{\pi}4 R(R+1)(R+3)\\
     &\hspace{15mm}+\frac{27}{100}
            \left(\frac35(R+1)^{10/3}+\frac67(R+1)^{7/3}\right).            \tag{H5}
 \end{split}
\]
The term \(\ell=0\) is at most \(\int_0^R2t(t/\pi+1/2)\,dt=2R^3/(3\pi)+R^2/2\). For the others extend \(G_\nu(t)\) by zero at \(t<\nu\), and set \(F(\nu)=\int_0^R 2tG_\nu(t)\,dt,\ J(\nu)=(R^2-\nu^2)_+\). By (H4) each such channel before multiplicity contributes at most
\[
  \int_\nu^R2t\lfloor G_\nu(t)+1/4\rfloor\,dt
     =F(\nu)-J(\nu)/4+
       \int_\nu^R 2t\,h(G_\nu(t))\,dt,\qquad
                  h(x)=\tfrac12-\{x+1/4\},
\]
when \(\nu<R\). Here braces denote fractional part. All contributions vanish at \(\nu\ge R\). The subtraction of \(J/4\) will cancel a term of order \(R^4\).

For the last integral write \(x=G_\nu(t)\) and \(v=\sqrt{t^2-\nu^2}/\nu\). Then \(x=(\nu/\pi)(v-\arctan v)\), \(2t\,dt/dx=2\pi\nu(v+1/v)\). The primitive \(g(x)=\int_0^x h\) is periodic of period one and takes values between \(-3/32\) and \(1/32\), by the quadratic \(x/4-x^2/2\) up to \(3/4\) and the remaining increasing arc to zero. The term \(2\pi\nu v\) is increasing and at most \(2\pi R\), so its integral against \(h\) is at most \(\pi R/4\). Indeed any final interval has integral of \(h\) at most \(1/8\), and integrating the level sets of the multiplier proves the claim. For the decreasing term \(2\pi\nu/v\), every initial interval has integral of \(h\) bounded above by the integral of \((1/4-x)_+\) on the same interval. Again integrate level sets. Using \(v-\arctan v\le v^3/3\), by differentiation at \(v\ge0\), the bound is at most
\[
 \frac{2\pi\nu^{4/3}}{(3\pi)^{1/3}}\int_0^{1/4}(1/4-x)x^{-1/3}\,dx
   = \frac{2\pi\nu^{4/3}}{(3\pi)^{1/3}}\frac9{10}(1/4)^{5/3}
   \ <\ \frac{27}{100}\nu^{4/3}.
\]
The singular weight at zero is integrable. Sum the first error with weights \(2(\nu+1)\), whose sum for the positive half-integers \(\nu<R\) is at most \((R+1)(R+3)\). For the second error the function \(2(t+1)t^{4/3}\) is convex on \(t\ge0\), so the sum of its midpoint values is bounded by the integral up to \(R+1\). These give the last two terms of \(D\).

It remains to sum \(F-J/4\) with weights \(2(\nu+1)\). The function \(F\) is decreasing and convex by
\[
             \pi G_\nu(t)=\int_\nu^t\arccos(s/t)\,ds\qquad(\nu\le t).
\]
On each unit cell with midpoint \(\nu\), \(F(\nu)\) is at most its integral there. Replacing the weight \(2(\nu+1)\) by \(2(s+1)\) inside that integral loses at most one quarter of the drop of \(F\) across the cell. Indeed pair the two points equidistant from the midpoint and integrate twice their distance times the drop. Summing costs at most \(F(0)/4=R^3/(6\pi)\). For \(J\), the inequality reverses on every full cell inside \([0,R]\) by concavity and monotone decrease. On the cell containing the endpoint, use the uncut polynomial \(R^2-s^2\) for the midpoint lower bound, then return to the positive part in the integral. The cost after the divisor four is at most \((R+1)(R+2)\), since on the possible excess interval \(R\le s\le R+1\) the integrand before division is at most \(2(R+2)(2R+1)\).

The two continuous integrals are
\[
 \int_0^\infty2(s+1)F(s)\,ds=c R^5+R^4/8,\qquad
 \int_0^\infty2(s+1)J(s)\,ds/4=R^4/8+R^3/3 .
\]
The first follows by reversing the two integrals defining \(G,F\), with
\(\int_0^1 x^2\arccos x\,dx=2/9,\ \int_0^1 x\arccos x\,dx=\pi/8\) by integration by parts. The second is polynomial integration. Discarding the favorable term \(-R^3/3\) now gives (H5).

Finally sum the second bound of (H2) and use
\[
 \sum_{\ell,n}(2\ell+1)j_{\ell n}^2(R^2-j_{\ell n}^2)_+
        =R^2 S(R)-2\int_0^{R^2} S(\sqrt u)\,du .
\]
The sum is finite at fixed \(R\). Since \(D\) is increasing, (H5) gives
\[
 \begin{split}
 E(R)&\le (1-1/(R+2))S(R)
                   +\frac{2}{R^2(R+2)}\int_0^{R^2} S(\sqrt u)\,du \\
     &\le cR^5\left(1-\frac3{7(R+2)}\right)
                                +\left(1+\frac1{R+2}\right)D(R).
 \end{split}
\]
The function \((R+3)D(R)/R^5\) decreases on \(R>0\). For each term factor out all powers of \(R\) to leave a negative power times positive decreasing factors. At 216 it is below \(0.011<4/(105\pi)=3c/7\) by the rational check in `ball_checks`. This proves (H1) for the remaining depths. The use of exterior decay in (H2) is essential in this comparison.

## Appendix I. A matrix bound for zero angular momentum

The following improves the s-wave part of (20b), with a rigorous lower test quite close to the new upper bound. Let \(R_s\) denote the sharp ratio for the s-wave negative trace of radial potentials in three dimensions. Write \(R_{1,3}^{(1)}\) for the sharp one-state ratio with arbitrary scalar potentials. I obtain
\[
  0.9284185 < R_{1,3}^{(1)}\le R_s
    \le \frac{3\pi}2\left(\frac{3}{5\cdot1.7702}\right)^{3/2}
                  <0.9299.                                               \tag{I1}
\]
In particular the classical bound is valid for the **whole** trace in either of the s-wave-only regimes of Section 7.5. The proof does not reduce a general radial well to its lowest state. It handles all radial excitations together. The same calculation in the plane, with a different choice of functions, gives an exact relation to the scalar one-state problem. See I.5 below.

### I.1. A weighted matrix inequality on the radial line

Fix \(d=2\) or \(3\). On the positive half-line let \(U\) have finitely many rows in a separable Hilbert space, smooth and compactly supported away from zero. Suppose
\(\int_0^\infty r^{d-1}UU^*\,dr\le I\).
Use \(s=\log r\), writing \(U\) also for the resulting function of \(s\). Define
\[
 D(s)=\int_{-\infty}^s e^{dt}U(t)U(t)^*dt,\qquad P=D'=e^{ds}UU^*.
\]
We seek an estimate of the form
\[
 \int_0^\infty r^{d-1}\|U_r\|_{\rm HS}^2 dr
       \ge k\int_0^\infty r^{d-1}\operatorname{tr}(UU^*)^{1+2/d}dr .
                                                                         \tag{I2}
\]
The two integrals in \(s\) have integrands \(e^{(d-2)s}\|U'\|_{\rm HS}^2\) and \(e^{-2s}\operatorname{tr}P^{1+2/d}\), respectively.

Take real continuous piecewise smooth Lipschitz functions \(F,H\) on the spectral interval of \(D\), starting at zero for \(H\). Write \(F[x,y]=(F(x)-F(y))/(x-y)\) off the diagonal and \(F[x,x]=F'(x)\) at smooth points. In an eigenbasis of \(D\) with eigenvalues \(x_i\), the square of \(U'+F(D)U\) integrated with weight \(e^{(d-2)s}\) gives the following lower bound for the left side in (I2):
\[
 \int_{\mathbb R} e^{-2s}
  \left[\sum_{ij}F[x_i,x_j]|P_{ij}|^2
  +\sum_i\big((d-2)F(x_i)-F(x_i)^2-H'(x_i)\big)P_{ii}
                     +2\sum_i H(x_i)\right]ds.                             \tag{I3}
\]
Indeed the cross term before integration by parts is \(e^{(d-2)s}\operatorname{tr} F(D)(UU^*)'\). The derivative of \(F(D)\) in direction \(P\) has entries \(F[x_i,x_j]P_{ij}\), by the polynomial product rule followed by uniform polynomial approximation of the derivative and integration of that approximation. The integrated derivative of \(e^{-2s}\operatorname{tr}H(D)\) vanishes by \(H(0)=0\), compact support on the left and boundedness on the right. Subtracting this derivative gives (I3).

Here are details for finitely many corners, including repeated eigenvalues. Apply the smooth calculation to mollifications of Lipschitz extensions, subtracting the value at zero for the approximating \(H\). The derivatives and divided differences are uniformly bounded. Each ordered eigenvalue of \(D\) is nondecreasing by the min–max principle. For each corner its level set for each eigenvalue is an interval or a point. Except at the finitely many endpoints, any eigenvalue at a corner has constant multiplicity and constant value locally. The trace of its isolated cluster has derivative \(\operatorname{tr}\Pi P\) for the cluster projection \(\Pi\), by the same smooth trace formula with a function equal to the identity near the cluster and zero near the remaining eigenvalues. Hence \(\Pi P=0\) by positivity. All terms needing a derivative at a corner are then zero. The compactly supported terms and the \(e^{-2s}\) tail of \(H\) admit integrable majorants. Dominated convergence proves (I3) using either adjacent derivative at a corner, without assuming that \(D\) and \(P\) commute.

### I.2. The matrix power comparison for \(d=3\)

Write \(k=1.7702,\ c=k/3\), and take positive numbers \(B_i\). For any positive semidefinite matrix \(P\) we have
\[
 k\operatorname{tr}P^{5/3}\le
 \sum_i B_i P_{ii}+
     2c^{3/2}\sum_{ij}\frac{|P_{ij}|^2}{\sqrt{(B_i+B_j)/2}} .                \tag{I4}
\]
Here is a proof. Write \(B=\operatorname{diag}(B_i)\) and on the Hilbert space of matrices with inner product \(\operatorname{tr}X^*Y\) put \(L X=(BX+XB)/2\). The last sum in (I4) without its coefficient is \(\langle P,L^{-1/2}P\rangle\). Use an orthonormal eigenbasis \(v_j\) of \(P\) with eigenvalues \(t_j\), and compress \(L\) to the span of \(v_jv_j^*\). Its compression has diagonal entries \(b_j=\langle v_j,Bv_j\rangle\) and zero off-diagonal entries. For \(a>0\), the scalar product with \((L+a)^{-1}\) is at least the one using the inverse of the compression, by restricting the supremum of
\(2{\rm Re}\langle P,Z\rangle-\langle Z,(L+a)Z\rangle\)
to that span. Integrating in \(da/(\pi\sqrt a)\) on the positive axis gives
\[
       \langle P,L^{-1/2}P\rangle\ge\sum_j t_j^2/\sqrt{b_j}.
\]
The integral for each positive eigenvalue is immediate by \(a=xu^2\) for eigenvalue \(x\). Now \(b t+2c^{3/2}t^2/\sqrt b\ge 3c t^{5/3}\) for \(b>0,t\ge0\), by minimization at \(b=ct^{2/3}\) when \(t>0\). Summing proves (I4).

Use positive \(B(x)\), and let \(B_i=B(x_i)\). It suffices that \(H\ge0,\ H(0)=0\), and
\[
 \begin{split}
 F[x,y]&\ge\frac{2c^{3/2}}{\sqrt{(B(x)+B(y))/2}}\qquad(x\ne y),\\
 u(x)&=F'(x)-2c^{3/2}/\sqrt{B(x)}>0,\qquad
 H'(x)+F(x)^2-F(x)+B(x)\le 2\sqrt{2u(x)H(x)}.                             \tag{I5}
 \end{split}
\]
Indeed the off-diagonal terms of (I3) cover those of (I4). On the diagonal, the residual at \(x_i\) is at least
\((\sqrt{u(x_i)}P_{ii}-\sqrt{2H(x_i)})^2\).
This proves (I2) if (I5) holds through all the intervals. At a knot use either consistent one-sided choice of \(B\) and derivatives.

### I.3. An exact finite certificate

All entries of the following five-column table are divided by \(10^{11}\). They give in order the knot \(x\), then \(F(x),H(x)\), the constant \(B\) on the interval to the next knot and the middle degree-two Bernstein coefficient of \(H\) on that interval. Ignore the last two entries in the final row. Interpolate \(F\) linearly. On a cell \([x,y]\), with \(t=(s-x)/(y-x)\) for its argument \(s\), use \(H=h(1-t)^2+2m t(1-t)+j t^2\) where \(h=H(x),j=H(y)\) and \(m\) is the supplied middle coefficient.
```
0 234213527 0 197242289 4682
26534514 783138886 86562 662019663 241428
84168887 1580336913 786947 1261202602 1431486
166062307 2456294718 2788123 1898292346 4246171
269729143 3387980194 6722730 2561389554 9293935
393806056 4362910719 13174921 3244455210 17149027
537444236 5375070410 22715125 3944353600 28378705
700082334 6421068270 35912217 4659078314 43552043
881338312 7498747866 53337398 5387147292 63242396
1080950126 8606656907 75567768 6127396094 88029731
1298739964 9743752245 103186568 6878824469 118500817
1534591129 10909271909 136784629 7640566262 155250213
1788432283 12102645407 176960431 8411840044 198880065
2060226219 13323436789 224319629 9191924540 249999606
2349961570 14571312410 279474902 9980141620 309224780
2657646489 15846014978 343045149 10775844342 377177404
2983303698 17147346840 415654740 11578408139 454484281
3326966508 18475156469 497932416 12387224207 541776046
3688675552 19829329133 590510180 13201694432 639685972
4068476045 21209779230 694021959 14021227375 748848556
4466415442 22616444350 809102146 14845235196 869897999
4882541404 24049280525 936384009 15673131123 1003466546
5316900004 25508258356 1076497979 16504327423 1150182712
5769534123 26993359829 1230069805 17338233839 1310669375
6240481993 28504575625 1397718594 18174256272 1485541759
6729775873 30041902828 1580054724 19011795787 1675405289
7237440815 31605343012 1777677667 19850247788 1880853361
7763493527 33194900567 1991173691 20689001417 2102464998
8307941303 34810581229 2221113477 21527439108 2340802410
8870781017 36452390809 2468049627 22364936311 2596408471
9451998176 38120334073 2732514109 23200861294 2869804116
10051566021 39814413727 3015015605 24034575098 3161485656
10669444675 41534629550 3316036814 24865431600 3471922053
11305580342 43280977591 3636031681 25692777683 3801552123
11959904538 45053449467 3975422590 26515953465 4150781712
12632333373 46852031731 4334597524 27334292628 4519980840
13322766869 48676705314 4713907200 28147122901 4909480838
14031088326 50527445035 5113662203 28953766575 5319571479
14757163719 52404219172 5534130131 29753541317 5750498141
15500841152 54306989106 5975532765 30545761585 6202459018
16261950345 56235709094 6438043315 31329743674 6675602492
17040302178 58190326457 6921783873 32104868645 7170025868
17835688266 60170787466 7426825287 32874135599 7685828960
18647880607 62177307918 7953295003 33629331658 8222991208
19476631254 64209496771 8501016411 34373443405 8781365287
20321672063 66267265728 9069877136 35105802537 9360808002
21182714482 68350520477 9659702008 35825717640 9961111936
22059449400 70459158704 10270250234 36532497261 10582003055
22951547056 72593069940 10901213464 37225452943 11223138903
23858657002 74752135616 11552214132 37903900806 11884107053
24780408133 76936229199 12222804016 38567162795 12564423792
25716408775 79145216390 12912463056 39214567936 13263533047
26666246839 81378955370 13620598407 39845453451 13980805587
27629490032 83637297098 14346543776 40459166120 14715538485
28605686146 85920085665 15089559032 41055063299 15466954877
29594363394 88227158685 15848830113 41632514347 16234204019
30595030826 90558347754 16623469238 42190901685 17016361656
31607178802 92913478946 17412515436 42729622061 17812430707
32630279528 95292373367 18214935398 43248087772 18621342280
33663787663 97694847759 19029624651 43745727797 19441957018
34707140977 100120715162 19855409077 44221989035 20273066772
35759761076 102569785615 20691046757 44676337338 21113396622
36821054189 105041866923 21535230151 45108258700 21961607215
37890411999 107536765473 22386588610 45517260306 22816297447
38967212543 110054287097 23243691215 45902871548 23676007456
40050821154 112594237995 24105049933 46264645012 24539221934
41140591451 115156425711 24969123084 46602157410 25404373747
42235866379 117740660160 25834319101 46915010469 26269847836
43335979285 120346754712 26699000577 47202831715 27133985399
44440255035 122974527327 27561488576 47465275281 27995088328
45548011162 125623801746 28420067190 47702022562 28851423885
46658559042 128294408744 29272988328 47912782831 29701229594
47771205098 130986187431 30118476703 48097293787 30542718321
48885252020 133698986611 30954735009 48255322071 31374083533
50000000000 136432666207 31779949236 48386663599 32193504689
51114747980 139187098738 32592294138 48491143896 32999152752
52228794902 141962170868 33389938783 48568618346 33789195783
53341440958 144757785003 34171052179 48618972350 34561804600
54451988838 147573860972 34933808951 48642121373 35315158460
55559744965 150410337771 35676395024 48638010928 36047450742
56664020715 153267175379 36397013294 48606616495 36756894601
57764133621 156144356657 37093889254 48547943363 37441728563
58859408549 159041889326 37765276546 48462026348 38100222031
59949178846 161959808041 38409462411 48348929463 38730680678
61032787457 164898176556 39024773013 48208745511 39331451694
62109588001 167857089996 39609578602 48041595593 39900928872
63178945811 170836677245 40162298506 47847628566 40437557493
64240238924 173837103459 40681405910 47627020390 40939839012
65292859023 176858572715 41165432419 47379973454 41406335491
66336212337 179901330809 41612972373 47106715802 41835673794
67369720472 182965668232 42022686900 46807500340 42226549507
68392821198 186051923318 42393307695 46482603940 42577730574
69404969174 189160485611 42723640506 46132326538 42888060634
70405636606 192291799458 43012568314 45756990139 43156462060
71394313854 195446367861 43259054223 45356937841 43381938680
72370509968 198624756619 43462144003 44932532754 43563578179
73333753161 201827598795 43620968346 44484156913 43700554186
74283591225 205055599551 43734744773 44012210192 43792128031
75219591867 208309541394 43802779242 43517109140 43837650196
76141342998 211590289882 43824467430 42999285822 43836561443
77048452944 214898799872 43799295704 42459186656 43788393637
77940550600 218236122349 43726841787 41897271194 43692770271
78817285518 221603411940 43606775144 41314010960 43549406709
79678327937 225001935204 43438857068 40709888204 43358110145
80523368746 228433079794 43222940512 40085394737 43118779313
81352119393 231898364631 42958969668 39441030679 42831403946
82164311734 235399451229 42646979304 38777303307 42496064019
82959697822 238938156343 42287093902 38094725823 42112928784
83738049655 242516466141 41879526586 37393816193 41682255627
84499158848 246136552141 41424577895 36675095963 41204388767
85242836281 249800789188 40922634402 35939089111 40679757818
85968911674 253511775792 40374167211 35186320895 40108876259
86677233131 257272357252 39779730374 34417316734 39492339814
87367666627 261085651995 39139959234 33632601089 38830824800
88040095462 264955081742 38455568748 32832696381 38125086457
88694419658 268884406147 37727351809 32018121903 37375957311
89330555325 272877762769 36956177613 31189392758 36584345596
89948433979 276939713386 36142990115 30347018813 35751233792
90548001824 281075297896 35288806605 29491503654 34877677318
91129218983 285290097356 34394716468 28623343562 33964803440
91692058697 289590308087 33461880185 27743026475 33013810452
92236506473 293982829252 32491528629 26851030960 32025967206
92762559185 298475366956 31484962740 25947825180 31002613076
93270224127 303076558766 30443553675 25033865831 29945158454
93759518007 307796123623 29368743517 24109597066 28855085893
94230465877 312645043637 28262046706 23175449380 27733952072
94683099996 317635786253 27125052322 22231838442 26583390733
95117458596 322782578023 25959427436 21279163863 25405116854
95533584558 328101745074 24766921784 20317807889 24200932350
95931523955 333612140775 23549374089 19348133979 22972733696
96311324448 339335688835 22308720454 18370485265 21722522004
96673033492 345298081420 21047005430 17385182858 20452416259
97016696302 351529688694 19766396491 16392523994 19164670694
97342353511 358066761937 18469203067 15392780002 17861697706
97650038430 364953052172 17157901605 14386194126 16546098293
97939773781 372242031091 15835168971 13372979325 15220703067
98211567717 380000008092 14503927547 12353316342 13888628505
98465408871 388310624118 13167407406 11327352823 12553356235
98701260036 397281545838 11829234471 10295205433 11218848920
98919049874 407054859107 10493560625 9577165519 9889349121
99118661688 417812216795 9164575255 9101792892 8569892954
99299917666 429814964677 7847844333 8617333703 7267461144
99462555764 443468290363 6551197465 8108425078 5991712758
99606193944 459435533722 5285150541 7563488546 4751867739
99730270857 478595117217 4057583349 6974377400 3535955175
99833937693 500041500780 2848360757 6391975026 2318169682
99915831113 518570269313 1648552070 5959939686 1156319384
99973465486 528427161375 582580635 5872958764 303003964
100000000000 530040334722 206204 0 0
```
For a cell \([x,y]\) let \(f=F(x),g=F(y)\), \(U_0=(g-f)/(y-x)-\sqrt{4c^3/B}\). In the script `radial_cumulative`, round that square root up at \(10^{-24}\) precision, making a lower bound for \(U_0\). It is positive. For
\[
 (z,q,l)\in
 \left\{\left(f,h,\frac{2(m-h)}{y-x}\right),
   \left(\frac{f+g}2,m,\frac{j-h}{y-x}\right),
   \left(g,j,\frac{2(j-m)}{y-x}\right)\right\}
\]
the verifier checks \(q\ge0,\ l+z^2-z+B\le2\sqrt{2U_0 q}\) by testing the sign before squaring. These suffice throughout the cell. The three \(l\)'s are the Bernstein coefficients of \(H'\) raised to degree two, and \(z^2\) in the middle dominates the actual middle coefficient \(fg\) of \(F^2\). The square root is concave, so its value on the interpolated \(H\) dominates the same convex combination of square roots. The second line of (I5) follows. Within one cell this also gives the secant bound. On a product of two distinct ordered cells multiply the first line by the nonnegative separation of the two arguments. Both sides are then affine in those arguments, including the zero at a common endpoint. It suffices to check their four corners, which the script does by integer products. There are 148 cells and 43,365 comparisons with positive separation. This proves (I5) on the whole square.

Apply (I2) in \(d=3\) to the rows \(u_i(r)/r\) where \(u_i\) are the orthonormal radial functions of Section 7.5 on \(dr\), taking a scalar fiber. The left side is \(T_0\), and the right side is \(k\int_0^\infty q_0^{5/3}r^{-4/3}\,dr\). Maximization and approximation as in (G2) give the upper bound in (I1). In particular this argument has no restriction on the number of radial states. The three-dimensional single-state constant for arbitrary scalar potentials is bounded by the same ratio. Indeed its kinetic quotient only uses the \(L^2,L^{10/3}\) and gradient norms. The classical Pólya–Szegő rearrangement inequality for \(u\in H^1(\mathbb R^3)\) gives a nonnegative radial decreasing rearrangement of \(|u|\) with the same power integrals and with gradient norm at most \(\|\nabla u\|_2\). It is approximable by radial test functions in form norm by radial mollification and the cutoff argument of Section 7.5. Pointwise duality as in Section 5 identifies the one-state spectral constant. No rearrangement of a many-state family is used.

### I.4. A close one-state lower test

Let \(x_j=7j/30+j^2/20\) for \(0\le j\le12\). Use cubic Hermite interpolation for \(p(r)\) on these cells with the following values and derivatives in units of \(10^{-8}\), then set \(p=0\) after 10.
```
100000000 97807552 89242653 74610963 58014165 43031389 30944834
21708030 14870431 9935271 6436195 3812013 0

0 -15030258 -27963190 -30747540 -25514989 -18518600 -12717623
-8524854 -5624188 -3657634 -2374679 -1719918 0
```
In the local variable \(s=(r-x_j)/h,\ h=x_{j+1}-x_j\), with endpoint values \(a,b\) and derivatives \(c/h,d/h\), the four coefficients starting with the constant term are \(a,c,3(b-a)-2c-d,2(a-b)+c+d\). For the trial \(p^3\) the radial mass, kinetic and power integrals are
\[
 M=\int r^2p^6,\quad T=9\int r^2p^4(p')^2,\quad I=\int r^2p^{10}
\]
with measure \(dr\). All are rational by integrating these polynomials. Take the normalized state \(p^3/\sqrt{4\pi M}\) and \(V=(5T/(3I))p^4\), the maximizing scale for this trial. Its spectral ratio is at least
\[
   \frac{3\pi}{2M}\left(\frac{3I}{5T}\right)^{3/2}
                      \ \in\ (0.928418562607814,\ 0.928418562607815).
\]
Here the expectation of \(V\) is \(5T/(3M)\), and only the single trial state has been used. This gives the lower bound in (I1). The upper endpoint given by I.3 is in \((0.929896263648480,0.929896263648481)\).

### I.5. An exact radial comparison in the plane and a cylindrical consequence

In the plane let
\[
 k_*=\inf_{h\ne0}
       \frac{\left(\int_0^\infty |h'|^2r\,dr\right)
             \left(\int_0^\infty |h|^2r\,dr\right)}
            {\int_0^\infty |h|^4r\,dr},
\]
where the infimum is over radial \(H^1(\mathbb R^2)\) functions written as profiles. Then (I2) holds at **\(k=k_*\)** for \(d=2\), for all finite row counts and arbitrary separable fiber. It is optimal already for one scalar row. This is specific to the radial coordinate and its measure \(r\,dr\).

Here are details of the scalar extremizer used in this argument. Appendix F applied to one scalar state gives \(2\pi k_*\ge 5.834\). Use amplitude and dilation to normalize both quadratic integrals to one in a minimizing sequence, taking the modulus first. The sequence is bounded in \(H^1(\mathbb R^2)\). The classical Rellich compact embedding into \(L^4\) on bounded disks gives local compactness. For the tail,
\[
   |h(r)|^2\le 2\int_r^\infty |hh'|\,dt\le 2/r
\]
by integrating to a sequence of endpoints where \(h\) tends to zero and using the normalizations. Thus the \(L^4\) tail is uniformly small. Take a weak \(H^1\) limit along a subsequence with strong \(L^4\) convergence. It is nonzero and both quadratic integrals are at most one. Since their product cannot decrease at the attained optimum, both equal one. Varying the quotient gives
\[
  -h_{rr}-h_r/r+h=2k_* h^3 .
\]
This holds weakly on the plane, since angular averaging any test preserves its pairing with the radial equation. For regularity, the two-dimensional \(H^1\) embedding into every finite \(L^p,\ p\ge2\), gives \(h^3\in L^2\). Fourier inversion of \(1-\Delta\) gives \(h\in H^2\), and the algebra property of \(H^m(\mathbb R^2)\) for integers \(m>1\) allows iteration. That property also follows by the convolution formula since the \(L^1\) norm of the transform is bounded by the \(H^m\) norm times \((\int(1+|p|^2)^{-m}dp)^{1/2}\) with the Plancherel factor. Thus \(h\) is smooth, \(h_r(0)=0\), and \(h,h_r\) tend to zero at infinity by integrability of their transforms. The nonnegative \(h\) is positive at all positive radii by uniqueness of the ODE at an interior minimum. At zero the integrated equation \(r h_r=\int_0^r t(h-2k_* h^3)dt\) shows that if \(h(0)=0\), its maximum on a small interval is bounded by a constant times \(r^2\) times that maximum, which is impossible.

For this scalar \(h\), set \(x=\int_0^r h^2 t\,dt,\ b=r^2 h^2\), so \(x\) is strictly increasing with \(dx/ds=b\) where \(s=\log r\). As functions of \(x\in(0,1)\) use
\[
 F=-r h_r/h,\qquad
 \omega=F^2+k_* b-r^2,\qquad H=\omega b/2.
\]
We have \(\omega\ge0\), since \(h_r^2+k_* h^4-h^2\) has derivative \(-2h_r^2/r\) and limit zero at infinity. The ODE yields
\[
 F_s=\omega+k_* b,\qquad b_s=2(1-F)b,\qquad
 \omega_s=2(F+1)\omega-2F^2.
\]
Consequently \(F'(x)=k_*+\omega/b\) and \(H'(x)=2\omega-F^2\), with \(H(0)=0\). These functions extend smoothly to zero using smooth radial evenness and \(x/r^2\to h(0)^2/2>0\). For a test with integrated Gram matrix bounded above by \((1-\varepsilon)I\), only their values on a compact subinterval of \([0,1)\) are needed. In (I3) the divided differences are at least \(k_*\). After covering \(k_*\operatorname{tr}P^2\), the remaining diagonal terms at positive \(x_i\) are
\[
             \frac{\omega}{b}\,(P_{ii}-b)^2\ge0.
\]
Zero eigenvalues contribute by continuity. Apply this to \(\sqrt{1-\varepsilon}\,U\) and pass to the limit. This proves the asserted optimal radial inequality.

As an application take an axially symmetric three-dimensional potential \(V(r,z)\), \(r=\sqrt{x^2+y^2}\), in the class of Section 5. For the subspace independent of the azimuthal angle, write each orbital as \(U_i(r,z)/\sqrt{2\pi}\). Take the \(z\)-line as the fiber in (I2). The planar energy dominates \(2\pi k_*\) times the integral of the squared line density in the normalization of (14). Thus the argument from (14) to (16) gives the bound
\[
  E_{\mathrm{azimuthal}\ 0}\le \frac{1}{k_*}\mathcal L
              \le \frac{2\pi}{5.834}\mathcal L < 1.077\,\mathcal L
                     \quad(\mathcal L>0).
\]
Here \(\mathcal L=(15\pi^2)^{-1}\int_{\mathbb R^3} V^{5/2}\). For the form core, first average smooth approximations around the axis and then use the cutoff equal to zero for \(r<\epsilon^2\), one for \(r>\epsilon\), affine in \(\log r\) on the intervening annulus. Its squared derivative integral in \(r\,dr\) is \(1/|\log\epsilon|\), so the error vanishes for bounded smooth compactly supported inputs. Smoothing away from the axis and finite Gram orthonormalization complete the reduction. If \(r^2 V(r,z)\le1\) almost everywhere, this is a bound for the full negative trace, since every nonzero angular Fourier mode has centrifugal cost at least \(1/r^2\). More generally this last numerical bound concerns only the stated subspace. The ratio \(1/k_*\) need not equal one. In particular the plane trial in the audit forces \(1/k_*>1.0739664\).


### I.6. A bound for the sum over high azimuthal modes

There is a complementary estimate for the same axially symmetric class. If \(E_m\) denotes the trace in angular mode \(e^{im\theta}\), then for every integer \(M\ge1\)
\[
 \boxed{\quad \sum_{|m|\ge M} E_m(V)
       \le \frac{1}{15\pi^2}\int_{\mathbb R^3}
             \left(V-\frac{M^2-4/9}{r^2}\right)_+^{5/2} .\quad}              \tag{I6}
\]
In particular the classical coefficient works for the trace omitting the angle-independent states. This and I.5 bound different contributions to the sum. Adding them does not give the classical bound for the whole trace.

We first prove an operator inequality. Let \(B\) be a bounded positive operator with bounded inverse on a separable Hilbert space, and \(P_t\) a step function on the real line with finitely many finite-rank orthogonal projection values and bounded support. Set \(R=\int B^{1/6}P_t B^{1/6}\,dt\). Then
\[
           \operatorname{Tr}R^3/12\le\int t^2\operatorname{Tr}B P_t\,dt .     \tag{I7}
\]
For finite-rank \(C\ge0\), put \(A=B^{1/6} C B^{1/6}\). We will show
\[
  \int_{\mathbb R}\operatorname{Tr}(A-t^2B)_+\,dt
                             \le\tfrac43\operatorname{Tr} C^{3/2}.
\]
Indeed the number of eigenvalues above \(s>0\) equals the number above one of \(C^{1/2}B^{1/3}(t^2B+s)^{-1}C^{1/2}\). The positive index of the form is preserved by the bounded invertible change with \((t^2B+s)^{-1/2}\), and reversing the two adjoint factors preserves positive eigenvalues. All positive indices are bounded by the rank of \(C\). Integrate the count over \(s>0,t\in\mathbb R\). Use \(s=t^2 x,\ ds=t^2 dx\) off \(t=0\). By Tonelli and the integral of \(t^2\) on \(|t|<\sqrt\lambda\) the result is
\[
     \frac23\int_0^\infty \operatorname{Tr}
       \left(C^{1/2}B^{1/3}(B+x)^{-1}C^{1/2}\right)^{3/2} dx .
\]
The integrands involving finite matrices on the range of \(C\) are measurable by continuity of eigenvalues. Bound the trace by
\(\operatorname{Tr} C^{3/2} B^{1/2}(B+x)^{-3/2}\).
This is the same proof as the cubic inequality in E.2 with exponent \(p=3/2\). Explicitly, with \(D=B^{1/3}(B+x)^{-1}\), take the singular vectors of \(D^{1/2}C^{1/2}\) and use probabilities \(s_i^{2p}/\sum s_i^{2p}\) in that proof. Use \(D^{pz/2} C^{pz/2}\) and evaluate at \(z=1/p\). The left side of the three-lines bound is \((\sum s_i^{2p})^{1/(2p)}\) and its right side is \(\|D^{p/2}C^{p/2}\|_{\rm HS}^{1/p}\). This applies for each \(x>0\). The spectral integral of \(B^{1/2}(B+x)^{-3/2}\) in \(dx\) is \(2 I\), which proves the desired upper bound. Testing the left side with \(P_t\) and setting \(C=R^2/4\) now gives (I7).

In each mode write the orbital as \(u(r,z)e^{im\theta}/\sqrt{2\pi r}\). Its mass uses \(dr\,dz\) and its kinetic energy is
\(\int(|\nabla u|^2+(m^2-1/4)r^{-2}|u|^2)\)
by expansion. Work with finite smooth orthonormal families in each of finitely many modes, all supported in a common rectangle inside \(r>0\). The same cutoff and averaging argument as in I.5 applies with the Fourier coefficient of the indicated mode. Write \(P_m\) for the corresponding projections in \(L^2(dr\,dz)\) on that rectangle. Put \(B=r^{-2}\) and in (I7) use \(P_{\pm m}\) on \(m-M<\pm t<m-M+1\) for \(m\ge M\). Endpoint values do not matter. For \(j=m-M\ge0\),
\[
 m^2-1/4-\int_j^{j+1} t^2 dt
       =M^2-7/12+(2M-1)j\ \ge\ M^2-7/12 .
\]
Let \(v_i=r^{-1/3}u_i\) over all these families. The sum of their outer products is \(R\). With \(b=r^{-1/3}\) in the two-dimensional \(T_b\) of Section 4.3, the first coordinate being \(r\),
\[
  T_b(v_i)=\int\big(|\partial_r u_i-u_i/(6r)|^2+|\partial_z u_i|^2\big)
           =\int\left(|\nabla u_i|^2-\frac5{36r^2}|u_i|^2\right).
\]
Thus (I7) bounds the total spectral trial above by
\[
 \sum_i\left(\int W|v_i|^2-T_b(v_i)\right)-\tfrac1{12}\operatorname{Tr}R^3,
 \qquad W=r^{2/3}\left(V-\frac{M^2-4/9}{r^2}\right)_+ .
\]
In this expression we can use the exact form of (16e) with \(r_N=1\) after dropping its gradient term. In fact (16s) reduces the quadratic density penalty to the final line, where (16) and scalar square completion with coefficient 2 give \(L_{2,1}^{\rm cl}/8=1/(15\pi)\). In the coordinate with speed \(b^{3/4}\) on that line the shifted potential is \(b^{1/2} W\), so the total weight is \(b^{3/4+5/4}=b^2\). This proves the claimed version directly. Apply it to \(v_i/\sqrt2\) and multiply by two. We obtain the upper bound
\[
                \frac2{15\pi}\int b^2 W^{5/2}\,dr\,dz .
\]
Substitution yields (I6). Truncation handles unbounded \(W\) in the fixed rectangle, and finite trials and then modes exhaust the negative trace by the orthogonal Fourier series in the angle.

One further full-trace case follows directly from I.5. If \(r^2 V(r,z)\le25/21\), then only \(m=0,\pm1\) can contribute. For \(m=\pm1\) use the zero-mode inequality on \((V-r^{-2})_+\le(4/25)V\), by the centrifugal cost. This gives
\[
    \sum_m E_m(V)\le
      \frac{2\pi}{5.834}\big(1+2(4/25)^{5/2}\big)\mathcal L
                           \le 1.099052\,\mathcal L .                      \tag{I8}
\]
This subfamily includes potentials with nonconstant dependence on height and no spherical symmetry. No angular mode decomposition of a general non-axisymmetric operator has been assumed.

## Appendix J. Adding low momentum states to the weighted estimate

This final step improves (E10) to the bound in (1). The cubic trace penalty in Section 4.3 permits arbitrary positive trial operators. Adding a small population of low momentum states increases the useful density term. It also incurs kinetic energy and a cubic cost. The main point is to keep the first variation of that cost with the correct coefficient even when the new states overlap the original ones.

### J.1. A cubic penalty estimate

All operators in this subsection act on scalar \(L^2\) of a bounded box. Let \(P\) be a finite-rank orthogonal projection, let \(0\le Q\le \delta_0 I\) be positive trace class, and let \(W\) be multiplication by a positive function \(w\) bounded above and bounded away from zero. Write \(a=\sqrt W,\ A=aPa,\ Y=aQa,\ S=\operatorname{Tr}W^3P\). With \(\alpha=3/16\), I claim
\[
  \operatorname{Tr}(A+Y)^3
 \le S+3\operatorname{Tr}W^3Q+
                 (3+9\alpha/4+\delta_0)\operatorname{Tr}W Y^2 .             \tag{J1}
\]
In particular the coefficient 3 on the linear term in \(Q\) does not require \(A^2\le W^2\).

Let \(\Delta=S-\operatorname{Tr}A^3\), \(B=[P,[P,W]]\), \(I_0=\operatorname{Tr} W B^2\). In the block decomposition for \(P\) write
\(W=\left(\begin{smallmatrix}E&R\\R^*&G\end{smallmatrix}\right)\).
The off-diagonal part of \(W\) is \(B\). Direct multiplication gives
\[
 \Delta=2\operatorname{Tr}ERR^*+\operatorname{Tr}GR^*R,\qquad
 I_0=\operatorname{Tr}ERR^*+\operatorname{Tr}GR^*R
      =\operatorname{Tr} W[P,W]^*[P,W].
\]
Indeed \(\operatorname{Tr}A^3=\operatorname{Tr}E^3\) and the other terms are the remaining closed paths in the upper diagonal block of \(W^3\). All products involved in a trace here are finite rank.

For a Hilbert–Schmidt operator \(Z\) use the squared norm
\[
 N(Z)^2=\iint \frac{|Z(x,y)|^2}{s}\,dx\,dy,\qquad
 u=w(x),\quad v=w(y),\quad s=(u+v)/2,\quad t=\sqrt{uv}.
\]
Put \(b=s^2-t^2=(u-v)^2/4\). In the following integral identities \(P,B\) in the integrands stand for their kernels at \(x,y\), and all double integrals use \(dx\,dy\). The commutator formula for \(I_0\) gives the first identity below by symmetrization. For the second note that
\(\operatorname{Tr}P W^2 B=\operatorname{Tr}W^2 P B=I_0\) and \(\operatorname{Tr} W P W B=2\operatorname{Tr}ERR^*\) by block multiplication. Thus
\[
 I_0=4\iint s b |P|^2,\qquad
 \iint b\,\operatorname{Re}(\overline P B)
 =\tfrac14\operatorname{Tr} (P W^2+W^2P-2W P W) B
 =\tfrac32 I_0-\Delta .
\]

The operator \(X=A^2-a A a\) has kernel \(t[(s-t)P-B/2]\), since \(2PWP=PW+WP-B\). We will show \(N(X)^2\le\alpha\Delta\). Put \(z=t/s\in(0,1]\). Expanding the norm and substituting the preceding two identities, including \(\iint s |B|^2=I_0\), gives
\[
 \begin{split}
 N(X)^2-\alpha\Delta
  =\iint\frac{b}{s}\Bigg[
   &-\frac14|B|^2+s\left(\alpha-\frac{z^2}{1+z}\right)
                                      \operatorname{Re}(\overline P B)\\
   &+s^2\left(1-6\alpha+\frac{z^2(1-z)}{1+z}\right)|P|^2\Bigg].
 \end{split}
\]
This uses \(s-t=b/(s+t)\) also at \(s=t\). Complete the square in \(B\). The bracket is nonpositive if
\[
 (6\alpha-1-\alpha^2)(1+z)^2-z^2(1-2\alpha(1+z))\ge0 .                     \tag{J2}
\]
Its degree-three Bernstein coefficients on \([0,1]\) are
\(23/256,115/768,1/32,7/64\), all positive. This proves the norm bound.

Since \(0\le A\le W\), the operator \(a A a\) is at most \(W^2\). Weighted Cauchy–Schwarz, using self-adjointness of \(Y\), yields
\[
 3\operatorname{Tr}A^2 Y
   \le 3\operatorname{Tr} W^2Y+3\sqrt{\alpha\Delta}\sqrt{\operatorname{Tr}W Y^2}
   \le 3\operatorname{Tr} W^3 Q+\Delta+\tfrac94\alpha\operatorname{Tr} W Y^2.
\]
The other mixed term is \(3\operatorname{Tr} A Y^2\le3\operatorname{Tr} W Y^2\), and \(\operatorname{Tr}Y^3\le\delta_0\operatorname{Tr} W Y^2\) since \(Y\le\delta_0 W\). Expanding the cube under the trace proves (J1).

### J.2. The added family

Let \(P\) project onto the original finite smooth compactly supported scalar orthonormal family \(u_i\) in dimension three. Put \(\rho=\sum |u_i|^2\). Fix a rectangular box containing its supports in its interior. In this appendix the two numerical parameters and two moments are
\[
 \delta_0=2/5,\quad t_0=9/125,\qquad
 B_0=\delta_0 t_0^3\,\frac{6!}{3!}=0.017915904,\quad
 D_0=\delta_0 t_0^5\,\frac{8!}{3!}=0.005201058594816 .
\]
For \(\delta>0\) write \(\sigma=t_0[6\pi^2(\rho+\delta)]^{1/3}\), \(h=\rho/(\rho+\delta)\). For each \(t>0\) set
\[
    s=t/\sigma,\qquad
    f_t(x)=(\delta_0 h/3!)^{1/2}s^2 e^{-s/2},\qquad
    Q=\int_0^\infty f_t\Pi_t f_t\,\frac{dt}{t},
\]
where \(\Pi_t\) is the orthogonal projection onto \(|p|\le t\) in Fourier space on \(\mathbb R^3\). In these products extend by zero from the box and restrict back. Thus they also have the meaning of an integral of outer products of \(f_t(x)e^{ip\cdot x}\), with measure
\(\mathbf1_{\{|p|\le t\}}\,dp\,dt/((2\pi)^3 t)\).
The states are compactly supported \(H_0^1\) functions. The norm \(\sqrt\rho\) is Lipschitz, including at zeros. Direct integration gives
\[
   \int f_t(x)^2\,dt/t=\delta_0 h(x)\le\delta_0,\qquad
   \rho_Q(x)=\int f_t^2\frac{t^3}{6\pi^2}\frac{dt}{t}=B_0\rho(x).
\]
The identities use \(\int_0^\infty e^{-s}s^j ds=j!\) for nonnegative integers, from integration by parts. The first proves \(Q\le\delta_0 I\) by contraction of \(\Pi_t\). The second gives \(\operatorname{Tr}Q=B_0\int\rho\), since the integral of the squared norms is finite, and the integral therefore converges in trace norm. For \(S=\operatorname{Tr} W^3 P=\int w^3\rho\) one has \(\operatorname{Tr}W^3 Q=B_0 S\).

For each pair \(t,v>0\), put \(b=w^2 f_t f_v,\ c=w f_t f_v\), extending by zero. The contribution to \(\operatorname{Tr} W Y^2=\operatorname{Tr} W^2 Q W Q\) is the Hilbert–Schmidt pairing of \(\Pi_t b\Pi_v,\Pi_t c\Pi_v\). This follows by multiplying the two positive trace-class integrals and cycling the factors, or by integrating the plane waves against both multipliers. Both operators have squared Hilbert–Schmidt norms at most \(\min(t,v)^3/(6\pi^2)\) times the squared \(L^2\) norm of the multiplier, by dropping either projection and using Plancherel. Thus for any \(\omega>0\) depending on \(t,v\) alone, the contribution is at most
\[
       \frac{\min(t,v)^3}{6\pi^2}
       \int w^3 f_t^2 f_v^2\,\frac{\omega w+(\omega w)^{-1}}2 .
\]
This is Cauchy–Schwarz and the weighted arithmetic-geometric mean inequality. The original integrals converge absolutely by the trace norm bounds at fixed \(\delta\). All majorants now used are nonnegative.

For the choice of \(a\) below, \(w=C\sigma^{2/3}\) for a positive constant \(C\). Choose \(\omega=C^{-1}[(21/2)/(t+v)]^{2/3}\). At a spatial point write \(x=t/\sigma,\ y=v/\sigma,\ h_*=21/2\). Integrate in \(dt\,dv/(tv)\). Before the factor involving \(\omega\), the moment of the minimum of two radii cubed divided by the single third moment is
\[
    \chi=2\sum_{j=0}^3\frac{(6+j)!}{6!\,j!\,2^{7+j}}=\frac{11}{32}.
\]
Indeed restrict to the smaller radius \(x\) and integrate the larger one using the tail \(e^{-x}\sum_{j=0}^3 x^j/j!\) of the probability density \(e^{-x}x^3/3!\). The remaining integral is twice that of this tail against \(e^{-x}x^6/6!\).

Under the product weight multiplied by \(\min(x,y)^3\), the normalized law of \(s=x+y\) is \(s^{10}e^{-s}/10!\). This follows by the change to \(s,x/s\) with Jacobian \(s\), since the homogeneous polynomial factors have degree \(3+3+3\) on either half. The remaining factor is \(\cosh((2/3)\log(s/h_*))\). By the power series it is at most \(1+(4/9)(\cosh(\log(s/h_*))-1)\). Its expectation is therefore at most
\[
     \eta=1+\frac49\left[\frac12\left(\frac{11}{h_*}+
                  \frac{h_*}{10}\right)-1\right]=\frac{1931}{1890}.
\]
Consequently \(\operatorname{Tr}W Y^2\le \eta\chi\delta_0 B_0 S\), since \(h^2\le h\). By (J1)
\[
 \operatorname{Tr}(a(P+Q)a)^3\le M S,\qquad
 M=1+3B_0+(3+9\alpha/4+\delta_0)\eta\chi\delta_0 B_0.                     \tag{J3}
\]
This number lies between \(1.063366899122285\) and \(1.063366899122286\).

The additional ordinary kinetic energy has a useful exact limit. For \(h>0\),
\[
 \partial_j f_t=f_t\left[1-h+h(s-4)/3\right]\partial_j\log\sqrt\rho.
\]
Under the density integral \(f_t^2 t^3dt/t\), \(s\) has normalized distribution \(s^6 e^{-s}/6!\). The bracket has mean 1 and second moment \(1+7h^2/9\). The plane wave derivative is imaginary relative to this real amplitude derivative, so the cross term vanishes. The mean of \(|p|^2\) in the ball is \(3t^2/5\). Consequently the total ordinary kinetic energy of the added states is
\[
 K_{\rm cl}D_0\int\rho(\rho+\delta)^{2/3}
     + B_0\int (1+7h^2/9)|\nabla\sqrt\rho|^2 .                             \tag{J4}
\]
At zeros use the almost everywhere derivative convention in Section 4.1. These formulas show directly that the ensemble has finite integrated squared \(H^1\) norm.

### J.3. Applying the derivative estimates

Use the constants \(R'=r_N r_S,\ d_j,k_j\) of Appendix E. Set
\[
 a=\left(\frac{8\pi(1+B_0)^3}{R'M^2}\right)^{1/9}(\rho+\delta)^{1/9},
 \quad b=a^{3/4},\qquad V=\sqrt{\frac{32\pi(1+B_0)}{R'}}\,(\rho+\delta)^{1/2}.
\]
In this calculation \(V\) is the auxiliary potential of (E3), and \(W=a^2\). Apply (16w) with no power perturbation on the first coordinate, followed by (E4) in the other two. Precisely, for a finite collection of \(H_0^1\) orbitals \(v_i\) on the box, with sum of outer products \(\Gamma\), these estimates give
\[
 \sum_i\sum_{j=1}^3
    \int |\partial_j v_i+(\xi_j/2)(\partial_j\log a)v_i|^2
       +\tfrac13\operatorname{Tr}(a\Gamma a)^3
 \ \ge\ \int dx_1\sum_i \mathcal V[a^{3/4}v_i]
             -\frac{R'}{96\pi}\int a^{3/2} V^3 .                           \tag{J5}
\]
To see this, use the first step of (16s) with inputs \(a v_i\), and apply (E4) to the resulting transverse family. The interval proof of (16w) applies on each rectangle by Sobolev slicing, or one can approximate by smooth inputs and use continuity of the terms in (J5). The transverse Gram cost cancels. In (E3) the \(a,V\) used here have bounded derivatives and positive lower bounds at fixed \(\delta\). All quadratic forms in (J5) are therefore continuous in \(H_0^1\).

We may use (J5) for the family \(P+Q\) of J.2. To justify this, approximate the added vector-valued function of \(t,p\) by finite simple functions in the \(L^2\) space for its stated measure, with values in \(H_0^1\). This is possible by (J4) and strong measurability, which also follows from continuity for \(t>0\) before the cutoff in momentum. The approximants give finite ensembles by absorbing the square roots of the measures of the sets into the states. Their quadratic form sums converge by Cauchy–Schwarz. The positive operators converge in trace norm since the trace norm difference of two outer products is at most \((\|v\|_2+\|w\|_2)\|v-w\|_2\). Multiplication by \(a\) is bounded at fixed \(\delta\), and the cubic traces converge by telescoping the products. This proves the claimed extension. The derivative of the summed density in the cross terms agrees with the derivative of \((1+B_0)\rho\). This follows by the same approximation in \(W^{1,1}\) for the densities or by the mean bracket in J.2.

Invoke (J3) on the left of (J5). As \(\delta\) decreases to zero the terms without derivatives, moved to the right, give
\[
 \begin{split}
 \lim_{\delta\downarrow0}\int
   \left[a^{3/2}V(1+B_0)\rho-\frac{R'}{96\pi}a^{3/2}V^3
                                 -\frac{M}{3}a^6\rho\right]
    &= \left(\frac{8\pi}{R'}\right)^{2/3}
                 \frac{(1+B_0)^2}{M^{1/3}} I .
 \end{split}
\]
This follows by substitution. The bounded box gives dominated convergence. The derivative terms from the multipliers are exactly \(1+B_0\) times those in (E9) with \(s=1\) there. Indeed every such term in the integrated expression is linear in the summed density or its first derivative. The remaining derivative limits hold by \(\rho|\nabla\log(\rho+\delta)|^2\le4|\nabla\sqrt\rho|^2\) and (J4). Thus, with \(C_2,C_3\) as in (E9) and \(C_1^0=(10/9)^2-1,\ C_2^0=C_2,\ C_3^0=C_3\),
\[
 \sum_{j=1}^3(T_j^0+C_j^+ W_j^0)
   \ \ge\ K_{\rm cl}\left[
     \frac{(8\pi/R')^{2/3}}{K_{\rm cl}}\frac{(1+B_0)^2}{M^{1/3}}-D_0\right] I,
 \qquad C_j^+=(1+B_0)C_j^0+\frac{16}{9}B_0.                                 \tag{J6}
\]
In particular the extra \(16B_0/9\) is an actual cost in the estimate. The auxiliary functions are held fixed throughout the finite-ensemble approximation.

Use exactly the two dilations \(l,m\) of E.3. Keep \(k_a,g_*\) from (E10) and put
\[
   k_b^+=A(m)\left[\frac{(8\pi/R')^{2/3}}{K_{\rm cl}}
                  \frac{(1+B_0)^2}{M^{1/3}}-D_0\right],\qquad
   c^+=\frac{\sum m_j C_j^+}{\sum m_j}.
\]
Eliminating \(W_0\) gives the final factor
\[
 \boxed{\quad R_{\rm cert}=
    \left(\frac{c^++g_*}{c^+ k_a+g_* k_b^+}\right)^{3/2}\quad},\qquad
   1.129971171275824 < R_{\rm cert} < 1.129971171275825.                     \tag{J7}
\]
The two new coefficients are \(0.94927<k_b^+<0.94928,\ 0.15750<c^+<0.15751\). The combined kinetic ratio lies in \((0.921768276977133,0.921768276977134)\). Thus the dual bound in (1) follows as in Section 5. The script `occupation_checks` verifies the moments, powers and intervals without evaluating real powers in binary floating point.

## Appendix K. The two lowest eigenvalues of an arbitrary well

The argument gives the target factor for the first two eigenvalues **without a symmetry or support condition**. In the notation of Section 6, for every potential in the question,
\[
 \sum_{j=1}^2 |E_j^-|\ \le\ 
       \frac{1.096537}{15\pi^2}\int V^{5/2},                              \tag{K1}
\]
where the two most negative eigenvalues are counted with multiplicity, and a missing eigenvalue contributes zero. This also covers the entire trace if there are at most two negative states. It is an upper bound only. In particular it leaves room for the strict two-state improvement over the best one-state ratio proved by Frank, Gontier and Lewin.

Here is a version for any rank \(n\). Write \(A=R_X r_N\), where \(r_N\) still denotes the fixed Nash factor of Section 4.3, and \(B=(3\pi/2)(3/(5\cdot1.7702))^{3/2}\) as in (I1). The bound on the first \(n\) terms, in classical units, is
\[
 R_{1,3}^{(n)}\le \min(R_{\rm cert},s_n),\qquad
 \frac{s_n^2}{A^2}+\frac19\left(\frac{s_n}{n B}\right)^{2/3}=1 ,
                              \qquad s_n>0.                              \tag{K2}
\]
The root exists uniquely by strict increase. It increases with \(n\). The root bound improves on \(R_{\rm cert}\) through \(n=14\). In particular
\[
 1.096536458385548<s_2<1.096536458385549,\qquad
 1.107258633014080<s_3<1.107258633014081.
\]

For a nonempty family define \(D=K_{\rm cl} I,\ T=\sum T_j^0,\ W_0=\int|\nabla\sqrt\rho|^2\). We have \(0\le W_0\le T\) and \(D,T>0\). The first inequality of (E10) with \(l=(1,1,u)\) holds for every \(u>0\), by exactly the same choice of the coefficient of (16c) before averaging. Therefore
\[
         2T+u(T-W_0/9)\ge 3u^{1/3} A^{-2/3}D .
\]
Choose \(u=T/(T-W_0/9)\). Cubing gives the product inequality
\[
                   T^2(T-W_0/9)\ge D^3/A^2.                             \tag{K3}
\]
The one-state kinetic inequality of Appendix I applied to \(\sqrt{\rho/n}\) gives \(W_0\ge (nB)^{-2/3}D\), since \(\int\rho=n\). Insert this into (K3) and put \(s=(D/T)^{3/2}\). The left side of the equation in (K2) at \(s\) is at most one. Hence \(T\ge s_n^{-2/3}D\). The same bound holds for every smaller rank by monotonicity. The duality in Section 5 now gives (K2) by restricting to at most \(n\) orthonormal trials. The supremum over those trials equals the first \(n\) terms of the negative trace, by Bessel's inequality in a negative eigenbasis and by testing the corresponding eigenvectors. Approximation as in Section 5 suffices for this step.

One also gets a restriction on any possible violation of the factor \(1.10\). Let \(r=11/10\). For any finite family with \(T<r^{-2/3}D\), (K3) and (J6) after the dilation giving (J7) imply
\[
  0.07334 < \frac{k_b^+ r^{2/3}-1}{c^+}
        < \frac{W_0}{T}
        <9(1-r^2/A^2)<0.65064 .                                        \tag{K4}
\]
This follows by dividing the two inequalities by powers of \(T\). The upper endpoint uses just (16c) and (14a). Thus any counterexample to the requested \(1.10\) would yield a family of at least three orbitals with the indicated intermediate size of the density gradient. This is a necessary condition, with no assertion that such a family violates the bound.

For `rank_checks` the sign of the left side in (K2) minus one at a positive rational \(s\) equals the sign of
\[
       \frac{s^2}{9^3 n^2 B^2}-(1-s^2/A^2)^3 .
\]
Indeed the cube is strictly increasing on the real axis. The expression is decreasing in \(\pi\) since \(A^2,B^2\) are fixed positive rational multiples of \(\pi^2\). The verifier bisects with both endpoints of the \(\pi\) enclosure. For the further two ranks it checks \(s_{14}<1.12956< R_{\rm cert}<1.13011<s_{15}\).

## Appendix L. A finite matrix formulation and two sharp cases

There is a finite-dimensional route to the full conjecture. It gives the sharp constant in two restricted cases here. The restriction in the second case is on a matrix, quite different from a restriction on the number of negative eigenvalues in Appendix K.

Let \(p_1,\ldots,p_n\in\mathbb R^3\) and let \(A\ge0\) be any complex Hermitian \(n\times n\) matrix. Put \(D_p(q)=\operatorname{diag}(|q-p_j|^2)\). The comparison of interest is
\[
  \int_{\mathbb R^3}\operatorname{tr}(A-D_p(q))_+\,dq
       \le C\,\frac{8\pi}{15}\operatorname{tr} A^{5/2}.                    \tag{L1}
\]
For \(A\) diagonal the two sides at \(C=1\) agree by integration over balls. In general (L1) at \(C=1\), if true in every size, would imply the conjecture. Its best uniform \(C\) is exactly the best ratio in the stronger problem with arbitrary finite matrix potentials. The special cases proved below are

* all \(A\) when the \(p_j\) lie in an affine plane, including all \(n\le3\),
* all configurations of \(p_j\) when the compressed matrices in (L4) commute, including every rank-one \(A\).

The argument also gives a formulation using only scalar potentials and specified matrices of Fourier coefficients. No infinite-volume spectral asymptotic is needed.

### L.1. The equivalence

Use as the definition of the matrix problem the inequality
\[
 \sum_i\left(\int u_i^* V u_i-\int|\nabla u_i|^2\right)
           \le\frac{C}{15\pi^2}\int\operatorname{tr} V^{5/2}              \tag{L2}
\]
for every finite smooth compactly supported orthonormal family on \(\mathbb R^3\) with values in \(\mathbb C^m\) and every smooth compactly supported positive semidefinite \(m\times m\) potential. The spectral interpretation follows as in Section 5 for each finite \(m\), using \(\|V\|_{\rm op}\le(\operatorname{tr} V^{5/2})^{2/5}\) and the componentwise form bounds. Cutoffs and mollification preserve positivity. Convergence of potentials in the entrywise \(L^{5/2}\) norm implies convergence in the integrated Schatten \(5/2\) norm by finite-dimensional norm equivalence, and hence convergence of the powers of that norm.

**From matrices to functions.** Assume (L1). Choose a cube of side \(L\) strictly containing the supports of \(V,u_i\), and regard it as periodic. Write \(h=2\pi/L\). On modes \(k\in\mathbb Z^3,\ |k|_\infty\le N\), with all \(m\) components, take
\[
        p_{k,j}=hk,\qquad A_N=\big(\widehat V_{k-l}\big)_{k,l},\qquad
        \widehat V_a=L^{-3}\int V(x)e^{-ih a\cdot x}dx.
\]
Thus \(A_N\) is the positive compression of multiplication by \(V\) in the basis \(L^{-3/2}e^{ih k\cdot x}\) in each component. Scalar Jensen in each normalized eigenvector of the compression, using its spectral measure for multiplication by \(V\), gives
\[
       \operatorname{tr} A_N^{5/2}\le
             \frac{(2N+1)^3}{L^3}\int\operatorname{tr} V^{5/2}.
\]
The right side is the trace of the compression of the power.

Write \(E\) for the left side in (L2). For \(\xi\in[0,h]^3\) use the orthonormal periodic trials \(e^{i\xi\cdot x}u_i(x)\) for the form \(V-|-i\nabla-\xi|^2\). Their sum of expectations is \(E\). Their Fourier truncations at \(|k|_\infty\le N_0\) converge uniformly in \(\xi\) in the periodic \(H^1\) norm, by the uniform second derivative bound and Parseval. Their Gram matrices converge uniformly to the identity, so orthonormalizing as in Section 5 gives sums at least \(E-\varepsilon\) for a fixed sufficiently large \(N_0\). For any integer vector \(b\) with \(|b|_\infty\le N-N_0\), translate the Fourier labels by \(b\). The potential entries do not change and the diagonal form at \(q=hb+\xi\) on the translated vectors is exactly the old one at \(\xi\). The sum of the positive eigenvalues therefore bounds \(E-\varepsilon\) from above throughout this cell. The cells overlap only on their boundaries. It follows that
\[
  (2(N-N_0)+1)^3h^3(E-\varepsilon)
     \le\int \operatorname{tr}(A_N-D_p(q))_+\,dq .
\]
Apply (L1), divide by the cell volume factor including the number of cells, take \(N\to\infty\) and then \(\varepsilon\downarrow0\). Since \((8\pi/15)/(2\pi)^3=1/(15\pi^2)\), this proves (L2). To deduce just the scalar conjecture this argument requires only the displayed \(A_N,p_{k,1}\) with \(m=1\).

**From functions to matrices.** Assume (L2) for every \(m\). Set \(m=n\) and \(U(x)=\operatorname{diag}(e^{-ip_j\cdot x})\). Use \(U(x)A U(x)^*\) on a cube of side \(L\), zero outside. This potential is admissible by the preceding approximation. For a real smooth cutoff \(0\le f\le1\) supported inside the cube, let \(B(q)\) be the spectral projection of \(A-D_p(q)\) onto its strictly positive eigenvalues and use the states
\[
        f(x)e^{iq\cdot x}U(x)B(q)e_j,\quad 1\le j\le n,
        \qquad dq/(2\pi)^3 .
\]
Here \(e_j\) are the coordinate vectors. The projections are measurable by approximation of the scalar indicator by bounded continuous functions. They vanish outside a bounded set. The ensemble is a positive contraction since, when paired against any test vector in \(L^2\), the integrated squared inner products are bounded by the squared \(L^2\) norm of \(fU^*\) times that vector, by \(B^2=B\le I\) and Plancherel. The kinetic and mass integrals are finite by compact frequency support. Inequality (L2) extends to this ensemble by finite simple approximation in the space of square integrable \(H^1\)-valued functions of the parameters as in J.3. Indeed the approximants can be chosen from smooth compactly supported states, the positive operators converge in trace norm, and dividing them by the larger of 1 and their operator norms preserves convergence and enforces the contraction condition. A finite positive contraction is handled by integrating its spectral projections as in Section 5.

In the kinetic integrals the real cutoff derivative has zero cross term with the imaginary frequency derivative in each component. Summing over \(j\) uses \(\sum_j B e_j e_j^* B=B\), giving
\[
 \|f\|_2^2\int \operatorname{tr}(A-D_p(q))_+\,\frac{dq}{(2\pi)^3}
     -\|\nabla f\|_2^2\int\operatorname{tr}B(q)\,\frac{dq}{(2\pi)^3}
           \le \frac{C L^3}{15\pi^2}\operatorname{tr} A^{5/2}.
\]
Take products of one-dimensional smooth cutoffs equal to one except within distance one of the endpoints, with uniformly bounded derivatives. Their squared norms divided by \(L^3\) tend to one and their derivative cost is \(O(L^2)\). This proves (L1). The same proof in dimension \(d=2\) with trace power \(3/2\) on the spectral side uses a different ensemble, as detailed next.

### L.2. Coplanar momenta

Translate and rotate so that the third coordinates vanish. Integrating out \(q_3\) turns the left side in (L1) into \(4/3\) times the integral of the \(3/2\) power in dimension two. We prove
\[
  \int_{\mathbb R^2}\operatorname{tr}(A-D_p(q))_+^{3/2}\,dq
      \le \frac{2\pi}{5}\operatorname{tr} A^{5/2}.                         \tag{L3}
\]
Here is the required plane moment estimate with matrix entries. For an arbitrary finite ensemble \(v_i\) with sum of outer products \(\Gamma\), the fiber version of (15) in the first direction gives
\[
 \sum_i\left(\int v_i^* V v_i-\|\nabla v_i\|_2^2\right)
                   -\tfrac13\operatorname{Tr}\Gamma^3
             \le\frac{1}{15\pi}\int\operatorname{tr}V^{5/2}.
\]
Indeed the transverse density penalty is \(2\operatorname{Tr} S^2\) at each first coordinate. As in (16) and Section 8.2, diagonalize \(S\) on its range and maximize \(s b-2s^2\) in each nonnegative eigenvalue \(s\), obtaining \(b_+^2/8\) where \(b\) is the corresponding expectation of the matrix potential minus the remaining kinetic energy. The last-line estimate (16) holds with the trace of the matrix potential power. In the proof from (15) use
\[
 (3/2)\operatorname{tr}((V-tI)S)-3\operatorname{tr}S^2
              \le (3/16)\operatorname{tr}(V-tI)_+^2
\]
for the local matrix \(S\ge0\), by dropping the negative part under the trace and completing the Hilbert–Schmidt square. The same shift integration now takes place on each eigenvalue of the potential. This proves the claimed plane estimate for the bounded compactly supported potentials used here, directly on smooth trials.

On a square take \(U,V,f\) as in L.1 and the states with \(B(q)e_j\) replaced by \(B(q)^{1/2}e_j\), now writing \(B(q)=(A-D_p(q))_+^{1/2}\). The ensemble has finite mass and kinetic energy and the plane estimate extends by the same approximation, without a contraction restriction. The cubic cost satisfies
\[
      \operatorname{Tr}\Gamma^3\le\|f\|_2^2
                      \int\operatorname{tr} B(q)^3\,\frac{dq}{(2\pi)^2}.
\]
In fact \(\Gamma=T^* B T\) with \(T\) taking the Fourier transform after multiplication by \(fU^*\), with the indicated Fourier measure. It is a contraction. Scalar Jensen in each normalized eigenvector of \(\Gamma\), adding any missing probability at zero, gives the bound by \(\operatorname{Tr}T^* B^3 T\). This last trace is the squared Hilbert–Schmidt norm of \(B^{3/2}T\), the stated right side by its kernel. Thus the useful term after subtracting the cubic cost is at least \(2/3\) of the \(3/2\) power integral times \(\|f\|_2^2/(2\pi)^2\), up to the derivative error of order \(L\). Dividing by \(L^2\) and passing to the limit proves (L3). Since \((4/3)(2\pi/5)=8\pi/15\), this proves (L1) with \(C=1\) for the coplanar case.

### L.3. An exact superlevel problem in five dimensions

For each distinct momentum \(p\) let \(P_p\) be the coordinate projection onto its labels. Set \(A_p=A^{1/2}P_p A^{1/2}\). In particular \(\sum_p A_p=A\). Put \(z=(q,y)\in\mathbb R^3\times\mathbb R^2\), \(z_p=(p,0)\), and let \(n_>(B)\) count the eigenvalues strictly above 1. Then
\[
 \pi\int_{\mathbb R^3}\operatorname{tr}(A-D_p(q))_+\,dq
        =\int_{\mathbb R^5} n_>\!\left(\sum_p\frac{A_p}{|z-z_p|^2}\right)dz .
                                                                            \tag{L4}
\]
Indeed, away from the finite set of centers, \(D=D_p(q)+|y|^2 I>0\). The number of positive eigenvalues of \(A-D\) equals the number above one of \(D^{-1/2}A D^{-1/2}\) by congruence, and of \(A^{1/2}D^{-1}A^{1/2}\) by equality of the nonzero squared singular values. Integrate first in \(y\), using the area of each disk on which a given eigenvalue of \(A-D_p(q)\) exceeds \(|y|^2\). The integrands are nonnegative and measurable. The constant on the right of (L1), after multiplication by \(\pi\), becomes \(C\omega_5\operatorname{tr} A^{5/2}\), with \(\omega_5=8\pi^2/15\) the volume of the five-dimensional unit ball by the same disk integral.

Suppose the \(A_p\) commute. They are simultaneously unitarily diagonalizable, so it suffices to show
\[
 \left|\left\{z:\sum_p a_p |z-z_p|^{-2}>1\right\}\right|
                         \le\omega_5 M^{5/2},\qquad
                  a_p\ge0,\quad M=\sum_p a_p.                             \tag{L5}
\]
This covers every rank-one \(A\), as each \(A_p\) is supported on its range. In fact (L5) holds for arbitrary centers in \(\mathbb R^5\).

Drop zero weights and suppose \(M>0\). For \(H(z)=\sum_p a_p |z-z_p|^{-3}\), concavity of \(t^{2/3}\) gives \(\sum_p a_p |z-z_p|^{-2}\le M^{1/3}H^{2/3}\). For \(t>0\), \(h=\min(H,t)\) is a nonnegative \(H^1(\mathbb R^5)\) function, constant near all centers, and decays as \(O(|z|^{-3})\) with gradient \(O(|z|^{-4})\) near infinity. Its energy is
\[
                \int|\nabla h|^2=3s_5 M t,\qquad s_5=5\omega_5 .
\]
Indeed \(-\Delta H=3s_5\sum_p a_p\delta_{z_p}\) by the flux of the radial derivative. Pair with \(h\) using expanding cutoffs and smooth approximation away from the centers, keeping the value \(t\) near the centers. The cutoff error tends to zero by the displayed decay. The truncation derivative gives \(\nabla H\cdot\nabla h=|\nabla h|^2\) almost everywhere.

Apply the classical Pólya–Szegő inequality, in the same form as in Appendix I, to \(h\) in dimension five. Its radially decreasing rearrangement \(h^*\) equals \(t\) inside the ball of volume \(|\{H>t\}|=\omega_5 R^5\). On any compact subinterval of positive radii it has the absolutely continuous representative from the one-dimensional Sobolev theorem. It tends to zero at infinity by monotonicity and square integrability. When \(R>0\), Cauchy–Schwarz on the exterior gives
\[
    3s_5Mt\ge s_5\int_R^\infty |(h^*)'|^2 r^4\,dr
                   \ge s_5 t^2\left(\int_R^\infty r^{-4}dr\right)^{-1}
                   =3s_5 R^3 t^2 .
\]
Thus \(R^3\le M/t\), also true at zero radius. Take \(t=M^{-1/2}\) to prove (L5). Summing over the common eigenbasis completes the sharp commuting case of (L1).

This argument uses that \(5-2=3\ge2\) when comparing the Newtonian kernel with the kernel in (L4). In dimension one of the original problem the two extra coordinates give dimension three, where the analogous exponent comparison goes in the wrong direction. In dimension two the comparison is equality, but the commutation restriction still matters. For instance, take \(A=\left(\begin{smallmatrix}2&1\\1&1\end{smallmatrix}\right)\) at two distinct momenta. Its two \(A_p\) are the outer products of the columns of \(A^{1/2}\), which are independent and have inner product one, so they do not commute. Applying (L5) with the trace weights to general matrices would cost \((\operatorname{tr}A)^{5/2}\) even for a bound on the region of a single crossing, with no control of the needed sum by \(\operatorname{tr} A^{5/2}\) uniformly in size. Neither sharp case establishes (L1) at \(C=1\) for general matrices or gives a counterexample for scalar potentials.

### L.4. A scalar formulation with finite rational witnesses for strict violations

There is a way to make both directions exact for the **scalar** problem alone. It uses just one unit cell of momenta and a cell average on the right, and does not presume the full matrix conjecture. Let \(T\) be a real trigonometric polynomial of period \(2\pi\) in each of three variables, with coefficients in \(\mathbb Q+i\mathbb Q\). Use \(A_N\) as in L.1 for \(V=T^4,\ L=2\pi,\ m=1\), and now \(p_k=k\). Denote periodic average by brackets. Then the assertion \(R_{1,3}\le C\) is equivalent to
\[
  \int_{[-1/2,1/2]^3}\operatorname{tr}(A_N-D_p(q))_+\,dq
                      \le C\frac{8\pi}{15}\langle T^{10}\rangle            \tag{L6}
\]
for every \(N,T\). One may replace the integral by the following collection of finite tests. For any positive integer \(J\), divide the momentum cube into \(J^3\) congruent cubes with centers \(c\). On each independently take an orthogonal projection \(B_c\) with entries in \(\mathbb Q+i\mathbb Q\), including zero. The test is
\[
   \frac1{J^3}\sum_c\operatorname{tr}
      B_c\big(A_N-D_p(c)-I/(4J^2)\big)
                    \le C\frac{8\pi}{15}\langle T^{10}\rangle .             \tag{L7}
\]
All data on the left and the averaged power on the right are rational. Projection entries can be generated by \(X(X^*X)^{-1}X^*\) for matrices over the same field with independent columns. They approximate any projection of the same rank by approximating an orthonormal basis and using continuity of inversion. The finite expression on the left is the exact integral of the trial trace against the piecewise constant projection because the sum of the three coordinate variances in a small cube is \(1/(4J^2)\). It is bounded by the integrated positive trace. Conversely take nearly maximizing rational projections at all centers. The errors in the integral tend to zero by choosing the pointwise errors to tend to zero and letting \(J\) increase. Indeed the positive trace is continuous as the maximum of the trial traces over the compact set of projections, and the explicit variance correction is bounded by \((2N+1)^3/(4J^2)\). This proves equivalence of (L6) and (L7).

For necessity use the scalar potential \(T^4\) on a large cube, zero outside, with cutoff \(f\) as in L.1. In a momentum subcube take the states
\[
        f(x)e^{-iq\cdot x}\sum_{|k|_\infty\le N}e^{ik\cdot x}(B_c)_{kj}
                   \quad\text{for all columns }j,\qquad dq/(2\pi)^3 .
\]
This is a contraction. In the Bessel estimate against a test function, dropping \(B_c\) in the column sum can only increase the result, and the regions \(k-[-1/2,1/2]^3\) have disjoint interiors. Apply Plancherel after multiplying by \(f\). The approximation of ensembles in L.1 therefore applies. Divide the resulting scalar inequality by the large cube volume and let its side tend to infinity. Derivative terms involving the cutoff contribute a vanishing fraction, since the finite sums and all frequencies are bounded and the transition layer has volume of surface order. The spatial averages of the other products are their periodic averages, by tiling and dropping boundary pieces of vanishing volume fraction. In particular the averaged kinetic term is diagonal with entries \(|k-q|^2\), and the averaged potential term has entries \(\widehat V_{k-l}\). Summing over the columns uses \(B_c B_c^*=B_c\), and multiplying by \((2\pi)^3\) gives (L7).

For sufficiency first extend (L6) to every nonnegative continuous periodic potential by uniformly approximating its fourth root by real trigonometric polynomials, then approximating their coefficients by rationals with conjugate symmetry. This uses ordinary uniform trigonometric approximation of continuous functions on a torus, for example by convolution with products of the nonnegative normalized Fejér kernels. The kernels concentrate at zero by the geometric series formula, giving uniform convergence by uniform continuity. For fixed \(N\) both sides pass to the limit by continuity, uniformly in the momentum cube on the left. Dilate any finite set of compactly supported scalar trials and the potential into the interior of a period cube of side \(2\pi\), multiplying the functions by the inverse length factor to the \(3/2\) power and the potential by the inverse length factor squared. Both the energy and the integrated power scale with the inverse square of length. Use the Fourier-truncated trials of L.1 uniformly for \(q\) in just this one cube, with no translation of labels. Now (L6) directly bounds \(E-\varepsilon\) by \(C\int V^{5/2}/(15\pi^2)\). Letting \(\varepsilon\) tend to zero gives the scalar inequality, completed by Section 5.

Thus if a strict scalar counterexample exists, one of the finite tests (L7) must detect it. In particular for \(C=1\) a strict violation could be certified with rational arithmetic and an upper enclosure of \(\pi\). This implication does not supply such a witness. One check with many states uses \(T=1\), \(N=1\) and diagonal projections keeping precisely those labels with \(|k-c|^2+1/(4J^2)<1\). With \(J=32\) the verifier computes (L7) exactly by integer sums. As \(J\to\infty\) the sum tends to \(8\pi/15\) by the unit ball integral. For an off-diagonal check take \(T=1+\cos x_1,\ J=1,\ N=1\), project onto the sum of the two coordinate vectors at labels \(0,(1,0,0)\), and use \(\widehat{T^4}_0=35/8,\ \widehat{T^4}_{(1,0,0)}=7/2\). The left side is \(57/8\) after the correction, as verified by exact convolution.

### L.5. Failure of monotonicity in the coupling

One possible shortcut to the scalar conjecture would be to prove that the trace divided by the classical integral increases as the well gets deeper, then use a large-coupling limit. In fact monotonicity already fails for the ball in Appendix H. For \(\pi/2<R<\pi\) only the first s-wave is occupied, by the threshold zeros there. Its momentum \(k\) satisfies \(R=k/\sin k\), and its binding energy is \(R^2\cos^2 k\), directly from the matching condition \(-k\cot k=\sqrt{R^2-k^2}\). The parameter \(R\) increases strictly for \(\pi/2<k<\pi\), and the solution in the stated interval exists by continuity. The normalized trace is
\[
           \frac{45\pi}{4}\frac{\cos^2 k\,\sin^3 k}{k^3}.
\]
Take \(k\) in the second quadrant with \(\sin k=4/5,\ \cos k=-3/5\). Then \(k<3\pi/4\), so \(R<15\pi/16\). The logarithmic derivative with respect to \(k\) is
\[
             -2\tan k+3\cot k-3/k=5/12-3/k<0 .
\]
This strict decrease occurs below the classical bound. It rules out that shortcut without contradicting the sharp ball result.

## Appendix M. The sharp constant for periodic potentials with a Fourier gap

The finite formulation leads to a case of the **sharp** inequality in three dimensions. There is no smallness requirement on the amplitude of the oscillation relative to the mean. The hypothesis excludes long wavelengths, measured relative to the maximum depth. This is a separate result on the periodic pressure, not an upper bound by 1 for arbitrary decaying wells.

Let \(V\) be a bounded real periodic potential in dimension three, \(0\le V\le M\), with cell mean \(\mu\), variance \(v=\langle(V-\mu)^2\rangle\), and reciprocal lattice \(\Lambda^*\) in the normalization of Section 6.2. Suppose
\[
             \widehat V_k=0\qquad (0<|k|<2\sqrt M,\ k\in\Lambda^*) .       \tag{M1}
\]
For the negative trace per unit volume \(\mathcal E(V)\) defined by the momentum integral in Section 6.2, one has
\[
  \boxed{\quad 15\pi^2\mathcal E(V)
            \le \mu^{5/2}+\frac{13}{10}\sqrt\mu\,v
            \le \langle V^{5/2}\rangle-\frac15\sqrt\mu\,v .\quad}        \tag{M2}
\]
The end-to-end bound is strict for nonconstant potentials up to null sets. Constant potentials give equality, so the classical factor is optimal for this class. For example, every bounded well of maximum \(M>0\) repeated with cubic period at most \(\pi/\sqrt M\) satisfies (M1). One can also have smaller reciprocal lattice vectors at which the coefficient vanishes. In particular the proof must handle the possibility of many low modes at a single quasimomentum.

A generalization within this class holds for bounded positive semidefinite matrix potentials \(0\le V\le M I_d\) of any finite size \(d\), under (M1) entry by entry and \(\langle V\rangle=\mu I_d\). Replace the first \(\mu^{5/2}\) in (M2) by \(d\mu^{5/2}\), the variance by \(\langle\operatorname{tr}(V-\mu I_d)^2\rangle\), and the last averaged power by \(\langle\operatorname{tr}V^{5/2}\rangle\). A companion finite matrix statement is (L1) at \(C=1\) if the diagonal is constant and
\[
  A_{ij}=0\quad\text{for }i\ne j,\quad
          |p_i-p_j|<2\sqrt{\|A\|_{\rm op}}                                  \tag{M3}
\]
where the two conditions after “for” are simultaneous. The allowed couplings need not have commuting compressed matrices in (L4).

### M.1. A weighted square on the low modes

By scaling, first assume \(M=1\), write \(m=\mu\), and put \(\delta=m(1-m)\). In the finite statement take \(M=\|A\|_{\rm op}\) before rescaling and let \(m\) be the common scaled diagonal. Zero potential and \(m=0,1\) are immediate since in each extreme mean case positivity forces a constant operator. Suppose \(0<m<1\).

At a fixed quasimomentum \(q\), use momentum labels \(p=q+k,\ k\in\Lambda^*\), with the matrix component as part of the index. The kinetic energy has entries \(|p|^2\). Write \(V\) also for the full potential matrix in this basis. It is the unitary Fourier series representation of multiplication on the cell, so \(0\le V\le I\), even if the Fourier series is not absolutely summable. Denote by \(L\) the low projection \(|p|<1\), and by \(H=I-L\) its complement. The set where some \(|p|=1\) is null and will be omitted. For the finite statement use labels \(q-p_i\) and potential matrix \(A\), without a lattice. In either case
\[
                 LVL=mL,\qquad S=HVL,\qquad S^*S\le\delta L .
\]
Indeed two low momenta differ by a vector of length strictly less than 2. At equal momenta use the mean condition, or (M3) in the finite problem. Then \(S^*S=LV^2L-m^2L\le(m-m^2)L\).

On the high space put \(B=\operatorname{diag}((|p|^2-1)^{-1})\), positive and bounded for each \(q\) considered. On the finite low space put \(D=\operatorname{diag}(m-|p|^2)\). The full form of potential minus kinetic energy on a low vector \(x\) plus a high vector \(y\) is at most
\[
 \langle x,Dx\rangle+2\operatorname{Re}\langle y,Sx\rangle
             -\|B^{-1/2}y\|^2
       \le\langle x,(D+S^*BS)x\rangle .
\]
This square holds on the kinetic form domain, since the high form is dominated by \(1-|p|^2\). The low parts of any orthonormal trials give a contraction by Bessel's inequality. Thus the original positive trace at \(q\) is at most the positive trace of \(D+S^*BS\). In the periodic case the spectral and form interpretation follows from the same bounded perturbation argument as in Section 6.2. Alternatively use the supremum of finite trials, approximated in the diagonal form norm by finitely supported sequences. This gives measurability by finite truncation, and only finitely many low labels occur uniformly over a bounded momentum cell.

Take \(P\) to be the positive projection of this last low matrix and put \(l_i=(|p_i^{\rm low}|^2-m)_+\), using \(i\) for the low and \(j\) for the high indices in the next calculation. Write \(w_j=B_{jj}\). Besides \(\operatorname{tr}D_+\), the trace is at most
\[
 \operatorname{tr}B S P S^*-\sum_i l_i P_{ii}.
\]
Because \(P^2=P\) and \(S^*S\le\delta I\), we have
\(\sum_j |(SP)_{ji}|^2\le\delta P_{ii}\) and
\(\sum_{ij}w_j|(SP)_{ji}|^2=\operatorname{Re}\sum_{ij} w_j\overline{S_{ji}}(SP)_{ji}\).
Therefore the additional trace is bounded by
\[
 \begin{split}
 \sum_{ij}\left[2 w_j\operatorname{Re}(\overline{S_{ji}}(SP)_{ji})
                     -(w_j+l_i/\delta)|(SP)_{ji}|^2\right]
              \le\sum_{ij}\frac{w_j^2}{w_j+l_i/\delta}|S_{ji}|^2 .          \tag{M4}
 \end{split}
\]
Every high sum at fixed \(q\) converges since \(S\) has finite-dimensional domain and \(B\) is bounded there. No commutation of \(P\) with \(D\) or \(S^*BS\) is needed. The weight \(l_i\) is important for small means.

### M.2. The angular integral

Integrate in \(q\). In the periodic case summing over the low lattice labels unfolds the cell integral to \(|p|<1\). Each nonzero coupling from a low label is at displacement \(k,\ |k|\ge2\) by (M1), and its other label automatically lies in the high space. After summing the matrix components its squared coefficient is \(\|\widehat V_k\|_{\rm HS}^2\). Their sum over \(k\ne0\) is \(v\) by Parseval. All estimates on the right of (M4) are nonnegative, so Tonelli applies. The diagonal positive trace integrates to \(d(8\pi/15)m^{5/2}\), before the divisor \((2\pi)^3\). For (M3) integrate over all \(q\), first translating to the ball of the initial low label. The same formulas hold with \(d\) replaced by \(n\), and \(v=\operatorname{tr}(A-mI)^2\) in the scaled notation. Thus in either case the extra contribution, divided by \(8\pi/15\), is at most \(v F(m)\), where
\[
 \begin{split}
  F(m)&=\frac{15}{8\pi}\int_{|p|<1}
           \frac{w^2}{w+(|p|^2-m)_+/\delta}\,dp,\qquad
               w=(|p+2e|^2-1)^{-1}
 \end{split}
\]
for a fixed unit vector \(e\). Indeed the integrand increases with \(w\) and \(|p+g e|^2\) increases with \(g\ge2\). We prove \(F(m)<(13/10)\sqrt m\).

Write \(r=|p|\) and use the cosine \(u\) with \(-e\), uniform on \([-1,1]\). Put \(a=(1-r)(3-r)\), \(b=(1+r)(3+r)\) and \(c=(r^2-m)_+/\delta\). Then \(1/w=3+r^2-4ru\). The contribution to \(F\) from a radial interval is the integral there of
\[
 \frac{15}{16}r\left[\log(b/a)+\log((1+c a)/(1+c b))\right]\,dr,            \tag{M5}
\]
by integrating \(1/(s(1+c s))\) for \(a\le s\le b\). On \(0<r<\sqrt m\) only the first logarithm occurs. The quotient \(\log(b/a)/r\) is increasing by the positive series for \(\log((1+t)/(1-t))\) at \(t=r,r/3\). Thus this part is at most
\[
           c_0 m^{3/2},\qquad c_0=\frac{15}{4}(1-\log 2).
\]
Here \((15/16)\int_0^1 r\log(b/a)\,dr=c_0\). The contribution of \(r\log((1+r)/(1-r))\) is 1 before the factor \(15/16\), by the odd series and telescoping. That of \(r\log((3+r)/(3-r))\) is \(3-4\log 2\) by integration by parts.

On \(\sqrt m<r<1\) the combined logarithm is at most \(\log(1+1/(c a))\). Set \(r^2=m+(1-m)s\), so \(c=s/m\) and \(a=(1-r^2)(3-r)/(1+r)\ge(1-m)(1-s)\). The remaining contribution is at most
\[
 \frac{15}{32}(1-m)\int_0^1
         \log\left(1+\frac{m}{(1-m)s(1-s)}\right)ds
     =\frac{15}{16}(1-m)\big[(1+t)\log(1+t)-t\log t\big],
\]
where \(t>0\) is determined by \(t(1+t)=m/(1-m)\). The expression inside the logarithm factors into \((1+t/s)(1+t/(1-s))\). This evaluation also proves integrability at both ends.

For \(h(t)=(1+t)\log(1+t)-t\log t\) we have
\(h(t)\le 2\log(2)\sqrt t\). Indeed \(h(t)=t h(1/t)\), and \(2t h'-h=(t-1)\log(1+t)-t\log t\ge0\) for \(0<t\le1\) by \(\log(1+t)\le t\) and \(-\log t\ge1-t\). Thus, with \(d_0=(15/8)\log2\), \(D_0=1+t+t^2\),
\[
 \frac{F(m)}{\sqrt m}\le c_0\frac{t(1+t)}{D_0}
                    +\frac{d_0}{\sqrt{(1+t)D_0}}\le d_0<\frac{13}{10}.    \tag{M6}
\]
For the middle inequality use \(c_0/d_0\le31/35\), equivalent to \(\log2\ge70/101\). After multiplying by \(D_0/d_0\) and squaring positive sides it suffices to show
\[
 (1+t)(1+\alpha t(1+t))^2-D_0=t\,p(t)\ge0,\quad\alpha=4/35 ,
\]
where \(p(t)=2\alpha+(4\alpha+\alpha^2-1)t+(2\alpha+3\alpha^2)t^2+
3\alpha^2t^3+\alpha^2t^4\). Since \(p''\ge2(2\alpha+3\alpha^2)\) on the positive half-line, use its quadratic lower Taylor bound about \(4/5\). The constant term there exceeds the square of the linear coefficient divided by \(4(2\alpha+3\alpha^2)\), as checked exactly by `periodic_gap_checks`. This proves (M6).

Finally, for every \(z\ge0\),
\[
 z^{5/2}-1-\tfrac52(z-1)-\tfrac32(z-1)^2
                  =z(\sqrt z-1)^2(\sqrt z+1/2)\ge0 .
\]
Apply it to each eigenvalue divided by \(m\), take the trace and average. The linear term vanishes. This gives the last bound of (M2) and proves (L1) in case (M3). Undoing the scaling multiplies both sides by \(M^{5/2}\), since momenta scale by \(\sqrt M\), energies by \(M\), the variance by \(M^2\) and the mean by \(M\). The use of a uniform angular cosine and the radial \(r^2\,dr\) in (M5) is specific to dimension three.

### M.3. Checks beyond a single low mode

The periodic scalar example
\[
 V(x)=\frac12+\frac1{12}\sum_{a=1}^3(\cos(2x_a)+\cos(3x_a))
\]
has \(0\le V\le1,\ \mu=1/2,\ v=1/48\), with reciprocal lattice \(\mathbb Z^3\). All eight labels at \(q=(1/2,1/2,1/2)\) obtained by adding components in \(\{0,-1\}\) lie strictly in the low ball, as do the same labels on an open neighborhood. Condition (M1) still holds. In the finite matrix statement take momenta \(0,2e_1,2e_2,2e_3\) and a matrix with diagonal \(1/2\) and all off-diagonal entries \(1/8\). The eigenvalues are \(7/8\) and \(3/8\) with the latter repeated three times. Thus (M3) applies. The momenta are noncoplanar and the four columns of the square root are linearly independent with nonzero pairwise inner products, so the two sharp cases in L.2–L.3 do not cover it.

The verifier also checks (M4) on a two-dimensional low space with \(m=1/2\), \(l=(0,1/4)\), \(B=\operatorname{diag}(5,1/4,2)\), \(P\) the projection onto \((3/5,4/5)\), and \(S\) given by the three rows \((1,-1),(1,1),(1,0)\), all divided by four. This is a test of the square itself, which works for every orthogonal projection \(P\). The loss bound and the last square are both strict. The proof fails for a general periodic potential precisely at \(LVL=mL\). The low compression then still contains interactions, so the diagonal penalty and the bound on \(S^*S\) used in (M4) no longer follow.

## Reproducibility

Run `python3 -B verify_r3.py` in this directory. The optional command `python3 -B verify_r3.py --short` checks only the scalar Fourier and gradient calculations for the separate bound in Section 4.5. The script uses integer operations, fractions and outward intervals, without external packages. Square and cube roots use integer floors at a specified decimal scale with an extra unit at the upper end. The cube root is located by integer bisection. For \(\pi\) use \(16\arctan(1/5)-4\arctan(1/239)\) and consecutive alternating sums. Two tangent doublings followed by subtraction give tangent 1 on the first quadrant, as checked by positive rational tangents and both pre-doubling tangents less than one. For logarithms write the argument as \(2^k x,\ 1\le x\le2\). With \(t=(x-1)/(x+1)\), truncate \(2\sum_{i\ge0} t^{2i+1}/(2i+1)\) at \(i=n-1\). The remaining positive tail is at most \(2t^{2n+1}/((2n+1)(1-t^2))\). In (19) the verifier compares logarithms of positive quantities, reversing endpoints for negative exponents. The certificate checks finite arithmetic. The analytic proofs require mathematical review.


