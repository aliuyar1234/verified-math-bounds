# Individual eigenvalues of clamped plates, higher orders, and buckling

**Round 2 · Track 144 · 4 December 2026**

The planar plate coefficient exceeds **0.760115**. Round 1 certified 0.711459, and its continuous relaxation admitted a witness below 0.733911. The new proof uses the intermediate kinetic energy, an identity that moves the starting point of a trace of four matrices, and two separately positive coordinate-transition matrices. Buckling admits a further improvement by counting low eigenvalues of a shifted plate operator.

## 1. Results

Let \(V=|\Omega|\), \(\omega_n=|B_1(0)|\), and \(W_k=(2\pi)^2(k/(\omega_nV))^{2/n}\). For every open set of finite positive volume and every \(k\ge1\), the coefficients below give
\[
  \Lambda_k^{(l)}\ge c_{n,l}W_k^l,\qquad \sigma_k\ge b_n W_k .
\]
Here \(\Lambda^{(l)}\) denotes the Friedrichs realization on \(H_0^l\) and \(\sigma\) the clamped buckling problem with quotient \(q_2/q_1\), where \(q_j(u)=\int|\eta|^{2j}|\widehat u|^2\). Every integer in the table has denominator **1,000,000**. Each pair reads from Round 1 to Round 2.

| Dimension | Plate | Order 3 | Order 4 | Buckling |
|---:|---:|---:|---:|---:|
| 2 | 711459 → **760115** | 683356 → **726058** | 658389 → **709818** | 843480 → **910806** |
| 3 | 745238 → **790606** | 712814 → **751953** | 689393 → **734340** | 863271 → **917828** |
| 4 | 771973 → **814337** | 735762 → **772063** | 712929 → **754308** | 878619 → **923737** |
| 5 | 793699 → **831313** | 755032 → **788812** | 726452 → **771517** | 890897 → **928581** |
| 6 | 811706 → **846407** | 771717 → **802802** | 737320 → **782987** | 900947 → **932907** |
| 7 | 826989 → **856170** | 786366 → **814482** | 734901 → **791911** | 909389 → **935455** |
| 8 | 839673 → **867227** | 799801 → **824510** | 742407 → **801443** | 916336 → **937807** |
| 9 | 850740 → **873821** | 811532 → **833683** | 758607 → **810502** | 922355 → **937927** |
| 10 | 860917 → **881460** | 821663 → **839071** | 769588 → **817760** | 927856 → **948684** |

All 36 Round 2 entries have direct certificates. On the plane the buckling calculation gives \(910806/10^6\), while the square-root transfer gives \(871845/10^6\) after rounding down. The comparison follows from \(q_1^2\le q_0 q_2\) on every trial vector and min–max. The direct bound beats the transfer in all nine dimensions. Order four is now strictly increasing, including dimensions six and seven.
 
The ceiling below concerns the explicitly specified planar relaxation. The optimal physical Pólya coefficient remains undetermined.

## 2. Fourier and matrix notation

We first work on a bounded open set. Extend functions by zero, take a real orthonormal basis of the first \(k\) eigenfunctions, and let \(U:\mathbb C^k\to L^2\) synthesize them. Dilation puts the cutoff at one. Use the unitary Fourier transform throughout. Write \(s=2l\), \(D=-i\nabla\), \(r=|\xi|\), \(\theta=\xi/r\), \(e=V^{-1/2}\exp(i\xi\cdot x)1_\Omega\), \(z=U^*e\), \(f=z^*z\). Choose any direction at zero. Use \(d\mu=d\xi/\omega_n\), \(\kappa=(2\pi)^n/(V\omega_n)\). Then \(M=\int f\,d\mu=\kappa k\) and \(\Lambda_k^{(l)}/W_k^l=M^{-s/n}\).

For even \(i\) let \(b_i(\eta)=|\eta|^i\). For odd \(i\) let \(b_i(\eta)=\eta|\eta|^{i-1}\). Put \(Y_i=b_i(D)\), \(B_i=U^*b_i(D)U\), componentwise for odd orders. For \(i>l\) use the Fourier form on pairs of columns. Define \(H=B_s\), and define vectors \(c_i\) by embedding an even \(B_i z\) as \(\theta B_i z\) and setting \(c_i=(B_{i,a}z)_a\) at odd orders. In particular \(c_0=\theta z\). With real parts understood, put
\[
 m_i=\langle c_0,c_i\rangle,\quad V_{ij}=\langle c_i,c_j\rangle,\quad
 G^{t}_{ij}=\langle c_i,B_{2t}c_j\rangle,\quad E=G^l .
\]
Thus \(G^0=V, V_{0j}=m_j, G^t_{0j}=V_{2t,j}\). All matrix operators in vector spaces act componentwise. The verifier retains \(G^1\) for the plate and for buckling. For \(l=3,4\) it retains \(V,E\) and uses the tangent below for intermediate matrices.

In both applications \(0\le H\le I\). Fourier Hölder gives \(0\le B_{2t}\le I\). Every odd stacked compression through \(s-1\) is a contraction. Split its symbol into an even derivative of order at most \(l\) and an odd vector derivative of order at most \(l\), then use the adjoint of the even contraction componentwise. Thus all stored entries have magnitude at most \(f\). Even moments and weighted Gram diagonals are nonnegative. Further \(0\le f\le1\), and energy Bessel gives \(f\le r^{-s}\) and \(\int r^s f\le M\). For Bessel, the columns of \(Y_l U H^{-1/2}\) are orthonormal. Their overlaps against \(e\), or \(\theta e\) at odd order, yield \(r^s z^*H^{-1}z\le1\). Compact support approximation justifies all integrations by parts through order \(l\).

For an unbounded set of finite volume, exhaust by intersections with balls. Approximate a basis of each finite trial subspace by compactly supported smooth functions in form norm. The norm and energy Gram matrices converge, so min–max gives convergence of both types of eigenvalue. Compactness in \(L^2\) follows from local Rellich and a uniform bound on the mass outside each ball using Sobolev and finite volume. Interpolation gives compactness of the buckling denominator. Coordinates below are only needed on a bounded set. [Round 1, §§2–3](R1_REPORT.md)

## 3. One Gram for several derivative orders

Fix a parity and choose derivative orders \(t\le l\) of that parity. On arrays \(a=(a_h)_{h=1}^n\) of coefficient vectors put \(A_ta=(Y_tUa_h)_h\). For even parity, use the test wave \(w_*=\theta e\) and let \(w_i\) be \(Y_iUz\), with even scalar fields embedded along \(\theta\). For odd parity let \(\Pi\) be the Fourier projection onto the line through \(\eta\), and let \(L g=(\Pi(\mathbf e_h g))_h\). This is an isometry because \(\Pi^2=\Pi\) and \(\operatorname{tr}\Pi=1\) almost everywhere. Set \(w_*=Le\), \(w_i=L Y_iUz\) for even \(i\), and \(w_i=(\theta_hY_iUz)_h\) for odd \(i\). Odd derivative fields are longitudinal.

In both constructions, the Gram of \(w_*,w_0,\ldots,w_l\) has wave diagonal 1, wave row \(r^i f\), and lower block \(m_{i+j}\). Moreover
\[
 A_t^*w_* = r^t c_0,\qquad A_t^*w_i=c_{t+i},\qquad
 A_t^*A_u=B_{t+u}\quad(t\equiv u\pmod2).
\]
For example, at odd \(t\), pairing with \(L Y_iUz\) for even \(i\) drops the longitudinal projection and exposes the coordinate symbol \(\eta_h|\eta|^{t+i-1}\). Pairing with \(w_i\) for odd \(i\) contracts the two vector symbols and gives \(\theta_h|\eta|^{t+i}\). The wave pairing follows by integration by parts on the zero extensions. At even \(t\) the same identities follow by scalar differentiation in each component.

Adjoin columns \(A_t c_j\) to the wave and differentiation columns. Their entries against \(w_*,w_i,A_uc_h\) are exactly
\[
           r^t m_j,\qquad V_{t+i,j},\qquad G^{(t+u)/2}_{jh}.
\]
This proves positivity of the full joint matrix. Equivalently, \(Q_t=A_t B_{2t}^{-1/2}\) is an isometry. For arbitrary test columns \(W\) and border \(C\), the Gram of \(Q_t^*W,B_{2t}^{1/2}C\) has upper-left block at most \(W^*W\). Replacing it by \(W^*W\) adds the positive defect \(W^*(I-Q_tQ_t^*)W\). The cross block is \(W^*A_t C\). All inverse operators have disappeared. \(B_{2t}\) is strictly positive on the finite subspace because its Fourier symbol is positive off the origin.

For \(l=2\) we use the even orders \(0,2\) **together** and the odd order 1. The first joint Gram includes the cross term \(\langle U c_i,|D|^2 U c_j\rangle=G^1_{ij}\), while the second uses this same variable as the exact lower energy block of the gradient isometry. The plane wave and \(w_0,w_1,w_2\) already include the \(j=0\) borders. This supplies, among other minors, the inverse-energy matrix violated by the former witness. In the full-order even Gram take \(w_1,A_2c_0,A_2c_1,A_2c_3\) to obtain the old omitted matrix entry for entry.

For the other orders the checker uses one order \(t\) per master, with border \(0\le j\le s\). Its exact lower block can be enlarged to \((1-t/l)V+(t/l)E\). This follows from
\[
                 B_{2t}\preceq (1-t/l)I+(t/l)H
\]
by applying the scalar tangent inequality to the Fourier symbol. At full order the duplicate \(w_l=A_l c_0\) is removed. For the plate the exact intermediate matrix also satisfies \(G^1\preceq(V+E)/2\). We retain the Gram from \(I-H\), the energy Gram, \(V_{ii}\le m_i\) for even \(i\) and \(V_{ii}\le f\) for odd \(i\). Projecting the differentiated columns and the wave off \(UU^*\) componentwise gives a further Gram with corner \(1-f\), cross entries \(r^i f-m_i\), and derivative block \(m_{i+j}-V_{ij}\). These tests preserve all the Round 1 local restrictions, either explicitly or by principal submatrices and positive enlargement.

**Hessian check.** The Fourier map \(Jg=(R_aR_b g)_{ab}\), with \(R_a=\eta_a/|\eta|\), is an isometry since \(\sum_{ab}\eta_a^2\eta_b^2=|\eta|^4\). The tensor Hessian isometry is \(J|D|^2 U H^{-1/2}\). Applying \(J\) to the scalar test fields gives exactly the scalar master. There is also a local tensor test using \(\theta\otimes\theta e\) for the wave and \(I_n w_i\) for the other test fields, componentwise in the auxiliary stack. Its wave overlap is \(r^2c_0\), its derivative overlaps with the tensor image are the trace contractions \(c_{2+i}\), and its wave row against the other test fields is unchanged because \(\sum_a\theta_a^2=1\). The derivative–derivative block grows by \((n-1)(\langle w_i,w_j\rangle)\). Thus these tensor tests already follow from the scalar master. Separate directional Hessian components would require additional angular moments. The stated relaxation uses the trace and plane-wave contractions above.

## 4. Trace identities that couple different radii

Plancherel gives \(\int zz^*=\kappa I\) and the matrix moment of \(b_i(\xi)\) against \(zz^*\) is \(\kappa B_i\). All integrals use \(d\mu\). For matching parities this gives
\[
 \int m_{2t}=\int r^{2t}f,\quad \int V_{ij}=\int r^i m_j,\quad
 \int G^t_{ij}=\int r^{2t}V_{ij},\quad
 \int E_{ij}=\int r^i V_{s,j}.
\]
The last formula puts the derivative \(i\) in the integration weight and \(H\) next to \(c_j\). It follows by cyclicity and reversal of a real trace of three Hermitian matrices.

More generally, for a triple of positive indices with zero or two odd entries, all three choices of \(p\) in \(\int r^p V_{ij}\) agree, where \((p,i,j)\) permutes that triple. Each integral is \(\kappa\operatorname{ReTr}(B_p B_i B_j)\), with a sum over the common coordinate of the odd factors. If \(p\) is odd, the factor \(\theta_a\) in the mixed-parity entry yields \(r^p\theta_a=b_{p,a}(\xi)\). For four entries the corresponding word for \(\int r^p G^t_{ij}\) is
\[
                       (p,i,2t,j).
\]
Cyclic shifts and reversal give identical real traces whenever the representation has a stored even central operator and zero or two odd entries. This uses exactly the symmetries of a cyclic word. The verifier generates the links by these rules. Every radius exponent is at most \(s\), so the integrals converge absolutely. Angular averaging preserves the resulting affine constraints and positive matrices.

## 5. Weighted transitions across the cutoff

Write \(K\) for a normalized spectral operator on the chosen subspace, \(x_h\le1\) for low energies and \(y_j\ge1\) for the remaining energies. Let its scalar differential symbol be \(P(\eta)\). Put \(v_a=U^*(\partial_a P)(D)U\), \(A=U^*(\Delta_\eta P)(D)U/2\), and \(X_{jh}^a=\langle u_j,x_a u_h\rangle\). For real eigenfunctions, the coordinate identity gives \((y_j-x_h)X_{jh}^a\) equal to the velocity transition up to the factor \(-i\). Its second identity is \(\sum_{j,a}(y_j-x_h)|X_{jh}^a|^2=A_{hh}\). To prove them, subtract the two weak equations with one coordinate inserted, and subtract \(\operatorname{Re}q(u_h,x_a^2u_h)\) from \(q(x_a u_h,x_a u_h)\). Fourier differentiation gives respectively \(-i\partial_aP\) and \(\partial_a^2P/2\). These arguments need only form-domain coordinate products.

Choose \(q(x)=(1-x)h(x)\), with \(h\ge0\) on \([0,1]\), and set \(D_q(x,y)=(q(x)-q(y))/(y-x)\), with derivative value \(-q'(x)\) on the diagonal. Take a high-transition Gram with coordinate column \(\sqrt{\kappa q(x)(y-x)}X_{jh}^a\) and columns \(-\sqrt{\kappa q(x)/(y-x)}\langle u_j,\partial_a(-\Delta)^{(i-1)/2}u_h\rangle\) for odd \(i\le l\). At \(x=y=1\) take the entries zero. The top entry is \(\kappa\operatorname{Tr}q(K)A\) minus one half the low–low sum of \(\kappa D_q |v|^2\). In the cross entry the full mixed sum is \(\kappa(n+i-1)\operatorname{Tr}(q(K)B_{i-1})/2\), from differentiating \(\eta_a|\eta|^{i-1}\) and summing \(a\). Subtract one half the low–low sum of \(\kappa D_q\operatorname{Re}(B_{i,a})_{hj}(v_a)_{jh}\). Both subtractions follow by exchanging the two low indices. Finally \(q(x)/(y-x)\le h(x)\), so enlarge the lower block to
\[
   \kappa\operatorname{ReTr}h(K)\big(B_{i+j}-\textstyle\sum_a B_{i,a}B_{j,a}\big).
\]
The enlargement is a positive Gram after Parseval. This proves the claimed matrix inequality including multiple eigenvalues. The upper-left scalar identity itself also works for general nonnegative polynomial weights. For the full enlarged matrix the factor \(1-x\) provides the finite high-denominator bound.

For \(P=r^s\), \(A=l(n+s-2)B_{s-2}\), \(v_a=sB_{s-1,a}\). The two separately tested choices are \(q_0=(1-x)^2, D_0=2-x-y\) and \(q_1=x(1-x), D_1=x+y-1\). Their sum recovers the Round 1 matrix. The two endpoint energy insertions have equal real trace in a low–low product. For an even \(i\), the three traces for \(1,K,K^2\) times \(B_i\) are represented by \(\int m_i,\int r^s m_i,\int r^s V_{s,i}\), respectively, with the factor \(\kappa\) included. In particular, replacing the last integrand by \(r^{2s}m_i\) would be unjustified.

For the quadratic coordinate trial \(p(x)u\) on a plate, the exact difference of forms is
\[
 q_2(pu)-\operatorname{Re}q_2(u,p^2u)
 =\int \big[|2\nabla p\cdot\nabla u+(\Delta p)u|^2
       -2|\nabla p|^2\operatorname{Re}(\bar u\Delta u)\big].
\]
Expanding both Laplacians proves the formula. With \(p=x_a x_b\) it introduces spatially weighted moments absent from the certificate. Translation can change those moments arbitrarily at fixed volume and spectrum. We checked the identity on the interval modes and the rectangular trial polynomials and used the linear-coordinate transitions in the optimization.

## 6. Direct buckling reduction

Normalize \(\sigma_k=1\). The number of nonpositive directions for \(q_2-q_1\) counts the buckling modes through this cutoff, by min–max or by diagonalizing the compact buckling denominator. Hence the ordinary \(L^2\) operator with form
\[
                q_0-4q_1+4q_2,\qquad P(\eta)=(2|\eta|^2-1)^2
\]
has at least \(k\) eigenvalues at most one. At the normalized \(k\)-th buckling threshold its \(k\)-th eigenvalue is exactly one, by the same inertia argument with strict inequalities. Take its first \(k\) orthonormal eigenfunctions for \(U\). Its low matrix is \(K=I-4B_2+4B_4\), with \(0\le K\le I\). Therefore \(B_4\le B_2\), and Fourier Cauchy–Schwarz on each unit vector gives \(B_2\le I\). These facts validate the plate local Grams and the extra cutoff \(G^1-E\succeq0\). The identity \(\int r^4zz^*=\kappa B_4\) still holds even though \(B_4\) need not be diagonal in this basis.

Use the transition proof above with
\[
            v=16 B_3-8 B_1,\qquad A=8(n+2)B_2-4n I.
\]
Here \(\kappa\operatorname{Tr}K B_i=\int P(r)m_i\), and \(\kappa\operatorname{Tr}K^2B_i=\int P(r)(m_i-4V_{2,i}+4V_{4,i})\). The weighted low product for \(K\) is \(V-4G^1+4E\). These are exactly the substitutions made by the direct verifier. The mass conversion is \(\sigma_k/W_k=M^{-2/n}\). This also explains the simpler Fourier cap in a gradient-orthonormal buckling basis. Orthogonality of the gradients implies that their longitudinal plane-wave occupation \(r^2\sum_j|\langle u_j,e\rangle|^2\) is at most one. The pencil gives the stronger constraints certified here.

## 7. A closed-form improvement for every dimension and order

Put \(p=n/(2l)\), \(a=1+1/p\). The cap \(f\le\min(1,r^{-2l})\) and the total energy inequality imply, for every \(b>1\),
\[
       M\le\frac{\int_0^b(b-t)\min(1,t^{-1})\,d(t^p)}{b-1}.
\]
The unique minimizing \(b\) solves \(\int_0^b(t-1)\min(1,t^{-1})\,d(t^p)=0\), by differentiation. At \(b=a\) the same integral for the constant cap is zero and the reduced cap makes it strictly negative. The integral is strictly increasing past 1 and diverges, so the optimized cap bound strictly improves Round 1 equation (3).

There is also a stronger rational formula with no scalar root solve. At \(b=a\) the gain over the constant-cap bound \(a^p\) equals \(p/(a-1)\int_1^a(a-t)(t-1)t^{p-2}\,dt\). Since \(t^{p-2}\ge t^{-2}\), Jensen on the symmetric weight \((a-t)(t-1)\) bounds its weighted average below by \(4/(a+1)^2\). Thus the mass gain is at least \(2/[3p(a+1)^2]\). Use \(a^p\le e<11/4\) and the tangent \( (1-u)^{-1/p}\ge1+u/p\) to get
\[
 \boxed{\displaystyle
 c_{n,l}\ \ge\ \frac{p}{p+1}\left(1+\frac{8}{33(2p+1)^2}\right). }
\]
This strictly exceeds Round 1 equation (1) for every \(p>0\).

## 8. Exact certificate and continuum ceiling

For the planar continuum problem maximize \(M=\int f\,d\mu\) over measurable radial arrays with finite \(\int(1+r^4)f\), the entry bounds of §2, the joint matrices and local defects of §3, the trace links of §4, and the two weighted transition matrices of §5. Its coefficient is the inverse square of that supremum. The upper witness below refers to precisely this problem.

The dual proof uses signed integer link weights divided by \(10^8\). Each positive multiplier is a sum of row outer products divided by \(10^{16}\). For the selected global transition weights \(Q_g\) and signed link weights \(L\), the integrand \(h=f-\sum L\,\mathrm{link}+\sum\langle Q_g,\mathrm{transition}\rangle\) has integral at least \(M\).

On each finite radial cell interpolate the local positive multipliers linearly between its endpoints and add their pairings to \(h\). Expand the resulting polynomial coefficients in the Bernstein basis of degree \(s+1\). The monomial coefficients for \(r^p=(a+(b-a)u)^p\) in degree \(s\) at index \(j\) are \(\sum_d {j\choose d}{p\choose d}{s\choose d}^{-1}a^{p-d}(b-a)^d\). Multiplication by the interpolation weights \(1-u,u\) gives the coefficients \((s+1-j)/(s+1),j/(s+1)\) from the neighboring indices. These are exact polynomial identities. Each Bernstein coefficient can also receive a positive test from a homogeneous radius-independent local matrix, since the basis function multiplying it is nonnegative.

For a coefficient vector \(v\), its homogeneous part is at most \(f S(v)\). Compute this support bound using the signed coefficient of \(f\), positive parts on nonnegative entries, and absolute values on the rest. Integrate the positive part of this bound against each Bernstein basis using the cap \(\min(1,a^{-s})\) on a cell starting at \(a>0\), and cap one at zero. The constant term is a nonnegative linear interpolation and is integrated exactly against \(nr^{n-1}dr\). On the tail use \(u=1/r\), divide the homogeneous integrand by \(r^s\), and use only homogeneous local matrices. Then \(r^p/r^s=u^{s-p}\). A uniform residual \(\epsilon_T\) costs at most \(\epsilon_T M\) by the total energy bound. If \(C\) and \(D\) are the finite constant and residual integrals, this proves \(M\le (C+D)/(1-\epsilon_T)\). Integer powers verify the millionth rounding. The certificate stores every multiplier, including the per-coefficient homogeneous corrections. Solver status and numerical stopping tolerances play no role in this computation.

The exact feasible mass on **112 cells** covering \([0,16/5]\) is

\[
 M_* = \frac{27706400527465567186697987140399584150081594612605657243802126823563981938602851593576701700155596592462861686373}{24309461576637853345600298077327146256716915362108518751928082363017188681993060273930835325870080000000000000000}.
\]

The upper witness is exactly \(M_*^{-2}\), approximately 0.76982225747. The dual certifies \(M\le1146991170/10^9\). Together they give
\[
  \frac{760115}{10^6}\ \le\ c_{\mathrm{R2,opt}}\ \le\ M_*^{-2}\ <\ \frac{769823}{10^6}.
\]

The primal arrays are piecewise linear, with independent one-sided data at cell interfaces and zero data beyond their support. The checker recomputes the radial integrals, uses rational elimination to correct the selected endpoint coordinates, and checks **all** trace equalities, including the dependent ones. On every cell the Bernstein coefficient matrices of every local condition are positive definite by exact symmetric elimination. It checks both integrated transition matrices, the coefficient bounds and all diagonal signs. The zero tail gives positive semidefinite matrices. Null sets at the interfaces do not affect feasibility. A feasible witness supplies an upper bound on the optimum coefficient. Identifying the exact optimizer would require a matching dual.

## 9. Spectral and geometry checks

- **Clamped interval.** Rational outward enclosures isolate the first two positive roots of \(\cosh\beta\cos\beta=1\) near 4.730040744862704 and 7.853204624095837. The actual modes give a nonzero third-order low transition. The verifier encloses the differentiated plane-wave overlaps at frequencies 1, 3 and 6, checks directions in the new local matrices and all integrated trace links on the two noncommuting mode matrices, and certifies a positive determinant for *each* weighted transition matrix. It also checks the quadratic-coordinate formula from independently differentiated mode polynomials. For buckling, \(1-\cos x\) on \([0,2\pi]\) gives the exact normalized zero-frequency pair \((g,f)=(1/3,2/3)\).
- **Disk.** Bessel series isolate the actual clamped radial wave number near 3.19622061658254, verify its form energy and independently differentiated transform, verify the directional Hessian transform and quadratic-coordinate identity, and test the joint Grams at frequencies 0, 1 and 3. For an actual buckling radial mode take the disk of radius \(\beta\) with \(J_1(\beta)=0\) near 3.831705970207512 and \(u=J_0(r)-J_0(\beta)\). Its constant and oscillatory parts are orthogonal. Integration of \(rJ_0(r)\) and \(rJ_0(r)^2\) gives mean values zero and \(J_0(\beta)^2\) for \(J_0,J_0^2\), respectively. Thus \((g,f)=(1/2,1/2)\). The checker verifies the full rational zero-frequency matrices for both explicit buckling modes.
- **Square and rectangle.** The true clamped ground eigenvalues on the unit square and the \(6/5\)-by-1 rectangle lie in \((1293,1295)\) and \((942,946)\). Exact double-zero polynomial trials, residual variances and a symmetry-sector Temple estimate also bound the actual ground-state kinetic energy and zero-frequency occupation. These enclosures test directions in the new Grams. The quadratic-coordinate product identity is checked independently by exact two-variable polynomial integration, and the first 80 Navier comparisons are checked on each shape. For the first buckling eigenvalue the plate lower bound and buckling trial quotient give respectively \((35,55)\) and \((30,48)\). After scaling each to buckling threshold one, the Dirichlet rectangle bound gives \(g>1/3\), where \(g=\langle u,|D|^2u\rangle\) for a unit ground mode. At frequency zero its Gram gives \(0\le f\le1-g\) since \(\langle e,|D|^2u\rangle=0\), \(\||D|^2u\|^2=g\). For either derivative parity every nonzero border column is its corresponding derivative column times \(1\) or \(g\). The checker verifies this matrix identity over the entire uncertainty region by polynomial interpolation. The only nontrivial wave determinant is \(g f^2(1-g-f)\ge0\). The projected derivative determinant is \(gf(1-g-f)\ge0\). Both weighted transitions for a single real cutoff mode reduce to zero in the first row and bottom entry zero or \(g\), as checked exactly. Products of interval beams are used nowhere as rectangular eigenfunctions.

The default verification runs the geometric tests before checking the numerical certificates. The interval and disk series have explicit geometric remainder bounds. Rectangle eigenvalue certification uses the full second Navier level to identify the ground-state sector before applying the stronger even-sector gap. The numerical geometry checks supplement the form proof on arbitrary domains. [Round 1 geometry derivations](R1_REPORT.md)

## Reproduction

Run `python3 -B verify_r2.py` in this directory. The verifier uses Python's standard library and embeds its own certificates. All proof decisions use integers, fractions or outward integer intervals. The clock measures runtime only.

The full command exited **0** in **19.20 seconds wall time**. The verifier clock recorded **17.022155625 seconds**. The single-file verifier embeds all 36 dual certificates and the planar primal witness. The option `--exact-masses` prints the unrounded rational dual mass for every entry.
