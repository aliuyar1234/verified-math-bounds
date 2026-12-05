# Individual eigenvalues of the clamped poly-Laplacian

**Round 1 · 4 December 2026**

For a clamped planar plate of area \(V\), every eigenvalue satisfies
\[
             \Lambda_k^{(2)}\ \ge\ \frac{711459}{10^6}
                              \left(\frac{4\pi k}{V}\right)^2 .
\]
This holds for every \(k\), on every open set of finite positive area. The classical individual consequence of Levine–Protter has coefficient \(1/3\). A volume-only proof of the conjecture would give coefficient \(1\). The planar result below also gives a buckling coefficient of \(0.843480\).

## 1. Theorems and comparisons

Write \(s=2l\), \(V=|\Omega|\), \(\omega_n=|B_1(0)|\), and
\[
 W_k=(2\pi)^2\left(\frac{k}{\omega_n V}\right)^{2/n}.
\]
The following are exact rational coefficients for \(\Lambda_k^{(l)}\ge c_{n,l}W_k^l\) and for the buckling eigenvalue \(\sigma_k\ge b_n W_k\). **Every integer in the last four columns has denominator \(10^6\).** The two classical procedures in the second column have exactly the same coefficient. The third column is the square of the lower Dirichlet coefficient reported by Track 140, rounded down here to four decimals for comparison.

| \(n\) | Levine–Protter and gap-plus-sum, \(l=2\) | Track 140 transfer | Plate \(l=2\) | \(l=3\) | \(l=4\) | Buckling |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/3 | 0.5260 | 711459 | 683356 | 658389 | 843480 |
| 3 | 3/7 | 0.6119 | 745238 | 712814 | 689393 | 863271 |
| 4 | 1/2 | 0.6757 | 771973 | 735762 | 712929 | 878619 |
| 5 | 5/9 | 0.7225 | 793699 | 755032 | 726452 | 890897 |
| 6 | 3/5 | 0.7579 | 811706 | 771717 | 737320 | 900947 |
| 7 | 7/11 | 0.7857 | 826989 | 786366 | 734901 | 909389 |
| 8 | 2/3 | 0.8077 | 839673 | 799801 | 742407 | 916336 |
| 9 | 9/13 | 0.8259 | 850740 | 811532 | 758607 | 922355 |
| 10 | 5/7 | 0.8410 | 860917 | 821663 | 769588 | 927856 |

All three orders have a direct certificate in each dimension. For order four in dimensions 8 and 10 the table uses the stronger consequence \(\Lambda_k^{(4)}\ge(\Lambda_k^{(3)})^{4/3}\). This follows by the power-mean inequality for the Fourier distribution of each trial function, the inclusion \(H_0^4\subset H_0^3\), and min–max. The same proof gives \(\Lambda_k^{(l)}\ge(\Lambda_k^{(m)})^{l/m}\) for \(l\ge m\ge1\). The published planar Dirichlet coefficient \(2/3\), for example, gives \(4/9\) for the plate. The November Wang–Xie functional transferred in this way gives about \(0.4640\) in the plane. The Track 140 numbers are comparison benchmarks only. The proof and verifier in this directory are independent of them. [Speciel](https://arxiv.org/abs/2610.05636) · [Wang–Xie, November](https://arxiv.org/html/2611.01741v2) · [Track 140, Round 2](../140-polya-eigenvalue-bounds/R2_REPORT.md)

**All orders and dimensions.** Put \(p=n/(2l)\). A fully explicit rational coefficient for every \(n,l\ge2\) is
\[
 \boxed{\quad c_{n,l}^{\rm simple}=\frac{p}{p+1}
                   \left(1+\frac{1}{18(p+1)^2}\right)
                    > \frac{n}{n+2l}.\quad}                                      \tag{1}
\]
A stronger elementary expression is given in (3). Neither formula requires an optimization. The finite certificates give substantially stronger coefficients in the table.

**Literature audit.** Levine–Protter's mean estimate is sharp in its leading term by Weyl's law. Cheng–Wei and Cheng–Qi–Wei add lower powers of \(k\). Ji–Xu sharpen such terms, with a large-index restriction in one theorem and \(2l+n\ge6\) in the unrestricted theorem. Ji–Luo further improve the mean inequalities. On any fixed smooth domain the relative size of these lower-order corrections tends to zero. A fixed positive increase in the individual coefficient requires another argument. The authors of some of these papers use “lower bounds for eigenvalues” in titles that include results for sums. [Levine–Protter](https://doi.org/10.1002/mma.1670070113) · [Cheng–Wei](https://arxiv.org/abs/0908.3829) · [Cheng–Qi–Wei](https://doi.org/10.2140/pjm.2013.262.35) · [Ji–Xu](https://arxiv.org/abs/2508.04069v2) · [Ji–Luo](https://arxiv.org/abs/2604.20367v2)

Ku, Ku and **Tang** formulated the polynomial generalization in 1992. Wang and Xia proved the Laplacian comparison. Fourier interpolation gives the pure-power version used above. Xia's account gives the coefficient \(n/(n+2m)\) for the \(m\)-th term of the earlier even-denominator-order bound, including the plate. Laptev's phase-space method and Ilyin's mean estimates are relevant to the mean-bound benchmark. Hermi's consequences for Dirichlet counting give a lower bound on the counting function, whereas a lower bound on the individual eigenvalue corresponds to an upper bound on this function. Chen–Cheng–Wang–Xia's biharmonic lower estimates concern the first eigenvalue on manifolds with positive Ricci curvature. Hook's intermediate gap estimate and the stronger Cheng–Yang and Wang–Xia gap estimates are distinguished explicitly in the introduction to Cheng–Wei's later paper. The audit identified no stronger all-domain, all-index coefficients than the displayed table. Ku–Ku–Zhang, p. 269, give the same coefficient for a pure power in the quantity used in Theorem A. Theorem B is a ratio bound. Their unrestricted reciprocal-power estimate (1.7), as printed, cannot supply another benchmark: for a fixed domain and an exponent larger than \(n/(2l)\), its right side tends to zero while its left side is at least the positive first summand. Priority against the entire literature remains unverified. In particular, the publisher exposes the 2010 Wang–Xia abstract, and the authors’ later exposition verifies the comparison theorem, but the separate constants in the original article have not all been checked. [Ku–Ku–Tang](https://doi.org/10.1016/0022-0396(92)90087-4) · [Ku–Ku–Zhang, Theorems A and B](https://journals.math.tku.edu.tw/index.php/TKJM/article/download/4454/1503) · [Wang–Xia](https://link.springer.com/article/10.1007/s11040-010-9077-8) · [Xia, §4.4](https://library.impa.br/cbm/29CBM/29CBM_05.pdf) · [Laptev](https://doi.org/10.1006/jfan.1997.3155) · [Ilyin](https://arxiv.org/abs/0909.2818) · [Hermi](https://arxiv.org/abs/0711.4067) · [Cheng–Wei, pp. 2–3](https://arxiv.org/pdf/1201.6103) · [Chen–Cheng–Wang–Xia](https://www.sciencedirect.com/science/article/pii/S0022247X11009619) · [Cheng–Yang, Trans. AMS (2006)](https://doi.org/10.1090/S0002-9947-05-04023-7) · [Wang–Xia, JFA (2007)](https://doi.org/10.1016/j.jfa.2006.11.007)

**Sharp baseline for the classical gap-plus-sum argument.** Write \(A=8(n+2)/n^2\) and \(z=\Lambda_{m+1}\). Cheng–Yang bound \(\sum_{i\le m}(z-x_i)\) by \(\sqrt A\sum_{i\le m}\sqrt{x_i(z-x_i)}\). Wang–Xia give \(\sum_{i\le m}(z-x_i)^2\le A\sum_{i\le m}x_i(z-x_i)\). Even imposing both at *every* index, all Levine–Protter partial sums, and Weyl asymptotics yields exactly \(n/(n+4)\) as the best possible universal coefficient for abstract ordered lists. To see the upper limit, take the genuine spectrum of a smooth fixed domain and replace its first \(k\) entries by their mean. Every partial sum increases or stays fixed. For \(m<k\) both gap inequalities have zero gaps. For \(m\ge k\) the cutoff is unchanged. The Cheng–Yang left side stays fixed and its right side increases by concavity of \(\sqrt{x(z-x)}\) on \([0,z]\). The signed Wang–Xia integrand \((z-x)(z-(1+A)x)\) is convex, so its sum decreases. Order-one Berezin Riesz bounds also survive by convexity of \((z-x)_+\). Each list has the original Weyl law. As \(k\to\infty\), the modified \(k\)-th entry divided by \(W_k^2\) tends to \(n/(n+4)\). The same flattening argument preserves all convex Riesz means of order at least one. These lists serve as witnesses for the spectral inequalities. The proof below uses eigenfunction identities they do not have to satisfy.

## 2. Forms, normalization and a closed-form proof

For \(u\in H_0^l(\Omega)\), let \(\tilde u\) be its zero extension. With the unitary Fourier transform the form is \(q_l(u)=\int |\eta|^{2l}|\widehat{\tilde u}(\eta)|^2\,d\eta\). The norm \(q_l+\|\cdot\|^2\) in squared form is equivalent to the usual Sobolev norm. The extension and all derivatives through order \(l\) follow by completing compactly supported smooth functions. On a bounded open set the form has compact resolvent by Rellich. Its kernel is zero since an \(L^2\) Fourier transform supported at the origin vanishes. Use a real orthonormal eigenbasis and dilate by \((\Lambda_k^{(l)})^{1/s}\), so the cutoff is \(1\). Until rescaling, \(V\) is the dilated volume.

Let \(U\) synthesize the first \(k\) eigenfunctions, \(P=UU^*\), and \(H=\operatorname{diag}(x_i)\) for \(x_i=\Lambda_i^{(l)}\le1\). Put \(D=-i\nabla\), \(e=V^{-1/2}\exp(i\xi\cdot x)\) on \(\Omega\), \(z=U^*e,\ f=z^*z\le1,\ r=|\xi|,\ \theta=\xi/r\). At zero choose any unit direction. Write \(d\mu=d\xi/\omega_n,\ \kappa=(2\pi)^n/(V\omega_n)\). Fourier inversion in the form of Plancherel gives
\[
 \int zz^*\,d\mu=\kappa I,\qquad
 \int r^s zz^*\,d\mu=\kappa H,\qquad M=\int f\,d\mu=\kappa k.
\]
Thus \(\int r^s f\le M\) and, in original coordinates, \(\Lambda_k^{(l)}/W_k^l=M^{-s/n}\). Angular averaging preserves all the linear identities and positive matrices below. Radial integration is against \(nr^{n-1}\,dr\).

For even \(l\), set \(Y_l=|D|^l\), a local scalar derivative. For odd \(l\), take the vector derivative \(Y_l=D|D|^{l-1}\). Then \(Y_l U H^{-1/2}\) is an isometry. Test Bessel with \(e\) in the scalar case and \(\theta e\) in the vector case. Integration by parts through order \(l\) gives \(r^s z^*H^{-1}z\le1\). Consequently
\[
                  0\le f\le\min(1,r^{-s}).                         \tag{2}
\]
This extends the energy-orthogonality cap studied for the Laplacian by Wang and Xie. [Wang–Xie, September](https://arxiv.org/abs/2609.23923)

Put \(t=r^s,\ a=1+1/p,\ D_q(a)=(a^q-1)/q\) with \(D_0(a)=\log a\). Using the energy inequality with dual multiplier \(1/(a-1)\) gives \((a-1)M\le \int_0^a(a-t)\min(1,t^{-1})\,d(t^p)=I\). Integration proves the closed-form bound
\[
 c_{n,l}^{\rm cap}=
 \left(\frac{a-1}{a-p/(p+1)+p[aD_{p-1}(a)-D_p(a)]}\right)^{1/p}. \tag{3}
\]
With the constant cap \(1\) the resulting mass bound is exactly \(a^p\). The reduction from (2) is at least
\[
 \frac{p}{a-1}\int_1^a(a-t)(t-1)t^{p-2}\,dt
 \ \ge\ \frac{1}{6pa^2},
\]
using \(t^{p-2}\ge a^{-2}\) there. Since \(a^p\le e<3\), this gives \(M\le a^p(1-1/(18pa^2))\). The tangent inequality \((1-u)^{-1/p}\ge1+u/p\) proves (1).

**Unbounded finite-volume sets.** A sequence bounded in \(H_0^l\) has bounded zero extensions in \(H^1(\mathbb R^n)\), hence in some \(L^b\) for \(b>2\). Its squared \(L^2\) mass outside \(B_R\) is uniformly \(O(|\Omega\setminus B_R|^{1-2/b})\). Local Rellich gives global compactness. For \(\Omega_R=\Omega\cap B_R\), min–max gives decreasing \(k\)-th eigenvalues bounded below by the value on \(\Omega\). Approximate each vector in a basis of the first \(k\)-dimensional eigenspace span by a compactly supported smooth function in form norm. The corresponding norm and energy Gram matrices converge, so their maximum Rayleigh quotient tends to \(\Lambda_k^{(l)}(\Omega)\). Each approximating span lies in \(\Omega_R\) for all sufficiently large \(R\). This proves convergence of the eigenvalues, and \(V_R\uparrow V\). It also explains why no multiplication by an unbounded coordinate is needed on an unbounded set.

## 3. Coordinate identities and a matrix for transitions above the cutoff

For an even integer \(i\) use the scalar symbol \(b_i(\eta)=|\eta|^i\), including \(b_0=1\). For odd \(i\) use the vector symbol \(b_i(\eta)=\eta|\eta|^{i-1}\). Let \(B_i=U^*b_i(D)U\), componentwise for a vector. For \(i>l\) this denotes a Fourier **form** on pairs of columns, defined up to \(i=s\), with \(B_s=H\). Also write \(Y_i=b_i(D)\) for genuinely differentiated functions when \(i\le l\). In particular \(B_2\) is compressed kinetic energy, and \(B_3\) for the plate is a well-defined finite matrix of third-order forms.

On a bounded set \(x_a u\) and \(x_a x_bu\) belong to \(H_0^l\) by approximation. Let \(X^a_{ji}=\langle u_j,x_a u_i\rangle\) with eigenvalues \(y_j,x_i\). Weak testing with the two coordinate products and the Fourier product rule give
\[
 (y_j-x_i)X^a_{ji}=-s\,\langle u_j,\partial_a(-\Delta)^{l-1}u_i\rangle_{\rm form},\qquad
 \sum_{j,a}(y_j-x_i)|X^a_{ji}|^2=l(n+s-2)(B_{s-2})_{ii}.          \tag{4}
\]
For the first identity subtract the two weak eigenvalue equations tested with the coordinate product. The commutator symbol is \(-i\partial_{\eta_a}|\eta|^s\). For the second, subtract \(\mathrm{Re}\,q_l(u_i,x_a^2u_i)\) from \(q_l(x_au_i,x_au_i)\). The difference is one half the integral of \(\partial_{\eta_a}^2|\eta|^s\,|\hat u_i|^2\). Sum over \(a\) and use the form spectral expansion. All products used in this argument are continuous in form norm on functions supported in the fixed enclosing ball. For the plate the single commutator is \(4\partial_a\Delta\), the iterated commutator in the order \([[H,x_a],x_a]\) is \(4\Delta+8\partial_a^2\), and its sum is \(4(n+2)\Delta\) as a form. For a rough boundary (4) makes no assertion that \(x_a u_i\) lies in the operator domain or that \(\partial_a\Delta u_i\) belongs to \(L^2\).

Let \(K_{ij}=\kappa\operatorname{Re}\operatorname{Tr}\sum_a B_{i,a}B_{j,a}\) for odd \(i,j\), or the scalar product of matrices with the same trace convention for even \(i,j\). Let \(T_i=\kappa\operatorname{Tr} B_i,\ S_i=\kappa\operatorname{Tr}((I-H)B_i)\) for even \(i\). Use odd indices \(i,j\le l\) in the following matrix:
\[
 \begin{pmatrix}
 l(n+s-2)S_{s-2}-s^2 K_{s-1,s-1}/2 &
       \big((n+i-1)S_{i-1}-sK_{i,s-1}\big)_i^\top/2\\
 * & (T_{i+j}-K_{ij})_{ij}
 \end{pmatrix}\succeq0 .                                           \tag{5}
\]
Here is a derivation including the mixed entries. For low index \(h\) and high index \(j>k\) put \(x=x_h,\ y=y_j\). The first Gram column has entries \(\sqrt{\kappa(1-x)(y-x)}X^a_{jh}\). Its norm squared is the upper left entry by (4). Indeed the sum of the low–low terms in the weighted identity is half the sum of \((y-x)^2|X|^2\), by interchanging \(h,j\). The other columns have entries
\(-\sqrt{\kappa(1-x)/(y-x)}\,d^i_{jh,a}\), where \(d^i_{jh,a}=\langle u_j,\partial_a(-\Delta)^{(i-1)/2}u_h\rangle\) is real and antisymmetric. Define the ratio as zero if \(x=y=1\). The Fourier product rule gives \(\sum_{j,a}X^a_{jh}d^i_{jh,a}=-(n+i-1)(B_{i-1})_{hh}/2\) by differentiating \(\eta|\eta|^{i-1}\). Low–low antisymmetrization with weight \(1-x\) gives \(-sK_{i,s-1}/2\) after summation and normalization. These facts give the stated mixed entries. In the lower block enlarge the Gram by replacing \((1-x)/(y-x)\) by \(1\). The added matrix is positive. Parseval for \(i,j\le l\) and removal of the low part give precisely \(T_{i+j}-K_{ij}\). This proof covers a cutoff inside a multiple eigenvalue.

## 4. Local moments and whole-space projections

All matrix entries below use real parts of Hermitian inner products. When scalar and vector symbols appear in one Gram, embed a scalar \(w\) as \(\theta w\) in the vector space of \(n\) copies. Write \(C_i z\) for this embedding of \(B_i z\) when \(i\) is even, and for \((B_{i,a}z)_a\) when it is odd. Set
\[
 m_i=\langle\theta z,C_i z\rangle,\qquad
 V_{ij}=\langle C_i z,C_j z\rangle,\qquad
 E_{ij}=\langle C_i z,H C_j z\rangle .
\]
Here \(H\) acts componentwise and \(m_0=f\). These are local functions of \(\xi\). The bounds \(|m_i|,|V_{ij}|,|E_{ij}|\le f\) hold. For even \(i\) the Fourier power-mean inequality gives \(0\le B_i\le I\). For odd \(i\le s-1\), split \(i=d+h\) with even \(d\le l\) and odd \(h\le l\). The scalar map \(Y_dU\) is a contraction, as is the vector map \(Y_h U\), by Hölder and \(H\le I\). Since \(B_{i,a}=(Y_dU)^*Y_{h,a}U\), the stacked compression is a contraction. This proof includes the plate gradient and third-order forms. The exact Hessian norm identity \(\sum_{ab}\|\partial_a\partial_b u\|^2=q_2(u)\) follows from \(\sum_{ab}\eta_a^2\eta_b^2=|\eta|^4\).

The global links used by the verifier are
\[
 \begin{aligned}
 \int m_i&=\int r^i f=T_i &&(i\text{ even}),\\
 \int V_{ij}&=\int r^i m_j=K_{ij}
                     &&(i,j\ge1\text{ of the same parity}),\\
 \int E_{ij}&=\int r^s V_{ij}
                     &&(i,j\ge1\text{ of the same parity}),\\
 S_i&=\int(1-r^s)m_i &&(i\text{ even}).
 \end{aligned}                                                       \tag{6}
\]
All integrals hereafter have measure \(\mu\). For odd \(i,j\), \(r^i m_j\) contains \(\xi_a r^{i-1}\) and its Fourier matrix moment is exactly \(\kappa B_{i,a}\). The other identities follow from the corresponding even moment, \(\int zz^*=\kappa I\), \(\int r^s zz^*=\kappa H\), and cyclicity of the real trace. No angular factor remains in a same-parity Gram entry. Absolute convergence follows from \(\int(1+r^s)f<\infty\).

The following list specifies the continuum relaxation. Retain the bounds just proved, nonnegativity of even \(m_i\) and all Gram diagonals, (5), (6), and these local positive matrices. They are affine in the stored entries.

1. For \(0\le i,j\le l\), form the Gram of \(\theta e\) and the embedded \(Y_iUz\). The first diagonal is 1, the first row is \(r^if\), and the lower block is \(m_{i+j}\). This follows by the Fourier symbol products and integration by parts on zero extensions. Include its lower block and \(f-m_s\ge0\).
2. The Gram of \(\theta z,C_i z\), \(1\le i\le s\), has diagonal corner \(f\), first row \(m_i\), and lower block \(V\). Apply \(H^{1/2}\) to these columns to obtain corner \(m_s\), first row \(V_{si}\), and lower block \(E\). Their difference is the Gram from \(I-H\). Principal submatrices of the first Gram are used as well. Include \(V_{ii}\le m_i\) for even \(i\), from \(B_i^2\le B_i\), and \(V_{ii}\le f\) for odd \(i\).
3. Project the first set of derivative columns, \(i=1,\ldots,l\), and \(\theta e\) off the low scalar eigenspace componentwise. The resulting Gram has corner \(1-f\), first row \(r^if-m_i\), and lower block \(m_{i+j}-V_{ij}\). Same-parity principal blocks of the latter may be tested separately.
4. For each \(1\le i\le l\), take all positive \(j\le s\) of the same parity as \(i\). One more matrix, with rows ordered as three individual columns followed by this \(j\)-group, is
\[
 \begin{pmatrix}
 1 & f & r^if & (r^im_j)_j\\
 * & f & m_i & (V_{ij})_j\\
 * & * & m_{2i} & (V_{2i,j})_j\\
 * & * & * & ((1-i/l)V_{jh}+(i/l)E_{jh})_{jh}
 \end{pmatrix}\succeq0.                                             \tag{7}
\]
For even \(i\), use \(e,Uz,Y_iUz,Y_iU B_jz\). The exact lower block contains \(B_{2i}\) between the compressed vectors. The scalar tangent inequality \(t^{i/l}\le1-i/l+(i/l)t\) for \(t\ge0\), applied to \(t=|\eta|^s\), gives \(B_{2i}\le(1-i/l)I+(i/l)H\). Thus the displayed enlargement is positive.

For odd \(i\), use the whole-space projection \(\Pi\) onto longitudinal fields, with Fourier multiplier \(\eta\eta^\top/|\eta|^2\). The map \(Lg=(\Pi(\mathbf e_a\tilde g))_a\) is an isometry since this multiplier has trace one. Take the four column groups \(Le,LUz,(\theta_aY_iUz)_a,(Y_iU B_{j,a}z)_a\). Each \(Y_i\) image is longitudinal, so its inner products against \(L\) can drop the projection. Integration by parts gives the first row. The third-to-last entry is the mixed-parity contraction \(V_{2i,j}\). The same tangent inequality proves (7). Only zero-extended form-domain derivatives enter this construction. For an explicit polynomial certificate of the tangent bound, put \(y=|\eta|^2\). The polynomial \(l-i+iy^l-ly^i\) is \((y-1)^2\sum_{j=0}^{l-2}a_jy^j\), where \(a_j=(l-i)(j+1)-l(j-i+1)_+\ge0\). The verifier multiplies out these factors. All uses of \(H\) and \(I-H\) are valid for every spectral value in \([0,1]\), including both endpoints.

Maximize \(M\) over measurable radial arrays subject to these conditions. Actual eigenfunction data map into this set by angular averaging because every tested matrix is affine. Thus its supremum to the power \(-s/n\) is a universal eigenvalue coefficient.


## 5. Continuous certificates and the exact finite ceiling

The checker stores signed integer link multipliers and integer row vectors. If \(L\) is a link multiplier its value is \(L/10^8\). The multiplier of a positive matrix is \(\sum_b bb^\top/10^{16}\). Thus incorrect optimizer output can reduce the certified coefficient, but cannot supply an extra assumption. The checker uses only Python's standard library. The embedded data are compressed JSON arrays.

Let \(A_\alpha(r,X)\) denote the left side minus the right side of a link in (6). Let \(G(r,X)\) be the integrand of (5). For signed link weights and a positive matrix weight \(Q_g\), set
\[
 h(r,X)=f-\sum_\alpha L_\alpha A_\alpha(r,X)
                         +\langle Q_g,G(r,X)\rangle .
\]
Then \(M\le\int h\). Each coefficient of \(h\) is a polynomial of degree at most \(s\) in \(r\). Here and below a matrix pairing counts both symmetric off-diagonal entries.

Partition \(0\le r\le R=3/2\) into equal intervals and write \(u=(r-a)/(b-a)\) on an interval \([a,b]\). Put \(P_j^d(u)=\binom dj u^j(1-u)^{d-j}\). For each stored coordinate vector use the bin \(X_j=\int P_j^s X\,d\mu\) and its capacity \(\nu_j=\int P_j^s\,d\mu\). For any polynomial of degree \(p\le s\), equality with its Bernstein expansion is a polynomial identity throughout the cell. Specifically the coefficient of \((a+(b-a)u)^p\) at bin \(j\) in degree \(s\) is
\[
 \sum_{h=0}^{\min(j,p)}\frac{\binom jh\binom ph}{\binom sh}
                                     a^{p-h}(b-a)^h.
\]
Capacities follow by integrating monomials times the beta density \(P_j^s\), exactly as rational numbers.

For a positive matrix test \(A(r,X)\) of radius degree \(q\), integrate it against each \(P_t^{s-q}\). Expand \(r^p\), \(p\le q\), in Bernstein degree \(q\) and use
\[
 P_t^{s-q}P_h^q=\frac{\binom{s-q}{t}\binom qh}{\binom s{t+h}}P_{t+h}^s .
\]
This handles every cross term in the coordinate \(r\) without sampling a matrix eigenvalue. On the tail, partition \(0\le v=1/r\le1/R\) instead. Use bins of \(r^s X\) against the original measure. The multiplier \(r^p\) becomes \(v^{s-p}\). Only homogeneous local tests independent of the radius are used there, including homogeneous principal blocks of (7). Since \(\int r^s f\le M\), a uniform tail residual \(\epsilon_T\) costs at most \(\epsilon_T M\).

Here are the exact scalar inequalities implemented in the checker. For a homogeneous form \(g\) in a bin, \(g(X_j)\le S(g)m_j\), with \(m_j=\int P_j^sf\). Compute \(S\) using the signed mass coefficient, the positive part of coefficients on known nonnegative entries, and absolute values on the remaining entries. On a shell, add the chosen positive tests to the degree-\(s\) expansion of \(h\). Let \(C\) be the sum of resulting constant coefficients times their capacities, and \(e\) an upper bound on the homogeneous supports of all resulting bins, enlarged to be nonnegative. Let \(d\) bound the supports of the original expansion and enlarge it to at least \(e\). If the shell has mass \(m\) and capacity \(\nu\), then
\[
              \int_{\rm shell} h\le\min(dm,C+em),\qquad 0\le m\le\nu .
\]
The bound from a coupled Gram is applied to the **whole shell**. Its Bernstein bins need not individually have a positive contribution from that Gram.

Round \(e,d\) upward on a \(10^{-8}\) grid. If \(d>e\), let \(w=\nu\min(1,\lceil C/((d-e)\nu)\rceil_{\rm grid})\), otherwise let \(w=\nu\). An upper envelope is \(H(m)=d\min(m,w)+e(m-w)_+\). Write \(\alpha=1-\lceil\epsilon_T\rceil_{\rm grid}\). The final finite relaxation maximizes \(M=\sum m+m_{\rm tail}\), with \(m_{\rm tail}\ge0\), subject to \(\alpha M\le\sum H(m)\). Sort all segment slopes in decreasing order, including a slope-zero tail of infinite capacity. At any fixed mass this filling order maximizes the right side, by exchanging mass between unequal slopes. Stop at the first point where adding more mass would violate the inequality. The verifier checks the rational segment loads, capacity constraints, and zero final budget. This gives an exact maximizing primal for the finite relaxation. A final integer-power comparison rounds \(M^{-s/n}\) down to millionths.

**Planar ceiling.** The 46 interior shells and six reciprocal tail shells for the plate give precisely
\[
  M_{\rm finite}=\frac{12543260790338772327}{10579997249200000000},\qquad
  c_{\rm finite}=M_{\rm finite}^{-2}.
\]
The complete maximizing loads are printed by the option \(\texttt{--dimension 2 --planar-loads}\).

There is also a feasible witness for the stronger, continuous problem in §§3–4. This is important because merely sharpening integration could improve the finite certificate. On 100 intervals covering \([0,17/10]\) the stored arrays interpolate linearly between rational endpoint values, with zero arrays beyond that radius. The checker recomputes all moment integrals, corrects the trial rationals in the specified pivot coordinates by exact Gaussian elimination, and verifies (6) exactly. Each local matrix on a cell is a matrix polynomial. The checker tests every Bernstein coefficient by rational symmetric elimination with strictly positive pivots. It also checks (5) and the entrywise bounds. Zero data on the tail give positive semidefinite local matrices directly. The resulting exact mass is
\[
 M_{\rm witness}=
 \frac{331376340097766757297117500587596359785190888424716621431585162907110884871885729}
      {283885410272752373227374397460940161363090666502251033702027433675000000000000000}.
\]
Consequently the best planar coefficient in this continuum relaxation lies between \(M_{\rm finite}^{-2}\) and \(M_{\rm witness}^{-2}<0.733911\). This upper endpoint applies only to the relaxation. It imposes no upper bound below one on the physical eigenvalue coefficient.

**A specific constraint for Round 2.** For the plate write \(T_h=|D|^hU\) and \(C_a=B_{3,a}\). With the Riesz multiplier \(R_a=\eta_a/|\eta|\), one has \(C_a=T_2^*R_a T_1\) and \(T_2H^{-1/2}\) is an isometry. Bessel and \(\sum R_a^2=I\) imply \(\sum C_aH^{-1}C_a\le B_2\). Use columns \((H^{-1/2}C_a z)_a,\ (\theta_aH^{1/2}z)_a,\ (H^{1/2}B_{1,a}z)_a,\ (H^{1/2}C_a z)_a\), enlarging the first diagonal to \(m_2\). The required matrix is
\[
 \begin{pmatrix}
 m_2&m_3&V_{13}&V_{33}\\
 *&m_4&V_{41}&V_{43}\\
 *&*&E_{11}&E_{13}\\
 *&*&*&E_{33}
 \end{pmatrix}\succeq0 .
\]
At the last cell's right endpoint, the feasible witness makes its quadratic form on \((-116,-262,-871,399)/1000\) smaller than \(-16/100000\). Continuity from the left gives a positive-length violation. Thus this constraint removes the exhibited witness. Improving the optimized coefficient will require a new dual certificate.

## 6. Buckling and spectral checks

On \(H_0^2\), Cauchy–Schwarz gives \(q_1(u)^2\le q_0(u)q_2(u)\). Consequently \(q_2/q_1\ge\sqrt{q_2/q_0}\). Both quotients use the same trial subspaces, so min–max gives \(\sigma_k\ge\sqrt{\Lambda_k^{(2)}}\). Compactness for the buckling denominator also follows by interpolation of strong \(L^2\) convergence with bounded \(H_0^2\) norm. Square roots of the certified plate coefficients give the last column. Already the classical plate mean gives \(\sqrt{n/(n+4)}>n/(n+2)\) by this comparison. The table exceeds both classical coefficients. This argument establishes the inequalities without a separate buckling optimization or a buckling priority claim.

The following computations use integer outward enclosures or exact rational polynomial integrals. They supplement the form proof.

- **Clamped interval.** On the unit interval the first two positive wave numbers solve \(\cosh b\cos b=1\), near \(4.730040744862704\) and \(7.853204624095837\). The positive lobes of cosine and the sign changes of \(\tanh b-\tan b\) identify the roots in order. Opposite-sign rational brackets are refined by bisection. The mode is proportional to \((\sinh b-\sin b)(\cosh bx-\cos bx)-(\cosh b-\cos b)(\sinh bx-\sin bx)\). Taylor polynomials through degree 100 and geometric tail bounds enclose the two norms, the mixed coordinate/third-derivative transition in (4), and the differentiated plane-wave overlaps for physical frequencies 1, 3 and 6. The third-order off-diagonal compression is nonzero. After scaling by the second wave number the checker tests rational directions in every local matrix family and verifies strict positivity of the actual two-by-two transition matrix (5). The one-dimensional form identities used in this check hold in that dimension as well.
- **Unit disk.** The radial mode is \(I_0(b)J_0(br)-J_0(b)I_0(br)\). The determinant \(J_1(b)I_0(b)+J_0(b)I_1(b)\) changes sign at the endpoints of the verified bracket about \(3.19622061658254\). Its fourth power is an actual clamped eigenvalue. The Bessel power series and exact radial polynomial integrals enclose the kinetic energy, the plate energy, and plane-wave overlaps at physical frequencies 0, 1 and 3. In particular the checker independently verifies the transform of \(-\Delta u\) at these frequencies. It uses the radial mode for directional tests in all the local matrix families.
- **Clamped square and rectangle.** The test uses an actual ground-state enclosure. The product polynomials are trial vectors. Clamped plate modes do not separate into products of interval beams. On the unit square the eigenvalue lies in \((1293,1295)\). On the \(6/5\)-by-1 rectangle it lies in \((942,946)\). For each, the checker integrates exactly a two-variable polynomial with double zeros on all four sides, its Rayleigh quotient \(E\), and its residual variance \(\delta^2=\|(\Delta^2-E)v\|^2\) for normalized \(v\). The full second Navier eigenvalue exceeds \(E\) by the sine spectrum and the clamped-to-Dirichlet comparison. Thus the ground eigenvalue is simple, and the even-even trial has nonzero projection onto it. Reflection symmetry then places the ground state in that sector. Within this sector the next Navier wave numbers are \((3,1)\) for these aspect ratios. The corresponding eigenvalue lower bound \(b>E\) gives \(\Lambda_1\ge E-\delta^2/(b-E)\) by the spectral theorem (Temple's bound). For the projection off the ground state the norm is at most \(\delta/(b-E)\) and the form norm is at most \(\sqrt b\,\delta/(b-E)\). This last assertion follows by maximizing \(\sqrt t/(t-E)\) for \(t\ge b\). Interpolation and normalization enclose the true gradient energy. The angle to the trial vector also encloses the true zero-frequency occupation. The checker tests directions in every local matrix family on these ground-state enclosures. They also verify the nontrivial local minor \(1-f-(m_2/f)^2>0\) on both rectangles. A second check compares the first 80 indices of both rectangles with their exact Navier spectra. The sine eigenvalues enter only as certified lower bounds for the clamped spectra.

For the interval, elementary series tails are bounded by twice their first omitted exponential term at \(|b|\le8\). For the disk all Bessel arguments have modulus below 4. Beyond the truncation the ratio of successive absolute terms is at most \(4/((h+1)(h+1+\nu))\). Both procedures enclose the complete infinite series. The rectangular residual uses a polynomial in the operator domain because its weak biharmonic image is an \(L^2\) polynomial. All geometry checks are independent of the dual multipliers.

## 7. Reproduction

Run the following command in this directory.

~~~sh
python3 -B verify_r1.py
~~~

It verifies all 27 direct certificates, the order comparison and buckling roundings, the planar primal and its excluded direction, and the geometry checks. Arithmetic in the proof checks uses integers and rational numbers, including an integer implementation of outward interval arithmetic. The clock is used only to report elapsed time. The recorded full run exited 0 in **21.105596208 seconds end to end** (20.375884708 seconds on the verifier’s internal clock). The table displays each certified lower bound as an integer number of millionths. A new computer can verify them without the optimizer, an external data file, or another track's code.
