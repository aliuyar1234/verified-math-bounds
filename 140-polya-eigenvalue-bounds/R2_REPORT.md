# Individual Dirichlet eigenvalues from weighted coordinate identities and Fourier Gram matrices

**Round 2, 4 December 2026.** The coefficient multiplies the usual Weyl prediction for the $k$-th eigenvalue. The estimates hold for every index, including a cut through a multiple eigenvalue, and for every open set of finite positive volume. A single rational calculation covers arbitrarily irregular and disconnected sets.

## 1. Result

Let $V=|\Omega|$, $\omega_n=|B_1(0)|$, and $W_k=(2\pi)^2(k/(\omega_n V))^{2/n}$. Then $\lambda_k(\Omega)\ge c_n W_k$. The last column gives lower bounds rounded down. The November column encloses the optimized published functional, and the Round 1 column gives the previously certified lower endpoint. September values are rounded to the nearest six decimals.

| $n$ | Li–Yau | September W–X | Speciel | November W–X optimum | Round 1 | Round 2 |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 1/2 | 0.538307 | 2/3 | [0.681187, 0.681188] | 0.713446 | **0.72532285** |
| 3 | 3/5 | 0.622248 | — | [0.748346, 0.748347] | 0.773984 | **0.78224749** |
| 4 | 2/3 | 0.681250 | — | [0.792642, 0.792644] | 0.813901 | **0.82205650** |
| 5 | 5/7 | 0.724595 | — | [0.823896, 0.823898] | 0.842031 | **0.85005389** |
| 6 | 3/4 | 0.757678 | — | [0.847073, 0.847074] | 0.862862 | **0.87062891** |
| 7 | 7/9 | 0.783719 | — | [0.864921, 0.864923] | 0.878866 | **0.88640800** |
| 8 | 4/5 | 0.804735 | — | [0.879077, 0.879079] | 0.891590 | **0.89876011** |
| 9 | 9/11 | 0.822044 | — | [0.890572, 0.890575] | 0.901904 | **0.90883525** |
| 10 | 5/6 | 0.836544 | — | [0.900089, 0.900091] | 0.910437 | **0.91710296** |

The finite calculations use polynomial order $D=5$ in the plane and $D=3$ in dimensions 3 through 10. Sections 2–6 give a universal variational theorem for every integer $n\ge2$ and every $D\ge1$. It contains the signed-current improvement over the November functional in every dimension. The explicit improvements over Round 1 in the table require no floating-point assumptions. The comparison columns reproduce the exact benchmarks and outward enclosures from the audited Round 1 calculation. [Round 1 report](./R1_REPORT.md) · [Wang–Xie, September](https://arxiv.org/abs/2609.23923) · [Speciel](https://arxiv.org/abs/2610.05636) · [Wang–Xie, November v2](https://arxiv.org/abs/2611.01741v2)

## 2. Operators, Fourier moments and arbitrary open sets

First take a bounded open set. Dilate it by $\sqrt{\lambda_k}$ and use eigenvalues and volume after dilation until the final scaling step. The normalized cutoff is $1=\lambda_k$. The form $\int |\nabla u|^2$ on $H^1_0$ gives the Friedrichs Laplacian. Zero extension and compact embedding on an enclosing box supply a real orthonormal eigenbasis. Let $U$ have the first $k$ eigenfunctions as columns, $P=UU^*$, $H=\operatorname{diag}(\lambda_1,\ldots,\lambda_k)$, $D_j=-i\partial_j$, $A_j=U^*D_jU$, $B=\sum_j A_j^2$. Integration by parts in $H^1_0$ makes $A_j$ Hermitian. Bessel's inequality gives $0\le B\le H\le I$.

For $e=V^{-1/2}\exp(ix\cdot\xi)$ on the domain, set $z=U^*e,\ f=z^*z\le1,\ r=|\xi|,\ t=r^2,\ \theta=\xi/r,\ A_\theta=\sum\theta_jA_j$. Choose any unit direction at zero. With $d\mu=d\xi/\omega_n,\ \kappa=(2\pi)^n/(V\omega_n)$, Plancherel for zero extensions gives

$$
 \int zz^*\,d\mu=\kappa I,\qquad
 \int \xi_j zz^*\,d\mu=\kappa A_j,\qquad
 \int t zz^*\,d\mu=\kappa H.                                      \tag{1}
$$

The three identities use only one weak derivative. In particular $M=\int f=\kappa k,\ \int tf=\kappa\operatorname{Tr}H\le M$, and $\lambda_k/W_k=M^{-2/n}$ in the original coordinates.

**Finite-measure exhaustion.** For an arbitrary open $\Omega$ of finite positive measure, zero extension and Sobolev embedding give a uniform $L^p$ bound with some $p>2$ on every $H^1_0$-bounded sequence. Hölder bounds its $L^2$ mass outside $B_R$ by a constant times $|\Omega\setminus B_R|^{1-2/p}$. Local Rellich and this tail estimate give compactness globally. The eigenvalues are positive because a zero-extension function of zero energy is constant on $\mathbb R^n$ and square integrable. Set $\Omega_R=\Omega\cap B_R(0)$. Min–max shows $\lambda_k(\Omega_R)\downarrow L\ge\lambda_k(\Omega)$. Approximate the first $k$ eigenfunctions in $H^1_0(\Omega)$ by $C_c^\infty(\Omega)$ functions. For large $R$ their span lies in $H^1_0(\Omega_R)$, has dimension $k$, and its maximum Rayleigh quotient tends to $\lambda_k(\Omega)$ by convergence of the two finite Gram matrices. Thus $L=\lambda_k(\Omega)$. Since $|\Omega_R|\uparrow|\Omega|$, every bounded-domain coefficient passes to $\Omega$.

## 3. Two positive measures from the coordinate identities

Write $m_i=\kappa\operatorname{Tr}H^i$, including $m_0=M$. Introduce the symmetric positive measure $K$ on the unit square with mass $\kappa\sum_j |(A_j)_{\ell i}|^2$ at $(\lambda_i,\lambda_\ell)$ for $i,\ell\le k$. Its moments $K_{ab}$ equal $\kappa\sum_j\operatorname{Tr}(H^a A_j H^b A_j)$. Equal-energy entries of $A_j$ vanish.

For $X^j_{\ell i}=\langle u_\ell,x_j u_i\rangle$, multiplication by a bounded coordinate preserves the form domain. The weak product rule gives $(-\Delta_D-\lambda_i)x_j u_i=-2\partial_j u_i$ in $L^2$, so the product is in the operator domain. Integration by parts and Parseval give

$$
 \sum_\ell(\lambda_\ell-\lambda_i)|X^j_{\ell i}|^2=1,\quad
 \sum_\ell(\lambda_\ell-\lambda_i)^2|X^j_{\ell i}|^2=4\|D_j u_i\|^2,\quad
 (\lambda_\ell-\lambda_i)^2|X^j_{\ell i}|^2=4|\langle u_\ell,D_j u_i\rangle|^2.
$$

Let $T$ on $(x,y)=(\lambda_i,\lambda_\ell)$, $i\le k<\ell$, have masses $\kappa(y-x)\sum_j|X^j_{\ell i}|^2$. Both $T$ and $(y-1)T$ are nonnegative finite measures. Denote their low-energy marginal moments by $T_b,U_b$, respectively. Pairing the two orientations of each low–low transition in the first identity gives, for every polynomial $q$,

$$
 T(q)=n\,m(q)+2K([q]),\qquad
 U(q)=4\{m(xq)-K(q(x))\}-T((1-x)q).                              \tag{2}
$$

Here $[q](x,y)=(q(x)-q(y))/(x-y)$, with its derivative on the diagonal. The second formula follows because the second coordinate identity on the tail integrates $(y-x)q(x)\,dT$. Explicitly,

$$
 T_b=nm_b+2\sum_{j=0}^{b-1}K_{j,b-1-j},\qquad
 U_b=4(m_{b+1}-K_{b0})-T_b+T_{b+1}.
$$

The empty sum vanishes. Absolute convergence follows from the form and operator norm identities above.

Taking $q=1-x,\ x(1-x),\ (1-x)^2$ in $T(q)\ge0$ gives respectively

$$
  2K_{00}\le n(m_0-m_1),\quad 4K_{10}-2K_{00}\le n(m_1-m_2),
  \quad 4K_{00}-4K_{10}\le n(m_0-2m_1+m_2).
$$

The exact Round 1 witness has equality in its current variance inequality. It therefore forces $v=p^2$ almost everywhere. Substitution into the middle test gives a **positive $0.09808627\ldots$** on the forbidden side before division by mass, or $0.06997965\ldots$ per unit mass.

For $b\ge0$, the corrected Yang inequality follows by weighting the difference of the two coordinate identities by $x^b(1-x)$. The tail has sign $y\ge1$, and low–low pairing gives

$$
 n\,m(x^b(1-x)^2)-4m(x^{b+1}(1-x))
 \le -2K\big((1-x)(1-y)[x^b](x,y)\big)\le0.                     \tag{3}
$$

For $b=0$ the divided difference is zero. For $b=1$ the correction is exactly $-2\kappa\sum_j\operatorname{Tr}((I-H)A_j(I-H)A_j)$. Equivalently, (3) is $U(x^b(1-x))\ge0$ after using (2). All higher tests used here involve bounded powers of a finite matrix.

**The planar trace budget.** In dimension two we use the full inequality

$$
                    \int(x^{-1}+y^{-1})\,dT(x,y)\le4.             \tag{4}
$$

On the energy Hilbert space, multiplication $L$ by $x_1+i x_2$ is the restriction of a normal multiplication under the isometry $u\mapsto(\partial_1+i\partial_2)u$. The norm identity follows by zero extension or integration by parts. Thus $L^*L-LL^*\ge0$. On the orthonormal energy basis $u_i/\sqrt{\lambda_i}$, its diagonal is $a_i=\sum_\ell (1/\lambda_i+1/\lambda_\ell)d_{i\ell}$, with $d_{i\ell}=(\lambda_\ell-\lambda_i)\sum_{j=1}^2 |X^j_{\ell i}|^2$. The real eigenbasis makes the two-coordinate modulus exact. The coordinate identities also give $\sum_\ell\lambda_\ell(1/\lambda_\ell+1/\lambda_i)d_{i\ell}=8$. Multiply their difference $8-\Lambda a_i$ by $(\Lambda-\lambda_i)_+$ and sum. Low–low terms cancel by antisymmetry, and the surviving terms are nonnegative. Hence $\sum_i(1-\lambda_i/\Lambda)_+a_i\le8\Lambda^{-2}\sum_i(\Lambda-\lambda_i)_+$. The planar Weyl law on bounded open sets gives the limit $V/\pi$ on the right. Monotone convergence and $a_i\ge0$ give $\sum_{i\le k}a_i\le V/\pi$. In the partial sum the low–low terms cancel. Multiplication by $\kappa=4\pi/V$ proves (4). This uses the classical Dirichlet Weyl law and no boundary trace of an eigenfunction. [Speciel, Proposition 2 and Lemmas 3–4](https://arxiv.org/html/2610.05636v1)

For any real polynomials $a,b$, the integral of
$2a(x)+2b(x)-x a(x)^2-y b(x)^2$ against $T$ is at most 4 by completing two squares. Equivalently the following matrix is positive semidefinite, with $0\le i,j\le D$:

$$
 \begin{pmatrix}4 &(T_i)_i^\top &(T_i)_i^\top\\
 (T_i)_i &(T_{i+j+1})&0\\ (T_i)_i&0&(T_{i+j}+U_{i+j})\end{pmatrix}.    \tag{5}
$$

Allowing $b$ to depend on the *low* energy keeps information lost by Jensen's inequality for the unconditional high-energy mean.

## 4. Local state and its exact moment links

All inner products below mean their real part. Define $z_a=H^a z,\ x_a=\langle z,z_a\rangle$. Use $0\le a,b\le D$ in the symmetric arrays below, and retain $x_0,\ldots,x_{2D+1}$. The calculation stores the following local coordinates.

$$
\begin{aligned}
 J_{ab}&=\langle z_a,A_\theta z_b\rangle,&
 V^+_{ab}&=\sum_j\langle A_j z_a,H A_j z_b\rangle,\\
 V^-_{ab}&=\sum_j\langle A_j z_a,(I-H) A_j z_b\rangle,&
 V_{ab}&=V^+_{ab}+V^-_{ab}=\langle z_a,Bz_b\rangle,\\
 C_{ab}&=\langle A_\theta z_a,A_\theta z_b\rangle,&
 d_a&=\langle Bz,A_\theta z_a\rangle,\qquad b_2=\|Bz\|^2.
\end{aligned}
$$

The signed scalar current $p=J_{00}/f$, energy $E=x_1/f$, and compressed energy $v=V_{00}/f$ are defined on $f>0$. Every individual stored coordinate has absolute value at most $f=x_0$. For $V^\pm$ this follows by vector Cauchy–Schwarz and $B\le I$.

Writing $b_*=\kappa\operatorname{Tr}B^2$, the full list of links follows by multiplying (1) by the displayed finite matrices and taking traces:

$$
\begin{array}{lll}
 \int x_i=m_i, &\int t x_i=m_{i+1}, &0\le i\le2D+1,\\
 \int rJ_{ab}=K_{ab}, &\int V^+_{ab}=K_{a+b,1},&\int V_{ab}=K_{a+b,0},\\
 &\int tV^+_{ab}=K_{a+b+1,1},&\int tV_{ab}=K_{a+b+1,0},\\
 \int b_2=b_*,&\int r d_0=b_*,& b_*\le K_{10}.
\end{array}                                                        \tag{6}
$$

For the last inequality $\operatorname{Tr}B(H-B)\ge0$. Jensen also gives $m_3\ge\int fE^3$ and $m_3=\int t x_2\ge\int ftE^2$. Either substitution into (3) at $b=1$ gives a pure cubic test. In particular $\int fv=\int frp$ and $\int ftv=K_{10}$ exactly. Jensen gives $\int f v^2\le b_*$. Each cross term is integrable since $\int(1+t)f<\infty$.

For precision we specify all local positive matrices. In the descriptions, a Gram matrix is formed using the indicated vectors as columns. Powers whose indices occur in the same list run from 0 to $D$, unless a smaller upper limit is written.

1. The spectral moments $x_i$ are moments of a positive measure on $[0,1]$. For each $Q=H,I-H$, use the Gram of $\theta Q^{1/2}z_i$ for $i<D$ and $(Q^{1/2}A_jz_a)_j$. Its upper, mixed, and lower entries for $Q=H$ are $x_{i+j+1},J_{i+1,a},V^+_{ab}$. Subtraction from the corresponding unweighted entries gives those for $I-H$.
2. Write ${\cal A}w=(A_jw)_j$. The transverse Gram $V-C$ is positive by projection onto $\theta^\perp$. Apply the contraction defect $I-{\cal A}{\cal A}^*$ to the columns ${\cal A}z,\theta z_i$. Its entries are $V_{00}-b_2,\ J_{0i}-d_i,\ x_{i+j}-C_{ij}$. Also use the Gram of $z_i,Bz,A_\theta z_a$, with entries given by the definitions above.
3. Put $D u=(D_j u)_j$ and let $P$ act componentwise on vector fields. The Gram of $\theta(I-P)e,\ (I-P)DUz_a$ has top entry $1-f$, cross entries $r x_a-J_{0a}$, and lower block $x_{a+b+1}-V_{ab}$. This uses $\langle e,D_j u\rangle=\xi_j\langle e,u\rangle$ for $u\in H^1_0$. Keeping all coordinate directions for the single input $z$ gives $f|\xi-c|^2\le(1-f)(E-v)$, where $c_j=z^*A_jz/f$. In particular $p^2\le v\le E$ and $f\le(E-v)/(E-v+(r-p)^2)$, with value 1 at the degenerate state.
4. There is a second Gram matrix from the whole-space projection $\Pi$ onto gradients. Its Fourier multiplier at $\eta\ne0$ is $\eta\eta^\top/|\eta|^2$. The map $Lg=(\Pi(\mathbf e_j\widetilde g))_{j=1}^n$ is an isometry, since the trace of this multiplier is one. Here the tilde means zero extension and $\mathbf e_j$ is a Cartesian unit vector. Use the four groups of columns

$$
     Le,\qquad LUz_i,\qquad (\theta_j DUz_b)_j\ (b<D),\qquad
                                      (DU A_j z_a)_j .
$$

Each inner product against a gradient can drop $\Pi$. The upper triangle, in that group order, is

$$
 \begin{pmatrix}
 1 &x_i&r x_b&rJ_{0a}\\
   &(x_{i+j})&(J_{ib})&(V_{ia})\\
   &          &(x_{b+c+1})&(J_{b+1,a})\\
   &          &            &(V^+_{ad})
 \end{pmatrix}.                                                    \tag{7}
$$

This construction uses zero-extended form-domain gradients only. It also gives $\sum_j A_jH^{-1}A_j\le I$ by projecting $L(Uw)$ onto the orthonormal gradients $D u_i/\sqrt{\lambda_i}$ in each copy. It requires no numerical lower bound on $\lambda_1/\lambda_k$.

The whole-space construction gives two additional tests. For any column $w$, Bessel applied to $L(Uw)$ against the low orthonormal gradients in each copy shows $\|\operatorname{diag}(H)^{-1/2}{\cal A}w\|^2\le\|w\|^2$. Taking the adjoint contraction yields ${\cal A}{\cal A}^*\le\operatorname{diag}(H,\ldots,H)$. Testing this defect on ${\cal A}z,\theta z_i$, $i<D$, gives

$$
 \begin{pmatrix}
  V^+_{00}-b_2 &(J_{0,i+1}-d_i)_i^\top\\
  (J_{0,i+1}-d_i)_i &(x_{i+j+1}-C_{ij})_{ij}
 \end{pmatrix}\succeq0.                                             \tag{8}
$$

In operator language even $B^2\le\sum_j A_j H A_j$ holds. Finally, in (7) keep only $a=0$ in the last group and append $LUBz$. Its inner products with the four retained groups are $V_{00},V_{0i},d_b,b_2$, and its squared norm is $b_2$. The homogeneous principal block of this enlarged Gram is retained on the tail.

The fourth-current condition survives in this description. With $w=z/\sqrt f,\ \sigma=v-p^2$, one has $\|(B-p^2)w\|\le(1+|p|)\sqrt{\sigma}$ by applying ${\cal A}^*$ to $({\cal A}-p\theta)w$. Also $\|(B-v)w\|^2\le v(1-v)$. Thus $|d_0/f-p^3|\le |p|\sigma+\sqrt{\sigma}\min(\sqrt{v(1-v)},(1+|p|)\sqrt{\sigma})\le3\sigma$. Expansion of $(B-p^2)^2$ gives $0\le b_2/f-p^4\le6\sigma$. Equation (6) then gives

$$
 |\int f(rp^3-p^4)|\le 3\sqrt{\int f\sigma\,\int ft\sigma}+6\int f\sigma .
$$

The calculation retains the underlying Gram and signed trace entries. The tempting replacement $v(1-v)\mapsto v(E-v)$ fails in general. With $B=H$ a nontrivial projection and $w$ a balanced superposition of its two eigenspaces, the proposed right side is zero and the variance is $1/4$. Strictly positive diagonal $H=B$ approaching this example gives the same failure.

## 5. The global positive matrices and the variational theorem

Write $s=2D+1$. For a moment sequence $a_0,\ldots,a_d$ of a positive measure on $[0,1]$, use the Gram tests $(a_{i+j+1}), (a_{i+j}-a_{i+j+1})$ through degree $d=2h+1$, $0\le i,j\le h$. For $d=2h$, use $(a_{i+j})_{0\le i,j\le h}$ and $(a_{i+j+1}-a_{i+j+2})_{0\le i,j<h}$. Each is the integral of a square times a nonnegative weight. Apply these rules to $m,T$ through degree $s+1$, to $U$ and $m_{j+1}-K_{j0}$ through degree $s$, and locally to the $x_i$. The last global sequence is positive since $H-B\ge0$ and the eigenbasis of $H$ diagonalizes the weighting polynomial.

For $K$, test $q(x,y)^2 x^e(1-x)^a y^f(1-y)^b$ for $e,a,f,b\in\{0,1\}$ and all monomials spanning $q$ of total degree at most $\lfloor(s-e-a-f-b)/2\rfloor$. Also take the Hilbert–Schmidt Gram of $H^i,B$, multiplied by $\kappa$, with last column $K_{i0},b_*$. Include $K_{10}-b_*\ge0$ and (5) in dimension two. Every global coordinate except the fixed number 1 has absolute value at most $M$.

**Variational theorem.** Maximize $M=m_0$ over measurable radial arrays satisfying the links (6), the local and global matrix inequalities just listed, $0\le f\le1,\ \int(1+t)f<\infty$, and the stated coordinate bounds. Radial integration has weight $n r^{n-1}dr$. If its supremum is $M_*$, then $M_*^{-2/n}$ is a universal eigenvalue coefficient. Indeed the spherical averages of the actual arrays satisfy every constraint, because the matrices are affine in their entries and preserve positivity under integration. The bounded-domain proof and exhaustion in Section 2 complete the argument.

For completeness, this hierarchy also implies a strict improvement over the optimized November formula in every $n\ge2$. Its first projections imply $\int f(E-t)=0,\ \int f(p^2-rp)\le0,\ \int f(t+2rp/n-1)\le0$ and the cap $S=(E-p^2)/(E-p^2+(r-p)^2)$. These implications hold for radial arrays by their two-by-two minors. Put $b_0=2/n$. For $a>1$ and $0\le h<b_0$ these inequalities give

$$
 (a-1)M\le n\int_0^\infty r^{n-1}\max_{|p|\le1}
 \frac{1-p^2}{1+r^2-2rp}\,[a-r^2-(b_0-h)p^2-hrp]_+\,dr=:J(a,h).
$$

Indeed $S$ increases with $E$ at fixed $p,r$, and $E\le1$. At $h=0$ this is the November functional because for a prescribed occupation $f$ its least possible $|p|$ is $[rf-\sqrt{(1-f)(1-r^2 f)}]_+$. The ratio $(a-1)/J(a,0)$ attains a positive maximum at finite $a$. It goes to zero at $a\downarrow1$ and at infinity, the latter by testing $p=0,r^2<a/2$ and integrating $r^{n-1}/(1+r^2)$. At a maximizing $a$, every active pointwise maximizer on $0<r<\sqrt a,\ r\ne1$ has $0<p<\min(r,1/r)$: the derivative at 0 is positive, reflection improves a negative $p$, and the cap reaches its maximum at $\min(r,1/r)$ while the penalty there is strictly increasing. Thus the active $h$-slope is the cap times $p(p-r)<0$. The right derivative of a maximum is the largest active slope, by compactness, and dominated convergence applies on the common bounded radial support. Hence $J(a,h)<J(a,0)$ for some small $h>0$. This handles dimensions outside the table without extrapolation. [Wang–Xie, §4](https://arxiv.org/html/2611.01741v2#S4)

## 6. Exact passage from the continuum to the finite certificate

The finite method in this section has a rational optimum and an explicit maximizing primal witness. The stronger variational problem in Section 5 has a separately checked feasible witness in Section 7. These distinctions matter when comparing what different optimizations can prove.

**Spectral coordinates for error bounds.** In addition to monomials one may evaluate every stored moment on shifted Legendre polynomials $P_i(2x-1)$. Their modulus on $[0,1]$ is at most one. Thus each local entry is bounded in absolute value by $f$, and each used homogeneous global entry by $M$, also in this basis. This applies to mixed moments by Cauchy–Schwarz or integration against $K$. Include these bounds in the variational problem. The exact change of basis is

$$
 x^m=\sum_{i=0}^m \frac{(2i+1)(m!)^2}{(m-i)!(m+i+1)!}\,P_i(2x-1).
$$

The coefficient formula follows by integrating the shifted Rodrigues formula by parts $i$ times and using orthogonality. Products use the tensor change of basis with equal symmetric coordinates combined. For a homogeneous linear form write $s(a)$ for its elementary upper support after substitution. Count the coefficient of the mass with its sign. For the other coefficients take their absolute values, except that a known nonnegative coordinate uses only the positive part. Locally these coordinates are the diagonal terms of $V^+,V^-,C$ in the shifted basis and $b_2$. Globally they are $K_{00}$ and $b_*$. Thus $a\le s(a)f$ locally or $a\le s(a)M$ globally.

**Integration without sampling an extremum.** Partition $[0,R]$ into $N$ equal radius intervals, with $R=2$ in the plane and $R=8/5$ otherwise. On $[l,u]$ use $s=(r-l)/(u-l)$ and the nonnegative weights $w_0=(1-s)^2,\ w_1=2s(1-s),\ w_2=s^2$. For any coordinate vector $X(r)$ let $X_j=\int w_j X\,d\mu$ and $\nu_j=\int w_j\,d\mu$. The coefficients of $1,r,r^2$ in this basis are exactly $(1,1,1),(l,(l+u)/2,u),(l^2,lu,u^2)$. The scalar $\nu_j$ is the integral of a polynomial on rational endpoints. Homogeneous positive matrices remain positive separately on each $X_j$. For each radius-dependent Gram $A+rS$ of Section 4, test its integral against $1-s$ and $s$. These give

$$
 (A+lS)(X_0)+\tfrac12(A+uS)(X_1),\qquad
 \tfrac12(A+lS)(X_1)+(A+uS)(X_2).
$$

The constant coordinates in these evaluations are $\nu_j$. The homogeneous principal blocks of these Grams are imposed on each of the three bins.

On $r\ge R$, use $u=1/r$ on four equal intervals in $[0,1/R]$. The variables are now integrals of $w_j tX$ against the original radial measure, using the same three Bernstein polynomials in the new coordinate. The coefficient triple for each link $1,r,r^2$ is read from $u^2,u,1$, respectively. Only homogeneous positive matrices are used there. This includes all frequencies. In particular a tail error proportional to its weighted mass is bounded using $\int tf\le M$.

**A certificate is a list of integers.** A signed rational multiplier $L_i$ is attached to each equality in (6). Every matrix test has a finite list of integer vectors $b$. Their positive multiplier they describe is $\sum_b bb^\top/10^{18}$. For the selected data, the precise common denominator is given by the square of the checker’s field $\texttt{UNIT}$. Any such data are valid trials. In particular a proposed direction can be inaccurate without making the inequality false.

Let $G_i$ be the global side of link $i$, $A_i$ its local integrand. Sum the chosen global positive tests into $Q_g$, a linear form in global moments and the fixed unit coordinate. Form the residual $\sum L_iG_i-M-Q_g$. Its constant component is $-c_g$. The upper support of the negative of its homogeneous component is $\epsilon_g$. Then

$$
                  (1-\epsilon_g)M\le c_g+\int\sum_i L_i A_i .
$$

On each inside shell, collect $\sum L_i A_i$ into the three coefficient forms $a_j$ using the preceding integration rules. Add the chosen local positive tests to these forms, distributing the coupled tests over their bins. Write $c_j$ for the resulting constant coefficient and $e_j$ for the upper support of the remaining coefficients. For the shell mass $m=\int_{\rm shell}f$ and $h=\int_{\rm shell}\sum L_i A_i$ this gives

$$
 h\le c+e m,\qquad h\le d m,\qquad
 c=\sum_j c_j\nu_j,\quad e=\max(0,\max_j e_j),\quad d=\max_j s(a_j).
$$

The second inequality uses the unmodified link forms. Nonnegative constants arise from the top-left entry of each squared Gram test. On the tail, the analogous homogeneous residuals give $h_{\rm tail}\le\epsilon_T M$.

For a short rational primal solution, round $e,d$ upward to a $10^{-9}$ grid, increasing $d$ to $e$ if necessary. Let $\nu=\sum\nu_j$. If $d>e$, round $c/((d-e)\nu)$ upward to the same grid, cap it at 1, and multiply by $\nu$ to get $b$. Otherwise put $b=\nu$. A valid shell envelope is

$$
                     H(m)=d\min(m,b)+e(m-b)_+,\qquad 0\le m\le\nu .
$$

Let $\alpha=1-\lceil10^9(\epsilon_g+\epsilon_T)\rceil/10^9$ and $C=\lceil10^9 c_g\rceil/10^9$. The finite relaxation specified here maximizes $M=\sum m_k+m_{\rm tail}$, where $m_{\rm tail}\ge0$, subject to $\alpha M\le C+\sum_k H_k(m_k)$. Every physical state maps into it.

To maximize the right side at any prescribed mass, sort the marginal slopes of the shells in decreasing order, including a final slope-zero tail of infinite capacity. Moving mass from a smaller slope to a larger unfinished one cannot decrease the gain. This proves the sorting rule, including ties. Start with budget $C$, fill each segment of length $b$ or $\nu-b$, and add its slope minus $\alpha$ times the mass taken to the budget. Stop precisely when filling further would make the budget negative. Beyond that point no subsequent slope can restore feasibility. The checker verifies the final rational loads, their capacities, and exact equality in the budget. It therefore supplies **both a universal lower coefficient and the exact ceiling of this particular finite linear program**. Powers $2/n$ are rounded downward by comparing integer powers.

## 7. What the planar obstructions establish

For the planar shell LP in Section 6 with $N=150$, the exact coefficient is

$$
  \boxed{C_{\rm shell}=\frac{44638932187500000000}{61543534733071650377}}
  \qquad(0.725322852857\ldots).
$$

Its rational maximizing shell loads are reconstructed by the preceding greedy rule. The command `python3 -B verify_r2.py --dimension 2 --planar-loads` prints every load, including the tail. Their sum is exactly $1/C_{\rm shell}$.

For the *uncompressed* continuum moment relaxation of Sections 3–5 at $D=5$, the independent feasible profile on 228 cells yields

$$
 C_{\rm shell}\ \le\ C_{\rm continuum}
 \le\ \boxed{\frac{12500000000000}{17219982111761}}
 \qquad(0.725900870214\ldots).
$$

The remaining interval has width below $0.0005781$. The fraction on the right is an exact rational obstruction. A closed-form value or matching optimizer for the continuum relaxation is open. None of these method ceilings bounds the coefficient for genuine domains from above.

The independent continuum witness is encoded as rational global moments and two rational endpoint vectors per radius cell on $[0,2]$. Use the straight line between the two vectors in a cell and zero beyond 2. Endpoints of adjacent cells may differ on a null set. Rational corrections are explicit. For each coordinate with one prescribed radial moment, add a constant. For a coordinate with two prescribed moments, add $A+B\,I(r^2)$, where $I(r^2)$ is the piecewise-linear interpolant of $r^2$. Solve the two-by-two linear system using exact integrals. The checker recomputes all moment identities after the correction. Every homogeneous local matrix is affine on each cell and positive definite at both endpoints. Each inhomogeneous Gram is quadratic. Its two endpoint matrices and its middle Bernstein matrix are positive definite. The checker tests these claims by fraction-free elimination and checks the global matrices and coordinate bounds. This gives a feasible continuum profile with **exactly** its announced mass. Angular mixing or a numerical PSD tolerance is unnecessary.

The two ceiling statements answer different questions. Optimizing the shell linear program in Section 6 further cannot improve its exact answer. Changing the rational trials or keeping more of the moment matrices can improve it. In particular, a rational feasible continuum profile proves an upper bound on the best coefficient obtainable from those matrix tests. Equality of that upper bound with the unknown continuum optimum would require a matching dual certificate. The Round 1 interval $0.713446\le C_2^{(1)}\le0.713450001$ had the same distinction.

## 8. Diagnostics and reproducibility

In particular (6) gives $\int ftv=\int fr\,\mathrm{Re}\langle A_\theta w,Hw\rangle$. After centering both factors, $\left|\int f(tv-rpE)\right|\le\int fr\sqrt{(v-p^2)E(1-E)}$. The first search used the scalar $v$-cap, the two weighted identities, Yang tests and a signed mixed-energy Cauchy–Schwarz test. Its planar mesh gave about $0.7183$. Testing that profile showed a mixed energy/current residual near $0.0166$ in absolute value, while its pointwise variance budget integrated to only about $0.0013$. These are exploratory mesh observations. Keeping the filtered columns accounts for this difference.

In a later search, before adding (8) and the $LUBz$ column, an independently verified rational degree-five continuum witness had mass $137776588645227/10^{14}$. Its left limit at $r=162/95$ gave

$$
 V^+_{00}-b_2=-166714627026881774778799/4410551332920000000000000000<0.
$$

The violation persists on an interval by continuity within that cell. Thus the whole-space projection rules out even a witness which already satisfies the weighted trace, quartic-current, and conditional planar trace tests. The final model includes (8).

There is a specific limitation to improving the result further. The moment proofs control the total and **first** high-energy moment of the positive tail. An arbitrarily small amount of its mass can carry finite first moment very far above the cutoff. The square-coordinate identity supplies no uniform second high-energy moment of this measure. In addition, the rational witness has compact frequency support. Actual eigenfunction Fourier densities on a finite-volume open set cannot have compact support. A band-limited zero extension is real analytic and would vanish on a set of positive measure, hence everywhere. Quantitative information linking different frequencies, or a stronger joint constraint on the two tail variables, could therefore yield a Round 3 improvement. The window in Section 7 limits what can be gained **without changing the stated matrix tests**. Wang–Xie's residual vector field is another possible input. Their §4.3 supplies no volume-only positive lower bound that could be inserted into this certificate. [Wang–Xie, §4.3](https://arxiv.org/html/2611.01741v2#S4.SS3)

Run the checker with standard Python.

~~~sh
python3 -B verify_r2.py
~~~

Every accepted constant, shell load, polynomial integral, matrix sign in the continuum witness, and reported stress-test comparison uses integers or rational arithmetic. The compressed data at the end of the script are integer lists containing trial factors and witness endpoints. No optimizer, scientific package, downloaded table, or Round 1 module is needed to verify them. Floating-point conic optimization was used to discover candidate arrays.

The stress tests directly enumerate rectangular box spectra, including multiplicities. On a box with sides $\pi L_j$, the eigenvalues are $\sum(m_j/L_j)^2$. The differentiated sine overlaps and the half-integer plane-wave coefficients are evaluated independently of the dual certificates. Tests cover signed and transverse currents, the corrected Yang tests, the coordinate polynomial weights, the joint fourth-current estimates, and rational quadratic directions for every matrix family, including (5) and (7). The Weyl-ratio check also covers the first 80 cube indices in each tabulated dimension. A planar disk check uses an alternating Bessel series to enclose $j_{0,1}$. Here $J_1>0$ up to $2.41$ follows from its first two alternating terms. The tested disk occupations at physical frequency $s$ are $4j_{0,1}^2J_0(s)^2/(j_{0,1}^2-s^2)^2$.

The three-dimensional ball is also tested at its complete first angular triplet. If $b$ is the first root of $\tan b=b$ beyond $\pi$, the ground-to-angular current in each matching Cartesian direction has size $2\pi/(\sqrt3(b^2-\pi^2))$ after scaling. This follows by integrating the differentiated radial ground state against the normalized spherical Bessel $j_1$ state. A rational trigonometric bracket for $b/\pi$ and exact interval plane-wave overlaps exercise all three inhomogeneous Grams with nonzero momentum.

The three-dimensional spherical-shell ground functions are proportional to $\sin(\pi(r-a)/(b-a))/r$. They include the ball $a=0$. For the randomly generated disjoint balls the radii satisfy $\max R/\min R<4/3$, so the entire first cluster consists precisely of the component ground states. The next radial frequency is $2\pi/R$. The first angular frequency is the first positive solution of $\tan z=z$ beyond $\pi$, which exceeds $4\pi/3$. Higher angular potentials increase by min–max. Here $A_j=0$, so all local Grams follow from the checked stronger inequality $\sum_i f_i(1+t/\lambda_i)\le1$ for the normalized component occupations $f_i$. All global moments reduce to positive atomic measures, with $U_i$ proportional to $(n+4)\lambda_i-n\ge0$ on the selected clusters. These are exact separated spectra with rigorous enclosures for elementary or Bessel evaluations. The verifier states the mode ranges actually tested. Finite tests supplement the operator proof for arbitrary domains.
