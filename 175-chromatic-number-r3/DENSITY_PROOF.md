# A spherical harmonic certificate for unit-distance avoidance in three-space

**Claim.** Every Lebesgue measurable subset of Euclidean three-space omitting distance one has upper Banach density at most $1241/10000=0.1241$. In particular $m_1(\mathbb R^3)<1/8$ and $\chi_{\rm m}(\mathbb R^3)\ge9$ by density alone. The proof uses a finite rational certificate, checked by [harmonic_check.py](harmonic_check.py) and [independent.py](independent.py) from [record.json](record.json) in separate replays. The [full verifier](verify.py) includes the primary path and both historical bounds. The analytic reduction is given below. This is a research proof with a computational check of the finite inequalities.

The useful extra information is that **around a center in the set the entire unit sphere is empty**. When the center ranges over all of space, the harmonic energies on any finite list of spheres are determined by the ordinary two-point spectrum. Restricting to occupied centers decreases these energy matrices in the positive-semidefinite order. In that restriction the row and column at radius one vanish. These facts give a three-point constraint even though the final witness depends on just one frequency.

## 1. Periodization and normalization

It suffices to bound the density $\delta>0$ of a periodic indicator $X$. Indeed, keep the part of the set in a cube of side $a$ and repeat it with period $a+2$ on each axis. Different copies are at distance at least two. The density loss factor $(a/(a+2))^3$ tends to one uniformly in the translate. This also bounds the usual upper density in balls by covering with large cubes and then letting the ball radius tend to infinity. A Lebesgue measurable indicator can be restricted to a Borel subset of equal measure in each cube before this operation.

Write $\mathbb E$ for the uniform spatial mean in the period torus and use probability surface measure on $S^2$. Define
$$
 f(r)=\delta^{-1}\mathbb E_x\int_{S^2} X(x)X(x+ru)\,du
     =\int j_0(rt)\,d\mu(t),\qquad j_0(z)=\sin(z)/z,\quad j_0(0)=1.
$$
Here $\mu$ assigns each Fourier mode of angular wave vector $k$ weight $|\widehat X(k)|^2/\delta$ at $t=|k|$, adding coincident masses. Fourier orthogonality and spherical averaging prove the formula. Parseval and $X^2=X$ give total mass 1 and $\mu(\{0\})=\delta$. Also $f(1)=0$, $f(d)\ge0$, and $1-2f(d)+f(2d)\ge0$. The last inequality follows by taking the mean of $b-ab-bc+ac\ge0$ on three consecutive indicator values $a,b,c$ along a line at step $d$, then averaging the direction.

If eight measurable independent classes cover almost all of space, their fractions in every cube sum to at least one. For each of the eight sets the limiting upper fraction, even uniformly over translates, is bounded by the same $U<1/8$ proved below. Taking the upper limit of the sum would give $1\le8U<1$. This deduction requires no transfer from ordinary to measurable colorings.

## 2. Shell matrices

Use the positive radii $r_i$ in the data, with one additional radius 1 as the last index. Let $Y_{i,x}(u)=X(x+r_i u)$ and $\Pi_l$ denote orthogonal projection onto the real spherical harmonics of degree $l$. Use the following Gram matrices
$$
 T_l(i,j)=\delta^{-1}\mathbb E_x\langle \Pi_lY_{i,x},\Pi_lY_{j,x}\rangle,
 \qquad
 Q_l(i,j)=\delta^{-1}\mathbb E_x X(x)\langle \Pi_lY_{i,x},\Pi_lY_{j,x}\rangle .
$$
Thus $0\preceq Q_l\preceq T_l$. The extra row and column of $Q_l$ are identically zero by unit avoidance. Below $Q_l$ denotes its smaller principal block and $\widetilde Q_l$ its zero extension. For $J_l(t)_i=j_l(r_it)$, where $j_l$ is the spherical Bessel function of the first kind,
$$
 T_l=\int (2l+1)J_l(t)J_l(t)^T\,d\mu(t).
$$
Indeed, a plane wave around a center has degree-$l$ part proportional to $(2l+1)\mathrm i^l j_l(r_it)P_l(u\cdot\widehat k)$, with $P_l(1)=1$ and squared norm of the Legendre factor $1/(2l+1)$. The spatial mean kills distinct modes. The constant mode is handled by $j_l(0)=0$ for $l>0$. These equalities extend from Fourier polynomials by convergence in joint $L^2(dx\,du)$, since each translation preserves the spatial norm. See [DLMF 10.60.7](https://dlmf.nist.gov/10.60#E7) and the [spherical harmonic addition theorem](https://dlmf.nist.gov/14.30#E9).

Put $F_i=f(r_i)$ on the first $n$ indices. Under the probability law $X(x)\,dx/\delta$ the vector of spherical means has mean $F$ and second moment $Q_0$. Consequently
$$
 \begin{pmatrix}Q_0&F\\F^T&1\end{pmatrix}\succeq 0,\qquad
 g_i=F_i-\sum_{l=0}^L Q_l(i,i)\ \in\ [0,\,1-\sum_{l=0}^L T_l(i,i)].
$$
The interval follows by Parseval on each sphere, $Y_i^2=Y_i$, and domination at each omitted degree.

For two radii and a chord $d$, set $u=(r_i^2+r_j^2-d^2)/(2r_i r_j)$. Use the rotation-invariant distribution of two directions with dot product $u$. Its averaging operator on a degree-$l$ harmonic has eigenvalue $P_l(u)$, by the addition theorem (also at $u=\pm1$). The normalized mean of the three indicators, center and both endpoints, is therefore $\sum_{l\ge0}P_l(u)Q_l(i,j)$. It lies between 0 and $f(d)$ by dropping the center indicator and translating. All directions have uniform marginals, so the two-function formula follows by $L^2$ approximation even for an individual prescribed $u$. The series is absolutely convergent since $|Q_l(i,j)|\le(Q_l(i,i)+Q_l(j,j))/2$ and $|P_l(u)|\le1$.

Writing $h=\sum_{l=0}^LP_l(u)Q_l(i,j)$ and $b\ge\sup_{l>L}|P_l(u)|$, we obtain
$$
 f(d)-h+b(g_i+g_j)/2\ge0,\qquad h+b(g_i+g_j)/2\ge0.
$$
For $|u|<1$, the quantity $E_l=P_l^2+(P_{l+1}-uP_l)^2/(1-u^2)$ dominates $P_l^2$ and decreases. In fact $E_l=P_{l+1}^2+(P_l-uP_{l+1})^2/(1-u^2)$ and the recurrence gives $P_{l+2}-uP_{l+1}=\frac{l+1}{l+2}(uP_{l+1}-P_l)$. The checker computes the first omitted degrees exactly, then bounds all later ones by this envelope. At the two endpoints it uses 1.

### 2.1 A second empty row at each degree

For an extra constraint we may and do take a **compact** independent subset in the periodization of Section 1. In a bounded cube, inner regularity makes the lost volume arbitrarily small. For a fixed retained compact set there is a positive gap about one in its internal distance set. The spacing of copies preserves such a gap. It can tend to zero in the large-cube limit. Nothing below requires a uniform gap over that sequence.

For a fixed degree $l$ take the $L^2(dx\,du)$ derivative at $r=1$ of the projected field $\Pi_l Y_{r,x}$. In the formula for a plane wave, the scalar $j_l(rt)$ becomes
\[
 d_l(t)=t j_l'(t).
\]
This derivative exists with no perimeter assumptions. To see the required domination put $z_0(t)=\cos t,\ z_1(t)=\sin t$. The ordinary Bessel recurrences give
\[
 z_{l+2}(t)=(2l+1)j_l(t)-z_l(t), \qquad
 d_l(t)=z_l(t)-(l+1)j_l(t).
\]
Indeed $z_l(t)=t j_{l-1}(t)$ for $l\ge1$. Thus
\[
 d_l(t)=\cos(t-l\pi/2)+\sum_{k\le l} a_{lk}j_k(t),\qquad
 \sum_k|a_{lk}|=b_l=1+l(l+1)/2.
\]
The sum of absolute coefficients is $(l+1)$ plus the sum of $2k+1$ for $k=l-2,l-4,\ldots\ge0$. In particular $d_l$ and each of its fixed-order derivatives have magnitude at most $1+b_l$ by the integral of the plane wave against $P_k$. The radial derivative at any $r\in[1/2,3/2]$ is bounded by $2(1+b_l)$ for every frequency. Parseval and dominated convergence on the squared Fourier coefficients now justify the $L^2$ derivative. On occupied centers all difference quotients for sufficiently small increments are zero by the gap. This proves that the derivative gives an additional zero row and column in the occupied matrix. We may therefore append $d_l$ to the vector $J_l$ in $T_l$ and append zeros in $\widetilde Q_l$ at any finite list of degrees.

Also $f'(1)=0$ by the same gap. Differentiating its integral, $0=\int d_0\,d\mu=\int(\cos t-j_0(t))\,d\mu$. The unit constraint gives
\[
 \int\cos t\,d\mu(t)=0.
\]
At frequency zero $d_l(0)=0$ for every $l$. Neither the derivative rows nor this last identity need a limiting smoothness hypothesis on the initial measurable set.


### 2.2 Further tests involving occupied pairs

Equip fields in the variables $(x,u)$, with $x$ periodic and $u$ on the unit sphere, with the squared norm $\delta^{-1}\mathbb E_x\int |F(x,u)|^2\,du$. Use real functions, or take real parts in the inner product of complex fields. For positive shell $r_s$ write
\[
 Z_s(x,u)=X(x)X(x+r_su),\qquad (R_s F)(x,u)=F(x+r_su,-u).
\]
The transformation preserves the product measure and is involutive, so $P_s=(I+R_s)/2$ is an orthogonal projection. It fixes $Z_s$ and $\|Z_s\|^2=f(r_s)$. Therefore for any field $F$ and $c>0$ we have
\[
 c f(r_s)-2\langle Z_s,F\rangle+\frac{\|P_s F\|^2}{c}\ \ge\ 0.      \tag{E}
\]
Indeed this is the squared norm of $\sqrt c\,Z_s-P_sF/\sqrt c$. It uses the exchange of the two ends of the occupied pair. Its test field can mix all angular degrees even though the original Gram inequalities are per degree.

In each entry $(s,c,A)$ of **exchange**, the rows of $A$ specify the coefficients of $F$ on the projected fields at the listed shells, the unit shell and its radial derivative, followed by a coefficient of the field $X(x)$ independent of $u$. This last column is zero except in the first row. The listed weights, including $c$, are in stored units. Orthogonality in $u$ and the zero rows give
\[
 \langle Z_s,F\rangle=A_{0,*} f(r_s)+\sum_l\sum_{j=0}^{n-1} A_{lj}Q_l(s,j).
\]
Here and in this expression the sum includes **every** stored degree $l$ and every ordinary shell $0\le j<n$, with $*$ the final column. Define
\[
 y_l(t)=\sum_{j=0}^{n} A_{lj}j_l(r_jt)+ A_{l,n+1} d_l(t)+A_{l,*},\qquad r_n=1.
\]
At a single spatial mode of length $t$ the test field has angular factor $G(z)=\sum_l(2l+1)\mathrm i^l y_l(t)P_l(z)$ with $z=\widehat k\cdot u$. Reversal gives $e^{\mathrm i r_s t z}G(-z)$. The zero mode follows by the same formulas with only degree zero nonvanishing. Write $P_lP_m=\sum_k g_{lmk}P_k$. Orthogonality gives $g_{lmk}=(2k+1)\int_{-1}^1 P_lP_mP_k\,dz/2$. Integrating $\overline{G(z)}G(-z)e^{\mathrm i r_s t z}$ gives the phase $(-\mathrm i)^{l+m}\mathrm i^k=(-1)^{(l+m-k)/2}$ on nonzero terms. Thus the spectral integrand of $\|P_s F\|^2/c$ is
\[
 H_s(t)=\frac{1}{2c}\left[
 \sum_l(2l+1)y_l^2
 +\sum_{l,m,k}D_{lmk}y_l y_m j_k(r_st)\right],\qquad
 D_{lmk}=(2l+1)(2m+1)(-1)^{(l+m-k)/2}g_{lmk}.                 \tag{3}
\]
All sums are finite. The last sum uses ordered pairs $l,m$. For the primary evaluation multiply by $P_m$ successively via the three-term recurrence and $zP_k=((k+1)P_{k+1}+kP_{k-1})/(2k+1)$. For the second evaluation use the explicit integer coefficients of $2^lP_l$ and integrate monomials exactly. The two paths verify nonnegative $g_{lmk}$ summing to one in $k$ for each $l,m$, and clear the small rational denominators. These computations use no quadrature.

### 2.3 Positive spatial multipliers and the constant field

Here are two other optional strengthenings. Let $P$ denote multiplication by $X(x)$, distinct from $P_s$ above. The spatial operators with multipliers $j_0(t)$ and $\cos t$ have zero compression to occupied points. For the first operator this follows by averaging on the empty unit sphere. For the second, the operator with multiplier $r j_0(rt)$ is $r$ times sphere averaging at radius $r$. Its compression by $P$ is zero for $r$ in an open interval about one by the compact gap. Its strong derivative at 1 has multiplier $\cos t$, since the scalar difference quotients are bounded by one and converge pointwise in frequency. The compression identity follows. This argument works on arbitrary $L^2$ inputs, first on bounded representatives supported on the occupied set and then by continuity. The operators may act separately in $x$ for every $u$.

For integers $a,b$ with $|a|+|b|<100$ define the operator $H$ with multiplier
\[
 h(t)=1+(a\cos t+bj_0(t))/100 .
\]
It is positive and boundedly invertible, and $PHP=P$. Thus $P\preceq H^{-1}$. In fact $H^{1/2}P H^{1/2}$ is an orthogonal projection by the compression identity. Congruence by $H^{-1/2}$ gives the claimed inequality. Consequently one may use the Gram domination of Section 2 with $T_l$ replaced by
\[
 T_l^{(h)}=\int (2l+1)J_l(t)J_l(t)^T/h(t)\,d\mu(t).
\]
Here the vector includes the derivative field. This argument does not assert that the Fourier coefficients of a product of fields are products of their Fourier coefficients. It applies the operator inequality to the entire field before using spatial Parseval on the upper side.

For degree zero one may also put the constant **one** among the test fields. This is different from the last field $X(x)$ of (E). For an upper target $U$ choose $0<\delta_*\le U$ and assume $\delta\ge\delta_*$, since smaller densities already satisfy the result. Write $\lambda=h(0)$ and $e=(1,\ldots,1,0)$ on the listed radii including the unit radius followed by the derivative. The last row against the other fields in the upper Gram is $e/\lambda$, from their spatial means, and its last diagonal is $1/(\delta\lambda)\le1/(\delta_*\lambda)$. For the occupied Gram the last row is $(F_0,\ldots,F_{n-1},0,0)$ and the diagonal is 1. Thus the same domination holds for the augmented matrices with the stated scalar upper bound. This applies also to the ordinary choice $h=1$.

## 3. Dual certificates and a second use of the triangle

Divide certificate multipliers by the positive denominator $D=$ **den**. The integers specifying radii and distances represent thousandths. Write $M^-$ for the leading block of a matrix omitting its last row and column, $E_{ij}=(e_ie_j^T+e_je_i^T)/2$, and use the trace inner product. The common goal is a nonnegative quantity $A$ expressible in terms of just constants, $f$ and $T_l$. If $W$ is the integrand in
\[
 U+\lambda f(1)-A=\int W(t)\,d\mu(t)
\]
and $W(0)\ge1$, $W(t)\ge0$ elsewhere, then
\[
 \delta=\mu(\{0\})\le\int W\,d\mu=U-A\le U.
\]
No chromatic-number transfer theorem is used.

### 3.1 Stage 1

The two original certificates have an angular truncation at $L$. Form a sum of the following nonnegative quantities.

* Pair $V_l\succeq0$ with $T_l-\widetilde Q_l$ for $0\le l\le L$.
* Pair $B\succeq0$ with the augmented $Q_0$ matrix of Section 2.
* For every angular entry $(i,j,d,p,m)$ weight the two truncated inequalities at the end of Section 2 by $p,m\ge0$, respectively.
* Weight the upper slack $1-\sum_{l=0}^LT_l(i,i)-g_i$ by $z_i\ge0$. At this point the coefficient of $g_i$ is $-z_i+\sum b(p+m)(\mathbf 1_{i=a}+\mathbf 1_{i=b'})/2$ over entries with indices $a,b'$. Require the signed number $G_i$ to be at least this large. Add the difference times $g_i\ge0$.
* For each linear entry weight $f(d)$ (kind 1) or $1-2f(d)+f(2d)$ (kind 2) by its nonnegative multiplier.

Substitute the expression for $g_i$. The coefficient paired with $Q_l$ is $-U_l$, with
\[
 U_l=V_l^-+\operatorname{diag}(G)-\mathbf1_{l=0} B^-+
       \sum_{\rm angular}(p-m)P_l(u)E_{ij}.
\]
Verify $U_l\succeq0$ and drop the nonpositive terms $-\langle U_l,Q_l\rangle$. The remaining $A$ is still nonnegative. It contains

1. $\sum_l\langle V_l-\operatorname{diag}(z,0),T_l\rangle$,
2. $B_{nn}+\sum_i z_i+\sum_i(2B_{in}+G_i)F_i$ with zero-based last index $n$,
3. $\sum_{\rm angular}p f(d)$ and the weighted linear entries.

The historical targets are $U=7/50$ for [harmonics.json](harmonics.json) and $U=279/2000$ for [strong.json](strong.json).

### 3.2 Stage 2

The new certificate uses the full series. For sides $a,b,c$ of a triangle denote by $\tau_{abc}$ the expectation of the three indicator product divided by $\delta$, averaged over a uniform translation in the period cell and a uniform rotation of the triangle. It depends only on the **unordered** three lengths. A translated triangle with a different choice of first vertex differs by a shift depending on the rotation, which leaves the inner spatial mean fixed. Congruent realizations in three dimensions differ by a proper rigid motion, even for reflected planar drawings. Collinear cases work as well.

For a signed entry $(i,j,d,w)$ in **linked**, add the identity
\[
 w\left(\tau_{r_i r_j d}-\sum_{l\ge0}P_l(u)Q_l(i,j)\right)=0.
\]
Sort the three sides before adding contributions. This couples all represented permutations. The following entries, with nonnegative weights, can be added to the sum.

* **upper** with sides $a,b,c$ and side $d$ adds $f(d)-\tau_{abc}$. The case $d=1$ is allowed.
* **lower** with two different side slots $d,e$ adds $1-f(d)-f(e)+\tau_{abc}$. This is the normalized probability that their common vertex is in the set and the other two are out. Slots can have equal lengths.
* For a **cut**, use a pole and three endpoints. The sides from the pole are $r,s,u$ and the three opposite distances in order $12,13,23$ are $v,w,z$. Check that the symmetric matrix with diagonal $r^2,s^2,u^2$ and off-diagonal entries $(r^2+s^2-v^2)/2,(r^2+u^2-w^2)/2,(s^2+u^2-z^2)/2$ is positive semidefinite. This is necessary and sufficient for realization in three dimensions, including zero determinant. Write $a,b,c$ here for the three endpoint bits. Type 1 uses $q=a-ab-ac+bc$, type 2 uses $1-a-b-c+ab+ac+bc$. Both are nonnegative by the eight assignments. Multiply by the pole bit and divide the averaged result by $\delta$. Constants become 1, singles become $f$ on the respective radii, and products become $\tau$ on the indicated triangles. The additional optional type 3 uses $(1-X_{\rm pole})q$ in place of $X_{\rm pole}q$. It gives $1-f(v)-f(w)+f(z)$ minus the type 1 expression, with the same four sites.

Retain the $B$ and linear terms from Stage 1. Add $\sum_i G_i(F_i-\sum_{l\ge0}Q_l(i,i))=0$. Here $z_i=0$. Use $V_l$ for degrees $0,\ldots,L$ and the respective matrix $V_{\rm e},V_{\rm o}$ in **tailV** for **every** higher degree, paired with $T_l-\widetilde Q_l$ as before. All these traces converge absolutely, by the diagonal sums and bounded coefficients. Drop the $\tau$ terms after checking that every total coefficient is nonpositive. Drop the $Q_l$ terms after checking
\[
 V_l^-+\operatorname{diag}G-\mathbf1_{l=0}B^-+
 \sum_{\rm linked} wP_l(u)E_{ij}\succeq0\qquad (l\ge0).
\]
Here and below $V_l$ includes the indicated continuation above $L$. The checker tests these matrices individually through the integer $J=$ **end**. For $l>J$ use two further matrices, one per parity. In those matrices retain the exact endpoint terms $u=\pm1$ with $P_l(u)=u^{l\bmod 2}$. Replace each other summand by the lower bound
\[
 -|w| b_J(u)(E_{ii}+E_{jj})/2,
 \quad b_J(u)\ge\sup_{l>J}|P_l(u)|.
\]
This holds by $2|xy|\le x^2+y^2$ and works also for $i=j$. Optionally the positive integers $a_i$ in **weights** replace $E_{ii}+E_{jj}$ here by $(a_j/a_i)E_{ii}+(a_i/a_j)E_{jj}$. This follows by applying the same inequality to $\sqrt{a_j/a_i}x$ and $\sqrt{a_i/a_j}y$. Each resulting charge is rounded up separately, including repeated incidences. With no weights all $a_i=1$. The bound for $b_J$ is detailed below. This accounts for every harmonic degree.

The remaining $A$ is the sum of $\sum_l\langle V_l,T_l\rangle$, $B_{nn}+\sum_i(2B_{in}+G_i)F_i$, the scalar terms of the cuts and upper/lower inequalities, and the linear entries. To reduce the infinite first sum use the plane-wave expansion from Section 2 with directions equal and opposite, respectively. Equivalently apply the degree projections to $e^{\mathrm i r_i t s}$ and $e^{\pm\mathrm i r_j t s}$ on $-1\le s\le1$. This gives
\[
 \sum_{l\ {\rm even/odd}} (2l+1)j_l(r_i t)j_l(r_j t)
 =\tfrac12\left[j_0(|r_i-r_j|t)\ \pm\ j_0((r_i+r_j)t)\right],
\]
where the plus sign gives even degrees. These sums converge absolutely by Cauchy–Schwarz. Therefore for each **ordered** pair, including the unit shell, expand the parity part with coefficient $(V_{\rm e}+V_{\rm o})_{ij}/2$ at the difference and $(V_{\rm e}-V_{\rm o})_{ij}/2$ at the sum. A zero difference contributes to the constant. Subtract the corresponding parity matrix from each of the low-degree $V_l$ to avoid double counting. The file uses even integer parity entries so all this is exact at scale $D$. This completes the reduction for [record.json](record.json) at $U=1241/10000$.

### 3.3 Derivative multipliers

If the data contain **deriv**, augment each stored matrix $V_l$, $0\le l\le L$, with the corresponding last row and symmetric column from **deriv**, including its bottom-right entry. Check the full matrix for positive definiteness. Its leading block in the $Q_l$ test is unchanged. The tail multipliers are still paired only with the ordinary shells. In the spectral expression add **cosine** times $\cos t$ in stored units by Section 2.1. In the low-degree matrix terms append the derivative coordinate $d_l(t)$, with the extra row and column just described. The phase contributes its coefficient at zero while the derivative coordinates themselves vanish there.


### 3.4 Accounting for the additional tests

All the following coefficients are in stored integer units, so a nonnegative test in these units is divided by $D$ in $A$. The final test still has the form of Section 3 with scalar coefficients of either sign on the vanishing moments.

* Each entry $(s,c,A)$ in **exchange** adds (E). Add the row $(A_{lj})_{j<n}$ to row $s$ of $DU_l$ and its transpose to column $s$, including both contributions on the diagonal. Add $2A_{0,*}-c$ to the coefficient at $f(r_s)$ in the final $DW$, and subtract $H_s(t)$ from $DW$. Formula (3) at zero is $(\sum_{j=0}^n A_{0j}+A_{0,*})^2/c$. The checker requires $2(\#\text{rows}-1)\le L$, which covers all the degrees needed in (3).
* A **wave** entry $(l,a,b,W)$ uses the positive matrix $W$ paired with $T_l^{(h)}-\widetilde Q_l$. Add its leading $n$ by $n$ block to $DU_l$ and subtract $(2l+1)J_l^TWJ_l/h$ from $DW$. At zero use the exact rational $h(0)$, including only $l=0$. Repeated denominators can be grouped.
* The optional **background** data specify $\delta_*$ in millionths and the constant-field rows for the degree-zero matrices, first the ordinary one and then the degree-zero waves in file order. Verify each augmented matrix as well. If the stored final row is $(w_0,\ldots,w_{n+1},w_*)$, add $2w_i$ to the final spectral coefficient at $f(r_i)$ for $i<n$, and subtract from $K$ the **ceiling** of
\[
 \frac{2}{\lambda}\sum_{i=0}^n w_i+\left(\frac1{\delta_*\lambda}-1\right)w_*.
\]
The derivative coefficient does not enter this scalar because the spatial mean of that field is zero. Rounding the subtracted constant upward proves positivity and the atom inequality for a lower function, which is sufficient.

The corrected origin value must be at least $D$ and the corrected function must be nonnegative throughout the positive frequency axis. Each contribution is even in $t$, including (3) by parity. The old formats without these fields retain precisely their original meaning.

## 4. Primary arithmetic and the continuous frequency axis

Before including the optional derivative terms, the checker retains the denominator and assembles
\[
 DW(t)=K+\sum_d C_d j_0(dt)
 -\sum_{l=0}^L (2l+1)J_l(t)^T M_l J_l(t).
\]
Add the extra cosine and derivative-row terms of Section 3.3 when present. The scalar coefficients equal $D$ times those of $U+\lambda f(1)$ **minus** the corresponding scalar terms of $A$, including the two parity sums. The $M_l$ equal $D$ times the low-degree matrices after the adjustments in Section 3. Lengths in this formula are the actual lengths. At zero only $l=0$ survives among the Bessel terms. With no pair or wave terms check $K+\gamma+\sum C_d-\sum_{ij}M_0(i,j)\ge D$ by integers, using $\gamma=0$ if the cosine term is absent. Otherwise subtract the additional exact origin costs of Section 3.4 before this comparison.

### 4.1 Matrices, repeated indices and angular errors

The primary checker uses fraction-free symmetric elimination with positive leading pivots, verifying each exact division. Sylvester's criterion gives positive definiteness of the tested matrices, which suffices for semidefiniteness. Let $R=10^{20}$. For a stored angular entry use $\widehat P$ with $|\widehat P-RP_l|<1$ and an integer upper bound $\widehat b\ge R b$. For Stage 2 put $p=\max(w,0),m=\max(-w,0)$ in stored units. At integer scale $2DR$ each of the two ordered incidences adds $(p-m)\widehat P$ to the corresponding matrix entry and subtracts $|p-m|$ from the diagonal in its row. In Stage 1 it also debits $(p+m)\widehat b$ in the row's omitted-degree test initially holding $2R(G_i+z_i)$ in stored units.

* With $i\ne j$, the two distinct off-diagonals each represent $(p-m)P_l/(2D)$, because the symmetric basis matrix $E_{ij}$ has two halves. There is one error debit and one half of the omitted charge in each row.
* With $i=j$, the **same entry is visited twice**. The main term represents $(p-m)P_l/D$, the rounding debit is $2|p-m|$ in integer units, and the omitted charge represents $(p+m)b/D$ rounded upward. This is exactly the full coefficient of $g_i$ in $(p+m)b(g_i+g_j)/2$. There is no extra factor of two.

In both cases the true matrix minus the tested lower matrix is symmetric diagonally dominant with nonnegative diagonal, hence positive semidefinite. The same incidence convention applies to the two parity tests. The audit includes artificial cases where changing the pivot margin or the omitted charge by one integer unit changes acceptance.

For Stage 1 the Legendre recurrence is rational through $L+101$. Floor to $R$ only at the end. Use the maximum of the directly checked terms beyond $L$ and the ceiling of the energy bound from the last consecutive pair. For the larger $J$ in Stage 2 write $x=a/b$ for the cosine in lowest terms, $|a|<b$, and compute at scale $S=10^{36}$, flooring each recurrence step. The norm
\[
 N_x(h,k)^2=(h^2+k^2-2xhk)/(1-x^2)
\]
dominates both coordinate magnitudes after taking a square root and does not increase under the homogeneous recurrence by the identity of Section 2. A local error $(0,e)$ with $|e|<1$ costs at most $b$ in this norm. Including the initial $P_1$ floor, the total error through $J+101$ is at most $(J+102)b$. The code verifies it is less than half an output unit before nearest rounding. For the omitted tail take the maximum of the late magnitudes and the rounded-up norm of the last pair, **add** the norm error, and round up to $R$. Capping by the independent bound 1 is valid. Endpoints are evaluated directly.

### 4.2 Analytic frequency tail

For $v(x)=xj_l(x)$ the equation $v''+(1-l(l+1)/x^2)v=0$ shows that $v'^2+(1-l(l+1)/x^2)v^2$ is nondecreasing. Its limit is 1, by the sine and cosine formulas for $j_0,j_1$ and the recurrence at fixed degree (differentiate the resulting finite expressions). Thus for $x^2>l(l+1)$ one has $|j_l(x)|\le 1/\sqrt{x^2-l(l+1)}$. In particular $|j_l(x)|\le\sqrt2/x$ at $x^2\ge2l(l+1)$ with $x>0$. Choose an integer $T$ for which the latter applies at every shell for $t\ge T$ and
\[
 K>\frac{\sum_d |C_d|/d}{T}+
 \frac{2\sum_{l,i,j}(2l+1)|M_l(i,j)|/(r_ir_j)}{T^2}.
\]
This proves positivity to infinity. The Bessel identities can also be found in [DLMF 10.47](https://dlmf.nist.gov/10.47), [10.51](https://dlmf.nist.gov/10.51) and [10.53](https://dlmf.nist.gov/10.53).

For derivative data write $q_{li}$ for the extra cross entries of the low-degree matrices in stored units, $v_l$ for their extra diagonal, and $\gamma$ for the stored cosine coefficient. Set $E,O$ equal to the sums of $(2l+1)v_l$ over even and odd $l$, respectively. Replace $K$ on the left of the tail test by the minimum on $-1\le x\le1$ of
\[
 K+\gamma x-E x^2-O(1-x^2).
\]
This is the nondecaying part with $x=\cos t$. It is minimized with the unfavorable sign and $|x|=1$ if $E\ge O$, or $|x|=\min(1,|\gamma|/(2(O-E)))$ otherwise. For $t$ in the tail we have $|d_l(t)-\cos(t-l\pi/2)|\le \sqrt2 b_l/t$ by Section 2.1. Thus the extra charges at orders $1/t$ and $1/t^2$ are bounded respectively by
\[
  \frac{283}{100}\sum_l(2l+1)(b_lv_l+R_l),\qquad
 2\sum_l(2l+1)(b_l^2 v_l+2 b_l R_l),
 \qquad R_l=\sum_i |q_{li}|/r_i .
\]
This follows by expanding the square and the cross products and using $2\sqrt2<283/100$. The code uses doubling and bisection with rational comparisons for the cutoff.


**Tighter tail for large derivative certificates.** For derivative data without waves, when there are at least twenty ordinary shells or any exchange tests, use $T\ge1000$ and $21(T\min r_i)^2\ge121L(L+1)$, including the unit radius in the minimum. The energy inequality above gives $|j_l(r_i t)|\le 1.1/(r_i t)$. Also $d_l=v'-v/t$ at the unit radius. Cauchy–Schwarz in the energy inequality gives
\[
 |d_l|^2\le 1+\frac1{t^2-l(l+1)}<1.001^2
\]
since $L\le256$. The phase difference from Section 2.1 is bounded by $1.1 b_l/t$. Using the difference of two squares, the absolute error for the derivative square is at most $2.001\cdot1.1 b_l/t$. The two cross terms are bounded using $2\cdot1.001\cdot1.1/(r_i t)$. Thus it suffices to add $(221/100)\sum_l(2l+1)(b_lv_l+R_l)$ at order $1/t$ for all derivative corrections together.

For the other Bessel terms put $Z_{ij}=M_l(i,j)/(r_i r_j)$, separately at each degree. Apply $2|uv|\le u^2+v^2$ to the off-diagonal terms of the quadratic form evaluated at $u_i=r_i t j_l(r_i t)$. The diagonal entries retain their signs. The coefficient at order $1/t^2$ can therefore be taken to be
\[
 \frac{121}{100}\sum_{l,i}(2l+1)
 \max\left(0,Z_{ii}+\sum_{j\ne i}|Z_{ij}|\right).
\]
The same phase minimum is compared strictly to the sum of both charges and the scalar sinc charge. No decay of the derivative itself is assumed. When exchange terms occur, add just their own phase and error contributions from Section 4.5, which still apply since $1.1<\sqrt 2$. The exchange routine returns the coefficient at order $1/t^2$ divided by two, so this part is doubled before the final test.

### 4.3 Interpolation

The original witnesses use order $m=8$ and grid spacing $1/h=1/8$. For larger witnesses without the pair and wave extensions of Section 4.5 or the tighter tail above use $m=20$ and the least $h\ge4$ with $h\ge2\max(\max d,2\max r_i)$. Here $d$ ranges over the scalar arguments. For the tighter tail above with no exchange terms take $m=36$ and the centered Bernstein procedure of Section 4.5. Start with the least integer $h\ge\max(2,\max d,2\max r_i)$ and increase it until
\[
 \frac{H(1\cdot3\cdots35)^2}{36!(2h)^{36}}<10^{-8}D
\]
in actual length units, with the derivative terms of Section 4.4 included in $H$. This is the symmetric-pair interpolation debit, using the product of the distances to the nodes on the central interval. The last covered endpoint is $T$ and the last of the input nodes is $T+17/h$. For the pair and wave extensions the grid is specified in Section 4.5. Differentiating the plane wave in $L^2([-1,1],du/2)$ and using Parseval gives
\[
 \sum_{l\ge0}(2l+1)|j_l^{(a)}(x)|^2=\int_{-1}^1 |u|^{2a}\,du/2=1/(2a+1).
\]
For derivative split $a,m-a$ the two sequences in the product rule therefore cost at most $1/\sqrt{(2a+1)(2(m-a)+1)}\le1$ by Cauchy–Schwarz. The binomial sum gives the bound on the absolute $m$-th derivative of $DW$
\[
 H=\sum_d|C_d|d^m+\sum_{i,j}\max_l|M_l(i,j)|(r_i+r_j)^m.
\]
In particular there is no missing degree multiplicity, and the sums include both off-diagonals. On grid interval $[k,k+1]$ within the block $0,\ldots,m-1$, the product of distances to the nodes is bounded by $(k+1)!(m-1-k)!\le (m-1)!$. The Lagrange error is at most $H/(m h^m)$, which is $H/8^9$ in the original proof. The code compensates for the length scale $1000^m$ and subtracts a strict integer upper debit in units of $DW R^2$.

The matrix at nodes $j/(m-1)$ evaluating the degree-$(m-1)$ Bernstein basis is inverted by exact rational elimination. The inverse is multiplied by a common positive denominator, irrelevant for signs. In each output row subtract the node error times the absolute row sum. The Bernstein basis is nonnegative and sums to one. The two de Casteljau children at $1/2$ use adjacent additions and powers of two to give all coefficients the same positive scale. The right edge is reversed. Only strictly positive lower coefficients certify a block. Shared endpoints are retained and the final block extends at least to $T$.

### 4.4 Fixed-point nodes

All calculations below are for nonnegative grid nodes. The sine and cosine arguments supplied to the Taylor series are at most $1/2$. For the scalar terms use $q=10^{40}$ and for the shell terms use $q=10^{230}$ at $L\le80$. The code also supports larger degrees by choosing a larger decimal scale and checking the growth inequality below. The Taylor recurrences in **initial** retain powers through $2m_0,2m_0+1$, with $140\le m_0\le300$ chosen so $2^{2m_0}(2m_0)!>q$. The alternating tails are below $1/q$. Each multiplication factor is at most $1/4$ in modulus and each floor costs less than $1/q$. Thus individual term errors are at most $4/(3q)$, including the initial sine floor. The two-component step error is below $1000/q$ for the original 140 terms and below $2000/q$ throughout the allowed range. A rotation in **samples** multiplies the preceding Euclidean error by at most $1+2000/q$ and adds at most $2002/q$ including coordinate rounding. Through $800000$ steps the geometric sum is below $2\cdot10^9/q$ (use $(1-s)^{-1}$ for the exponential upper bound when $0\le s<1$). The original $10^5$ steps also meet the stated $10^9/q$ estimate. Division by the smallest positive scalar argument costs at most 8000, so final flooring to $R$ gives absolute error $<2/R$.

In the centered case using the tighter tail, a scalar rotation step can exceed $1/2$ and be as large as 1. Evaluate it at half the argument and square once, flooring each coordinate. The extra operation changes the step error bound to $(4000+2000^2/q+2)/q<4004/q$. The same geometric sum for 800,000 rotations is below $4\cdot10^9/q$. Even multiplying by 8000 for small arguments and flooring at $R$ leaves error below $2/R$. The shell steps never require this extra operation.

For a shell argument $x\ge1$, **bessel** uses $j_0=\sin x/x$, $j_1=(j_0-\cos x)/x$, and $j_{l+1}=(2l+1)j_l/x-j_{l-1}$. Errors initially are below $10^{10}/q$. The accumulated floor error and propagation are covered by keeping a running majorant at least $1/q$ and multiplying it by $(2L+1)/x+2$ at each step. For $l<80$ a factor 162 also suffices directly since $2l+1\le159$. The precision test $(2L+2)^L 10^{12}R<q$ covers the unmodified recurrence (use $2l+1\le2L-1$ at every step). Optional scale reduction divides by an exact power of ten and floors, still within the initial $10^{10}$ budget at the reduced scale. When reduced, the new scale is $10^{38+Lk}$ with $k$ the digit count of $\lfloor(2L+1)/x\rfloor+3$. The propagation factor is below $10^k$, so flooring to $R$ still leaves error $<2/R$.

For $0<x<1$ the first term is $x^l/(2l+1)!!$ and the successive term ratio is $-x^2/[2k(2l+2k+1)]$. The first-term recurrence contracts by at least a factor three, later ratios have modulus at most $1/6$, and the 21 retained terms together cost under $100/10^{40}$ in rounding. The first omitted term is at most $1/43!<10^{-40}$. Zero is exact. Since every $|j_l|\le1$, a product has error below $5/R$. The total error allowed in units of $DW R^2$ at each grid node is
\[
 R\left(2\sum_d|C_d|+5\sum_{l,i,j}(2l+1)|M_l(i,j)|\right).
\]
All further arithmetic is exact.

For the optional derivative data add the following terms to the derivative bound $H$, in actual length units:
\[
 |\gamma|+\sum_l(2l+1)
 \left((1+b_l)^2 v_l\,2^m+2(1+b_l)\sum_i|q_{li}|(1+r_i)^m\right).
\]
This is the termwise product rule using Section 2.1. At grid nodes use the unit-radius sine and cosine before the rotation update, and the recurrence for $z_l$ using the already rounded $j_l$. The phase values and ordinary Bessel values have errors below $2/R$, hence $d_l$ has error below $2(1+b_l)/R$. In the product error allowance, multiply a cross weight by $1+b_l$ and an extra diagonal weight by $(1+b_l)^2$ before applying the same $5/R$ rule. For the scalar cosine the code also allows $5/R$.


### 4.5 Tail and interpolation with the extra fields

The two checkers treat (3) and the wave terms without estimating them by a frequency grid. Here are the details. In this subsection radii are in true length units. Write $x=\cos t$, $p_l(t)=\cos(t-l\pi/2)$ and $\rho=\sqrt{2}/t$. Beyond the ordinary primary Bessel cutoff all the relevant $j_l(rt)$ are bounded by $\rho/r$ and $|d_l-p_l|\le b_l\rho$. The independent checker instead uses $\rho=(t^2-L(L+1)/r_{\min}^2)^{-1/2}$ with positive radicand. The same inequalities hold. In either case $1/t\le\rho$.

For a pair test write $y_l^*=A_{l,*}+A_{l,n+1}p_l$. Bound its magnitude by $h_l=|A_{l,*}|+|A_{l,n+1}|$ and $|y_l-y_l^*|$ by $e_l\rho$, with
\[
 e_l=b_l|A_{l,n+1}|+\sum_{j=0}^n |A_{lj}|/r_j,\qquad
 H_0=\sum_l(2l+1)h_l^2,\quad E_0=\sum_l(2l+1)e_l^2.
\]
Only $\sum_l(2l+1)(y_l^*)^2/(2c)$ remains in the limiting phase of (3). Its constant, linear, even-square and odd-square parts are subtracted exactly. For the residual term the following bound suffices:
\[
 \left(\frac{(\sum_l(2l+1)h_l)^2}{2c r_s}
             +\frac{2\sqrt{H_0 E_0}}{c}\right)\rho+\frac{E_0}{c}\rho^2 .
\]
Indeed the phase-only part of the second sum in (3) uses $|j_k(r_st)|\le\rho/r_s$ and the verified absolute coefficient sums. For all errors involving $y-y^*$ use the norm bound one for the orthogonal projection in (E) at each Fourier mode. The primary replay rounds $\sqrt{H_0E_0}$ up at integer scale, and uses $283/200>\sqrt2$. The independent replay uses $2\sqrt{H_0E_0}\le mH_0+E_0/m$ for a positive integer $m$ when $H_0>0$.

For a group of waves with the same denominator, put $u=a/100,\ v=b/100$. For $t\ge1000$ both $h(t)$ and $1+ux$ have reciprocals bounded by $q=(1-|u|-|v|/1000)^{-1}$. The difference of their reciprocals is bounded by $q^2 |v|/t$. Thus use the ordinary Bessel and derivative error bounds with the factor $q$, plus $q^2|v|/t$ times the sum of derivative diagonal weights with their degree factors. Subtract the phase
\[
 (E_h x^2+O_h(1-x^2))/(1+ux)
\]
for each denominator, with even and odd masses as in Section 4.2. The primary replay minimizes the resulting rational function on a uniform mesh of 512 subintervals of $[-1,1]$ and subtracts a second-derivative norm bound times the squared mesh width divided by eight. For each such fraction a second-derivative bound by the product rule is
\[
 \frac{2|E_h-O_h|}{1-|u|}
 +\frac{4|u||E_h-O_h|}{(1-|u|)^2}
 +\frac{2u^2\max(E_h,O_h)}{(1-|u|)^3}.
\]
Include $2|E-O|$ for the remaining quadratic. With no waves the direct quadratic minimum suffices. The independent replay bounds each summand separately with rational interval endpoints on 4,096 subintervals. Both then determine a sufficient integer cutoff by monotone rational comparisons.

For interpolation multiply the entire corrected $DW$ by all distinct positive denominators $h(t)$, one factor per distinct $(a,b)$. Write $m$ for their number. Each wave summand omits just its own factor. For a useful direct derivative and node-error bound expand into products of ordinary Bessel functions and cosines or sines, using Section 2.1 to expand $d_l$ and therefore charging $1+b_l$ in absolute coefficient mass for each such entry. The scalar term of each denominator has size one and the other terms contribute at most $|a|/100+|b|/100<1$. Every product has at most $m+3$ factors after expanding the linear terms. If a product has total frequency argument scale $s$ (sum of absolute radii, counting a phase as one), its $d$-th derivative has magnitude at most $s^d$ by the plane-wave formula and the product rule. Consequently the sum of coefficient magnitudes times $s^d$ suffices. The primary path uses the total absolute mass with $2^m$ as multiplier and the maximum scale $\max\{\max r_{\rm scalar},3\max r_i\}+m$ when there are pair terms, using two in place of three otherwise. The independent path groups separately by the argument scales and uses $\prod_h(1+|u_h|+|v_h|)$ for the multiplier. It uses $\sum_k g_{lmk}=1$ to sum the absolute values in (3).

At scale $R$ each ordinary factor has error at most $2/R$. Products of at most $m+3\le8$ such factors have error at most $3(m+3)/R$ by telescoping, so multiply that by the coefficient mass. The pair terms use a single final integer division per test before clearing wave denominators. Each error from that operation costs at most $2^m/R^2$ after multiplication, since even rounded denominator values stay below two. The actual wave product is computed entirely as integers with the common extra scale $(100R)^m$. The independent path uses $2^{56}$ instead of $R$, the factor four in place of three for the error budget and a separate multiplication order. In the independent path $m$ denotes the number of wave denominators, and the same product estimate holds for the actual files.

For a primary check involving waves use 32 equispaced nodes for each central grid interval. For exchange tests without waves use 40 and allow the scalar step doubling of Section 4.4. The primary spacing is the reciprocal of an integer $h$ large enough to keep the interpolation error below $10^{-8}D$ before fixed-point scaling. It is at least $\max(4,2\max d,2\max r_i)$ in the first case and $\max(2,\max d,2\max r_i)$ in the second, with $d$ here denoting a scalar distance. The second program uses 40 nodes for both cases and chooses its own grid. On a central unit interval between consecutive nodes the product of distances to each of the $d/2$ opposite pairs of nodes is largest at the midpoint. With grid spacing $1/h$ the interpolation debit is thus at most
\[
 \frac{\sup|(\text{cleared function})^{(d)}|}{d!(2h)^d}
       \prod_{j=1,3,\ldots,d-1} j^2 .
\]
The checks use evenness at the initial intervals. The primary path expands each Lagrange basis polynomial exactly in the Bernstein basis on the central interval, by multiplying the linear factors in homogeneous coordinates. It subtracts the interpolation debit and the node errors multiplied by the absolute row sums, then uses the same subdivision as before. The independent path uses the power basis and interval bisection of the audit. The arguments in the fixed-point estimates are unchanged except that an extended grid can have $h\le16$, so the smallest scalar argument may cost a factor of 16000 instead of 8000, still giving the same $2/R$ bound.

### 4.6 Reproduction

The Stage 1 primary data have $n=7,L=72,D=10^{11}$. The excess $D(W(0)-1)$ is 12,451,089. The limiting constant $K$ is 95,466,852. The checker uses 7,828 degree-seven polynomials. Its last endpoint is $54796/8=6849.5$ and the analytic tail applies from 6849.

The Stage 2 certificate has $n=18$, $L=134$, $J=16384$, $D=10^{12}$. Its origin excess is 10,479,265 at scale $D$ and $K=48,250,630,394$. The primary replay checks 16,526 matrices and 5,425 polynomial intervals through $t=103075/6$, with the analytic tail valid from 17179. The [independent derivation and audit](AUDIT.md) covers a second exact replay with a different grid, interpolation basis and trigonometry.


## 5. Separate two-point benchmark

[boolean_check.py](boolean_check.py) checks [witness.json](witness.json) by an independent simpler argument. For each configuration it checks $\sum_i v_i x_i+\sum_{j<i}w_{ij}x_ix_j\ge0$ on the entire Boolean cube. Put the configuration at a uniformly translated and randomly rotated location, evaluate the indicator and divide the expectation by $\delta$. This yields $\sum_i v_i+\sum_{j<i}w_{ij}f(d_{ij})\ge0$. Subtract their nonnegative weighted sum from $0.14702+\lambda f(1)$ and apply the same origin and positivity argument as in Section 3.

For this check only, use $q=10^{22}$. A scaled distance is floored by integer square root. At $t\le10^4$ the sinc argument after the second floor differs by at most $10001/q$, and sinc is 1-Lipschitz. For arguments between $10^{-6}$ and $10^5$, reduction using the checked floor of $q\pi$ shifts the sine by at most $40000/q$. The degree-37 sine series on $[-\pi,\pi]$ has remainder below $1/q$. Term rounding costs under $40/q$ in total since the first term is exact and the recurrence multiplier is below $1/2$ after the first step. Division costs at most $10^6$ in error amplification. These errors together are below $10^{-10}$. At zero use the exact limit.

On an interval of width $h$ the linear interpolation error is at most $h^2/8$ times the second derivative bound. For $j_0(rt)=\int_0^1\cos(rtu)\,du$, use $r^2/3$, or $2r/t$ for $t>0$ by integration by parts. The checker uses upper distance endpoints for these bounds and lower endpoints in the final $1/(rt)$ tail estimate.
