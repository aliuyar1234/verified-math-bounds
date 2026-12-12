# An upper bound from symmetric triples on the sphere

This proves the stronger one-class upper bound $d=2463/10000$ stated in [the sphere note](SPHERE_PROOF.md). The bound is deliberately above $1/6$, since the four patches in that note already have combined area greater than $1/5$. The role of the calculation is to test how much one gains by imposing the true permutation symmetry of harmonic triples. The [data](sphere_triples.json) and [verifier](bispectrum_check.py) use integers and rationals.

## 1. Conditional angular matrices

Suppose an independent measurable class has area at least the proposed upper bound $d$ in probability units. Take a Borel subset of area exactly $d$. This is possible by continuity of area cut off at variable height. Write $X$ for the indicator and $X_l$ for its degree-$l$ spherical harmonic projection. Use the spectral masses $a_l=\|X_l\|_2^2/d$ of the sphere note, so $a_0=d$, $\sum a_l=1$, and $\sum a_l P_l(1/2)=0$.

For a uniform pole $p$ take a uniform frame with north axis $p$. At height $x$ and longitude $\phi$ in this frame, the $m$-th longitude Fourier coefficient of $X_l$ has the form
\[
 U_{lm}(1-x^2)^{m/2}P_l^{(m)}(x),\qquad 0\le m\le l.
\]
Here the superscript means **ordinary differentiation**, with any phase sign included in the complex coefficient $U_{lm}$. Use $e^{\mathrm im\phi}$ for synthesis and normalized longitude measure. Negative orders are complex conjugates. This is the usual separated form of the spherical harmonics. In particular $U_{l0}=X_l(p)$. Put
\[
 N_{lm}=\frac{(l+m)!}{(l-m)!},\qquad h_{lm}=\lfloor\sqrt{N_{lm}}\rfloor .
\]
Then
\[
 d^{-1}\mathbb E\operatorname{Re}(U_{lm}\overline{U_{km}})
 =\mathbf 1_{l=k}\, a_l/N_{lm}.
\]
Indeed the rotation-averaged product of the two projections at prescribed directions equals $\mathbf 1_{l=k}\,d a_l P_l(y\cdot z)$ by orthogonality and the addition theorem. Taking longitude coefficients in both directions gives the formula, using the coefficient $1/N_{lm}$ of the complex order $m$ in the addition theorem. Equivalently use the cosine version with factor two at positive orders. See [DLMF 14.18.2](https://dlmf.nist.gov/14.18#E2) for the integer degree formula, with the negative-order relation. It suffices to compare coefficients at small positive colatitudes.

Fix $m\le L$. Use the coordinates $h_{lm}U_{lm}$ for $m\le l\le L$, and adjoin the order-$m$ coefficient of the **whole** function $X$ at height $1/2$, divided by $(3/4)^{m/2}$. Denote the last coordinate by a star. The real Gram matrix averaged over frames and divided by $d$ is $T_m$. Put $y_{lm}=P_l^{(m)}(1/2)$. Its entries are
\[
 (T_m)_{lk}=\mathbf1_{l=k} a_l h_{lm}^2/N_{lm},\quad
 (T_m)_{l*}=a_l h_{lm}y_{lm}/N_{lm},\quad
 (T_m)_{**}=\sum_{l\ge m} a_l y_{lm}^2/N_{lm}.
\]
The series identity holds even though the latitude has zero area at a fixed frame. For random frames each individual latitude point is uniform on the sphere. The integrated squared error of the Fourier coefficient is bounded by the integrated squared error of the field by Cauchy–Schwarz. This gives convergence in frame $L^2$ from finite harmonic sums.

Insert a factor $X(p)$ in the same Gram average to get $\widetilde Q_m$. The last row and column vanish since the entire unit-neighbor circle is empty at an occupied pole. Denote the remaining principal block by $Q_m$. We have
\[
 Q_m\succeq 0,\qquad T_m-\widetilde Q_m\succeq 0.
\]

## 2. A polynomial identity for triples

Use one real variable for **each unordered triple**
\[
 \tau_{lks}=d^{-1}\int X_l X_k X_s\,d\sigma.
\]
These are sometimes called bispectrum coefficients. The parity and triangle conditions $|l-k|\le s\le l+k$ and $l+k+s$ even are necessary for a nonzero value. Indeed a product of two spherical polynomials has degree at most the sum, and parity follows by the antipodal map. Applying the degree condition to the largest index gives the lower triangle inequality.

For $l\ge k$ compute rationals $g_{lksm}$ from
\[
 P_s(x)=\sum_{m=0}^k(2-\mathbf1_{m=0})g_{lksm}
     (1-x^2)^mP_l^{(m)}(x)P_k^{(m)}(x).                 \tag{1}
\]
The polynomials on the right, without $g$, have distinct orders of vanishing $0,\ldots,k$ at $x=1$, since $P_l^{(m)}(1)>0$ for $m\le l$. Hence coefficients are unique. Existence for each needed triple is **verified by polynomial equality**, including every coefficient past the first $k+1$. The expansion used is
\[
 2^l P_l(1+z)=\sum_{j=0}^l 2^{l-j}\binom lj\binom{l+j}j z^j,
\]
which follows by differentiating $(x^2-1)^l$ in Rodrigues' formula after translation.

Average $X(p)X_l(y)X_k(y)/d$ at height $x$ over frames and longitude. By latitude averaging applied to $X_l X_k$ the result is $\sum_s \tau_{lks}P_s(x)$. By multiplying longitude series and taking the constant term its coefficients in the basis on the right of (1) are exactly the conditional Gram entries before multiplying by $h_{lm}h_{km}$. Thus
\[
 (Q_m)_{lk}=h_{lm}h_{km}\sum_s g_{lksm}\tau_{lks}.
\]
This derivation uses a product at a common point, not an independence assumption about projected fields. It explains why permutations in different matrices refer to exactly the same variable.

If one index is zero the triple is $d a_l$ for the two equal remaining indices $l$. This includes the all-zero case. For any residual coefficient on a sorted triple $1\le i\le j\le s$ we use the elementary estimate
\[
 |\tau_{ijs}|\le(2s+1)d\,\frac{a_i+a_j}{2}.
\]
Indeed the projection kernel for $X_s$ is $(2s+1)P_s$ in probability units, giving $\|X_s\|_\infty\le(2s+1)d$. Apply Cauchy–Schwarz to the other two factors and then the arithmetic-geometric mean inequality. The two smaller indices are always at most $L$.

## 2a. Localizing to an empty equilateral triangle

Here and throughout use Haar probability on the **full** orthogonal group for the frame $g$, with $p=g e_3$. In particular reflections in meridional planes are included. Write a vector in physical coordinates as $(x,\sqrt{2}b,z)$ and put $s=\mathrm i\sqrt{2}$. The transformation
\[
 R(x,b,z)=\tfrac12(-x+2b-z,\,-x+z,\,x+2b+z)
\]
preserves $x^2+2b^2+z^2$ and has cube the identity. The three points $e_3,R e_3,R^2 e_3$ have pairwise dot product $1/2$. Consequently
\[
 1-X(g e_3)-X(gR e_3)-X(gR^2 e_3)\ \ge\ 0 . \tag{2}
\]
This holds frame by frame. It is the indicator that the whole triangle is empty.

Define real columns $u_l(g)$ with entries, in order, $U_{l0}$, then the $l$ real parts of $U_{lm}$ for $m>0$, then the $l$ values $-\sqrt2\,\operatorname{Im} U_{lm}$. Write $u$ for the concatenation through $L$. In the expansion of $X_l(g(x,\sqrt2 b,z))$, the basis polynomials for these entries are
\[
 P_l(z),\quad P_l^{(m)}(z)\big[(x+s b)^m+(x-s b)^m\big],\quad
 P_l^{(m)}(z)\big[(x+s b)^m-(x-s b)^m\big]/s.
\]
Use these on the sphere and extend homogeneously by inserting one factor $x^2+2b^2+z^2$ per two missing degrees. These are homogeneous harmonic polynomials, by the separated form of the degree-$l$ harmonics. In particular there is a rational block matrix $H$ such that $u(gR)=Hu(g)$, obtained by substituting $R$ in these basis polynomials.

For both Gram averages in Section 1, distinct absolute orders have zero covariance by averaging longitude rotations. At equal positive order the mixed real-imaginary moment vanishes by reflection and the two unscaled variances or cross-degree products are equal by rotation. Thus, for matching slots of type $t$ at order $m$, the unconditional average of their product divided by $d$ is
$\eta_t \mathbf1_{l=k} a_l/N_{lm}$. The corresponding average with $X(g e_3)$ inserted is $\eta_t\sum_j g_{lkjm}\tau_{lkj}$. Here $\eta_t=1/2$ for the positive-order real parts and $\eta_t=1$ for both the scaled imaginary parts and the order zero entry. The $h_{lm}$ factors are **absent** in these slots.

The optional triangle data consist of a positive integer scale $A$ and integer rows $w$ of width $(L+1)^2$. Subtract from the dual expression in Section 3, for each such row,
\[
 \frac D{A^2d}\mathbb E\Big[\big(1-\sum_{j=0}^2 X(gR^j e_3)\big)(w u(g))^2\Big]\ \ge\ 0. \tag{3}
\]
The term from 1 gives the ordinary diagonal debit using $w$ itself. Reindexing the other three terms by Haar invariance gives a **negative** debit on each matching conditional product, using the three rows $wH^j$ since the inverses run over the same cyclic group. Explicitly, before the final overall subtraction, decrease the coefficient on $\sum_j g_{lkjm}\tau_{lkj}$ for each ordered pair $(l,k)$ by
\[
 \frac D{A^2}\sum_{w}\sum_{a=0}^2\sum_{t\text{ at }m}
       \eta_t (wH^a)_{l,t}(wH^a)_{k,t}.
\]
Thus a pair with $l\ne k$ is counted twice when assembled on a single triangle of the matrix. The moment merging and all residual charges follow these adjustments.

The two scripts recover the exact action in different ways.

* The first uses the value and first $b$ derivative at $(x,0,1)$. Homogeneity extends these to the plane $b=0$, and the Laplace equation $\partial_b^2=-2(\partial_x^2+\partial_z^2)$ determines all higher derivatives there. In the value array the least powers of $x$ for the order zero and cosine columns are $0,\ldots,l$. In the derivative array the sine columns have least powers $0,\ldots,l-1$ with leading factors $2mP_l^{(m)}(1)$. The resulting triangular system is invertible. Multiplication by $2^l$ clears the Legendre denominators and another $2^l$ clears the halves in $R$. The script also checks that three applications restore every test row.
* The replay substitutes $x=2(t^2-1),\ b=-s(t^2+1),\ z=4t$ with $s^2=-2$. The quadratic form becomes zero, so only the leading power in each differentiated Legendre polynomial survives. Now $x+s b=4t^2$ and $x-s b=-4$. Put $c_m=\binom{2l}l\,l!/(l-m)!$. After scaling the degree-$l$ basis by $2^l$, the three forms above restrict to $c_0 4^l t^l$, $c_m 4^l(t^{l+m}+(-1)^m t^{l-m})$, and $c_m 4^l(t^{l+m}-(-1)^m t^{l-m})/s$. These are independent. In particular if the coefficient of $t^{l+m}$ for $m>0$ is $v+s w'$ with $v,w'$ rational, divide $v$ and $-2w'$ by $4^l c_m$ to get the two coefficients in that order. The replay makes this substitution after $R$ and $R^{-1}$ separately and checks the corresponding low powers. The transposed matrices act on test rows.

## 2b. Nonnegative products of two different averages

A positive semidefinite matrix controls squares. We also know that certain **mixed products** are nonnegative. Let $c_0,\ldots,c_n$ be the nonzero integer vector in the localized tests, with $2n\le L$. Use the polynomial
\[
 K(t)=\frac{(\sum_{j=0}^n c_jP_j(t))^2}
                 {\int_{-1}^1(\sum_{j=0}^n c_jP_j(v))^2\,dv/2},
 \qquad \rho_l=\int_{-1}^1 K(t)P_l(t)\,dt/2 .
\]
The denominator is positive by linear independence. Define
\[
 Y(v)=\int_{S^2} K(v\cdot u)X(u)\,d\sigma(u)
      =\sum_{l=0}^L \rho_l X_l(v).
\]
The last formula is the addition theorem, since the Legendre expansion of $K$ has coefficients $(2l+1)\rho_l$. In particular $0\le Y\le1$.

For unit directions $p,v,w$ and a fresh random frame $g$, set $x=p\cdot v$, $y=p\cdot w$, $z=v\cdot w$. Each row stores a positive multiplier, the type 1 or 2, and the numerators of $x,y,z$ over a common positive integer $M$. The verifier checks the three order-two principal minors and
\[
 \Delta=(1-x^2)(1-y^2)-(z-xy)^2\ge0
\]
of their Gram matrix. These suffice for existence in three dimensions. The two tests to subtract, with their multipliers in the stored scale, are
\[
 \frac1d\mathbb E\big[X(gp)Y(gv)Y(gw)\big]\ge0,\qquad
 \frac1d\mathbb E\big[(1-X(gp))Y(gv)Y(gw)\big]\ge0.       \tag{4}
\]
The sum of their left sides is $\sum_l \rho_l^2 P_l(z)a_l$.

For the first test let $v_m=\operatorname{Re}(z-xy+\mathrm i\sqrt\Delta)^m$. This equals the cosine of $m$ times the longitude difference multiplied by the product of the two transverse radii to power $m$. Use $v_0=1$, including a zero radius. The Fourier expansion of Section 1 about pole $gp$, reflection invariance and (1) give the first left side in (4) as
\[
 \sum_{l,k=0}^L \rho_l\rho_k
   \sum_{m=0}^{\min(l,k)}(2-\mathbf1_{m=0})v_m
       P_l^{(m)}(x)P_k^{(m)}(y)\sum_s g_{lksm}\tau_{lks}.
\]
This holds at degenerate directions by continuity of the finite sums. The code symmetrizes in $x,y$ before combining the two occurrences at unequal degrees. A type 2 row uses the unconditional term less this expression. The signs in (4) are justified solely by the nonnegative kernel and Boolean values of $X$.

The main calculation expands the unnormalized square at 1 and solves for its Legendre coefficients by the highest remaining degree. It uses $2^l M^{l-m}P_l^{(m)}(x)$ as integers and $M^{2m}v_m$ by the second-order real-part recurrence with coefficients $2M^2(z-xy)$ and $-M^4(1-x^2)(1-y^2)$. The replay integrates monomials of the unshifted square, differentiates the three-term recurrence for the derivatives, and uses the binomial theorem for the real parts.



## 3. Exact dual sign

The file gives a scale $D$, signed multiplier $\lambda$, nonnegative weights on the Boolean inequalities of the sphere note, and real symmetric integer matrices $B_m,V_m$. Every Boolean mask is tested and each point is checked on the sphere. Positive definiteness of all matrices is checked by fraction-free elimination, testing all leading minors.

Start with $Dd+\lambda\sum_l P_l(1/2)a_l$, which equals $Dd$. Subtract the weighted Boolean inequalities averaged and divided by $d$, the triangle tests (3), the mixed tests (4), and
\[
 \sum_m \Big(\langle B_m,Q_m\rangle+
             \langle V_m,T_m-\widetilde Q_m\rangle\Big)
\]
where the matrix pairing sums all entries including both copies of off-diagonals. This can only decrease the expression. Merge all permutations of the triples first. Substitute the exact constant triples and use the preceding absolute estimate as a debit for each nonconstant residual. Spread each scalar constant over $\sum a_l=1$. Finally subtract $Da_0$. The result after all debits is at most $Dd-Da_0=0$.

The verifier proves instead that all the resulting coefficients of $a_l$ are **strictly positive**. This contradicts unit total mass. More explicitly the stored scalar $K$ used by the verifier is $Dd$ minus the weighted Boolean constants $\sum r_i+b/d$ and the adjustment for dot product one. The other scalar contributions are signed weights on $P_l(x)$ from those cuts and the one forbidden latitude. The star diagonal contributes $-V_m(*,*) y_{lm}^2/N_{lm}$ for every $l\ge m$. The array of low-degree debits includes everything else from the Gram matrices, triangle tests, mixed tests and triple residuals. Strict positivity excludes any set of area at least $d$ and hence gives the supremum bound $m_1(S^2)\le d$.

## 4. Infinite-degree checks

For plain $P_l(x)$ the verifier uses the energy
\[
 \|(u,v)\|_x^2=(u^2+v^2-2xuv)/(1-x^2)
 =v^2+(u-xv)^2/(1-x^2).
\]
The step $(u,v)\mapsto(v,xv+c(xv-u))$ is nonexpanding when $|c|\le1$. Both coordinates are dominated by this norm. For Legendre polynomials $c=l/(l+1)$, so an error in the new coordinate of at most one unit costs at most $1/\sqrt{1-x^2}$ in norm. At $x=-1$ exact parity is used. The scalar path floors from the first nonconstant value on and debits at most $l$ such errors at degree $l$. The energy of the last pair plus the accumulated error bounds all remaining values. Each integer square root used for an upper bound is increased by one.

For $x=1/2$ normalize
\[
 b_l=2^m m!\,y_{lm}/N_{lm}.
\]
Then $b_m=1$ and
\[
 (l+m+1)b_{l+1}=(2l+1)b_l/2-(l-m)b_{l-1}.
\]
This is the differentiated Legendre recurrence, equivalently the associated Legendre recurrence, with $c=(l-m)/(l+m+1)$. The arbitrary starting $b_{m-1}$ does not affect the first step. At integer scale $S$ the rounded recurrence therefore has error at most $2(l-m)$ units since $1/\sqrt{1-1/4}<2$. Squaring the upper bound on the absolute value and multiplying by $N_{lm}/(2^m m!)^2$ bounds $y_{lm}^2/N_{lm}$. The final debit uses a ceiling at the common scale $10^{28}$.

For the tail let $x=1/2$, $z=\sqrt{1-x^2}$ and let $I_{lm}$ be the Fourier coefficient at order $m$ of $(x+\mathrm i z\cos t)^l$. Then
\[
 I_{lm}=\mathrm i^m z^m\frac{l!}{(l+m)!}\,y_{lm}.
\]
For a verification, put $A=x+\mathrm i z\cos t$. We have $(A')^2=2xA-A^2-1$ and $A''=x-A$. Taking two derivatives of $A^l$ and integrating by parts in its Fourier coefficient gives
\[
 (l^2-m^2)I_{lm}=l(2l-1)x I_{l-1,m}-l(l-1)I_{l-2,m}.
\]
At $l=m$ we have $I_{mm}=(\mathrm i z/2)^m$, and the claimed formula obeys this recurrence. The terms of negative index, when needed with zero coefficient, can be set to zero.

For $l>0$, using $\sin t\ge 2t/\pi$ on $[0,\pi/2]$ gives
\[
 |I_{lm}|\le\frac{2}{\pi}\int_0^{\pi/2}\exp(-3l\sin^2 t/8)\,dt
 \le\sqrt{\frac{2\pi}{3l}} .
\]
The second inequality extends a Gaussian integral to infinity. Hence for $l\ge n=N+1$,
\[
 \frac{y_{lm}^2}{N_{lm}}
 \le \frac{8}{3n}\left(\frac43\right)^m
       \frac{(n+m)!(n-m)!}{n!^2}.
\]
Here $\pi<4$ and the factorial quotient decreases with the degree, since the ratio at consecutive degrees is $1-m^2/(l+1)^2$. Subtracting these bounds times the nonnegative star diagonals, and the absolute tails of the scalar terms, leaves a strict positive margin in $K$. This completes the proof for all degrees, including degrees never used by the numerical search.

## 5. Separate replay

The [independent spherical verifier](bispectrum_replay.py) imports no code from the project. It eliminates positive matrices from the last pivot by rational Schur complements, enumerates Boolean assignments by Cartesian products, and assembles the reduced coefficients again. For (1) it generates candidate angular coefficients by a different three-term recursion. The correctness of this recursion is immaterial because the program evaluates (1) at $2L+1$ distinct integers and both sides have degree at most $2L$. It computes the polynomials from the unshifted monomial formula
\[
 2^l P_l(x)=\sum_{j=0}^{\lfloor l/2\rfloor}
   (-1)^j\binom lj\binom{2l-2j}l x^{l-2j}.
\]

Plain terms use nearest rounding with the following forward-error proof. A unit perturbation of $P_j$ for $j>0$, propagated by the Legendre recurrence, has generating function
\[
 j G(z)\int_0^z t^{j-1}G(t)\,dt,\qquad
 G(t)=(1-2xt+t^2)^{-1/2}.
\]
Indeed multiplication of the recurrence by successive powers of $z$ gives the differential operator $(1-2xz+z^2)\partial_z-(x-z)$ with right side $jz^{j-1}$. Each coefficient of $G$ is bounded by one in absolute value. Thus the response at $l\ge j$ is at most $l-j+1$, giving total error at most $l(l+1)/2$ units at scale $2^{112}$ even with a full unit charged per step. The final plain pair is bounded in the energy of Section 4 with these errors included.

At $x=1/2$ the verifier computes $4^l P_l(x)$ by integer recurrence with exact division. After rescaling and discarding less than one unit per value, compute $3^m P_l^{(m)}(x)$ by differentiation of the Legendre equation. The first derivative uses $3P'_l=2l(2P_{l-1}-P_l)$ there. With $z_m=3^m P_l^{(m)}(x)$ the recursion is
\[
 z_{m+2}=4(m+1)z_{m+1}-12(l+m+1)(l-m)z_m .
\]
The two initial error radii are 1 and $6l$. Use the sum of absolute contributions thereafter.

Here the infinite associated tail is also different. Write $w_l=\sqrt{(2l+1)/N_{lm}}\,y_{lm}$ and $\alpha_l^2=(l^2-m^2)/(4l^2-1)$ for $l>m$. Then $xw_l=\alpha_{l+1}w_{l+1}+\alpha_l w_{l-1}$. Let
\[
 E_l=w_l^2+w_{l-1}^2-\frac{x}{\alpha_l}w_l w_{l-1},\qquad
 q_l=\alpha_l^2/\alpha_{l+1}^2 .
\]
Substitution yields $E_{l+1}=q_l E_l+(1-q_l)w_l^2$. At $l\ge N\ge2m+2$ one has $\alpha_l^2\ge1/8$ and $w_l^2\le2E_l$ by completing the square. For $m\ge1$, $\alpha_l^2$ increases to $1/4$, so $E_{l+1}\le(2-q_l)E_l\le E_l/q_l$. The products of these factors $1/q_l$ telescope and are at most two. For $m=0$ the coefficients decrease to $1/4$ from at most $1/3$, so $E_{l+1}\le q_l E_l$ and the products are again at most two. Since $E_N\le2(w_N^2+w_{N-1}^2)$, for $j>N$ this gives
\[
 y_{jm}^2/N_{jm}\le\frac{8(w_N^2+w_{N-1}^2)}{2N+3}.
\]
The replay uses these upper bounds with positive star weights. It checks strict positivity of the finite and infinite parts separately.
