# Round 1 · The complex Grothendieck constant

**Theorem.** For arbitrary finite complex matrices and arbitrary vector dimensions,
\[
  \frac{4000}{2857}<K_G^{\mathbb C}<\frac{702343317}{500000000}
  =1.404686634.
\]
The lower endpoint is Heilman–Jones–Malavolta's Theorem 7.1. The upper endpoint is the result of this round. It improves their stated upper bound by **0.000211920746**. Measured from Haagerup's 1987 upper bound, the total improvement is about **21.0 times** the improvement in their paper. The distance from the upper endpoint to Haagerup's proposed value shrinks by a factor of **2.91**. This leaves both the thousandths digit and the conjecture open. [Heilman–Jones–Malavolta, 2026](https://arxiv.org/abs/2609.25462) · [Haagerup, 1987](https://doi.org/10.1007/BF02790792)

The construction uses two independent complex Gaussian coordinates. The first tracks the original inner product. The second can track its cubic or a mixture of higher powers. On each side we take the phase of a linear combination of the two coordinates and turn that phase by an angle depending on both coordinates. This gives another way to cancel the unwanted powers while retaining a larger linear term.

Run `python3 -B verify_r1.py` from this folder. The standard-library program includes all witness data. Its exact integer and rational calculations certify the upper bound. A separately labeled simulation tests every rounding pair. The two numerical searches use NumPy and SciPy. Run `python3 -B search_upper_r1.py` to repeat the upper-bound search from the eight seed rows embedded in that file. The game search is reproducible with `OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python3 -B search_r1.py`.

## 1. Why one kernel controls every matrix size

Use the inner product linear in its first argument. For a finite matrix \(M\), normalize its supremum over scalar unit phases to one. The same supremum over scalars in the closed unit disk is one by convexity. Call \(K(z)\) a valid kernel if, for every two lists of unit vectors, bounded scalar random variables \(F_i,G_j\) with modulus at most one simultaneously satisfy
\[
  \mathbb E F_i\overline{G_j}=K(\langle u_i,v_j\rangle).
\]
Then the matrix objective formed with these kernel entries has absolute value at most one. Convex mixtures preserve validity.

Suppose a valid kernel has an absolutely summable expansion
\[
 K(z)=\sum_{j\ge0}c_j z|z|^{2j},\qquad c_0>0.
\]
Each \(z|z|^{2j}\) is the inner product of the unit vectors obtained by mapping \(u\) to \(u^{\otimes(j+1)}\otimes\bar u^{\otimes j}\). Its matrix objective is therefore bounded by \(K_G^{\mathbb C}\). Isolating the linear term in the kernel objective, taking absolute values, then taking the supremum over matrices and vectors gives
\[
  (c_0-\textstyle\sum_{j\ge1}|c_j|)K_G^{\mathbb C}\le1.
\]
Grothendieck's inequality gives finiteness of the constant. Padding vectors in mutually orthogonal directions gives the same conclusion for norms at most one. It remains to construct one valid kernel and bound the displayed coefficient difference from below.

## 2. The rounding maps and their simultaneous realization

Let \(Q(s)=\sum_j q_j s^j\) with \(q_j\ge0\), \(\sum q_j\le1\). For a real correlation \(t\) write \(x=t\), \(y=tQ(t^2)\). Use standard proper complex Gaussian pairs \((X_1,Y_1)\), \((X_2,Y_2)\) of variances one and correlations \(x,y\), independently across coordinates. A standard proper complex Gaussian has density \(\pi^{-1}e^{-|z|^2}\). For a complex inner product \(z\), the two correlations become \(z,zQ(|z|^2)\).

This prescription works simultaneously for the whole matrix. Use an isonormal complex Gaussian projection on the input vector for the first coordinate and an independent projection on the direct sum of the tensor vectors from section 1, weighted by \(\sqrt{q_j}\), for the second. Complete its norm to one using mutually orthogonal padding for left and right vectors. A common rotation of both left Gaussian coordinates rotates the output by that same phase. Thus the real-correlation formula below determines the full physical kernel.

For a real rational parameter \(a\), set \(A(a)=((1-a^2)/(1+a^2),2a/(1+a^2))\). Set \(J(U)=2\operatorname{Im}(\overline{U_1}U_2)\), and define
\[
 B_e(v)=\frac{1+i e\sin v-e^2\sin^2(v)/2}{\sqrt{1+e^4/4}}.
\]
For real \(s\), \(|1+i s-s^2/2|^2=1+s^4/4\), hence \(|B_e(v)|\le1\). For a row \((a,b,k,l,\omega,e,Q)\), use
\[
 F(X)=\operatorname{phase}(A(a)\cdot X)e^{ikJ(X)}B_e(\omega J(X)),\qquad
 G(Y)=\operatorname{phase}(A(b)\cdot Y)e^{-ilJ(Y)}B_{-e}(\omega J(Y)).
\]
The phase at zero can be assigned arbitrarily. Each row gives bounded outputs and hence a valid kernel. If unit-modulus outputs are desired, round each disk value independently to one of two opposite phases with that conditional mean.

The finite Fourier coefficients of the numerator of \(B_e\), in order from frequency \(-2\) through \(2\), are
\[
 (e^2/8,\;-e/2,\;1-e^2/4,\;e/2,\;e^2/8).
\]
Consequently the kernel of a row is an explicit real linear combination of the unmodulated cross kernels obtained by replacing \(k,l\) with \(k+i\omega,l+j\omega\), where here \(i,j\) are integer frequency indices. The weights are the products of the corresponding Fourier coefficients divided by \(1+e^4/4\). Validity follows from the bounded maps above even when some Fourier products are negative.

## 3. Closed formula for an unmodulated cross kernel

Write \((a_0,a_1)=A(a)\), \((b_0,b_1)=A(b)\). Define
\[
\begin{aligned}
 D&=1+k^2+l^2+2klxy+k^2l^2(1-x^2)(1-y^2),\\
 A&=1+l^2[a_0^2(1-x^2)+a_1^2(1-y^2)],\\
 B&=1+k^2[b_0^2(1-x^2)+b_1^2(1-y^2)],\\
 U&=a_0b_0[x-kly(1-x^2)]+a_1b_1[y-klx(1-y^2)],\\
 V&=a_0b_1(ky+lx)-a_1b_0(kx+ly),\qquad N_\pm=U\pm V .
\end{aligned}
\]
Then, in particular in a neighborhood of the origin,
\[
 K_{k,l}(t)=\frac{N_+}{D}\int_0^{\pi/2}
 \frac{\cos^2\theta}{\sqrt{AB-N_+N_-\sin^2\theta}}\,d\theta. \tag{1}
\]
The square root is positive at the origin. When \(k=l=0\), this reduces to ordinary complex Gaussian phase rounding at correlation \(a_0b_0x+a_1b_1y\).

Here is a derivation including the order of the two cross covariances. Order the four Gaussian variables as \((X_1,Y_1,X_2,Y_2)\). The covariance is \(\Sigma=\operatorname{diag}(S_x,S_y)\) with \(S_x=\left(\begin{smallmatrix}1&x\\x&1\end{smallmatrix}\right)\), and likewise for \(S_y\). The phase tilt is \(\exp(Z^*HZ)\), where the off-diagonal blocks of \(H\) are \(L,-L\) with \(L=\operatorname{diag}(k,l)\). Gaussian integration gives mass \(1/\det(I-\Sigma H)=1/D\) and normalized covariance \(T=(I-\Sigma H)^{-1}\Sigma\). These identities follow by integrating the complex Gaussian density with its quadratic form changed and differentiating the determinant. They extend from Hermitian perturbations near zero to the skew-Hermitian tilt by analytic continuation, or by diagonalizing the Hermitian matrix \(-i\Sigma^{1/2}H\Sigma^{1/2}\). The Hermitian part of the tilted precision stays positive.

Block inversion gives
\[
 D T_{11}=S_x+(1-x^2)\operatorname{adj}(L S_y L),\qquad
 D T_{22}=S_y+(1-y^2)\operatorname{adj}(L S_x L),\quad
 T_{12}=T_{11}L S_y,\quad T_{21}=-T_{12}^{\mathsf T}.
\]
In particular the off-diagonal entries of \(D T_{12}\) are \(ky+lx,kx+ly\), respectively. Restricting to \(Z_L=A(a)\cdot X,Z_R=A(b)\cdot Y\) gives diagonal entries \(\alpha=A/D,\beta=B/D\) and ordered cross entries \(\xi=N_+/D,\eta=N_-/D\).

Use \(|z|^{-1}=\pi^{-1/2}\int_0^\infty s^{-1/2}e^{-s|z|^2}\,ds\). Absolute integrability after multiplication by \(|Z_L Z_R|\) follows since the tilt has modulus one. Adding the two real damping terms to the Gaussian precision gives
\[
 \mathbb E\,[Z_L\overline{Z_R}\,e^{Z^*HZ-s|Z_L|^2-u|Z_R|^2}]
 =\frac{\xi}{D[1+s\alpha+u\beta+su(\alpha\beta-\xi\eta)]^2}.
\]
This follows from the two-by-two determinant and inverse. Scale the integration variables by \(\alpha,\beta\), and put \(v=\xi\eta/(\alpha\beta)\). Integrating the second variable uses \(\int_0^\infty w^{-1/2}(a+bw)^{-2}dw=\pi/(2a^{3/2}\sqrt b)\). Substituting \(s'=\tan^2\theta\) for the remaining scaled variable gives (1). The calculation near zero suffices to determine every Taylor coefficient.

## 4. Infinite series and all numerical errors

With \(s=t^2\), write \(P=AB\), \(H=N_+N_-\), \(n=N_+/t\). These and \(D\) are rational polynomials in \(s\) and \(H(0)=0\). Expanding the integral at the origin gives
\[
 K_{k,l}(t)/t=\frac{n}{D\sqrt{P}}\sum_{j\ge0}h_j (H/P)^j,
 \qquad h_0=\pi/4,\quad h_j=h_{j-1}\frac{(2j-1)^2}{4j(j+1)}.
\]
The recurrence follows by expanding the inverse square root and integrating \(\sin^{2j}\theta\cos^2\theta\) by parts. Interchanging \(k,l\) leaves the formula unchanged when \(b=-a\) and the phase vectors are mirror images. This follows directly by substituting \(b_0=a_0,b_1=-a_1\) into \(V\).

The verifier uses the following three enclosures.

1. **Finite coefficients.** All input parameters are exact rationals. A coefficient vector has an integer center on the grid \(10^{-58}\mathbb Z\) and a radius for the sum of its absolute coefficient errors. For two centers of norms \(a,b\) and radii \(r,s\), the product error before integer rounding is at most \(as+br+rs\). Truncation decreases this norm. Floor-rounding each retained coefficient costs at most one grid unit per entry. Machin's formula and alternating arctangent remainders enclose \(\pi\); integer square roots and the identity \(2pV'=d p'V\) enclose the series for \(V=p^{d/2}\) for \(d=-1,-2\). In each recurrence the program rounds the lower endpoint down and the upper endpoint up. Terms starting beyond the chosen truncation order have identically zero retained coefficients. The integer packing in multiplication reserves more bits per digit than the largest possible signed convolution coefficient, with a half-digit bias to decode its sign.
2. **Analytic tails.** On \(|t|=R>1\), the program tries rational radii on which it proves \(|D|\ge d>1/4\), \(\Re P>1/100\), and \(\Re(P-H)>1/100\). The last two inequalities imply the same positive real-part bound for \(P-H\sin^2\theta\) for every integration angle. The minimum principle extends both into the disk, and the bound on \(D\) follows from its constant term less the sum of the absolute remaining terms. Thus (1) is analytic there, with modulus at most \(M=10\sum_j|n_j|R^{2j+1}/d\), using \(\pi/4<1\). The odd coefficient tail from index \(L\) is at most \(MR^{-2L-1}/(1-R^{-2})\). For a real polynomial \(p(t^2)\), its real part on the circle is \(\sum_jp_jR^{2j}T_j(u)\), \(-1\le u\le1\). The verifier evaluates the Chebyshev recurrence at exact rational nodes spaced \(1/256\) and subtracts the maximum derivative bound \(\sum_j j^2|p_j|R^{2j}\) times \(1/512\). Thus the circle, the disk and the integration angles are fully covered.
3. **Gaussian tails.** For unit-modulus maps \(F,G\), expand in the normalized complex Hermite basis in the two coordinates. For a real Gaussian correlation \(r\), degree \(d\) contributes the factor \(r^d\). This identity follows by matching coefficients of the Wick generating functions \(\exp(uz+v\bar z-uv)\) on the two Gaussian copies. Independent coordinates multiply these factors. A component of coordinate degrees \(d_1,d_2\) contributes \(t^{d_1+d_2}Q(t^2)^{d_2}\), with nonnegative coefficient multipliers because the coefficients of \(Q\) are nonnegative. Charge one forces odd total degree. Each output coefficient across any list of maps is consequently a Gram matrix. At \(t=1\) the sum of the self coefficients is at most one by Gaussian Cauchy–Schwarz. If \(A_L,B_L\) are lower bounds on the retained self-coefficient sums, then the absolute cross tail is at most \(\sqrt{(1-A_L)(1-B_L)}\), by coefficientwise and then ordinary Cauchy–Schwarz. In particular every whole unmodulated kernel has absolute coefficient sum at most one. This argument also allows \(Q(1)<1\). Singular endpoint correlations follow by absolute convergence or Gaussian continuity.

The program uses the smaller available tail estimate and always has the Gaussian bound of one. Small signed Fourier components can therefore be omitted at a cost of their whole absolute weight. Each retained prefix may have a different length. After padding the centers by zeros, the program sums them with their signed weights and charges each arithmetic error and tail with its absolute weight. Subtracting their total once is sufficient because the functional \(c_0-\sum_{j>0}|c_j|\) is 1-Lipschitz in the sum of absolute coefficient differences.

## 5. Exact witness and certificate result

Use \(b=-a\), \(l=k\) for every row. Each integer weight is divided by **1000000000000001**. The polynomial is \(Q(s)=s\) except in rows 2, 3 and 12. All decimals in this table and the exceptional polynomials are exact.

| Row | Integer weight | \(a\) | \(k\) | \(\omega\) | \(e\) |
|---:|---:|---:|---:|---:|---:|
| 1 | 337956812202 | .59879096221 | −.00190471566 | 0 | 0 |
| 2 | 427717998129 | .77847702966 | −.00017151325 | 0 | 0 |
| 3 | 154953055134 | −.00000045297 | .00000042226 | 0 | 0 |
| 4 | 630931235074037 | .1572779132 | −.0028 | 1.3 | .005 |
| 5 | 99603039521735 | .1572779132 | −.0028 | 2.4 | −.005 |
| 6 | 67467942302 | .6882626803 | −.010170802 | .4 | .035 |
| 7 | 18337497009 | .920249741 | .0311479159 | .4 | −.12 |
| 8 | 1141885304945 | .4662619381 | .0078309271 | .4 | −.02 |
| 9 | 192217426446566 | .1536761457 | −.0028328991 | .8 | .005 |
| 10 | 53638087291916 | .1536761457 | −.0028328991 | 1.3 | .005 |
| 11 | 15620864181126 | .1568491199 | −.0040021147 | .8 | .005 |
| 12 | 5841028874900 | .1539965465 | −.0272316504 | .4 | .06 |

Row 2 uses \(Q(s)=.908771949844s+.091228050155s^3\). Row 12 uses \(s^3\). In row 3 the coefficients of degrees zero through eight are
\[
(.010202278129,.05247858985,.007012323431,.616063287129,.04654765758,
 .184011636183,.000000060279,.000000060279,.083684107137).
\]

The resulting linear coefficient center is about \(0.711924228666168\). The absolute nonlinear prefix is about \(0.000018750044165\), the combined arithmetic and tail allowance is about \(0.000002837081177\), and the whole-component allowance is about \(0.000000088882683\). The program compares the exact rational result directly. Writing its reciprocal enclosure as \(K_G^{\mathbb C}\le U\), it obtains

```text
U = 61541876646360194108328223418679862321517058547295869940000000000000000000000000000000000000000000000000000000000
  / 43811819079916358777652332322736015482833991968005001637862938963952982462289483751536655662694043422395663133249
  < 1.404686634
```

An additional unpruned calculation encloses each of the first 12 coefficients of every row. All 144 individual signs are resolved. The signs of the mixture, starting at its linear term, are `+--------+-+`. The high-degree estimates use absolute values, so changes of sign beyond this prefix are covered.

Together with section 1 this proves the claimed all-dimensional upper bound. The verifier also independently encloses Haagerup's proposed reciprocal in \((1.40457593466374,1.40457593466375)\). For this check, expand \((1+\sin^2\theta)^{-1/2}=2^{-1/2}(1-\cos^2\theta/2)^{-1/2}\) in the defining integral. Its coefficients are positive and, after 70 terms, the discarded normalized series is at most \(2^{1-70}\).

## 6. Lower games and the numerical estimate

For the published two-term game the plain phase \(f=g=z/|z|\) already scores \(h_0-(37/50)h_1=363\pi/1600\). This is an exact obstruction. Even a sharp norm certificate for that fixed operator could give a lower bound of at most \(1600/(363\pi)\), about **1.403018782**.

The table gives the best numerical scores found for fixed coefficient lists \((1,-.74,-.30,\ldots,-.30)\), truncated to the indicated number of terms. Each search alternated the two phases. For \(n>1\) one family depends on \(\arg z_1, |z_1|,\sum_{j=2}^n|z_j|^2\). Its degree blocks use the full products of the two associated Laguerre bases within this symmetry. Another family has unrestricted input phases in its first two coordinates, a quadratic phase twist, and optional quadratic phases on the remaining coordinates. These are attained-score estimates for restricted adversaries. A larger response may exist outside the search.

| Terms | \(n=1\) | \(n=2\) | \(n=3\) | \(n=5\) | \(n=10\) |
|---:|---:|---:|---:|---:|---:|
| 2 | .71274883 | .71274883 | .71274883 | .71274883 | .71274883 |
| 3 | .70170435 | .70174120 | .70176397 | .70178892 | .70181253 |
| 4 | .69595174 | .69743488 | .69798285 | .69834272 | .69857504 |
| 5 | .69368550 | .69737477 | .69803238 | .69847738 | .69878043 |

A second search alternated a finite-pool linear program for the Hermite coefficients with searches for better responses. The pool included the actual rounding rows, graded linear and twisted Gaussian responses, and the ordinary finite-dimensional families above. For degree \((m+1,m)\), the graded Gaussian coordinate can also be interpreted as a limit of normalized sums of independent products of \(m+1\) ordinary complex Gaussians and \(m\) conjugates. The joint central limit theorem produces cross correlation \(z|z|^{2m}\). This explains why restricting Gaussian responses to a few ordinary dimensions can miss important competitors.

| Free game, counting the fixed first term | Reciprocal of finite-pool optimized score |
|---:|---:|
| 2 terms | 1.402648 |
| 3 terms | 1.403671 |
| 4 terms | 1.404497 |
| 5 terms | 1.404567 |
| 8 terms | 1.404619 |

The numerical estimate suggested by the larger restricted games is **about 1.4046**. The five- and eight-term estimates lie on opposite sides of the conjectured value. Changing the search cutoff moves the estimate by more than fifty millionths. The unrestricted best response has no controlled numerical error here. A six-digit estimate or a conclusion about equality would therefore exceed the evidence. The primal/dual theorem in the second supplied paper is stated for the real constant. [Heilman–Jones–Malavolta, real primal/dual method](https://arxiv.org/abs/2610.10477)

## 7. Verification and the next squeeze

The final standalone verifier, including the unpruned sign checks and simulation, completed in **53.03 seconds** in isolated Python mode. As a falsification check independent of the series code, it compared all 12 rounding pairs against direct complex Gaussian sampling at three correlations, including nonreal correlations, with 5,200 samples per row and correlation. The maximum absolute discrepancy was 0.025083. Another 600,000-sample check of three unmodulated kernels included opposite-sign twists and negative correlation. The discrepancies ranged from 0.60 to 1.56 estimated standard errors. These simulations do not enter the rational bound.

The first upper-bound target for Round 2 is the mixture itself. The unvalidated degree-115 search objective for this witness before rational rounding was about 1.4046801. Even perfect verification of that numerical objective would leave about 0.000104 above the conjecture. The weighted nonlinear prefix costs more than six times the combined arithmetic and tail allowance. Optimizing a second independent frequency in the phase correction and checking responses against the resulting coefficient game addresses the larger loss. The formula (1) still handles each Fourier term in such a search.

On the lower side, rotating the distinguished linear coordinate still works. Splitting a general projection over that coordinate and its orthogonal complement gives terms indexed by all one-coordinate subdegrees \((i,j)\), with complementary projection \(P_{m+1-i,m-j}\). Already at \(m=2\) the complementary residual can include \(P_{3,2}\). The published cubic moment estimate applies to \(P_{2,1}\). A uniform bound on the new residual and its coupling to the cubic residual is missing. A lower certificate needs this additional inequality or a different dimension-independent bound before the numerical game values can tighten the lower endpoint.
