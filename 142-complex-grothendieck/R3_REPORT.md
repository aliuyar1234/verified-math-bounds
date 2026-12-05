# Round 3 · The complex Grothendieck constant

For finite complex matrices of arbitrary size, the Round 3 certificate gives

\[
\boxed{1.40095<K_G^{\mathbb C}<1.404502384<1.404575934663742\ldots .}
\]

The last number is Haagerup's proposed value. **The upper certificate disproves the proposed equality.** The proof constructs a rounding rule with unit complex outputs, computes its useful linear term, and pays for every higher term, including the infinite tail. The lower certificate uses a different game. The upper endpoint is **0.00007355066** below the proposed value and **0.000089986** below Round 2. The lower endpoint rose by **0.00017**. The resulting interval is 0.003552384 wide.

| Source | Lower endpoint | Upper endpoint |
|---|---:|---:|
| 1987, Davie's earlier lower bound and Haagerup's upper bound | 1.33807 | 1.4049091327… |
| Heilman, Jones and Malavolta, September 2026 | 4000/2857 = 1.4000700035… | 1.404898554746 |
| Project Round 1 | 4000/2857 | 1.404686634 |
| Project Round 2 | 1.40078 | 1.404592370 |
| **Project Round 3** | **1.40095** | **1.404502384** |

Haagerup's upper bound and his proposed exact value are distinct. HJM state the equality conjecture and its defining integral in §1.1. The table compares these named results. [Haagerup's original paper](https://doi.org/10.1007/BF02790792) · [HJM, Theorem 1.1, §1.1 and §7](https://arxiv.org/html/2609.25462v1#S1.SS1) · [Round 1](R1_REPORT.md) · [Round 2](R2_REPORT.md)

Run `python3 -I -B verify_r3.py` from this folder. All directions, angles, radial rules, prices, mixture weights, and integer evaluator source are embedded. The default run includes independent Gaussian falsification checks. The `--exact-only` option skips the simulations. Use Python 3.10 or later and a C++17 compiler with 128-bit integer support, such as Clang or GCC. If GMP is available through `pkg-config`, it accelerates two integer calculations. The verifier includes Python integer implementations of both. It builds its scratch files in a temporary directory beside the script. Allow about 1.3 GiB of free disk space for the radial table. [Standalone verifier](verify_r3.py)

## 1. The implication for every complex matrix

Use the inner product linear in its first argument. For a finite matrix \(M\), normalize \(\sup_{|a_i|=|b_j|=1}|\sum M_{ij}a_i\bar b_j|=1\). Its supremum over scalar unit disks is also one, by convexity. Write \(K_G^{\mathbb C}\) for the supremum of the corresponding objective over unit-vector inputs and over all such matrices.

Let \(K(z)=\mathbb E F_i\bar G_j\) at \(z=\langle u_i,v_j\rangle\), with the outputs in the unit disk and a single joint random construction for the entire matrix. Suppose \(K(z)=\sum_{j\ge0}c_j z|z|^{2j}\), with \(c_0>0\) and absolute convergence. The objective formed with \(K\) has modulus at most one. Each monomial is the inner product of tensorized unit vectors \(u^{\otimes(j+1)}\otimes\bar u^{\otimes j}\), so its objective has modulus at most \(K_G^{\mathbb C}\). Isolating the leading term and taking the supremum gives

\[
  (c_0-\sum_{j\ge1}|c_j|)K_G^{\mathbb C}\le1. \tag{1}
\]

For each of two independent proper complex Gaussian coordinates choose \(p\in[0,1]\) and \(\sigma\in\{-1,1\}\). The left projection uses the unit vector \(\sqrt{1-p}\,u\oplus\sqrt p\,(u\otimes u\otimes\bar u)\). The right projection uses the corresponding vector for \(v\), with signs \(\sigma,-\sigma\) on its summands. Standard complex Gaussian projections on these spaces give cross covariance \(\sigma z(1-p-p|z|^2)\). Use the same Gaussian draws for every input on its side. Taking two independent copies gives paired inputs \((Z,W)\) and \((Z',W')\) with real-axis correlations

\[
 x(t)=\sigma_1t(1-a-a t^2),\qquad y(t)=\sigma_2t(1-b-b t^2).
\]

A row applies the same deterministic scalar function \(F\) to the two inputs. The signs in the projections permit different responses on the two sides. A common random row choice realizes every convex mixture. A charge-one rule satisfies \(F(e^{i\theta}Z,e^{i\theta}W)=e^{i\theta}F(Z,W)\). Rotating the left inputs then gives the required extension from the real axis to the complex unit disk. Values at zero coordinates of probability zero may be fixed arbitrarily.

## 2. The unit-phase witness

The search started with the two radial maps \(\operatorname{phase}(Z+h(|W|)e^{i\arg W})\) and their reflected versions. A useful perturbation was \(h(r)=0.1r(2-r^2)/\sqrt2\). Independent adjustments of the radial curves, followed by optimization of the two tensor mixtures, gave a stronger family. Giving **both** coordinates a mixture of the linear and cubic tensor inputs also makes it possible to prove an analytic tail for an arbitrary bounded measurable phase rule.

The final witness specifies its physical rule on cells. This removes every dependence on the accuracy of the numerical optimizer. Put \(D=128\) and \(A=B=4096\). Divide \([0,6)\) into \(6D\) bins of width \(1/D\). If either modulus is at least 6, output \(e^{i\arg W}\). Inside the square let \(i,j\) be the radius bins for \(Z,W\), let \(d_j\) be the signed integer from the row, and put

\[
 h=|d_j|/32768,\quad s_i=(2i+1)/(2D),\quad
 b_{ij}=\left\lfloor B h/(h+s_i)+1/2\right\rfloor.
\]

The relative angle \(\arg Z-\arg W\) belongs to one of \(A\) equal bins starting at zero. For nonnegative shift the angular rule is the phase of a dyadic complex number obtained from \(b_{ij}+(B-b_{ij})e^{i\theta_k}\), with \(\theta_k=2\pi(k+1/2)/A\). More precisely, the evaluator forms the two integer components from its circle table, divides both by the ceiling of their Euclidean length on the \(2^{-50}\) grid, and truncates toward zero. It uses conjugate values on mirror cells. The actual output is the **phase** of that dyadic number times \(e^{i\arg W}\). For a negative shift, advance the relative angle by \(\pi\) and negate the result. This is the identity \(\operatorname{phase}(-h+s e^{i\theta})=-\operatorname{phase}(h+s e^{i(\theta+\pi)})\). The evaluator verifies the dyadic length lies in \([1-16\,2^{-50},1]\) for every table entry. Thus the normalized output is defined and has modulus one. The rows use both radii and the relative angle. The certificate applies to the explicit cell rules.

The helper rows have the form \(\mathfrak h(tP(t^2))\), where \(\mathfrak h\) is the correlation of two Gaussian phases and \(P\) is a real rational polynomial with \(\|P\|_1\le1\). A direct sum of tensor grades with weights \(|P_j|\) and the indicated right signs realizes its argument. Any unused norm uses independent padding. The verifier checks the coefficient budget and the positive mixture weights.

The final mixture contains six unit-phase cell rules and 21 pure Gaussian helpers. The table gives the actual truncation for each cell rule. The verifier derives the analytic bound at its stated radius.

| Rule | Mixture weight | Signs | \(a,b\) | Terms | Circle radius in \(t\) |
|---:|---:|---|---|---:|---:|
| 1 | 0.1247872688 | ++ | 0.912, 0.012 | 658 | 1.015 |
| 2 | 0.4237488208 | ++ | 0.912, 0.012 | 658 | 1.015 |
| 3 | 0.1554753915 | +− | 0.075, 0.025 | 173 | 1.055 |
| 4 | 0.0008828934 | ++ | 0.892, 0.012 | 432 | 1.019 |
| 5 | 0.1197134049 | ++ | 0.912, 0.012 | 658 | 1.015 |
| 6 | 0.1733205852 | ++ | 0.912, 0.012 | 658 | 1.015 |

The continuous functions that selected the integer shifts can also be reconstructed. In the order of the table, set

\[
 d(r)=r\left(x_0+x_1e^{-.4r^2}+x_2e^{-1.5r^2}+x_3e^{-4r^2}
       +x_4e^{-.7(r^2-2)^2}+x_5e^{-.3(r^2-5)^2}+x_6r^2\right).
\]

The rows below list the numerical curve parameters. The stored integers in the verifier determine the exact witness, including any last-bit rounding of the displayed parameters.

```text
rule  x0  x1  x2  x3  x4  x5  x6
1  4.333186059  -1.596489027  0.4465227342  -0.1001861481  0.1814215785  -0.3003971096  -0.1595080291
2  4.5  -1.6  0.007422983559  0.1892997613  -0.1122101912  -0.3175712551  -0.1713342172
3  0.6607556264  -0.6282472909  0.1722474131  -0.06454265833  0.009339172382  0.1385291233  -0.199993742
4  4.01576526  -1.6  1.155256954  -0.5416285117  0.2728546731  0.07771630521  -0.1138315806
5  4.385358164  -1.571127255  0.5942300912  -0.244301733  0.004021483012  -0.1100642749  -0.1402134776
6  4.103503215  -1.6  0.9099383595  -0.4516805366  0.1990841366  -0.08204183299  -0.1320080147
```

## 3. Exact coefficients for the phase rows

In one complex Gaussian coordinate the normalized complex Hermite polynomial with angular harmonic \(m\) and radial index \(u\) has radial factor

\[
 H_{u,m}(r)=(-1)^u\sqrt{u!/(u+|m|)!}\,r^{|m|}L_u^{|m|}(r^2).
\]

Its angular factor is \(e^{im\theta}\), and its ordinary degree is \(2u+|m|\). Orthogonality follows from the Laguerre integral with density \(2re^{-r^2}dr\). For a pair of real cross correlation \(t\), the paired Hermite expectation is zero for different basis indices and \(t^{2u+|m|}\) for matching ones. This follows by comparing coefficients of the Gaussian Wick generating functions. Independence multiplies the factors across coordinates.

For a charge-one output, the harmonics in \(Z,W\) are \(m,1-m\). If their radial indices are \(u,v\), write

\[
 d=2u+|m|,\quad e=2v+|1-m|,\quad d+e=2j+1.
\]

Let \(T_{j,d}\) be the sum of the squared moduli of the corresponding Hermite coefficients. The kernel divided by \(t\), with \(s=t^2\), is

\[
 \sum_{j,d}T_{j,d}\,s^j
 [\sigma_1(1-a-a s)]^d[\sigma_2(1-b-b s)]^{2j+1-d}. \tag{2}
\]

In particular \(T_{j,d}\ge0\), and the sum of the actual energies is one by Parseval. Since both preprocessing polynomials have coefficient norm one, (2) also proves absolute summability. Terms with ordinary index \(j\ge N\) cannot affect the first \(N\) coefficients.

For the computation, let \(F^\circ\) retain the inward dyadic angular choices and be zero outside the radius square. A Hermite coefficient of \(F^\circ\) is exactly a matrix product. For each radial cell use

\[
 R_{u,m,i}=\int_{i/D}^{(i+1)/D}2re^{-r^2}H_{u,m}(r)\,dr.
\]

Between the two radial vectors insert the cell's angular Fourier coefficient at harmonic \(m\). This coefficient is the normalized discrete Fourier coefficient of the midpoint values, multiplied by \(e^{-im\pi/A}\operatorname{sinc}(m\pi/A)\). The negative-shift multiplier is \((-1)^{m+1}\). Conjugate symmetry makes the result real. There is one contribution for each triple \((m,u,v)\), with no multiplicity factor.

### Radial enclosures

Here is the antiderivative recurrence that keeps the high-order calculation manageable. At a radial endpoint write \(s=r^2\), \(l=|m|\), and set

\[
 V_n=(-1)^n e^{-s}s^{l/2}L_n^l(s)/\sqrt{l!},\quad
 J_n=\frac{(-1)^n}{\sqrt{l!}}\int_s^\infty e^{-u}u^{l/2}L_n^l(u)\,du.
\]

For odd \(l\) one may subtract the value at zero in every \(J_n\), as the cell uses an endpoint difference. The recurrences are

\[
 (n+1)V_{n+1}=(s-2n-l-1)V_n-(n+l)V_{n-1},\qquad
 (n+1)J_{n+1}=-(n+l/2)J_n+sV_n .
\]

The first is the Laguerre recurrence. For the second, the ordinary generating function of the unsigned integrals before division by \(\sqrt{l!}\) is \((1-z)^{-l/2}\Gamma(1+l/2,s/(1-z))\). Differentiate and compare coefficients. The final normalized endpoint is \(J_n/\sqrt{\binom{n+l}{l}}\). At \(n=0\), \(V_0(l)=r V_0(l-1)/\sqrt l\), and \(J_0(l)=lJ_0(l-2)/(2\sqrt{l(l-1)})+V_0(l)\). Start with \(J_0(0)=e^{-s}\) and the shifted \(J_0(1)=r e^{-s}-\int_0^r e^{-u^2}du\).

The working grid is \(2^{-P}\), \(P=5N_{\max}+240\). Exponential and integral Taylor terms are accumulated with 180 additional binary digits. The program checks the first omitted remainder at \(s=36\) and the accumulated division errors. Each base endpoint is within four working units. Reciprocal square roots are enclosed by integer square root. To see the rounding margin, \(|V_0|\le1\), and normalized unshifted and shifted \(J\) are bounded by one and two by Cauchy–Schwarz. Any consecutive product of the multipliers \(r/\sqrt l\) is at most \(e^{18}\), by the exponential series at \(r^2\le36\). The error in \(V_0,J_0\) is below \(2^{64}\) working units for the supported orders. At a recurrence step in \(n\), multiplying the previous maximum error (at least one unit) by \(6+(2l+40)/(n+1)\) covers both rational recurrences and their truncation. The product through \(n\) steps is bounded by \(6^n\binom{n+\lceil(2l+40)/6\rceil}{n}\le 2^{4N_{\max}+13}\) for the indices used. This leaves over 100 spare bits. The final inverse square root of the binomial coefficient has over 89 bits of relative precision. Taking differences of the rounded endpoints therefore costs at most eight units of \(2^{-50}\) per radial cell. A second calculation expands the Laguerre polynomial directly into incomplete gamma moments on selected cells, including high radial orders.

### Angular and matrix arithmetic

Machin's formula with alternating arctangent series encloses \(\pi\). A quadrant reduction and 100 fixed-point Taylor terms enclose the angular twiddles and sinc factors. The program uses a scaled radix-two Fourier transform of the actual dyadic cell choices. At every butterfly the exact intermediate is an average of numbers of modulus at most one. The unit-circle twiddles are within three complex grid units. Complex multiplication and averaging each truncate the real and imaginary parts. For at most thirteen stages, the total complex error, including the final midpoint and sinc factors, is below \(256/Q\), \(Q=2^{50}\). All matrix products use signed 128-bit integer accumulation. The dimensions and word bounds keep the dot products and energy sums inside that range. The only floating square root in the physical evaluator supplies a starting guess for an integer root whose two defining inequalities are explicitly checked.

Let \(M=6D\), \(b=8M/Q\). The exact absolute sum of any radial vector is at most one by Cauchy–Schwarz. An approximate vector therefore has norm at most \(1+b\) in the sum of absolute values. A single computed amplitude has absolute error at most

\[
 \epsilon=(1+b)^2\,256/Q+2b+b^2+(2+b)/Q.
\]

The last term pays for the two matrix-product truncations. The normalized physical map differs from \(F^\circ\) in \(L^2\) by at most \(16/Q+\sqrt{2e^{-36}}<1/40000000\). The exponential inequality is checked by a positive series. There are \(N(N+1)(N+2)/3\) amplitudes through ordinary index \(N-1\). Bessel's inequality and Cauchy–Schwarz give a total absolute energy error at most \((2+\eta)\eta\), where \(\eta=\lceil\sqrt{N(N+1)(N+2)/3}\rceil\epsilon+1/40000000\). Multiplying by the preprocessing polynomials in (2) does not increase this error. The final integer binomial transformation pays an additional \(N^2 10^{-36}\). Its first seven output coefficients are checked by direct rational polynomial multiplication.

## 4. Paying for the entire tail

The small numerical tails in a 76- or 160-term search cannot settle the conjecture. The following bound works for the actual measurable phase rules, including their cell boundaries.

For two Gaussian inputs of real correlation \(x\), extend the joint density analytically by putting the same complex number \(x\) in both off-diagonal positions. After changing variables to the sum and difference, the two precision eigenvalues are \(1/(1+x)\) and \(1/(1-x)\). Their real parts are positive for \(|\Re x|<1\). The integral of the **absolute value** of the extended density is exactly

\[
 \frac{|1-x^2|}{1-(\Re x)^2}.
\]

The Gaussian absolute integrals converge locally uniformly in this strip, hence integrating bounded measurable outputs defines a holomorphic function there. Independent coordinate pairs give the product of their two bounds. This argument uses analytic continuation of an integral initially defined at real correlation. Simultaneous realizability on physical inputs was already proved in §1.

Choose the witness radius \(r>1\) in the **\(t\)-plane**. With \(A_0=(1-p)r\), \(B_0=pr^3\), and \(v=\cos^2\theta\), the square of one density-mass bound on \(t=re^{i\theta}\) is

\[
 \frac{[1-(A_0+B_0)^2+4A_0B_0v]^2+
       4(1-v)(A_0+B_0-4B_0v)^2}
      {[1-v(A_0+3B_0-4B_0v)^2]^2}.
\]

The verifier bounds this expression on each subinterval. The maximum of \(v(A_0+3B_0-4B_0v)^2\) is at an endpoint or at \((A_0+3B_0)/(12B_0)\). The other stationary value is zero. Every denominator is proved positive. The maximum principle for the real parts extends the strip condition to the closed disk. Squared affine numerators are maximized at endpoints. Parametrizing the first quadrant by \(u=\tan(\theta/2)\) gives \(v=((1-u^2)/(1+u^2))^2\) and \(d\theta=2du/(1+u^2)\). An outward rational sum over 160 cells gives \(H\), an upper bound on the angular mean of \(|K(t)/t|^2\), using \(\pi>3\).

Put \(R=r^2\). Since \(K(t)/t\) is even and holomorphic, it is holomorphic in \(s=t^2\) on \(|s|\le R\). Orthogonality on the circle and Cauchy–Schwarz now give

\[
 \sum_{j\ge N}|c_j|
 \le\sqrt{\frac{H R^{-2N}}{1-R^{-2}}}. \tag{3}
\]

The verifier takes an outward integer square root separately for each physical row.

For a pure Gaussian helper the phase correlation at real \(x\) is \(x\int_0^{\pi/2}\cos^2\theta(1-x^2\sin^2\theta)^{-1/2}d\theta\). Inserting the Laplace representation of \(1/|Z|\) in the two normalized phases and integrating the Gaussian gives this integral. Its coefficients are \(h_0=\pi/4\), \(h_j/h_{j-1}=(2j-1)^2/[4j(j+1)]\). Thus the helper series divided by \(t\) is \(P(s)\sum_j h_j[sP(s)^2]^j\). The program computes its prefix on an integer grid with an outward coefficient-norm radius. For products the radius increases by \(\|a\|_1 e_b+\|b\|_1 e_a+e_ae_b\), plus the final grid rounding. For its tail one can replace every coefficient of \(P\) by its absolute value and subtract the enclosed nonnegative prefix from one. The full dominating mass is at most one since \(\|P\|_1\le1\) and \(\sum h_j=1\). The optional smaller analytic bound checks the distance of the segment from \(1\) to \(1-sP(s)^2\) from zero on a rational circle, with explicit derivative bounds between nodes. Nonvanishing extends to the disk by continuity of the zero count for \(1-usP(s)^2\), \(0\le u\le1\). The phase integral and Cauchy's inequality give the corresponding geometric tail.

The finite coefficients are combined with the exact positive row weights before taking their absolute values. The rowwise arithmetic and tail bounds are then added. The linear coefficient is approximately **0.711997599848479**, the absolute nonlinear prefix is approximately **0.000000544495862**, and the total remaining allowance is approximately **0.000001111513261**. Applying (1) gives the displayed upper endpoint.

Finally, Haagerup's proposed inverse is \(1/\gamma_\dagger\), where \(\gamma_\dagger=\int_0^{\pi/2}\cos^2t/\sqrt{1+\sin^2t}\,dt\). Writing \(1+\sin^2t=2-\cos^2t\) and expanding gives \(\gamma_\dagger=\pi/(2\sqrt2)\sum_{j\ge0}w_jw_{j+1}/2^j\), \(w_j=\binom{2j}{j}/4^j\). The tail after 70 terms is at most \(2/2^{70}\) before the prefactor. Directed square roots and the Machin enclosure place the conjectured value strictly between 1.40457593466374 and 1.40457593466375.

## 5. The lower bound

Let \(P=P_{1,0}\), \(Q=P_{2,1}\) be the orthogonal complex Hermite projections on standard proper complex Gaussian space, in arbitrary finite dimension. Write \(e=3707/5000=.7414\), \(T=P-eQ\), and let \(v_e\) be the supremum of \(\Re\langle f,Tg\rangle\) over scalar unit phases and dimensions. Then \(K_G^{\mathbb C}\ge1/v_e\). To see this, restrict both inputs to functions constant on a finite measurable partition. The integrals of the paired indicator functions against \(T\) form a finite matrix. Apply the matrix inequality and approximate bounded scalar or vector inputs in \(L^2\) by conditional expectations. The vector function \(z/\|z\|\) is within \(1/\sqrt n\) of \(z/\sqrt n\) in dimension \(n\), since \((\sqrt u-1)^2\le(u-1)^2\) and \(\operatorname{Var}(\|z\|^2/n)=1/n\). The latter vector is fixed by \(T\), of operator norm one, so the vector objective tends to one.

Replacing each scalar input successively by the phase of the operator applied to the other increases the real objective. The resulting inputs have charge one because the range of \(T\) has that charge. Nonzero polynomials have null zero sets. A zero operator output contributes zero. Put \(h=(f+g)/2\), \(k=(f-g)/2\). Pointwise \(|h|^2+|k|^2=1\). Choose a unitary coordinate \(z\) with \(Ph=tz\) and denote the remaining coordinates by \(w\). Then \(0\le t\le\nu=\sqrt\pi/2\), and

\[
 S_e=t^2-e\|Qh\|^2+e\|Qk\|^2-\|Pk\|^2 .
\]

Write \(H=z(|z|^2-2)/\sqrt2\), \(b=-\Re\mathbb E\bar H h\), \(c_1(w)=\mathbb E_z k\), \(r=\|Q_wc_1\|_2\). For \(r>0\), let \(Y=|Q_wc_1|/r\), \(x^2=\mathbb E Y^4-2\). For \(r=0\) take \(x=0\). All scalar witnesses for a given input pair use the same \(t,b,r,x\).

### The dimension-independent cubic estimate

For the modulus \(Y\) of a normalized, charge-one Wick cubic the verifier proves

\[
 \mathbb E Y^2=1,\quad 0\le x^2\le60,\quad
 \mathbb E Y^6\le 6+9x^2+49.423 x^3,\quad
 \mathbb E Y\le .97748 .
\]

Here are the tensor identities used in the verification. For a normalized complex cubic \(q\), \(X=\sqrt2\Re q=I_3(f)\) with \(f\) a real symmetric tensor and \(6\|f\|^2=1\). Flatten it as \(F_{ab,c}=f_{abc}\), put \(G=F^TF\), \(S=\mathrm{sym}_4(FF^T)\), \(D=FG\), \(U=SF\), \(s=\|G\|^2\), and \(h_4=\|S\|^2\). Norms here are Hilbert–Schmidt. Put \(B_0=\|F^T\operatorname{vec}(G)\|^2\), \(A_0=\sum f_{abc}f_{dec}G_{ad}G_{be}\). The connected Wick identities are

\[
 \kappa_4=1296s+1944h_4,
\]
\[
 \kappa_6/46656=(135/2)\operatorname{tr}S^3-20\|D\|^2+(45/2)B_0+
 (165/2)\langle D,U\rangle+45\|U\|^2+45A_0 .
\]

The verifier expands both sides into connected loopless cubic multigraphs on four or six labeled vertices. Edge multiplicities \(m_{ij}\) carry weight \((3!)^n/\prod m_{ij}!\). The right-hand tensor contractions are expanded separately and the integer totals compared after permutation of vertices. This proves the identities for all dimensions. The bounds \(h_4\le s\), \(\|F\|_{\rm op}^2\le\sqrt s\), \(\|D\|^2\le s^{3/2}\), \(B_0\le s^{3/2}\), \(\operatorname{tr}S^3\le h_4^{3/2}\), \(\|U\|^2\le h_4\sqrt s\) follow by contraction or Cauchy–Schwarz. Also \(A_0\le\|D\|^2\) by diagonalizing \(G\) and using \(2\lambda_a\lambda_b\le\lambda_a^2+\lambda_b^2\). Thus for \(y=\sqrt{h_4/s}\),

\[
 \frac{\kappa_6}{\kappa_4^{3/2}}
 \le \frac{95/2+(165/2)y+45y^2+(135/2)y^3}{(1+3y^2/2)^{3/2}}.
\]

Circular symmetry gives \(\kappa_4=3x^2/2\) and \(\kappa_6=5(\mathbb E Y^6-6-9x^2)/2\). The first identity also gives \(x^2\le60\) using \(s\le(\operatorname{tr}G)^2=1/36\). A rational Bernstein check on 500 intervals proves the squared sixth-moment bound. For the first absolute moment, expand the nonnegative polynomial \((y^2-Ay+d)^2(y^2+2Ay+A^2+d)\). Its only odd term is \(-2A^3dy\). On each hundredth of \(0\le x\le7.75\) the verifier chooses rational \(A,d>0\) and substitutes the even-moment bounds. The resulting dependence is \(a+bx^2+cx^3\) with \(c\ge0\), whose maximum is at an endpoint. This proves \(\rho=.97748\). By duality \(\|Qu\|_2\le\rho\) for \(|u|\le1\). In particular \(r\le\rho\).

### Conditional scalar prices

A profile is checked at its own penalty \(e_i\), either \(.74\) or \(.7414\). It has slopes \(\ell,\beta\), \(0<\delta<e_i\), and positive matrices

\[
 E\succeq\operatorname{diag}(-1,e_i,e_i),\quad
 E\succeq\operatorname{diag}(e_i-\delta,0,0),\quad
 R\succeq\operatorname{diag}(-1,e_i),\quad R\succeq\operatorname{diag}(e_i,0).
\]

Put \(A=|z|^2-1, B=z^2/\sqrt2\), \(c_V=\mathbb E_z\bar V k\), \(\xi=(c_1,c_A,\bar c_B)\), \(\zeta=(c_z,c_H)\), and \(\mathcal E=\xi^*E\xi+\zeta^*R\zeta+e_i|c_{\bar z}|^2\). Then \(e_i\|Qk\|^2-\|Pk\|^2\le\mathbb E_w\mathcal E+\delta r^2\). Indeed, the six first-coordinate factors of \(Q\) are \(1,A,B,z,H,\bar z\), with residual bidegrees \((2,1),(1,0),(0,1),(1,1),(0,0),(2,0)\). The first-coordinate factors of \(P\) are \(1,z\), with bidegrees \((1,0),(0,0)\) in the residual space. Apply the displayed block inequalities to these orthogonal spaces, conjugating the \(c_B\) coefficient to place it in the first block.

Set \(L=z(\ell+\beta(|z|^2-2))\). Let \(\Psi(s)\) be \(2\beta^2/e_i\) plus the one-coordinate supremum of \(\mathcal E+2\Re\mathbb E(\bar Lh+s k)\) over phase pairs, for real \(s\). The supremum is convex and 2-Lipschitz. Rotations show that the complex parameter enters through its modulus. Keeping the component of the completed square along \(H\), and writing \(\delta r^2=2\Re\mathbb E\overline{\delta Q_wc_1}\,c_1-\delta r^2\), gives

\[
 S_{e_i}\le t^2-2\ell t+\mathbb E\Psi(\delta rY)-\delta r^2
       -e_i(b-\sqrt2\beta/e_i)^2. \tag{4}
\]

The bound on \(\Psi\) is computed directly. Use the real basis \(\mathcal B=(1,A,B,i,iA,-iB,z,H,iz,iH,\bar z,i\bar z)\), \(M=\operatorname{diag}(E,E,R,R,e_i I_2)\) and \(K_j=\Re\mathbb E\overline{\mathcal B_j}k\). Then \(\mathcal E=\sup_v(2v^TK-v^TM^{-1}v)\). Maximizing over the two independent phases gives \(|s+\mathcal B v+L|+|s+\mathcal B v-L|\). Bound each by \((w+|s+\mathcal Bv\pm L|^2/w)/2\) with a positive polar-cell price \(w\). The resulting quadratic has a given global cap if its augmented Schur matrix is positive semidefinite. The verifier forms this matrix using rational enclosures, subtracts its worst row-sum errors from the diagonal, and proves positive definiteness by integer elimination.

The unit-cell Gaussian moments are obtained from \(J_k(r)=\int_r^\infty2u^{k+1}e^{-u^2}du\), with its integration-by-parts recurrence, and from sine and cosine endpoint integrals. The price integration uses 445 terms on a \(10^{-95}\) grid for \(r\le8\), and 100 angle Taylor terms after quadrant reduction. The exponential recurrence has individual term error at most \(e^{64}10^{-95}\) before summation. The first omitted term bounds the alternating remainder. The program checks the margin needed for its \(2^{-59}\) moment grid. The tail beyond radius 8 is integrated with a constant positive price. The C++ price evaluator forms dyadic prices by integer square root, encloses reciprocal sums on a \(2^{-44}\) grid, and uses checked 128-bit accumulations. For a new profile a rational scale \(\lambda\in[1/4,4]\) multiplies the entire price at a node, including the radial tail. The mass term thus scales by \(\lambda\) and the inverse-price terms by \(1/\lambda\). Each changed node receives a fresh Schur check with its own matrices, slopes, and penalty. This uses the positive-price method of HJM and the original source recipes. The verifier embeds the data and rechecks every cap used here. [HJM supporting implementation at the inspected revision](https://github.com/sheilman77/grothendieck_cx/blob/7139f4cb8d0f30c2eb4c1267c46732a9d5229c3f/check_complex_lower.py)

Convexity bounds \(\Psi\) between price nodes by their chords, with a \(10^{-7}\) allowance. A slope-two affine bound applies beyond the final node. The program verifies each even polynomial \(p=a_0+a_2s^2+a_4s^4+a_6s^6\), \(a_6\ge0\), above every chord by Bernstein subdivision, and above its affine tail by shifted ordinary coefficients. With the moment bounds, one profile can use any of its resulting caps

\[
 C_p=a_0+(a_2\delta^2-\delta)r^2+a_4\delta^4(2+x^2)r^4+
 a_6\delta^6(6+9x^2+49.423x^3)r^6+10^{-7}.
\]

The elementary profile has \(\ell=\beta=0\) and cap \(e\rho^2\).

### Moving the penalty and combining the profiles

Write \(e_0=.74\), \(\Delta=.0014\). Since \(\|Qk\|^2\le1-\|h\|^2\le1-t^2\),

\[
 S_e-S_{e_0}=\Delta(\|Qk\|^2-\|Qh\|^2)
 \le\Delta(1-t^2)\le\Delta(1+\ell^2-2\ell t).
\]

Thus an old profile may be transferred by adding \(\Delta(1+\ell^2)\) to its cap and replacing its outer slope by \((1+\Delta)\ell\). A new profile's negative square in (4) may use the smaller common coefficient \(e_0\), retaining its center \(\sqrt2\beta/e\). For either profile let \(\beta'\) denote \(e_0\beta/e_i\). With two profiles and a weight \(\lambda\), the common negative squares subtract at least \(2\lambda(1-\lambda)(\beta'_i-\beta'_j)^2/e_0\).

The verifier covers \([0,.97748]\times[0,7.75]\) in the shared variables \((r,x)\). For fixed \(r\) a polynomial's maximum in \(x\) is at an endpoint. For fixed \(x\) its dependence is cubic in \(r^2\), so all four Bernstein values bound it on a subinterval. A polynomial is accepted only after it bounds the entire rectangle. At each rectangle, test all profile pairs with weights in \(\{0,1/12,\ldots,1\}\). The resulting scalar upper functions are quadratics in \(t\) of leading coefficient one. Exact integer square roots show that their **strict** sublevel intervals at \(1/1.40095\) cover \([0,.886227]\supset[0,\nu]\). The finite cover gives uniform slack. The standalone proof checks 3,173 profile-node uses, 883 majorants, and visits 425 rectangles. This proves \(K_G^{\mathbb C}>1.40095\). The requested 1.4014 lower bound remains outside this certificate.

## 6. What nine, ten and twelve Hermite terms can establish

The verifier also proves limits on this lower-bound method. Normalize the leading multiplier of a finite scalar game to one. For **any** remaining real multipliers on the consecutive complex Hermite blocks, its reciprocal scalar norm is strictly below the following ceilings.

| Number of terms | Numerical score against the search pool | Certified ceiling on this method |
|---:|---:|---:|
| 9 | 1.40454776 | 1.404549 |
| 10 | 1.40455048 | 1.404551 |
| 12 | 1.40456417 | 1.404565 |

To justify using the preprocessing rows as adversaries for scalar Gaussian games, replace each Gaussian coordinate of grade \(g\) by a normalized sum of products of \(g+1\) Gaussians and \(g\) conjugates on disjoint coordinates. For two inputs of real correlation \(t\) the joint central limit theorem yields proper Gaussian limits with cross covariance \(t^{2g+1}\). Independent blocks and direct sums yield the stated polynomial preprocessors. The scalar functions are bounded and their discontinuity sets have Gaussian measure zero. Their correlations therefore converge on \((-1,1)\). The approximating power series have coefficient norm at most one by Hermite orthogonality and Cauchy–Schwarz. Subsequence extraction, convergence on smaller disks and uniqueness of the analytic limit give convergence of each fixed coefficient. All rules have charge one, so ordinary degree \(2j+1\) in this expansion is exactly bidegree \((j+1,j)\). Hence each row gives a genuine lower bound on the scalar norm in the game with the chosen multipliers.

The finite adversaries include **unit-phase** rules defined by a different, simpler radial table. On bins of width \(1/384\) up to radius 6, use \(F=\operatorname{phase}(Z+d(r)e^{i\arg W})\), with a signed shift on the \(1/1024\) grid. Outside use the phase of the conditioning coordinate. Left and right shifts may differ. The two coordinates may have ordinary or tensor-graded correlations. The physical rule is determined by the stored integers.

Conditioning on the outer radius reduces the normalized projection on \(H_{p,q}(Z)\) to \(\partial_d^p\partial_{\bar d}^q a(d)/\sqrt{p!q!}\), with Wirtinger derivatives before restricting \(d\) to the real axis. This follows by shifting the Gaussian density. With \(Y\sim\mathrm{Beta}(1/2,3/2)\),

\[
 a(d)=\nu d\,\mathbb E[e^{-|d|^2Y}].
\]

The inverse-radius Laplace integral for the mean phase gives this identity after the substitution \(y=t/(1+t)\). Write \(D=d^2\), \(\mu_j=\mathbb E Y^j e^{-DY}\). The differentiated Gaussian exponent gives finite polynomial sums in \(d\) and the \(\mu_j\). For \(D<1\) the verifier uses the alternating exponential series and the rational beta moments. For \(D\ge1\), expand \(e^{D(1-Y)}\) with positive terms and divide by \(e^D\) to get \(\mu_0,\mu_1\). The ratio in the numerator for successive terms of \(\mu_0\) is \(D(2k+3)/[(k+1)(2k+4)]\). The corresponding extra factor for \(\mu_1\) is \(1/[2(k+2)]\). Integration by parts gives \(D\mu_{j+2}=(D+j+2)\mu_{j+1}-(j+1/2)\mu_j\). The factorial tail, division floors and the subsequent recurrence are all enclosed. The program combines these moments with the integrated radial Laguerre factors, using separate left and right amplitudes when needed.

For a game of length \(n\), choose the listed \(n\) signed physical rows. A negative sign reverses one output. Solve for weights whose sum is one and whose coefficients of indices \(1,\ldots,n-1\) vanish. Outward Gaussian elimination proves every pivot avoids zero and every exact weight is positive. The resulting constant coefficient is a lower bound on every game norm, whatever the multipliers. Before rounding upward the three verified reciprocals were 1.404548131071426, 1.404550851501835 and 1.404564578153750 to the displayed precision. These ceilings concern a method for producing lower bounds. The upper bound on the constant follows independently from (1)–(3).

## 7. Numerical search, falsification and replay

The first search tested Gaussian radial gates, up to 2,524 rows in one 76-coefficient pool, then optimized signed polynomial preprocessors by column generation. A separate exact replay of a 44-row mixture with 400 optimized coefficients gave an upper bound below 1.4045890. Combining radial gates with independent skew twists on the left and right made little further difference in that pool.

The search also tested 60 single-gate and 75 two-gate trials in each of two, three and four complex coordinates. These allowed complex directions, Hermitian twists and independent right-hand perturbations. Bernstein degrees 6, 8, 10 and 12 were evaluated by conditioning before summation to avoid the cancellation in their monomial expansions. Other trials used three-coordinate unit phases with a varying radial allocation between the two auxiliary directions. A further 60 trials in each dimension orthogonalized the two gate directions, giving independent Gaussian gate coordinates. These trials left the 76-coefficient pool optimum at 1.40458869. Global optimality of the two- and three-coordinate rules remains open. Results depended strongly on the truncation order. For example, an early two-coordinate radial pool crossed the proposed value with nine terms, then returned to 1.40459015 at 45 terms. This was an unsuccessful full-kernel candidate.

The successful search combined a radial perturbation in a separate ordinary Gaussian coordinate with a flexible radial shift on the other rows. A first mixture scored 1.40456811 at 76 terms. Independently evaluating the same mixture through 160 terms gave 1.40456822. The first calculation used confluent hypergeometric coefficients. The second integrated normalized Laguerre recurrences against the beta weight and composed the preprocessing polynomials explicitly. Giving both coordinates linear–cubic preprocessing and refitting the shifts produced the final cell witness. The definitive test is the rational full-kernel enclosure in §4.

Penalties from .74 to .756 were tested for the lower bound. The Round 2 ceiling of 1.402279 is an upper limit on what the two-term game could prove, even with the best penalty. At .756 the transferred price profiles were particularly loose near first-projection length .072. The fitted inequalities there gave a numerical bound of only 1.3731. Adding fitted profiles, tightening the cubic moment and transferring the selected .74 inequalities produced the certified .7414 result. No finite-pool game score is used as an estimate accurate to six digits for the constant itself.

**Independent checks.** The verifier checks the tensor covariance on explicit rational vectors. It checks a single-phase calibration against the classical \(\pi/4\) coefficient, selected high-order radial entries against an independent incomplete-gamma expansion, and the low coefficients of each polynomial transformation against direct rational multiplication. Its simulation builds the linear and tensor-cubic Gaussian pairs independently, applies the physical angle/radius rule, and tests nonreal as well as real correlations. It also runs alternating phase ascent on a two-term adversary and uses independent samples for the held-out score. Its two independent Gaussian coordinates have correlations \(t\) and \(t^3\), realized by the grade construction in §6. The test therefore uses precisely the linear feature \(z\) and the two cubic features \(z(|z|^2-2)/\sqrt{2}\) and \(w\). Finite sampling supplies a falsification test only.

An independent polar implementation integrated the radial factors by six-point Gauss–Legendre quadrature on each cell and used a separate complex Fourier transform. Across all six final nonlinear rows, its first 80 coefficients agreed with the integer calculation to within **1.65 × 10⁻¹⁴**. Another 852 rational evaluations checked the complex density-mass identity by computing its real and imaginary parts directly. A separate signed-shift example gave byte-identical Python and GMP radial tables, identical portable integer projections, and identical results from both polynomial transformations.

There is also a coarser independent tail test for all 21 pure helpers. For a helper of degree \(d=\deg P\) and prefix length \(N=360\), every outer phase index \(j<J=\max(0,\lceil(N-d)/(2d+1)\rceil)\) has output index below \(N\). Thus its entire omitted mass is at most \(1-\sum_{j<J}h_j\), directly from the positive phase series. The weighted sum of these bounds is below 0.000010773. Charging this entire additional amount to the verified gain still gives \(K_G^{\mathbb C}<1.404524\), independently of the sharper helper-tail estimates.

**Final replay.** The default command passed in **844.358 seconds (14 min 4 s)** on this Mac, starting from a directory containing only a copy of the verifier and the report. It recomputed both endpoints, the three finite-game ceilings and the strict comparison with Haagerup’s integral. The 81 Gaussian covariance simulations had maximum absolute discrepancy 0.051619. The 16 additional simulations of the finite-game phase rules had maximum discrepancy 0.023816. The held-out two-term score was 0.7129488. A separate clean replay of the exact computations and the original simulations produced the same endpoints in 440.609 seconds. The four protected Round 1 and Round 2 files retained their original SHA-256 digests. The SHA-256 digest of the final verifier is `c29fd09f37f4d67869b88e786329f7fca20f3f195edca4d09dd16cdb6df92cf2`.

The remaining uncertainty is the numerical value of \(K_G^{\mathbb C}\) inside the certified interval. On the lower side an upper bound on a scalar norm must hold for every measurable pair in every dimension. Searching more phase rules gives adversaries for that norm, while improving the lower endpoint requires a stronger universal inequality. The proof and code here are a project result awaiting independent mathematical review.
