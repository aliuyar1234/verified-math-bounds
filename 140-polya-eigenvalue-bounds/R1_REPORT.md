# Individual Dirichlet eigenvalues from a signed Fourier moment

Track 140, Round 1 · 4 December 2026

**Certified universal coefficients include 0.713446 in dimension two, 0.773984 in dimension three, and 0.813901 in dimension four.** The proof keeps the sign of a Fourier momentum term whose integral is known exactly. This rules out frequency distributions allowed by the earlier estimates.

For every nonempty bounded open set in every dimension $n\ge2$, the theorem below improves the optimized universal coefficient of Wang and Xie from November 2026. A second-moment constraint from Yang's inequality strengthens the numerical certificates. Everything is uniform in the index, including indices inside a multiple eigenvalue. The comparison concerns the Dirichlet Laplacian.

## The benchmark

A November preprint supersedes the individual coefficients in the supplied September and October papers. Wang and Xie already connected the spectral deficit to the part of the gradients lying in the low eigenspace. Their November planar trial coefficient is approximately 0.681188, already above Speciel's 2/3. Their paper defines a supremum over a trial parameter. Its Table 1 evaluates particular trials. Section 5 below proves a strict improvement over the **supremum**. The first arXiv submission was 1 November and the current version is dated 13 November. An indexed search through 4 December identified no stronger all-domain coefficient. Priority beyond the sources checked and independent peer review remain open. [Speciel, Theorem 1](https://arxiv.org/abs/2610.05636) · [Wang–Xie, September](https://arxiv.org/abs/2609.23923) · [Wang–Xie, November, §§3–4](https://arxiv.org/html/2611.01741v2)

## 1. Statement

Write $V=|\Omega|$, $\omega_n=|B_1(0)|$, and $W_k=(2\pi)^2(k/(\omega_n V))^{2/n}$. Scale the domain by $\sqrt{\lambda_k}$ so that its new $k$-th eigenvalue is 1. Below, $V$ denotes the volume **after** this dilation. Use $d\mu=d\xi/\omega_n$, $r=|\xi|$, $t=r^2$, and set

$$
  M=\frac{k(2\pi)^n}{\omega_n V}.
$$

In the original variables $M^{-2/n}=\lambda_k/W_k$.

Choose $a>1$, $b>0$, real $u$, and $g,d\ge0$. Put $h=2/n-b$, $K=1-u$, $A=a-g$, $U_0=u-g(2+4/n)$, $U_2=g(1+4/n)-d$. For $p^2\le E\le1$, define

$$
 S(r,p,E)=\frac{E-p^2}{E-p^2+(r-p)^2},\qquad
 F(r,p,E)=A-Kt-(U_0+U_2t)E-dE^2-bp^2-hrp .
$$

Use $S=1$ if both numerator and denominator vanish. Define

$$
 J_n= n\int_0^\infty r^{n-1}\max_{p^2\le E\le1}
                  \{S(r,p,E)[F(r,p,E)]_+\}\,dr.                    \tag{1}
$$

The integrand is measurable, for example by continuity away from the single degenerate state at each radius and direct inclusion of that state. It is the maximum of an upper semicontinuous function on a compact set.

**Theorem.** Each such trial with $0<J_n<\infty$ gives the universal coefficient

$$
                    \frac{\lambda_k}{W_k}\ge \left(\frac{a-1}{J_n}\right)^{2/n}.                  \tag{2}
$$

Let $C_n$ denote the supremum of the right-hand side over these trials. For every integer $n\ge2$, $C_n>C_n^{\rm WX,Nov}$. In dimension two an explicit trial also exceeds $2/3$, independently of the numerical evaluation in the November paper.

## 2. A finite-dimensional calculation on an arbitrary open set

Use the Friedrichs Laplacian of the closed form $\int|\nabla w|^2$ on $H^1_0(\Omega)$. Zero extension into an enclosing box, Rellich compactness and Poincaré give compact resolvent and positive first eigenvalue. Take a real orthonormal eigenbasis and write $U:\mathbb C^k\to L^2(\Omega)$ for the isometry with the first $k$ eigenfunctions as columns. Write $P=UU^*$, $D_j=-i\partial_j$, $H=\operatorname{diag}(\lambda_1,\ldots,\lambda_k)\le I_k$, $A_j=U^*D_jU$, $B=\sum_j A_j^2$. The derivative here is only a map from the form domain to $L^2$. Integration by parts on zero extensions makes each finite matrix $A_j$ Hermitian. Bessel and the energy form give $0\le B\le H\le I_k$.

Two standard coordinate identities are needed. For an eigenfunction $u_i$ and a coordinate $x_j$, let $X_{i\ell}=\langle u_\ell,x_ju_i\rangle$, using the inner product conjugate-linear in its first slot. Multiplication by $x_j$ preserves the form domain because the domain is bounded and smooth compactly supported approximants can be multiplied by this coordinate. The weak product rule gives $( -\Delta_D-\lambda_i)x_j u_i=-2\partial_j u_i\in L^2$. In particular $x_j u_i$ is in the operator domain. Thus

$$
 \sum_\ell(\lambda_\ell-\lambda_i)|X_{i\ell}|^2=1,\qquad
 \sum_\ell(\lambda_\ell-\lambda_i)^2|X_{i\ell}|^2=4\|D_j u_i\|^2 .
$$

For the first identity integrate $-x_j\partial_j(u_i^2)$ using zero extension. The second follows by Parseval. The first series converges absolutely by the form norm and the second by the operator-domain calculation. Also $4|(A_j)_{\ell i}|^2=(\lambda_\ell-\lambda_i)^2|X_{i\ell}|^2$ for the low indices.

Put $s_i=1-\lambda_i$. Weight the first identity by $s_i$ and sum over $i\le k$. Pairing the low-low terms gives $2\operatorname{Tr} A_j^2$. Each remaining term is nonnegative. Summing in $j$ gives the November projected-gradient bound

$$
 I:=\operatorname{Tr} B\le \frac n2\operatorname{Tr}(I_k-H).        \tag{3}
$$

Weight the first identity by $s_i^2$, subtract $s_i$ times the second, and sum. Low-low terms cancel. Every remaining summand equals $s_i(1-\lambda_\ell)(\lambda_\ell-\lambda_i)|X_{i\ell}|^2\le0$. The result is Yang's inequality at level 1,

$$
 \operatorname{Tr}\{I_k-(2+4/n)H+(1+4/n)H^2\}\le0.                 \tag{4}
$$

All traces in this calculation are finite-dimensional. No regularity of an eigenfunction across the boundary beyond zero extension in $H^1$ is required.

## 3. The signed moment

Write $e=e^{ix\cdot\xi}/\sqrt V$, $z=U^*e$, $f=z^*z\le1$. If $f>0$, let $w=z/\sqrt f$, $E=w^*Hw$, $\theta=\xi/r$, $A_\theta=\sum_j\theta_j A_j$, and $p=w^*A_\theta w\in\mathbb R$. Choose any unit direction at the origin and ignore zero-density states in weighted integrals. Set $v=w^*Bw$. Cauchy–Schwarz gives $p^2\le v\le E\le1$.

Write $\kappa=(2\pi)^n/(V\omega_n)$. Fourier Plancherel, with the unitary Fourier transform of zero extensions, gives the following identities of $k\times k$ matrices.

$$
 \int zz^*\,d\mu=\kappa I_k,\qquad
 \int \xi_j zz^*\,d\mu=\kappa A_j,\qquad
 \int t zz^*\,d\mu=\kappa H.                                        \tag{5}
$$

For example, the $i,\ell$ entry of the middle identity is the integral of $\xi_j\overline{\widehat u_i}\widehat u_\ell$ times the normalization, exactly the matrix element of $D_j$. The entries are integrable by Cauchy–Schwarz. This also fixes the sign convention.

Here and below integrals use $d\mu$. Taking traces in (5) gives

$$
 \int f=M,\quad \int tf=\int Ef,\quad
 \boxed{\int rp f=\kappa I=\int vf},\qquad
 \int tE f=\kappa\operatorname{Tr}H^2\ge\int E^2 f.                   \tag{6}
$$

For the boxed identity multiply the middle identity by $A_j$, take the trace, and sum in $j$. It preserves the sign of $p$. For the last inequality use $w^*H^2w\ge(w^*Hw)^2$. This mixed Fourier moment needs only one weak derivative. Applying two derivatives to zero extensions would unjustifiably discard boundary distributions.

A Gram matrix supplies the pointwise part. In $L^2(\Omega;\mathbb C^n)$ the two vectors $\theta Uw$ and $(D_1Uw,\ldots,D_nUw)$ have squared norms $1,E$ and inner product $p$. Their inner products with the unit vector $\theta e$ are, up to complex conjugation, $\sqrt f$ and $r\sqrt f$. The latter equality follows by one weak integration by parts. Subtract the projections on that unit vector from both vectors. Positivity of their residual Gram matrix yields

$$
        (p-r f)^2\le (1-f)(E-t f),\qquad f\le S(r,p,E).            \tag{7}
$$

The quotient convention covers $p=r, E=p^2$. The diagonal inequalities $f\le1$ and $tf\le E$ still hold. Neither a boundary normal nor a self-adjoint momentum operator on the domain occurs.

## 4. Proof of the coefficient

Equations (3)–(7) imply five scalar constraints, of which the first is an equality.

$$
\begin{split}
 &\int f(E-t)=0,\qquad \int f(p^2-rp)\le0,\qquad
 \int f(t+(2/n)rp-1)\le0,\\
 &\int f[1-(2+4/n)E+(1+4/n)tE]\le0,\qquad
 \int f(E^2-tE)\le0.                                                \end{split}\tag{8}
$$

Subtract the first constraint times $u$, the second times $b$, the third once, the fourth times $g$, and the fifth times $d$ from $(a-1)M$. The resulting expression is exactly $\int f F$, so $(a-1)M\le\int fF\le J_n$. This proves (2). All integrands before taking positive parts are integrable by (5), boundedness of $p,E$, and finite $\int tf$.

## 5. Strict improvement over the optimal November coefficient for all dimensions

Set $u=g=d=h=0$ and $b=2/n=:b_0$. At fixed $p,r$, $S$ increases with $E$, so $E=1$ may be taken. For $r\ne1$,

$$
 S_1(p)=\frac{1-p^2}{1+r^2-2rp}.
$$

At a prescribed occupation $0\le f\le\min(1,r^{-2})$, the least possible $|p|$ in (7) is

$$
 [rf-\sqrt{(1-f)(1-r^2 f)}]_+.
$$

Indeed the allowed interval is centered at $rf$ with the displayed square-root radius. This recovers exactly the penalty in Wang–Xie (3.30) and their integral (4.1)–(4.2), with $t=r^2$. In particular our unperturbed $J_n(a)$ is their full variational functional. [Wang–Xie, §4](https://arxiv.org/html/2611.01741v2#S4)

Their quotient attains its maximum at some finite $a_*>1$. The integral is continuous locally by dominated convergence and its support lies in $r\le\sqrt a$. It stays positive at $a=1$. As $a\to\infty$, the choice $p=0,E=1$ on $r\le\sqrt{a/2}$ gives $J_n(a)/a\ge (n/2)\int_0^{\sqrt{a/2}}r^{n-1}/(1+r^2)\,dr\to\infty$ for $n\ge2$.

Fix $a_*$, put $b=b_0-h$ and increase $h$ from zero. The change in the untruncated pointwise objective is $h S_1(p)p(p-r)$. Every old maximizer at $0<r<\sqrt{a_*}$, $r\ne1$, has

$$
      0<p<\min(r,1/r).
$$

To see this, the old objective is strictly positive at $p=0$ and has positive derivative there. A negative argument is inferior to its reflection whenever its objective is positive. The function $S_1$ increases up to $p=\min(r,1/r)$ and decreases thereafter, while the penalty $b_0p^2$ increases. At the maximum of $S_1$ itself the derivative of the positive product is strictly negative. These facts exclude the endpoints as well. In particular every active slope $S_1(p)p(p-r)$ is strictly negative.

For a maximum of affine functions on a compact parameter set, the right derivative is the greatest slope of its maximizers. This follows by taking a convergent subsequence of perturbed maximizers and comparing with the unperturbed maximum. Include the identically zero objective when taking positive parts. For $r>\sqrt{a_*}$ its right derivative is zero. All sufficiently small $h$ have a common bounded radial support since $a_*-r^2+|h|r<0$ for large $r$. On that support the difference quotient is bounded by $1+r$. Dominated convergence therefore gives $J_n'(0+)<0$. Taking a sufficiently small positive $h$ proves $C_n>C_n^{\rm WX,Nov}$ for each finite $n\ge2$, independently of every numerical table.

## 6. Reproducible numerical certificates

All decimal trial parameters in the verifier are exact rationals. A numerical optimizer proposes two rational numbers for each radial interval. Any proposed pair supplies a valid majorant, so the correctness of SciPy's optimizer and the accuracy of floating-point arithmetic do not enter the proof. Only integers and Python's `Fraction` determine the final comparisons. Run `python3 -B verify_r1.py` in this directory.

Here are the explicit inequalities used to integrate (1). For any real $y$,

$$
 S\le 1-2y(r-p)+y^2(E+t-2rp).
$$

This follows by completing a square in the quotient defining $S$ and remains true in the degenerate state. For $F\ge0$, $q>0$, $4qSF\le(F+qS)^2$. If a polynomial $D(r)$ bounds $F+qS$ above, on this positive support $D\ge0$ and $D^2/(4q)$ bounds $SF$. Outside the positive support the same nonnegative polynomial bounds the zero objective.

On a cell with midpoint $m$, set $U_m=U_0+U_2m^2$, choose a rational $e_0\in[0,1]$, and set $\Delta U=U_2(t-m^2)$. The inequality

$$
 -d E^2-(U_0+U_2t)E
 \le d e_0^2-(U_m+2d e_0)E-\Delta Ue_0+(\Delta U)^2/(4d)
$$

holds when $d>0$. For $d=0$ replace the energy coefficient by its cell minimum. The remaining linear energy term $cE$ is at most $[c]_++\min(c,0)p^2$. Maximization of the resulting quadratic in $p$ over the real line is exact. This produces the polynomial $D$ above. A second bound on the cell follows by completing the square in $p$ directly in $F$ and using $S\le1$. The same procedure gives a rational upper bound on the radius of positive support. Near the outer support it also uses $F\le H-cv$, $S\le v/(r_{\min}-1)^2$, where $v=E-p^2$, $c>0$ and $H$ is a cell upper bound for $F+cv$. The product is bounded by $[H]_+^2/(4c(r_{\min}-1)^2)$. The verifier takes the smallest valid bound on each cell integral, rounding each contribution upwards.

For the other end of the fixed-trial enclosure, use a feasible rational $p,E$ and $v=E-p^2$. The tangent inequality $1/x\ge2/x_0-x/x_0^2$, with $x=v+(r-p)^2$, supplies a polynomial lower bound for $S$. The verifier requires this lower polynomial to be nonnegative throughout the cell before multiplying by $F$. Alternatively $p=r,E=t,f=1$ is feasible throughout a cell with $r\le1$. The lower integrals round down. Selected cells with wide enclosures are subdivided, retaining the tighter of the parent and child enclosures. Comparing integer powers encloses the final $2/n$-th power. The September roots are enclosed by rational bisection, including a positive-remainder series for the logarithm in two dimensions.

The left endpoint of each Round 1 interval is a valid universal constant. The right endpoint bounds this particular trial. The optimized Round 1 bound can be larger. Li–Yau is exact, and the September numbers are rounded to the nearest six decimals.

| Dimension | Li–Yau | September W–X | November W–X optimum | Round 1 certified trial |
|---:|---:|---:|---:|---:|
| 2 | 1/2 | 0.538307 | [0.681187, 0.681188] | **[0.713446, 0.713447]** |
| 3 | 3/5 | 0.622248 | [0.748346, 0.748347] | **[0.773984, 0.773986]** |
| 4 | 2/3 | 0.681250 | [0.792642, 0.792644] | **[0.813901, 0.813902]** |
| 5 | 5/7 | 0.724595 | [0.823896, 0.823898] | **[0.842031, 0.842033]** |
| 6 | 3/4 | 0.757678 | [0.847073, 0.847074] | **[0.862862, 0.862863]** |
| 7 | 7/9 | 0.783719 | [0.864921, 0.864923] | **[0.878866, 0.878868]** |
| 8 | 4/5 | 0.804735 | [0.879077, 0.879079] | **[0.891590, 0.891592]** |
| 9 | 9/11 | 0.822044 | [0.890572, 0.890575] | **[0.901904, 0.901913]** |
| 10 | 5/6 | 0.836544 | [0.900089, 0.900091] | **[0.910437, 0.910451]** |

For instance the planar certificate uses $(a,u,b,g,d)=(2.188,0.18598,0.42509,0.04572,0.01055)$ exactly. Its coefficient exceeds both Speciel's exact $2/3$ and the November optimum. The remaining exact trial parameters are the rational decimal strings in the verifier's `JOINT` table.

The November **upper** endpoints additionally cover the supremum over all its trial parameters. The verifier takes two radial profiles near each published trial, fixes $E=1$ and a rational $p$ on each cell, and puts a polynomial $f$ below $S$. An exact angular mixture enforces $\int f(t+(2/n)p^2-1)=0$. This is feasible for the November constraints because their eliminated cost is at most $fp^2$. Thus $M^{-2/n}$ for this mixture bounds every November dual trial above. The lower endpoints come from rationally certifying the published trials.

## 7. The exact barrier of the argument

There is a sharp interpretation of the supremum in (2). Take scalar states $0\le f\le S(r,p,E)$, $p^2\le E\le1$, with the five moments (8). Allow measurable mixtures at each radius. These can equally be realized by dividing the sphere into angular sectors since its normalized measure has no atoms. Only finite mass and second moment are used. Then

$$
                  C_n=\left(\sup_{\text{these states}}\int f\right)^{-2/n}.        \tag{9}
$$

This is an exact characterization of the limit imposed by the five constraints. A state of this scalar problem need not be the Fourier data of a domain.

For completeness, write $c_i$ for the five expressions inside the integrals in (8) in their displayed order. Let $V(y)$ be the largest mass in the sense of a supremum when moment 1 equals $y_1$ and moments 2–5 are at most $y_2,\ldots,y_5$. Mixing makes this value concave. It is finite above near zero by any finite trial in (2) with positive $a-1$, since allowing perturbations only adds a linear error. To see it is finite below on a neighborhood, choose a narrow annulus with mean squared radius $t_0\in(n/(n+4),1)$, put $p=\epsilon r$ with $\epsilon>0$ small, $E=t_0+s(t-t_0)$, $0<s<1$, and take a sufficiently small positive constant $f$ there. The first moment vanishes. The second and third are strictly negative. The fourth is strictly negative by continuity from $(1-t_0)(1-(1+4/n)t_0)<0$. Dividing the fifth by the mass gives $-s(1-s)\operatorname{Var}(t)<0$. A small additive perturbation of $E$ realizes either sign of $y_1$ and preserves the strict inequalities and pointwise feasibility.

A finite concave function on a neighborhood has a supporting supergradient there; the resulting affine upper bound extends by concavity to its effective domain. Monotonicity in coordinates 2–5 makes those four slopes nonnegative. It follows that $V(0)$ equals the infimum over these slopes $\ell_i$ of

$$
 \int \max_{p^2\le E\le1} S\, [1-\textstyle\sum_i\ell_i c_i]_+\,d\mu .
$$

Indeed the supergradient gives one inequality on taking the supremum over unrestricted moment vectors; weak duality gives the reverse. To exchange supremum and integral, first truncate the radius. Maxima can be approached by measurable finite choices from a countable dense set of admissible $(p,E)$ together with the exceptional choice $p=r,E=t$ for $r\le1$. Then increase the truncation. Taking $\ell_2,\ell_3>0$ loses no infimum, by convex combination with one finite trial having those slopes strictly positive. Scaling by $\ell_3$ now gives exactly (1) with $a-1=1/\ell_3,\ u=\ell_1/\ell_3,\ b=\ell_2/\ell_3,\ g=\ell_4/\ell_3,\ d=\ell_5/\ell_3$. This proves (9).

In the plane the verifier constructs a rational mixture of six explicit radial profiles on 480 cells. On each cell it uses a polynomial minorant of $S$, or the state $f=1,p=r,E=t$. The profile moments are exact. A floating-point linear program selects six columns; rational Gaussian elimination subsequently verifies positive mixing weights, total weight one, and **zero in all five** moment constraints. The witness also satisfies Speciel's one-cut inequality. This gives an upper enclosure for the optimal coefficient of this proof, independently of any optimizer for (1).

The resulting certified bracket is
$$
          0.713446 \ \le C_2 \ \le 0.713450001 .
$$
The upper endpoint bounds this five-constraint method. It places no upper bound below one on the best coefficient for actual planar domains. The rational witness has fourth-moment residual divided by mass strictly between $-0.0043$ and $-0.0041$.

A simpler exact obstruction is the flat case. Equality of the spectral average and $\lambda_k$ gives $E=1$ on the support. Equations (3) and (6) force $p=0$. The cap is $1/(1+t)$. The maximizing flat state fills this cap up to the unique $T>1$ satisfying

$$
 \int_0^T (t-1)\frac{t^{n/2-1}}{1+t}\,dt=0 .
$$

The usual sign comparison with a threshold proves optimality since the cost $t-1$ increases. In the plane the equation is $T=2\log(1+T)$ and the coefficient ceiling for the flat subproblem is $2/T$. The November paper already identifies this obstruction. Actual equal ground-state clusters on disjoint disks have Weyl ratio $j_{0,1}^2/4$, well above one. The sharper obstruction above uses a nonflat energy distribution. [Wang–Xie, Proposition 4.2](https://arxiv.org/html/2611.01741v2#S4)

## 8. A constraint that excludes the near-extremizer

The next moment can be written down without another boundary derivative. Set $\sigma=v-p^2$, with $0\le\sigma\le1$, and $Z=\int f\sigma=\int f(rp-p^2)$. Multiply the signed matrix identity (5) by $BA_j$, sum and take the real part of the trace. Cyclicity gives

$$
 \int fr\,\operatorname{Re}\langle A_\theta w,Bw\rangle
                      =\kappa\operatorname{Tr}B^2=\int f\langle w,B^2w\rangle .
$$

Since $0\le B\le I$, $\|(B-v)w\|\le1/2$ by the variance bound on $[0,1]$. If $\mathcal A w=(A_jw)_j$, then $\|\mathcal A\|\le1$ and $\|(\mathcal A-p\theta)w\|^2=\sigma$. Thus
$\|(B-p^2)w\|\le(1+|p|)\sqrt{\sigma}$, by writing $B-p^2=\mathcal A^*(\mathcal A-p\theta)+p(A_\theta-p)$. These estimates give

$$
 |\operatorname{Re}\langle A_\theta w,Bw\rangle-p^3|
       \le \tfrac12\sqrt{\sigma}+\sigma,\qquad
 0\le\langle w,B^2w\rangle-p^4\le 6\sigma .
$$

For the latter bound expand $(B-p^2)^2$ and use $v-p^2=\sigma$. Since $\sigma\le\sqrt{\sigma}$, Cauchy–Schwarz proves

$$
 \boxed{\quad \left|\int f(rp^3-p^4)\right|
           \le \tfrac32\sqrt{Z\int tf}+6Z .\quad}                               \tag{10}
$$

A sharper version can use the same coefficient data. Since $\|(B-v)w\|\le\|(B-p^2)w\|\le2\sqrt{\sigma}$, the first pointwise error is also bounded by $3\sigma$. Multiplying the third matrix identity in (5) by $B$ gives $\int ftv=\kappa\operatorname{Tr}(HB)\le\kappa\operatorname{Tr}B=\int frp$. Hence $L'=\int f(rp-tp^2)\ge\int ft\sigma\ge0$. Another Cauchy–Schwarz estimate now gives

$$
 \left|\int f(rp^3-p^4)\right| \le 3\sqrt{ZL'}+6Z .                     \tag{11}
$$

For any $s>0$ the right side is at most $\tfrac32(sZ+L'/s)+6Z$. This supplies two directly usable linear moment constraints at each chosen $s$.

The certified planar witness has $Z=0$ and a strictly negative fourth-moment residual. It therefore fails (10). This is a concrete constraint to impose in Round 2. A larger uniform coefficient from (10) or (11) would require a new optimization certificate.

## 9. Other routes and falsification

* Speciel's factor and the September moment both favor a smaller spectral mean. Merely combining those two scalar inequalities leaves $2/3$ admissible at a flat cluster. For example take normalized mass $3/2$, energy mean one, and the September cap $\min(1,1/t)$ in two dimensions. Filling it inward gives a mean strictly below one, since the saturation value $y=\exp(1/2)$ has $y-1/2<3/2$. Moving some occupied mass farther out realizes mean one. The actual disjoint-disk example prohibits a general bound that forces the spectral mean away from one.
* The finite-cutoff trace estimate has smaller weights on the known low commutator diagonals and an upper bound involving unknown higher eigenvalues. Positivity alone gives no quantitative tail lower bound. Higher holomorphic multipliers introduce the position-dependent factor $|(z^m)'|^2$. We obtained no independent volume-only gain this way.
* A planar slice controls only two derivatives. In higher dimensions $4\|\partial_{\bar z}u\|^2=\|\partial_1u\|^2+\|\partial_2u\|^2$ on zero-trace functions, and the remaining energy is needed for Speciel's unitary representation. Applying the planar trace proof verbatim therefore fails. Slicing an arbitrary domain does not produce a direct sum of its slice Laplacians. Product-domain lifting alone does not give the requested general-domain counting inequality.
* The verification enumerates rectangular spectra, including aspect ratio 100, and Bessel spectra for disks, higher-dimensional balls, three annuli and disconnected unions. It checks Weyl ratios, Li–Yau, Yang, and the planar trace bound at every tested prefix. Across 69,893 index checks, the smallest observed ratio was about 1.06341237, on a non-square box. Root finding in these domain examples is a floating-point stress test. The coefficient certificates in §6 are independent of these tests.
* Random disjoint-ball spectra are genuine Dirichlet spectra. Separate negative controls generate clustered abstract prefixes that satisfy the older Yang, September Bessel-moment and planar scalar trace bounds. These abstract prefixes can violate the new coefficient because they lack a compatible Dirichlet projector. Finally the verifier checks (7) at 800 frequencies using exact separated rectangle formulas and independently integrates the signed first-moment matrix on an interval.

The proof and its certificates have been checked in this workspace. They have not undergone independent referee review.
