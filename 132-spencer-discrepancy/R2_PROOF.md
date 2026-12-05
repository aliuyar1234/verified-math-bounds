# A uniform discrepancy bound of 2.833771 for square real matrices

For every \(A\in[-1,1]^{n\times n}\), \(n\ge1\), some \(e\in\{-1,1\}^n\) satisfies
\[
 \|Ae\|_\infty\le\min\{K_{\rm all}\sqrt n,\ K_\infty\sqrt n+0.213\},
\]
where the coefficients of this certificate satisfy
\[
 2.833770982076<K_{\rm all}<2.833770982077,\qquad
 2.833182148663<K_\infty<2.833182148664.
\]
The bound without an additive term improves R1 by more than \(0.10047\). The two new coefficients differ by less than \(0.000589\). The requested \(2.70\) threshold remains open here.

| Source | Reported coefficient | Scope |
|---|---:|---|
| Spencer | 5.32 | Original discrepancy bound, commonly rounded to six |
| Belshaw | 5.199 | Reoptimization of Spencer’s method |
| Pesenti–Vladu, corrected Theorem 4.5 | 4.1 | Algorithmic, with an additive \(O(1)\) |
| Schmidt, reported by Belshaw | 3.65* | Unpublished, partly based on personal communication |
| R1 | 2.844974 / 2.934247 | Leading term with additive 1.681 / all dimensions |
| R2 | **2.833183 / 2.833771** | Leading term with additive 0.213 / all dimensions |

The historical numbers follow the problem register. The corrected paper states the additive term explicitly. R1 and R2 are local computer-assisted existence proofs. The \(8\times8\) Hamming example gives the independent lower bound \(5/\sqrt8\) on the universal constant. [Problem register](https://github.com/teorth/optimizationproblems/blob/main/constants/10c.md) · [Pesenti–Vladu, Theorem 4.5](https://arxiv.org/html/2211.05509v2)

The proof has three stages. An even heat polynomial controls both signs of each row while the first coordinates move away from zero. A regularized maximum controls the remaining motion across cube faces. At the end, independent biased signs round every coordinate. The proof charges the error of a row according to the probability that it is the worst row after rounding. All decimal inputs below are exact rationals.

## 1. Two choices of parameters

Write \(s=n-\|x\|_2^2\) for the residual squared length of \(x\in[-1,1]^n\). Let \(q=0.81,\ r=\sqrt q=0.9,\ h=0.0009,\ b_*=2.368,\ c=2.385\). Both branches use the wall \(|(Ax)_i|\le b_*\sqrt n\) in the first stage. Define \(Q(y)=\sum_j a_j(y/b_*)^{2j}\). Unlisted coefficients vanish.

| Branch | \(B,V,Z\) | \(a_0,a_1,a_2,a_6,a_{10}\) | \(s_0,s_1,\eta\) | \(D\) |
|---|---|---|---|---:|
| A | 1.479, 3.10, 1.2906 | .278325, 4.65895, 3.22584, 26.957, 194.52 | 5.855, 18.161, 1.491 | .213 |
| B | 1.4544, 2.74, 1.2706 | .281465, 4.58925, 3.18975, 26.597, 191.88 | 5.628, 15.216, 1.337 | −.007 |

Define the heat polynomial \(Q_v(y)=\sum_{j\ge0}v^jQ^{(2j)}(y)/(2^j j!)\). Direct differentiation gives \(2\partial_v Q_v=Q_v''\). All its even monomial coefficients are nonnegative for \(v\ge0\). Write
\[
 v_n=\frac{(1-q-1/n)(q+1/n)}{q-h},\qquad v_\infty=\frac{(1-q)q}{q-h}.
\]
The main estimate for each branch \(i\) is
\[
 \frac{\operatorname{disc}(A)}{\sqrt n}\le F_i(n)
 =c+Q_{v_n}(0)+\frac{D_i}{\sqrt n}-\frac{V_i}{r n},\qquad n\ge24. \tag{1}
\]
In particular \(K_\infty=c+Q^A_{v_\infty}(0)\) is rational. The exact universal coefficient here is \(K_{\rm all}=F_B(116177)\).

## 2. The scalar certificate on a continuum of thresholds

Use the following \(f\) for each row sign in the middle stage. Put
\[
 b(z)=2zf'(z)-f(z),\qquad w(z)=\max_{\text{one-sided}}\frac1{-f''(z)} .
\]
We need \(b>0\) and, for all \(z,\rho>0\),
\[
 \min\{w(z),\rho\}\le(1-\theta)b(z)+\theta\rho z,\qquad
 \theta=\begin{cases}
 0&\rho\le B,\\
 (\rho-B)/(Z\rho-B)&B<\rho<V,\\
 1&\rho\ge V .
 \end{cases} \tag{2}
\]
At either transition the adjacent interior formula works as well.

Here is a rational construction. Let \(L\) be the lower integer-square-root enclosure of \(\sqrt{BV}\) on the grid \(10^{-15}\mathbb Z\), and set \(T=V+(V+B-2L)/(Z-1)\). Start at \(v=1,\ G=T+2/V,\ p=T+1/V\). At each step write \(b_v=2vp-G\) and \(\Delta=2^{\lfloor\log_2 v\rfloor}/1000\). Choose a lower bound \(C\) on
\[
 \min\left(Vv,\ b_v,\ \min_{B\le\rho\le V}
       \frac{\rho[(Z-1)b_v+(\rho-B)v]}{Z\rho-B}\right).
\]
For the last minimum set \(X=Z\rho-B\), \(E=(Z-1)B(Zb_v-Bv)\). Its expression is
\([vX+(2-Z)Bv+Z(Z-1)b_v+E/X]/Z^2\).
Use the appropriate endpoint if \(E\le v[(Z-1)B]^2\) or \(E\ge v[ZV-B]^2\). Otherwise replace the optimized first and last terms by twice the lower \(10^{-15}\)-grid enclosure of \(\sqrt{vE}\). Set \(g=2^{-40}\lceil2^{40}/C\rceil\). The prospective next triple is
\[
 (v+\Delta,\ G+p\Delta-g\Delta^2/2,\ p-g\Delta).
\]
Stop before the first step decreasing \(2vp-G\). Retain the preceding quadratic cells. At the final triple put \(a=B/(2vp-G)\), \(U=av\), and \(p_U=p\). On the cells set \(f(z)=aG(z/a)\). Extend it by
\[
 f(0)=0,\qquad
 f(z)=z[T+2/V+\log(a/z)/V]\quad(0<z\le a),\qquad
 f(z)=2p_U\sqrt{Uz}-B\quad(z\ge U). \tag{3}
\]
The verifier checks both joins, positive slopes and curvatures, \(U\ge Z>1\), and \(aV\le B\). Thus \(f\) is increasing, strictly concave, \(C^1\) on the open half-line, and \(f'(0+)=\infty\).

On the logarithmic prefix \(w=Vz\), \(b=z[T+\log(a/z)/V]\). On each quadratic cell the checker verifies \(w\le\min(B,b,Vz)\) and, at both endpoints \(z\),
\[
 z\rho^2+[(Z-1)b-Bz-Zw]\rho+Bw\ge0\qquad (B\le\rho\le V). \tag{4}
\]
This only requires testing the vertex of a convex quadratic clipped to \([B,V]\). For each fixed \(\rho\), the right side of the desired mixed bound is concave in \(z\) on a cell, so endpoints suffice. The prefix uses (4) with \(z=1,b=T,w=V\), and scaling. On the tail \(b=B\) and \(z\ge Z\). On the middle band \((1-\theta)B+\theta\rho Z=\rho\), and the other two regimes follow from \(b=B\) and \(z\ge1\). These arguments verify both curvatures at every join. They prove (2) with 8,875 cells for A and 6,236 for B. There is no discretization of \(\rho\).

## 3. Face descent and the paired spectral bound

Write \(M=(A;-A)\), and let \(y=Mx\). For \(d>0\), define
\[
 P(y,d)=\max_{p\in\Delta_{2n}}\left\{\langle p,y\rangle+
 d^{-1/2}\sum_j f(dp_j)\right\}.
\]
Strict concavity and \(f'(0+)=\infty\) make the maximizer unique and interior. Compactness gives continuity of that maximizer. With \(z_j=dp_j\), its first-order equations and envelope derivatives are
\[
 y_j+\sqrt d\,f'(z_j)=\lambda,\qquad
 P_y=p,\qquad 2d^{3/2}P_d=S_b:=\sum_j b(z_j).
\]
For the derivatives, upper and lower difference quotients come from evaluating the objective at the old and new optimizers.

At fixed \(d\) an increment \(tu\) in \(y\) has linear term \(t\langle p,u\rangle\) and upper quadratic term
\[
 \frac{t^2}{2d^{3/2}}\left[\sum_j w_j u_j^2
       -\frac{(\sum_j w_j u_j)^2}{\sum_j w_j}\right]+o(t^2). \tag{5}
\]
Indeed, near \(p_j\), integrating the one-sided curvatures gives an upper quadratic support for the regularizer with second derivative \(-d^{3/2}/(w_j+\delta)\), for every \(\delta>0\) on a sufficiently small neighborhood. The perturbed optimizer stays in these neighborhoods. For its displacement \(e\) the linear terms in the old objective cancel by \(\sum e_j=0\). Complete squares in \(\sum(tu_je_j-d^{3/2}e_j^2/[2(w_j+\delta)])\) under this same constraint, then let \(\delta\downarrow0\) in the upper second difference. At smooth points this is the exact Hessian. The correction vanishes for balanced opposite weights and opposite increments.

Suppose \(k\) coordinates are free and choose a \((k-1)\)-dimensional subspace of their coordinate span perpendicular to \(x\); write \(\ell=k-1\). The projected unsigned rows \(r_i\) have squared norms at most \(k\). Pair their weights \(W_i=w_{i,+}+w_{i,-}\). If \(d\le\ell\), (2) and subadditivity of the cap imply
\[
 \sum_{i=1}^n\min(W_i,\rho)\le\ell\rho
 \quad\text{both for }\rho=S_b/\ell\text{ and for }\rho=V.
\]
At either threshold fewer than \(\ell\) weights exceed it. Equality in the count would leave another strictly positive capped weight since \(n>\ell\). Discard the \(j\) heavy row directions. The remaining trace on their orthogonal complement is at most \(k(\ell-j)\rho\), in dimension at least \(\ell-j\). Thus the least eigenvalue \(\Lambda\) of the original paired form satisfies
\[
 \Lambda\le \frac{k}{k-1}S_b,\qquad \Lambda\le kV,\qquad
 \Lambda\le S_b+V. \tag{6}
\]
The last statement adds \((k-1)/k\) times the first inequality and \(1/k\) times the second. Dropping the nonpositive correction in (5) permits direct use of (6).

Write \(E=\|x\|^2\). Since \(s=n-E=\sum_j(1-x_j^2)\le k\), the usual clock \(d=s-1\) meets \(d\le k-1\). Starting at any point with \(s\ge s_1\), there is a point at \(s=s_1\) with no larger value of \(P(Mx,d)-V/\sqrt d\). To see this, minimize that expression minus \(\epsilon E\) on the compact set \(s\ge s_1\). At a minimizer with \(s>s_1\), choose the unit least-eigenvalue direction in (6). Both signs of the perturbation have \(E\) increased by \(t^2\). They are feasible for small \(t\). Averaging (5) cancels the linear term. The change of \(d\) subtracts \(S_b t^2/(2d^{3/2})+o(t^2)\), by continuity of \(P_d\) even as \(y\) moves. The derivative of \(-V/\sqrt d\) cancels the remaining upper term. The strict decrease from \(-\epsilon E\) contradicts minimality. Compactness at \(s_1\) yields the claim on taking \(\epsilon\downarrow0\).

On \([s_0,s_1]\) switch to the clock
\[
 d(s)=s_1-1-\int_s^{s_1}\frac{\lceil u\rceil}{\lceil u\rceil-1}\,du,\qquad d_*=d(s_0).
 \tag{7}
\]
The integral is a finite rational sum at rational endpoints. Its integrand is at least one, so \(d(s)\le s-1\), and the checker verifies \(d_*>0\). There is an endpoint at \(s_0\) with \(P\) no greater than its value at the starting point at \(s_1\). Minimize \(P-\epsilon E\) on \(s_0\le s\le s_1\). In the preceding symmetric perturbation the left derivative of \(d\) at \(s\) is \(m/(m-1)\) with \(m=\lceil s\rceil\), including at integer \(s\). Since \(k\ge m\), this derivative is at least \(k/(k-1)\). The first inequality of (6) pays all of (5). This also rules out a minimizer at the upper boundary \(s_1\), where the perturbations head into the allowed interval. At the end of (7), starting at any middle-stage point \(x_1\) with \(d=qn\), we have obtained \(x_*\) satisfying
\[
 P(Mx_*,d_*)\le P(Mx_1,qn)-V/\sqrt{qn}+V/\sqrt{s_1-1}. \tag{8}
\]

## 4. The initial even heat polynomial

For fixed \(f\) let \(g(v)=\sup_{z\ge0}[f(z)-vz]\), \(v>0\). A scalar dual test at any \(\lambda>\max y_j\) gives
\[
 P(y,d)\le \lambda+d^{-1/2}\sum_j g((\lambda-y_j)/\sqrt d).
\]
This follows by subtracting \(\lambda\sum p_j\) inside the objective. For each of our two polynomials the exact checker proves
\[
 Q(u)\ge \{g((c-u)/r)+g((c+u)/r)\}/r,\quad |u|\le b_*,
 \qquad
 Q_{v_\infty}(0)-Q(0)<h[Q(b_*)-Q(0)]. \tag{9}
\]
On a quadratic cell the dual atom is \(f(z)-zv+(f'(z)-v)^2/(2|f''|)\), using the left endpoint whose cell contains the optimizer. At the square-root end it is \(U p_U^2/v-B\). At the log end it is \((a/V)\exp[-V(v-f'(a))]\); the reciprocal of the degree-eight positive exponential Taylor sum gives an upper bound. The sum in (9) is even and convex. On each rational subinterval its secant is bounded by the secant of upper bounds at both endpoints. A tangent of \(Q\) at the left endpoint bounds \(Q\) below. Adaptive subdivision certifies both endpoint comparisons of those two lines. This proves (9) between sample points as well.

For \(n\ge24\) put \(E_1=n-1-qn\), \(L=(q+1/n)/(q-h)\), and \(v=L(E_1-E)/n\). Minimize
\[
 \sum_{i=1}^n Q_v((Ax)_i/\sqrt n)-\epsilon E
\]
on the cube with \(E\le E_1\) and \(|(Ax)_i|\le b_*\sqrt n\). At a minimizer the sum is at most \(nQ_{v_n}(0)+\epsilon n\) by comparison to zero. Since \(q>1/2\), \(0\le v_n\le v_\infty\). Each row costs at least \(Q(0)\), and each row on either wall costs at least \(Q(b_*)\). By the strict inequality in (9), for sufficiently small \(\epsilon\) at most \(hn\) rows lie on walls. A row can lie on only one of its two walls.

If \(E<E_1\), restrict free-coordinate perturbations to be perpendicular to \(x\) and to the wall rows. With \(k\ge n-E\ge qn+1\), their space has dimension at least \(k-1-hn>0\). On this space the trace of the row quadratic form with weights \(Q_v''((Ax)_i/\sqrt n)\ge0\) is at most \(k\sum_i Q_v''\). Some unit direction has curvature at most \(L\sum_i Q_v''\) since \(k/(k-1-hn)\le L\). Along the two signs of this direction the energy increased by \(t^2\) changes \(v\) by \(-Lt^2/n\). The curvature term carries \(1/n\) from the row normalization. The identity \(2\partial_vQ_v=Q_v''\) cancels it in the average, leaving the strict decrease from \(-\epsilon E\). All formerly inactive walls and cube constraints remain feasible for small \(t\). This contradicts minimality.

It follows by compactness that there is \(x_1\) at \(E=E_1\) with \(\sum_i Q((Ax_1)_i/\sqrt n)\le nQ_{v_n}(0)\) and all walls respected. Using (9) in the dual test with \(\lambda=c\sqrt n\) gives
\[
 P(Mx_1,qn)\le\sqrt n\,[c+Q_{v_n}(0)]. \tag{10}
\]
Thus the early potential depends explicitly on both absolute row score and remaining time. For branch A the stationary origin price \(2f(1/2)\) exceeds \(2.83733\), whereas (10) has limiting coefficient below \(2.833183\).

## 5. Rounding with a separate price for each row probability

At \(x_*\), choose signs \(e_j\) independently, with mean
\[
 u(x_j)=\frac{x_j(15+\eta^2x_j^2)(15+6\eta^2)}
                  {(15+6\eta^2x_j^2)(15+\eta^2)} .
\]
This odd function takes values in \([-1,1]\) and fixes the endpoints. Write \(s=s_0\). For the following 17 temperatures \(\lambda_i\), the two rows of the table specify \(10^6 c_i\).

| \(\lambda_i\) | .02 | .1 | .2 | .3 | .4 | .5 | .65 | .8 | 1 | 1.15 | 1.25 | 1.35 | 1.45 | 1.55 | 1.65 | 1.75 | 1.9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| A | 6900 | 35660 | 74100 | 115280 | 159170 | 205780 | 280860 | 362390 | 481950 | 580870 | 652030 | 728250 | 810960 | 903820 | 1243100 | 1668550 | 2511150 |
| B | 6290 | 32830 | 68770 | 107440 | 148950 | 193350 | 265560 | 344960 | 463560 | 564230 | 638800 | 722100 | 902850 | 1234250 | 1650100 | 2169100 | 3192300 |

The following two certified scalar inequalities are sufficient:
\[
 \mathbb E e^{\lambda_i v(e_j-x_j)}\le \exp[c_i(1-x_j^2)]
       \quad(-1\le x_j,v\le1),                                      \tag{11}
\]
\[
 \frac{V}{\sqrt{s_1-1}}+
 \min_i\frac{s_0c_i+\log(1/p)}{\lambda_i}
 -\frac{f(d_*p)}{\sqrt{d_*}\,p}<D
       \quad(0<p\le1).                                              \tag{12}
\]
To prove their implication, break ties deterministically and let \(I\) be the maximizing signed row of \(Me\). Put \(p_i=\Pr(I=i)\). For any row \(i\) of positive probability, write \(\Delta_i=(M(e-x_*))_i\). Independence and (11) give \(\mathbb E e^{\lambda_j\Delta_i}\le e^{s_0c_j}\). Conditional Jensen and nonnegativity give
\[
  p_i\exp(\lambda_j\mathbb E[\Delta_i\mid I=i])
       \le \mathbb E e^{\lambda_j\Delta_i}.
\]
Minimize the resulting upper bound over \(j\) separately for each \(i\). Multiply (12) by \(p_i\) and sum. In the definition of \(P(Mx_*,d_*)\) test exactly this distribution \(p\). We obtain
\[
 \operatorname{disc}(A)\le \mathbb E\|Ae\|_\infty
 < P(Mx_*,d_*) + D-V/\sqrt{s_1-1}.                                \tag{13}
\]
Here \(D\) includes the correction from changing the clock; it can be negative. Combining (8), (10) and (13) proves (1).

**Verification of (11).** Convexity in \(v\) reduces it to \(v=\sigma=\pm1\), and reflection reduces to \(x_j=x\in[0,1]\). Put \(t=1-x\); write \(u=N/H\) with the positive polynomial denominator displayed above. The checker verifies \(N\ge0\), \(H>0\) (also immediate from its formula), and \(R=(H-N)/t\ge0\) on this interval. At \(t=0\) the moment inequality is equality. For \(t>0\), rearrangement of the exact two-point expectation gives the equivalent inequality
\[
 H\,\frac{\exp[tL(t)]-1}{t}
 \ \ge\ \tfrac12 R\,[\exp(-2\sigma\lambda_i)-1],\qquad
 L(t)=c_i(2-t)-\sigma\lambda_i .
\]
Replace the expression on the left by its degree-25 exponential Taylor polynomial before division by \(t\). This substitution gives a lower bound for either sign of \(tL(t)\) by Taylor’s remainder. Replace the exponential on the right by a rational upper bound. The resulting univariate polynomial inequality is checked on \([0,1]\) in the Bernstein basis. For a degree-\(d\) power polynomial with coefficients \(a_k\), the Bernstein coefficients are \(\sum_{k\le j}a_k\binom jk/\binom dk\). Nonnegative coefficients suffice because the Bernstein basis is nonnegative. Subdivision at \(1/2\) by repeated adjacent averages gives the coefficients on each half, by the binomial identity. The verifier accepts a node only once every coefficient is nonnegative.

**Verification of (12).** Concavity and \(f(0)=0\) make \(f(d_*p)/p\) nonincreasing. On a closed probability interval use the entropy at the smaller endpoint and the regularizer price at the larger. Bisect dyadic intervals as needed. For \(p\le 2^{-80}\), the exact prefix in (3) makes the regularizer price affine in \(\log(1/p)\) with slope \(\sqrt{d_*}/V\). The last temperature has \(1/\lambda_{17}\le\sqrt{d_*}/V\), so its comparison at \(2^{-80}\) covers this entire final interval. The certified clocks end at \(d_*=70083509/19144125\) and \(160854389/45045000\), respectively. The checks use 675 and 5,869 finite probability intervals. No sampled optimizer or numerical integrator enters either terminal claim.

For exact elementary function enclosures, a scaled integer square root brackets \(\sqrt{x}\). Positive exponentials use a Taylor sum with a geometric remainder, with reciprocation for negative arguments. Logarithms reduce by powers of two to \([1,2]\). For \(t=(x-1)/(x+1)\), the lower sum \(2\sum_{j=0}^{20} t^{2j+1}/(2j+1)\) has error at most \(2t^{43}/[43(1-t^2)]\). Outward rounding in these steps uses integers and rational arithmetic.

## 6. All dimensions and the exact bottleneck

For \(1\le n<24\) use the signed-cube count at \(T=(14/5)\sqrt n\). A one-sided bad halfspace has diameter at most \(d=n-\lfloor T\rfloor-1\), since for two bad signs \(u,v\) one has \(2T<a\cdot(u+v)\le2(n-\operatorname{dist}(u,v))\). Its cardinality is at most
\[
 J(n,d)=2^e\sum_{i=0}^{(d-e)/2}\binom{n-e}{i},\qquad e=d\bmod 2,
\]
with value zero for \(d<0\).

For completeness, orient and sort the row coefficients to be nonnegative and increasing. A bad sign vector, encoded by its negative coordinates, belongs to a downwards closed and left-compressed family. Any two sets have union size at most \(d\) by deleting their intersection from one and using the diameter bound. Slice on the last coordinate. The slice omitting \(n\) has union bound \(d\). In the slice containing \(n\), after removing \(n\) the union bound is \(d-2\). Otherwise two sets would have union size \(d-1\) after removal, and replacing \(n\) in one original set by a missing smaller coordinate gives union size \(d+1\). If \(d=n-1\), antipodal pairing gives \(J(n,n-1)=2^{n-1}\). For \(0\le d<n-1\), the induction follows from Pascal’s identity \(J(n-1,d)+J(n-1,d-2)=J(n,d)\). The empty and unrestricted families give the boundary cases. Exact binomial sums give \(2nJ(n,d)<2^n\) throughout the stated small range, so at least one signing avoids both tails of every row. [Kleitman’s diameter theorem](https://doi.org/10.1016/S0021-9800(66)80027-3)

For \(n\ge24\) both branches are feasible. Use \(x=n^{-1/2}\) in this paragraph only. Then \(v_n=v_\infty-a x^2-b x^4\), \(a=(2q-1)/(q-h)>0,\ b=1/(q-h)>0\). Branch B increases with \(n\) throughout this range because \(D_B<0\). Branch A decreases with \(n\) for \(n\ge10000\). Indeed, writing \(J(v)=Q^A_v(0)\), its derivative with respect to \(x\) is at least
\[
 D_A-2V_A x/r-J'(v_\infty)(2ax+4bx^3)>0
 \qquad(0\le x\le 1/100).
\]
The right endpoint suffices for the last rational check. The branches cross between 116177 and 116178. Rational square-root enclosures prove \(F_B(116177)>F_A(116178)\); the preceding monotonicities bound all other dimensions, including \(24\le n<10000\) via B. Thus the exact peak of this certificate occurs at \(n=116177\). R1’s peak at \(n=266\) disappears. No extremal matrix at either index follows from these envelope calculations.

## Exact bottleneck / theoretical floor for R3

**Pairing and the common multiplier.** The paired test proposed for a *single separable profile* has exactly the same feasible profiles as (2) when its mixing parameter is unrestricted in \([0,1]\) and the test is required uniformly over common multipliers. This assertion also preserves the condition \(\theta=1\) above a fixed \(V\), if imposed on both tests. The forward direction adds (2) for the two signs and uses subadditivity of the cap. Conversely fix \(\rho\). Along any sequence \(\mu_j\to\infty\), take a subsequence on which \(\theta(\rho,\mu_j)\) converges to \(\theta_*\). For each fixed \(z>0\), choose the partner \(z_j\) from \(f'(z_j)=\mu_j-f'(z)\). It exists for sufficiently large \(j\) and tends to zero. Since \(0\le z_j f'(z_j)\le f(z_j)\to0\), the partner contributes vanishing budget and mass. The left side of the paired cap is at least \(\min(w(z),\rho)\). Taking the limit recovers (2) for this \(z\) with the same \(\theta_*\) for every \(z\). This argument applies to the uniform pointwise cap model. A certificate using the entire distribution of scores at a specified time or restricting the reachable multipliers could have a different feasible set.

**The threshold optimization that can be solved exactly.** Fix the scalar construction’s sufficient tail condition at mass \(Z\) and budget \(B\). For \(B<\rho<V\), asking the mixed right side to cover \(\rho\) forces \(\theta\ge(\rho-B)/(\rho Z-B)\). For each light cell with \(b>\rho z\), the right side decreases with \(\theta\); when \(b\le\rho z\), the separately imposed \(w\le b\) already suffices. Thus (2) chooses the best permitted mixing parameter simultaneously for every light cell in this particular tail model. Equation (4) then minimizes over the entire threshold interval exactly. These two optimizations leave the choice of the tail shape and of \((B,V,Z)\) open.

**A sharp lower bound for a relaxation of the scalar problem.** Every feasible profile above must have \(w(z)\le b(z)\) for \(0<z<1\): insert \(\rho=w(z)\) in (2). Keep the endpoint normalization and slope hypotheses on \(f\), and relax the cap to this light-mass constraint alone. Then the doubled origin price \(2f(1/2)\) is at least
\[
 r_*+1/r_*,\qquad 2r_*\exp[(1-r_*^2)/2]=1,\quad r_*>1 .
\]
This floor lies strictly between \(2.4420\) and \(2.4421\). To prove it, let \(s_1=f'(1)>0\), and write \(g(s)=f(z)-sz\) at \(s=f'(z)\), \(0<z\le1\). On smooth intervals \(g'=-z,\ g''=w\), and \(b=-sg'-g\). Hence \((g'+sg)'\le0\) on \(s>s_1\), with continuous matching at joins. As \(s\to\infty\), \(g'\to0\) and \(sg\ge0\), so \(g'+sg\ge0\). In particular \(s_1g(s_1)\ge1\) and \(g(s)e^{s^2/2}\ge e^{s_1^2/2}/s_1\ge\sqrt e\). At \(s=f'(1/2)\) this gives \(2f(1/2)\ge s+2\exp[(1-s^2)/2]\). Minimizing the last expression for \(s\ge0\) gives the displayed root: its larger stationary point is the local minimum, and the endpoint \(s=0\) is larger (already the value at \(s=2\) is less than the endpoint). The bracket and comparison follow by rational exponential enclosures.

The relaxation attains this value if the limiting curvature at \(z=1\) is allowed. Take \(g(s)=\exp[(1-s^2)/2]\) for \(s\ge1\) and \(g(s)=1/s\) for \(0<s\le1\); set \(f(z)=\inf_{s>0}[g(s)+sz]\). The pieces join with equal first derivatives, convexity holds on each piece, and the light constraint holds with equality. The large-mass constraints of (2) were dropped in deriving this floor. The infimum of the full stationary cap model, including optimization over arbitrary \(\theta(\rho)\), remains unresolved. The certified stationary branch A gives an upper bound below \(2.837335\) for that infimum.

**Two-dimensional potentials.** For the genuinely nonseparable perspective \(F(\zeta,u)=f(\zeta)+\zeta h(u/\zeta)\), the interior quadratic weight is \(v^2w(\zeta)+\zeta/[-h''(v)]\) and the budget is \(b(\zeta)+\zeta h(v)\), where \(v=u/\zeta\). The inverse Hessian, or direct elimination of the signed mass before the row mass, gives this formula. At a smooth interior point the full inverse-Hessian entry already includes the adjustment in row mass. Eliminating the single common multiplier across all rows subtracts a positive-semidefinite term as in (5). A finite collocation search alternating curvature, cap and sign-shape constraints for this perspective family gave a trial objective around 2.90. This is exploratory; it supplies neither a feasible continuum certificate nor a lower bound. Independently optimizing fixed-wall stopped heat and a time-dependent heat equation with fractional row discards also did not produce a certified coefficient below (1).

Two special cases can be excluded rigorously for **both** certified radial profiles \(f\). With binary-entropy smoothing \(h(v)=a H((1+v)/2)\), \(H(p)=-p\log p-(1-p)\log(1-p)\), the signed conjugate is \(a\log(2\cosh(y/a))\). At \(v=0,\ \zeta=0.99\), setting the cap to the curvature forces \(1/a\le b(\zeta)/\zeta+a\log2\), because \(\zeta<1\). The right side at \(a=0.55\) is strictly below \(1/0.55\); hence \(a>0.55\) and the origin price \(f(1)+a\log2\) exceeds \(2.868\). With quadratic smoothing \(h(v)=a(1-v^2)/2\), sending \(v\uparrow1\) at the same mass gives \(a\ge\zeta/[b(\zeta)-w(\zeta)]>2800\). The checker verifies these witnesses on the actual quadratic cells. Changing the radial profile, allowing time dependence, or imposing additional restrictions on reachable states changes the optimization problem.

Another candidate admits an analytic obstruction. For \(F=f(\sqrt{\zeta^2-u^2})\) write \(z=\sqrt{\zeta^2-u^2}\), \(C=\zeta/z\), with \(c=Cf'(z)\) the dimensionless multiplier. The dual atom is \(g(\sqrt{c^2-y^2})\), where \(y\) is the dimensionless score. Its score curvature is \(w(z)(C^2-1)+(z/f'(z))C^2\); the radial budget is \(b(z)\). Hold \(\zeta=1/2\) and send \(z\downarrow0\) on (3). The weight diverges and the budget tends to zero. At \(\rho=1\) the right side of the proposed pointwise cap is at most \(\max(b(z),1/2)\). Even equal multipliers for identical pairs cannot repair this test. Joint optimization over unrestricted two-dimensional or time-dependent potentials remains open.

The largest certified finite-size improvement comes from (7) and (11)–(13). A separate wall for each sign in the heat stage would also change its dimension count. The current initial heat polynomial, clock and terminal moment prices form an explicit feasible construction. Their joint global optimality and the targets \(2.70,2.60,2.50\) are unresolved.

## Verification

Run the following in the track directory with Python 3.10 or later. Both scripts use the standard library.

~~~sh
python3 -B r2_cert.py
python3 -B r2_stress.py
~~~

The first script verifies the two scalar functions, all wall and heat comparisons, the terminal exponential moments and probability intervals, the small-dimension counts, the exact crossing, and the relaxation floor. The second exercises the face and wall eigenvalue inequalities, the common-multiplier and rank-one formulas, near-boundary and unbiased coordinates, biased rounding atoms, and complete signings of dense, sparse, repeated, block, Hadamard and Hamming matrices. Independent mathematical review of R2 is pending.
