# Track 160 · Minimum modulus of a distinct covering system

## Result and provenance

A distinct covering system is a finite list of residue classes, one per positive modulus, whose union is all of the integers. Write \(m\) for its smallest modulus. All the upper bounds below allow arbitrary prime powers and arbitrary residues.

**The December 2026 benchmark differs from the assignment.** Hough settled the existence of an absolute upper bound in 2015. BBMST proved \(m<616000\) in 2022. On November 11, 2026, Dai, Li, Li and Yi stated \(m<14000\) as Theorem 1.3(i) and separately reported \(m\le13278\) in Remark 1.4. The authors make their computation files available upon request. The supplied arXiv source shows the first twelve of 6,360 middle-stage schedule values. This report does not reconstruct their unpublished refinement. [Hough](https://annals.math.princeton.edu/2015/181-1/p06) · [BBMST, §8](https://arxiv.org/abs/1811.03547) · [Dai–Li–Li–Yi, theorem, remark and Appendix A](https://arxiv.org/html/2611.15110v1).

**Independent R1 theorem. Every finite distinct covering system of the integers has a modulus at most 13,809.** If all moduli are at least 13,810, the verifier bounds total charged mass by

\[
 \frac{18\,012\,557\,666\,933\,475}{18\,014\,398\,509\,481\,984}<1.
\]

The guaranteed uncharged mass in the final proof measure is at least \(1\,840\,842\,548\,509/2^{54}\). This is a general-system upper bound. It improves the integer upper bound in BBMST by 602,190 and the formal upper bound 13,999 in the November theorem by 190. The separately reported 13,278 is still 531 smaller. The scalar and joint comparison principles are credited to Dai, Li, Li and Yi. The local certificate, its arithmetic recurrences and the schedule obstruction below were produced for this track.

There are two distinct numerical claims. The standalone calculation regenerates its stage estimates from the definitions. The short perturbation proof uses the larger paper's displayed numerical estimates as inputs. Neither calculation establishes a new all-time record.

## Exact accounting at the successful cutoff

Every integer in this table is a numerator with denominator \(2^{54}\). A minus sign denotes a proved lower bound for a saving. These contributions add to the final rational certificate at the same fixed cutoff and schedule.

| Term | Signed numerator | Approximate mass |
|---|---:|---:|
| Prime stages through 23 | +1,787,611,417,726,438 | +0.099232368 |
| Unrestricted scalar positive-part bound for remaining finite primes | +38,699,013,339,969,896 | +2.148226782 |
| Exclusions from divisors of the initial smooth integer | −21,184,331,359,611,455 | −1.175966622 |
| Additional exclusions by equal allocation among active primes | −1,039,758,928,412,457 | −0.057718215 |
| Extra saving from tracking the joint product and excluded divisor count | −22,445,078,145,324 | −0.001245952 |
| Smaller conditional multipliers at primes through 499 | −188,548,172,601,037 | −0.010466526 |
| Smaller conditional multipliers at primes 503 through 63,541 | −42,210,677,874,653 | −0.002343163 |
| Infinite tail beyond ten million | +3,227,125,882,067 | +0.000179141 |
| **Total** | **18,012,557,666,933,475** | **0.999897813** |

The cubic tail saves an additional \(24\,939\,443\,056\,094/2^{54}\) relative to the alternative BBMST quadratic reserve, already reflected in the last positive row. The largest saving comes from enforcing the cutoff on initial smooth divisors. Keeping track of conditional multipliers contributes another 0.01281. These mass differences are directly additive. The corresponding changes in the best possible modulus cutoff interact, and a global optimum for those numerical choices has not been established.

The default run enumerates core integers through \(10^9\) and processes all 664,579 primes through \(10^7\). The probabilities use rational caps. For the nine initial primes the numerators of \(10^4\delta_p\) are 0, 0, 0, 0, 8, 17, 48, 70, 100. From 29 through 997 the numerator is the recorded integer in `schedule_candidate.txt` multiplied by 104 and divided by 100, rounded down. Later caps use the explicit piecewise-linear integer interpolation in `certify_r1.cpp`. The `schedule_probe.cpp` importance sampler proposed the finite table. Its random draws and floating-point values are absent from the certificate. Running that optional search with arguments `950000 13950` writes a separate `schedule_proposal.txt`.

## Why optimizing the 2022 schedule alone cannot reach the current record

Here “the BBMST bounds” means the two unrestricted smooth-number majorants in §8, with their minimum-modulus cutoff, natural prime order and arbitrary stagewise choice between the first and quadratic bounds. The choice of every \(\delta_p\) is free. We give the optimizer two additional advantages at once. Set every preceding divisor distortion factor to 1 and set the current quadratic denominator \(4\delta_p(1-\delta_p)\) to 1. These can only decrease each proposed upper estimate. Discard all primes outside \([29,2000]\).

To calculate this relaxation, let \(T_q\) be independent with \(\Pr(T_q\ge e)=q^{-e}\), \(R=\prod_{q<p}q^{T_q}\), and \(Y=\tau(R)\). Define \(w_b=\sum_{j\ge1:\,bp^j<K}p^{-j}\) for \(p\)-free \(b\) having prime factors below \(p\), and \(C=\sum_b w_b\mathbf1_{b\mid R}\). The uninflated majorants are exactly the first and second moments of \(Z=Y/(p-1)-C\). This identity follows by expanding the divisor sum and using \(\Pr(b,d\mid R)=1/[b,d]\). For \(G=\mathbb E Y\), \(H=\mathbb E Y^2\),

\[
 \mathbb E Z=G/(p-1)-\sum_b w_b/b,
 \qquad \mathbb E Z^2=H/(p-1)^2-2\mathbb E[YC]/(p-1)+\sum_{b,d}w_bw_d/[b,d].
\]

The local Euler factors of \(G,H\) are \(q/(q-1)\) and \(1+(3q-1)/(q-1)^2\). Also \(\mathbb E[Y\mathbf1_{b\mid R}]=(G/b)\prod_{q^a\parallel b}(1+a(1-1/q))\). Indeed, conditioning on \(q^a\mid R\) adds \(a\) to a geometric exponent, multiplying its mean divisor count by the displayed factor. All sums involving \(w\) are finite. `quadratic_floor.py` takes the smaller of the two lower endpoints at each prime, rounds down at scale \(10^{14}\), and sums.

| Assumed minimum \(K\) | Certified lower bound on the relaxed sum |
|---:|---:|
| 13,278 | 1.17324564175337 |
| 20,000 | 1.08491925863772 |
| 30,000 | 1.00251009972752 |
| 30,368 | 1.00000345221617 |

A successful sum certificate needs a value strictly below one. This is a global obstruction for that pair of majorants in increasing prime order, even with arbitrary switching. It says nothing about the actual covered mass being greater than one. The obstruction also blocks a handoff after prime 2,000 based on a positive remaining mass from those same estimates. A different early termination theorem or different prime order is a separate question.

There is also an exact order optimization for the first nine primes. Fix their nine rational caps as in the main certificate. For a subset \(A\) of these primes let \(b(A,p)\) be the calculated initial scalar charge for placing \(p\notin A\) next, enumerating smooth integers through \(10^9\) with the primes of \(A\) in canonical order. The reference exponent law depends only on the set, so this is a valid cost after every ordering of \(A\). The recurrence \(V(\varnothing)=0,\ V(B)=\min_{p\in B}\{V(B\setminus\{p\})+b(B\setminus\{p\},p)\}\) considers every possible last prime. Induction proves global optimality over all **362,880 orders** for this rounded initial-cost objective. At \(K=13810\) its exact minimum is \(1\,787\,611\,417\,726\,438/2^{54}\), attained by increasing order. The same calculation with a smaller enumeration limit of 50,000 also picked increasing order at \(K=13278\). This answers the order question for the fixed initial scalar objective. It leaves open a reordering across the core boundary or an order-dependent change to the later joint corrections.

For fixed switches with first-moment stages assigned zero distortion, the original finite quadratic scheduling problem also has a convex formulation. Put \(x_p=\log c_p\), \(c_p=(1-\delta_p)^{-1}\). Each LCM weight is a positive coefficient times \(\exp(\sum_{q\mid d}x_q)\). A quadratic-stage term multiplies this by \(c_p^2/[4(c_p-1)]\). Its log has second derivative \(e^{x_p}/(e^{x_p}-1)^2>0\). Sums of these positive log-convex terms are log-convex by Hölder's inequality. This explains why better numerical tuning is possible in principle while the lower bounds above still apply.

## Finite distortion sieve and scalar comparison

Use the CRT coordinates of the finite LCM and expose primes in increasing order. One may insert unused prime coordinates. At stage \(p\) let \(\alpha\) be the fraction of a fibre covered by progressions with largest prime \(p\). Take \(c_p=(1-\delta_p)^{-1}\), \(0\le\delta_p\le1/2\), and \(g_p(z)=c_p(z-\delta_p)_+\). Transfer mass from the covered part to the uncovered part until either the covered part is empty of mass or the uncovered density reaches \(c_p\) times its old density. Each old fibre retains its mass. The covered mass inside it becomes exactly \(g_p(\alpha)\), including at \(\alpha=0,1\). Earlier events retain their probabilities. A sum of stage charges below one therefore leaves an uncovered residue class.

A modulus \(u p^e\) can charge at most \(p^{-e}\) on the old residue class modulo \(u\). For a convex increasing test of the sum of these indicators one can replace the old residues by independent prime exponents with

\[
 \Pr(T_q\ge e)=c_q/q^e,\quad e\ge1,\qquad R_{<p}=\prod_{q<p}q^{T_q},\qquad D_q=1+T_q.
\]

For completeness, order the indicators involving one coordinate by decreasing upper bounds on their conditional probabilities. Convexity bounds the increment from the next present weight by its increment if all earlier weights were present. In the nested comparison indicators these increments telescope with exactly those probabilities. Replace coordinates from last to first, conditioning on the actual prefix and the independent comparison suffix. This proves the scalar comparison. The same proof works for a vector test with nonnegative increasing increments in every nonnegative direction. Finite truncation followed by monotone convergence covers arbitrary prime powers. Distinctness matters because each pair \((u,e)\) is allowed only once. [Dai–Li–Li–Yi, §§2–3](https://arxiv.org/html/2611.15110v1).

The complete aligned weight is

\[
 Z_p=\sum_{d\mid R_{<p}}\sum_{e\ge1:\,dp^e\ge K}p^{-e}.
\]

The local charge is bounded by \(\mathbb E g_p(Z_p)\). The earlier quadratic bound uses \((a-\delta)_+\le a^2/(4\delta)\), tight at \(a=2\delta\). In its square, the diagonal of \(p^{-e}\mathbf1_E\) is \(p^{-2e}\mathbf1_E\). Deleting it would already fail for a single progression. The computational improvement here keeps the positive part before taking the expectation.

## Counting excluded divisors

Use the nine primes through 23 as a computational block. Their distortion caps are explicit in the verifier. For each of these stages compute the full \(\mathbb E Z_p\) from the unrestricted first-moment Euler product minus the finite sum of excluded \(d p^e<K\). Subtract a lower bound for \(\mathbb E\min(Z_p,\delta_p)\) by enumerating the preceding smooth integers \(n\) through the stated limit. On each retained integer its full local weight is evaluated divisor by divisor using the geometric tail starting at the first admissible exponent. Omitted integers only reduce the subtracted term.

For \(p\ge29\), let \(n\) be the comparison integer from the first nine primes, \(H=\prod_{29\le r<p}D_r\), and \(t=\tau(n)\). For the certified cutoffs \(p^3>K\). Write \(Z=tH/(p-1)-C\), where \(C\) is the sum of excluded weights. Without the factor \(c_p\), the saving from the size cutoff is exactly

\[
 \min\{C,(tH/(p-1)-\delta_p)_+\}.
\]

Let \(D_j(n)=\#\{d\mid n: d\le j\}\), \(j_i=\lfloor(K-1)/p^i\rfloor\), and \(C_0=D_{j_1}(n)/p+D_{j_2}(n)/p^2\). The verifier first credits the preceding minimum with \(C_0\) in place of \(C\). Its distribution of \(H\) is rounded down. The sum of a clipped increasing affine function across these bins uses prefix sums of both mass and mass times the bin height. The strict cutoff \(d p^e<K\) is implemented with \(K-1\).

**Equal allocation among active primes.** Given a comparison outcome, let \(w\) count preceding primes \(r\ge29\) with \(T_r>0\), and set \(u_r=D_{\lfloor(K-1)/(pr)\rfloor}(n)/p\). The terms \(u_r\) for active \(r\) count distinct additional excluded divisors. For \(w>0\) a further valid credit is

\[
 \sum_{r\text{ active}}\min\!\left\{u_r,\frac{(2^w t/(p-1)-\delta_p-C_0)_+}{w}\right\}.
\]

Indeed \(H\ge2^w\). After crediting the core, the amount still available is the minimum of the additional excluded weight and \((tH/(p-1)-\delta_p-C_0)_+\). The displayed sum is bounded by both quantities. For each \(r\), independence computes \(\Pr(T_r>0,\,w=j)\) using the Bernoulli count of active primes other than \(r\). The verifier retains \(1\le j\le9\). Every omitted contribution is nonnegative. It uses this formula only where the divisor is actually excluded.

**Joint divisor-count table.** Dai, Li, Li and Yi also track an excluded-divisor count jointly with a rough multiplier in §6.1. Here a second bound for the same extra credit retains the active primes’ total excluded divisor count \(\Lambda=\sum_{r:\,T_r>0} D_{\lfloor j_1/r\rfloor}(n)\). Group core integers by \(t,D_{j_1}(n),D_{j_2}(n)\) and their divisibility indicators up to \(\lfloor j_1/29\rfloor\). The latter determine every increment of \(\Lambda\). For every preceding rough prime, propagate the joint distribution of product and count with multiplier \(\min(D_r,4)\), product capped at 512, and count capped at 128. Use the exact atom probabilities for 1, 2, 3 and the full tail probability \(c_r/r^3\) for 4. Both state components are pointwise lower bounds. Integrating \(c_p\min(\Lambda/p,(tH/(p-1)-\delta_p-C_0)_+)\) on these states gives an additional valid lower estimate. Use the larger of this and equal allocation separately at each prime. The two estimates of the same excluded weight are never added together. The reported ablation shows their difference.

## Correcting the distortion of later stages

The proof uses the published joint comparison from Dai–Li–Li–Yi, Lemmas 3.2 and 3.3. Here is its computable form and the additional bounds used by the verifier. For local comparison weight \(z\), the true conditional density multiplier is at most \(\kappa(z)=1/(1-z)\) if \(z<\delta_p\) and \(c_p\) otherwise. Write \(\Delta=c_p-\kappa\). For a future comparison cost \(F\), let \(F_v\) be its value with the current comparison exponent fixed to \(v\), keeping the preceding state fixed. Then \(B=\sum_{v\ge1}p^{-v}(F_v-F_{v-1})\) is the sensitivity of the comparison expectation to the density multiplier at \(p\). Replacing the independently inflated later-cost bound by the joint bound saves at least \(\Delta\min(B,1/c_p)\) when tested against the reference suffix. [Joint-comparison proof](https://arxiv.org/html/2611.15110v1#S3.SS2).

In more detail, the one-step upper operator is the current hinge plus the larger of the future expectation with multiplier \(\kappa\) and the reference expectation with \(\Delta/c_p\) subtracted. These branches keep the entire function increasing and directionally convex, the hypothesis needed to replace preceding congruences by nested indicators. The reference operator minus this operator is precisely the saving above. To accumulate different savings, propagate them with a common lower kernel. At \(T_p=0\) take \(1-c_p/p\). At \(T_p=v>0\) take \(\rho(p-1)/p^{v+1}\), with any \(1\le\rho\le\kappa\). Both branch kernels dominate these coefficients. Applying the same maximizing branch at two ordered suffix functions shows that their difference after a reduced step is at least the common kernel applied to their difference. Backward telescoping consequently permits adding all the displayed savings with those common prefix weights. This is the reason for using a subprobability measure in the correction and the reference probability measure in the scalar calculation. [Positive-kernel proof](https://arxiv.org/html/2611.15110v1#S3.SS3).

**A lower bound for the first increment.** Condition on the divisor count \(h\) before \(p\), let \(V=\prod_{p<r<q}D_r\), and write \(v=hV\). Adding one \(p\) column to the stage at \(q\) adds unrestricted weight \(v/(q-1)\). In units of \(1/(q-1)\), the already-excluded part is at most \(\min(v,M_0)\), and the newly excluded part at most \(M_1\), where

\[
 M_0=\lfloor(K-1)/q\rfloor+\mathbf1_{q^2<K},\quad
 M_1=\lfloor(K-1)/(pq)\rfloor+\mathbf1_{pq^2<K}.
\]

Indeed a missing first-power term weighs \(1/q\), and the possible missing second-power terms together weigh at most \(\lfloor(K-1)/q^2\rfloor/q^2\). Since \(q^3>K\) the latter is less than \(1/(q-1)\). The same calculation applies to the new column with \(K\) replaced by \(\lceil K/p\rceil\). For the true unscaled baseline \(b\) and increment \(d\ge0\), the hinge difference is exactly \(\min(d,(b+d-\delta_q)_+)\). Consequently a lower bound for the increment, in units of \(c_q/(q-1)\), is

\[
 \max\{0,\min(v-M_1,\;2v-M_1-\min(v,M_0)-\lceil(q-1)\delta_q\rceil)\}.
\]

It increases with \(v\). The early response calculation substitutes \(h2^w\) for \(v\), where \(w\) counts active intervening primes. It retains \(w\le10\), the first exponent increment with coefficient \(1/p\), and comparison states with \(h\le215\). For \(p<29\) it uses future primes from 29 through 8,000. For \(29\le p\le499\) the short part ends before 1,009. We retain only nonnegative terms.

**A backward recurrence using positive differences.** For \(p\ge29\) and subsequent \(q\ge1009\), we have \(p q>K\). No column with positive \(p\) exponent contains an excluded divisor. Enlarge the scaled exclusion of the zero column to \(M_0\) and set \(\theta_q=(q-1)\delta_q+M_0\). The first hinge difference is at least \(c_q\min(v,(2v-\theta_q)_+)/(q-1)\). Every later equal-length increment is at least the first by convexity. Summing \(p^{-j}\) therefore gives coefficient \(1/(p-1)\). Let \(D(h)\) denote the sum of these first differences over retained future primes before multiplying by that coefficient. On a backward step at \(q\),

\[
 D_{\rm previous}(h)=\mathbb E[D_{\rm next}(hD_q)]+
 \mathbf1_{q\ge1009}\frac{c_q}{q-1}\min(h,(2h-\theta_q)_+).
\]

The initial backward function beyond prime 63,541 is zero. All operators are positive and all functions increase in \(h\), so saturation gives a lower bound. The verifier strengthens the endpoint at height 4,096 by linear extrapolation from below. Each summand divided by height is nondecreasing, since it has the form of a minimum of a positive constant and an increasing positive part. Therefore \(D(x)\ge xD(4096)/4096\) for larger arguments. This avoids numerical cancellation between two large future costs. For the short response with \(p\ge29\), at most one intervening prime can divide a cofactor below \(K/q\). Given \(w\) active intervening primes, the first-power exclusions number at most \(\min(h,j_1)+w\min(h,\lfloor j_1/p\rfloor)\), with \(j_1=\lfloor(K-1)/q\rfloor\). Reducing each positive intervening exponent to one keeps admissible baseline and increment columns smaller, which lowers the convex hinge difference. For initial \(n\le4000\) and preceding rough multiplier \(u\le8\), the code strengthens that ceiling to \(D_{j_1}(n)+\lfloor\log_2 u\rfloor D_{\lfloor j_1/29\rfloor}(n)+wD_{\lfloor j_1/p\rfloor}(n)\). The three terms count core, preceding rough, and intervening rough divisors. The second-power exclusions and the first new mixed column then use the exact corresponding counts on \(n\). These two lower estimates of the same short response are combined by taking their maximum.

The table retains responses for \(h\le1024\). It is combined with the disjoint short-prime contribution before clipping at \(1/c_p\). For \(p\ge503\) the forward common kernel uses the lower comparison weight \((h/(p-1)-\lfloor(K-1)/p\rfloor/p)_+\) in \(\kappa\). The local saving uses the upper comparison weight \(h/(p-1)-\mathbf1_{p<K}/p\) in \(\Delta\). These directions follow because \(\kappa\) increases and \(\Delta\) decreases. Contributions beyond the retained state range are omitted.

## Outward arithmetic and the infinite tail

The main probability denominator is \(S=2^{54}\). Every lower bound uses integer division toward zero on a nonnegative numerator, and every upper bound adds one unit if there is a remainder. A positive term with an infinite tail is either omitted in a lower bound or enclosed in an explicit terminal bin. The launcher checks unsigned and signed integer overflow in the C++ execution with Clang. Python uses arbitrary-size integers and exact fractions.

The reference law has \(\Pr(D=1)=1-c/p\) and \(\Pr(D=d)=c(p-1)/p^d\) for \(d\ge2\). For the upper scalar bound store the distribution weighted by the **true** product \(T=\prod D_q\) and bin only its argument. Round each \(\log_2D_q\) up in units of \(1/128\), adding the bin indices. After prime 100,000, round each upper bin up into a coarser \(1/32\) bin and continue at that resolution. The normalized test \((1-\delta_p(p-1)/T)_+\) is increasing. Give its terminal bin the value one. When the infinite multiplier tail starts at \(d\), its total weighted mass is \(c\,p^{1-d}(d+1/(p-1))\), obtained by summing a differentiated geometric series. All of it goes to that terminal bin. For the lower core credit, use ordinary probability with downward log bins, saturate the terminal height, and discard unrepresented outcomes. Dyadic roots in the launcher satisfy exact integer power inequalities.

Through prime 1,999 there is an additional upper estimator. Track ordinary probabilities of the exact products \(u\le1024\), and compute \(\mathbb E T\) from the Euler product. The identity \(\mathbb E(T-x)_+=\mathbb ET-x+\mathbb E(x-T)_+\) needs no ordinary probability with \(u>x\). The missing geometric multipliers each have probability at most one fixed-point unit and are included with that upper bound wherever their product fits in the table. The code takes the better of these two upper bounds. For subsequent finite primes, monotone growth of the product allows evaluation with the comparison distribution at the end of each short block, the first prime's denominator and threshold, and the block's largest multiplier \(c_p\). The schedule is nondecreasing on the range where this grouping is used.

For the infinite tail set \(\delta=1/2\). The calculus inequality \((y-x)_+\le4y^3/(27x^2)\) is sharp at \(y=3x/2\). The per-prime bound is thus \(32\mathbb E T^3/[27(p-1)^3]\). Writing \(u=1/(p-1)\), the unrestricted third-moment multiplier is \(1+c_p(7u+12u^2+6u^3)\), from summing \((e+1)^3-e^3\) against \(c_p/p^e\). Beyond the cutoff it is at most \(1+14.1/(p-1)\).

Let \(J\) be the number of primes processed and \(L=14\) at \(10^7\), or \(L=11\) at \(10^6\). Dusart's bound \(p_i>i(\log i+\log\log i-1)\) gives \(p_i-1\ge Li\) for \(i>J\). The finite checks \((11/4)^{13}<664579\) and \((11/4)^{11}<78498\), together with \(e<11/4\) and \(e^2<11\), suffice. Upper-bounding the moment product by \((i/J)^{14.1/L}\) and summing the decreasing power via its integral gives the total reserve

\[
  \frac{32 M_3}{27L^2(2L-14.1)J^2}.
\]

Here \(M_3\) is the upward-rounded third moment after prime \(p_J\). The verifier also evaluates the BBMST sufficient tail criterion with the second-moment product and takes the smaller sufficient reserve. The result requires no numerical logarithms and uses no values from BBMST Table 1. [BBMST, §6](https://arxiv.org/abs/1811.03547).

## An exact corollary from the published witness

Let \(U\) be the exact rational expression immediately before (58) in the November paper. Start with only moduli \(d\ge14000\) and build its proof measure on the enlarged CRT space of the entire finite system. Unused prime powers extend uniformly. The measure of the union of the old progressions is at most \(U\). Every additional class of modulus \(d\) has measure at most \(d^{-1}\prod_{p\mid d}c_p\). This follows by conditioning one coordinate at a time, since the incoming density multiplier is at most \(c_p\) and old marginals are preserved. For \(p\le23\) use \(c_p=1\), for the first twelve later primes use the printed rational parameters, and for all remaining primes use \(c_p\le2\). Summing those positive upper bounds for \(13978\le d<14000\) still leaves positive mass. Adding the next charge \(2/13977\) exceeds this particular budget. Thus the printed witness implies **\(m\le13977\)**. `margin_corollary.py` recomputes all the rational arithmetic and prints the residual fraction. This uses the preprint's numerical inputs and remains weaker than its separately reported 13,278. [Displayed witness and Appendix A.2](https://arxiv.org/html/2611.15110v1#S6.SS1).

## What the proof audit changed

| Part of BBMST | Finding for this calculation |
|---|---|
| §§2–3, distortion and arithmetic progression bound | Marginal preservation is needed. The generic cap is correct. Its conditional refinement provides an additional credit. |
| §3, moment lemma | The union-to-sum bound has legitimate diagonal terms. Taking the hinge before expectation avoids much of the quadratic loss. |
| §§4–5, non-explicit main theorem and density results | They prove stronger density statements under other hypotheses. Existence of one uncovered class uses the finite mass criterion. |
| §6, recursion and Table 1 | The paper already optimizes each step of the unrestricted scalar tail recurrence. Its admission about unoptimized parameters refers to the cutoff-dependent calculation in §8. The cubic tail in this implementation is independently bounded. |
| §7, odd or prime-factor restrictions | These restrictions do not apply to the requested general systems. |
| §8, smooth-number cutoff | Both the lower cutoff and arbitrary prime powers are retained. The equal-allocation and positive-difference calculations give tractable lower bounds on the credit for excluded divisors and smaller conditional multipliers. |
| §§9–10, divisibility and constructions | Their additional structural assumptions and construction goals are separate from this bound. |

## R2 bottleneck diagnosis

At the cutoff needed to beat the reported record, \(K=13278\), the same verifier and schedule return \(18\,173\,455\,360\,488\,413/2^{54}\). This exceeds one by exactly \(159\,056\,851\,006\,429/2^{54}\), approximately 0.00882943. This is a failed sufficient condition. It gives no evidence that a covering exists there. Even removing the whole cubic tail would recover only 0.00017914. The remaining gain has to come mainly from finite primes or a different proof.

The natural-order first/second-moment floor is a proof of failure over *all* original schedules, not a comparison of a few sample schedules. For positive higher moments, \((x-\delta)_+\le (r-1)^{r-1}x^r/(r^r\delta^{r-1})\) follows by maximizing \((x-\delta)/x^r\). Such bounds can improve the analytic tail. A polynomial that majorizes the hinge on the entire nonnegative aligned model cannot improve the exact expected hinge of that same model. Exploiting the true fibre cap of one would entail a new comparison: applying the cap after an increasing-convex comparison is unjustified because the capped function loses convexity.

The global optimization of the **new** finite scalar reference also has structure. For fixed caps at the other primes, each term from a later prime is affine in the chosen \(c_p\), because every atom of \(T_p\) is affine in \(c_p\). Its own charge is an expectation of \([1+c_p(Z_p-1)]_+\). Thus a finite-horizon scalar objective is convex and piecewise linear in each individual cap. Breakpoints in the allowed range come from \(c_p=1/(1-Z_p)\). There are finitely many relevant \(Z_p\) for fixed \(p,K\): bounded \(Z_p\) bounds \(\tau(R_{<p})\) by the full weight minus a finite maximum exclusion, and the excluded counts are bounded integers. On cells between breakpoints the scalar objective is multiaffine, so at least one global minimizer is at a cell vertex. The Cartesian grid is large. R1 certifies explicit schedules and the original-method obstruction. It does not certify a globally optimal schedule for the joint comparison.

R2 would benefit most from keeping more of the initial divisor profile when evaluating the early conditional response, or from a new inequality controlling incompatibility of the residues that the scalar model aligns. Reordering primes across the initial block boundary, handling prime-power digits separately, and changing the distortion kernel remain possible research directions. No gain from those changes is included in the certified number.

## Reproduction

Run from this directory with Python 3.10+ and Clang++ supporting C++17 and integer-overflow instrumentation. The main verifier uses the Python standard library. The C++ certificate contains no floating-point operations. The exact perturbation and obstruction calculations run independently.

```sh
python3 verify_r1.py
python3 verify_r1.py --optimize-order 13810 1000000000
python3 margin_corollary.py
python3 quadratic_floor.py 30368
```

`python3 verify_r1.py 13278` reproduces the failed record-target test and exits with status 1.

The tests enumerate all 1,728 assignments of residues for moduli 2, 3, 4, 6 and 12, including 24 actual covers. They check conditional normalization, preservation of previous marginals, the AP caps, the scalar comparison, the hinge and the union test. Separate rational cases check cutoff-credit allocation, forward differences, the common-kernel algebra, the cubic hinge inequality and finite Euler factors. A native fixture compares the C++ integer upper and lower bounds to hand-computable `Fraction` values. Finite tests guard the implementation. The proofs above provide the universal quantifiers.
