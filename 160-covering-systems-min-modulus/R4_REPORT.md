# The minimum modulus of a distinct covering system

**Every finite distinct covering system has a modulus at most 13,224.** Assuming instead that its minimum is at least 13,225, the integer proof gives 18,013,764,182,923,982 / 18,014,398,509,481,984, below one by exactly 634,326,558,002 numerator units.

This improves the 13,278 reported in Remark 1.4 of Dai, Li, Li and Yi by 54, and the R3 certificate of 13,325 by 101. Theorem 1.3(i) of that preprint states the separate bound 13,999. The R4 certificate is an independent computation under the same general hypotheses. Independent peer review and a wider priority check remain open. [Dai, Li, Li and Yi, November 2026](https://arxiv.org/abs/2611.15110)

A distinct covering system is a finite collection of residue classes that covers every integer and uses each modulus at most once. We assume every modulus is at least \(K\). A strict upper bound below one on the mass needed for a cover proves that the smallest modulus is at most \(K-1\). Arbitrary prime powers, periods and residue choices are allowed.

## Additive accounting

All entries use denominator 2⁵⁴. The signs show how each contributes to the final numerator. Differences of nested lower bounds keep the credits disjoint.

| Term | K = 13,278 | K = 13,225 |
|---|---:|---:|
| Early prime stages through 23 | +1,834,750,933,521,089 | +1,839,591,907,283,294 |
| Unrestricted scalar through ten million | +37,749,341,579,871,378 | +37,749,341,579,871,378 |
| Admissible-divisor exclusions | -21,201,854,103,250,225 | -21,192,932,586,063,124 |
| Generic narrow backward calculation | -351,200,662,261,735 | -351,049,332,411,403 |
| Additional single-rough-prime identities | -5,318,757,654,795 | -5,278,606,811,679 |
| Additional terminal saving from the full core calculation | -23,681,148,244,158 | -23,624,169,447,924 |
| Additional backward saving through the early primes | -2,787,589,928,488 | -2,774,186,554,305 |
| Conditional stopping | -140,872,655,778 | -141,250,540,694 |
| Finite extension from ten to three hundred million | +456,490,184,593 | +456,490,184,593 |
| Infinite remainder | +174,337,413,846 | +174,337,413,846 |
| **Total** | **17,999,740,206,995,727** | **18,013,764,182,923,982** |
| **Total minus 2⁵⁴** | **-14,658,302,486,257** | **-634,326,558,002** |

The adjacent test at K = 13,224 gives 18,015,112,577,249,301, exceeding the denominator by 714,067,767,317. That failure describes the frozen sufficient test. It gives no example of a cover with that minimum. At the benchmark, R3 was above one by 15,687,603,973,916 units. R4 is below it by 14,658,302,486,257.

## The joint comparison

Represent a period by the Chinese remainder coordinates of the least common multiple. Missing coordinates and unused higher digits can be adjoined. At prime \(p\), a new point is bad if a class with largest prime factor \(p\) covers it. Write \(\alpha\) for the conditional uniform bad fraction, \(\delta\) for the scheduled parameter, \(c=1/(1-\delta)\), and \(g(x)=c(x-\delta)_+\). If \(\alpha\le\delta\), put all the old fibre's mass uniformly on its good points. Otherwise put density \(c\) on good points and \(g(\alpha)/\alpha\) on bad points. A wholly bad fibre retains its uniform law. This preserves the mass of each old fibre, gives bad mass \(g(\alpha)\), and bounds the density by \(\kappa(a)=1/(1-\min(a,\delta))\) for any \(a\ge\alpha\). Later redistributions preserve earlier marginals. A cover requires total bad mass at least one.

An increasing directionally convex functional has nonnegative increments in positive directions, increasing with the base point in every positive direction. For a finite sum of indicator vectors of nonnegative weights, order the indicators by decreasing upper bounds on their probabilities. When an indicator is present, bound its increment by that with every preceding indicator present. Summing and taking expectations gives the expectation for nested indicators with those upper probabilities, driven by one uniform variable. Conditional on the actual prefix, a cylinder of depth \(e\) has probability at most \(\rho/p^e\) under a density cap \(\rho\). Applying the indicator inequality in reverse prime order replaces that coordinate by nested indicators \(1_{T_p\ge e}\) with tails \(\rho/p^e\). At the constant cap the reference exponents are independent. Distinctness gives at most one class for each pair \((d,p^e)\) with old part \(d\). Padding all admissible pairs increases the increasing comparison. Start with finite lists and depths, then increase them. The finite computations and moment bounds below give convergence.

Let \(a\) be the current upper fibre load, \(A_0,A_1,\ldots\) the nonnegative future columns, \(S_v=\sum_{i=0}^v A_i\), and \(\Phi\) the next increasing directionally convex potential. Put
\[
B=\sum_{v\ge1}p^{-v}\big(\Phi(S_v)-\Phi(S_{v-1})\big),\qquad
K_\rho\Phi=\Phi(A_0)+\rho B.
\]
Use the larger of \(g(a)+K_{\kappa(a)}\Phi\) and \(c(a-\delta)+K_c\Phi\). The first branch bounds the actual charge and future. The maximum supplies an increasing directionally convex upper for the previous step. For fixed \(a\), each branch is a positive kernel on \(\Phi\) plus a constant. For \(a<\delta\), the difference in favour of the second branch is \((c-\kappa(a))(B-(1-a))\). The quantity \(B\) increases in the columns. For \(A_0\) this follows by increasing differences. For \(A_i,\ i>0\), sum by parts over the affected tail, obtaining a positive sum of increments of \(\Phi\). If two intermediate corners of a positive rectangle select different branches, move their branch difference to the upper corner and apply the rectangle inequality for the other branch. This gives increasing differences in the columns. For fixed columns the first branch below the switch has \(a\)-slope \(B/(1-a)^2\le1/(1-a)\le c\). The second has slope \(c\). The selected slope increases in \(a\) and in the columns, including at the switch and at \(\delta\), where the branches meet. Together with one-variable convexity in each column this gives the full directionally convex inequality.

Let \(F^0\) be the future using scalar charges and only the independent full-cap kernels, and \(D\) its saving over this joint upper. Subtract the two candidate branches from the scalar upper. The exact difference satisfies
\[
D_{\rm now}=\min\{K_\kappa D+(c-\kappa)B^0,\quad K_c D+c(\delta-a)_+\}.
\]
Here \(B^0\) is the corresponding weighted increment of the scalar future. The expression increases in each future lower bound. If only a load interval is available, take the less favourable endpoint for each nonnegative bonus. For \(K_\kappa\) on a fixed lower row take the smaller value at the endpoints of its enclosing interval, since the kernel is affine in \(\kappa\). The zero exponent and positive exponent terms use the same multiplier in this calculation. Dropping nonnegative terms or taking the maximum of valid lower bounds for the same quantity and state preserves certification.

## Scalar charges

Let \(R\) be the product of the preceding reference prime powers and \(h=\tau(R)\). A divisor \(d\mid R\) contributes \(p/[p^e(p-1)]\), where \(e\ge1\) is the least integer with \(dp^e\ge K\). For \(p\ge29\) and these cutoffs, \(29^3>K\). The load is
\[
Z=h/(p-1)-D_j(R)/p-D_{j_2}(R)/p^2,\qquad
j=\lfloor(K-1)/p\rfloor,\quad j_2=\lfloor j/p\rfloor ,
\]
where \(D_u\) counts divisors at most \(u\). Subtracting the admissible charge from the unrestricted one gives \(c\min(D_j/p+D_{j_2}/p^2,(h/(p-1)-\delta)_+)\).

For primes through 23 the frozen schedule starts at 2 with positive distortion. Compute an upper first moment of \(Z\) from \(\prod_{r<p}(1+c_r/(r-1))/(p-1)\) by subtracting each inadmissible term with a lower probability. The aligned probability that an old part \(d\) divides \(R\) is \((\prod_{r\mid d}c_r)/d\). Add the shortfall in \((Z-\delta)_+=Z-\delta+(\delta-Z)_+\). If \(Rp\ge K\), the divisor \(R\) supplies \(1/(p-1)\ge\delta_p\), checked at runtime. The shortfall only needs the finite list \(R\le(K-1)/p\). For that positive addition use an upper atom weight and a lower load.

The finite unrestricted scalar sum uses \(E(H-x)_+=EH-E\min(H,x)\). The mean multiplies by \(1+c_p/(p-1)\). The reference exponent has zero mass \(1-c_p/p\) and positive masses \(c_p(p-1)/p^{e+1}\). Through 997 the ordinary lower distribution folds large \(H\) downwards for the minimum. A second table retains \(H\,P(H)\) through height \(2^{20}\) up to 997. Thereafter it retains the independent size-weighted multipliers \(2^i3^j,\ i\le48,\ j\le4\). Prefix sums of the size-weighted table and suffix sums of its ordinary masses evaluate a lower bound for the minimum at each retained multiplier. Dropping configurations decreases the deduction. The first moment is rounded up throughout.

For the exclusion deduction, enumerate the 23-smooth core \(n\le10^{12}\), multiplying downward-rounded exponent probabilities. Below 503, every excluded divisor is either a core divisor or one rough prime \(r\ge29\) times a core divisor. No rough prime divides an excluded \(p^2\) term. Group core atoms by \(\tau(n),D_j(n),D_{j_2}(n)\) and the exact small-divisor flags through \(\lfloor j/29\rfloor\). Propagate the joint distribution of the rough multiplier \(w\) and the sum of the \(D_{\lfloor j/r\rfloor}(n)\) over active rough primes. The exclusion deduction is a clipped affine function of \(w\), summed by finite prefix masses and first moments. At and above 503 all exclusions are core divisors. Use the same clipped calculation on the ordinary rough height law there. Folding \(w\) down at 1024 and 8192, respectively, gives lower bounds. The census packs keys only after checking field widths.

## Integrated backward bounds

Write \(b=h/(q-1)\) at a future rough prime \(q\). Inserting an earlier virtual rough prime \(r\) gives a first new column \(b-C_1\) with \(C_1=D_{\lfloor j/r\rfloor}(n)/q\). A product of three rough primes is too large to exclude, so later new columns equal \(b\). Let \(C_0=D_j(R)/q+D_{j_2}(R)/q^2\). The \(v\)-th scalar hinge increment is
\[
c_q\left[\min\{b-1_{v=1}C_1,\ (v+1)b-C_0-C_1-\delta_q\}\right]_+ .
\]
This follows by subtracting the two hinges. The true increments increase with \(v\). Substituting upper exclusions, lower initial height and a smaller admissible virtual prime gives lower increments. At \(q\ge503\) the mixed term vanishes and the core divisor pattern gives \(D_j\) exactly. Denote the expected sum of the \(v\)-th increments at later stages under the full reference by \(J_v\). Propagate each by its local source plus the positive full kernel on its future. If \(b_0\le J_1/(p-1)\) and \(u_2,u_3\) are independent lower bounds on \(J_2,J_3\), take \(v_1=(p-1)b_0,\ v_2=\max(v_1,u_2),\ v_3=\max(v_2,u_3)\). Then
\[
B^0\ge b_0+(v_2-v_1)/(p(p-1))+(v_3-v_2)/(p^2(p-1)).
\]
This sums the geometric weights on all layers and permits the three lower estimates to have different errors.

The broad integer grid keeps an interval per height. For the saving at multiplier \(d\), take the smallest lower saving over every grid cell intersecting the resulting interval. The final unbounded saving cell uses zero. For increments use the lower endpoint \(L\) and the cell at \(dL\). The universal local increment divided by \(h\) increases with \(h\). Indeed, dividing its minimum by \(b\) leaves terms of the form \(1-C_1/b\) and \(v+1-\min(1,C_0/b)-(C_1+\delta)/b\). Their positive minimum is nondecreasing. Full multiplicative kernels preserve this normalized monotonicity. Thus a universal lower increment \(J(L)\) also bounds \(J(h)\) below by \(hJ(L)/L\) for \(h\ge L\). Capping this lower extrapolation preserves its direction.

Above 250007, use constant-cap blocks of \(m\) primes from \(a\) through \(b\). The probability of exactly \(i\) positive exponents is at least \((1-c/a)^m {m\choose i}[c/(b-c)]^i\), with height multiplier at least \(2^i\). Retain \(i\le5\). For normalized slopes there is the additional factor \(2^i\). Ignoring intervening growth also gives a lower increment. The local positive source can be evaluated at the largest prime because these blocks have no exclusions. For a nonmonotone saving retain exact doubles only. The common odds lower bound for each marked prime is \((1-1/a)/b\), since even the uniform atom of an exact double is at least this large and the zero probabilities are at most one. For each configuration take the minimum over its entire destination interval. Staying at the original height up to a local source has mass at least \((1-c/a)^m\). Use the first prime's upper load, the last prime's denominator, and the known lower future response. The minimum-of-sums inequality allows these local savings and the terminal continuation to be added. Finite blocks also cover ten million to three hundred million under the frozen schedule.

The narrow profile bank uses integer heights through 4096. At its prime horizon 100003 it starts with the broad saving after that prime. Above its height limit it uses the broad saving on represented exits. Further omitted transitions contribute zero. Once divisor cutoffs exceed zero, profiles split by the next small-divisor bit. Only multiples of core generator heights in each profile are needed. They are closed under positive exponent multipliers. The bank propagates all three absolute \(J_v\) rows, with broad increment lower bounds at exits. It also retains the first-increment estimate from the monotone normalized slope grid and the nonnegative difference between its coarse source and the actual divisor-profile source. The difference is computed at a common integer denominator and propagated by the full kernel. The pointwise maximum of these independent estimates is used.

For completeness, the auxiliary normalized first-increment table charges a source of
\[
\frac{\min(h,(2h-\delta(q-1)-j)_+)}{h(q-1)(1-\delta)}
\]
when the virtual prime cannot introduce a mixed exclusion. Replacing the true \(D_j(q-1)/q\) in height units by \(j\) increases the threshold. Restoring the difference of the two clipped sources before rounding gives the nonnegative profile correction above. In the shorter-range estimates, conditioning on \(i\) additional positive exponents gives height at least \(2^i h\). For each active prime a mixed excluded divisor count is at most \(D_{\lfloor j/r\rfloor}(n)\) for its known lower endpoint \(r\). Summing those upper counts, or using the total number of integers below the cutoff, gives alternative upper exclusions for the displayed hinge increment. The routines retain only nonnegative terms and may drop activation counts or numerical products outside a finite table. These shortcuts supply alternative lower increments to the same difference recurrence.

Below 503 the older narrow recursion supplies an independent lower bound. A generic rough state with multiplier \(w\) has at most \(\Omega(w)\) active primes, since each active prime supplies an integer factor at least two and \(\Omega\) is additive. Its largest possible additional exclusion is bounded using that many distinct smallest preceding rough primes. When \(w>1\), the largest preceding prime gives a lower bound on at least one contribution. A sole identified rough prime gives its exact excluded divisors. A second full-census calculation groups smooth atoms by height and small divisors through 12, storing pointwise minima and maxima of all needed counts. Group extrema apply to every member.

In the identity calculation, remember up to three active rough primes that do not exceed the current \(j\). On a positive exponent insert the current prime, then remove primes above the next \(j\). A removed prime can never contribute another excluded divisor. When a fourth relevant prime survives, or the exact multiplier exceeds the identity width, use the generic row for the same core and height. Outside that row use the broad interval continuation. The generic lower row applies to every history in its cell. At every represented exact state take the maximum with that generic bound, separately for the saving and every increment. This is valid by backward induction. The future response for an actual virtual rough prime uses only a virtual prime no larger than it. All these estimates represent the same scalar future and are alternatives. No two credits for the same source are added. The multiplier sieve checks the maximum retained exponent factor. Multipliers formed from those factors stay in its marked set.

The frozen widths are explicit. The three-identity row keeps rough multipliers through 64 for \(n\le600\), through 48 for \(600<n\le1800\), and through 18 for \(1800<n\le10000\). The generic per-core row extends through multiplier 256 for \(n\le40000\) and 48 for \(40000<n\le500000\). The narrow table also groups atoms through \(10^7\) by their complete small-divisor flags. The inexpensive interval groups cover the remaining weighted census. The virtual-prime list contains every prime from 29 through 113 and one representative at 127. Beyond that point no mixed exclusion is possible. The early backward pass keeps numerical prefixes through \(10^9\), rough-response smooth suffixes through \(10^6\), and intervening small-prime suffixes through 300000. These finite limits determine which lower bound is used at an exit.

At each enumerated smooth atom take the largest available complete terminal saving and feed it into the small-prime difference recurrence. Outside the represented numerical limit the terminal saving is zero. At an earlier small prime \(p\), the scalar future response includes the remaining small stages. Compute their columns directly on enumerated intervening smooth factors. At a future rough \(q\) the \(v\)-th new column excludes at most \(D_{\lfloor j/p^v\rfloor}/q+D_{\lfloor j_2/p^v\rfloor}/q^2\). Given \(w\), bound each count by the known smooth part and the contributions of the \(\Omega(w)\) smallest preceding rough primes. Clip each lower column at zero before accumulating the four hinge increments. Sum the first three with weights \(p^{-1},p^{-2},p^{-3}\) and all remaining weights against the fourth, using monotonicity. A separate lower doubling response beyond the no-mixed cutoff is integrated against the remaining core multiplier law. Omitted smooth suffixes or heights only decrease the saving. This gives the full joint credit \(J\). Averaging the same terminal row under the independent full-cap core law gives the separate rough-only credit \(J_R\).

## Stopping and the infinite tail

Let \(H\) be the sum of the early hit indicators and \(F\) the padded conditional joint upper after 23. Under a cover, an early-missed fibre has \(F\ge1\). Every fibre has \(F\ge t\), where \(t\) is the certified empty-core floor. Retain just moduli with no old prime in the padded future. The older lower bound uses the uniform kernel up to 5003. The second runs the joint operator itself from zero after 100003. For an empty smooth core, height \(h\) has at most \(\lfloor\log_2 h\rfloor\) active rough primes. The excluded count is at most the divisor one when allowed, plus the smaller of this count and the number of eligible preceding primes. The square layer can exclude only one. The resulting lower load increases with \(h\), because increasing \(h\) by one adds at least \(1/(p-1)\) and can increase the exclusion by at most \(1/p\). Apply both branches of the joint operator with that lower load. For a nondecreasing lower future row, write the kernel as its no-transition value plus the weighted nonnegative differences at positive transitions. Round the differences' weights down. Dropping positive atoms and folding height down preserve the lower bound. Prefix maxima of lower values are valid because the bound at a lower height applies to every higher one. The larger empty-core floor can be used.

A cover therefore implies \(1\le(1-t)EH+EF\). If \(B\) is the early scalar charge and \(C\) the rest of the scalar upper, then \(EH+EF\le B+C-J\). Applying the full-cap comparison through the core to \(F\) alone gives \(EF\le C-J_R\), because the post-core joint potential is itself increasing and directionally convex. Taking the convex combination bounds the required quantity by \(B+C-J-t(B+J_R-J)\). If that improvement is negative the original bound remains available.

For the finite tail use upper masses \(hP(H=h)\) on dyadic log bins, with exact integer enclosures for grid endpoints. At the final bin use full linear loss. A constant-cap block of \(n\) primes from \(a\) to \(b\) has total size-weighted multiplier at most \(W=(1-cn/(a-1))^{-1}\), by the geometric series. The marked contribution for one factor of size at least \(s\) is \(c(s+1/(p-1))/p^{s-1}\). Bound the omitted configurations by marking a factor at least four, two factors at least three, or nine doubles. A union bound gives \(W\) times the corresponding single-mark sum, half its square, or \((2cn/a)^9/9!\), respectively. For the retained configurations use zero mass at most \((1-c/b)^n\), weighted double odds at most \(2c/(a-c)\), and weighted triple odds at most \(3c/[a(a-c)]\). Choose distinct positions with binomial coefficients. A triple shifts up by 51/32 levels since \(3^{32}<2^{51}\). The residual goes to the last bin. The extended grid goes to \(2^{34}\). Numerator products for its charges use 128-bit arithmetic. On each extension block the end histogram at the smallest prime bounds every intermediate scalar charge by monotonicity. Blocks split at every schedule boundary.

For the remaining primes \(\delta=1/2\). Maximization in \(y\) gives \((y-x)_+\le4y^3/(27x^2)\), so a stage costs at most \(32EH^3/[27(p-1)^3]\). The third-moment factor is \(1+c(7u+12u^2+6u^3)\), \(u=1/(p-1)\), by summing the geometric exponent probabilities. Beyond ten million this is at most \(1+14.1/(p-1)\). A block upper product follows from the same geometric bound.

Let \(N=300000000\) and \(I=\pi(N)\). A segmented sieve checks \(14\pi(n)\le n-1\) for every \(N\le n\le2N\) by comparing the count at each segment's right end with its left end. For larger \(n\), put \(m=\lceil n/2\rceil\ge N>2^{28}\). The product of primes \(m<p\le n\) divides the central binomial coefficient with top \(n\). This coefficient is below \(2^n\) for even \(n\). For odd \(n\) the equal central coefficients are each at most \(2^{n-1}\). Hence \(14(\pi(n)-\pi(m))\le n-m\). Induction gives \(p_i-1\ge14i\) throughout the remaining tail. The moment before prime \(i>I\) is at most \(M_3(i/I)^{14.1/14}\), by the harmonic sum integral. Integrating the decreasing power bounds the tail by \(32M_3/[27\cdot14^2(28-14.1)I^2]\). \(M_3\) is carried on a separate scale of 1024. This finishes the proof for arbitrary finite periods.

## Reproduction

From the track directory, or from the extracted source bundle, run

```sh
python3 -B verify_r4.py
python3 -B verify_r4.py 13278
python3 -B verify_r4.py --tests-only
```

The default run exits 0 and prints `CERTIFIED minimum modulus at most 13224`. The adjacent check `python3 -B verify_r4.py 13224` returns 1. For a direct native run from the same directory use

```sh
TMPDIR="$PWD" clang++ -std=c++20 -O3 -fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all certify_r4.cpp -o run_r4
./run_r4 13225
```

The witness is `schedule_r4.txt` with SHA-256 `2987c800c0aa7f28ec8363edfdb29dcde547810777d3eb49cdf04dae9ad50fc1`. Rows through 100003 specify individual prime caps over 10000. A zero marker gives the next band, followed by increasing lower band endpoints. After 300 million the cap is one half. The source bundle contains all files needed by the default command. Two clean extractions returned the identical numerator. The final replay took 264.28 seconds on the workstation, including compilation and exact tests. The proof uses local integer arithmetic, Python's standard library and Clang C++20. Worker threads write separate cells, with reductions in a fixed order.

## Measurements and search coverage

With the original R3 schedule at \(K=13278\), moving the scalar split from 997 to 1999 and increasing the first height limit from \(2^{20}\) to \(2^{22}\) lowered the numerator by 1,160,726,652. Raising the smooth census from \(10^{12}\) to \(10^{13}\) increased its exclusion credit by 24,665,079,511, from 21,076,716,114,534,173 to 21,076,740,779,613,684. The enumerated lists had 892,644 and 1,550,012 atoms. Even charging the entire missing probability at the maximum possible divisor exclusion gives at most 107,250,907,850 units of missing credit at the original census limit. For each rough prime the height sufficient to saturate the exclusion is at most \(\lceil(p-1)(\delta+D_j/p+D_{j_2}/p^2)\rceil\), using \(D_j\le j\) and \(D_{j_2}\le j_2\). The diagnostic checks that this lies below the respective folded endpoints at every prime. Both larger forward tables were kept as experiments. The frozen witness uses the original forward table sizes.

At the target cutoff, feeding the old terminal maxima directly through the limited early table gave an excess of 15,803,044,973,220. Carrying the broader continuation into the late profile table reduced it to 11,307,219,123,641. Propagating the first three increments for the smallest smooth cores reduced the excess to 5,976,754,176,448. Extending this calculation through smooth core value 5000 reduced it to 611,685,635,715. These are native totals from successive development snapshots on the original schedule. The additive table above uses one frozen implementation and schedule for both columns.

The search screened all orders of the nine small primes using subset dynamic programming on the early charge. Its optimum on that component exchanged 17 and 19 and saved just 30,035,501,644 numerator units. Complete integer trials included early uniform and distorted alternatives, upward and downward perturbations of rough and core cap bands, several dampings of individual early and late prime proposals, and a 21-band proposal from 100004 to 300 million. Positive and negative complete integer results determined the frozen choice. The early proposal considered the rough primes from 29 through 997 individually using 120,000 size-weighted core samples. The later proposal evolved a divisor-height grid backwards through 300 million and forwards through the scheduled primes. Proposal arithmetic was exploratory. Verification uses only the frozen integers. This finite search does not establish a globally optimal schedule, a globally optimal core boundary or an optimal choice of stopping time.

On the frozen schedule at the benchmark, the independent empty-prefix probabilities through 23, 59, 101 and 199 were about 0.1634, 0.1316, 0.1146 and 0.0956. The corresponding early scalar upper charges were 0.1018, 0.2781, 0.4227 and 0.6064. The empty-atom obstruction at 23 therefore disappears in this scalar comparison at the three later cuts. The other low-load atoms still contribute to the stopping shortfall. No higher-cut threshold saving enters the certificate. For the proposed boundary at 29, pricing that stage by the exact small-prime shortfall formula gave 423,041,225,056,498 versus 423,043,533,181,375 for the existing scalar-and-exclusion calculation, a difference of 2,308,124,877 units on the isolated stage. Its high-quality three-identity continuation already remembers 29 when relevant. A separate complete optimization with 29 in the smooth census was not run.

The older exact tests run against the rebuilt C++ binary. They enumerate 1,728, 41,472 and 331,776 small CRT assignments and find 24, 576 and 5,424 covers. The R4 oracle checks every one of the 15,410 identity-set transitions, explicit divisor enumeration for the three rough increment layers, all four early virtual-prime layers on a finite parameter grid, exact growth and rounding examples, a high-height loss above the old bin limit, and a histogram with two different adjacent caps. The finite six-prime comparison is also checked with an independent rational upper bound on the saving. That oracle bounds the scalar from above using the entire omitted first moment, and bounds the reduced continuation from below by retaining positive terms in both branches. All 16 combinations of test core and identity width fall inside its enclosure. These finite checks guard the implementation. The inequalities above establish the result for unbounded periods.

To reproduce the forward-table and boundary diagnostics, run

```sh
TMPDIR="$PWD" clang++ -std=c++20 -O3 diagnostics_r4.cpp -o diagnostics_native_r4
./diagnostics_native_r4 --scalar
./diagnostics_native_r4 schedule_r3.txt
./diagnostics_native_r4 --boundaries
```

The optional `search_r4.py` scores both signs of a cap change on the complete native integer objective. Its output path must be fresh. It is separate from the frozen verification.
