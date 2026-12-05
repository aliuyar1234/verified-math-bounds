# Track 160, round 2

**Verified R2 bound. Every finite distinct covering system of the integers has a modulus at most 13,490.** Assuming all moduli are at least 13,491, the final dyadic upper bound is **18,014,129,569,132,945/18,014,398,509,481,984 < 1**. The numerator leaves 268,940,349,039 units of positive uncovered mass. This improves the independent R1 certificate by 319 moduli.

**The reported 13,278 record remains stronger by 212.** At K=13278 this witness returns 18,081,258,453,698,521/18,014,398,509,481,984, exceeding one by exactly 66,859,944,216,537/18,014,398,509,481,984 (about 0.00371147). This is a failure of a sufficient condition. It gives no construction at that minimum.

| General-system result | Integer upper bound for m |
|---|---:|
| Hough | 10¹⁶ |
| BBMST, strict m < 616000 | 615,999 |
| Dai–Li–Li–Yi, Theorem 1.3(i) | 13,999 |
| R1 | 13,809 |
| R2, this verifier | **13,490** |
| Dai–Li–Li–Yi, Remark 1.4 | **13,278** |

## Exact certificate at K = 13,491

The common denominator in both accounting tables is 2⁵⁴. A negative entry is a lower bound on mass that can be removed.

| Term | Signed numerator |
|---|---:|
| Initial uniform block and later small primes | +1,827,467,930,942,040 |
| Unrestricted scalar cost through ten million | +38,297,235,312,118,902 |
| Excluded divisors | −21,808,968,534,563,847 |
| Joint reduction | −303,719,325,423,630 |
| Finite extension to 100 million | +1,806,696,922,300 |
| Infinite remainder | +307,489,137,180 |
| **Total** | **18,014,129,569,132,945** |

At the adjacent cutoff K=13490 the same witness returned 18,014,881,113,562,345/2⁵⁴, above one. The pair identifies the observed one-integer crossing for this schedule.

## Additive ablation at K = 13,278

The first five changes below hold the original R1 schedule fixed. The last row changes only the schedule in the complete R2 calculation. Thus the savings add without attributing the same change to two methods.

| Change | Change in numerator | Resulting numerator |
|---|---:|---:|
| R1 replay | 0 | 18,173,455,360,488,413 |
| Uniform-block polynomial and small-stage census | −28,641,697,652 | 18,173,426,718,790,761 |
| Integer scalar distribution and finite prime evaluation | −17,341,989,127,085 | 18,156,084,729,663,676 |
| Larger smooth census and integer joint exclusion law | −5,245,289,573,126 | 18,150,839,440,090,550 |
| Affine bridge, profiled responses and backward kernels | −61,206,420,270,008 | 18,089,633,019,820,542 |
| Finite extension and recomputed infinite reserve | −1,222,711,134,710 | 18,088,410,308,685,832 |
| Frozen R2 schedule, all terms recomputed | −7,151,854,987,311 | 18,081,258,453,698,521 |

At the successful cutoff, the forward-only reduction was 261,457,058,061,362. The backward two-kernel reduction starting at 29 was 301,527,571,355,086. Propagating through the small primes gave 303,719,325,423,630. They bound the same saving. The certificate uses their maximum. The infinite remainder alone is 0.00001707, below 0.00002.

## What is being compared

Hough proved the first absolute bound. Balister, Bollobás, Morris, Sahasrabudhe and Tiba (BBMST) proved the strict inequality m < 616000. Dai, Li, Li and Yi stated m ≤ 13999 in Theorem 1.3(i) and reported the separate computation m ≤ 13278 in Remark 1.4. The publicly displayed numerical witness in their Section 6.1 proves the theorem. Their remark does not supply the detailed witness for 13278. R1 produced a separate certificate at 13809. These are upper bounds for the same general problem. [Hough](https://annals.math.princeton.edu/2015/181-1/p06) · [BBMST](https://arxiv.org/abs/1811.03547) · [Dai–Li–Li–Yi](https://arxiv.org/abs/2611.15110).

## Distortion and the reference law

Take the Chinese-remainder coordinates of the finite least common multiple. Missing coordinates and extra unused digits can be added uniformly. At a prime p, let α be the uniform proportion of the new coordinate covered by the classes introduced at this stage. Set δ = δ_p, c = 1/(1−δ) and g(a) = c(a−δ)₊. Transfer mass from the covered part to the uncovered part until the covered part has no mass or the uncovered density reaches c. This leaves every old fibre's weight unchanged. The new covered mass fraction is g(α). Its maximum density multiplier is κ(a) = 1/(1−min(a,δ)) whenever α ≤ a. Earlier charges retain their mass. If the total charge is less than one, an integer survives.

For a group of old residue indicators with nonnegative vector weights, an increasing directionally convex functional has nonnegative increasing increments in every nonnegative direction. Order the indicators for one old coordinate by descending upper probability. When the next indicator is present, its increment is bounded by the increment with all preceding indicators present. For nested indicators the resulting increments telescope. Replace one coordinate at a time backwards, conditioning on the actual prefix and an independent comparison suffix. This bounds the expectation using independent prime exponents with P(T_r ≥ e) = c_r/r^e for e ≥ 1 and D_r = 1+T_r. For a finite exponent use its truncation. All inequalities extend to the unbounded reference by taking increasing finite admissible families. The upper first and third moments below dominate the required sums.

Write R for the product of the preceding prime powers and h = τ(R). Distinctness allows at most one class for each pair (old divisor, new exponent). Its aligned fibre load is

\[
 Z_q=\sum_{d\mid R}\sum_{e\ge1,\ dq^e\ge K}q^{-e}.
\]

The scalar reference charges E g_q(Z_q). Facts about a comparison integer are used inside this comparison. The actual residues of different classes can be arbitrary.

## Initial uniform block

For each nonempty prime support A in the uniform block the event that at least one initial class with exactly that support occurs has probability at most

\[
 w_A=\prod_{p\in A}(p-1)^{-1}
       -\sum_{2\le d<K,\ {\rm supp}(d)=A}1/d .
\]

Events on disjoint supports are jointly independent. For a subset U of the block choose b in U and compute Q(∅)=1 and

\[
 Q(U)=Q(U\setminus\{b\})-
       \sum_{b\in A\subseteq U}w_A Q(U\setminus A).
\]

Expanding shows this is the signed independence polynomial of pairwise disjoint supports. Its partial derivative in w_A is −Q(U∖A). Induction on |U| and positivity at the upper endpoints establish positivity throughout the weight box, hence for every subfamily of support events. For completeness, if F(V) is the probability of avoiding a family of events and v is one event, independence gives F(V) ≥ F(V−v)−w_v F(V−N[v]). Induction along a chain from V−N[v] to V−v gives F(V)/F(V−v) ≥ Q(V)/Q(V−v). Multiplication gives F(V) ≥ Q(V). The initial cost is therefore at most 1−Q. The native recurrence encloses every weight and polynomial value in directed dyadic intervals. A separate exact-fraction implementation reproduces the published 14000 example. Later core stages use the exact first moment of Z minus a lower enumeration of min(Z,δ), divided by 1−δ.

The case of a swapped 23 and 29 uses an initial uniform block through 19 augmented by 29. The stage at 23 then includes 29 among its preceding prime coordinates. From 31 onward the independent reference law is the product over the same preceding primes.

## Integer scalar loss and exclusions

Let H denote the product of the preceding D_r. The identity E(H−x)₊ = EH−E min(H,x) permits a lower distribution with omitted mass. The upper first moment multiplies by 1+c_r/(r−1) at each prime. The verifier retains ordinary lower masses at integer heights through 32768 and folds larger outcomes into the endpoint. Multiplication and folding give a variable no larger than H.

A second bound carries size-weighted masses h P(H=h) at exact integer heights through 1048576 up to prime 997. Larger products and omitted atoms are dropped. Let Y be the full product at that point. Prefix sums of the weighted masses and suffix sums of their quotients by h give a lower bound for E min(Y,x) for every nonnegative rational x. After 997 the verifier keeps lower size-weighted masses u_d for exact products d=2^i 3^j with i≤48 and j≤4. A multiplier outside this collection is discarded. Independence gives

\[
 E\min(YV,x)\ \ge\ \sum_d u_d\, E\min(Y,x/d).
\]

The subtracted minimum uses lower endpoints throughout. This gives a scalar estimate for every prime through ten million without logarithmic heights or grouping those primes. A separate enclosing calculation supplies the weighted histogram used beyond ten million.

For q≥29, q³>K in the verified range. With j=(K−1) div q and j₂=j div q, the exclusions are C=D_j(R)/q+D_{j₂}(R)/q², where D_j counts divisors at most j. The reduction from the unrestricted hinge is exactly c_q min(C,(h/(q−1)−δ_q)₊). Enumerate the 23-smooth core n through 10¹² with lower atom probabilities. Since j<29² and j₂<29, an excluded divisor contains at most one rough prime, to exponent one. If w is the product of the preceding rough divisor factors, then h=τ(n)w and

\[
 D_j(R)=D_j(n)+\Lambda,\qquad
 \Lambda=\sum_{29\le r<q} D_{\lfloor j/r\rfloor}(n)\,1_{T_r>0}.
\]

The native two-dimensional recursion propagates (min(w,1024),Λ) for q<503. Λ is exact. Each represented exponent has a lower atom probability. The cap only decreases the hinge argument. Primes beyond the recorded exponent tail carry nonnegative credit and can be dropped. From q=503, j<29, so one integer product histogram capped at 8192 suffices. The resulting credit and the separate R1-style lower credit are alternative lower bounds on the same reduction. Only their maximum is subtracted.

## A sharper joint comparison at one prime

For an increasing directionally convex future potential Φ, let A₀,A₁,… be its nonnegative old-coordinate weight columns, S_v their partial sums, and

\[
 B=\sum_{v\ge1}p^{-v}[\Phi(S_v)-\Phi(S_{v-1})],\quad
 V_\rho=\Phi(A_0)+\rho B.
\]

The kernel K_ρ with positive-exponent tails ρ/p^v has expectation V_ρ. In the following comparison the current side and the future side share the same old weights:

\[
 T\Phi=\max\{g(a)+V_{\kappa(a)},\;c(a-\delta)+V_c\}.
\]

The first branch bounds the actual charge and future expectation by the one-coordinate comparison. For a≥δ the branches agree. For a<δ the reduction from the scalar reference g(a)+V_c is

\[
 \min\{(c-\kappa(a))B,\;c(\delta-a)\}
 =(c-\kappa(a))\min\{B,1-a\}.
\]

This improves the previous truncation at 1−δ.

Here is the regularity needed to apply this bound at earlier coordinates. B increases in the columns. For A₀ this follows from increasing differences. For any other column, sum by parts to express its dependence through positive coefficients of Φ(S_v). At fixed a, both branches are increasing, separately convex and supermodular in the columns. The second minus the first is increasing in the columns since its B coefficient is c−κ. In the mixed-branch case for two points, move that nonnegative branch difference from one point to their componentwise maximum and apply supermodularity of the first branch. This proves supermodularity of the maximum. At fixed columns, for a<δ the switch to the affine branch occurs at B=1−a. On the first branch the a-derivative is B/(1−a)² ≤ 1/(1−a) ≤ c. On the second it is c. Thus there is no downward jump, including at a=δ. The a-slope increases with the columns until it reaches c. These facts give increasing directional convexity. One-sided derivatives or direct differences handle kinks of Φ. Nonnegative linear assembly of the columns preserves this property.

## Propagating the reductions

Let F be the scalar continuation and F−D the reduced continuation. On replacing the current operator, the exact difference in the two recursions is

\[
 D_{\rm now}=\min\{K_\kappa D+(c-\kappa)B^0,\;
                         K_c D+c(\delta-Z)_+\},
\]

where B⁰ is computed from F. This follows by subtracting each branch from the scalar reference and taking the minimum. The kernels are positive. Therefore any pointwise lower future D and lower B⁰ are valid on the right. When Z is enclosed in an interval, the first kernel applied to the lower D is affine in κ, so its minimum over the two enclosing endpoints is a lower bound. The two local benefits are evaluated at the upper endpoint of Z. This step keeps the zero-exponent atom correlated with the positive atoms. It makes no monotonicity assumption on D.

For a future prime q and a fixed intervening product, adding the first power of p increases the pre-hinge load by b−C₁, where b=h/(q−1) and C₁ counts newly excluded divisors. With C₀ the original exclusions, the increase is

\[
 c_q\min\{b-C_1,(2b-C_0-C_1-\delta_q)_+\}.
\]

Increasing h and decreasing either exclusion increases this expression. The kth new p-layer has at least the mass of the previous layer because d p^k q^j ≥ K remains true as k increases. Convexity of the hinge makes successive increments nondecreasing. All positive exponents therefore contribute at least the first increment times ∑p^(−v)=1/(p−1). This argument also handles the case p²q≤K. Computations that only keep v=1 give another valid lower bound.

For late q, with no new mixed exclusion, use C₀≤floor((K−1)/q)/q. In the normalized doubling increment [F(2h)−F(h)]/h each single-stage contribution has the form max(0,min(1,2−θ/h)) times a positive constant. It increases with h. An intermediate factor d sends the normalized value to d times its value at dh. Rounding dh down on an integer grid and dropping positive atom tails thus gives lower bounds. The grid is dense at small h and extends beyond 2³³. The far source is evaluated by consecutive blocks with constant cap, using the last denominator and omitting intervening multipliers. Both changes lower the increment. For q<503, the short response also bounds the number of active rough primes by floor(log₂ w), tracks the smooth-divisor profile and propagates the corresponding nonnegative lower increments. For old small primes the implementation separately includes their mixed exclusions. It integrates over the unexposed small-prime suffix and then propagates the two branches through the small primes themselves.

For q≥503 the backward reduction retains divisor indicators through 8 in the initial core. Higher excluded divisors are bounded from both sides. Below 503 it groups by the complete core divisor mask through floor((K−1)/29) and τ(n). States outside the retained height range and core integers above 10⁷ have zero backward credit. These omissions can only weaken the result. The scalar exclusion census still extends to 10¹².

A fixed core profile does **not** determine the entire exclusion profile. For K=13278, the core n=1 and height h=2 can correspond to R=29 or R=31. At q=443 the cutoff is 29, and the two divisor counts are 2 and 1. The proof keeps Λ or bounds it where this distinction matters.

## The last primes

From ten million onward take δ=1/2. For a block of n primes from a through b and c=2, the expected product of all size factors is at most

\[
 W=(1-2n/(a-1))^{-1}.
\]

Indeed each factor is at most 1+2/(a−1), and the binomial series is bounded by the indicated geometric series. The size-weight of outcomes with a factor D≥3 is at most W n·2(3+1/(a−1))/a² by a union bound. The weight with at least nine D=2 factors is at most W(4n/a)^9/9! by marking nine positions. For exactly k≤8 twos and all remaining factors one, the weight is at most (1−2/b)^n times the binomial coefficient times [4/(a−2)]^k. Those shifts are exact powers of two. Omitted weight is charged at its full linear cost. Evaluation at the end of the block and its smallest denominator bounds every stage in it. The finite sweep ends at 100 million.

For the remaining primes, use (y−x)₊ ≤ 4y³/(27x²), obtained by maximizing the quotient for y≥x. The unrestricted third moment multiplies by 1+c(7u+12u²+6u³), u=1/(p−1). Beyond ten million this is ≤1+14.1/(p−1). The same geometric block inequality encloses the moment across the extension. For primes indexed beyond J, the explicit prime lower bound used in R1 gives p_i−1≥14i. In detail, the Dusart inequality gives p_i>i(log i+log log i−1). The integer inequality 664579·4¹³>11¹³, together with e<11/4 and e²<13, implies log i>13 and log log i>2. Integrality gives the asserted bound. Summing the decreasing power obtained from the moment growth gives the reserve 32 M₃/[27·14²·(28−14.1)J²]. Indeed the moment before i is ≤M₃(i/J)^(14.1/14) by the harmonic-sum integral bound. A final integral of i^(14.1/14−3) gives the displayed expression. The finite Euler updates and the reserve use directed integer arithmetic. [Prime bounds and the indexed-tail argument in the November paper](https://arxiv.org/html/2611.15110v1).

## Other tested ideas

Separating a p-adic coordinate into a finite low digit block and its remaining digits is valid because Haar digits are independent. If the first s digits have matched, the conditional comparison survival to the next e matching digits is bounded by c/p^e for that new block. Multiplying the successive block probabilities gives the tail of the overall aligned exponent. Tests that delayed a high-power block and varied its cap did not establish a lower winning witness.

A related two-level construction caps the first-digit mass by c₁/p and the full density by c₂≥c₁. If digit j has bad proportion α_j, its good capacity is min(c₁,c₂(1−α_j))/p. Fill good capacity first and then fill the remaining mass in bad cells. There is enough total capacity since c₂≥c₁≥1. Thus the minimum bad mass is [1−∑ min(c₁,c₂(1−α_j))/p]₊. The upper estimate using a single pooled hinge follows from ∑(x_j−t)₊≤(∑x_j−t)₊. The verifier checks the capacity construction on every subset of two base-p digits for p=2,3. Proposed higher-digit inflation reduced some local losses but cost more at later stages in the numerical probes.

A conditional stopping test is also valid. At a prefix left uncovered by the early classes, any certified upper F for the conditional sum of future charges must satisfy F≥1 if the system covers. Thus (F−t)₊/(1−t) is also at least one there for 0≤t<1. The transformed functional remains increasing and directionally convex if F has those properties. The exploratory stop-loss thresholds gave small estimated savings. None of these three exploratory calculations enters the winning numerator.

## Search coverage and reproducibility

The exploratory schedule search evaluated seven prime ranges at both signs of a 4% change, two proposals snapping thresholds to frequent integer divisor counts, and individual perturbations at 40 primes between 5 and 997. A shorter smooth census was used for proposals. Accepted values were combined and checked against the full integer objective. A separate concurrent C++ coordinate search evaluates both signs of a step by launching complete certificate processes, retaining only an improvement in the evaluated objective. The frozen witness lists every prime through 100003. All larger finite primes through ten million use δ=4180/10000. The experiments do not establish coordinatewise or global optimality over all 1229 primes up to 10000.

The following prefix comparison used K=13278, a smooth enumeration limit of 10⁷, the same middle-stage schedule, and the forward joint lower bound. The common denominator is 2⁵⁴. These scores are exploratory and use a different numerical configuration than the final witness.

| Uniform primes | Total numerator |
|---|---:|
| through 7 | 18,232,498,450,340,712 |
| through 11 | 18,235,242,034,437,819 |
| through 13 | 18,238,881,521,799,208 |
| through 17 | 18,244,511,515,491,711 |
| through 19 | 18,252,202,175,027,625 |
| through 23 | 18,260,990,617,280,424 |
| through 29 | 18,266,902,630,207,717 |
| through 31 | 18,280,741,912,263,687 |
| through 19 plus 29, followed by distorted 23 | 18,258,047,469,537,078 |

The default verifier rebuilds the native program with Clang C++20 and both undefined-behavior and unsigned-integer-overflow sanitizers in non-recovering mode. It first runs exact tests on all 1728 residue assignments for moduli 2,3,4,6,12, including 24 actual covers. Additional rational tests check the bridge, the minimum of the two kernels, mixed prime-power increments, the integer scalar convolution, the support polynomial, two-level capacities, the far-block bound, and the two-dimensional exclusion credit. The tests compare the native numerical functions against separately calculated fractions. The proofs above provide the extension from these finite regressions to arbitrary finite systems.

During development the unsigned-overflow sanitizer caught a 64-bit product in the two-kernel normalization. The final implementation forms p·2⁵⁴ in 128 bits. The reported backward results use this correction.

Run from this directory:

```sh
python3 verify_r2.py
python3 verify_r2.py --tests-only
python3 verify_r2.py 13278
```

The 13278 run returns status 1 when the sufficient condition fails. Run `python3 ablate_r2.py` to regenerate the fixed-cutoff ablation from the original schedule and both native programs. The frozen witness needs no sampler, network connection or optimizer. The default C++ run stores 892644 smooth integers through 10¹² and aggregates them for the various recursions. It is an in-memory implementation.

To try a new schedule without changing the saved witness, compile the two C++ programs locally and give the optimizer a fresh output filename. The last four arguments select the first and last prime, the step size in ten-thousandths and the parallelism. The initial evaluation and trial evaluations use the same complete objective at the supplied enumeration limit.

```sh
clang++ -O3 -std=c++20 -fsanitize=undefined,unsigned-integer-overflow -fno-sanitize-recover=all certify_r2.cpp -o certify-trial
clang++ -O3 -std=c++20 optimize_r2.cpp -o optimize-trial
./optimize-trial ./certify-trial schedule_r2.txt proposed-schedule.txt 13278 10000000000 29 31 30 4
```

The older benchmark and all R1 source files are preserved.

## R3 bottleneck

The failed 13,278 computation isolates the remaining gap in the finite conditional charges. Even eliminating the entire reserve past ten million would recover less than 0.00012. The integer scalar and divisor census already retain almost all of the savings from the tested discretizations. The large improvement over the forward-only correction came from coupling the two branches in the backward recursion.

Two parts still lose information. Below 503 the upper bound on the current load omits some rough divisors and the lower bound on its future response replaces their identities by counts. At larger primes the response uses a worst-case exclusion even when the small profile is known. A candidate further gain would require a compatible upper bound for the full future functional on the actual residue classes, or a sharper uniformly justified response for those states. The state-conditioned multiplier by itself cannot simply replace the maximum in the bridge. With fixed future coefficient B>1/c its left slope at δ is c²B and its right slope is c, violating the convexity needed to eliminate preceding coordinates. There is no certified result here below the paper's remark.
