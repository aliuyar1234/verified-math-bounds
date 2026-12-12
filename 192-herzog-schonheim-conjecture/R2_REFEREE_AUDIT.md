# Independent adversarial AI audit · selected passages

The excerpts below retain the original identifiers and source line references. They cover the source proof of Theorem 94 and Corollary 94.1. The audit predates the editorial changes in the preprint. The complete verifier also runs ancillary calculations outside the scope of the verdict.

VERDICT: SOUND (NO ERRORS FOUND)

# Referee report on Track 192, Stage 2

**12 December 2026. Scope of verdict — Theorem 94 and Corollary 94.1.** I find a complete mathematical argument, with substantial finite certificates, for HS in every finite group whose order has **at most five distinct prime divisors**. This includes arbitrary exponents and arbitrary nonsolvable layers. A counterexample would require at least six primes. I found no fatal flaw, no local gap requiring a mathematical change to that conclusion, and no use of CFSG on the route specified below. The statement about the finite quotient of an arbitrary finite coset partition also survives.

## Mathematical audit of the dependency chain

### Fibers, intersections and the three-prime theorem

For a left coset \(gU\) meeting \(xN\) at \(y\), the slice is exactly \(y(U\cap N)\). After left translation by \(x^{-1}\) its subgroup is still \(U\cap N\). This last point is essential when the same part receives a mark in every fiber. For normal \(N\), the image is a coset of \(UN/N\) and its index times \([N:U\cap N]\) is the original index. An inactive part fills any fiber it meets. Consequently the part mass, the proportion of active fibers and the average total active fraction within a fiber agree. Two active projections need not be disjoint. The argument uses disjointness inside a common fiber or disjointness from a whole occupied fiber. I found no use of a quotient by a merely subnormal subgroup of \(G\). A subnormal series is used one normal step at a time.

The product \(UV\) in the intransitivity test is a set. Its order calculation needs neither permutability nor normality. The diagonal action makes the property invariant under independent conjugation of the two subgroups. A pair of coprime indices forces all pairs of their translates to meet by the lcm lower bound and product upper bound on the intersection index. For a common \(p\)-Sylow used in a coset action one must distinguish the Sylow of the acting group from its image. A normal kernel containing a full Sylow contains all \(p\)-elements. In the later residual arguments the image order condition substitutes for generation.

The geometric merge in (9) is in the correct direction. Conditional on the other coordinates, the merged union is nested and has the largest of the individual probabilities. The corresponding unmerged union has at least that probability. The same proof applies to (11) and, by integration over levels, to weighted maxima. Distinct indices are required at the global atom step, not after projection. Strictness is supplied by infinitely many unused cone atoms for any nonempty finite input. The zero-mass case descends. Neither an independence assumption on the actual cosets nor a multiplicity charge within a fiber is needed.

I checked the Burnside step in R1 lines 73–85 with R2 line 18. A nonidentity central element of a Sylow in a hypothetical nonabelian simple two-prime group has nontrivial prime-power class size. The class-sum argument and Bézout make the normalized character value integral for degrees prime to that class prime. The norm and the equality condition for averages of roots of unity force zero or scalar action. Faithfulness and trivial center exclude the latter. The regular trace contradicts integrality. Thus a quotient on at most two primes has the cyclic-series comparison. This invokes neither Feit–Thompson nor lists of simple groups.

For three primes it is especially easy to remove dependence on the long R1 bookkeeping. Generate \(F\) by the largest-prime elements. With smaller primes \(r<s\) other than 2,3, all positive layers cost at most \((5/2)/(p-1)\le5/12\). The mixed zero layer costs at most \(1/((r-1)(s-1))\le1/4\). Pure zero-layer powers can occur at only one prime, starting at a power at least 8, costing at most \(2/8\). For 2,3 and \(p\ge7\), the positive layers cost at most \(1/2\), the mixed zero layer at most \(1/2-1/6\). A pure power of 2 or 3 forces every member to share that prime, and the extra zero-layer mass is at most \(1/4\) or \(1/6\) respectively. In the first case halve the positive-layer allowance. In the second one can divide it by three. With no pure zero-layer powers the first two bounds suffice.

At \(2,3,5\), degree 8 would force 7 by the single-cycle argument. An index 5 forces only 5-multiples. With 6 present the two layers cost at most \(3/6+(3-1)/4=1\). With neither, the separate pure-power bounds in line 94 and the intersecting supports bound apply. Equality is harmless by (9). This proof really covers A₅, A₆, PSL₂(7), PSL₂(8), PSL₂(17), PSL₃(3), PSU₃(3), PSU₄(2) and arbitrary extensions having three primes in total, without needing that list to be exhaustive.

### Four primes

* **Small permutation degrees, lines 98–144.** A transitive action with a single \(p\)-cycle on \(p\le m<2p\) letters is primitive. The separating supports through a point give the induction to \((m-p+1)\)-transitivity. The complement of the orbit through the long Sylow orbit gives (10). On \(2p\) letters a Sylow has no fixed point, and all intransitive partners of index prime to \(p\) can be conjugated to contain the same Sylow. The setwise stabilizer of one of its two orbits is common. It is the stabilizer's index that divides every partner index.
* **At 7.** For primitive 16,18,20 the possible two subdegrees produce a strongly regular graph. Both orbital reversal and the trace test are necessary. The only surviving doubly transitive cross-incidence candidate has parameters \(16,20,4,5\), contradicted by the Sylow fixing the five blocks and their points. With two-point blocks the matching columns have constant absolute dot product \(r>s/2\), hence either an invariant pair of sections or a nonintegral rational eigenvalue \(-s/r\). The 50 case uses a section orbit dividing both 50 and \(2^s s!\), hence of size 10 for \(s=8,9\). The three different omissions in (13) match the choices in the code.
* **Marks.** An unmarked subgroup is transitive on both seven-point actions in the witness image. Its coset is uniform on the seven slices. This holds separately for each witness. In the 8,14 configuration the 14 four-sets give the pair counts in Lemma 7. The alternative with one partner meeting in three would give 21 incidences uniform on eight letters. The remaining complementary-pair structure yields the binary affine action. In the tight row \(25/32+(5/16)/2-3/16=3/4\). A false strict inequality there would be dangerous. The strict step is external, in (11).
* **Small simple images, lines 1643–1675 and code 3952–4117.** A simple group with primes in 2,3,5 and minimum degree at most 12 is already in A₆ if its degree is at most 6. Above 6 neither a single 3-cycle nor a single 5-cycle is possible. Only degrees 10 and 12 remain. I checked the canonical double cycles, including simultaneous equal multiplier, independent offsets, cycle exchange and the extra fixed-letter permutations. The raw counts are \(\binom n{10}126\cdot144\), giving 18,144 and 1,197,504. The pair orbit counts are 122 and 3,198. There is no assumption of two-generation. Any extra order-5 cyclic subgroup would have to pass the maximal-pair test against every retained cyclic subgroup of the chosen pair group. Lookup includes all four generator powers. No such extension survives. The last primitive degrees give actions of degree 6 by the order-60 subgroup or by conjugation on the six Sylows.
* **Residual, lines 1679–1712.** The class used in Lemma 51 is extension-closed and closed under normal subgroups, quotients and subdirect products. Intersecting all conjugates of a kernel in the residual is necessary and supplied. Arbitrary subgroup closure of that class is unnecessary. The comparison itself does restrict to subgroups by a common additive shift. Lemma 37 bounds the minimum degree of a simple quotient of a permutation subgroup by successively deleting a point if its stabilizer still surjects. Thus a \(p'\) image forces the \(p'\) part of every partner's index to be at least 13. For \(p=7\) the proof explicitly replaces generation by the lower degree bound, absence of index 2 and the specified nontrivial Sylow images. This is enough even for the block actions.
* Outside \(2,3,5,p\), killing the two largest primes and the support bounds cover, for example, \(2,3,7,13\). For \(2,3,5,p\) with \(p\ge13\) decreasing \(p\) to 13 preserves the threshold and increases the bound. The maximum is \(35/48<3/4\). At 11 the possible small degrees are 11 and 12, followed by the tail from 22. At 7 use the preceding marked calculation. The \(p'\)-image maxima are \(121/192\) and \(1783/2520\) respectively. This covers the full range including 7,11,13 and all primes between 13 and 151.

### Five primes, reduction to the small core

**§21 and code 4170–4250.** Maximal intersecting support families are upward closed and choose one of each complementary pair. I independently generated the maximal cliques of the intersection graph, obtaining 12 on four coordinates and 81 on five. In the case 2,3,7 first with no 7 or 8 index, the deletion of 12 is substantive. With no 11, a 7-cycle at 12 would force 11. With 11 the stabilizer on eleven letters cannot be doubly transitive without 5, so is affine. Evenness and the missing 5 force trivial multiplier group. At order 132 the Sylow 3-count is 1 or 4 after accounting for the eleven remaining nonidentity elements and a Sylow 2-subgroup. Either option forces a normal subgroup too small to be transitive. For 2,3,5 with two other primes at least 11, the degree threshold, omission of 7, near-degree list \(12,15,16,18,20\), separate 22 case and two different prime replacements for the composite tail cover the possibilities. The \(23\) threshold would fail under an indiscriminate replacement by 11. The report keeps 11 fixed when already present.

**§§15–16 and code 2910–3416.** The kernel estimates charge the conditional expected sum of weights on a coset by the corresponding arithmetic sum \(K\). The arithmetic row contributes \(\alpha/d\), the actual one at least \(1/(Kd)\) by convexity. The factor \(4s\) in (32) follows by squaring, with no factor of two missing in (33). For (34), differences have both signs. The absolute negative coordinates reverse order. Comparable ranks on two normalized chains are forbidden unless both ranks increase strictly together. Packing each subsequence towards a mode improves both factors termwise. Shifting both starts down by one when possible **prepends** a nonnegative summand. Partial fractions and the first nonincrease of the log-concave rank totals give finite mode tests. The reciprocal is bounded above by moving mass into the tails using the tangent at the old variable and increasing conditional derivatives. The endpoint reduction is convex in each coordinate, and discarding positive denominator terms is safe. The fourth variable prime enters through a decreasing positive-coordinate weight and is dropped in the reciprocal. The grid rounds the positive terms and point probabilities up, denominator increments down. In four coordinates the division by the grid squared times the scaled denominator in line 3171 is correct.

The directed orbital propagation of Lemma 30 works because a Sylow fixing the neighbors at one fixed vertex does so at each fixed vertex by conjugacy in its point stabilizer. The normal subgroup of the stabilizer generated by the \(p\)-elements therefore has equal nontrivial orbit lengths there. The recursion needs only a primitive divisor of such a length. It admits a superset. The code's doubling shifts allow unrestricted multiplicities of each denomination. Above the near range the admission condition persists under multiplication. The special exclusions at 43,47,53 use the stated missing primes only. At 41 the normalizer of the order-7 subgroup divides 126, the six excluded multipliers are \(2,3,6,9,10,18\), and the admitted degrees through 168 before deleting 125 are \(42,84,125,126,168\). The two residual subdegree patterns at 125 force the same strongly regular parameters by reversal. A section change on one block at degree \(42a\) would give at least \(2^{42}\) different translates. The cap 30,000 safely permits this argument. The two fixed-section tests have different hypotheses, and the code applies the stronger one only in its block case.

The scan branches on both inclusion and omission of the next smaller prime. A variable-prime table row is applied to an entire node only once its first three entries are fixed. The preliminary subtractions use floors for the excluded reciprocals. The post-pruning counts are 16,665 nodes, 3,455 full leaves, 192 and 49 reaching the last two degree tests, 49 refined, one special 41 leaf and zero unresolved. The large-prime bound uses the monotone suffix estimate, not monotonicity of the exact set of smooth numbers.

I additionally eliminated the need to trust the prefix traversal for the headline. After Theorem 53 only the smaller tuple \((2,3,5,7)\) matters. Holding \(C=657/100\) fixed, formula (39) already works at the **fixed threshold 833**, with product \(554299731/554444800<1\). For all larger \(p\) use that same threshold and \(P_S/832\) for the positive layers. For primes 37 through 832 I regenerated admissibility by storing the *least* representable sum in each residue modulo \(p\). Adding a denomination relaxes along its residue cycles. Two complete traversals suffice since \(p\) is prime and every added denomination is prime to it. Exact subtraction left only the following detailed cases. I used the 81 independent support cliques and exact fractions. The upper endpoints for \(10^6 b_\Pi\) include the preliminary cases of Lemma 36 in the 41 row.

| Largest prime | 37 | 41 | 43 | 47 | 59 | 71 | 79 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Ceiling | 151591 | 151398 | 104167 | 95109 | 128233 | 105956 | 117747 |

Every product with \(657/100\) is below one after rescaling. No missing large prime or implicit restriction to squarefree group order was found.

### The residual at 23, 29 and 31

**Lines 1769–1892.** Allowing all cyclic primes in the quotient class makes \(K\) perfect. The argument for the quotient being HS uses induction, the series with only \(p'\) or \(p\)-group steps, and the \(4/3\) ordinary comparison. It does not infer HS from closure under arbitrary extensions. The coprime-action calculation in R1 lines 201–209 works for nonabelian \(N\) and a merely invariant subgroup of \(N\). Fixed cosets have fixed representatives because of their cardinality. An invariant Sylow extends inside an invariant normalizer and fixed conjugacy follows by counting the coset of conjugators. Comparing each prime part therefore gives the order-modulo-\(p\) divisor. No Hall subgroup or commutation of unrelated subgroups is assumed.

I checked the primitive subdegree alternatives, the uniquely occurring relatively prime valency obstruction, and the ordered-pair and subset incidences. At degree 15 a paired pair of length-7 suborbits gives an odd-order tournament group. Transfer at its Sylow 5-subgroup contradicts perfectness. For pairs of points as blocks, the kernel sits in the even binary space. In the constant-kernel case the matching argument needs triple transitivity, obtained at 10 and at 8 with 5 present. The 8 case without 5 instead uses the 30 affine structures on eight points. The 960 cyclic groups of order 7 fall into 25,4,2 orbits by common structures with the reference cycle. Pairwise intersecting two-sets have a common vertex or lie in a triangle, so perfectness fixes a structure. The same argument still works when fixing a spare eighth letter. A Sylow argument in the block normalizer does not use any classification of primitive groups.

An unmarked subgroup is uniform on the slices for **each** witness. The same statement for the complement of the enlarged family gives the mass improvements. In Lemma 57 the core built from the small permutation action is normal in \(K\). In Lemma 58 a failed factorization forces a full product by simplicity of the marking image. This is what permits removing 7 from a marked index before imposing the second divisor. In Lemma 59 a small Sylow 5-rank forces equal kernels on pairwise projections. The relevant conjugates of the Sylow 7-subgroup generate modulo \(N\), then transfer rules out a central 5-group. None of these steps uses a general rule that disjoint projections follow from disjoint cosets.

**Lines 1903–1970.** I checked the sensitive degree-46 obstruction. The intersection expectation excludes a single 23-cycle. The normalizer of the two cycles in the alternating group centralizes only through translations when the multiplier is trivial. Inside the proposed group the Sylow order is 23, transfer excludes a trivial automizer and 11 is absent, leaving inversion. The ten induced-character differences have diagonal norm squared 2 and off-diagonal inner product 1. Their irreducible supports form a star. The common integer offset has \(11b^2-2\epsilon b+21\le23\), forcing zero. The remaining nonzero column entry besides the trivial character is a sign. The permutation character minus one has dimension 45 and value \(-1\), so the sign is negative and the regular trace forces \(u=d+1=22\) or 45. Either \(u\) or \(d\) has factor 11. This excludes the primitive perfect case without CFSG.

In Lemma 62 the two imprimitive possibilities are pairs or two blocks of 23. A nontrivial centralizer of the transitive image is semiregular, so a pair system can be chosen invariant under the 7-group by counting involutions. The dual-line obstruction uses a **normal** elementary abelian Sylow section, then perfectness and transfer. In the primitive alternative the joint-kernel argument uses \(b=1\). The normalizer in the symmetric group modulo the primitive image has order prime to 7, and trivial center then turns the action into a perfect inner image. These restrictions give the order of the successive enlargements in the 23 table.

**Lines 1977–2110 and code 4352–4722.** At degree 30 the sole leftover primitive subdegree pattern gives \(B^2=8I+4C,\ AB=BA=4C,\ BC=8A+4B\), hence a forbidden bipartition. In the imprimitive 15-pair case the product of the incident signs changes by the individual flip since the full permutation is even. Orthogonality then forces a multiple of 4. In the tails the omissions 105,189,315 follow from coprimality after dividing a mark by 7. The omission of 126 uses projection and the 9 and 18 actions separately. The substitution \(31\mapsto29\) keeps the true larger denominator for the lower bound on marked fraction. In the core row only the full 18 is deleted, a safe relaxation. The threshold search follows a divisor of every qualifying target and adds absent primes after acceptance, which preserves exact supports. Empty marks, all marked, fixed \(t\le160\) and the large tail are all covered.

At 23 I recomputed the tight first affine row directly by inclusion-exclusion. Its value is
\[
  17456935507353/23276000000000,\qquad
  3/4-\text{value}=64492647/23276000000000>0 .
\]
This is a small but genuine margin. The other affine cases have the stated ceilings, including 47 finite rows after the cases \(t=2,4\). The non-affine 23 computation uses 18,190 masks and 22 rows. The merged 29,31 calculation uses 17,831 and 24. The maximal respective ceilings are 736602 and 749605 millionths. The family of marked parts is defined globally by the subgroup and its local index. Accordingly averaging the weighted inequalities over fibers gives exactly the linear combination of global masses in (54).

### The 17 and 19 cases

**Two descents, lines 3099–3178.** In a \(K\)-active fiber, precisely the \(F\)-inactive parts project to a disjoint packing of \(K/F\). Every other point of that space represents an entire \(F\)-active fiber. Thus the mean uncovered fraction is \(f\), and the mean packing fraction is \(\nu-f\). Off the support all the local quantities, including the error allowance, must be zero. Uniformity applies to the complement of the marks including the holes. The penalties in (79) therefore involve \(\beta+\gamma,\beta_1+\gamma\). With all parts marked the bound is \((1+\lambda)P_S/7-\lambda\sigma=19/40\). The cancellation giving (80) retains the factor \(1+\lambda\). The affine 8 takes precedence when present. Its 7-free partners have index divisible by 8 and its other partners have index divisible by 14.

For (81) the actual union term integrates over holes, giving \(cTf\). The additive error is incurred only if some part survives at all and is bounded separately using the **all-indices** bound \(T_0\). Using \(T\) in place of \(T_0\) in that second term would be unjustified. The report uses \(T_0\). At the larger \(T_0=825/1000\) the margins
\[
  (\sigma-cT)\eta-\sigma(1+\lambda)T_0\varepsilon
\]
are \(4651779/10^{10}\) in the affine row and \(1506747/10^{10}\) in the other. The 17 case has a smaller \(T_0\), so both signs are safe.

**Flows, lines 3183–3240 and code 6292–6463.** I derived the effective atom weights independently. The product of normalization factors is \(6/35\). When the 2-coordinate is exhausted by the 5-threshold, summing the unused 5-coordinate tail multiplies by \(5/3\), giving \(10/35\). Each weight is then divided by the effective integer \(u\). The actual intersection penalty uses the ordinary lcm. Multiplication by \(i\) gives \(\gcd(i,j)/j\) in (82), with the coefficient \(2c\). Crediting to the last and charging to the first is consistent. For the upper closure of a selected antichain, a supplying output lies strictly above a demand in the closure and cannot itself be a selected minimal member. Its capacity cancels only the extra demand. The uncovered arithmetic cells are therefore bounded by the deficit. The same proof works without cell vertices in the second network. A cell of the same label as the future candidate cannot be needed in the first network since that candidate is incomparable with the current row. This explains the strict lookup in the code.

The common grid is a multiple of \(35u\) and of \(10^{13}j\) for each required label. The fifth-root floors define the weights rather than approximating assumed optimal weights. The code checks net flow, capacities and equality with a cut. Total ceilings are **3,122,018** and **1,497,415** billionths against budgets **3,130,000** and **1,500,000**. Separately rounded columns need not sum to the separately rounded total.

**Degree checks, lines 3244–3330 and code 6040–6287.** The 18 and 20 half-set orbits yield 161 and 2 cyclic designs. Conditioning on a point preserves evenness on the remaining letters. The pair-profile tests leave one and two designs. At 17 the fixed-pair stabilizer is trivial and the unique multiplier carrying \((0,1)\) to \((0,3)\) is odd. At 19 the pair cannot even be exchanged. The affine alternatives use the order-9 Sylow and order-5 centralizer arguments, including the exclusion of 51 and 68 at 17. The last 7-exclusion on 18 letters needs a single-cycle and a double-transposition exclusion. Lemma 88 supplies both with the requisite transitivity. The two 7-cycles have a normalizer whose translation kernel maps trivially to the permutation group on four fixed letters. An abelian quotient cannot supply \(S_4\).

For (84) the ordered orbital of valency \(k\) has \(nk\) pairs. The factor 2 strengthening applies only to a unique valency, hence a self-paired orbital. The bitset test uses the correct ceiling and the strict upper endpoint \(r-1\). For (85), conjugating a small change by a stabilizer transitive on blocks avoids any specified set of size below \(k/s\) by averaging. Branching then requires \(2^{\lceil k/s\rceil}\) translates. Both fixed-block congruences are imposed with the stronger divisibility only when the upper bound is below \(p\). The code keeps the unrestricted tails beyond 1,500. A minimal ordinary multiple crossing that cutoff has last prime at most 7 on the \(p'\) side, or at most \(p\) on the other side after removing the first \(p\). Reintroducing missing support primes before filtering the ordinary supports is necessary and is done. The all-indices ceilings are 754151 and 824449 millionths. The packing maxima are 326606 and 326567 against 326610. No circular use of 94 occurs.

### The last two prime sets and the A₇ obstruction

**Lines 3334–3414.** For (86) with nonnegative multipliers, integrate the lower bound on each level set. For fixed exponents the integral of the pointwise maximum dominates each individual product, hence their maximum. This gives the series inequality with product weights even when different subgroups maximize in different steps. Intersections with the steps telescope. The weighted atom bound (87) needs only a weak inequality. Changing both coordinates gives \(P_\psi/P_\Pi=(4/3)(6/5)=8/5\). Keeping the original \(P_\Pi\) in (91) is essential.

The unweighted A₇ comparison really fails. Orders \(4,5,7,9\) give the 19-versus-20 witness of §27. A discount at subgroup **order 5**, that is index **504**, is applied to every such step. The levels of the weighted maximum are the full family through \(2/3\) and the family omitting 5 thereafter, giving (88) with a ceiling. One cannot delete a comparable exceptional order in favor of a smaller weight. The code first forms the ordinary-weight antichain, then optionally adds 5. All 515 families and their one-deletion predecessors are present. I independently got 3,786 total subgroups in 40 conjugacy classes by adjoining single generators and taking conjugates, hence 3,785 and 39 proper. This does not rely on the special Sylow construction. The only underlying orders are the displayed ones, plus 2520 for the full group.

For the special 6,7,9 rule, an intersection of order 3 is normal in both the order-6 and order-9 groups. After translating that intersection to contain the identity, two distinct hits by the order-7 coset would give an element of order 7 normalizing, then centralizing, this 3-group. A₇ has no such element. In the search, pair size zero leaves the underlying subgroup intersection unrestricted. A positive value fixes it exactly. Forest subtractions for the crossing contacts are safe pointwise since the induced subgraph on all sets containing a given point has at most one fewer edge than vertices. The anchored bound charges every remaining contact involving an unplaced coset. A branch without a necessary positive pivot declines certification. Both children of each unresolved arithmetic split must pass.

I separately recomputed the geometry calls for this weighted check. I used the verifier's subgroup lists for these tests, direct set intersections, all nonzero distinct offsets on the fixed line, and no normalizer-orbit pruning. All three negative subgroup-compatibility results, 134 negative three-hit tests at 7 and three at 5 agreed. All 70 distinct successful anchored exclusions were checked again by placing cosets through points of required contacts, with direct cardinalities and the remaining-size lower bound. This is a second check of the geometric exclusions within the arithmetic search. An additional naive Cartesian search of the A₇ cosets was stopped for cost and is not counted as evidence.

**Residuals.** The inclusions \(F\le H\le J\le K\) follow by reversing the inclusions of quotient classes. A quotient of \(K/F\) cannot acquire a forbidden simple quotient. The needed properties of \(K/H\) follow in that way. Properties of \(H/F\) follow from its own residual definition, without treating it as an arbitrary subgroup of a class. A degree-seven action would yield A₇ or the forbidden linear quotient. In degree eight only A₈ remains. The common 7-free stabilizer degree at 14 is even and is distinct from 8,10,12,18. The sufficient divisors for the rest are \(16,20,24,30,36,40,50,54\). In \(H/F\) the additional exclusions of 16 and 20 raise the lower bound to 24. At 16 the action on the eight pairs has image A₈ in the imprimitive case. A small binary kernel would be constant and is excluded by the matching argument. These are restrictions on partners, not a purported classification of all groups of the given orders.

For Lemma 98 the 4,138 support masks over 27 rows give affine and other ceilings 725004 and 654022 millionths. These are below 730000 and 660000 respectively, leaving the two stated \(\eta_x\) allowances. With the new weights (80) becomes \(\mathbb E\eta_x\le(3/4)(19/10)f\).

**Lemma 99, lines 3419–3481.** If some part has \(a=1\), it projects disjointly from every other part. This forces \(b\ge8\) for all, and the 12 exclusion passes to the \(p'\)-part since no other divisor of 12 is at least 8. In the 2,3,5 image at 16, subdegree partitions of 15 after the stated exclusions use only multiples of 5. For a 5-free partner the incidence factor \(m j/\gcd(16,m)\) is prime to 5 when the gcd is 2 or 4, forcing \(16j/\gcd(16,m)\equiv1\bmod5\), which fails. Thus 8 or 5 divides the partner. The weaker row without a full 16 retains \(16\cdot7,16p\). In the 7-bearing alternatives the fixed small projection is disjoint from each other one separately. With a projection of degree 8 and no small inactive part, only the inactive indices must satisfy the A₈ subset test. The others have full index at least \(8p\). In the last row \(p\)-divisible indices have \(p'\)-part at least 9 other than 12, and \(p'\) indices from the active parts are large enough for the remaining ordinary tail. These are exactly the two distinct final rows in the code.

When every \(a>1\), an index below \(8p\) has \(b=1\) and meets every \(F\)-fiber, so it can be paired separately with each other local subgroup. At 11 a nontriply transitive 12-space leaves an image of order 660. A partner at 22 would have order 30 there. Its six Sylow 5-subgroups leave only five nonidentity elements outside them and force a unique Sylow 3-subgroup centralized by a 5-element, impossible since the Sylow 5-normalizer divides 10. At 13 the near degrees are 14,15,16. With \(2p\) present the common stabilizer test uses a cutoff of 300 and a separate larger-divisor allowance. Without it the positive multipliers start with \(3,4,5,7,p\). Degrees 28 and 30 use the primitive incidence test or blocks of size 2. At 15 blocks the lower bound is \(2^8\), enough for this use against 40. The excluded partners have no even divisor greater than 13 congruent to 2 modulo 13. The upper ceilings are as follows.

| \(p\) | Mixed maximum, millionths | All active at \(F\), millionths | Allowed |
|---|---:|---:|---:|
| 11 | 603473 | 589963 | 605000 |
| 13 | 594329 | 594911 | 605000 |

**Final charge, lines 3486–3521.** The series can be chosen through \(J/H,K/H\). Every A₇ step lies inside \(J/H\), since higher factors have the smaller-class description. By the modular identity for intersection with a subgroup containing \(H\), their step indices multiply to a divisor of \([J:H(J\cap U_i)]\). The factor \([K:J(K\cap U_i)]\) is additional. The eight-point affine image is in the smaller class, so the normal image of \(J/F\) there is killed. Thus the extra 8 or 14 divides this additional factor. It need not be coprime to 504. Counting it only as an lcm would not prove the estimate.

The surviving discounted mass is at most \((121/200)/(5/8)=121/125\) times \(f\). For \(j_i\ge s\) shift the whole local threshold by \(504^s\), use (11) and unmerge the additional affine divisor from the \(a_i\) requirement. The resulting independent upper bounds multiply. The geometric charge is
\[
 \sum_{s\ge1}\frac{(2/3)^{s-1}}{3\cdot504^s}=\frac1{1510}.
\]
The two pointwise margins of \(0.03\cdot1510\eta_x-(21/10)(19/10)u_x\) are \(87/1000\) and \(387/2000\). The lost mass is at most \(3f/100\). Hence \(f\le499f/500\). Equation (90) forces \(f>0\) if \(\nu>0\), and \(\nu=0\) would give a DICP in the HS quotient. This closes both cases.

For an arbitrary group with a finite DICP, the last paragraph's induction on the number of different infinite-index subgroups in a proposed finite cover works even if a subgroup supplies several cosets. Replacing the last subgroup uses finitely many cosets of one of the others. Applying the cover result inside the intersection of the finite-index cores rules out the infinite-index parts. Passing to the finite quotient preserves every index. The lower bound is on the **order of that quotient**, with six distinct prime divisors. No assertion requiring every index to have six primes follows.

## Independent finite groups

The Python program below does not import either verifier. It constructs A₅, S₅, A₆ by permutation parity or all permutations. For PSL₂ it generates the projective action by all translations and negative reciprocal, which generate by elementary row operations. The binary field uses \(x^3+x+1\). From one representative of every reached conjugacy class of subgroups it adjoins **every** element outside the subgroup, then takes all conjugates. By induction on a generating sequence this is exhaustive. It enumerates the distinct left cosets of each proper subgroup. The subgroup counts here include the whole group.

| Group | Subgroups | Classes | Proper cosets | Max compatible mass | Arithmetic lists totaling 1 | DICPs | Best ordinary constant in independent test |
|---|---:|---:|---:|---:|---:|---:|---:|
| A₅ | 59 | 9 | 1,018 | 31/60 | 0 | 0 | 8/7 |
| S₅ | 156 | 19 | 4,324 | 41/40 | 2 | 0 | 8/7 |
| A₆ | 501 | 22 | 35,245 | 11/20 | 0 | 0 | 8/7 |
| PSL₂(7) | 179 | 15 | 6,745 | 5/14 | 0 | 0 | 10/9 |
| PSL₂(8) | 386 | 12 | 42,966 | 101/504 | 0 | 0 | 10/9 |
| PSL₂(11) | 620 | 16 | 78,359 | 103/660 | 0 | 0 | 8/7 |

The S₅ arithmetic lists, expressed as subgroup **orders**, are \((1,2,4,5,6,10,12,20,60)\) and \((3,4,5,6,10,12,20,60)\). Both fail the exact coset search. This is a useful check against accidentally treating the sum-of-reciprocals condition as sufficient.

For each ordinary antichain I counted the arithmetic union over a full period and independently by inclusion-exclusion. The best-subset gcd Bonferroni test gives upper bounds \(8/7,8/7,6/5,10/9,20/17,20/17\) in the order of the table. The order-2,3,5 cosets give an actual union of 7 against arithmetic size 8 in the four applicable groups. Orders 2,3,7 give 9 against 10 in the other two. Thus the lower endpoints are attained. For every antichain whose Bonferroni estimate allowed a higher ratio I tested the actual cosets up to the last possible violating integer size. In A₆ these are precisely the five order sets
\[
 (8,10,12,18),\ (4,5,6,9),\ (5,6,8,9),\ (4,6,9,10),\ (8,9,10,12).
\]
No violation occurred. In particular the author's \(C(A_6)\le6/5\) is safe and the independent test gives the stronger value \(8/7\). The source never needs sharpness there. Treat the stronger figures as independently reproducible computational observations if citing them separately.

For the modified comparisons of Theorem 10 in A₅, A₆, PSL₂(7), PSL₂(8), I obtained 20,91,34,50 nonempty proper antichains. Of these 0,12,3,4 respectively exceeded the simple Bonferroni lower bound, and direct enumeration excluded every violating placement. I normalized only the largest coset by left translation and simultaneous conjugation. For a partial union, every remaining subfamily adds at least its Bonferroni bound less the sum of all possible gcd contacts with placed sizes, or zero. The search uses the maximum of these necessary extra amounts. The descending bitset update selects precisely those cosets meeting at least the required number of points of the current union. It cannot consume one point twice. For modified volumes the minimum encoded order vector within a subfamily corresponds to the maximum encoded index vector. This is why the code uses minima in the volume calculation.

## Appendix A. Reproducible independent small-group check

The input labels 5, −5, 6 refer to A₅, S₅, A₆. Labels 7,8,11 refer to projective groups. The optional −7 permutation generator was used separately for the A₇ lattice check. The label “unresolved vs 1” in the output is a count before geometric testing.

~~~python
from itertools import permutations,combinations,product
from fractions import Fraction as Q
from math import gcd,lcm,prod
from collections import Counter,defaultdict
from functools import cache
def perms(q):
 if q in (5,6,-5, -7):
  for t in permutations(range(abs(q))):
   if q==-5 or sum(a>b for a,b in combinations(t,2))%2==0: yield t
  return
 # translations and negative reciprocal on the projective line generate PSL by row operations
 def mul(a,b):
  if q!=8:return a*b%q
  c=0
  for i in range(3):
   if b>>i&1:c^=a
   a=(a<<1) ^ (11 if a&4 else 0)
  return c
 def add(a,b):return a^b if q==8 else (a+b)%q
 gs=[tuple(add(i,a) for i in range(q))+(q,) for a in range(1,q)]+[(q,)+tuple(next(j for j in range(1,q) if mul(i,j)==(1 if q==8 else q-1)) for i in range(1,q))+(0,)]
 a=[tuple(range(q+1))];known=set(a)
 for x in a:
  yield x
  for g in gs:
   u=tuple(x[j] for j in g)
   if u not in known:known.add(u);a.append(u)
def check(q):
 P=list(perms(q));n=len(P);ix={x:i for i,x in enumerate(P)};G=range(n)
 T=[[ix[tuple(x[j] for j in y)] for y in P] for x in P]
 inv=[t.index(0) for t in T]
 conj=[[T[j][inv[i]] for j in T[i]] for i in G]
 @cache
 def close(gens):
  b=[0];a={0}
  for x in b:
   for g in gens:
    y=T[x][g]
    if y not in a:
     a.add(y);b.append(y)
  return frozenset(a)
 reps=[()];allH={frozenset({0})};counts=Counter()
 for gen in reps:
  h=close(gen);counts[len(h)]+=1
  if len(h)==n:continue
  # all single element extensions of every representative, no order/p-group filters
  for g in G:
   if g in h:continue
   j=close(gen+(g,))
   if j in allH:continue
   reps.append(gen+(g,))
   for c in conj: allH.add(frozenset(map(c.__getitem__,j)))
 hist=Counter(map(len,allH));print(q,n,'subgroups',len(allH),'classes',len(reps),'hist',sorted(hist.items()),flush=True)
 assert sum(counts.values())==len(reps) and len(allH)==sum(hist.values())
 orders=sorted(set(hist)-{n});D={s:n//s for s in orders}
 # all arithmetically possible index sets, exact integers
 def sets1(A,u=()):
  yield u
  for j,s in enumerate(A):
   yield from sets1([t for t in A[j+1:] if gcd(D[s],D[t])>1],u+(s,))
 A=list(sets1(orders))
 print('compatible max',Q(max(map(sum,A)),n),'exact totals',sum(sum(a)==n for a in A))
 # actual cosets all masks, closure and partitions
 by=defaultdict(list)
 for h in allH:
  if len(h)==n:continue
  rem=(1<<n)-1
  while rem:
   g=(rem&-rem).bit_length()-1
   b=sum(1<<T[g][x] for x in h)
   assert rem&b==b
   by[len(h)].append(b);rem^=b
 print('cosets',sum(map(len,by.values())), 'exact lists',[a for a in A if sum(a)==n])
 def cover(a,m):
  if not a:return not m
  return any(cover(a[:-1],m^b) for b in by[a[-1]] if m&b==b)
 assert not any(cover(a,(1<<n)-1) for a in A if sum(a)==n)
 @cache
 def B(a):
  if not a:return 0
  return max([sum(a)-sum(gcd(x,y) for x,y in combinations(a,2))]+[B(a[:i]+a[i+1:]) for i in range(len(a))])
 def ordcost(a):return sum(any(j%d==0 for d in map(D.get,a)) for j in G)
 def evaluate(changes):
  def code(x):
   l=[]
   for p in (2,3,5,7,11):
    k=0
    while not x%p:k+=1;x//=p
    l.append(k)
   for c,r in changes:l[r]+=l[c]
   return tuple(l)
  w=list(map(Q,(2,3,5,7,11)))
  for c,r in changes:w[c]/=w[r]
  C={s:code(s) for s in orders}
  def vol(t):return prod(w[i]**min(C[s][i] for s in t) for i in range(5))
  def cost(a):return sum((-1)**(j+1)*vol(t) for j in range(1,len(a)+1) for t in combinations(a,j))
  def anti(A,u=()):
   if u:yield u
   for j,s in enumerate(A):
    yield from anti([t for t in A[j+1:] if not all(x<=y for x,y in zip(C[s],C[t]))],u+(s,))
  rows=[(cost(a)/B(a),a,cost(a),B(a)) for a in anti(orders)]
  if not changes:assert all(ordcost(a)==v for _,a,v,_ in rows)
  print('shift',changes,len(rows),'max',max(rows),'unresolved vs 1',sum(z[0]>1 for z in rows))
  if rows:
   @cache
   def addmin(a,chosen):
    return max(0,max(B(sub)-sum(gcd(i,j) for i in sub for j in chosen) for l in range(1,len(a)+1) for sub in combinations(a,l))) if a else 0
   @cache
   def cover_options(s):
    out=[0]*n
    for i,mask in enumerate(by[s]):
     while mask:
      k=(mask&-mask).bit_length()-1;mask^=1<<k
      out[k]|=1<<i
    return out
   def test(a,chosen,m,v):
    if not a:return True
    bd=v-addmin(a[:-1],chosen+(a[-1],))
    s=a[-1]; need=m.bit_count()+s-bd
    if need>min(m.bit_count(),s):return False
    if need<=0: opts=(1<<len(by[s]))-1
    else:
     rows=cover_options(s); targets=[-1]+[0]*need
     rest=m
     while rest:
      u=rest&-rest;rest^=u
      k=rows[u.bit_length()-1]
      for i in range(need,0,-1):targets[i]|=targets[i-1]&k
     opts=targets[-1]
    if not opts:return False
    if len(a)==1:return True
    while opts:
     low=opts&-opts;opts^=low
     b=by[s][low.bit_length()-1]
     if test(a[:-1],chosen+(s,),m|b,v):return True
    return False
   def exists(a,v):
    return any(test(a[:-1],(a[-1],),sum(1<<x for x in close(g)),v) for g in reps if len(close(g))==a[-1])
   if not changes:
    assert exists((2,3,5 if q in (5,-5,6,11) else 7),7 if q in (5,-5,6,11) else 9)
   if not changes:
    bound=Q(10,9) if q in (7,8) else Q(8,7)
    for z,a,v,b in sorted(rows,reverse=True):
     if z<=bound:continue
     print(q,"over",a,v,b)
     for x in range(b,int(v)+1):
      if v/x<=bound:break
      if exists(a,x):
       bound=v/x;break
    print("sharp",q,bound)
   if changes:
    for z,a,v,b in sorted(rows,reverse=True):
     if z<=1:continue
     assert v.denominator==1 and not exists(a,int(v)-1),a
    print('shift exhaustive pass',q)
  return rows
 evaluate(())
 if q in (5,6,7,8):evaluate(((2,0),) if q in (5,6) else ((3,1),))
for q in (5,-5,6,7,8,11):check(q)
~~~

## Appendix B. Independent large-prime reduction after Theorem 53

This uses the analytic bound from Lemma 34 and the mathematical restrictions of Lemmas 30, 35 and 36. It does not import the source's admission recursion or its support search.

~~~python
from fractions import Fraction as F
from math import gcd,lcm,comb,prod,isqrt
from itertools import product,combinations
def prime(p):return p>1 and all(p%d for d in range(2,isqrt(p)+1))
p0=(2,3,5,7)
def smooth(S,N):
 out=[1]
 for q in S:
  tmp=[]
  for x in out:
   while x<=N:
    tmp.append(x)
    x*=q
  out=tmp
 return sorted(out)
def supports(k):
 # independent maximal cliques on nonempty masks, no up-closure forcing
 X=set(range(1,2**k)); nbr={i:{j for j in X if j!=i and j&i} for i in X}
 def bk(R,P,T):
  if not P and not T:yield tuple(sorted(R));return
  u=max(P|T,key=lambda x:len(nbr[x]&P))
  for j in list(P-nbr[u]):
   yield from bk(R|{j},P&nbr[j],T&nbr[j])
   P.remove(j);T.add(j)
 return list(bk(set(),X,set()))
cl=supports(5);print('maximal',len(supports(4)),len(cl))
P=F(35,8); C=F(657,100)
def tail(S,N):
 return P/(N-1)+sum(prod(F(q,q-1) for q in S[:i])*len(smooth(S[i:],N-1))/N for i in (1,2,3,4))
lim=next(h for h in range(37,2049) if C*tail(p0,h)<1)
print('threshold',lim,'product',C*tail(p0,lim))
# sum 1/d of all p-free d >= p cannot increase as p rises
ps=smooth(p0,30000)
def adm(p):
 # minimum representable sum in each residue class mod p
 A=[0]+[10**9]*(p-1);V=[]
 for d in ps:
  if d<=p or (d<2*p and p in (47,53)):continue
  if A[(d-1)%p]<=d-1:
   V.append(d)
   if A[d%p]<=d:continue
   for i in range(2*p):
    j=i*d%p; A[(j+d)%p]=min(A[(j+d)%p],A[j]+d)
 return V
def measure(p,permitted,lo,k):
 S=p0+(p,)
 w={m:prod(F(1,q-1) for i,q in enumerate(S) if m>>i&1) for m in range(1,32)}
 def remove(d):
  w[sum(2**j for j,q in enumerate(S) if d%q==0)]-=F(1,d)
 for d in ps[1:]:
  if d<lo or d not in permitted:remove(d)
 for i in range(1,k):remove(i*p)
 return max(sum(w[i] for i in R) for R in cl)
def delta(D):
 return sum((-1)**(t+1)*F(1,lcm(*u)) for t in range(1,len(D)+1) for u in combinations(D,t))
hard=[]
for p in range(37,lim):
 if not prime(p):continue
 if C*(P*p/(p-1)-sum(F(1,x) for x in ps if x<p))<=1:continue
 d=adm(p);u=set(d);cost=P*p/(p-1)-sum(F(1,x) for x in ps if x not in u)
 if C*cost<=1:continue
 hard.append(p)
 if p==41:
  assert d[:5]==[42,84,125,126,168]
  u.remove(125)
  rows=[P/42+P*delta((2,3,7))/40-sum(F(1,p*k) for k in (2,3,6,9,10,18)),P/84+(P-1)/40,P/40]
  for a in range(2,5):
   sel=[x for x in u if x==42 or any(0<x%41<=comb(a,j) and x*j%a==0 and (x%41)*j%a==0 for j in range(1,a//2+1))]
   rows+=[measure(p,{x for x in u if any(x%v==0 for v in sel)},42*a,3)]
  for k in range(3,7):
   sel=[x for x in u if any(0<x%41<=comb(k,j) and x*j%k==0 for j in range(1,k//2+1))]
   rows+=[measure(p,{x for x in u if any(x%v==0 for v in sel)},169,k)]
  rows+=[measure(p,u,169,7)]
 else:
  pp=max([P/30001]+[(P-(lcm(2,b)<2*p))/lcm(2,b) for b in d])
  rows=[P/(p-1),measure(p,u,2*p+1,3),pp+(P-1)/(p-1)]
  for m in d:
   if m>=2*p:break
   rows+=[P*(delta([comb(m,i) for i in range(1,m-p+1) if comb(m,i) in ps])+delta([q for q in p0 if m%q==0])/(p-1))]
 print(p,'hard',max(rows)*C,'max in millionths',-(-max(rows)*10**6//1))
 assert C*max(rows)<1
print(hard)
~~~
