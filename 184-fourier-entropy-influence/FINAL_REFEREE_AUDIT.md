VERDICT: MINOR_FIXABLE_GAP

# Independent AI referee audit of Track 184

> **Release note from the editor.** The verdict, hashes, line numbers and objections below concern the original research files. The release incorporates all five groups of corrections. The final replay block below now calls the revised verifier directly. The original source hashes are retained for provenance. The two preliminary files are outside this release. This audit is separate from human peer review.

**Recommendation.** Revise the local proof and verification details below. I found no counterexample to the headline bounds, no loss of a factor of \(\ln 2\) in the product result, and no defect in the three endpoint counterexamples. The endpoint question is correctly cited in the manuscript. The arXiv identifier suggested for it in the review brief belongs to different authors.

I read the report against the certificate, checked the cited preprints and ran independent calculations. This is a mathematical referee assessment. The analytic proofs still require human review. The computations certify particular finite steps or test examples. No claim of exhaustive bibliographic priority follows.

**Replay.** On 12 December 2026, `python3 -B verify_final.py` in the track directory exited **0** with Python 3.14.9. Elapsed time was **4m 58.85s**, with 68.05s user CPU and 0.24s system CPU. All 56 lines of stdout matched lines 2217–2272 exactly. The last line read `PASS  exact arithmetic and outward binary logarithms (144 bits or more)`. The four protected files were left untouched. All line references below are to the reviewed versions. The SHA-256 values were checked before and after the replay.

```text
072417e80e33347a723775ae93867376d7ba72706bcf698a120b63aa7d070102  FINAL_REPORT.md
d090ad7306f30e1fddf65a7aca2f491999152724474ce380dfea1689f810d69e  verify_final.py
263f3c45a70a8c5fa10de1fc20916f0b120248d718b6dd8a3d481fe930d6861b  R1_REPORT.md
8b6cb193a73239d8dd1b33fca3ef664b91277b54f8d49a49d6264abf7952d983  verify_r1.py
```

## Required changes

1. **A false equality in the proof of (S3), report lines 1382–1387 and 1412.** Zero reference weights are expressly allowed. With \(Q(B)=0<w_B\), \(X_B=-\infty\), so this mass never appears in \(A(s)\) for finite \(s\). For example take a fair one-bit character and \(Q\) concentrated at the empty set. Then \(m=1\) and \(A\equiv0\). Replace the claim about its whole-line integral by
   \[
     \int_{\mathbb R} A(s)\,ds =
     \frac{1-\gamma}{\gamma}\sum_{B:Q(B)>0} w_B
     \le \frac{1-\gamma}{\gamma}m .
   \]
   The stated integral of \(B(s)\) is correct. Hölder needs only this upper bound. The constants in (S3)–(S5), (U3), and the combined dimension estimate survive unchanged.

2. **The cross-reference at line 497 gives the wrong arithmetic if followed literally.** (F1) alone sends \(15/2\) to \(77/8=9.625\). Replace the last sentence with “Use (R11) and the two-term bound at lines 499–503 in the regular row of §7.2. At \(x=1\) this gives \(15/2+11/10+3/20=35/4\).” The proof already makes this stronger argument at lines 1077–1113. At line 2197 say that a fair bit has speed zero and nonzero restriction rates. Its mean stays fixed.

3. **One missing estimate in the XOR exponential extension, line 1771.** The entropy proof can add \(4D\) to its volume. The moment proof at lines 1636–1641 uses \(J\), and its high-pivot cutoff has been removed. To justify the proposed replacement \(b\mapsto b+4\), let \(R_h\) be the total mass of singletons with \(u_j>1/2\). The retained predecessor mass is \(P_*=V-R_h=W+R_{\rm low}\le 2J\), since \(R_{\rm low}\le J\). Also \(P_*\le1\) and \(D=V+\Delta\le1-P_*+2J\), using \(\Delta+P_*=J+R_{\rm low}\le2J\). Hence
   \[
       DP_*\le(1-P_*+2J)P_*\le2J
   \]
   by \((2J-P_*)(1-P_*)\ge0\). The extra \(p\)-charge is at most \(4DP_*\le8J\) and the \(q\)-charge remains at most \(J\). This proves the claimed change in \(2b+1\). It also covers missing components with large global pivot probability. The main XOR entropy theorem is unaffected.

4. **Directed comparisons in the verifier need local tightening.** At lines 4065–4066 the lower target uses the lower endpoint of \(\log_2 e\) and the upper target uses the upper endpoint. This tests weaker bounds. At the smallest bias the difference between the true ratio and \(2+4L\) is about \(9.50\cdot10^{-98}\), far below a 144-bit absolute mesh. Use the high endpoint of `precise_loge()` in the lower target and the low endpoint in the upper target. At line 3639 summing lower square roots cannot certify an upper bound on the reference mass. Sum the exact rational `q0` values from 3637 instead. At 588–589 the lower estimate of the proposed majorant suffices to check the entropy drop, but its comparison to \(7.5J\) should use the upper estimate, with `nhi(T-Q(1,6))`, `nlo(r)` and `LU`. The uniform analytic bounds have separate proofs. I reran all three strengthened checks successfully in memory.

5. **Old thresholds in example tests.** Lines 1375–1379 use 10 for one test and the product constant for fair ordinary entropy. Use \(35/4\) and \(\log_2(24+2e)\) respectively for \(m=1\). At 1542 use \(35/4\) for the threshold orbits, at 1628 use \(67/5\) for two overlapping tests, and at 3769 use \(133/4\) for the parity thresholds. These stricter examples all passed. This is a coverage issue. The separate continuous certificates already use the headline constants.

**Other local edits.** Give the two distinct equations at 1129 and 2110 different labels, for example (B1) and (AG1), updating §10. At 532 the drift/slope extension needs \(c>0,\ \beta>0\) and \(B>Ay\) for the final rearrangement with \(y>1\). Without this condition the comparison through the two telescopes remains useful, but a dimension-free conclusion need not hold. For \(g=1,\ p_i=1/4,\ \beta=1/2\) the expected final sum is \(n/16\). The actual choices in (C1) pass. At 2203 delete the comment about a negative rational term in (R6) or identify its intended decomposition. The displayed nonlinearity there is \(3w\ln((1+w)/(2w))\), whose tangent has the correct direction. At 1789–1805 explicitly prune constants before using \(M/D\) or \(\ln(V/D_i)\) and sum over relevant leaves only.

## External statements and normalization

* [Shmalo, October v1, §6.1, pp. 18–19](https://arxiv.org/pdf/2610.16069v1#page=19) uses \(X_i=2y_i-1,\ q_i=\Pr(y_i=1)\). His \(\sigma_i^2=4q_i(1-q_i)=v_i\), even when Track 184 writes the smaller probability as \(p_i\). The bases and squared masses coincide. His \(I_\mu=\sum |S|P(S)\) is the report's \(D\), his \(V_\mu=1-P(\varnothing)\), and \(\Delta_\mu=D-V\). His nonempty natural-log functional divided by \(\ln2\) is exactly \(\mathcal H^+=\sum_{S\ne\varnothing}P(S)\log_2(\nu_S/P(S))\). There is no conditioning of \(P\) on being nonempty. The full Shannon entropy on biased signs would fail on a near-deterministic dictator. Both corrected quantities vanish there. See [§9.2, p. 36](https://arxiv.org/pdf/2610.16069v1#page=36) for the weighted-threshold question, Theorem 6.6 for symmetric thresholds, and Proposition 7.1 and Corollary 7.2 for exact composition.
* **Qualification for lines 7 and 423.** [Theorem A, p. 2](https://arxiv.org/pdf/2610.16069v1#page=2) actually gives \(H\le8.9364746578\ldots\,D_{\min}\), where \(D_{\min}=\sum_i\min(I_i,1-I_i)\le I\). The [3 December note](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-03-codex-wave-log-sobolev.md) also uses \(D_{\min}\). State that (R8) improves their **ordinary \(H/I\) corollary**. It does not by itself prove a better \(D_{\min}\) constant or the same bound on all character multiples. The regularity convention is identical, and means desirability order after orientation.
* [arXiv:2611.06451v1](https://arxiv.org/pdf/2611.06451v1) is *Fourier Entropy Bounds via Approximations* by **Manaswi Paraashar and Nitin Saurabh**. Its §4 is “Moment Inequality.” Do not attribute the endpoint problem to that paper. Lines 9 and 1779 already give the correct [Shmalo paper, §4, p. 3](https://zenodo.org/records/24144341/files/fei-equivalent-forms.pdf?download=1#page=3), [DOI 10.5281/zenodo.24144341](https://doi.org/10.5281/zenodo.24144341), dated 11 November 2026. I fetched the PDF and matched its MD5 to the [record metadata](https://zenodo.org/api/records/24144341), `cf23db18a839af86f03da9d6d64f5766`. It uses the unconditioned fair spectral law for \(S\), followed by the normalized upper-set weights \(P(T)s^{|T|-|S|}\), **including equality**. The quantity is the number added, with no division by variance and no base conversion. Shmalo's \(M=M_1\) agrees with line 1781. The factor \(1/\ln2\) belongs in converting the integrated quantity into bits.

## Mathematical checks by proof

### Product gates, composition, and the pair profile

* **Lines 44–133.** Orthogonality on the reduced cube gives \(\widehat f(S)=\sqrt{\nu_S}\,\mathbb E d_Sf\) and mixed upper-set masses \(\nu_T\mathbb E[(d_Tf)^2]\). A singleton costs at most \(s(u_i)J_i\) nats, using \(\rho_i\ge u_i\), even with signs of the derivative changing. The parity lattice in the integer rounding step works at either tie. For (Q), the tensor step works for vectors because the cubic cross term is bounded by the same norm product. I obtain \(K=4+8/\epsilon\), the stated \(4/3\)-centering factor and the \(k^3\) inside (D). The latter uses **only nonempty** derivative masks. For clarity write \(z_\varnothing=0\) explicitly at 114. The case \(J=0\) is handled before division.
* **Lines 137–162.** In a row of (P) the expected absence charge uses \(W_i(1-\beta_j)\), the presence charge uses \(t_{ij}\), and \(\sum_j t_{ij}=J_i-W_i\). The \(2/3\) thinning gives \(12+24v_j/\beta_j\), also when some indicators are forced under the fair alternative. I get \(C_p=12.4074451232\ldots\) and \(10.8883434702\ldots\) on fair signs. The KL identity, the \(LV\) error in the marginal comparison, and the relaxation through \(W/\Delta\) check out. For fair AND the marginal sum alone is \((n-1)I\), and adding \(I\) gives the displayed \(nI\) scale.
* **Lines 165–415.** The entropy-drop remainder integrates through the zeros of \(G\). For (E′) the interval probability as a function of the triangular mode has its minimum at an endpoint, and reflection selects \(+a\). The squared midpoint ratio averages to at most \(1/\rho\) by excluding the constant mask. Neither step needs monotonicity of the sign. Pivots are antichains on the appropriate predecessor fiber, with independently refreshed inputs of conditional sign variance at least \(\eta v_j\). Short or zero ranks are harmless. In (R3) the \(1/k\) integral is under the law conditioned off the empty derivative mask. The comparison replaces that law's integrated density by one of the same total mass, essential because \(j-J_*/r\) changes sign. In (R4) the discarded length is at most \(mq\), and the two majorant integrals are \(3/4,1/2\). The three integrations in (R5) give the displayed cubic denominator, with the omitted zero-order term only for \(l=0\). The worst \(M\) values for the three rows are \(1,4,1\). Taylor parity, endpoint bounds, and the affine tangents in the certificate have the correct directions. This supports \(11.5\), \(11.4+2\log_2 m\), and \(10.25+\log_2 q\), with the stated extra chain charge for the first two. The count argument uses a conditional **signed mean**. Replacing it by a bound on the pivot support would fail for parity.
* **Lines 417–516.** Revealing from the end gives \(4p\log_2(1/p)\). The geometric length cost is \(Ih_2(V/I)\). The first selected bit contributes \(V=\sum_i\mathbb E c^2\). The strict upper shadows of the pivotal slice belong to \(B\), so conditioning on a random chain gives precisely the affine envelope used in (R10). The gap weights sum to one. For odd \(d\ge5\) their successive ratio is \(1+3/d\), with \(d=3\) handled separately. \(M_{1023}=M_{1024}\), so using the final odd peak for the infinite tail is valid. An independent 54-decimal-digit calculation using descending tail counts checked all 513 knots. The smallest slack among the finite checks for \(m\ge2\) and the tail was approximately \(0.00396248\) bits. The cases \(m=0,1\) permit equality. I obtain \(\log_2(24+2e)=4.87953735988012\ldots\). The two fair corrected branches give at most \(7.471755\) and \(7.479878\) bits. The upper bound \(50/103\) on \(V/I\) is used only when every pivot is small relative to \(V\).
* **Lines 518–608.** The column bound retains the common rare-sign order and the full \(d+1\) in the scale. The maximum-principle pairing has the correct normalization \(N/M\), and the smoothed derivative has invariant multiplier \(1/\sqrt{1+|B|}\). I recover the subtraction \(-\sum P\ln k\), not an extra entropy charge. The secondary \(21+4\log_2m\) route is consistent. At composition the outer mask is determined by the nonempty child parts, so each child is charged with \(D_i(g)/V_i\). First remove constant children. Arbitrarily small positive variances cancel exactly. Zero weights, opposite signs and a consistent tie convention preserve the regular gate after reorientation, while the top logic in a combination may be arbitrary. No independence of different overlapping tests is needed. The disjoint-child assumption is essential when passing to unbounded depth.

### Fair-restriction transfer, conditional blocks and universal estimates

* **Lines 986–1113.** (F2) follows from the chain rule after giving the empty set mass \(A\). The absent-coordinate terms in \(T\) are necessary. I recomputed \(\sum_\xi\lambda_\xi(\xi-m)=\beta,\ \sum_\xi\lambda_\xi(\xi-m)^2=v,\ \sum_\xi\lambda_\xi=1+2m\beta/v\). These are rates. They are allowed to exceed one. The paired squared coefficients lose \((-y^2,y^2)\), giving the three quadratic identities in (F3). On the boundary only the positive fixation remains. At a hypothetical violation the restricted residuals are nonpositive at that same remaining time, hence \(Y'(s)\ge-Y(s)\) along elapsed time. The sign of this comparison and the switching of the boundary speed are correct. Finitely many switches, continuity at zeros, and prior removal of deterministic bits avoid a singular endpoint. No global independence of restriction choices is assumed. The proof uses the fair hypothesis on **all** restrictions.
* The exact replay accepted 181 outer intervals and 1,211 plus 2,487 inner intervals. I also used a separate uniform \(1024\times1024\) subdivision per row as a floating-point diagnostic. The lower numerical margins for the derivative comparison were 0.00773 and 0.01005, and for the pivotal comparison 0.00718 and 0.00405, respectively. Increasing the general baseline above \(7.5\) decreases the difficult term. In the regular row the tangent at \(9/20\) gives \(\ln(480/11),\ln(40/9)\) and thus the extra lower bound on \(W/\Delta\). The two-input limiting ratio is \(2+4/\ln2=7.77078016\ldots\), which rules out extending the fair \(7.5\) unaltered.
* **Lines 1115–1265.** The block split is on original disjoint input blocks. The mixed-mass estimate \(ab\le4z\) uses the triangle inequality between indicator rows. The compact optimizer satisfies both inclusion and support inequalities by its feasible one-sided derivatives. The two-sided term uses Cauchy–Schwarz after the separate \(2^{-|A|}\) and \(2^{-|B|}\) estimates. I recover the mixed deficit loss \(z\), the depth charges \(\log_2 28+1/2\) or \(2L\), and \(2+6L+17/8<12.79\) for the bipartite case. The doubled reference and the singleton centering suffice for (B6). For overlapping parity groups the spanning-tree construction preserves the kernel of the cut map, even with repeated edges. Every traversal edge pays for at most two new crossings. The fair reduction is used before (F1), giving \(33.19229455\ldots<33.25\) by the ordinary-entropy route.
* **Lines 1267–1499.** In the two-copy experiment a disagreement has probability \(v_i/2\). Conditional on this event the two orientations are equally likely, independently across free coordinates. Outside a row's chosen set the average standardized coordinate is \(\psi_i/\sqrt2\). Therefore the array is \(2^{-|A|-|B|}P(A\cup B)\) on disjoint pairs, with overlapping pairs forbidden. The two masks are generally dependent. The stated third and fourth moments give \(69/4\). The mixed references multiply to \(w_{AB}2^{-k/2}\). The finite prefix in (U2) rounds down, the analytic continuation starts at 64 using the inequalities already checked from 32, and \((243/32)^{1/3}<2\) closes the induction. The constants 4096 and 5600 follow. After the local correction to (S3), the cutoff is \(2k\log_2 k\) in **nats**, giving the factor \(2L\) in bits. The one-variable terms, the mixed deficit, the large-\(k\) slope and the small binomial checks give the stated 19 and 25. The final choice of \(x\) uses the same degree cutoff in every row, so the selected pair array is symmetric. The resulting coefficient is \(2/(2+\ln2)=0.7426255848\ldots\).

### Overlap, adaptive queries and programs

* **Lines 610–858.** The two witness events of (O2) may require distinct retained intersections. XOR cancellation over the remaining label subsets proves existence. Resampling gives the two activation bounds, and localizing the fourth moment gives the \(10^{-1/3}\) tail. The assignment to a source component spends each variance factor once, since different source roots cannot share a selected bit. Marks can be redrawn independently per emission. For nested lists the choice of a good planning permutation is existential and incurs no probability charge. Its earliest-bit estimate bounds the total tagged size by \(dk\). The survival projection treats a repeated bit as one input across all scopes and uses Hölder with the global read count. I recover (O7), (L1)–(L2), and (N1), including the special \(8\log_2(r2^{r-1})\) for the direct XOR argument.
* **Lines 859–984.** At a merged node the suffix avoids every previously queried scope on every syntactic path to that node. Conditioning on a history preserves exactly the needed product law. In (T3) unselected histories are summed before coefficient counting. The boundary factors are orthogonal with their original squared norms, and differentiation gives the negative sign in (T4). The \(rk\) count is specific to trees. The two charges at \(x=8+\log_2r\) are bounded by \(3/2\) and \(1/2\) after the \(8+4\log_2x\) term. Thus bit trees get \(10+4\log_2(8+\log_2 r)\). In the moment calculation a maximal unary chain gets one slot and the tilted bound resets on branching. Summing sizes at branching nodes costs at most \(2(k-1)\), leaving enough of the \(4k\) slots. The formulas for \(14(qm^2)^{1/16}\), the ordered list moment and the composition exponent loss agree with this accounting.
* **Lines 1501–1645.** Ordered true/false pairs form rectangles because each step constrains one input only. This avoids an invalid independence claim for repeated signs. For nonliteral leaves the pivot-vector norm bound follows by summing the unate test norms. Discounting, the two-hit stopping rule, and local rank prices give the volumes 48 and 109. The signed pieces may cancel spectrally. The joint-law domination costs \(r\), and it is the minimum over pieces that has its maximum at the empty mask. This order of operations matters. The fair additive costs are \(13.922315\) and \(20.328002\) bits or less. Rounding up and transferring yields \(16.125+4.25\log_2r\) and \(22.625+6.25\log_2r+2\log_2m\). A threshold decision node duplicates its test only, justifying \(2r\). The ordered-success surcharge follows from \(B+388\) and the \(L/32\) tail cost. The nonlinear deletion step uses \(t\le1/8\) in (U12), and the three large-singleton exceptions follow by Parseval.
* **Lines 1647–1775.** The ordered coupling in (V2) compares conditional probabilities against the original product probability at every prefix. The blocks in (V3) must be exclusive. Freezing the marked child at its value at the changing switch keeps the route, since the gate is increasing throughout that switch sequence. The choice of tested predecessor subset in (V6) omits all siblings involving the pivotal bit. The endpoint \(R=36rH\) already gives a trivial bound. The volume is \(128+1+119=248\) in the stated units. The fair cost at zero log parameters is at most \(26.328273\) bits. I get \(28.625+(103/16)\log_2r\) for increasing regular gates with consistent orientations. This proof would break with opposite signs in the same increasing tree.
* For (V7) one must project away **all** fresh inputs. Per retained intersection the variables integrated out have their original law. Taking a union bound incurs \(b_\cap\) without conditioning on the witness choice. The added constant is bounded by \((\ln(1+4/48)+1/4)/\ln2<0.477\) bits. The log coefficients \(9/4,17/4,71/16\) are the respective price coefficients. For the representation claim the relevant order is the prefix dominance order. With two occurrences one sign change either increases both positions or makes a favorable swap. The codes \(10,01\) realize the monotone order. With \(100,011\) the first differing block gives a crossing within that block, hence an antichain. Upward closure is regular. This distinction concerns arbitrary regular gates, since repeated literals in a single weighted threshold combine algebraically.
* **Lines 1848–2066.** The live-width induction excludes a live value on the opposite weak side of the moving mean at each positive-radius segment. The displacement estimate counts each final death once. The stopped mask argument needs a shift only at singleton masks. The missing emission charge for a whole local block is restored by the second term at lines 1955–1961. I obtain \(K/\ln2=16.395165\ldots\), local additive cost \(12.451036\ldots\), and rounding cost \(16.086500\ldots\), within \(17w+30\). In (G3) the simultaneous-node probability for two independent executions is \(\pi_v^2\). Binning and Hölder give \(t^{2p-3}=t^x\). In (G5) assignments of bits to selected nodes determine their order topologically, leaving at most \(r^k\) terms. The singleton bound uses the unmodified coefficient magnitude as an upper bound. With \(x=1/9\) the constants after transfer are below 41.527 and \(C+61.495\), with log coefficient 5. The alternative \(x=1/(8+\log_2r)\) and the factors \(3^b,12^b\) for the repeated-input construction also check out. The theorem requires a syntactic path condition or the explicit compilation step. Semantic read counts alone would not justify conditioning.

## Endpoint counterexamples, lines 1777–1846

I recalculated the endpoint with \(S\) drawn from the entire spectrum. If \(S=\varnothing\), the conditional draw has mean size \(I\), contributing \(P(\varnothing)I\). Forgetting this changes the recursion. For disjoint AND/OR inputs the three outer masses are \(q^2V_u,p^2V_v,V_uV_v/4\). The chance of adding \(u\) given only \(v\) was occupied is \(1-p\). Its conditional size is \(I_u/V_u\). This gives \(pq(1-q)I_u\) after weighting, exactly (S6). The internal excess terms are \(qM_u^++pM_v^+\).

1. **Complete trees.** Neutral probability \(p\in[1/2,3/4]\) gives the increment \(p(1-p)\ge3/16\). The sibling-probability product along a leaf path equals that leaf's influence. The variance quotient telescopes and gives \(M/I\le1-V+\ln n\) after omitting irrelevant leaves. Direct full tables for \(n=2,4,8,16\) gave \(M/I=0.5,0.453125,0.8184204102,0.9041641364\), respectively. At 16 bits \(I=4725/2048\) and \(M=4587213561525/2199023255552\). The bound is asymptotic and does not require the full ratio to increase at each step.
2. **Positive weighted thresholds.** The added weight exceeds the old score range. Raising the cutoff by the new weight implements AND, and retaining it implements OR. With \(q=1/2\), the old-child contribution is at least \(I_{\ell-1}/8\) at each step. The growth estimate \(I_0>2^{d+1}\) follows from the stated central-binomial inequality, and \(d\,2^{-d}I_0/4\) for the nonempty excess yields \(d/8\) for the full ratio. I evaluated the coefficients by binomial multiplicities and summed all superset types directly, independently of the join recurrence. For \((N,d)=(33,1),(129,2)\) I get \(M/I=3.5721259265\) and \(6.3478669783\). Three smaller instances matched exact truth tables, including the individual \(M\) and \(I\) values.
3. **Monotone read-two formulas.** The two slices give the exact identity
   \[
   I=(3/4)^m-\tau b+
     \tfrac12\big[m(3/4)^{m-1}+4m\tau b+\tau I_B\big].
   \]
   The first two terms are the selector influence. Summing the upper sets over both selector possibilities kills their interference. For a nonempty data mask touching \(l\) pairs with \(a\) single and \(c\) double hits, \(k=a+2c\), the coefficient is \(\tau[(-1)^c3^{m-l}+b]\). The upper-set weight is \(2\tau 2^{-k}(3^{m-l}+b)\) and its \(B\)-degree numerator is \(\tau 2^{-k}I_B/2\). Dividing yields \(I_B/[4(3^{m-l}+b)]\). Keeping even \(c\) gives the contribution stated in the paper. Counting with weights \(3,2,1\) and its odd-sign counterpart \(3,2,-1\), then removing the empty choice, gives \((6^m+4^m)/2-3^m\). Thus the ratio is at least \((3/2)^m/16\), or \(\Omega(n^{\log_2(3/2)/8})\). The specified two-level multiplier has minimum \(\sqrt2\), sufficient at height \(8m+12\).
   
   For \(m=2,3,4,5\) with a four-bit \(B\) I checked every data mask, including odd \(c\), and computed the full endpoint directly. These small \(B\)'s do **not** meet the large-influence hypothesis. I separately checked the prescribed large trees by exact rational interval arithmetic with outward rounding on a 512-bit mesh at each recurrence step. In the first \(2m+1\) coordinates the nonempty \(B\)-mask sector has flat factor \((\tau/2)^2\); averaging the number of new first-block bits gives \((2m+1)/4\). In the \(B\)-empty sector I computed the total added first-block degree by summing upper probabilities with each missing bit forced. The reduced formula agreed with direct enumeration for all four small sizes using the prescribed initial AND/OR order. The following entries are rounded. The auxiliary tree uses (S6), while the shared-data calculation is independent of the lower-bound estimate.

   | \(m\) | Height of \(B\) | \(I\) | \(M/I\) | Lower bound |
   |---:|---:|---:|---:|---:|
   | 2 | 28 | 12.52719 | 7.31654 | 0.140625 |
   | 8 | 76 | 64.17188 | 42.62473 | 1.60181 |
   | 16 | 140 | 664.10451 | 688.72640 | 41.05255 |
   | 32 | 268 | 70713.09579 | 431500.60807 | 26964.99270 |

4. **Tilting.** Differentiation with respect to \(\ln s\) gives the conditional variance. Integrating gives \(\sum_S P(S)\ln(\gamma(S)/P(S))\le(\ln2)H\). In the parity-selector witness the data spectrum after summing selector masks is the correct mixture. On the specified masks the two groups have total tilted weights at least \(s^{n+w}/b\) and at most \(4b^{-3/2}\), respectively. At \(w=8\) the last comparison \(b^{-1/4}\ge4b^{-1/2}\) just meets equality. The mass, conditional probability, and size factors give \((1/8)(1/2)(n/2)/(4w)=b/128\). An interval of length \(1/(16b)\) gives \(1/2048\). The endpoint bound is refuted, while the integrated equivalence is untouched.

## Affine-plane ceiling and certificate integrity

**Lines 2068–2175.** The 18 exceptional points are nine disjoint edges with four outward neighbors of each fixed sign at either endpoint. Conditioning on an edge leaves its designated bit fair. The outward contribution is invariant under the endpoint output and the internal and auxiliary contribution is \(I(G_i)/256\). For any shared auxiliary mask the 18 component vectors are orthogonal. If the largest normalized squared component is \(p>1/2\), projection outside its supporting half has mass at most \(1-p\). Therefore the shared conditional entropy is at most \(8+h_2(1-p)\). For \(p\le1/2\), the private entropy is already at least nine. The argument permits sharing across edges subject to the stated independence from the core.

I re-expanded the deficit in (B1) of §10. The residual is \(256c\|\mu\|^2-(16+c)(\sum_i\mu_i)^2\) in the scaled bonus. In particular a nonzero global mean does not contribute its Shannon term to \(\mathcal H^+\). The lower curvature formula uses the negative argument nearest \(-2\) in the admissible range. The lower choice of \(L\) in the verifier is correct since the tangent parameter is negative. The largest proposed \(c\) is conservative by \((\sum_i\mu_i)^2\le9\|\mu\|^2\). The case of large displacements retains the negative entropy term. Omitting it would spoil the numerical precision of the last comparison.

**Independent check.** I rebuilt the core by incidence rather than the verifier's transform, used character sums for all 512 masks, and eliminated directly on the 9-, 17- or 18-dimensional quadratic form. For cancellation I substituted the negative sum of eight coordinates for the ninth mean. With 72 decimal digits, every pivot was positive. The slack \(c(I_0-1)-H_0-\text{bonus}/65536\) after using the proposed upper bounds is shown below. This numerical check complements the exact directed matrix comparisons in the supplied verifier.

| Row in the paper | Minimum elimination pivot, approximately | Slack, approximately |
|---|---:|---:|
| Balanced, small \(s\) | 1337.24 | \(1.118\cdot10^{-13}\) |
| Cancelling, small \(s\) | 19.13 | \(3.591\cdot10^{-12}\) |
| Unrestricted, small \(s\) | 4.84 | \(8.286\cdot10^{-10}\) |
| \(1/225<s\le1/9\) | 36.38 | \(6.557\cdot10^{-7}\) |
| \(1/9<s\le1\) | 43.88 | \(1.286\cdot10^{-4}\) |
| \(1<s\le9\) | 11.74 | \(2.657\cdot10^{-4}\) |

I reproduced \(I_0=261/128\), 2,770 nonzero coefficients, \(H_0=6.77660530900597808251979022189188\ldots\), and the \(Q_{20}\) ratio \(6.521851167347822397084357798334749108\ldots\). The three ceilings \(6.521851213013,\ 6.52185121313,\ 6.521851272\) are supported **within the indicated recursive family and child hypotheses**. For the searches, the anchor fixes global negation, holes have even total size at most 22, and the degree and component tests enforce the stated family. The entropy pruning bound \(10+H_{\rm aux}\) is conservative. Lines 2971–2975 compare an absolute Walsh **multiset**, auxiliary component types and influence. Use “same multiset of absolute coefficients” at report line 2173 if that is the intended finite claim. For a labeled spectrum claim add a pointwise check or an explicit symmetry argument.

**Arithmetic review.** Lines 14–215 reject optimized execution, normalize exact rationals, square outward, and restart when the binary digit is ambiguous. A rational power of two is handled exactly. The signed log-sum and natural-log endpoint choices are correct. A zero logarithmic identity is reduced by splitting cross-sign gcds. The degree-70 exponential tail uses the ratio after term 71, and positive roots are bracketed by checked integer powers. I checked 254 binary/natural log inputs against 540-decimal-digit arithmetic, including rational perturbations down to \(1\pm2^{-1024}\), and checked 45 root brackets by exact exponentiation. The base mesh is 144 binary fractional bits. This is a mesh precision, not a guarantee of 144 significant bits after arbitrary cancellation. Interval overlap alone would be insufficient evidence for exact equality. In the composition and private-edge tests the coefficient identities or exact log cancellations provide that evidence. The sample checks flagged earlier are separate from the exhaustive scalar and matrix bounds. The quoted instrumentation at report line 2212 is not part of the default invocation. Include the instrumentation or limit that sentence to a historical run.

## Independent fuzz results

The first two runs used integer Möbius inversion of the \(0/1\) polynomial and a shift to centered Bernoulli coordinates. This is a separate implementation from the verifier's weighted butterfly. I checked Parseval and the influence of **each** coordinate against direct edge differences by integer equality. Only entropy evaluation and the ancillary real-valued diagnostics used floating point, with `log1p` for ratios close to one. Zero deficits were checked before taking ratios. Counts refer to test cases, and can include duplicate functions.

* The first run checked **11,943** cases through seven bits, including 98 two-bit AND/OR pairs, 1,610 each of weighted gates, Boolean combinations of 2–6 gates, disjoint signed threshold trees, signed read-\(r\) AND/OR formulas, consistently oriented repeated thresholds, XOR forests and count functions, plus 575 arbitrary tables with the fair-restriction comparison. There were 3,362 zero-deficit cases. The bias grid was \(0.0001,0.001,0.01,0.5,0.999,0.9999,0.99\). Weights included zeros, equal values and opposite signed integers of size \(10^{18}\) or \(10^{18}+1\), with cutoffs at and adjacent to ties. The largest observed product ratio was approximately 7.770492. The 827 fair single-gate checks reached ordinary ratio 3.796916 and corrected ratio 6.328643, rounded up.
* The second run added **875** cases, 175 each for adaptive bit trees, merging layered programs, read-two parity thresholds, bipartite quadratic thresholds and compositions of two-test gates. Across the two runs **12,818** cases passed both the conditional pair inequality and the simplified rare-probability form. A further 346 nonzero-deficit arbitrary cases checked (U1), (S2) and the combined dimension estimate. I checked 1,702 one-coordinate losses against (E′) away from extreme numerical cancellation. The accompanying code states the filters and tolerances. No counterexample was found. The tests do not establish the analytic statements for unbounded dimension.

## Attribution changes for the manuscript

* At lines 5–7 and 40 add [Friedgut and Kalai (1996)](https://doi.org/10.1090/S0002-9939-96-03732-X) for the original problem and [O'Donnell, Wright and Zhou (2011)](https://www.cs.cmu.edu/~jswright/papers/fei.pdf) for symmetric functions and read-once decision trees. Include [Chakraborty, Kulkarni, Lokam and Saurabh (2016)](https://doi.org/10.1016/j.tcs.2016.05.006) and [Chakraborty, Karmalkar, Kundu, Lokam and Saurabh (LATIN 2018)](https://arxiv.org/abs/1903.11635) for earlier entropy and random-threshold results.
* Cite [O'Donnell and Tan, Conjecture 1 and Theorem 1](https://arxiv.org/pdf/1304.1347) again at §4.4. Cite [Shmalo, Lemma 7.5](https://arxiv.org/pdf/2610.16069v1#page=28) at 992 for the already sharp AND/OR constant, and his composition identities there or in §4.4. [Wan, Wright and Wu (ITCS 2014)](https://arxiv.org/abs/1312.3003) and [Shalev, Theorem 9](https://arxiv.org/pdf/1806.03646#page=6) are correctly credited at 867. Distinguish the Shannon results from [Arunachalam et al.](https://arxiv.org/abs/1809.09819) on related complexity measures and min-entropy. Add [Paraashar and Saurabh](https://arxiv.org/abs/2611.06451v1) as related work on approximation, if discussing that route.
* At 147 and 423 pin the [2 December partner estimate](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-02-codex-scheduled.md) and [3 December weighted-antichain estimate](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-03-codex-wave-log-sobolev.md) in Mergen's collection. Both are marked unverified by the repository. At 160 point directly to [Han v2, Theorem 1, p. 4](https://arxiv.org/pdf/2312.08271v2#page=4). At 167 and 1513 name [González, MacManus and Pereyra](https://arxiv.org/abs/2606.00246v2) and add [Shmalo's one-coordinate equivalence](https://doi.org/10.5281/zenodo.24126590). The fair logarithmic Sobolev and hypercontractive arguments in §§7.1 and 7.6 should also credit Gross and Bonami–Beckner.
* [Kelman, Kindler, Lifshitz, Minzer and Safra (2020), Theorem 1.3](https://arxiv.org/pdf/1911.10579v2#page=31) is correctly related at 1274. Their restatement uses indicator outputs. Add [Potapov (2026)](https://arxiv.org/abs/2609.21563v1) for the plateaued and partially bent special classes and biased estimates. The plateaued constant 4 is for a different hypothesis from the symmetric finite search.
* At 38 and §§10.1–10.3 cite [Hod](https://arxiv.org/abs/1711.00762) as background and [Numaro's 18-bit certificate](https://doi.org/10.5281/zenodo.21497769) for the seed. [Vats's paper](https://raw.githubusercontent.com/jagritvats/fei-c71-record/main/paper.tex) identifies the affine-plane structure, gives the coupled recurrence and already reports the common-parameter optimum near \(0.002713295442244\) with ceiling \(6.5218512130128777\ldots\). Credit that number explicitly at 2116. The generalized heterogeneous, shared and nonzero-mean comparisons are the relevant extensions. The [71a record table](https://teorth.github.io/optimizationproblems/constants/71a.html) supports the benchmark in line 38.

I did not find an earlier solution to the unrestricted-bias weighted gate question or an earlier disproof of the exact endpoint bound in the sources checked. Keep the priority qualification at line 40.

## Reproducible tests

The code is embedded here so the audit is a single file. Run each Python block in its own namespace from the track directory. The uniform-grid diagnostic uses NumPy. The last block calls the strengthened tests in the released verifier. All other blocks are independent. To run the entire appendix without creating a script, use the following command.

```sh
python3 -B - <<'PY'
from pathlib import Path
import re
source = Path("FINAL_REFEREE_AUDIT.md").read_text()
for i, program in enumerate(re.findall(r"^```python\n(.*?)^```$", source, re.M | re.S), 1):
    exec(compile(program, f"<audit block {i}>", "exec"), {"__name__": "__main__"})
PY
```

### Fuzzing and product spectra

```python
from math import prod, log2, log, log1p, e
from random import Random
from itertools import product
from collections import Counter
from functools import lru_cache
from fractions import Fraction as Q

R = Random(1842609)
D = 10000
bias = [1, 10, 100, 5000, 9990, 9999, 9900]
counts = Counter()
peaks = {}


def record(k, v, limit):
    assert v <= limit + 1e-10, (k, v, limit)
    counts[k] += 1
    peaks[k] = max(peaks.get(k, 0), v)


def norm(a, b):
    if b == 0:
        assert a == 0
        return 0
    return a / b


def lg(a, b):
    return log1p((a - b) / b) / log(2) if a >= b else -lg(b, a)


def spec(f, p):
    N = len(f)
    n = len(p)
    d = D ** (2 * n)
    # Mobius transform gives the integer coefficients of the 0/1 input polynomial.
    c = list(f)
    for i in range(n):
        bit = 1 << i
        for s in range(N):
            if s & bit:
                c[s] -= c[s ^ bit]
    c = [z * D ** (n - s.bit_count()) for s, z in enumerate(c)]
    # substitute indicator = p/D + centered variable, with scale D
    for i, t in enumerate(p):
        bit = 1 << i
        for s in range(N):
            if s & bit:
                c[s ^ bit] += t * c[s]
    mass = [c[s] ** 2 * prod(z * (D - z) for i, z in enumerate(p) if s >> i & 1) for s in range(N)]
    assert sum(mass) == d
    energy = sum(s.bit_count() * a for s, a in enumerate(mass))
    deficit = energy - d + mass[0]
    ent = sum(
        a * lg(4 ** s.bit_count() * D ** (2 * (n - s.bit_count())), c[s] ** 2)
        for s, a in enumerate(mass)
        if s and a
    )
    return (
        norm(ent, deficit),
        norm(ent + (mass[0] * lg(d, mass[0]) if mass[0] else 0), energy),
        mass,
        deficit,
        d,
        ent,
    )


def verify(f, p, k, L, fairgate=False):
    ratio, h, m, dl, d, ent = spec(f, p)
    record(k, ratio, L)
    n = len(p)
    # true one-bit changes as a separate exact energy check
    edge = 0
    extra = 0
    for i, t in enumerate(p):
        bit = 1 << i
        energy = (
            4
            * t
            * (D - t)
            * D ** (n - 1)
            * sum(
                prod((z if s >> j & 1 else D - z) for j, z in enumerate(p) if j != i)
                for s in range(len(f))
                if not s & bit and f[s] != f[s | bit]
            )
        )
        assert energy == sum(v for s, v in enumerate(m) if s & bit)
        edge += energy
        parts = [(s, Q(a, s.bit_count())) for s, a in enumerate(m) if s & bit and s != bit and a]
        W = sum(a for s, a in parts)
        for j, z in enumerate(p):
            if j == i:
                continue
            t = sum(a for s, a in parts if s >> j & 1)
            if t:
                extra += float(t) * max(0, log2(4 * z * (D - z) * W / (D**2 * t)))
    assert edge - d + m[0] == dl
    fair = all(t == 5000 for t in p)
    record(
        "pairfair" if fair else "pair",
        norm(ent - extra, dl),
        (4.35 + (1 if fair else 2 / 3)) / log(2) + log2(9 if fair else 36),
    )
    record("simple", ratio - log2(1 + 4 * sum(min(z, D - z) / D for z in p)), 12.5)
    if fairgate and fair:
        record("R8", h, log2(24 + 2 * e))
        record("R11", ratio, 7.5)
    if dl == 0:
        counts["zero"] += 1
    return ratio


def sign(y):
    return 1 if y else -1


def thresh(n, mon=False):
    w = [
        R.choice([0, 1, 1, 2, 2, 3, 7, 10**18, 10**18 + 1]) * (1 if mon else R.choice([-1, 1]))
        for _ in range(n)
    ]
    s = [sum(w[j] for j in range(n) if x >> j & 1) for x in range(1 << n)]
    cut = R.choice(s) + R.choice([0, 0, 1, -1])
    return tuple(sign(v >= cut) for v in s)


def tree(n, read, kind):
    fam = []
    for i in list(range(n)) * read:
        b = 1 if kind == "mon" else R.choice([1, -1])
        fam.append(tuple(b * sign(s >> i & 1) for s in range(1 << n)))
    while len(fam) > 1:
        R.shuffle(fam)
        u = R.randint(2, min(len(fam), 4)) if kind != "ao" else 2
        w = [R.randint(1, 5) for i in range(u)]
        if kind == "ao":
            w = [1, 1]
        cut = R.randint(1, sum(w))
        if kind == "ro":
            w = [z * R.choice([-1, 1]) for z in w]
            cut = R.randint(sum(min(z, 0) for z in w) + 1, sum(max(z, 0) for z in w))
        new = tuple(sign(sum(z for z, b in zip(w, x) if b == 1) >= cut) for x in zip(*fam[:u]))
        fam = fam[u:] + [new]
    return fam[0]


@lru_cache(None)
def allfair(f, n):
    if not n:
        return 0
    a = spec(f, [5000] * n)[0]
    return max(
        a,
        max(
            allfair(tuple(v for s, v in enumerate(f) if s >> i & 1 == j), n - 1)
            for i in range(n)
            for j in range(2)
        ),
    )


for p in product(bias, repeat=2):
    for f in [(-1, -1, -1, 1), (-1, 1, 1, 1)]:
        v = verify(f, p, "ANDOR", 2 + 4 / log(2), True)
        x, y = (z / D for z in p) if f[1] < 0 else (1 - z / D for z in p)
        assert abs(v - (2 - 2 * sum(z * log2(z) / (1 - z) for z in (x, y)))) < 1e-10
for n in range(1, 8):
    for j in range(115):
        p = [R.choice(bias) for _ in range(n)]
        if j < 7:
            p = [bias[j]] * n
        t = thresh(n)
        m = 2 + j % 5
        fam = [t] + [thresh(n) for _ in range(m - 1)]
        logic = [R.choice([-1, 1]) for _ in range(1 << m)]
        comb = tuple(logic[sum((v > 0) << i for i, v in enumerate(row))] for row in zip(*fam))
        r = 2 + j % 3
        ro = tree(n, 1, "ro")
        ao = tree(n, r, "ao")
        mon = tree(n, r, "mon")
        xor = tuple(a * b for a, b in zip(ao, tree(n, 1, "ao")))
        table = [R.choice([-1, 1]) for _ in range(n + 1)]
        sym = tuple(table[s.bit_count()] for s in range(1 << n))
        for pp in [p, [5000] * n]:
            verify(t, pp, "LTF", 8.75, True)
            verify(comb, pp, "logic", 11.4 + 2 * log2(m))
            verify(ro, pp, "readonce", 8.75)
            verify(ao, pp, "read-r", 16.125 + 4.25 * log2(r))
            verify(mon, pp, "mon", 28.625 + 103 / 16 * log2(r))
            verify(xor, pp, "xor", 16.625 + 4.25 * log2(r + 1))
            verify(sym, pp, "counts", 10.25)
        if n <= 5:
            f = tuple(R.choice([-1, 1]) for _ in range(1 << n))
            g = allfair(f, n)
            v = verify(f, p, "F1", max(7.5, g) + 2.125)
            record("adaptive", v, 10 + 4 * log2(8 + log2(2 ** (n - 1))))
            record("layered", v, 17 * 2**n + 30)
            record("wide", v, 42 + 5 * (n - 1))
print(counts, peaks, allfair.cache_info())

R = Random(7184184)
counts.clear()
peaks.clear()

for n in range(3, 8):
    N = 1 << n
    for j in range(35):
        p = [R.choice(bias) for _ in range(n)]
        rep = Counter()

        def choose(avail):
            if not avail or (len(avail) < n and R.random() < 0.21):
                return [R.choice([1, -1])] * N
            i = R.choice(avail)
            rep[i] += 1
            q = [x for x in avail if x != i]
            a, b = choose(q), choose(q)
            return [a[x] if x >> i & 1 else b[x] for x in range(N)]

        f = choose(list(range(n)))
        r = max(rep.values())
        v = verify(f, p, "adaptive", 10 + 4 * log2(8 + log2(r)))
        record("U4 expansion", v, 16.125 + 4.25 * log2(2 * r))
        w = 1 + j % 4
        # random width-w backward dynamic program with merging (common order)
        nxt = [[-1] * N, [1] * N]
        for i in range(n - 1, -1, -1):
            rules = [(R.randrange(len(nxt)), R.randrange(len(nxt))) for _ in range(w)]
            nxt = [[nxt[b if x >> i & 1 else a][x] for x in range(N)] for a, b in rules]
        v = verify(nxt[0], p, "width", 17 * w + 30)
        record("G1", v, min(42 + 5 * log2(w), 36 + 4 * log2(w) + 4 * log2(8 + log2(w))))
        k = R.randrange(2, 7)
        checks = [0] * k
        for i in range(n):
            for z in R.sample(range(k), R.choice([1, 2])):
                checks[z] |= 1 << i
        t = thresh(k)
        f = [t[sum(((x & s).bit_count() % 2) << j for j, s in enumerate(checks))] for x in range(N)]
        verify(f, p, "parity", 33.25)
        left = (1 << (n // 2)) - 1
        coeff = [
            (1 << i | 1 << j, R.randrange(-8, 9)) for i in range(n // 2) for j in range(n // 2, n)
        ]
        f = [sign(sum(a * int(x & b == b) for b, a in coeff) >= 0) for x in range(N)]
        verify(f, p, "bipartite", 2 + 6 / log(2) + 2.125)

        # Disjoint logic gates on reused scores within children, arbitrary logic at root
        def combined(h):
            a, b = thresh(h), thresh(h)
            tt = [R.choice([-1, 1]) for _ in range(4)]
            return [tt[int(x > 0) + 2 * int(y > 0)] for x, y in zip(a, b)]

        a, b, c = combined(n // 2), combined(n - n // 2), combined(2)
        f = [c[int(a[x & left] > 0) + 2 * int(b[x >> (n // 2)] > 0)] for x in range(N)]
        verify(f, p, "composed combo", 13.4)
        g = tuple(R.choice([-1, 1]) for x in range(N))
        for pp in [p, [5000] * n]:
            fair = all(t == 5000 for t in pp)
            ratio, h, mass, dl, d, ent = spec(g, pp)
            if not dl:
                continue
            val = clip = 0
            for s, z in enumerate(mass):
                if not s or not z:
                    continue
                k = s.bit_count()
                nu = prod(4 * t * (D - t) if s >> i & 1 else D * D for i, t in enumerate(pp))
                l = lg(nu, z)
                clip += z * max(0, l * log(2) - 2 * k * log2(k))
                if k >= 2:
                    val += z * 2 ** (l / (3 * k))
            record("U1", val / dl, 4096 if fair else 5600)
            record("S2", clip / dl, 19 if fair else 25)
            record(
                "joint",
                ratio,
                (49 if fair else 57)
                + 2 / (2 + log(2)) * log2(1 + sum(4 * t * (D - t) / D**2 for t in pp)),
            )
            # actual one-coordinate restriction losses in nats
            for i, t in enumerate(pp):
                w = 4 * t * (D - t) / D**2
                bit = 1 << i
                J = sum(x for s, x in enumerate(mass) if s & bit and s != bit)
                if not J:
                    continue
                rem = 0
                ed = 0
                for b in [0, 1]:
                    sub = tuple(x for s, x in enumerate(g) if (s >> i & 1) == b)
                    _, _, _, df, dc, hc = spec(sub, pp[:i] + pp[i + 1 :])
                    rem += (t if b else D - t) * D * hc
                    ed += (t if b else D - t) * D * df
                assert dl - ed == J
                rho = (J + mass[bit]) / d / w
                rho = min(1.0, rho)
                mode = abs(1 - 2 * t / D)
                x = 1 / rho**0.5
                G = lambda y: y * y * log(y * y) if y else 0
                cost = ((1 + mode) * G(x + 1) + (1 - mode) * G(x - 1) - 2 * G(x + mode)) / (
                    2 * (1 - mode * mode)
                )
                if J * 10**10 > d and rho > 1e-4:
                    bound = 2 if rho == 1 else -2 * rho * log(rho) / (1 - rho)
                    record("E prime", (ent - rem) / J * log(2) - bound - cost, 2e-5)
print(counts, peaks)
```

### Endpoint witnesses and compressed read-two calculation

```python
from fractions import Fraction as Q
from math import comb, log
from itertools import product
from collections import defaultdict


def tab(f):
    n = len(f).bit_length() - 1
    N = 1 << n
    # expand multilinear indicator polynomial centered at 1/2
    a = list(f)
    for i in range(n):
        for s in range(N):
            if s >> i & 1:
                a[s] -= a[s ^ (1 << i)]
    a = [v << (n - s.bit_count()) for s, v in enumerate(a)]
    for i in range(n):
        for s in range(N):
            if s >> i & 1:
                a[s ^ (1 << i)] += a[s]
    w = [x * x for x in a]
    assert sum(w) == N * N
    if n <= 8:
        assert all(
            x == sum(v * (-1) ** ((s & ~y).bit_count()) for y, v in enumerate(f))
            for s, x in enumerate(a)
        )
    den = [0] * N
    num = [0] * N
    for t, b in enumerate(w):
        if not b:
            continue
        s = t
        while True:
            if w[s]:
                den[s] += b
                num[s] += (t ^ s).bit_count() * b
            if s == 0:
                break
            s = (s - 1) & t
    I = Q(sum(s.bit_count() * v for s, v in enumerate(w)), N * N)
    ed = sum(f[x] != f[x ^ 1 << i] for x in range(N) for i in range(n))
    assert I == Q(ed, N)
    M = sum(Q(v * num[s], den[s] * N * N) for s, v in enumerate(w) if v)
    return I, M, Q(f.count(1), N), den, w


def sign(b):
    return 1 if b else -1


f = [-1, 1]
for h in range(1, 5):
    op = min if 2 * f.count(1) >= len(f) else max
    f = [op(x, y) for x in f for y in f]
    I, M, p, _, _ = tab(f)
    print("tree", 2**h, I, str(M)[:75], float(M / I))
    assert Q(3 * h, 16) <= M / I <= float((1 - 2 * p) ** 2) + log(2**h)
for m in range(2, 6):
    n = 2 * m
    z = 1 << n
    B = [sign((x & 3) != 0 and (x & 12) != 0) for x in range(16)]
    IB, _, b, _, _ = tab(B)
    f = [
        sign(
            (x & z and all((x >> (2 * j)) & 3 for j in range(m)))
            or ((x & (z - 1)) == z - 1 and B[x >> (n + 1)] > 0)
        )
        for x in range(1 << (n + 5))
    ]
    I, M, _, den, w = tab(f)
    print("read2", n + 5, I, float(M), float(M / I))
    t = Q(1, 4**m)
    assert I == Q(3, 4) ** m - b * t + (m * Q(3, 4) ** (m - 1) + 4 * m * t * b + t * IB) / 2
    for s in range(1, z):
        k = s.bit_count()
        l = sum(bool((s >> (2 * j)) & 3) for j in range(m))
        c = 3 ** (m - l)
        assert Q(w[s], len(f) ** 2) == t * t * ((-1) ** (k - l) * c + b) ** 2
        assert Q(den[s], len(f) ** 2) == 2 * t * (c + b) / 2**k
        extra = sum((x >> (n + 1)).bit_count() * w[x] for x in range(len(f)) if x & s == s)
        assert Q(extra, len(f) ** 2) == t * IB / 2 ** (k + 1)


# Symmetric first N, d extra coordinates are separate. Compute one coefficient per mask type,
# then enumerate actual superset multiplicities at every type, without binary join formulas.
def maj(N, d):
    weights = [(N + 1) << i for i in range(d)]
    cutoff = N // 2 + 1
    for r in range(d):
        if 2 * sum(
            comb(N, k) for k in range(N + 1) for x in range(1 << r) if k + (N + 1) * x >= cutoff
        ) >= 1 << (N + r):
            cutoff += weights[r]
    f = [[sign(k + (N + 1) * x >= cutoff) for x in range(1 << d)] for k in range(N + 1)]
    if N + d <= 16:
        small = tab([f[(s % (1 << N)).bit_count()][s >> N] for s in range(1 << (N + d))])[:2]
    allw = {}
    scale = 1 << (2 * (N + d))
    for j in range(N + 1):
        a = [
            sum(
                (-1) ** (j - i) * comb(j, i) * comb(N - j, k - i)
                for i in range(max(0, k + j - N), min(k, j) + 1)
            )
            for k in range(N + 1)
        ]
        for t in range(1 << d):
            w = (
                sum(
                    a[k] * f[k][x] * (-1) ** ((t & ~x).bit_count())
                    for k in range(N + 1)
                    for x in range(1 << d)
                )
                ** 2
            )
            if w:
                allw[j, t] = w
    assert sum(comb(N, j) * v for (j, t), v in allw.items()) == scale
    I = M = Q(0)
    for (j, t), v in allw.items():
        P = Q(comb(N, j) * v, scale)
        I += P * (j + t.bit_count())
        den = num = 0
        for (k, x), w in allw.items():
            if k >= j and x & t == t:
                b = w * comb(N - j, k - j)
                den += b
                num += b * (k - j + (x ^ t).bit_count())
        M += P * Q(num, den)
    if N + d <= 16:
        assert (I, M) == small
    print("majority", N, d, float(I), float(M), float(M / I), len(allw))
    assert M / I >= Q(d, 8)


for params in [(3, 2), (7, 4), (9, 3), (33, 1), (129, 2)]:
    maj(*params)

from fractions import Fraction as Q
from math import comb
from functools import lru_cache


class Iv:
    def __init__(s, l, h=None):
        s.l = Q(l)
        s.h = Q(h) if h is not None else Q(l)
        assert s.l <= s.h

    def __add__(s, x):
        if not isinstance(x, Iv):
            x = Iv(x)
        return Iv(s.l + x.l, s.h + x.h)

    __radd__ = __add__

    def __neg__(s):
        return Iv(-s.h, -s.l)

    def __sub__(s, x):
        return s + -x

    def __rsub__(s, x):
        return -s + x

    def __mul__(s, x):
        if not isinstance(x, Iv):
            x = Iv(x)
        a = [s.l * x.l, s.l * x.h, s.h * x.l, s.h * x.h]
        return Iv(min(a), max(a))

    __rmul__ = __mul__

    def __truediv__(s, x):
        if not isinstance(x, Iv):
            x = Iv(x)
        assert x.l > 0
        return s * Iv(1 / x.h, 1 / x.l)

    def rnd(s):
        den = 2**512
        return Iv(Q((s.l * den) // 1, den), Q(-((-s.h * den) // 1), den))


def tree(h):
    p = Iv(Q(1, 2))
    I = Iv(1)
    m = Iv(0)
    for _ in range(h):
        assert p.l >= Q(1, 2) or p.h < Q(1, 2)
        b = p if p.l >= Q(1, 2) else 1 - p
        p, I, m = (
            (b * b if p.l >= Q(1, 2) else 1 - b * b).rnd(),
            (I * 2 * b).rnd(),
            (2 * b * m + 2 * b * b * (1 - b) * I).rnd(),
        )
    return p, I, m


def result(m, h):
    b, I, Mp = tree(h)
    V = 4 * b * (1 - b)
    tau = Q(1, 4**m)
    # z and the m data pairs form the first 2m+1 coordinates.
    # For B mask nonempty the factor on this first block is flat.
    v = tau / 2
    n = 2 * m + 1

    @lru_cache(None)
    def data(e, a, c):  # e=z present, a singles, c doubles
        k = a + 2 * c + e
        x = tau * ((-1) ** c * 3 ** (m - a - c) + (-1) ** e * b) - int(not k)
        return x * x

    @lru_cache(None)
    def upper(e, a, c):
        if h >= 2:
            # sum by adding z and supersets inside each pair, in three products
            i = m - a - c
            s = tau**2 * ((12**i) * 2**a + (4**i) * 2**a * b)
            if not e:
                if a + c:
                    return 2 * s
                return Iv(1)
            return s - 2 * tau**2 * (4**i) * int(not a) * (-1) ** c * b
        raise ValueError("This calculation uses a tree of height at least two")

    ans = v * (Mp + V * Q(n, 4))
    mass = v * V
    D = v * (I + V * Q(n, 2))
    for e in [0, 1]:
        for a in range(m + 1):
            for c in range(m - a + 1):
                u = m - a - c
                k = a + 2 * c + e
                pr = comb(m, a) * comb(m - a, c) * 2**a * data(e, a, c)
                mass += pr
                D += k * pr
                if pr.h == 0:
                    continue
                g = upper(e, a, c)
                add = (
                    (upper(1, a, c) if not e else 0)
                    + (2 * u * upper(e, a + 1, c) if u else 0)
                    + (a * upper(e, a - 1, c + 1) if a else 0)
                    + I * v * v * 2 ** (n - k)
                )
                ans += (pr * add / g).rnd()
    assert mass.l <= 1 <= mass.h
    chk = Q(3, 4) ** m - b * tau + (m * Q(3, 4) ** (m - 1) + 4 * m * tau * b + tau * I) / 2
    assert D.l <= chk.h and chk.l <= D.h
    rat = ans / D
    if h > 2:
        assert I.l >= 8 / tau and D.h <= tau * I.l and rat.l >= Q(3, 2) ** m / 16
    print(
        m,
        h,
        "I",
        float(D.l),
        "M",
        float(ans.l),
        "M/I",
        float(rat.l),
        "width",
        float(rat.h - rat.l),
        "target",
        float(Q(3, 2) ** m / 16),
    )
    return rat


for m in range(2, 6):
    n = 2 * m
    z = 1 << n
    B = [sign((x & 3) == 3 or (x & 12) == 12) for x in range(16)]
    f = [
        sign(
            (x & z and all((x >> (2 * j)) & 3 for j in range(m)))
            or ((x & (z - 1)) == z - 1 and B[x >> (n + 1)] > 0)
        )
        for x in range(1 << (n + 5))
    ]
    I, M, _, den, w = tab(f)
    ratio = result(m, 2)
    assert ratio.l <= M / I <= ratio.h
for m in (2, 3, 5, 8, 12, 16, 24, 32):
    result(m, 8 * m + 12)
```

### Gap envelope

```python
from math import comb
from decimal import Decimal as F, getcontext
from fractions import Fraction as Q

getcontext().prec = 54


def dec(x):
    return F(x.numerator) / F(x.denominator)


def log2(x):
    return x.ln() / F(2).ln()


beta = log2(F(3))
L = 1 / F(2).ln()
knots = {Q(0)}
table = []
last = Q(1, 2)
for d in range(1, 1025):
    den = 2**d
    M = Q(comb(d, d // 2), den)
    if d > 2 and d % 2 == 0:
        continue
    masses = [1]
    for j in range(1, d + 1):
        masses.append(masses[-1] * (d + 1 - j) // j)
    s = den
    num = 0
    prev = 1
    for v in masses[:-1]:
        s -= v
        if v * (v - 1) * prev > num * s:
            num = v * (v - 1)
            prev = s
    A = Q(num, prev * den)
    if A:
        knots.add((M - Q(1, den)) / A)
    j = (d + 1) // 2
    new = Q(1, 6) if d == 1 else Q(1, 12) if d == 2 else Q(comb(2 * j, j), 4**j * 6 * (j + 1))
    table.append((d, dec(M), dec(A), F(1) / den, log2(dec(last / new))))
    last = new
worst = (10000, None, None)
for x in sorted(knots):
    a = dec(x)
    z = 1 + 2 * (
        (a + 1) * log2((a + 1) / (a + F(".5"))) + (a * log2(a / (a + F(".5"))) if a else 0)
    )
    for d, cap, slope, start, jump in table:
        u = min(cap, slope * a + start)
        z += jump * u
        if d >= 2:
            loss = 3 + beta - z - beta * u
            if loss < worst[0]:
                worst = (loss, d, x)
    slack = 3 + beta - z - 3 * L * table[-1][1]
    if slack < worst[0]:
        worst = (slack, 1025, x)
print(len(knots), "min R10 slack", worst[0], "m", worst[1], "x", float(worst[2]))
assert worst[0] > 0
print("fair H/I constant", log2(24 + 2 * F(1).exp()))
print("pair", (F("4.35") + F(2) / 3) * L + log2(F(36)), F("5.35") * L + log2(F(9)))
print("asymptotic", 2 / (2 + F(2).ln()))
```

### Affine-plane calculation

```python
from decimal import Decimal as F, getcontext
from itertools import product
from functools import lru_cache

getcontext().prec = 72
L = 1 / F(2).ln()


@lru_cache(None)
def log2(x):
    return F(x).ln() * L


def phi(x):
    return -x * x * log2(x * x) if x else F(0)


cells = list(product(range(3), repeat=2))


def group(x):
    G = {ij for k, ij in enumerate(cells) if x >> k & 1}
    plus = len({i for i in range(3) if all((i, j) in G for j in range(3))}) or any(
        all((i, j) in G for i in range(3)) for j in range(3)
    )
    minus = any(
        all((i, (a * i + b) % 3) not in G for i in range(3)) for a in [1, 2] for b in range(3)
    )
    assert not (plus and minus)
    return 1 if plus else -1 if minus else 0


f = list(map(group, range(512)))
holes = [i for i, v in enumerate(f) if not v]
assert len(holes) == 18
edges = []
for x in holes:
    pair = [i for i in range(9) if x ^ 1 << i in holes]
    assert len(pair) == 1
    i = pair[0]
    if x >> i & 1:
        edges.append((i, x, x ^ 1 << i))
edges.sort()
assert [x[0] for x in edges] == list(range(9))


def ch(s, x):
    return (-1) ** ((s & ~x).bit_count())


A = []
R = []
for s in range(512):
    A.append(F(sum(ch(s, x) * f[x] for x in range(512))) / 2)
    R.append([F(ch(s, x) + j * ch(s, y)) / 2 for j in (-1, 1) for i, x, y in edges])
H = F(16) + sum(phi(x) for x in A) / 65536
I = (
    sum(
        (s.bit_count() * a * a + sum((s.bit_count() + 1) * v * v for v in u[9:]))
        for s, (a, u) in enumerate(zip(A, R))
    )
    / 65536
)
assert I == F(261) / 128
print("seed", H, I, H / (I - 1), len([x for x in A if x]) + 9 * 256)


def bonus(t):
    return sum(phi(a + t * sum(row[:9])) - phi(a) for a, row in zip(A, R)) - 2304 * phi(t)


def S(p):
    return sum(p**i for i in range(4))


p = F(57) / 256
h = H * S(p)
d = (I - 1) * S(p)
t = p**4
for i in range(20):
    p = (57 + t) / 256
    h, d, t = S(p) * (H + bonus(t) / 65536 + 9 * h / 256), S(p) * (I - 1 + 9 * d / 256), p**4
print("Q20", h / d)
t0 = F("0.002713295442244")
flat, cancel, allmeans = map(F, ("6.521851213013", "6.52185121313", "6.521851272"))
for j, alpha, smin, Rmax, cap in [
    (50, 0, 0, "0.225", flat),
    (23, 0, 0, "0.225", cancel),
    (14, 0, 0, "0.225", allmeans),
    (11, 45, F(1) / 225, 1, flat),
    (3, 150, F(1) / 9, 3, flat),
    (1, 50, 1, 9, flat),
]:
    t = t0 if not alpha else F(0)
    dim = 9 if j == 50 else 17 if j == 23 else 18
    G = [[F(0)] * 18 for _ in range(18)]
    lin = [F(0)] * 18
    for a, row in list(zip(A, R))[1:]:
        u = a + t * sum(row[:9])
        if u:
            z = max(F(-2), -F(Rmax) / abs(u))
            cur = log2(u * u) + (-phi(1 + z) - 2 * L * z) / (z * z)
            for i, v in enumerate(row):
                lin[i] -= 2 * u * v * (log2(u * u) + L)
        else:
            cur = L - j
        for i, v in enumerate(row):
            if v:
                for k, w in enumerate(row):
                    if w:
                        G[i][k] += v * w * cur
    for i in range(9):
        G[i][i] += 256 * (log2(225) - 3 * L) if t else -1000
        if t:
            lin[i] += 512 * t * (log2(t * t) + L)
        G[i + 9][i + 9] -= 256 * allmeans
        for k in range(9):
            G[i + 9][k + 9] += 16 + allmeans
    for i in range(18):
        G[i][i] -= alpha
    if t:
        assert max(map(abs, lin)) < F("1e-11")
    else:
        assert all(32 < z < 33 for z in lin[:9]) and max(map(abs, lin[9:])) < F("1e-60")
    if dim == 17:
        for i in range(17):
            for k in range(17):
                G[i][k] -= (
                    (i >= 9) * G[17][k] + (k >= 9) * G[i][17] - (i >= 9 and k >= 9) * G[17][17]
                )
    pivots = []
    for i in range(dim):
        pivots.append(G[i][i])
        assert G[i][i] > 0
        for r in range(i + 1, dim):
            for s in range(i + 1, dim):
                G[r][s] -= G[r][i] * G[i][s] / G[i][i]
    b = 45 * L / (2**j) + (bonus(t) + F("1e-9") if t else F(1) / 2 - alpha * smin)
    slack = cap * (I - 1) - H - b / 65536
    assert slack > 0
    print(j, "min elimination pivot", float(min(pivots)), "slack", float(slack))
```

### Transfer comparison on a uniform grid

```python
import numpy as np

l = np.arange(1024) / 1024
h = l + 1 / 1024
ln = np.log
E = np.exp2
L = ln(2)
B = 2 + (2 / 9) * (E(1 - l) - 1)
a = lambda t: ln(480 / 11) + L * (2 * t + (2 * t - t * t) / 9)
b = lambda t: ln(40 / 9) + L * (0.8 * t - 0.225 * t * t)
kap = lambda t: (1 + t) * np.log1p(1 / t) - 1
d = lambda t: (1 + t) * ln(1 + t) - t * ln(t)
As = lambda t: 0.4 + (t + t * t) / 2
err = 0.8 - 0.45 * h - kap(As(l)) - np.maximum(0, B + 1 + ln(As(h)) + b(h) - a(l))
assert min(err) > 0
print("b margin", min(err))
for regular in [False, True]:
    if regular:
        k = lambda t: L * (7.5 + 1.1 * t + 0.15 * (1 - (1 - t) ** 5))
        kp = 1.1 + 0.75 * (1 - h) ** 4
        u = lambda t: 1.84 + 2 * t - t * t + 0.5 * t**3
        A = lambda t: 1 / (2 + 6 * t)
    else:
        k = lambda t: L * (7.5 + 2.275 * t - 0.19 * t * t + 0.04 * t**3)
        kp = 2.275 - 0.38 * h + 0.12 * h * h
        u = lambda t: 1.84 + 2.5 * t
        A = lambda t: 5 + 0 * t
    gamma = lambda t: 1 / (u(t) ** 2 - 1)
    w = 0
    if regular:
        w = ((k(l) - a(h)) / b(h) - gamma(l)) / (1 + gamma(l))
        wu = ((k(h) - a(l)) / b(l) - gamma(h)) / (1 + gamma(h))
        assert np.all((0 < w) & (w <= wu) & (wu < 1))
    P = B + kap(A(h)) * gamma(l)
    cost = P + d(A(l)) - k(l)
    err = kp - P - np.maximum(w * cost, cost)
    y = 1 + (u(h)[:, None] - 1) * np.arange(1025)[None, :] / 1024
    z = y[:, 1:]
    s = 2 * np.ones_like(z)
    s[:, 1:] = 4 * ln(y[:, 1:-1]) / (y[:, 1:-1] ** 2 - 1)
    g = lambda t: 2 * t * t * ln(t)
    m = E(h[:-1, None]) - 1
    y = z[:-1, :]
    cm = ((1 + m) * g(y + 1) + (1 - m) * g(y - 1) - 2 * g(y + m)) / (2 * (1 - m * m))
    y = z[-1, :]
    c1 = y + 1 + 2 * ln(y + 1) + 0.5 * (y - 1) ** 2 * ln((y - 1) / (y + 1))
    err2 = k(l)[:, None] - s - np.vstack([cm, c1])
    print("regular", regular, "k margin", min(err), "pivot margin", np.min(err2))
    assert min(err) > 0 and np.min(err2) > 0
```

### Replay of the stronger comparisons

The reviewed code needed temporary replacements. The released code already includes the changes described in items 4 and 5.

```python
import verify_final as v

v.gate_tests()
v.orbit_gates()
v.large_mixed_test()
v.graph_tests()
v.fair_gap_test()
v.universal_tests()
v.and_limit_tests()
print("strengthened checks passed")
```
