VERDICT: MINOR_FIXABLE_GAP

# Referee report on Track 183, Stage 2

**The bound survives at 72.** I found one missing implication in the stronger three-position assertion at [R2_REPORT.md:63](R2_REPORT.md#L63). The repair below uses the four-cap and the nonextension argument already available there. The main bound uses only the last-position case, which already works. I found no counterexample to the numerical bounds, no unsafe symmetry reduction, and no false acceptance in the proof engines.

Both requested processes exited 0, and a third implementation accepted all 63 streams. The result supported by this audit is \(33\le ES(7)\le72\). A set avoiding a convex heptagon has one projection vertex, at most 46 retained points and at most 24 rejected points. This totals 71. The first size forced by the proof is therefore **72**. The standalone estimate \(D_7\le28\) is a separate result. The public comparison I could verify was 81 in Schroeder's September 2026 preprint. The difference is nine. Priority and formal verification remain open questions.

## 1. Correction required before publication

The issue is the sentence claiming \(FVt_3<0\) by appending \(t_3,t_4\) to a four-cup with final edge \(FV\). Write \(ijk>0\) for a positive turn. That inference also needs \(Vt_3t_4>0\). The given five-cup starts at \(w\). If \(w<V\), the order \(V<t_3\) and the cup alone do not imply this sign. For example, take \(F=w=(0,0)\), \(V=(1,-100)\) and \(t_i=(i+1,(i+1)^2)\) for \(1\le i\le4\). Then \(w,t_1,t_2,t_3,t_4\) is a cup, \(FVt_3>0\), and \(Vt_3t_4<0\). This only refutes the unqualified local inference. The prefix assumptions rule out this example.

**Insert the following argument after obtaining \(Cwt_1<0\).**

> If \(w<V\), the four-cap \(ABCw\) cannot extend to any later point of the prefix. Thus \(t_1>V\), since \(Cwt_1<0\), and \(CwV>0\). Consequently
> \[
> m(w,V)>m(C,w)>m(w,t_1).
> \]
> Since \(w<V<t_1\), the weighted mean identity gives \(m(V,t_1)<m(w,t_1)<m(t_1,t_2)\). Hence \(V,t_1,t_2,t_3,t_4\) is a cup. The same conclusion holds directly when \(w=V\).

Now \(Vt_3t_4>0\) follows by heredity. If \(FVt_3>0\), the promised six-cup exists. The rest of the proof goes through. Equivalently, reduce the entire assertion to the last-position case by replacing \(w\) by \(V\) in the outgoing cup.

**Effect on dependencies.** In proving \(Z\le19\), the selected 20 points include the terminal point as their last point. Thus \(w=V\). The cases F3 and J1 use precisely this weaker statement when the 20 low owners would include the last ordinary vertex. The noncrossing refinement to 42 uses the stronger three-position assertion and needs the inserted argument. The estimate 46 only needs the earlier estimate 43 for that branch. No proof file, SAT instance, or numerical conclusion needs to change.

A second small editorial correction concerns [line 19](R2_REPORT.md#L19). Schroeder uses \(C_n,D_n,M_n(a,b)\), with caps first. Here \(B_7=M_7(5,6)\), and \(B'_7,T,Z\) should be introduced as local notation. In particular his Lemma 5.4(i) already gives the through-point upper bound 13 and (ii) gives the upper bound 19 for the last-position problem. His Corollary 5.5 already gives the consequence about twenty starters. Credit those explicitly when stating the independent proofs. The stronger three-position assertion, sharpness witness and the less restrictive terminal maximum \(T\) are different claims.

## 2. Live literature check on 12 December 2026

**81 was the strongest explicit general planar upper bound I could substantiate.** I checked the [author's PDF, Theorem 1.1 and pp. 2, 8–10](https://michaelschroeder.ai/research/ErdosSzekeres/erdos_szekeres_upper_bounds_v1.pdf), [companion](https://michaelschroeder.ai/research/ErdosSzekeres/companion), [Zenodo record](https://zenodo.org/records/22842891) and [latest-version endpoint](https://zenodo.org/api/records/22842891/versions/latest). The latter resolved to record 22842891, version 1, dated 19 September 2026. The author's PDF and the Zenodo PDF had identical SHA-256 `f47c8cc16d4a1d8a5d483b79aa98f97c57919822dcd37dac1b17a757e919f4c5`. The comparison is \(49+(25+5)+2=81\). Schroeder gives \(M_7(5,6)=25\) in Theorem 5.2. His companion describes native evaluation and disclaims external peer review. I checked the statements and attribution without rebuilding his Lean archive. No part of this audit relies on that build.

I searched arXiv titles and abstracts, Zenodo, DataCite, OpenAlex, Crossref and indexed public pages for variants of “convex heptagon(s)”, “convex 7-gon”, “happy ending”, “Erdős–Szekeres”, “ES(7)”, “33-point” and Schroeder's name. The arXiv date queries included 19 September through 12 December 2026. I also checked recent records returned by broader title and abstract queries. Index coverage, release delays and unindexed manuscripts prevent a guarantee of absolute priority. In particular, a claim of “nine below Schroeder v1” is verifiable.

* [Hu, Shao and Shen, arXiv:2611.29344v4, 7 December](https://arxiv.org/abs/2611.29344v4) improve the asymptotic exponent to \(n+O(n^{1/3})\). Their result supplies no explicit bound below 81 at seven. The same distinction applies to [Suk](https://arxiv.org/abs/1604.08657) and [Holmsen, Nassajian Mojarrad, Pach and Tardos](https://arxiv.org/abs/1710.11415). The earlier explicit [Nassajian Mojarrad–Vlachos](https://arxiv.org/abs/1510.06255) expression gives \(\binom95-\binom64+2=113\).
* [Jung, version dated 9 December](https://zenodo.org/records/24982827) reports a pentagon certificate and a 32-point heptagon-free example. Its 33-point computation did not finish. [Dumitru](https://arxiv.org/abs/2512.24061) treats subfamilies. The [Zeng record](https://papers.ssrn.com/sol3/Delivery.cfm?abstractid=7334758) is marked withdrawn. None supplies a stronger unrestricted bound. [Romig](https://zenodo.org/records/22998974) imposes recursive table hypotheses. [Wu](https://zenodo.org/records/24741749) assumes recursive separation. [Toward Satisfiability Modulo Realizability](https://arxiv.org/abs/2607.02958) also forbids empty hexagons. Its 23 does not answer the unrestricted problem. I found no explicit seven-point bound supported by the probabilistic simulation and unspecified recursion in [Anderson's earlier record](https://zenodo.org/records/17490793).
* The report correctly cites [Baek and Balko, SoCG 2025, §4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.13/LIPIcs.SoCG.2025.13.pdf#page=7) for the recursive separated construction. The integers and scales here are independently checkable choices. For attribution add [Erdős–Szekeres 1935](https://www.numdam.org/item/CM_1935__2__463_0/) for the original problem and [1960–61, §2](https://www.renyi.hu/~p_erdos/1960-09.pdf) for the lower construction. The projective method goes back to [Tóth–Valtr](https://doi.org/10.1007/PL00009363). For the three-chain bridge cite [Norin–Yuditsky, Claim 3.3](https://arxiv.org/pdf/1509.03332) together with Schroeder's Lemma 3.1.
* [Szekeres–Peters, 2006](https://doi.org/10.1017/S144618110000300X) and [Marić, 2019](https://doi.org/10.1007/s10817-017-9423-7) concern \(ES(6)=17\). [Scheucher's SAT paper](https://doi.org/10.57717/cgt.v2i1.12) is dated 2023. [Heule–Scheucher, TACAS 2024](https://doi.org/10.1007/978-3-031-57246-3_5) concerns a six-hole in every 30-point set. See also the [ITP formalization](https://doi.org/10.4230/LIPIcs.ITP.2024.35). I did not locate a joint 2022 Heule–Scheucher heptagon result. The [SAT 2022 entry in Scheucher's bibliography](https://dblp.org/pid/175/1755.html) is about Rota's basis conjecture. These historical citations were suggested in the review request. They are largely absent from Stage 2 and are not premises of its proof.

## 3. Audit of the geometric reductions

I read the entire 617-line report, including the additional structure claims and examples. The line references below refer to its audited version.

### Signs, chains and the two terminal counts

* **Lines 13–27.** An input shear has determinant one, and two distinct points forbid at most one shear parameter for equality of abscissae. It preserves any existing collinearity, so general position is needed from the outset. No shear is validly inferred to preserve a previously imposed ordering. The determinant for increasing abscissae is the product of the two consecutive positive widths times the difference of successive slopes. Left-right reflection changes the determinant sign and reverses the order of three rows, preserving the chronological sign. Reflection in a horizontal line changes the color. Chord slopes are width-weighted means. The supporting-line and two-boundary arguments give a convex set of size \(p+q-2\), with no shared interior vertex. The prohibited sum is at least nine. A single seven-chain is covered using the two-point opposite chain.
* **Four-point rule.** For slopes \(u<v>w\), alternation of the two middle signs against the endpoint signs would force both \(u>w\) and \(w>u\). Equal endpoint signs force all signs equal by heredity. Negating the signs covers the other case. A chronological sign is a property of the increasing triple, irrespective of how its potential owners were named. This is the reason permutation parity is absent in the unordered-triple variable.
* **Lines 29–51.** B26 is hereditary. T24 keeps 23 earlier members plus the actual last member of a larger restricted subset, then the four later witnesses. They are distinct, and the whole selected set lies in one balanced ambient set. No other starter is required. This proves \(T\le23\) once the exclusion is certified. The size-25 example cannot be used to replace 23 under this extra condition. Joining a five-cup and four-cap at their endpoint gives either six cup vertices or five cap vertices, proving \(B'_7=B_7\).
* The five-cup starts and five-cap ends in a balanced set are disjoint by the two possible joining turns. An empty class gives 25 after any necessary color exchange, or 35 by the rectangle bound. In the crossing case \(b<a\) the left subset ends at \(a\), the right one starts at \(b\). Reversal plus color exchange gives the right-hand terminal bound. An uncovered point in \([b,a]\) would belong to both disjoint classes. Double counting an overlap only raises the estimate. The same argument applies after color exchange. In the noncrossing case the strict prefix before the first five-chain end has size at most 20. The suffix includes that end, has no opposite five-chain and has size at most 23 by reversal. A tie for first end causes no loss. Thus \(\max(35,46,43)=46\).
* **Lines 53–65.** The 20 ideals of the \(3\times3\) rectangle must all occur. The proper supersets listed for \(C,D\) put both before \(w\). The successive one-cell differences along \(AB,BC,DE,EF,FV\) have first coordinate three. The two along \(AH,HD\) have second coordinate three. Nonextension within the prefix forces \(ABCw,DEFV\) to be caps and \(AHD\) a cup. Apply the correction in §1. Then \(ABCwt_1,DEFVt_3\) are five-caps, so \(HDt_1\) and \(Dt_1t_2\) must both be negative by the opposite four-cups. The four-cap ending in \(HD\) now extends twice. This proves the claimed three positions and \(Z\le19\). For the refinement, a full prefix of 20 confines opposite starters to positions 1 through 17, leaving at most 25 others by B26. Otherwise \(19+23=42\) suffices.

### Projection, greedy rejection and the bridge

* **Lines 128–145.** At a hull vertex a strict supporting direction exists. With all nonroots at positive height, \((x,y,1)\mapsto(x,-1,y)\) has determinant \(+1\) and positive normalizers. Equal \(x/y\) would make two points collinear with the root. The root row \((0,-1,0)\) gives determinant \(X_i-X_j<0\) against two normalized nonroots with \(X_i<X_j\). Hence a projected six-cap gives a clockwise convex seven-set with the root. Nonroot convexity is preserved by the signs of supporting edges. Exactly one vertex is lost.
* At rejection a point is the new leftmost point, and the five existing witnesses remain retained forever. Into any rejected \(x\), a preceding edge must turn down to the first successor of its retained six-cup, or it prepends to make a seven-cup. Even an ambient five-cap ending at \(x\) is therefore impossible. A four-cap in the rejected class extends to an ambient five-cap.
* I checked the bridge with the notation of lines 136–143. A negative \(fsq\) immediately extends the cap. Otherwise \(m(f,s)<m(s,q)\). For \(q<t\), positive \(sqt\) gives a seven-cup, negative gives the six-plus-three polygon, with \(q\) above the chord and hence outside the cup. For \(q>t\), positive \(utq\) extends \(P\). If \(t\) is below \(sq\), use \(m(t,q)>m(s,q)>m(q,J_3)\) in \(u,t,J'\). When \(t\) is above \(sq\) and \(u\) is too, \(m(f,s)<m(s,q)<m(s,u)<m(u,t)\) appends \(u,t\) to \(F\). Otherwise \(vuq>0\) replaces \(t\) by \(q\) opposite \(stq<0\), or \(vuq<0\) and \(m(u,q)>m(s,q)>m(q,J_3)\) give \(v,u,J'\) a six-cap. These are exhaustive strict comparisons. The needed \(q\ne t\) follows from rejection versus retention. This proves the residual junction condition for \(R\).

### Six-cup endpoints and the final reduction to 24

* **Lines 149–155.** A residual six-cup ending \(p,e\) forces \(peu<0\) for any later \(u\). A three-cap from \(e\) would make \(p\) a forbidden junction. Therefore the endpoints \(E\) are right roots in the residual, form a cup and number at most six. For six endpoints a six-cup to \(e_2\) must start at \(e_1\). A later start admits prepending \(e_1\). An earlier one gives a positive chord turn through \(e_1\) and so prepends to all six endpoints. This explains the five-deletion bound for \(D_7\).
* In the greedy setting an ambient four-cap from \(e\) would let \(p\) prepend, and the bridge applies at \(p\), since its new cap has rejected second vertex \(e\). For any six-cup ending \(v,u,t\) with \(t\) rejected and retained successors \(q,r,\ldots,w\), both \(vuq\) and \(uqr\) must be negative. Otherwise replacing \(t\) by \(q\) in the first cup or by \(u\) in the second gives opposite chains with a common chord. The two opposite cap turns follow by failure of prepending to the second cup or appending to the first. Thus \(v,u,q,r\) is a four-cap and \(v\) cannot be such an endpoint.
* **Lines 157–175 and [r2_four.py:6–41](r2_four.py#L6).** The four named cups use \(6+5+6+6\) points plus \(u\), exactly 24. I checked the initial turns, all one-missing-turn implications, and the signs of the packets. In the program's indices the final contradiction is cup \(4,5,6,7,8,10\) against cap \(4,9,10\). The logic needs \(yuz<0\), obtained from nonextension. The retained cup at a final-pair predecessor \(p\) ends before its endpoint \(e\). Equality is excluded by the two classes, and a later end would require both chord signs. This gives strictly separated retained blocks, so there is no assumption of distinctness between arbitrary retained cups. A middle target's penultimate point cannot follow the first endpoint, by this obstruction, or equal it, by its right-root property.
* **Lines 177–187.** For an ordinary predecessor \(w\) of \(e\), \(p<w\) forces \(pwe>0\) since the other sign would replace \(e\) by \(w\). Thus \(m(w,e)\ge m(p,e)>m(e,z)\), including the equality case \(p=w\). The retained cup at \(w\) ends before \(e\). A gap before a nonfirst target with a later rejected vertex gives the forbidden 24-point configuration. For a middle target \(e_j\), the signs \(ye_je_m<0\) and \(ae_je_m>0\) force \(yae_j<0\). The larger replacement slope preserves the cup. The same holds for \(b<e_j\). Its chord through \(a\) to \(b\) is positive. Consequently \(x,a,b,c,d\) is a cup. Any earlier start \(x'\) to \(a\) would give \(x',x,a,b,c,d\) with forbidden third-last vertex \(b\). The common minimum start hits all middle cups. A fifth endpoint is excluded by appending it and using the third-last restriction again. Deleting the two outer targets and that start always suffices.
* If three deletions are necessary and a rejected point follows the endpoints, four endpoints extend the five-cup to the new point. With three endpoints that later point plays the role of the extra \(z\) for both middle transfers. The same minimum start then hits both targets, giving a contradiction with two deletions. With two endpoints, necessity of two deletions supplies a cup avoiding the first endpoint. Its start precedes that endpoint. The turn \(xab>0\) and the right roots make a positive triple of later ordinary points impossible. With three endpoints there is at most one later ordinary point. With four there is none, and an intermediate point in the final gap would give a six-cup with third-last point \(c\).
* **Lines 189–220.** The remaining three-endpoint gap would give the second 24-point configuration. The two retained blocks before \(a\) and \(c\) are separated, and the immediate-predecessor test supplies \((12,18,19)<0\). [Lines 44–85](r2_four.py#L44) end with the six-cap \(6,7,14,15,20,21\). The implication rules at lines 88–137 check the required lengths, signs and endpoints. All packet arguments in the actual calls are strictly ordered. I checked this explicitly because the helper does not itself impose a separate order assertion on the entire four-tuple.
* In [r2_trailing.py:6–85](r2_trailing.py#L6), \(k=C_3\) and \(T\) belong to different classes. The only split is \(T<k\) or \(k<T\). In the early case \(TC_3C_4>0\) together with \(C_3C_4C_5>0\) supplies the implicit \(TC_4C_5>0\), giving the final seven-cup. In the late case the final six-cap is \(Q_2,Q_3,C_2,C_3,D_1,D_2\). The order closure justifies every comparison used, even if unpaired positions in the two tails coincide. With two endpoints and two necessary deletions there can therefore be at most two later ordinary points.
* **Lines 222–240.** At a middle upper-hull vertex with the stated caps, a cup strictly spanning the vertex contradicts its chord. Starts to its right or ends to its left violate the extension or ambient exclusion. The five nonroot hull vertices in the six-hull case give the required cap by the root determinant. For truncation, let \(x=\max W\). A six-cup newly ending at \(q_j,\ j\le4\), cannot extend to \(q_5\), which is still available in \(Q\). Thus \(m(p,q_j)>m(q_j,q_5)>m(x,q_j)\). The retained cup excludes \(p=x\) or \(p=q_i\). Hence \(p<x\), all predecessors lie in \(W\), and replacing \(q_j\) by \(x\) increases the last slope. This contradicts six-cup avoidance in \(W\). The four added points give exactly the required T24 witness. The intermediate avoiding bound is \(1+46+26=73\), with threshold 74.
* **Lines 257–279.** Any 25 rejections may be chosen while retaining \(K\) and the original witnesses. One deletion cannot suffice, since 24 survivors without a six-cup would violate truncation. For two endpoints with the last point an endpoint, remove the first. The surviving cup ends at the second, and there are exactly 23 preceding ordinary points. Apply spacing in this reduced selection, including when the deleted point had been immediately before the final point. This is F. Otherwise the endpoints form a consecutive block with endpoint count plus later ordinary count at most \(2+2,3+1,4+0\), respectively. Thus at least 21 points precede the first endpoint. Keep 21 including the five predecessors of a cup to \(b\) and the last ordinary point. The transfer to \(a\) works because \(b\) has a later rejected vertex \(z\). This is J.
* The low classes have at most 20 members. Thus F starts at \(h=3\), J at \(h=1\). For \(h\ge12\) or \(h\ge10\), respectively, keep the last high vertex \(v\) and the required number of other high vertices, plus four earlier witnesses of the first selected high vertex. The attained final pair \(p,f\) has high \(p\le v\). Equality is allowed. Otherwise \(pvf>0\), since \(v\) cannot become the end of a six-cup in \(W\). The same slope argument puts all five retained successors of \(v\) before \(f\). The two fixed orders have \(4+12+5+1+5=27\) and \(4+10+5+3+5=27\) points. H12/K10 exclude the high ranges. F3–F11 and J1–J9 cover every remaining integer. Thus \(|R|\le24\). **The main upper bound uses exactly 21 streams**, T24, H12, K10 and these 18 ordered cases.

### Separate residual and structural assertions

* **Lines 372–396.** In a residual of size 29, three hitting vertices would leave 26 restricted vertices, violating B26. Starts, second vertices and ends each hit all cups, giving three separate counts of at least four. The penultimate vertices of cups ending before some later vertex, together with the last vertex of the whole set, also hit all cups. Thus at least three distinct such penultimate vertices occur. Nonextension excludes endpoints among them and makes their outgoing cap rank at least two. The junction ban makes that rank at most two. The width is exactly four. In the mixed labeling \((X,Y)=(I_+,4-O_-)\), growth holds on the appropriate color. \(X=5\) excludes \(Y=1\). Of 56 ideals in a \(5\times3\) rectangle, exactly 15 have last column of height one, leaving 41. The six of width five have heights in \(\{2,3\}\) and are totally ordered. No label prohibition was applied incorrectly to the interior of a down-set. D29 therefore gives \(D_7\le28\), independently of the greedy improvement.
* **Lines 67–98.** A terminal cap start cannot be high in the balanced set. The non-high subset ends there and has size at most 19 by the reflected \(Z\) bound. Hence five through eleven high points or at least twelve are exhaustive. A four-cap among high points and this terminal start could be prepended to form a five-cap in the core. For through points a four-cap extends at both ends using different edge turns. The fixed selections for Y12 and I14 are valid. In a hypothetical balanced 46-set both through classes are nonempty, since deleting the starts of a color leaves at most 25 and \(|U|\le20\). For each color the removed runs are disjoint, being separated by its through class. Summing gives lower bound \(2(46+w)-2w=92\) and upper bound \(4\cdot23=92\). All inequalities are tight. Thus \(2p_c=46+w-e-s\), the runs coincide across colors, and splitting \(W\) between the two remaining classes counts it exactly once. The added single through point is the only possible end of the required color in the 24-selection. Reversal gives the outgoing witness.
* **Lines 100–126.** B26 gives \(e,s\le25-x\). Adding an earlier outside vertex to the 23-set forces a five-cap ending there with the other four in the core. At least eleven outside vertices force a four-cap by the ten-state count. At most ten leave \(46-23-10=13\) or more later vertices, from which twelve including the four actual successors can be chosen. In both selections \(3\le h\le x\), since the other core vertices avoid both five-chains. M3–M6 and L3–L6 force \(x\ge7\), while I14 gives \(x\le13\). Seven opposite through points force the four markers by the six-state count. A 20- or 24-selection among the early class and through classes contains a through point since \(23-x\le16\). The only possible nonstarters are before the through points. The ordering argument at line 124 uses the reversed terminal lemma on a set whose first point ends some five-chain and whose sole possible starter of the required color is \(b\). The interleaved example correctly limits the scope of the three-position claim.
* **Lines 242–255 and 282–296.** With both final vertices rejected, the ambient bridge, third-last exclusion, spacing and transfer still apply. The earlier witnesses need no class membership. A three-element hitting set may include a nonrejected start. If internal cups require three deletions, any additional marked endpoint would be first, forcing a common rejected start for the next two and reducing the internal transversal to two. Removing the ambient hitting set from \(R\cup L_0\) gives the bound \(25+3\). Truncating at the last surviving rejection gives \(23+3\) for an initial interval, with the case of no rejection after it covered by \(20+3\). Across a cut the final pair of any five-cap on the starts must be in \(A,J\), respectively. This order is impossible in \(J_{\rm left}\cup N\). Any six-cup must lie in \(N\). The two choices of terminal witness according as \(N\) is empty or nonempty prove the joint bound 23.
* **Lines 298–336.** The first 14 high rejections include all earlier possible rejected predecessors of their marked endpoints. For 13 with a mark, the predecessor count is 1 through 12. At six there are ten earlier selected positions up to \(v\). The extra \(u<p\le v\) either already occurs or has exactly zero through nine selected points before it. This accounts for N6 and N13–N22. Both retained blocks are disjoint by spacing. The complement of \(F\) gives \(|Y|\ge n-38\), improved to \(n-37\) in the marked case. At most 23 end a cup internally by reversal. A five-cap start cannot end a six-cup, since the joining turn would give a seven-cup or six-cap. Thus the first-pair graph is bipartite. Deleting a cover from **\(Y\)** leaves a restricted subset of \(K\) of size at most 25. The alternating-path construction gives a cover of matching size. This proves the two lower bounds \(n-61,n-63\), improving by one with a mark, with no assumption that the two contributions are disjoint.

## 4. Audit of the generated formulas

The relevant implication is from a hypothetical geometric counterexample to **one assignment satisfying the entire generated formula**. Dropping rows weakens the formula. Its refutation still suffices. Failure to realize some satisfying assignments would be immaterial. I traced the clauses in the imported generators as well as the dispatch in the driver.

### Common infrastructure and B26, T24, D29

In [r2_sources.py](r2_sources.py) I checked the following ranges.

| Lines | Condition checked |
|---|---|
| 9–45 | `require` raises explicitly. The new ID is one plus the old dictionary size, repeated keys use the old ID and signs use nonzero integers. The unit for true, dropping a clause containing true, removing false and each direction of the OR equivalence preserve the intended valuation. |
| 47–73 | The four clauses encode \(y=b_k\lor(b_{k-1}\land x)\). The zeroth entry is true, unattainable levels false. The final unit enforces the lower count and the negative successor unit enforces the upper count when needed. The all-true, all-false and unconstrained branches agree. |
| 76–90, 142–195 | Reversing sorted height multisets gives all ideals. Area orders strict containments only. Every actual order of incomparable active owners remains available. The first three ordinary points force the empty ideal, the one-cell ideal and one of the two area-two ideals. In D only the empty ideal is fixed. Exact counts apply to core owners only. Tail names follow the core. |
| 169–217 | The four live-edge clauses express both activations and their order. A chronological triple uses one Boolean guarded by ordered live edges. Transitivity forces the long edge. The last flag requires presence and no live core successor. The last-to-tail turns and all tail turns are positive. No first sign is fixed. |
| 186–194, 219–256 | An edge's actual rank pair belongs to the destination ideal and lies outside the source ideal by strict growth in one coordinate. T's unprescribed destination uses a containing rectangle. A missing threshold level is equivalent to its next level, with the live flag at the minimum and false beyond the maximum. Label flags fix both coordinates by current and successor thresholds. Every maximal cell has an attaining edge. |
| 258–278 | Ranks count edges. Gluing on the exact shared pair gives \(I+O\le M\) vertices. The forbidden complementary threshold is \(M+1-r\). In D the extra disjunction is precisely \(O_-\ge r\) or \(4-O_-\ge5-r\). A width-four or greater source forbids outgoing cap rank three, and width five forbids rank two. Edges from the empty owner have cup rank one. |
| 279–322 | Growth and same-end slope comparisons have the correct directions. For a cup \(I_+(i,k)\ge I_+(i,j)\), \(I_-(i,k)\le I_-(i,j)\). At a negative turn \(m(i,k)>m(j,k)\), so \(O_-(i,k)\ge O_-(j,k)\), giving the reversed inequality for \(Y\). The symmetric comparisons reverse with sign. Attainment is required only when the necessary predecessors or successors remain available. No T outgoing witness is demanded within the core. |
| 93–139, 324–325 | In D the three cardinality lower bounds for penultimate, first and second positions are \(3,4,4\). The fourth, for endpoints, is at 164–167. The conjunction and disjunction flags really use the same pair. Earlier edges into a starter can continue as caps, giving first-column height at most two. A later point after a six-cup end forces \(Y\le2\) on its final pair. |
| 326–360 | A four-chain flag includes its first vertex and exact final edge. A four-cap in D ends with \(Y=3\) because no cap extension exists. The five-plus-four exclusion uses the same endpoints. The mixed six-cup flag forces every intervening point below the chord. All four packet triples of positions in each admissible order are checked for alternation. A false rank guard can only remove an implication. |

The cardinalities of the two opposite chains matter. A four-chain followed by one step has five vertices. An opposite four-chain shares two, yielding \(5+4-2=7\). A six-cup instead requires only an opposite three-cap. Treating the two tests as identical would miss one case. The implementations handle them separately wherever needed. In B and T a six-cup is already forbidden by rank growth.

### H12, K10, F and J

In [r2_rejected.py](r2_rejected.py) the assignment is as follows.

| Lines | Condition checked |
|---|---|
| 8–29 | H has one special endpoint and no gap. K has two endpoints and an additional rejected \(z\). The initial five points, the last high vertex with its successors and the final rejection with its successors are cups. Only K uses \(abz>0\). |
| 30–77 | \(I_+\) uses the selection. The other three ranks may use all of \(Q\). Gluing remains valid because the restricted rank only decreases. Every incoming edge to a rejection has an ambient cap extension. No rejection ends a five-cap. Nonextension gives the three-cap lower bounds, and the bridge excludes a five-cap from a high vertex with rejected second point. The special endpoints start no four-cap. The optional fixed-end comparisons are between ranks taken in the same universe. |
| 80–165 | Twenty low names, \(h\) chronological high names, the two retained blocks and the intervening rejected block are distinct. Exactly \(\lvert W\rvert-h\) low names occur. A high-to-ordinary edge has cap rank at least two by nonextension in \(W\). This forces the placement of low owners of height at most one. Other incomparable orders are free. The low source upper bounds follow by deleting the last vertex of a realizing chain. A special destination admits cup rank five and cap rank at most three. |
| 139–145, 167–195, 229–231 | Inside either retained block the pair at one-based positions \(i<j\) has cup rank between \(i+1\) and \(j\), using the initial rejection to prepend and the remaining successors to append. The incoming pair from that rejection has rank at most \(j\). The last ordinary flag forces the genuine initial turns and the spacing negatives to every selected point beyond the first endpoint. Every six-subset of the ten retained points is forbidden to be a cup. There is no such blanket restriction on the other points. |
| 197–228 | The column minimum and maximum clauses are satisfied by the actual pair. Corners are realized, high vertices have a rank-four predecessor in \(W\), and each special endpoint has a selected rejected rank-five predecessor. For J the preserved cup and its transferred copy supply these witnesses. |
| 233–247 | \(O^*\) counts at most one additional edge, at a rejected final vertex. That vertex has a retained extension. Then \(O^*\le O_-^Q\), \(I_-+O^*\le5\). The extra step survives prepending a cap edge. A limit based on the name index can bind only in the final ordered retained block. The test \(j+r>\#\text{names}\) counts the already included first edge correctly. |
| 249–286 | A single minimum-slope qualifying predecessor works for every required cup continuation. Use maximum slope for caps. The outgoing common successor has minimum slope. The exceptional continuation outside the selection at \(r=1\) with rejected destination is deliberately omitted. The existence clauses for prescribed maxima use actual shape or preserved cup witnesses. |
| 288–320 | A selected six-cup cannot extend. In the F clause without an explicit final live guard, the last point of the tested triple must lie in the compulsory final retained block. In J a selected ordinary predecessor of a six-cup to \(b\) transfers to \(a\). A rank-four edge \(a,b\) followed by \(z\) would give a six-cup with forbidden third-last vertex \(a\). A negative turn \(i,j,f\) with earlier high \(i\) and final pair \(j,f\) to \(a\) or \(b\) gives a four-cap in the rejected class using the next rejection. This is forbidden at \(i\). Lines 311–313 invoke only the last-position \(Z\) lemma. |
| 321–358 | The guarded path and endpoint flags have the stated witnesses. For packet positions \(u,v,w,x\), the two tested subsequences \((u,v,x),(v,w,x)\) already suffice. If \(u=x\), first \(v\), then \(w\) must agree. If \(u\ne x\), \(v=x\) forces \(w=x\), while \(v=u\) leaves either \(w\) possible. These are precisely the one-change packets. |
| 361–383 | Select the actual start of the preserved cup to \(b\). Its chord controls the turns at \(a\), all intervening ordinary vertices and the first retained block. A four-cup with final edge \(x,a\) appends \(b,z\), contrary to the third-last restriction. A four-cap ending at \(x\) would prepend to the cup or make an extendible five-cap at a rejected second point. The low-height and explicit high-edge exclusions implement these cases. |

### Other formulas

* [r2_balance.py:10–114](r2_balance.py#L10) gives 20 possible low shapes, an ordered high list, optional ordered markers and the final block. In M the first four points cannot be markers, since each marker needs four earlier core witnesses. The rank shape includes earlier markers. A high point forces incoming cap rank at least two on its outgoing edges. A marker forces the analogous cup rank. These facts explain both forced order tests. The last owner is after every marker. S reverses the fixed tail sign. L leaves the twelve later vertices free.
* Lines 116–167 check column bounds, corner witnesses, high attainment and the marker's direct cap predecessor. The branch for size 22 is unused by these proof streams. Lines 168–203 give L's outgoing cup ranks with real successors, exclude a later five-cup start and force one at the last core point. A 35-selection must have at least ten five-cap ends by deleting such ends and applying B26. Every triple of the twelve gives a 26-set with the core, so at least one of the stated final-pair possibilities occurs. Lines 205–265 use actual extremal predecessors, rank growth, the same packet test and five-plus-four exclusion.
* [r2_armpair.py:6–57](r2_armpair.py#L6) has 22 points in I14 and 21 in Y12. It allows unselected witnesses. In Y every edge entering \(w\) must turn up to the second point of the outgoing five-cap, since a downward turn prepends to make a six-cap. In I a turn into a through point can continue as a cap. The four-cap exclusion covers exactly the high vertices and, where applicable, \(w\).
* [r2_cross.py:6–84](r2_cross.py#L6) and [r2_crossmid.py:6–126](r2_crossmid.py#L6) use ambient ranks and selected paths. A mark requires a rank-five pair from an earlier selected high rejection. No converse marking is imposed from an arbitrary initial witness. A nonfinal marked endpoint transfers to each earlier mark. Its penultimate vertex must be strictly before those marks. An intervening unmarked high point cannot replace the endpoint. For a gap between marks choose the last unmarked **rejection** in the full interval and use spacing and the four-cup obstruction. When testing the existence of a later high, the N generator checks actual high membership. Missing an implication at a gap can only relax the formula. The retained-only ranks are bounded by the ambient ranks, with rank five forbidden. The offset in `layout` shifts the initial witnesses as well as the early highs. N6 uses an already selected predecessor, N13–N22 use slots 0–9. No unsupported status is assigned to the extra predecessor.

I found no unjustified choice of the first triple, no use of a preferred order among incomparable occupied shapes, and no use of an omitted ambient witness as though it had to be selected.

## 5. Proof format and soundness of the replay code

The distributed objects are **grouped RUP refutations**. LRAT was used in discovery. There is no replay of the solver's original LRAT file here. Validity depends on the final implications and the regenerated sources. No intermediate converter has to be trusted.

### [verify_r2.py](verify_r2.py)

* **Lines 1–155, 528–542.** The inventory and independent required-case set cover 63 distinct family/index pairs. I compared the actual files and tabulated dimensions with the inventory. No path reads working solver CNFs. `-B` suppresses bytecode. The two compiler invocations in audit mode use a temporary subdirectory, removed by the driver. A development log identifies CaDiCaL 2.2.0. I did not reconstruct the discovery runs or use the solver in verification.
* **158–202.** Numbers are unsigned canonical base 128 with at most five bytes, bounded below \(2^{31}\). Python source sums cannot wrap. Retained count and learned count must be positive and within bounds. A positive first delta and strictly positive later deltas exclude index zero, duplicates and backwards motion. The inventory and final-row bound check the whole sorted list. SHA-256, zlib end, unused bytes and unconsumed input are checked. The digest fixes the supplied compressed objects. It does not prove a mathematical implication.
* **205–263.** The selected source rows come entirely from the generator, numbered from one. The proof supplies row numbers, with no imported source literals. `set` removes duplicate equal literals. A complementary pair leaves two entries of the same absolute value and fails the cardinality check. Empty and invalid rows fail too. Literal code \(2|v|+[v<0]\) matches both C++ parsers. I checked H/K parameters, core sizes F=23, J=21, S=24, M=L=23, and the N split. Dimensions and the number actually read are checked before the unchanged proof suffix is appended. Nonzero process exit fails the run. The audit's altered first import bypasses both SHA and decompression.
* **266–306.** The control proofs include a temporary assumption, an intergroup import at 65 and malformed rows, references, numbers, framing and final steps. The rejection helper requires exit 1 and the named cause. These assertions are live without Python `assert`.
* **309–525.** The examples use integer determinants and all triples. In the endpoint dynamic program the direct pair has length two. An absent earlier path may contribute the sentinel zero, which cannot become a path of length one. A positive predecessor length extends on precisely the requested sign. Summing the two maxima at common endpoints is exact by the chord argument. Greedy enumeration operates from the right and tests whether all five successors remain retained. Hitting-set minimality checks all sets of one smaller size, and the distinct ends give the matching upper bound. The abstract tables are checked for packet consistency without claims of planar realization.
* **543–618.** All direct finite implications and the complete case list run in normal mode. Audit mode also runs reversed-premise tests, semantic valuations and two checkers, followed by the corruption suite. The five positive-control modules are diagnostic. They supply no axioms to the two proof readers.

### [r2_rup.cpp](r2_rup.cpp)

| Lines | Soundness check |
|---|---|
| 12–31 | Each byte must exist. At shift 28 only 0 through 7 are admitted. A multi-byte zero terminator is rejected. All shifts use unsigned words. |
| 33–60 | Literal and complement are paired by XOR 1. `force` checks unassigned status and sets both polarities. `back` clears both down to a saved length. Each newly nonempty watch list is marked for clearing. |
| 62–100 | A positive blocker can only skip a row. To force a unit or accept a conflict the code checks the false watched literal, scans every other position and tests the remaining literal. A replacement watch is not false and hence cannot be appended to the list being traversed. A swap preserves the disjunction. Early conflict copies the unprocessed suffix before resizing. A missed watch cannot manufacture entailment. |
| 102–132 | The working clause is by value. Dropping already false literals and skipping an already true clause use only permanent consequences of the current group. The new row is unavailable while its negation is tested. Temporary consequences are undone before installation. If an imported or proved unit closes a group, all its further claims are entailed. An empty learned row with an open, consistent database has no assumptions and cannot manufacture a conflict. |
| 133–141 | Reset clears all visited lists, the local rows, assignments and closed flag. Repeated entries in the visited list only clear an already empty list. |
| 143–198 | Every import delta is positive and strictly smaller than the distance to the first row of the group. Imports therefore use only earlier immutable rows. The length check enforces zero exactly on the last learned row. Sources use absolute codes and later rows use deltas. Strict growth of the variable number excludes zero, repeats and both signs of a variable. The final closed test, EOF and I/O-error checks all precede success. Exceptions return 1. |

### [r2_bitverify.cpp](r2_bitverify.cpp)

* **Lines 9–57.** This reader uses its own multiply-and-add integer decoder, with a bounded power and 64-bit accumulator. The row check again excludes duplicate variables and early or missing empty clauses.
* **59–83.** A set bit in `dead[lit]` means that literal is false for that goal. The active group has length 1 through 64, so all shifts are between 0 and 63. Imports may refer only to source rows or completed groups. A goal's bit is cleared from `later` **before** its clause is made available, preventing circular or forward use. Negated goals are assumptions in their own bits only.
* **84–112.** For each row and open bit, `zero` means no nonfalse literal so far and `one` exactly one. A false literal preserves the counts, a nonfalse literal moves zero to one and one out of consideration. Ending in zero is a conflict. Ending in one justifies setting the complement of the sole surviving literal false. No other literal of the row can be its complement because of the variable check. A satisfied unit needs no further work. A scan without any change and with a remaining open bit fails. Although goals are handled simultaneously, induction on their indices justifies every use of a prior goal.
* **113–127.** Every mask first changed from zero is recorded and then cleared at the group boundary. Trailing input and read errors fail, and exceptions return 1.

**Arithmetic bounds.** On this arm64 build the code words are 32-bit unsigned. Variables are bounded by \(10^7\), hence valid literal codes by 20,000,001. Even a malformed maximal encoded delta plus the previous valid literal is at most 2,167,483,648, below \(2^{32}\). The code rejects the resulting out-of-range variable before indexing. Row numbers never exceed 60,000,000. Import additions are bounded before addition. Even \(5\cdot10^7\) rows of \(10^7\) literals fit in the 64-bit totals. I found no signed arithmetic overflow, shift by 64, stale assignment, forward import, or path around the required final empty clause.

## 6. Independent attacks and checks

All temporary experiments ran outside the track in a private directory under `/tmp`. I recorded hashes of the 83 existing top-level Python, C++, Markdown, model and proof files before starting. The supplied verifier creates and removes its own transient build directories. I made no edits to the source files, Stage 1 artifacts, proof streams or existing work directories.

### Mutations after decompression

I compiled both supplied checkers separately with Apple Clang, C++17, `-O2 -fsanitize=undefined -fno-sanitize-recover=all`. I independently decoded the retained IDs and serialized the regenerated literals for F3, J1, N1 and F4. Each resulting input was byte-for-byte identical to what the supplied Python driver sends to a checker. All four originals returned 0 on both binaries. The tests below bypassed the digest and zlib checks. A separate scalar Python unit-propagation procedure first verified that the changed premises or first changed goal actually failed the relevant RUP test.

| Damaged input | Watched checker | Bitset checker |
|---|---|---|
| F3, each of 197 source rows deleted in turn, adjusting the source and import counts and indices | 197 rejected | 197 rejected |
| F3, each of 575 source literal signs individually flipped | 575 rejected | 575 rejected |
| J1, each of 187 source rows deleted with the same bookkeeping | 187 rejected | 187 rejected |
| J1, each of 551 source literal signs individually flipped | 551 rejected | 551 rejected |
| F3 and J1, omit just the first import | Both rejected | Both rejected |
| N1, first learned code 14169 changed to 14168, preserving all other literals | RUP failed | RUP failed |
| F4, first learned code 15144 changed to 15145, preserving all other literals | RUP failed | RUP failed |
| N1, remove first learned row without recounting | RUP failed | Bad clause length |
| F4, remove first learned row without recounting | Invalid literal | Invalid literal |
| F3, J1, N1 and F4, cut the last byte or append a zero | 4 early EOF, 4 trailing data | 4 early EOF, 4 trailing data |

For the 1,510 exhaustive F3/J1 changes I used a batch harness including each unchanged checker source and passing each buffer through a fresh in-memory stream to `verify()` or `prove()`. Every call threw the expected `RUP failed` exception. I also ran the first deletion and first sign change for each stream directly through each binary. Global source row 2 is the unit with code 4, flipped to 5. All direct negative runs exited 1. The different N1 rejection reasons arise because the second checker reads the whole group before attempting propagation.

Both standalone binaries also exited 1 on each of nine hand-built inputs covering a duplicate source literal, tautological source, duplicate learned variable, complementary learned pair, largest legal delta following a nonzero code, nonempty final row, satisfiable single-unit input with a bogus empty conclusion, forward import and encoded \(2^{31}\). There was no sanitizer diagnostic. The supplied audit independently damages the first import in **every** stream and runs its additional positive and negative controls. Changing a redundant clause need not invalidate an arbitrary proof. The counts above concern changes known to invalidate the checked inference.

### Geometric and semantic tests

* **All seven-point packet tables.** I assigned chronological signs recursively in order of increasing last, middle and first index, requiring every completed packet to have at most one change. All 24,698 resulting tables were tested. I also used 10,000 random integer configurations of 7–10 points with distinct abscissae and nonzero determinants, generated with `mt19937_64` seed 183072. Across both tests I checked 1,968,260 packets, all eight possible legal patterns, and 1,602,636 ordered triples for both incoming and outgoing rank comparisons. I compared the upper/lower chain test with the independent condition that every vertex of a seven-subset has a supporting incident edge. They agreed on 437,884 seven-subsets, of which 14,540 were convex, including 32 of the abstract seven-point tables. These are counts of ordered sign tables, with no realizability assumption.
* **Projection.** A separate exact test, seed 72183, generated 12,000 inputs of 7–12 points with the origin strictly supported, half with deliberately equal abscissae. I checked the shear and compared rational projected slopes by cross multiplication against the original orientations on 960,019 nonroot triples. Across 2,554,274 seven-subset tests, a convex seven-set containing the root existed exactly when the projection contained a six-cap. Among 6,184 avoiding inputs the greedy test also checked preserved witnesses and truncation. Random small inputs gave only ten rejections, which is why the structured tests below matter.
* **B, T and D clauses.** I implemented a separate truth assignment using explicit chain lists and enumeration of height tuples by Cartesian product, checking models in parallel by masks. I applied it to 161 B cores of size 9 (61 real and 100 abstract), 122 T cores of size 6 with four later points (22 real and 100 abstract), and 22 D cores of size 24 (21 real and one abstract) meeting the additional role inequalities. The input sources included independent random integer examples and restrictions of the supplied sign tables and integer examples. At the matching sizes, every one of the respective 1,972,074, 2,489,769 and 3,506,789 clauses passed on every corresponding model. At the **actual proof dimensions** the sole violated clause on each smaller model was exactly the positive count unit, B26 row 2319, T24 row 2245 or D29 row 3112. Any other violation would have been a warning. A smaller model should fail the larger cardinality requirement.
* **F, J, H and K clauses.** I formed 155 additional selections across twelve smaller tests with one, two or three high points, using restrictions of G22 and G25. There were 64 F, 48 J, 30 H and 13 K valuations. I computed incoming and outgoing maxima separately, added the one-step rejected-end bonus only where applicable, and selected common pivots by checking every required continuation directly. All clauses passed. These tests are in addition to the package's positive controls, including S, M, L, I, Y, Q and both N layouts.
* **Integer examples and signs.** I rebuilt the blocks, read the reported coordinates and index lists, and independently enumerated seven-subsets using supporting edges. Across 14 integer selections and three abstract tables this made 12,627,400 tests. No convex seven-set appeared. The 32-point lower witness alone accounts for 3,365,856 subsets. I checked the chain lengths, the terminal cups where claimed, and the absence of the forbidden junction on the residual witnesses. The greedy transversal numbers in G16, G22 and G25 were 1, 2 and 3, with 1, 64 and 21 internal six-cups, respectively. G25 remains an abstract test. The shared-tail example gave all 23 initial rejections. For the shared-tail inequality at line 565, appending \(q_a,\ldots,q_5\) would give \((a+1)+(6-a)=7\). The resulting opposite chains have lengths \(b+2\) and \(a+1\), hence \(a+b\le5\). I also tested that inequality on the integer example.

These tests can expose implementation errors. The universal implication from geometry to the clauses rests on the arguments in §§3–4. In particular a genuine model at a refuted population size cannot be used as a positive control.

### Third replay

I wrote an additional C++17 checker under `/tmp`. Its Python front end read the dimensions from the Markdown inventory, decoded source IDs independently and called the mathematical generators directly. It serialized source clauses as fixed-width unsigned words, then copied the remaining proof bytes. It used neither the driver's `prefix` and `replay` functions nor either supplied inference engine.

For each group the new checker indexes each literal's occurrences. For each clause it keeps the count and XOR of the nonfalse literal codes. Falsifying a literal subtracts one from the count and removes its code by XOR. Count zero signals contradiction. Count one gives the exact remaining literal. It records the previous counts and XORs of touched clauses, rolls back the trial assignments after each test, then installs the proved clause. It checks the final zero length, actual conflict, EOF, and totals for imports and literals against the report. This is a separate implementation of the logical check. All three replays necessarily depend on the inspected geometric generators. No solver run was substituted for certificate verification.

**Outcome.** The third implementation accepted all 63 streams, including every one of the 21 on the main path, and recorded 1,771,357,525 temporary assignments. Each stream's learned-clause, literal and import counts agreed with the manuscript. This result is an independent computational cross-check of the RUP logic, with the usual trust in hardware, compiler and the new code. It is not a kernel-checked proof.

## 7. Exact replay record

The two requested commands were launched as separate processes at 11:25:42 CET on 12 December 2026. Each wall time below is the difference of monotonic nanosecond readings taken around its subprocess. They ran concurrently on a heavily loaded arm64 macOS machine with Python 3.14.9 and Apple Clang 21.0.0. These times describe this run only.

~~~sh
python3 -B verify_r2.py
python3 -B verify_r2.py --audit
~~~

| Mode | Exit | Wall seconds | Standard output | Standard error |
|---|---:|---:|---:|---:|
| Default | 0 | 1043.809088500 | 67 lines, 6,087 bytes | 0 bytes |
| `--audit` | 0 | 1143.436795250 | 153 lines, 11,101 bytes | 0 bytes |

I compared both logs programmatically with every inventory row, including the second engine's counts. All 63 source/learned pairs and all displayed literal and import counts matched. The aggregate counts below are for one pass, so a second check of the same proof is never counted as more evidence by volume.

| Scope | Streams | Generated clauses | Retained rows | RUP clauses | Learned literals | Imports |
|---|---:|---:|---:|---:|---:|---:|
| Main upper bound | 21 | 35,103,402 | 1,179,825 | 3,750,501 | 41,018,220 | 69,440,603 |
| Complete package | 63 | 68,449,855 | 2,106,102 | 8,306,767 | 99,419,085 | 150,238,187 |

The 83 source, model and archive hashes matched again after all runs. The following SHA-256 digests identify the audited report, driver, checkers and exact standard output.

~~~text
eb8d2d9a7e5ea5e76d289a2deaac6495cfa0e5bb86210937d24549552c91f773  R2_REPORT.md
cbddb542d7dab590bef3cec3d87708f1e448718f734c9678faec1b806da851df  verify_r2.py
a5316de72a33ee0fe39104d04c2c3f3105dbd6b2c474f0046c8f149a62c6c528  r2_rup.cpp
872b534e6d0ed1e09096562cac0e66098abbc30b880c88e2ce47c93300746e52  r2_bitverify.cpp
d75750954a3254473d7206e9ed54831150d1b4142089e5753b931bc2a47ca674  default stdout
1534c6a3bc60a139a877837e3656f19bd3cc3b702e917f150659a1392d633c75  audit stdout
~~~

**Recommendation.** Insert the two-turn argument in §1 and tighten the attribution. Retain the claimed \(33\le ES(7)\le72\), \(C_7\le46\), \(D_7\le28\), \(|R|\le24\), \(B'_7=B_7=25\), \(T=23\) and \(Z=19\). The short repair is sufficient. No weakening to 73–80 is indicated by the evidence.

## Appendix. Complete standard output

<details>
<summary>Default replay</summary>

~~~text
Integer examples passed for B, D, ES, C, T = 23, Z = 19, D18, G16, G22 and 23 shared-tail rejections.
Abstract controls passed for T23, D24 and G25.
Both 24-point obstructions and both trailing-point cases checked.
B26 31125 source clauses, 158391 RUP clauses, 1518346 RUP literals, 1912667 imports, empty clause
D29 123914 source clauses, 2342580 RUP clauses, 30711844 RUP literals, 33111984 imports, empty clause
T24 93153 source clauses, 1070996 RUP clauses, 12448922 RUP literals, 15915985 imports, empty clause
H12 6251 source clauses, 3487 RUP clauses, 16853 RUP literals, 45407 imports, empty clause
K10 11351 source clauses, 5063 RUP clauses, 26850 RUP literals, 84122 imports, empty clause
F3 197 source clauses, 1 RUP clauses, 0 RUP literals, 197 imports, empty clause
F4 1811 source clauses, 457 RUP clauses, 1439 RUP literals, 3846 imports, empty clause
F5 14081 source clauses, 6962 RUP clauses, 43863 RUP literals, 89032 imports, empty clause
F6 43340 source clauses, 47681 RUP clauses, 405215 RUP literals, 800890 imports, empty clause
F7 87084 source clauses, 199497 RUP clauses, 2141205 RUP literals, 3905920 imports, empty clause
F8 136938 source clauses, 496735 RUP clauses, 5821308 RUP literals, 10276516 imports, empty clause
F9 167656 source clauses, 668487 RUP clauses, 7728843 RUP literals, 14128620 imports, empty clause
F10 160447 source clauses, 530306 RUP clauses, 5924731 RUP literals, 11482797 imports, empty clause
F11 96030 source clauses, 169031 RUP clauses, 1536166 RUP literals, 3288644 imports, empty clause
J1 187 source clauses, 1 RUP clauses, 0 RUP literals, 187 imports, empty clause
J2 1082 source clauses, 189 RUP clauses, 517 RUP literals, 1417 imports, empty clause
J3 3645 source clauses, 1176 RUP clauses, 4995 RUP literals, 10814 imports, empty clause
J4 13604 source clauses, 8062 RUP clauses, 55827 RUP literals, 106259 imports, empty clause
J5 42956 source clauses, 43133 RUP clauses, 340543 RUP literals, 695927 imports, empty clause
J6 83641 source clauses, 173757 RUP clauses, 1749643 RUP literals, 3080696 imports, empty clause
J7 92217 source clauses, 181978 RUP clauses, 1652291 RUP literals, 3243687 imports, empty clause
J8 80137 source clauses, 106180 RUP clauses, 881737 RUP literals, 1768336 imports, empty clause
J9 44017 source clauses, 37322 RUP clauses, 237272 RUP literals, 511304 imports, empty clause
Y12 942 source clauses, 190 RUP clauses, 779 RUP literals, 2295 imports, empty clause
I14 2275 source clauses, 944 RUP clauses, 4675 RUP literals, 12654 imports, empty clause
S5 1729 source clauses, 506 RUP clauses, 1802 RUP literals, 4327 imports, empty clause
S6 7665 source clauses, 4719 RUP clauses, 31251 RUP literals, 55354 imports, empty clause
S7 14898 source clauses, 17905 RUP clauses, 166710 RUP literals, 248278 imports, empty clause
S8 26794 source clauses, 54226 RUP clauses, 495569 RUP literals, 805367 imports, empty clause
S9 34132 source clauses, 79237 RUP clauses, 726376 RUP literals, 1176823 imports, empty clause
S10 33782 source clauses, 64153 RUP clauses, 532420 RUP literals, 924515 imports, empty clause
S11 23612 source clauses, 28997 RUP clauses, 201041 RUP literals, 372811 imports, empty clause
M3 1406 source clauses, 420 RUP clauses, 915 RUP literals, 2841 imports, empty clause
M4 9972 source clauses, 5654 RUP clauses, 32882 RUP literals, 72377 imports, empty clause
M5 41595 source clauses, 66853 RUP clauses, 708360 RUP literals, 1182915 imports, empty clause
M6 103072 source clauses, 441068 RUP clauses, 6166905 RUP literals, 9589007 imports, empty clause
L3 9555 source clauses, 6348 RUP clauses, 24837 RUP literals, 57873 imports, empty clause
L4 65389 source clauses, 122776 RUP clauses, 1003920 RUP literals, 2235732 imports, empty clause
L5 114794 source clauses, 357936 RUP clauses, 4622827 RUP literals, 8436709 imports, empty clause
L6 166321 source clauses, 752825 RUP clauses, 11196594 RUP literals, 19879645 imports, empty clause
Q14 12324 source clauses, 13258 RUP clauses, 100802 RUP literals, 237111 imports, empty clause
N1 253 source clauses, 9 RUP clauses, 13 RUP literals, 253 imports, empty clause
N2 279 source clauses, 23 RUP clauses, 41 RUP literals, 279 imports, empty clause
N3 1510 source clauses, 338 RUP clauses, 883 RUP literals, 3511 imports, empty clause
N4 2397 source clauses, 594 RUP clauses, 1636 RUP literals, 6257 imports, empty clause
N5 3858 source clauses, 1136 RUP clauses, 3716 RUP literals, 13052 imports, empty clause
N6 4847 source clauses, 1390 RUP clauses, 4708 RUP literals, 17753 imports, empty clause
N7 6753 source clauses, 2900 RUP clauses, 13082 RUP literals, 38549 imports, empty clause
N8 6327 source clauses, 2670 RUP clauses, 11261 RUP literals, 35340 imports, empty clause
N9 8047 source clauses, 3473 RUP clauses, 16250 RUP literals, 47666 imports, empty clause
N10 7730 source clauses, 3531 RUP clauses, 17438 RUP literals, 49185 imports, empty clause
N11 9040 source clauses, 4807 RUP clauses, 24170 RUP literals, 69812 imports, empty clause
N12 5301 source clauses, 2825 RUP clauses, 13064 RUP literals, 34448 imports, empty clause
N13 4982 source clauses, 1421 RUP clauses, 4796 RUP literals, 16803 imports, empty clause
N14 5057 source clauses, 1721 RUP clauses, 6578 RUP literals, 20824 imports, empty clause
N15 4772 source clauses, 1396 RUP clauses, 4634 RUP literals, 16655 imports, empty clause
N16 4768 source clauses, 1508 RUP clauses, 5106 RUP literals, 18286 imports, empty clause
N17 4648 source clauses, 1520 RUP clauses, 5276 RUP literals, 18269 imports, empty clause
N18 4312 source clauses, 1187 RUP clauses, 4154 RUP literals, 14238 imports, empty clause
N19 4078 source clauses, 1218 RUP clauses, 3908 RUP literals, 13795 imports, empty clause
N20 4684 source clauses, 1498 RUP clauses, 4977 RUP literals, 18075 imports, empty clause
N21 4125 source clauses, 1205 RUP clauses, 3702 RUP literals, 13922 imports, empty clause
N22 3213 source clauses, 910 RUP clauses, 2617 RUP literals, 9327 imports, empty clause
B = 25, T = 23. With the hand reductions: C <= 46, D <= 28, greedy R <= 24, ES(7) <= 72.
~~~

</details>

<details>
<summary>Audit replay</summary>

~~~text
Integer examples passed for B, D, ES, C, T = 23, Z = 19, D18, G16, G22 and 23 shared-tail rejections.
Abstract controls passed for T23, D24 and G25.
Both 24-point obstructions and both trailing-point cases checked.
B integer positive control passed on all 1973178 clauses at core size 25.
T integer positive control passed on all 2491112 clauses at core size 23.
T abstract positive control passed on all 2491112 clauses at core size 23.
D integer positive control passed on all 3506911 clauses at core size 26.
D abstract positive control passed on all 3506789 clauses at core size 24.
H control checked 134564 clauses at 12 ordinary and 3 high points.
J control checked 1183711 clauses at 12 ordinary and 3 high points.
F control checked 974874 clauses at 12 ordinary and 3 high points.
H control checked 41912 clauses at 5 ordinary and 1 high points.
F control checked 656268 clauses at 5 ordinary and 1 high points.
M integer control passed on all 658562 clauses with 21 core points and 1 high points.
L integer control passed on all 582043 clauses with 17 core points and 1 high points.
I integer control checked all 3641 clauses.
Y integer control checked all 5536 clauses.
S integer control passed on all 606811 clauses with 16 core points and 5 high points.
Q control checked 45431 clauses with 6 ambient high points.
Q control checked 45431 clauses with 6 ambient high points.
Q control checked 14047 clauses with 2 ambient high points.
N control checked 135363 clauses with 6 ambient high points.
N control checked 162844 clauses with 6 ambient high points.
N control checked 162844 clauses with 6 ambient high points.
N control checked 58294 clauses with 2 ambient high points.
B26 31125 source clauses, 158391 RUP clauses, 1518346 RUP literals, 1912667 imports, empty clause
B26 independent bitset check of 158391 RUP clauses passed
D29 123914 source clauses, 2342580 RUP clauses, 30711844 RUP literals, 33111984 imports, empty clause
D29 independent bitset check of 2342580 RUP clauses passed
T24 93153 source clauses, 1070996 RUP clauses, 12448922 RUP literals, 15915985 imports, empty clause
T24 independent bitset check of 1070996 RUP clauses passed
H12 6251 source clauses, 3487 RUP clauses, 16853 RUP literals, 45407 imports, empty clause
H12 independent bitset check of 3487 RUP clauses passed
K10 11351 source clauses, 5063 RUP clauses, 26850 RUP literals, 84122 imports, empty clause
K10 independent bitset check of 5063 RUP clauses passed
F3 197 source clauses, 1 RUP clauses, 0 RUP literals, 197 imports, empty clause
F3 independent bitset check of 1 RUP clauses passed
F4 1811 source clauses, 457 RUP clauses, 1439 RUP literals, 3846 imports, empty clause
F4 independent bitset check of 457 RUP clauses passed
F5 14081 source clauses, 6962 RUP clauses, 43863 RUP literals, 89032 imports, empty clause
F5 independent bitset check of 6962 RUP clauses passed
F6 43340 source clauses, 47681 RUP clauses, 405215 RUP literals, 800890 imports, empty clause
F6 independent bitset check of 47681 RUP clauses passed
F7 87084 source clauses, 199497 RUP clauses, 2141205 RUP literals, 3905920 imports, empty clause
F7 independent bitset check of 199497 RUP clauses passed
F8 136938 source clauses, 496735 RUP clauses, 5821308 RUP literals, 10276516 imports, empty clause
F8 independent bitset check of 496735 RUP clauses passed
F9 167656 source clauses, 668487 RUP clauses, 7728843 RUP literals, 14128620 imports, empty clause
F9 independent bitset check of 668487 RUP clauses passed
F10 160447 source clauses, 530306 RUP clauses, 5924731 RUP literals, 11482797 imports, empty clause
F10 independent bitset check of 530306 RUP clauses passed
F11 96030 source clauses, 169031 RUP clauses, 1536166 RUP literals, 3288644 imports, empty clause
F11 independent bitset check of 169031 RUP clauses passed
J1 187 source clauses, 1 RUP clauses, 0 RUP literals, 187 imports, empty clause
J1 independent bitset check of 1 RUP clauses passed
J2 1082 source clauses, 189 RUP clauses, 517 RUP literals, 1417 imports, empty clause
J2 independent bitset check of 189 RUP clauses passed
J3 3645 source clauses, 1176 RUP clauses, 4995 RUP literals, 10814 imports, empty clause
J3 independent bitset check of 1176 RUP clauses passed
J4 13604 source clauses, 8062 RUP clauses, 55827 RUP literals, 106259 imports, empty clause
J4 independent bitset check of 8062 RUP clauses passed
J5 42956 source clauses, 43133 RUP clauses, 340543 RUP literals, 695927 imports, empty clause
J5 independent bitset check of 43133 RUP clauses passed
J6 83641 source clauses, 173757 RUP clauses, 1749643 RUP literals, 3080696 imports, empty clause
J6 independent bitset check of 173757 RUP clauses passed
J7 92217 source clauses, 181978 RUP clauses, 1652291 RUP literals, 3243687 imports, empty clause
J7 independent bitset check of 181978 RUP clauses passed
J8 80137 source clauses, 106180 RUP clauses, 881737 RUP literals, 1768336 imports, empty clause
J8 independent bitset check of 106180 RUP clauses passed
J9 44017 source clauses, 37322 RUP clauses, 237272 RUP literals, 511304 imports, empty clause
J9 independent bitset check of 37322 RUP clauses passed
Y12 942 source clauses, 190 RUP clauses, 779 RUP literals, 2295 imports, empty clause
Y12 independent bitset check of 190 RUP clauses passed
I14 2275 source clauses, 944 RUP clauses, 4675 RUP literals, 12654 imports, empty clause
I14 independent bitset check of 944 RUP clauses passed
S5 1729 source clauses, 506 RUP clauses, 1802 RUP literals, 4327 imports, empty clause
S5 independent bitset check of 506 RUP clauses passed
S6 7665 source clauses, 4719 RUP clauses, 31251 RUP literals, 55354 imports, empty clause
S6 independent bitset check of 4719 RUP clauses passed
S7 14898 source clauses, 17905 RUP clauses, 166710 RUP literals, 248278 imports, empty clause
S7 independent bitset check of 17905 RUP clauses passed
S8 26794 source clauses, 54226 RUP clauses, 495569 RUP literals, 805367 imports, empty clause
S8 independent bitset check of 54226 RUP clauses passed
S9 34132 source clauses, 79237 RUP clauses, 726376 RUP literals, 1176823 imports, empty clause
S9 independent bitset check of 79237 RUP clauses passed
S10 33782 source clauses, 64153 RUP clauses, 532420 RUP literals, 924515 imports, empty clause
S10 independent bitset check of 64153 RUP clauses passed
S11 23612 source clauses, 28997 RUP clauses, 201041 RUP literals, 372811 imports, empty clause
S11 independent bitset check of 28997 RUP clauses passed
M3 1406 source clauses, 420 RUP clauses, 915 RUP literals, 2841 imports, empty clause
M3 independent bitset check of 420 RUP clauses passed
M4 9972 source clauses, 5654 RUP clauses, 32882 RUP literals, 72377 imports, empty clause
M4 independent bitset check of 5654 RUP clauses passed
M5 41595 source clauses, 66853 RUP clauses, 708360 RUP literals, 1182915 imports, empty clause
M5 independent bitset check of 66853 RUP clauses passed
M6 103072 source clauses, 441068 RUP clauses, 6166905 RUP literals, 9589007 imports, empty clause
M6 independent bitset check of 441068 RUP clauses passed
L3 9555 source clauses, 6348 RUP clauses, 24837 RUP literals, 57873 imports, empty clause
L3 independent bitset check of 6348 RUP clauses passed
L4 65389 source clauses, 122776 RUP clauses, 1003920 RUP literals, 2235732 imports, empty clause
L4 independent bitset check of 122776 RUP clauses passed
L5 114794 source clauses, 357936 RUP clauses, 4622827 RUP literals, 8436709 imports, empty clause
L5 independent bitset check of 357936 RUP clauses passed
L6 166321 source clauses, 752825 RUP clauses, 11196594 RUP literals, 19879645 imports, empty clause
L6 independent bitset check of 752825 RUP clauses passed
Q14 12324 source clauses, 13258 RUP clauses, 100802 RUP literals, 237111 imports, empty clause
Q14 independent bitset check of 13258 RUP clauses passed
N1 253 source clauses, 9 RUP clauses, 13 RUP literals, 253 imports, empty clause
N1 independent bitset check of 9 RUP clauses passed
N2 279 source clauses, 23 RUP clauses, 41 RUP literals, 279 imports, empty clause
N2 independent bitset check of 23 RUP clauses passed
N3 1510 source clauses, 338 RUP clauses, 883 RUP literals, 3511 imports, empty clause
N3 independent bitset check of 338 RUP clauses passed
N4 2397 source clauses, 594 RUP clauses, 1636 RUP literals, 6257 imports, empty clause
N4 independent bitset check of 594 RUP clauses passed
N5 3858 source clauses, 1136 RUP clauses, 3716 RUP literals, 13052 imports, empty clause
N5 independent bitset check of 1136 RUP clauses passed
N6 4847 source clauses, 1390 RUP clauses, 4708 RUP literals, 17753 imports, empty clause
N6 independent bitset check of 1390 RUP clauses passed
N7 6753 source clauses, 2900 RUP clauses, 13082 RUP literals, 38549 imports, empty clause
N7 independent bitset check of 2900 RUP clauses passed
N8 6327 source clauses, 2670 RUP clauses, 11261 RUP literals, 35340 imports, empty clause
N8 independent bitset check of 2670 RUP clauses passed
N9 8047 source clauses, 3473 RUP clauses, 16250 RUP literals, 47666 imports, empty clause
N9 independent bitset check of 3473 RUP clauses passed
N10 7730 source clauses, 3531 RUP clauses, 17438 RUP literals, 49185 imports, empty clause
N10 independent bitset check of 3531 RUP clauses passed
N11 9040 source clauses, 4807 RUP clauses, 24170 RUP literals, 69812 imports, empty clause
N11 independent bitset check of 4807 RUP clauses passed
N12 5301 source clauses, 2825 RUP clauses, 13064 RUP literals, 34448 imports, empty clause
N12 independent bitset check of 2825 RUP clauses passed
N13 4982 source clauses, 1421 RUP clauses, 4796 RUP literals, 16803 imports, empty clause
N13 independent bitset check of 1421 RUP clauses passed
N14 5057 source clauses, 1721 RUP clauses, 6578 RUP literals, 20824 imports, empty clause
N14 independent bitset check of 1721 RUP clauses passed
N15 4772 source clauses, 1396 RUP clauses, 4634 RUP literals, 16655 imports, empty clause
N15 independent bitset check of 1396 RUP clauses passed
N16 4768 source clauses, 1508 RUP clauses, 5106 RUP literals, 18286 imports, empty clause
N16 independent bitset check of 1508 RUP clauses passed
N17 4648 source clauses, 1520 RUP clauses, 5276 RUP literals, 18269 imports, empty clause
N17 independent bitset check of 1520 RUP clauses passed
N18 4312 source clauses, 1187 RUP clauses, 4154 RUP literals, 14238 imports, empty clause
N18 independent bitset check of 1187 RUP clauses passed
N19 4078 source clauses, 1218 RUP clauses, 3908 RUP literals, 13795 imports, empty clause
N19 independent bitset check of 1218 RUP clauses passed
N20 4684 source clauses, 1498 RUP clauses, 4977 RUP literals, 18075 imports, empty clause
N20 independent bitset check of 1498 RUP clauses passed
N21 4125 source clauses, 1205 RUP clauses, 3702 RUP literals, 13922 imports, empty clause
N21 independent bitset check of 1205 RUP clauses passed
N22 3213 source clauses, 910 RUP clauses, 2617 RUP literals, 9327 imports, empty clause
N22 independent bitset check of 910 RUP clauses passed
Corruption controls passed.
B = 25, T = 23. With the hand reductions: C <= 46, D <= 28, greedy R <= 24, ES(7) <= 72.
~~~

</details>
