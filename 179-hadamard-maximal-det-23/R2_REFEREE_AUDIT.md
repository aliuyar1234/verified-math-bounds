# Track 179 · Independent referee audit

**Theorem H — SOUND (NO ERRORS FOUND)**

**Supplementary Stability Theorem — MINOR_FIXABLE_GAP**

12 December 2026 · Audit of [R2_REPORT.md](R2_REPORT.md) and its proof programs

I find the order-23 argument convincing as a computer-assisted proof, with one important limit on my verification. **I checked every archived candidate, but did not regenerate every branch of the original search.** The exact claimed value is
\[
  g(23)=2^{22}\cdot662\,671\,875=2\,779\,447\,296\,000\,000,
  \qquad d(22)=662\,671\,875.
\]
I found no missing mathematical case in the coverage argument, no unsound rejection in the primary implementation, and no higher realization. A second column checker written for this audit reaches the same conclusion on all 432,385 stored Grams. Its source is in the appendix.

I have graded the supplementary result as the package in §§6–8, as submitted. **The stability inequalities themselves in §§6–7 passed review.** The gap is in §8.1's additional proof of nonsquareness for unequal balanced blocks. One congruence is checked using a modulus that loses a required bit. I give a repair below and independently verified it. The flaw changes no bound, and neither Theorem H nor the density result requires that extra lemma.

Two separate publication issues merit correction. The top-level sanitizer command fails with the supplied controller, and the prior-art comparison omits a tighter preprint. Neither supplies a premise of Theorem H.

> **Publication note.** This AI audit describes the pre-repair snapshot. Links have been localized and refer to the released files. Historical hashes and line numbers in the text describe the original versions. The release incorporates all three corrections in §1. The verdicts below are preserved.

## 1. Findings requiring attention

### 1.1 The Pell orbit certificate loses a bit

[§8.1](R2_REPORT.md) and [stability_r2.py, lines 320–328](stability_r2.py) reduce both coordinates modulo $1056=32\cdot3\cdot11$. One of the target tests is $32g\mid X+37$. For $(r,g)=(6,6)$ this divisor is 192. The modulus 1056 is 96 modulo 192. For instance $X=155$ and $1211$ have the same stored residue, but only the first satisfies $192\mid X+37$. Testing the canonical representative does not establish that *all lifts* fail this condition.

**Short repair.** For $g=6$, the unit is $65+8\sqrt{66}$. The second coordinate updates by $Y'=8X+65Y\equiv Y\pmod8$. Both seeds give $Y\equiv6\pmod8$, since $Y=6,14$. All iterates therefore fail $8\mid Y$. This also explains why the flawed modular predicate happened to return the right answer. For $g=1,3$ all needed moduli divide 1056. The chosen values $g=1,3,6$ correspond to the common squarefree factors in the report.

I regenerated all six residue cycles. Using $m=\operatorname{lcm}(1056,32g)$ gives periods $176,176,264,264,264,264$ and **zero** admissible states. Only the last two periods change, from 132 to 264. A weaker valid test using $\gcd(1056,32g)$ in the divisibility predicate also suffices. The seed enumeration itself checks out. This is a local defect in the certificate as written, with an elementary proof of the missing implication.

### 1.2 Source and log versions differ

I copied the top-level R2 sources to a fresh temporary directory. Running `python3 -B sanitize_r2.py` built the binaries and passed the small-order calibrations. It then failed at [line 59](sanitize_r2.py) with `AttributeError: module 'verify_r2' has no attribute 'double_controls'`. The same driver later expects `alternate_keys`, `raw_controls`, `independent`, `extended_obstruction` and a more general signature of `audit_rank_omissions`. Adding only the first missing function would leave the driver broken. The top-level reverse program also lacks the `parents` control mode, and the two extra enlarged-matrix screens described in §4.8 are absent from the top-level alternate program.

I found another source set in [the delivery folder](verify_r2.py). Of the corresponding sources, **three** differ, namely the controller [verify_r2.py](verify_r2.py), [search_r2.cpp](search_r2.cpp) and [alternate_r2.cpp](alternate_r2.cpp). In a second isolated copy of that set the unchanged sanitizer driver **passed**, including the four nonsquare-parent controls, the 7,806-column test and the three alternate modes at 690 million. The primary generator, its headers and the full-column checker are byte-identical across the two sets. The omitted alternate screens only relax that auxiliary search.

The [sanitizer log](verified_sanitize_r2.log) already contains a witness-column call at a point where the top-level controller makes none. The [quick log](verified_quick_r2.log) in the reviewed snapshot stops after the plain 680-million search digest. It lacks an overall pass. I obtained a fresh pass with the top-level quick controller. The [main log](verified_r2.log) explicitly uses six workers for the inclusive search. Its 32,164,723 ms is elapsed time for the whole run, about 8.93 hours. The inclusive generator accounts for 28,031,085 ms. Describing this as a serial single-thread run would misstate the evidence.

**Recommendation.** Release a single versioned source bundle with the matching controller and control modes. Identify historical runs by source hashes, compiler, options, worker count and output digest. Keep the primary run distinct from any future alternate full run. No completed full alternate archive was present at the top level, so I did not count that run as evidence.

### 1.3 Prior work

The [Zenodo record for Yuta Kawakami's 30 November 2026 preprint](https://doi.org/10.5281/zenodo.24684642) gives the unconditional normalized upper bound 679,499,999. I checked the [record metadata and abstract](https://zenodo.org/api/records/24684642). The difference from the construction is 16,828,124. The abstract also reports 668,499,999 if either normalized Gram contains $-5$. The tighter unconditional bound should replace the comparison with 699,323,635 in [§1](R2_REPORT.md) as the benchmark. My audit uses neither external upper bound. I did not independently verify Kawakami's computation or establish publication priority.

## 2. What was actually checked

All runs used temporary copies or new referee programs outside the track. I read the R2 proof and the top-level R2 Python, C++ and header sources, including the checker entry points, the four Lean lemmas and the differences relevant to the second source set. I treated R1 and transient development experiments as outside the R2 proof. I used the supplied archive and logs as read-only inputs. All 47 pre-existing regular files at the top level matched their initial SHA-256 values at the end.

| Work | Scope | Result |
|---|---|---|
| Fresh `verify_r2.py --quick --threads 4` | Small orders, Lean, analytic checks, reverse at 690 and 685 million, primary through strict 680 million | Passed. At 680 million the 5,459 plain graphs reduce to 1,051 local and 770 with rank. Pooled and separate lists had identical bytes. |
| Fresh `verify_leaves_r2.py --workers 4` | Entire inclusive archive, all 14 controls, distance and orbit checks | Passed. Only one live Gram, at the record. |
| Referee implementation | All 432,385 descriptions, independent inverse, column and moment calculations | One survivor, at the record. See §5 and the appendix. |
| Fresh `verify_more_r2.py` | Full supplementary suite, including `sharp_r2.py` | Passed. The modular defect in §1.1 was found by reading the proof and checking the predicate separately. |
| Inclusive primary generation | All levels 1–19, then a deterministic subset of size-19 parents in both completion modes | Counts agree at every level. Identical sets of 4,420 full graphs in the sample. |
| Targeted completions | 388 archived Grams including all 258 ties and all 52 double exceptions | 387 recovered on the selected paths with rank enabled. The other is provably impossible and was recovered without rank. See §4. |
| Independent profile computation | 22 different test inputs of size 21, four digits, substitution and local tests | 205,670 profiles agreed exactly, including their determinants and local pass bits. |
| Old strict 670-million output comparison | Re-read both stored lists and rechecked the omissions caused by the dimension screen | 55,967 common keys. All 28,616 extra graphs beyond the primary archive at this cut have explicit dimension obstructions. |
| Runtime sanitizers | Top-level set and separate delivery set | Top-level driver failed. Delivery set passed as described in §1.2. |

**Not replayed.** I did not repeat the entire size-19 to size-23 generation at the record, the entire original Python multiplicity pass on 432,385 rows, the largest historical reverse catalogue, or a full alternate generation. The original enumeration and its correct execution remain part of the trust required for H.

## 3. Mathematical coverage of Theorem H

### 3.1 Normalizations, maximum of the relaxation and alphabet

* The positive-border construction is reversible on the normalized sign matrices. Row subtraction accounts for precisely $2^{22}$. The even-row convention for the Gram search is a different normalization. Odd order lets each row be flipped independently, and even Hamming distances give scores $3\bmod4$. Singular candidates cannot attain the positive example. I independently checked all 14 matrices in [designs_r2.txt](designs_r2.txt) by rational Gaussian elimination with pivoting, including their dephased $22$-square zero-one determinants.
* The divisibility $4^{j-1}$ for every $j$-minor follows from congruence of all entries, including the diagonal. It applies to the mixed minors used in bordering. In Lemma 1 the cloned coordinate has Schur complement $s\ge U_{j-1}/U_{j-2}$. The new ratio $2a-a^2/s$ gives the reciprocal recurrence starting at $R_1=n$. For a maximizing matrix this forces $A,B<3$. The clone gain can be bounded below using $A(A+B-2c)-(AB-c^2)=(A-c)^2$. Equality of profiles is the only non-improving edge case. This proves the partition description at the maximum without assuming it for arbitrary high matrices.
* I recomputed the relaxed envelopes by integer partition recursion. With $V_j=U_j/4^{j-1}$ I get $V_{21}=17\,600\,000\,000\,000\,000$, $V_{22}=94\,328\,613\,281\,250\,000$, $V_{23}=505\,570\,220\,947\,265\,625$. The inclusive target is $T=439\,134\,013\,916\,015\,624=k_0^2-1$. The pairing ratio $T/(V_{21}/16)=54\,891\,751\,739\,501\,953/137\,500\,000\,000\,000>399$. The weaker single-deletion argument by itself would be insufficient at this cutoff.
* The failure of both clones in Lemma 2 forces $r\ge4/n$ by restriction to a differing coordinate. Positivity supplies $r<a$, needed before squaring. For an exception, Cauchy and AM–GM give the bound $(n-|c|)^2$ on the product of Schur diagonals. First exclude $|c|\ge5$, then use the residual square to obtain $|c|<3$. For the stronger gain, the trace estimate at 70 is equivalent at the record to $70\cdot413^{20}23^2<4^{22}T\,20^{20}$, which I checked by integer powers. All 21 entries of $x+y$ are $2\bmod4$. Consequently $A+B+2c>6/5$.
* For $|z|\ge9$ the two possibilities are $z\le-9$ and $z\ge11$. With $u=|z-c|-9$, the lower bound $(A+B)/2\ge3/5-u$ works in both directions. The eight-unit move keeps the Schur diagonals positive and increases its determinant by $16(5+u)$. I get
\[
 T+\frac{40}{67}\left(T-\frac{7169}{25}\frac{V_{21}}{16}\right)-V_{23}
   =\frac{496\,694\,685\,546\,874\,893}{67}>0 .
\]
This proves the four-score alphabet directly at the inclusive cutoff. It avoids dependence on the reverse catalogue, on the claimed three exceptional extrema and on binary cores. I checked separately that the single-step recurrence and its floors are in the permissive direction.

### 3.2 The chain of principal minors

For $d=D(H)$ set $K=4dH^{-1}$. A diagonal of $K$ equals the **normalized** corresponding deletion determinant, including the initial convention $D(\varnothing)=4$. Bordering by $v$ gives $b=dH^{-1}v$, $e=d(n-v^\top H^{-1}v)/4$. Deleting old coordinate $i$ gives $(eK_{ii}+b_i^2)/d$. I checked the sign of the off-diagonal inverse block $-b$ and the factor of four in $z=(dy-b^\top w)/4$. The last determinant is $(ef-z^2)/d$.

Only the chosen size-21 minor needs to be globally largest. Both one-row substitutions have $eK_{ii}+b_i^2\le d^2$, with equality allowed. With $k=\max K_{ii}$ one obtains $Td<ef\le d^4/k^2$. Deleting greedily thereafter gives $d^{n-j+1}>Tk^{n-j}$ at size $j$. For a forward step the strict integer-root cutoff follows immediately. Multiple maxima, including repeated identical profiles, remain admissible. A surviving generated chain can satisfy only local maximality. This asymmetry explains extra, impossible outputs.

For a prefix the conditional cost cannot decrease as more coordinates are fixed. If a final determinant exceeds $L$, its prefix determinant must exceed $\lfloor Ld_i/d\rfloor$. The test with `<=` is therefore safe even when the real threshold is integral. With $u_i\in\{-1,0,1,2\}$ the four changes from the zero digit are $2z-d_{\rm old},0,-2z-d_{\rm old},-4z-4d_{\rm old}$, where $z$ is the zero-digit inverse entry. These match [the profile recursion](pairs_r2.cpp). At size 21 one of $e,f$ must exceed $\lfloor\sqrt{Td}\rfloor$. A second enumeration down to $\lfloor Td/E_{\max}\rfloor$ includes every possible partner. The square sieve enumerates all residues and finishes with integer multiplication.

### 3.3 Symmetry and the shared list

Identical rows of $G-20I$ describe actual transpositions. The two masks of [Marks](pairs_r2.cpp) distinguish all four scores, including exceptional status. The previous-coordinate test orders even noncontiguous members of a class. Canonicalization uses all unordered pairs on both planes. A refinement collision can cause extra branching. An equality decision compares the complete packed result of a permutation. Splitting into components at entries different from $-1$ and retaining all sizes is lossless. The alternate implementation requires an actual bijection.

Two sorted profiles need **relative** permutations. The exceptional path starts at descending order, enumerates with `prev_permutation` and orders the second only inside cells of equal first digits. For binary profiles in one class the attainable intersection is the entire interval $[\max(0,i+j-s),\min(i,j)]$. The loss from perfect alignment is thus any integer through $\min(i,j,s-i,s-j)$. On a zero-sum change the inverse acts by $1/20$, giving the common increment $d/5$ in $z$. Summing the capacities and restoring every allocation only after the square test is valid. In [sharing_r2.hpp](sharing_r2.hpp) the last common one and first free zero preserve order in the split classes. In the final emission the choice of which equal positions to move is immaterial. The test on the last digit of a new twin is needed, and is present.

For the 20-row parent let $d,e,f,p,q$ have the meanings of §4.6. I obtain
\[
 f\le e,\qquad p\le ef/d,\qquad q\le e^2/d,\qquad
 p>Td/e,\qquad f>Td^2/e^2\ge Td^2/C^2.
\]
The two floors can only decrease the lower bound. The common pool deliberately bypasses the substitution and split tests for the wrong parent. The child applies them anew, with its own classes, all 21 cofactors and all four mutual digits. An isomorphic copy with a different predecessor still has the same argument because replacing *any* of its rows is allowed in the definition of the maximal 21-minor.

### 3.4 Local forms and rank modulo five

For a realizable rational form the product of Hilbert symbols of unordered orthogonal pivots equals one. The change of basis via two positive summands in §4.4 suffices for necessity. With consecutive normalized determinants $d_i$ each accumulated factor is $(d_{i-1},-d_i)_p$. The last two factors give $(-d,e)_p=\epsilon_p(H)(d,-1)_p$. Units at odd primes with $p\nmid d$ are handled by unimodular splitting, including the inert case where $v_p(e)$ must be even. Prime 2 needs the odd unit modulo eight. I checked both class encodings, inertia shortcuts, table construction and repeated division logic. A finite prime list suffices for a rejection test.

If a linear dependence of the formal twin differences exists modulo five, every zero-sum integral lift $x$ gives integral $y=Y^\top x/10$. The factor two follows from parity, and $Hx=20x$. Thus $\|x\|^2=5\|y\|^2$, $Yy=2x$, $10\mid\|x\|^2$, $\|x\|^2\ge10\|x\|_\infty$, and $\|x\|_1\ge10$. I independently tried all nonzero coefficient vectors and all four scalar multiples, selecting lifts by minimizing over zero-sum choices of each residue or that residue minus five. The 14 independence patterns have no admissible direction. The two six-difference cases give 324 and 432 projective directions and no complete projective line. The separate column-span proof in [rank_span_r2.py](rank_span_r2.py) also passed. Its intermediate counts use a different necessary test.

The differences live in a totally isotropic subspace. At even complementary dimension, a maximal half-dimensional isotropic space forces square discriminant over $\mathbb F_5$ because $-1$ is square. The nonsingular quotient is obtained using one representative per class. I checked the zero-diagonal pivot replacement in [rank_r2.hpp](rank_r2.hpp), the parity of the dimension correction, the Smith-valuation shortcut and the disabled-test sentinel. A split induces a nonzero functional, since $-5,-1,3,7$ are pairwise distinct modulo five. The retained subgroups therefore need dimension strictly below the old cap. Applying this as soon as the nonsingleton coordinates are assigned is valid. Skipping some split tests only admits extra graphs.

## 4. Attempts to break the enumeration

### 4.1 Independent inclusive replay through 19 and comparison of completions

I used the primary C++ source in scratch space, unchanged up to construction of the size-19 list. The deduplicated counts, starting at size one, were

`1, 2, 4, 9, 13, 25, 43, 82, 146, 289, 623, 1411, 3448, 9170, 26574, 85038, 317039, 1421431, 7983464`.

At size 19 there were 3,766,532,749 recursive calls, 366,276,233 above budget, 16,011,196 accepted before deduplication and zero marked survivors. These match [the original trace](verified_r2.log).

For reproducibility, immediately before the final worker pool at [pairs_r2.cpp, line 867](pairs_r2.cpp), sort `list` by its native `Enc::operator<`, then take zero-based indices $17+137j$ below the list length. Run `complete` on exactly these 58,274 entries, once with `shared_profiles=true` and once with it false, leaving both rank and local screening on. Use fresh workers and a fresh set for each run. I used six threads and the inclusive target. The separate-core path visited 3,621,205 cores and tested 4,027,378,754 pairs, including 10,396,501 with an exceptional profile. The two sets of full serializations were identical. The 4,420 graphs comprised 4,184 binary and 236 depth-one graphs, with 2,905 roots and one equality graph. Every row occurred in the supplied archive. The SHA-256 of their lexicographically sorted complete ASCII lines, retaining LF, was `0002b130c6bef2dcff1ebb122ac004fc079333b8e0ce7f6813544046e93afba1`.

This test compares the implementations of sharing. They share lower-level arithmetic, the final pair search and some filters. The sample is deterministic, not a statistical bound on missed cases. I tested double exceptions separately.

### 4.2 Reverse paths from difficult leaves

I used every archive line at roots 662,671,875, 662,671,900, 668,860,416 and 703,125,000, every depth-two line, and every zero-based line index divisible by 6,001, taking the union. There are 388 inputs, by depth 305, 31 and 52. This includes the mixed $(-5,7)$ case. The whole archive contains 14,771 single $-5$ changes, 673 single $7$ changes, 51 double $-5$ changes and one mixed pair.

I shuffled each input using successive `random.Random(179).shuffle` calls on natural row order, in archive order. Using exact rational inverses, I maximized the two-by-two complementary principal determinant over all 253 pairs, taking the first maximizer, then successively deleted a maximum inverse diagonal. I checked the strict power inequalities back to size two. There were 37 ties for the first choice. Every chosen 21-core was binary. I then started the actual completion machinery separately at the canonicalized 21-core and the preceding 20-parent, checking full encoded membership of the target.

One assertion failed in my first version of this stress test. I investigated instead of assuming every archive record had to be reproduced on every chosen chain.

* The only missing target on either path was sample index 263, the unique archived root **664,329,080**. Removing the rank filter recovered it from both starts. All ties at the record and all double exceptions were recovered.
* For this graph the largest 21-minor is unique, with normalized determinant 16,201,651,213,748,175. The two twin pairs require two independent differences. Ordinary elimination modulo five on the original rows, followed by a determinant on an independent principal set, gives a cap of one. The full-column checker finds **zero** columns. The archive can contain it via a different, merely locally maximal path. No real sign matrix can be lost this way.
* Three further sampled graphs at indices 56, 288 and 335 admit a stronger split rejection when the full Witt bound is evaluated. The implementation is allowed to skip it. All three are over-inclusions. The targeted runs exercised 2,315,966,148 and 72,997,639 pairs, respectively from the size-20 and size-21 starts.

### 4.3 Independent profile and local-form check

For zero-based indices divisible by 25 in that sample, plus 12 (the witness), 56, 263, 288, 335 and 387, I obtained the actual ordered 21-row parent from `Greedy::prepare`. I dumped all substitution-admissible profiles with both optional screens off at the safe lower floor $L=\lfloor T\max K_{ii}/d\rfloor$. This follows from $f\max K_{ii}\le d^2$ and $ef>Td$. I recorded the C++ local pass bit separately for each profile.

In my independent enumeration I inverted **every prefix** over rational numbers directly. Write $\Delta_i=\det H_i$, $\Delta_0=1$, and $N_i=\Delta_i v_i^\top H_i^{-1}v_i$. For the next actual score $x$ and last row $r$ of $\operatorname{adj}H_{i+1}$,
\[
 N_{i+1}=\frac{N_i\Delta_{i+1}+(r_{1:i}v_i+\Delta_i x)^2}{\Delta_i}.
\]
I tried the four actual scores in increasing order subject to the twin order, testing $dN_i<(23d-4L)\Delta_i$ by cross multiplication. I checked the final substitution bounds with full matrix-vector products. For the local test I used all unordered pairs of **ordinary pivot** classes, completing the trace with square classes $e/\Delta_{21}$ and $1/e$. I evaluated all 32 primes, including odd primes that the generator can skip.

| Profiles | Rejected locally | Pass locally |
|---|---:|---:|
| Binary | 66,640 | 40,552 |
| With exceptional digits | 62,084 | 36,394 |

The sets of digit strings, exact determinants and bits agree entry by entry. This specifically tests off-by-one errors in the prefix budgets, inverse update signs, ordering and fast prime logic.

### 4.4 Deeper stored outputs and intentional faults

I replayed [compare_r2.py](compare_r2.py) with `--identical --workers 4` on the stored primary local-only list and alternate list (historical scratch outputs, omitted from this release). The 55,967 and 191,482 descriptions give the same 55,967 keys and the same canonical SHA-256 `f7826850c3bc085ae88e7cae8f53a9c8787731e2332c98ba0082792cacacbfe8`. These are stored-output comparisons. I further took the **actual** primary inclusive archive restricted to $k>670\,000\,000$. Its 27,351 lines form a subset of the local-only list even before relabeling. I reran [rank_obstruction](rank_r2.py) on all 28,616 differences. The first failures numbered 28,602 at size 21, 13 at size 20 and one at size 19. The older log's 2,905 figure pertains to the higher-cut audit.

For negative controls I ran the same 388 size-21 starts after changing scratch copies. The unmodified baseline missed only the impossible graph just analyzed.

| Deliberate fault | Additional targets lost |
|---|---:|
| Raise $T$ by one, changing inclusive to strict | 258, including the actual witness |
| Suppress every final graph containing an exception | 83 |
| In the last binary overlap loop permit only zero loss | 52, including 44 at equality |

I also changed a serialized root, broke one symmetry bit, removed a diagonal bit, gave an incorrect depth, and repeated an exceptional pair. Both the primary Python checks and the raw C++ checks rejected all five. Deleting a row or duplicating one changed the archive hash.

The [top-level controller](verify_r2.py) checks process status, level tags, termination and declared square count. A fabricated subprocess stream with a count mismatch was rejected. Its `exhaust` function accepted a self-consistent empty stream with all level tags. The full controller would reject an empty result later on its witness test. The point is narrower. A consistent omission below the earlier audited cutoffs can escape these bookkeeping checks. Lines [831–835](verify_r2.py) also allow multiple distinct realized graphs at the record, since they compare the set of positive **roots**. The recorded positive count, the separate leaf checker and my replay establish uniqueness here. Pinning the archive digest, expected counts and singleton positive key in a release regression test would improve diagnostics. No digest proves coverage of a search that was wrong from the outset.

## 5. From a Gram to 23 sign columns

### 5.1 Review of the two supplied solvers

I checked [signs_r2.py](signs_r2.py) from decoding through canonical keys. The quotient $C=aI+H\operatorname{diag}(s)$ is similar to a positive definite matrix even when $H$ is singular. Solving $CR=-k^2H$ gives $k^2(aG^{-1}-I)=ZRZ^\top$. Hence a column type $b$ needs $b^\top Rb=-3k^2$ and $Rb=0\bmod k$. The latter follows from integrality of $2kX^{-\top}$ and even $a$. The gcd reduction checks divisibility before division. Mixed-radix encoding and reverse decoding agree. Both enumerators keep the middle left combination when it is zero, and odd total size excludes the all-zero type. The packed digit bound prevents all cross-lane borrows in the zero test. A fallback starts before yielding any partial congruence list.

The product moments, exact ordinary dot product $-b^\top Rc/k^2$, overlap interval including residue modulo four, repeated-type compatibility and minimum support size are necessary. The pivoted clique recursion removes the pivot's self-edge only for the simple support graph. Counts retain caps for repeats. The modular solver enumerates free variables including zero, uses $1009>23$, then recomputes all integer equations. The row symmetry of sign reconstruction acts only within equal prefixes. The final matrix product and determinant protect the positive direction. The diagnostic `parity_r2.py` is a genuine extra moment obstruction. The original full log used the long route on the dense example.

For [columns_r2.cpp](columns_r2.cpp), fraction-free Gauss–Jordan starts from $[G\mid4I]$ and divisor four. Every pivot, final determinant, symmetry and $GK=4k^2I$ are checked. The selected linear congruence follows by writing $v=1-2\,1_W$. I checked the sign of the cross sum, the Gray-code change index, the two halves excluding coordinate zero, complete bin traversal and full congruence recheck. Fewer than 23 columns cannot give an invertible matrix. Fixing a representative up to twin permutations and column negation preserves inverse orthogonality. Projected moments over $\mathbb F_{31}$ and the conditional span after removing one column are necessary. Iterating deletion is safe by induction on the surviving support. The [archive controller](verify_leaves_r2.py) checks the returned indices and roots, strict input/output pairing, the one live witness and the uncompressed digest.

### 5.2 New full-archive exclusion

I wrote an independent checker with no project imports. It constructs $K=4k^2G^{-1}$ by elimination modulo $2^{61}-1$, taking centered residues, and **multiplies back over the integers**. Every modular inverse is checked. An incorrect reconstruction would stop the computation. A separate exact condensation verifies positive leading minors and the full determinant. I used the following independent path for the columns.

1. With $v_0=1$, match two eleven-sign halves using a fixed linear combination of all 23 congruences $Kv=0\bmod 2k$. Its coefficients are $3571i^2+13i+79$ at zero-based index $i$. Enumerate both halves in ordinary order and evaluate the full congruences and $v^\top Kv=4k^2$ directly on each match. There is no assumption of uniform hashing or invertibility of a projection coefficient.
2. Let $x_i=(1-v_i)/2$ for $i>0$. Every realization must satisfy
\[
  \sum_{\rm columns} x_ix_j=(G_{ij}-G_{0i}-G_{0j}+23)/4,\qquad 1\le j\le i\le22 .
\]
This follows by multiplying every column by its first entry. Append the column count and reduce this **uncompressed** system modulo two. It has 254 coordinates, including the 22 diagonal moments. Testing the ordinary sign products modulo two instead would be useless.
3. For survivors use the count and all 253 off-diagonal sign products modulo 3, 101 and 5. Test the residual target after fixing one column against all inverse-orthogonal partners. It suffices to try one fixed column of each type, since within-class permutations preserve $G$, and both orientations have identical products. All partner columns are used. A single conditional round suffices here.

| First disposition | Supplied individual-column replay | New checker |
|---|---:|---:|
| No column | 212,721 | 212,721 |
| 1 to 22 columns | 127,329 | 127,329 |
| Binary moments | — | 92,315 |
| Unconditional span over odd fields | 92,324 | 12 |
| Conditional span | 10 | 7 |
| Retained | 1 | 1 |

Of the 20 survivors of binary moments, 11 fail at 3 and one more at 101. I checked the mod-3 ranks again with a separate two-bitset implementation. The seven conditional failures had 8,030, 5,779, 9,244, 37,500, 35,260, 9,108 and 3,832 possible columns. An initial two-stage harness needed a delimiter between its variable-length column list and a separately computed inverse. I corrected that scratch reader and reran the residuals. The combined checker in the appendix has no such intermediate file. It processed the full archive again, with all assertions enabled.

The one retained graph has 1,382 available columns and root 662,671,875. Its masks are

`487 415 127 24606 24606 6245 6245 1923 1923 1920 1920 6240 6240 24600 24600 491520 491520 491520 491520 7864320 7864320 7864320 7864320`.

The supplied explicit permutation check matches this graph to the positive control and embeds the columns of all 14 designs. A pass of the linear tests alone would not have established existence. The archived root range is 662,671,875 to 703,125,000. The least strict root is 662,671,900. The interval of 24 intervening integers is covered by the same inclusive generation inequality.

### 5.3 Equality and classification

For the fixed Gram I checked [classify_r2.py](classify_r2.py), [mass_r2.py](mass_r2.py) and [decompositions_r2.py](decompositions_r2.py). The two cliques of 11 sharing two types, with capacity sums $3+12+8=23$, force both multiplicity patterns. The half-differences on the two four-classes have opposite pairwise dot products. The three balanced axes in dimension four can each occur at most twice. This gives the matching on six indices, and the independent axis permutations and pair signs account for the $2\cdot15\cdot8=240$ reduced cases. The parity-normalized bipartite graph argument gives the same fixed-Gram mass $552\,960$ by orbit-stabilizer. I checked the factor of two for the simultaneous common sign and the column-set incidence factor in the independent recursion.

The supplementary replay returned 14 signed classes, 10 with transposition, 1,258 ordinary zero-one classes and 674 with transposition. The corresponding simplex calculations give 104 cube-symmetry classes and four distance shapes. Nonzero signed cofactor products are strictly between 0 and $2k$. A fractional maximizer would force two adjacent extremal sign vertices of the same determinant by independent rounding. The single-flip calculation rules that out. Distances use the normalized distinguished column, so the four Euclidean shapes need not coincide with the cube orbits.

## 6. Other search paths and machine arithmetic

### 6.1 Independent structural bounds and historical controls

I examined the portions of the proof that can corroborate H without being prerequisites for it.

* **Sharp exceptional extrema.** At a constrained maximum at or above $M_3$ every exception has depth one by the eight-unit argument. An unmarked extra pair could be corrected while preserving the constraint. Ordinary edges must join true twins in the entire matrix, since cloning an ordinary endpoint preserves all marks. The complete list on the incident vertices is one edge, an adjacent or disjoint pair of edges, a triangle, a three-edge star, a three-edge path, a wedge plus edge, or a three-edge matching. For [exceptional_r2.py](exceptional_r2.py) I checked the $E^k$ scaling, the ceiling for beating an integral maximum, the interval relaxation for intersections, the tree and Fischer product bounds and the sorted-loop breaks. In particular a matching can repeat the same two-profile choice. The three stored cross-block assignments cover disjoint pairs. The four-by-four expression has the required positive squared cross determinant. The supplementary run reproduced the 2,591 partitions, 8,306 final six-coordinate trials, and peaks 479,110,748,291,015,625, 456,242,187,500,000,000 and 436,642,578,125,000,000.
* **Weighted endpoint extremum.** For [anchor_r2.py](anchor_r2.py) the tangent bound is exact when $v=d/k_i$ and lowering the diagonal leaves a positive Schur complement. At the smallest permitted modified diagonal $23/3$ the first ordinary extension still has cost less than three for either exceptional score. Ordinary cloning then yields whole classes. Ordering $x\ge y$ uses the smaller deletion denominator for the larger objective. The bound $6E-b\sum w_i/4$ is rounded up in code. The rearrangement interval can only overestimate the determinant. The two size-21 upper root floors 661,451,585 and 648,617,858 both fall below the record.
* **Reverse catalogue.** In [search_r2.cpp](search_r2.cpp) I checked the induction on completed determinant and connected size, the non-cut edge score, singleton selection in the pendant rule, recomputation of twins after deletion, per-size closure, and sorted component multisets with repetition. The non-cut rule uses the old graph after deletion. When two or more neighbors are selected, deleting any old non-cut vertex leaves at least one such neighbor, as required. If no eligible edge exists, the minimal separated side of a cut vertex consists of complete pendant components. Replacing the cut vertex by a leaf copy separates off the root side and gives the smaller predecessor. This covers the case where ordinary cloning could disconnect the component.
* **Cost and outward steps.** The stored pair is $(m,w)=(\det B,\mathbf1^\top\operatorname{adj}(B)\mathbf1)$, with normalized determinant $4m-w$. The upper hull is valid for the linear pad functional and discarded pads are certified individually. In (3) the largest usable $d/x$ weakens the squared penalty and the largest $E$ enlarges the budget. The two estimates need not use the same pad. The code rounds the budget and denominator up and the distance down. In `screen` the cross term is favorable on $[0,1]$, including the $l=0$ convention. The fixed-point exponential denominator rounds down through all six squarings. Ceiling products and a floor cutoff preserve possible successes. Exact leaf comparisons finish the test. The recursive outward step copies the parent inverse, permits repeated pair indices and descends on the determinant bound even for nonsquares. The delivery sanitizer replay recovered all four double-exception examples from nonsquare ancestors.
* **Alternate generator.** In [alternate_r2.cpp](alternate_r2.cpp) I checked adjacency-preserving matching, residue partitioning, ordered digits, both applications of relative placement, the sign in $(e b(v)-z b(u))/d$, the valuation-equality special case, three square tables and bisection. The cap of two marks relies on the separate exceptional extrema, and the binary prefixes rely on the weighted bound. The two extra delivery filters use genuine subsets of twin differences. The partition signature is invariant under relabeling, and only explicit matches eliminate graphs. Both direct engines still use the same largest-minor argument.
* **Recorded controls.** I examined the [longer audits](verified_audits_r2.log), [670-million comparison](verified_670_r2.log), [leaf replay](verified_leaves_r2.log), [supplementary log](verified_more_r2.log) and the separate [bridge](verified_bridge_r2.log), [limit](verified_limit_r2.log), [sharp](verified_sharp_r2.log) and [decomposition](verified_decompositions_r2.log) outputs. I kept descriptions, graph keys, roots and visits separate. At 685 million, for example, the reverse output has 1,096 descriptions but 1,015 keys. The newly run quick tests reproduce the latter, while the largest historical counts have the limitations in §2 of this audit.

### 6.2 Ranges, exact arithmetic and concurrency

I followed conversions and operation order in [core_r2.hpp](core_r2.hpp), the three search programs, [sharing_r2.hpp](sharing_r2.hpp), [rank_r2.hpp](rank_r2.hpp), [columns_r2.cpp](columns_r2.cpp) and [bounds_r2.py](bounds_r2.py). The review concerns the stated fixed inputs on 64-bit macOS with Clang C++20, GMP, LP64 and assertions enabled.

* A 23-bit vertex mask and 253 lower-triangle bits fit the chosen types. A straddling packed row uses the following word only when a shift is actually needed. No fourth-to-fifth word write is possible. Mixed-radix counts fit in $2^{23}$. The 64-bit color signature need not be injective. The actual equality keys retain every score. At most ten nonsingleton twin classes occur on the alternate 21-core.
* Normalized inverse numerators satisfy $|K_{uv}|\le V_{j-1}$ at size $j$ by positivity and diagonal cofactors. Before substitution the trial bound is $nV_j/4+49j^2 V_{j-1}/16$. The extra $(7j+4)V_{j-1}$ allowance covers transient updates. After substitution the stored coordinates have magnitude at most $d$. For accepted one-row borders $|z|\le(n+7)d/4$ and even an unsuccessful two-row determinant fits. Products are widened before multiplication. The shared floor is formed in stages. The unfiltered common list in the alternate engine uses the larger pre-substitution bound. I found no signed overflow on the stated ranges.
* For signed 64-bit operands the worst difference of products is bounded by $2^{126}+2^{63}(2^{63}-1)<2^{127}$. In the primary update the addition of a square to a determinant-cofactor product uses much smaller positive bounds. The Newton inverse is for the odd part only. The fast exact divisions are checked by multiplication in signed 128-bit arithmetic. Divisibility via a modular inverse compares against the unsigned maximum divided by the prime. All calls to the valuation logic in the compiled search have positive inputs. The big root thresholds are GMP integer roots and the Newton and bisection square checks use integer multiplication.
* For the reverse implementation I checked the cancellation by $v$ before the larger products, the strict comparisons on $E$, the 24-entry pad capacity, the $111h^{n-2}$ bound for trying the other bit, and the $100h^{2n-2}+4h^{2n}$ leaf bound. The last unused loop increments and prefix centers with negative signed values are covered under C++20 shift semantics. Row sums, subset cuts, residue bins, 2,048-entry halves, and modulo-31 updates in the column code fit their types. In the auxiliary Python programs integers and rational arithmetic are used for decisions. Timers do not affect pruning.
* Per-worker vectors are private during iteration. Work intervals come from monotone atomic increments, shared set insertions lock the owning bucket, and workers join before reductions or growth of the source list. Reordering equal-score visits cannot merge nonisomorphic graphs. I saw no unchecked equality-by-hash, shared work counter controlling coverage, or probabilistic acceptance.
* [CoreR2.lean](CoreR2.lean) ran under Lean 4.34.0. It certifies four scalar implications once the input inequalities are assumed. All matrix derivations, C++ and Python enumeration, finite-field calculations and limiting arguments remain outside those lemmas.

## 7. Supplementary stability review

I interpret a loss throughout this section as $1-\det G/U_n$, so for signs the numerator is $(\det X)^2$. Replacing that numerator by $|\det X|$ would change all constants.

### 7.1 Relaxation, non-block matrices and limiting deficits

I expanded the two-size product slope in §6.1. With the other sizes fixed its sign is that of $1/2-\sum_{\ell\ne i,j}f_\ell$. Merging deletes a part and a balancing step lowers the sum of squares. This supplies a terminating route even at zero slope. Reversing both operations, including splits into equal parts, is sufficient. The two smallest parts give a strict merge at balanced lengths above seven in the stated range. The length-eight calculation requires the two special residues modulo eight. Real averaging for lengths at most six has positive slope on the used interval.

I independently formed polynomials in the progression index by coefficient convolution, then converted monomials to falling factorials via $x(x)_j=(x)_{j+1}+j(x)_j$. This avoids the submitted numerical forward-difference routine. I obtained **350 valid polynomial comparisons** across the seven residue progressions, including all neighboring transfers and the tails for $1/n^2$, $1/(100n)$, $13/n^2$ and $1/(20n)$, as well as the non-block comparisons. I checked the leading coefficient ratios $98/121$ and $50/11$. The explicit orders 59, 63, 67, 71 and 75 cover the transition and the stated minima. The incoming-merge estimate and strict slope inequalities at the proposed runner-up exclude ties along an earlier zero-gain path.

For the last clone, equation (6) follows by a block inverse followed by a rank-one update. The coefficient $-\beta_i$ yields the exact interior chord penalty. To maximize outside block forms, one partial coordinate must stay partial when the others are rounded. Its remaining interval has endpoints $1,r_i-1$. The other candidates have at least two filled parts. This handles size two and singleton cases. I checked the separate exception argument at seven. The [non-block implementation](nonblock_r2.py) covers 124 orders, 2,553 partitions and 4,078 deletions. The determinant of one missing edge agrees with the rank-two formula. The two successive logarithmic estimates for $n\ge500$ reduce $m$ first to at most three and then to one. The loss of an unbalanced base plus a change is too large.

For bounded scaled losses, the number of touched pairs and the seven size offsets are bounded. Passing to fixed data on a subsequence is legitimate. In units $2/121$ the generators are $49,275,429,1661$. The variance term, the trace and the second elementary symmetric function give the listed costs. Cross-interactions of distinct edges contribute only at higher order in the fixed-support expansion. If $b$ fails the three-square criterion, $b-2$ is $2,5$ or $6$ modulo eight and the shifted centers supply two units. Complementing the offsets handles residues above three. Placing finitely many disjoint changes preserves positivity for large $n$.

### 7.2 Sign gaps, the finite bridge and sharpness

* **From a nearby Gram to a partition.** In §§7.2–7.5 high partitions follow by reversing the terminating path and summing the transfer losses. The variance bound gives the claimed size interval, including the margin for one deletion or transfer. On the support of $E$, row-sum bounds for the restricted inverse control both the trace and the squared trace term. The logarithm estimates use upper bounds on $\log(1+t)$ on their stated domains. In the reverse-clone step the test vector $P_0^{-1}v$ gives the correct lower bound for $Q$. Independent rounding lowers the expected cost by exactly $\sum\beta_i k_i(r_i-k_i)$. A nearest incorrect corner would cost too much. Once the nearest corner fills one part, the sharper inverse-vector estimate closes the induction. Undoing an exceptional step uses the triangle inequality for $\sqrt m$. In the intermediate finite range a one-step departure from the binary alphabet changes the squared error by at most three when larger magnitudes have already been excluded.
* **Two Grams are crucial.** Both sides can be parity-normalized at once because the number of odd columns is then even. A minimum positive error degree gives a vector supported on $k$ indices. The support bound on $X^\top w$ uses the entries being signs. On the dual clean positions it is constant within each part by $BX=XB'$. The lower bound for the singular value on clean class constants uses $4I-J$ with singular values 3 and 4. I checked the adverse signs and the factor of $\sqrt k$ on the dirty rectangle. Once errors vanish, the images are the class-constant spaces, so all rectangle sums are constant. If either side has odd size the relevant sum cannot vanish. Divisibility by $y/\gcd(x,y)$ and the two variance cases force the seven equal sizes in §7.6.
* **Finite enumeration.** In [stability_r2.py](stability_r2.py), [uniform_r2.py](uniform_r2.py) and [sharp_r2.py](sharp_r2.py) I checked all balanced starting lengths and the length-eight cap where used. Reverse closure deletes one member of a current true-twin class, splits selected and unselected rows on restoration and merges identical rows afresh. A full graph with the smaller non-block as a principal submatrix remains non-block. The quotient solver checks $CR=hL$ and symmetry of $R$. Formula (15) follows from the Schur complement, with the factor $a^{n-2-m}$. The independent corner rounding increases its expected value by exactly $16\sum R_{ii}k_i(r_i-k_i)$. All relevant diagonal coefficients are checked positive. At least one corner pays this penalty. Ordering the corner flags and then only ordering final coordinates with identical flags preserves a representative. The recursive insertion loop restores the previous coordinate before trying another index. It does not prune solely because an intermediate changed profile is low.
* **Independent and differential tests.** I recomputed the four finite exceptional-entry inequalities over all 85 orders 11 through 347 with cleared denominators. For orders 11, 15, 19, 23 and 39 I also compared *every deletion's set of high children and determinants* between the sharp corner method and the other count-profile recursion, using $U$ even where the latter could use $W$. They agreed on 3,472 deletions, 65,918,907 completed count profiles and 2,418 distinct graphs across these orders. This is a differential check with shared quotient code. I stopped this intentionally weakened, slower extra experiment during order 59. The ordinary full supplementary replay had already completed. Both recursions use the same graph representation, so agreement is evidence specifically for the extension pruning.
* **Totals.** The short finite proof gives 416 partitions at 86 orders and just the two equal-block squares at 91 and 147. The $6/n^2$ closure has 5,093 graphs, 963 non-blocks and eight square partitions. The $13/n^2$ closure has 12,076 partitions, 115,682 deletions, 34,169,586 corner tests, 2,239,763 profiles, 68,994 graphs and 44 square cases. Of the 44, five satisfy the final small-order ceilings, 29 fail a local test, seven fail rectangle sums, one fails by the odd-dimensional rational eigenspace and two fail the sign conditions. I checked the pairing by equal determinant on opposite sides, the parity in the sum condition, the 79 obstruction and the independent three-singleton argument at 23. The 79,934 upper finite partition tests leave the five listed square cases. The unequal one at 579 is excluded by $81\cdot85>576+3\cdot81$. The analogous argument at 183 uses $25\cdot27>255$.
* **Sharp constants.** Bordering the cyclic six-by-six zero-one witness at order seven gives root 9 in units $2^6$, maximal by $\lfloor\sqrt{84}\rfloor=9$. The explicit order-11 Gram and order-15 witness give $363/28$ and $675/52$. The order-seven scaled deficit is $7/4$. The $13/n^2$ bound from 19 is not asserted sharp. The comparison with $1/(20n)$ switches at 260, between progression orders 259 and 263.

### 7.3 Larger-scale asymptotics and the explicit bound

For §7.11 I audited the compactness argument separately from [the scalar checks](limit_r2.py). A minimizer of the prediction error differs from a provisional seven-label description on only $O(1)$ vertices after relabeling, as follows from retaining all but $O(n)$ within-part pairs. Removing the $J$ largest labeled error degrees makes the largest remaining degree at most $2m/J$. This is what controls the mixed trace with an $O(1/J)$ error after scaling the logarithm. The inverse perturbation estimate and the reference Schur expansion hold for fixed $J$. Taking $n$ to infinity first avoids any claim of uniform convergence in the removed set size.

The excess profile cost expands to $77C=14+22S+28S^2-64\sum p_i^2$. The assigned-vertex test uses $p_i\ge1/2$ and maximality of that component. For an unassigned vertex use $\sum p_i^2\le\min(S^2,S/2)$. The resulting charges $29/11$, $25/11$ and $2/11$ apply as a **maximum**, so no simultaneous addition of overlapping charges is needed. The first-failure argument along one-row reversals avoids summing errors over an unbounded path length. Correcting nonbinary entries pays for the pair and its two incidences and bounds the sum of squared depths. I found no loss of a large-degree vertex in this argument.

In eliminating sparse sign errors I checked the case of an entirely dirty part. Its number of degree-one members exceeds $m$, so two have unequal error rows. The cases of bounded $k$ and $k\to\infty$ use different norm bounds. The remaining unassigned singleton is excluded by the displayed $16/3$ identity. For the two limiting partitions, equality of traces gives equal variances. The finite residue argument fixes all differences of row and column sums. The characteristic polynomial $(TQ'-3Q)/4$ loses only the coefficient of $T^3$. One common positive size recovers it. The rational eigenspace argument requires alignment of the two partitions first, which is available here.

I checked the two- and three-level alternatives, including the reflected multiplicities. In the split two-level case with multiplicities 1 and 5 on the second level, the only variance-compatible limit forces $B-A$ to approach $-1/2$, impossible for integers. In the two-size case the limit of $\Delta/k$ solves $x^2-30x+49=0$, so $D-d$ would have a nonintegral irrational limit. In the three-level case with multiplicities $1,5,1$ the sign of $AB$ matters. The negative case contradicts parity and the positive case gives excessive variance. With extreme multiplicities two and one, the bound on $\|z+(\sqrt{11}-2)\alpha\|$ puts an outlying middle size within $1/3$ of an extreme. The reciprocal sum then has magnitude greater than three, contradicting the size equation. These arguments justify the liminf $1/3$ outside equality, with no assertion of sharpness.

For [§7.12](R2_REPORT.md) and [bridge_r2.py](bridge_r2.py), the real-balance log identity gives the claimed lower coefficient by concavity on the full deviation interval. The error bound on successive intervals uses the smaller left endpoint of $m/n$ and the smaller right-end value of $\gamma$. In the reverse clone both the rounding penalty and the probability of the wrong nearest corner are required. The projection bounds distinguish $k=1$ from $k\ge2$. The equality of weighted means and the variance below $.15$ isolate a single outlier on each side. The earlier characteristic-polynomial argument applies once that common outlier is known.

I checked the final 24 quadratic eliminations by a second method. In order $r=2,4,6$, with $z=1,\ldots,8$, moduli excluding a solution of the cleared quadratic with integral $\Delta$ are

`(2,5,2,3,2,7,2,–), (2,3,2,5,2,11,2,3), (2,7,2,3,2,11,2,7)`.

For each modulus $m$ I checked every $k\bmod m$, also requiring $\gcd(z,m)\mid(4r-7z)k$. The remaining case $(r,z)=(2,8)$ reduces to $265k^2-532k+256=0$, with roots $64/53$ and $4/5$. Neither is integral. This verifies the last finite obstruction for $1/(20n)$ independently of the discriminant loop.

### 7.4 Arithmetic scope

For seven equal blocks, squareness reduces to $4q-3=(8t+1)^2$, allowing signed $t$. This argument suffices for the stability exception. The separate unequal-block Pell calculation needs the correction in §1.1.

I checked the restricted dot-product determinant classes $q$ and 7, the even-dimensional scaling exponents and the product identity $(a,q)_p(d,-7)_p=(-a,d)_p$. The two constituent symbols can share a negative place only at 3. Reciprocity then separates them when the product passes globally. The norm calculation and inert-prime exponents agree, including the different behavior at 2. [arithmetic_r2.py](arithmetic_r2.py) reproduced 42 passes among the 600 tested parameters and first order 511. The norm-to-quotient construction has the stated odd integral entries. In the local converse the $p\mid q$ step uses $p\ne3$ and an invertible starting matrix, and the Newton correction squares the error. Sign adjustment by a coordinate swap permits even reflection lists before simultaneous approximation. None of these local results certifies matrix entries of absolute value one.

For the density bound, each of the two disjoint prime families contributes 30 of 120 reduced residue classes. Each chosen prime forbids $2(p-1)$ classes modulo $p^2$. The squarefree weights have $\lambda_1=1$ and absolute value at most one by divisor expansion. The lcm sum diagonalizes to $1/G(z)$ and the crude CRT error is $O(z^6)$. Mertens in progressions and the mean of $\log l$ give $G(z)\gg\log z$, hence the claimed $O(\sqrt X/\log X)$ exceptional count. That upper bound still allows infinitely many passing parameters. I checked the Pell-unit construction and the local choice of a nonsquare coefficient in §8.7. For order 511, the Fourier row norm forces $p=73$ and seven cycles. The identity $127^{18}\equiv-1\bmod73$ makes inversion a Frobenius power in the reduced ring. Dividing by 127 repeatedly contradicts the odd valuation of $508^7$. **Unrestricted sign equality at 511 remains undecided by this argument.**

The general number-theoretic conclusions use the classical rational classification of quadratic forms, Hilbert reciprocity, the three-square theorem and Mertens' theorem in fixed progressions in the forms cited in the report. I checked their applications. The order-23 exclusion only needs the elementary necessity of the local test.

## 8. Evidence boundary and disposition

I would accept the mathematical argument for H subject to the normal trust in a computer-assisted enumeration. I would ask for the §8.1 repair and a coherent source release before publication. A second full generation, preferably with independently checkable coverage of the lower branches, would materially strengthen assurance. There is no evidence here of a counterexample or of a false upper bound.

I recomputed all weighted keys from the stored archive with the supplied canonicalizer. There are 432,385 distinct graph keys and 64,259 roots. The sorted length-prefixed key digest under `compare_r2.digest` is `c7bf60db18eff5fc840b00ccc46dbb2e345be0fd6a392d7009c308a9969766f1`. The [original main log](verified_r2.log) records 517,460,599 visits to 21-cores, 546,643,450,643 pairs and 327,943,642,697 high evaluations. These are original run counts. The substantial jump near 380,000 Python results is compatible with ordered process-pool delivery waiting for a slow batch. That timing alone neither proves nor refutes completion. The independently processed full list is the relevant check.

Snapshot SHA-256 values follow. They identify what I examined and do not retroactively bind an earlier executable to its sources.

| Artifact | SHA-256 |
|---|---|
| [R2 report](R2_REPORT.md) | `1d496d1255398ed1cfcf41cb08c93a351064db47aea76168c2fc2e47fc8b1306` |
| [Primary generator](pairs_r2.cpp) | `fc6b15b9fbc18ba7a5dcf95eb9f6dc37689a037f6fb4714c25b2977fe6ba16ec` |
| [Core](core_r2.hpp) | `3d3a1d509895eb5864a3a89da52eaec4143f0744df8d82cc7fc5a54ea244aed0` |
| [Rank](rank_r2.hpp) | `5c7c448a75a98f53fdb475f69c5ebf846c5d5eed6f24ee1883f873ed64873ecb` |
| [Sharing](sharing_r2.hpp) | `ebe2192ed6c5155ea70e3b2f9f3e8f2ad94c0c9b8d962eda30fc9367f3e9252b` |
| [Top-level controller](verify_r2.py) | `dc982d327cc26fae6a3a055d751357334d5b7c49a6670a67df6fd781791e2165` |
| [Delivery controller](verify_r2.py) | `f010482a2ca8c4b24dc25cb7370fd404ec16db6629629d60eb7426b21c3b973a` |
| [Main transcript](verified_r2.log) | `420b360b74f7f3e9840169ed025492b7cd347c720dc315873849e803360fe1ce` |
| [Archive, compressed](https://github.com/aliuyar1234/verified-math-bounds/releases/download/hadamard-23-v1/squares_r2.txt.gz) | `d5584bed8e70e73b1e7e9ea027cc7c071b033fdd24f989166f91f7e573f18070` |
| Archive, decompressed | `98bbe6216d3b4f02f7c5f92b9c71704420e1ebefe2ee6fd247aadfdbbefc3723` |

## Appendix. Independent, reproducible checker of the full leaf archive

This is a stand-alone check of the stored matrices. It has no search or project imports. It independently verifies positivity, determinant, inverse and the exclusions in §5.2 of this audit. It prints a surviving graph, whose realization is checked separately using the 14 explicit designs. Running the program on a truncated stream by itself is insufficient. Use the digest and count in the driver.

The determinant recurrence uses positive divisors and signed 128-bit numerators, with checked exact division. The modular reduction uses the identity $2^{61}\equiv1\bmod P$, $P=2^{61}-1$, and checks each computed inverse. The product $GK$ is verified exactly even if a residue lift were wrong. Each linear combination coefficient is below $1.8\cdot10^6$ and is multiplied by a residue smaller than $2k$, well within a signed 64-bit word. The largest odd modulus is 101. A row is reduced at most 254 times with individual corrections at most $100^2$. Column masks use 23 bits. The extra test uses all raw vectors as partners and only compresses the choice of a fixed vector by genuine permutations. It makes no special exception for a record root before deciding whether a column can participate.

The formatted C++ below and the Python driver can be saved as `referee.cpp` and `replay.py` in a new scratch directory with a copy of the archive. Compile there with `clang++ -O3 -std=c++20 referee.cpp -o checkref`, then run `python3 -B replay.py`. This uses eight independent streams. I ran the combined implementation on all records. I also compiled the formatted listing and checked it on the 20 survivors of the binary test. The two listings have identical program text after removing whitespace and normalizing header order.

The full pass produced the following two lines. The counts after the total are no columns, too few, binary span, mod 3, mod 101, mod 5, conditional exclusion and live.

```text
LIVE 662671875 1382 487 415 127 24606 24606 6245 6245 1923 1923 1920 1920 6240 6240 24600 24600 491520 491520 491520 491520 7864320 7864320 7864320 7864320
[432385, 212721, 127329, 92315, 11, 1, 0, 7, 1]
```

### C++20 checker

```cpp
#include <cstdio>
#include <cstdlib>
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <numeric>
#include <vector>
using namespace std;
using u = uint64_t;
using s = int64_t;
using I = __int128;
using Q = __uint128_t;
constexpr u P = (1ULL << 61) - 1;
constexpr int N = 23, M = 2048;
u mul(u a, u b) {
    Q t = Q(a) * b;
    u x = (u(t) & P) + u(t >> 61);
    return x >= P ? x - P : x;
}
u sub(u a, u b) {
    return a >= b ? a - b : P + a - b;
}
u powr(u a, u k) {
    u x = 1;
    for (; k; k >>= 1, a = mul(a, a))
        if (k & 1)
            x = mul(x, a);
    return x;
}
using Row = array<int, 254>;
template <int p>
bool reaches(const vector<Row> &H, const vector<int> &allowed, const Row &target) {
    vector<Row> basis(254);
    auto step = [&](Row v, bool insert) {
        for (int j = 0; j < 254; j++) {
            int a = (v[j] % p + p) % p;
            if (!a)
                continue;
            if (!basis[j][j]) {
                if (!insert)
                    return false;
                int b = 1;
                while (b * a % p != 1)
                    b++;
                for (int h = j; h < 254; h++)
                    basis[j][h] = b * (v[h] % p) % p;
                return false;
            }
            for (int h = j; h < 254; h++)
                v[h] -= a * basis[j][h];
        }
        return true;
    };
    for (int i : allowed)
        step(H[i], true);
    return step(target, false);
}

struct Audit {
    int G[N][N];
    s K[N][N], k;
    void inverse() {
        u T[N][2 * N] = {}, d = 1;
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++)
                T[i][j] = (P + G[i][j]) % P;
            T[i][i + N] = 1;
        }
        for (int i = 0; i < N; i++) {
            u p = T[i][i];
            assert(p);
            d = mul(d, p);
            u f = powr(p, P - 2);
            assert(mul(p, f) == 1);
            for (int j = i; j < 2 * N; j++)
                T[i][j] = mul(T[i][j], f);
            for (int h = 0; h < N; h++)
                if (h != i) {
                    u a = T[h][i];
                    for (int j = i; j < 2 * N; j++)
                        T[h][j] = sub(T[h][j], mul(a, T[i][j]));
                }
        }
        assert(d == mul((1ULL << 44), k * k));
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                u a = mul(4 * k * k, T[i][j + N]);
                K[i][j] = a > P / 2 ? -s(P - a) : s(a);
            }
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                I dot = 0;
                for (int h = 0; h < N; h++)
                    dot += I(G[i][h]) * K[h][j];
                assert(dot == I(i == j) * 4 * k * k);
            }
    }
    using word = array<u, 4>;
    word basis[256]{};
    int top(const word &v) {
        for (int i = 3; i >= 0; i--)
            if (v[i])
                return 64 * i + 63 - countl_zero(v[i]);
        return -1;
    }
    bool reduce(word v, bool install) {
        for (;;) {
            int i = top(v);
            if (i == -1)
                return true;
            if (!(basis[i][i / 64] & (1ULL << (i % 64)))) {
                if (install)
                    basis[i] = v;
                return false;
            }
            for (int j = 0; j < 4; j++)
                v[j] ^= basis[i][j];
        }
    }
    vector<int> all;
    void test(int x) {
        I norm = 0;
        for (int i = 0; i < N; i++) {
            I sum = 0;
            for (int j = 0; j < N; j++)
                sum += (x >> j & 1) ? -K[i][j] : K[i][j];
            if (sum % (2 * k))
                return;
            norm += (x >> i & 1) ? -sum : sum;
        }
        if (norm != 4 * I(k) * k)
            return;
        all.push_back(x);
        word w{1};
        int pos = 1;
        for (int i = 1; i < N; i++)
            for (int j = 1; j <= i; j++, pos++)
                if ((x >> i) & (x >> j) & 1)
                    w[pos / 64] |= 1ULL << (pos % 64);
        reduce(w, true);
    }
    // Exact determinant cross-check. The previous positive Gram minor
    // gives the denominator for condensation, with a factor four per stage.
    void determinant() {
        s t[N][N];
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++)
                t[i][j] = G[i][j];
        s den = 4;
        for (int i = 0; i < N; i++) {
            s p = t[i][i];
            assert(p > 0);
            for (int a = i + 1; a < N; a++)
                for (int b = a; b < N; b++) {
                    I z = I(p) * t[a][b] - I(t[a][i]) * t[i][b];
                    I q = z / den;
                    assert(q * den == z && INT64_MIN <= q && q <= INT64_MAX);
                    t[a][b] = t[b][a] = s(q);
                }
            den = p;
        }
        assert(den == k * k);
    }
    // Final moment and conditional tests use the uncompressed coordinates.
    int extra() {
        const auto &cols = all;
        Row goal{};
        goal[0] = 23;
        int id = 1;
        for (int i = 0; i < 23; i++)
            for (int j = 0; j < i; j++)
                goal[id++] = G[i][j];
        vector<Row> terms;
        vector<int> ids;
        for (int x : cols) {
            Row r{};
            r[0] = 1;
            int i0 = 1;
            for (int i = 0; i < 23; i++)
                for (int j = 0; j < i; j++)
                    r[i0++] = 1 - 2 * ((x >> i ^ x >> j) & 1);
            ids.push_back(terms.size());
            terms.push_back(r);
        }

        if (!reaches<3>(terms, ids, goal))
            return 3;
        if (!reaches<101>(terms, ids, goal))
            return 4;
        if (!reaches<5>(terms, ids, goal))
            return 5;
        vector<int> reps;
        vector<int> rep(cols.size());
        vector<int> label(23);
        for (int i = 0; i < 23; i++) {
            label[i] = i;
            for (int j = 0; j < i; j++) {
                bool ok = true;
                for (int m = 0; m < 23; m++)
                    ok &= (G[i][m] - 20 * (m == i) == G[j][m] - 20 * (m == j));
                if (ok)
                    label[i] = label[j];
            }
        }
        vector<array<int, 23>> types;
        for (int i : ids) {
            array<int, 23> row{}, neg{};
            for (int j = 0; j < 23; j++) {
                row[label[j]] += 1 - 2 * (cols[i] >> j & 1);
                neg[label[j]] = -row[label[j]];
            }
            row = min(row, neg);
            auto p = find(types.begin(), types.end(), row);
            rep[i] = p - types.begin();
            if (p == types.end()) {
                types.push_back(row);
                reps.push_back(i);
            }
        }

        for (int i : reps) {
            I a[23]{};
            for (int z = 0; z < 23; z++)
                for (int j = 0; j < 23; j++)
                    a[z] += I(K[z][j]) * (1 - 2 * (cols[i] >> j & 1));
            vector<int> near;
            for (int j : ids) {
                I t = 0;
                for (int z = 0; z < 23; z++)
                    t += a[z] * (1 - 2 * (cols[j] >> z & 1));
                if (!t)
                    near.push_back(j);
            }
            auto rhs = goal;
            for (int j = 0; j < 254; j++)
                rhs[j] -= terms[i][j];

            if (reaches<3>(terms, near, rhs) && reaches<101>(terms, near, rhs) &&
                reaches<5>(terms, near, rhs))
                return 7;
        }
        return 6;
    }
    int run() {
        determinant();
        inverse();
        // One necessary congruence, a deterministic combination of the 23 rows.
        // Each half is a signed sum. No Gray code or incremental cut.
        s coeff[N] = {};
        s mod = 2 * k;
        for (int j = 0; j < N; j++)
            for (int i = 0; i < N; i++)
                coeff[j] = (coeff[j] + (K[i][j] % mod) * (i * i * 3571 + 13 * i + 79)) % mod;
        constexpr int B = 8192;
        int keys[M], next[M], head[B];
        fill(head, head + B, -1);
        auto slot = [](u x) { return (x ^ (x >> 13) ^ (x >> 26)) & (B - 1); };
        for (int m = 0; m < M; m++) {
            s v = 0;
            for (int j = 0; j < 11; j++)
                v += (m >> j & 1) ? -coeff[1 + j] : coeff[1 + j];
            keys[m] = (v % mod + mod) % mod;
            int h = slot(keys[m]);
            next[m] = head[h];
            head[h] = m;
        }
        for (int m = 0; m < M; m++) {
            s v = -coeff[0];
            for (int j = 0; j < 11; j++)
                v += (m >> j & 1) ? coeff[12 + j] : -coeff[12 + j];
            int key = (v % mod + mod) % mod;
            for (int l = head[slot(key)]; l != -1; l = next[l])
                if (keys[l] == key)
                    test((l << 1) | (m << 12));
        }
        if (all.size() < 23)
            return all.size() ? 1 : 0;
        word target{1};
        int pos = 1;
        for (int i = 1; i < N; i++)
            for (int j = 1; j <= i; j++, pos++) {
                int c = G[i][j] - G[0][i] - G[0][j] + N;
                assert(!(c % 4));
                if (c & 4)
                    target[pos / 64] |= 1ULL << (pos % 64);
            }
        return reduce(target, false) ? extra() : 2;
    }
};
int main() {
    int d, tot[8] = {}, hh = 0;
    long k;
    while (scanf(" S %ld %d", &k, &d) == 2) {
        Audit a{};
        a.k = k;
        assert(k >= 662671875 && k <= 711034613 && d >= 0 && d <= 2);
        int b[N];
        for (int i = 0; i < N; i++) {
            assert(scanf("%d", b + i) == 1);
            assert(b[i] > 0 && b[i] < (1 << 23) && (b[i] >> i & 1));
        }
        for (int i = 0; i < N; i++)
            for (int j = 0; j < N; j++) {
                assert((b[i] >> j & 1) == (b[j] >> i & 1));
                a.G[i][j] = (i == j ? N : ((b[i] >> j & 1) ? 3 : -1));
            }
        int changes[2];
        for (int z = 0; z < d; z++) {
            int m;
            assert(scanf("%d", &m) == 1);
            int i = m / N, j = m % N;
            assert(m >= 0 && i < N && i > j && (!z || m > changes[z - 1]));
            changes[z] = m;
            a.G[i][j] = a.G[j][i] = a.G[i][j] < 0 ? -5 : 7;
        }
        int f = a.run();
        tot[f]++;
        hh++;

        if (f == 7) {
            printf("LIVE %ld %zu", k, a.all.size());
            for (int j : b)
                printf(" %d", j);
            puts("");
            assert(k == 662671875 && !d && a.all.size() == 1382);
        }
    }
    assert(feof(stdin) && !ferror(stdin));
    printf("TOTAL %d", hh);
    for (int x : tot)
        printf(" %d", x);
    puts("");
}
```

### Python driver

```python
import gzip, hashlib, subprocess, tempfile
from pathlib import Path
archive=Path('squares_r2.txt.gz')
s=gzip.open(archive,'rb').read()
assert hashlib.sha256(s).hexdigest()=='98bbe6216d3b4f02f7c5f92b9c71704420e1ebefe2ee6fd247aadfdbbefc3723'
v=s.splitlines(keepends=True)
assert len(v)==432385
with tempfile.TemporaryDirectory() as w:
    runs=[]
    for i in range(8):
        f=Path(w)/str(i)
        f.write_bytes(b''.join(v[i::8]))
        with f.open('rb') as lines:
            runs.append(subprocess.Popen(['./checkref'], stdin=lines, stdout=subprocess.PIPE))
    totals=[]
    for run in runs:
        out,_=run.communicate()
        assert run.returncode==0
        for line in out.decode().splitlines():
            if line.startswith('LIVE '):print(line,flush=True)
            else:
                h,*t=line.split()
                assert h=='TOTAL' and len(t)==9
                totals.append(list(map(int,t)))
    assert len(totals)==8
    print([sum(t) for t in zip(*totals)])
```
