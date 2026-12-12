VERDICT: SOUND (NO ERRORS FOUND)

# Independent referee audit of the rank-five Rota proof

12 December 2026 · Track 189 · Phase 2

**Main theorem.** I found no false reduction, excess SAT constraint, invalid symmetry, circular step, or unchecked case. The proof covers arbitrary rank-five matroids. In particular it allows triangles, parallel classes, multiple occurrences of an element, repeated bases, and matroids without a field representation. I recommend accepting the mathematical argument as a computer-assisted proof, subject to normal independent editorial review.

**Supplementary claims.** I found no error in the fixed-prefix criterion, cyclic and linked placements, repeated-row lemma, all-fields argument, counting and reservoir results, or the distinction between abstract and projective extra elements. These claims have different quantifiers. In particular, the argument for the general square does not give a fully irrevocable online strategy.

**Limits of the verdict.** The proof correspondence below is a mathematical review. It has not been formalized in a proof assistant. No prior general rank-five theorem surfaced in the literature checked, but priority is unverified. I recommend adding the references and scope qualifications in Section 8 before publication. None is needed as a premise of the square proof.

I read all 799 lines of [R2_REPORT.md](R2_REPORT.md) (R), all 2,679 lines of [verify_r2.py](verify_r2.py) (V) and all 94 lines of [check_ordered.cpp](proofs_r2/check_ordered.cpp) (K). R, V, K followed by numbers below denote those exact source lines. I used the original manifest with SHA-256 `f4ca8289f7b62d5877a64776350a68f326e2140b80b6f59027c78976f5094a78`. The earlier phase is unnecessary.

## 1. Replay and independent proof reconstruction

I ran each command from the track directory. Times are elapsed wall seconds from `time.perf_counter_ns()` bracketing the subprocess, including startup, compilation where applicable, and exit. The system was Darwin arm64, Python 3.14.9 and Apple Clang 21.0.0. These timings describe this run, with other processes on the machine.

| Command | Exit | Seconds | Result |
| --- | ---: | ---: | --- |
| `shasum -a 256 -c proofs_r2/SHA256SUMS` | 0 | 0.967364667 | All 27 entries OK |
| `python3 -B verify_r2.py` | 0 | 137.462043208 | C++17 reader, all checks passed |
| `python3 -B verify_r2.py --python` | 0 | 232.035983625 | Python reader, all checks passed |

The checklist calls more than 19 files “main”. V2620–2641 and R404–422 correctly separate 19 essential proofs and five additional ones. I checked all 24.

| Group | Proofs | Derived clauses |
| --- | ---: | ---: |
| Nine residual cases | 9 | 410,443 |
| Rank three and both rank-four schedules | 3 | 79,898 |
| Three planes and two defects | 2 | 40,103 |
| Two isolated and three selected donor problems | 5 | 480,175 |
| Main theorem | 19 | 1,010,619 |
| Cyclic, linked, repeated, two girth specializations | 5 | 46,871 |
| Entire submission | 24 | 1,057,490 |

**Third check, independent of both propagation implementations.** I used the emitted Python clause tuples directly and read the proof files separately. Starting with the last hinted clause of each line, I traversed the other hints backward. Whenever a cited earlier clause contains $x$ and the working clause contains $-x$, replace both by the union of their remainders. This is binary resolution. An unused premise could be skipped and a final subset of the advertised clause would suffice by weakening. In fact **every pivot existed, and every resulting set was exactly the advertised clause**. Every proof ended at its only empty conclusion. No malformed input literals, duplicate literals in input or derived clauses, or tautologies were encountered. This separately verifies logical entailment even if both ordered-RUP readers were defective. It still uses the submitted formula generators, whose necessity is audited below.

| Scope | Input clauses | Hints | Binary resolutions | Skipped hints | Weakenings |
| --- | ---: | ---: | ---: | ---: | ---: |
| Main | 3,501,489 | 45,572,757 | 44,562,138 | 0 | 0 |
| Full | 4,439,764 | 46,794,042 | 45,736,552 | 0 | 0 |

The independent run exited 0 in 228.342 seconds measured inside the script. Its implementation and the adversarial tests are included in the appendix. The manifest authenticates consistency with the supplied list. It does not establish authorship.

## 2. Ordered RUP checker, transport, and corruption tests

### K1–94, including parsing and storage

| Lines | Referee check |
| --- | --- |
| 1–9 | The format is a restricted positive-hint ordered RUP format, with implicit monotonically increasing clause numbers. It has no deletions, RAT steps, or arbitrary new axioms. The includes introduce no proof logic. |
| 10–16 | The global epoch starts at zero. A failed check exits 1 even with compiler assertions disabled. |
| 17–28 | Static input object, zero positions, 65,536 unsigned bytes. A refill occurs only at exhaustion. A returned byte lies in 0 through 255, distinguishable from EOF. A short positive read is consumed before refilling. EOF in a required number or delimiter fails below. |
| 29–45 | An optional minus must be followed by a digit. Before each multiplication $x<10^8$. Even the intermediate $10x+c$ is at most 1,000,000,047 on the tested ASCII system, safe for 32-bit signed int. Final magnitude is at most 999,999,999. Only space or newline terminates a number. Leading zeros and signed zero do not create an illegal inference. Zero is a terminator, never a valid hint. |
| 46–52 | Variables lie in $[1,999999]$, base count in $[1,4999999]$. Clause zero is a dummy. Literal complement by XOR 1 is exact on the even/odd codes. |
| 53–61 | Every nonzero literal, including every base literal, is range checked before absolute value. No INT_MIN or negative subscript is possible. Exactly the header's number of zero-terminated base clauses enters the database. Base whitespace is token based. The trusted encoder supplies that header and these exact clauses. |
| 62–65 | Maximum code $2v+1$ fits a vector of length $2v+2$. Epochs 1 through 10,000,000 cannot wrap or equal the initial zero. At most 15 million database entries are addressable. The candidate must terminate in zero followed by space, requiring at least one hint. |
| 66–70 | Marks exactly the proposed literals false for this epoch. Repetition is idempotent. Opposite literals in a candidate are rejected, so the initial partial assignment is consistent. |
| 71–75 | Each hint is positive and strictly below the current vector length, excluding zero, future, self, negative, and missing references. The signed positivity test precedes conversion. Earlier clauses are permanent. No deleted ID can be reused. A hint after conflict fails. |
| 76–81 | Skip false literals, reject any true literal and reject two different unassigned literals. Multiple copies of the same unassigned literal still give one unit. A tautological premise can only be satisfied or have both complementary literals unassigned, so it cannot produce a spurious conflict. |
| 82–84 | No unassigned literal means every literal is false, including vacuously in an empty premise. Otherwise marking the complement of the sole unit false sets that unit true consistently. Every model extending the previous partial assignment must do this. |
| 85–90 | Conflict is mandatory on the last hint. Success additionally requires an actually empty candidate. The next byte must be EOF and the stream must have its EOF indicator set. A mere read error does not suffice. Only this branch prints the count and returns 0. |
| 91–94 | Append a nonempty lemma only after its proof. Stale epochs have no effect. Exhausting the step bound is a failure. Allocation or subprocess failure cannot furnish the required successful return and count. |

Inductively each previously accepted lemma follows from the original clauses. A model falsifying a proposed lemma would have to survive every indicated unit consequence and then falsify a premise. This is impossible. The empty lemma therefore certifies unsatisfiability. No completeness assumption about unit propagation is needed.

### V292–383, 2620–2679

V296–315 reads one named byte string, requires a complete zlib stream, no unused suffix and a terminal newline. There is no output size cap that would leave a partial unconsumed stream. Decoder errors propagate. The driver serializes the declared number of tuples, one printed integer per literal and a single zero per tuple, appends the proof verbatim and checks child status. I separately checked every tuple for nonzero in-range integers. Thus a proof cannot be reinterpreted as extra input clauses. The C++ process does not itself decompress anything.

V316–341 starts from the same tuples at index one. It verifies ranges before use, rejects complementary assumptions, checks unit or conflict in order, rejects further hints after conflict, deduplicates stored conclusions, and requires a final empty clause with no later record. Its tokenizer is more permissive about whitespace. Both readers accept the actual streams. V344–383 supplies positive and negative controls. V2620–2641 checks proof inventories after the main and full chains. V2644–2679 compiles the given source in a temporary directory or selects the Python route. The default run used the compiler. I separately forced the other route.

### Fault injection on a real certificate

I compiled K independently in a temporary directory. The unmodified `rank-three` proof returned 244 with exit 0. Its first record is `5 0 4214 8`, where input 4214 is $(7)$ and input 8 is $(-7\lor5)$. All the following invalid inputs exited 1 in the C++ checker.

| Mutation | Observed rejection |
| --- | --- |
| Flip first 5 to −5 | Step 1, satisfied hint |
| Change 5 to 6, or change hint 8 to 1 | Step 1, no unit conflict |
| Delete first derived record | Step 7, no unit conflict |
| Delete penultimate record | Step 243, invalid hint |
| Delete input 4214 and fix count, or leave stale count | Step 1, no unit conflict or unknown variable respectively |
| Remove empty conclusion | Step 244, missing number |
| Cut final two bytes or just the final newline | Step 244, invalid delimiter |
| Append junk or an extra hint after conflict | Step 244, trailing data or extra hint |
| Tautological candidate, forward reference, negative ID, deletion token, 2147483648, nonunit premise, variable 353 | Step 1, rejected in each case |
| Tiny satisfiable controls with tautological or duplicated nonunit premise | Step 1, nonunit hint |

Six additional damaged streams were rejected by the Python framing layer, covering two cuts, appended garbage, a concatenated stream, a bit flip and recompression without the final newline.

**One deliberately valid mutation passed.** Prefixing the first candidate with another 5 gives `5 5 0 4214 8` and still returns 244. The clause denotes the same disjunction. Requiring rejection of *every byte alteration* would confuse logical checking with file integrity. SHA-256 detects that edit. No tested invalid inference was accepted.

## 3. From arbitrary matroids to the nine residual formulas

### Occurrences, contraction, partition, and shared gates

R11, 24–43. For the map $\pi$ from occurrences to original elements set $\rho(A)=r(\pi A)$. The image of a union is the union of the images, and $\pi(A\cap B)\subseteq\pi A\cap\pi B$. Monotonicity then supplies the correct direction in submodularity. The size bound follows from $|\pi A|\le |A|$. Identical and originally parallel elements behave alike. A row is independent, so each parallel class occurs at most once in that row. There is no limit of two **across** rows before the common-point branch is resolved. Multiplicities two, three, four and five require no change. Unused ambient loops can be discarded.

Contraction computes $\rho(S+X)-\rho(S)$, even if an occurrence in $X$ has its underlying element in $\pi S$. It then contributes zero. The resulting single-element gains are bounded by those before contraction by diminishing returns. This also covers pulling a quotient back to fresh occurrence labels. Both remaining bases span each contracted rank-two quotient. Two different circuits in a set of nullity one would have an independent intersection and give a union of nullity at least two by submodularity. Nullity cannot decrease. Hence the deletion indicators used throughout correctly describe the unique circuit, including a parallel pair.

R30–32. A tight proper set in matroid partition is spanned by each assigned part because their cardinalities sum to the sum of ranks. Contracting that set makes the remaining inequalities follow by subtraction. In the slack case contraction in one matroid loses at most one on a nonempty remaining set, which is proper in the old ground set. This includes the singleton base case. For pivot labelling use distinct occurrence copies for overlapping bases. The exchange neighbors span each element by its fundamental circuit, so Hall works independently for every additional basis. No simultaneous exchange property is being used.

V13–84, 1051–1056. Positive one is a unit. Dropping clauses containing it, false constants, duplicate literals and tautologies implements the intended Boolean simplifications. An OR output is forced by each input and implies the disjunction. Signed-input negation implements AND exactly. Reused gates have the same sorted literal set. The lex clause forbids the first $(1,0)$ and the updated flag survives precisely equality while active. Once false it stays false. Descending counter updates use the preceding prefix, so positions, including repeated equal inputs, count with multiplicity. V2107–2124 checks the small truth tables independently.

V86–117. Each rank lower bound is an independent intersection size, the upper bound is cardinality capped at the ambient rank. Nested thresholds, monotonicity and growth at most one have the correct signs. A size greater than $k$ permits deletion outside an independent $k$-subset. For **distinct** $x,y$ the left ranks in the square sum to at least $2k-1$, whereas two false consequences give at most $2k-2$. The extra square at the forced lower bound has its first premise already true. Omitting other squares can only weaken the formula. V112 and V114 use distinct bits as required.

### The two-row lemma and normalization

R51–77, 95. Duplicate a single row in every quotient, with copies parallel or loops there. A set of copies with support $S$ has size at most $2|S|=2r(S)$. Capacity and partition give exactly two independent entries per slot. Copies of one element must occupy different slots. Thus every label is an edge of a loopless degree-two multigraph on five vertices. Only a five-cycle or a triangle and a double edge can occur. Orientation labels the two incident entries at slot $i$ by $i,p(i)$, even for the double edge. Repeat independently for the second row.

V448–481. The graph of the label $i$ in the actual masks uses slots $i,p^{-1}(i)$, while the enumeration lists edges $i,p(i)$. These are identical **undirected multisets** after reindexing. A common vertex permutation and optional row interchange lift to independent edge bijections, including both permutations within a double edge. I recomputed orbits on the full product and checked pairwise disjointness and coverage. I also rebuilt each transfer with Python sets and each incidence action by trying all row-label permutations, comparing the actual sets of lex images and the multisets of generated clauses.

| Case | Ordered graph pairs | Ordered derangement pairs | Mixed images | Improving transfers | Derived |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 127 | 120 | 480 | 4 | 68 | 48,221 |
| 133 | 12 | 48 | 20 | 160 | 28,945 |
| 134 | 60 | 240 | 4 | 88 | 85,249 |
| 137 | 60 | 240 | 4 | 40 | 77,086 |
| 140 | 120 | 480 | 4 | 8 | 66,804 |
| 164 | 12 | 48 | 20 | 0 | 42,327 |
| 227 | 10 | 40 | 96 | 144 | 21,114 |
| 231 | 30 | 120 | 32 | 64 | 17,981 |
| 261 | 60 | 240 | 16 | 0 | 22,716 |
| Total | 484 | 1,936 | 200 | 572 | 410,443 |

V484–513. The intersection is the sum of minimum multiplicities. At each destination the incoming label was absent before the move. Removing one present label and adding that new one retains size two. Every sent occurrence arrives once, so every label still appears twice, in distinct slots. Even simultaneous moves of both occurrences cannot create a loop. A valid transfer of strictly lower overlap contradicts the initial minimization. Therefore some changed pair must be dependent. Transfers skipped by V499–503 add no constraints, even if a skipped simultaneous transfer could have been valid.

V516–557. Bijections are between transformed incidence classes. V541–555 checks both bijectivity and each slot incidence. Take a lexicographic minimum after fixing minimum overlap and the representative. Pulling back the matroid and all quotient tables along one of these bijections realizes its image string. Existence of completion is invariant. The order-dependent states are freshly computed. There is no claim that an arbitrary matroid has any automorphism.

V560–575. The indicated designated singletons and pairs are nonloops and independent respectively. Any third nonloop augments by at least one member of an independent pair. V577–590 uses two local masks and shifts only the second into the upper five bits on lookup. Actual reachability satisfies the forward transitions, and the sole terminal state may be set false exactly under the no-completion hypothesis.

V592–621. Nonloop and independent-pair disjunctions give precisely the two rank thresholds. A threshold rising from $T$ to $T+x$ forces the original rank to rise. Thus genuine independence supplies the one-way implication. Pure sets are independent. For a mixed independent set, deleting the constant truths from the target $2|S|$ leaves a demand of $k$ among $m$ positions. Every subset of $m-k+1$ must contain a true position, also when the same literal appears in more than one position. No empty predecessor is looked up for a mixed singleton. Sizes through five suffice. V624–646 checks each individual inventory.

For the converse at R95, extend a basis of any $X$ and take that resulting basis twice. All $2r(X)$ marked copies need slots, each with capacity at most $q_i(X)$. Sufficiency follows by restricting to the chosen future occurrences. This is an equivalence for **every** future pair in a fixed ambient matroid. Necessity for a single prescribed pair is not asserted.

## 4. The global square proof

### Shared flats of ranks two and three

R97–113, V934–958. A saturated row supplies bases in the restriction and contraction. The rank-three masks 7, 56, 448 mark three independent triples. Six pivot replacements come from two separate matchings. Fixing the first row exhausts the other $6^2$ placements, giving `rank-three`. In rank two the six entries are nonloops, and any dependence between two is equality of parallel classes. Six names cover every possibility. The eight orientations assign one entry to each incident edge of each of the three colors. One pair for each edge leaves precisely the right three missing colors for the separated third rank-three triple.

For a test $X$, adding the column's outside entries after its inside set can only gain at least as much as adding them after the whole flat $H$ and $X$. The three rank-two bases contribute three copies of that part's induced rank. In the other part two bases and the three singletons contribute at least three copies, since the rank of the singletons' union is bounded by the sum. The two induced ranks add to $5-r(X)$. At $X=\varnothing$ all five triples must be independent. For general $X$, rearranging gives (C). The argument is unchanged in a rank-preserving extension. No modular intersection identity has been used.

### Shared flats of ranks one and four

R115–146. Solve rank one first. A shared point or line in the contraction would lift, by adjoining the original point, to a shared line or plane. For rank four a flat of the restriction to a flat is a flat of the original matroid. A shared point or line there is already solved. There is no circular exclusion.

V961–1019. The 12 labels are the three independent masks 15, 240, 3840. In `schedule-existence` the pivots are one-way replacements. The multiplier 273 copies the indicated bits into all three groups. Matching singletons must have rank at least two and matching pairs together at least three. In `schedule-choice` all such choices are tested. Here the pivots are **absent**. A previously obtained admissible orientation gives masks 273 and 546 and residual endpoint choices $(0,0,0)$ by independent ordering within rows. These normalizations need not coexist.

The test $t_0<u_0$ and distinct labels in the other two rows leave $64\cdot27/2=864$ unordered disjoint triple pairs. The eight ways of placing the six remaining labels use each exactly once. The gate at V992 requires two independent triples whose union has rank four and every two pairs together of rank four. In particular any two of those six labels are independent. V1002 excludes exactly $a\in H_U\setminus H_W,\ b\notin H_U$ under that gate. V1004 excludes the entire pair in both closures. V1006 forbids all eight gates holding for the given triples. These are precisely the two schedule outcomes negated. The first trace establishes that normalization is available for the second.

For the projected rank $r'$ of rank $4-u$, the loss on a subset is between zero and $u$ since the difference in ranks is nondecreasing. With $a_B=u+r'(B)-|B|$, pairwise spanning gives pair sums at least $u$ and the triple sum at least $u-2$. The thresholds for success are $\sum a_B\ge 2u$. At $u=0,4$ the result is immediate. At one the three pair terms sum to at least two. At three they sum to at least five and the triples add at least one. At two, a zero pair forces two twos. Otherwise failure forces three ones and two zero triple terms. Thus every block has projected rank one. The pair directions are mutually distinct and so are the two triple directions. V1020–1031 enumerates the same bounds.

**Nonmodularity check.** Write $R_*=H_1\cap H_2$ in $N$. With a contraction internal to $N$, failure contracts a rank-two flat in both distinct rank-three flats, hence exactly $R_*$. When $N=M|H$ and $X$ leaves $H$, failure gives $r(X)=3$. The flats $D_i=\operatorname{cl}_M(X+T_i)$ have rank four and are distinct since together they span rank five. Their intersection contains $\operatorname{cl}X$ and has rank at most three, so equals it. Each $D_i\cap H$ contains $H_i$ and has rank at most three, so equals $H_i$. Thus the loops on $H$ are exactly $R_*$, regardless of its rank, and the preimage of the direction of $T_i$ together with the loops is exactly $H_i$. This proves both obstructions in the first schedule outcome. It also explains why assuming the rank of $R_*$ is always two would be dangerous.

In the all-eight case, a fixed bad projection uses exactly three nonloop directions among the six paired entries. A repeated direction forces its pair. The maxima for zero through three loops are 1, 1, 2, 4. With three loops the row counts are either 1,1,1 (two derangements) or 2,1,0 (two independent binary choices). More loops cannot work. V1032–1048 checks these maxima. If $r_N(R_*)=2$, an outside witness and a basis of $R_*$ span $\operatorname{cl}X$. Adding that outside witness increases the rank of every subset of $H$ already joined to $R_*$ by one. The projection is therefore just contraction by $R_*$ on $H$, including the internal case. At most four orientations fail.

If $r_N(R_*)<2$, there is at most one loop among the six by pairwise independence. Each blocking flat kills at most one orientation. A shared outside witness $w$ would determine both $D_i=\operatorname{cl}(T_i+w)$ and hence their intersection. Distinct blocking flats thus use disjoint outside witnesses. A rank-three test with inside part of rank at most one uses at least two outside occurrences. There are ten residual occurrences, hence at most five such flats. This is a union bound over **all** test sets, with the two future bases fixed. It leaves a single orientation working simultaneously for every test. V2146–2214 gives a further interval check using lower bounds on actual intersection ranks, valid even with overlapping blocks.

### Initial placement without a shared saturated flat

R148–165. A rank-$s$ flat contains at most $2s+3(s-1)=5s-3$ occurrences for $1\le s\le4$. The same bounds hold for subsets of the rows. The first greedy rainbow basis always exists. If the second greedy four-set traps the last row's four remaining independent entries, those span its hyperplane. Some earlier row has an outside entry, since otherwise all five saturate it. Substituting it leaves an independent four-set spanning a different hyperplane, from which the last row can escape.

In the remaining triples each plane occurs at most twice. If all are distinct, any row's three pair lines can exclude at most three other rows in total. With repeated planes, choose from the second repeated plane when present. A shared line between distinct planes must be their full intersection, since that has rank at most two. The chosen row cannot share that line with both members of the first repeated plane. This gives the required $D,E$ and three other rows with distinct planes.

V1268–1281, `three-planes`. Rank-four truncation preserves all tests used. The pair-of-groups and one- or two-per-group bounds are forced by the preceding exclusions. The 36 negative placement clauses range over both permutations after fixing the first row. R164 then uses Hall correctly. Each new column has an outside neighbor because $D,E$ have distinct planes. The intersection for two columns holds at most four of six labels. If all three had together at most two outside neighbors, four labels, two in each row, would lie on a common line. The final arbitrary distribution of unused entries preserves already attained rank.

### Fifteen-label axioms and eliminating two defects

R166–209, V1121–1189, 1284–1331. Masks $31,992,31744$ are the columns. Each color mask contains one bit in each. Fixing row zero amounts to permuting the **output columns**, which are interchangeable. The $6^4$ partitions are exhaustive, including those in which the old deficient column becomes good. V1334–1343 also checks coverage of labels, disjointness and color counts.

V1136–1167 sets just the indicated hereditary constants. In the augmentation clause the larger independent set is $A+x+y$ and the smaller is $A+z$. The only available witnesses are $x,y$. The complement mask excludes all already present labels. Rank $t$ on the union of three selected independent $t$-sets would saturate their common closure in all three rows. Thus some $(t+1)$-subset must be independent. This excludes three parallel occurrences, while allowing two. No representation is assumed.

In `two-defects` the two dependent five-sets have rank four. Masks 30 and 29 are justified by placing two circuit members first. Sort the two columns by circuit size and the rows by the four indicated bits. Each outside test is independent of which circuit element is omitted. V1315–1319 implements a descending comparison of adjacent rows, maintaining equality by the converse implication after imposing the forward one. At least two deletion bits of $Z$ hold, and comparisons at 3, 4, 5 suffice since both circuits have size at least two.

If closures coincide for all defects, at least eight outsiders occur in at most three bases. One base has at least three. Any plane containing four $Y$ entries lies in that closure. Otherwise choose distinct closures. A common plane with four entries of both has rank three, since each four-set has rank at least three. It equals the whole intersection and is unique if present. At most four labels of the other columns remain there, so a basis with at most two exists. V1299 detects the equal case. V1308–1314 uses $Y-y_0-y_i$ as a plane basis only when $i$ is off circuit, exactly when the guard is needed. V1293–1296 excludes two bases and any independent deletion in the third, in every order. Thus each move increases the number of bases by at least one, in at most two steps reaching four or five.

### Single defect, donor selection, and strict termination

R181–287, V1170–1265, 1334–1401. Under no shared saturation there are at least eight outsiders of $H$, at least one per row, with at most two rows having exactly one. Every donor has an outsider. At $d=2$ swap an outsider in one circuit row for its entry of $Y$. The new $Y$ is a basis. A remaining donor circuit has to contain the incoming element. Its only possible parallel mate is in the new basis, by the two-label point bound. Thus its size is at least three.

V1170–1189 declares the two donors, row triples and all circuit deletions independent, and $T,Y$ dependent. These fix the circuit exactly. Every all-basis redistribution is forbidden. When two outputs are bases, at $d=4$ the five independent deletions already ensure rank at least four. At $d=3$ an independent four-subset is separately required before testing all triples independent. Dropping that guard would incorrectly treat a rank-three five-set with no triangle as improved. At $d=5$ only a solution can improve.

- **Isolation.** V1193–1204 places the sole outsider at row $d$, possible by ordering the noncircuit rows. The mask $(1\ll d)-2$ spans $K$ and 30 spans $H$. Seven outsiders remain across three other donors, so one has at least three. Sorting its bits within the circuit rows preserves all these conditions. The two isolated refutations forbid only *immediate* improvement. They have no dependency on the later same-size step.
- **Exposing isolation.** V1207–1227 guards by two bases, a dependent proposed $T'$ and independent deletion of every member of $T'$. This implies rank four and circuit exactly $T'$, since a smaller circuit would survive a deletion. Its first member may be omitted in both closure tests. Failure of the resulting clause says all five donor entries avoid $K'$ and none outside the specified noncircuit row escapes $H'$. The donor is a basis, so that row supplies exactly one outsider. Both possible donors are tested. Skipping a guard already containing true drops only a tautology. This result can invoke the isolated lemma with a newly chosen donor from anywhere in the square.
- **Line condition.** For $d\ge4$, $y_j,b_j$ span a line. Two further $Y$ labels on it contradict independence of every $Y$ triple. For the one possible $i$ the independent input row containing $y_i$ has at most one further entry on the line. Thus each eligible $j$ excludes at most one of three donors. Eligibility requires $b_j$ in $H$, or in $K$ if both indices are circuit rows.
- **Size five.** A maximum $h_B\ge3$ leaves at most two eligible $j$. Otherwise all four outside counts equal two. Eight incidences on five rows with at most two singleton degrees force degrees $2,2,2,1,1$. For any edge the other edges can meet its endpoints at most twice altogether, so a disjoint edge exists, even with multiple edges. V1247–1256 implements the disjoint alternative only at the low maximum.
- **Size four.** At least twelve donor entries avoid the rank-three $K$ since it already contains four entries of $Y$. A maximum $h_B\ge3$ automatically meets the $K$ requirement. At maximum two all $h_B$ tie and averaging supplies the choice. Use the line test on the four circuit rows at maximum two and on all rows above that. V1243–1256 has exactly these guards.
- **Size three.** The two intermediate planes meet in the actual circuit line since their union spans $H$. For inside counts, $j+t\le h+m$ counts a union. The four totals are bounded by $(4,8,8,12)$. If one donor has at most two in $H$, its other three bounds with any partner are automatic except for $m$. The total of four there supplies a partner. Otherwise all have three in $H$. A minimum $m$ is zero or all values are one. Each intermediate plane then excludes at most one partner, leaving one. V1237–1240 uses masks 6, 14, 22, 30 and outside bounds 8, 5, 5, 4. V1360–1378 confirms all 257,494 allowed profiles of four donors.

V1232–1236 imposes $h_B\ge2$ and $h_C\le h_B$ by the remaining three thresholds. The lex word in V1258–1264 uses the same permutation on both indices. The test on the first $d$ images selects precisely $S_d\times S_{5-d}$. At $d=3$ the intermediate planes can swap because their bounds agree. None of these comparisons requires that the matroid itself be symmetric.

**Termination per move.** Use integer scores 0 and 1 for two and three bases. With four bases use 2 for $d=2$, 3 and 4 for $d=3$ before and after explicitly committing to an isolated donor, 5 and 6 for the corresponding $d=4$ states, and 7 for $d=5$. A solution has score 8. This scores the algorithmic state including its commitment. The only equal-size move changes from uncommitted to committed. The committed step cannot select another equal-size exposure. Even an identity redistribution exposing an already isolated donor increases the score. All moves strictly increase the score, with at most six from a near solution and at most eight after initialization.

V1406–1570 realizes this logic. Maximizing joint rank chooses distinct closures when possible. The plane condition is symmetric in the selected columns even if they are interchanged for the proof. A rank sum at least 14 among three sets of size five ensures two bases and rank at least four on the third. V1560 stores the output donor's **global** index via `picks`. V1544 disables a second equal-size step. V1425–1432 and V1566–1570 check ranks, multisets and bounds. V1834–1900 finds a shared-flat anchor among the first three rows, restores original row order and otherwise invokes this procedure. The capacity search on independent residual subsets suffices by monotonicity on extending from a basis. Its five-bit lanes range from 6 to 26 inclusive after the guard and subtraction, so no carry or borrow is hidden.

**Girth specialization.** R289–291, V1059–1118. These two extra formulas require girth at least four on the **occurrence restriction**. This assumption cannot be inferred merely from girth of a simplification. All sets of size through three can then be constants. The larger-set rules are the same augmentation and heredity. At four, reordering the same five deletions five times changes multiplicity only. Sorting both arrays of outsider bits simultaneously is valid because $K\subseteq H$ and the possible pairs are $(1,1),(0,1),(0,0)$. At five all rows are circuit rows, so two outsiders can be put first. Neither of these two proofs is used to infer the general case.

## 5. Supplementary finite and combinatorial arguments

**Cyclic pairing.** R440–497, V120–172 and V386–391. The row pivots are legitimate. The $120$ matchings and 12 cycle orders after rotation and reversal test exactly the desired neighboring ranks. In a counterexample set exactly the cyclic flags, choosing a witnessing line $L$ for each. Modulo $L$ each pair has rank one, since a pair spanning $L$ would violate the neighbor requirement. Two pairs cannot give the same direction. They lie in a consecutive triple, and a third pair can increase rank by at most one over $L$. Hence every direct join of two pairs contains $L$. A label lying in another pair's span is a quotient loop, establishing V146–152.

For a transposition, the three unchanged direct joins in V155–171 meet in rank at most two. The first intersection contains the middle pair and the last hyperplane does not contain that pair, forcing a strict drop. Both actual witnessing lines are contained there and must coincide. Any surviving nonloops from opposite rows in the switched positions would be paired once and separated once, an impossibility in the same quotient. Thus one same-row two-set spans $L$, giving the tested disjunction. V159 selects only earlier transposes, already allocated. No pair of abstract lines is assumed to meet. The capacity counts for $s=1,2,3,4$ have respective lower bounds 3, 6, 9, 12. In the delicate $s=3$ case with two ones, the middle of the shorter arc contributes three because a consecutive triple spans. At rank two an offending line would give all gains at most one.

**Linked third row.** R499–532, V175–289. The weight-two labels are disjoint occurrence blocks. Their combined rank is monotone and submodular. A pair of blocks lies in a consecutive triple, so has rank at least three. Three blocks contain neighbors, four contain a consecutive triple. V187–196 encodes these bounds. Marginal bounds are one and two. The shifted squares at V207–213 all follow because simultaneous failure makes the upper sum one less than the lower sum. Ordered one-bit masks mean $x>31$ there implies both are blocks. V214–217 uses the assumed rank-two test on pairs of $C$ and the identity matching. Both sides of the matching graph have minimum degree three, which implies Hall on five vertices.

V230–239 tests independent triples, all distinct planes and a spanning cycle. A common nonloop escapes some $C-c_m$, forcing all five rank-five tests for that $m$. In V241–251 a labelled element common to two spanning triple closures is parallel to the witness and must be in all the others. After swapping two entries the three unchanged triples include a spanning pair, even if the cycles differ. Thus the witnesses are parallel. When a changed position and its replacement span four, their intersection is exactly the original pair closure. This proves both inequalities in V262–269 by submodularity, including the case where both positions change span. V271–280 minimizes only under simultaneous dihedral permutations, preserving the original cycle and the identity matching.

**Exceptional column.** R534–564, V394–445. Submodularity gives $q_i+q_j\ge s+r(F_i+F_j)-6$. The absence of a common nonloop and the five-cycle leave the three shortage profiles printed at R548–550. Each is short by one. Two independent failing points would share at least three of the five closures, hence a neighboring pair with intersection rank at most one. A position with zero gain on that single failing class can be chosen in at least four ways. In $\min(2,r,1+q_k)$ the untruncated increment switches from the original rank to the quotient when $r-q_k$ becomes positive. This difference is nondecreasing. Diminishing returns across the switch follow from the quotient inequality. Truncation preserves them. All shortages are filled. An accepted exceptional pair has original quotient rank at least one, so deleting one of the last two entries suffices if necessary.

**Repeated row.** R566–592, V882–931, 2217–2265. The coordinate cycle and pivots ensure nonconsecutive triples span and neighbors jointly have rank at least four. In a rank-three failure the projected coordinate directions have two separated nonloop runs. Five places allow only a singleton opposite a singleton or a run of two. Some singleton has a nonloop among its two predecessors. The other coordinates and the contracted set span its coordinate hyperplane. Its pivot then forces the forbidden extra gain. The enumeration finds 200 named patterns.

In the point case the rank-five unions exclude $x$ from the indicated pair closures. Replacing $c_{i+2}$ by $x$ modulo that pair transfers pivot nonmembership, first at 2, 3, 0, then at 4. The neighboring closures share two independent points, yielding the upper bounds. In the line case the intersection is actually the alleged line and contains $d_1$. Its other generator replaces both $c_2$ and $c_3$. The spanning union with $P_3$ puts $c_0$ in $\operatorname{cl}(L+P_3)$, forcing $x$ outside $H_0$. Then $L+P_2$ has rank four and contains $c_4$ in closure. Its pivot puts $x$ outside $H_4$ and $c_4$ outside $H_0$. This gives exactly the two upper bounds and five nonmemberships. V2239–2265 checks all fourteen separate consequences by propagation with an extra genuine nonloop. V887–906 uses all 24 directed cyclic orders, all rotations of each, and a conjunction for precisely these seven tests. Parallel copies do not change any closure calculation.

**Counting and reservoir.** R346–383, V2009–2090. A dependent triple spoils all 61 intersecting triples. Under the 76-good assumption all triples are independent, and double counting at most 49 bad triples, each used 576 times, leaves at least 288 layouts with at least four good triples. Any two triples jointly span. The elementary pair-sum bounds permit only the stated rank-one and rank-three test failures. For a point blocker, if a good triple intersects another through the point, independence of their union puts the point in the closure of their common part. One of three disjoint good triples avoids this common part of size at most two, contradicting independence. This forces at most four layouts per point and at most one in the all-good case. For a rank-three blocker the five distinct directions each occupy a triple with possible loops. Four good triples give $3l\le4$ by summing $l-l_i\le1$. With at most one loop the partition is forced. The numerical lower bounds follow by union bounds.

For the paving construction, two distinct order-five subgroups intersect trivially, and their nonidentity elements act freely. Two future labels, or a future label and a fixed rainbow triple, determine a layout. Distinct six-blocks thus meet in at most three. Every four-set extends, and any basis exchange obstruction would put the entire second basis into the unique forbidden block through the surviving four-set. This establishes the rank function without assuming paving by fiat. A fixed initial triple occurs in 576 layouts needing disjoint private triples in this construction. The count 1,728 is specific to that design. The two repeated future bases over a selected private triple use six marked occurrences in five slots of capacity one. This defeats the precommitted placement only.

## 6. All fields and projective sharpness

**From determinants to capacity.** R594–618. A nonzero dual test requires five independent triples. Each of the two indicated pairs of spans intersects in a represented point because the four dual covectors are independent. Independence of those points modulo the central triple is precisely the last determinant. In any subsequent matroid extension the two closures of the sets enlarged by $X$ still contain $X$ and their witness. Their joint rank is five. Hence their two quotient ranks sum to at least $r(X+x)-1$. The central gain pays one for each of $x,y$ in $\operatorname{cl}X$, including both together since they are independent modulo that triple. Summation gives (C). This is the only use of represented intersections in that implication.

**Transfer.** R620–653, V649–752. The alternating sum depends on the arriving basis through its determinant, by multilinearity and alternation even in characteristic two. Increasing coordinate wedges span the exterior square. A coordinate occurring $m$ times on input occurs $4-m$ times on the surviving output. Both products of determinants therefore vanish off the balanced tuples. V703–740 computes the star sign by the ordered complementary pair, all 15 tests, the selected six entries, straightening and transfer on all 2,040 surviving tuples. The given matrix squares to $20I$. This is an integral coefficient check and works over extension fields as well.

At characteristic two the four permutations in V718 and V738–748 hold the leftover coordinate fixed and independently order both incident pairs. On the rectangle side a surviving coordinate minor must supply exactly the two missing subscripts, so the same balance pruning applies. Coordinate permutations cover every disjoint rectangle. For each pair of rows the differences are constant away from those two indices. An index outside any triple makes these differences additive. Thus the off-diagonal entries are row plus column terms, summing to zero because each occurs four times. This contradicts the nonzero input test without dividing by two.

**Choosing row two.** R654–680, V755–807. The complementary-minor identity follows by block determinant and inverse over a rational function field, then clearing denominators. Each surviving monomial uses every row and column once. The sign and positive/negative indices in V759–795 agree with expansion of the two determinants for all 216,000 choices. Connectivity of the 100-node graph forces a constant array if every pairing fails. The row sum rules out characteristic two. Outside two and five its constant value gives $t_{iu}=1/5$ by the pair sums. The ratios for a fixed pair of rows are nonzero and distinct, since equal ratios give a zero minor. Four distinct ratios relative to a fixed fifth one cannot satisfy the same nonzero quadratic.

**Characteristic five.** R681–720, V810–879. Each row of the formal system uses a column of the horizontally concatenated $R,T$ with the matching difference subtracted for the first 15 columns. Sparse elimination normalizes the least nonzero pivot and eliminates only with earlier normalized rows. Ranks 92 and 8 and annihilation of all 25 generators give the entire kernel over every characteristic-five extension. The row and column sums yield the two sums $-1$ and the pair identity gives $t_{iu}=2-\alpha_i-\beta_u$.

I rederived the singular cases. Three equal row parameters and a zero $t_u$ force two zeros in one factor by pigeonhole, then four other values 4. For two nonzero columns either the minor product vanishes, or the three ratios are distinct with relative roots $z,z^{-1}$ and $z^2$ again one of those two. This forces $z^3=1$ and inverse sum $-1$. Neither branch permits two 4s. Fixing one entry leaves at most two choices for each other. A repeated 2 forces all values 1 or 2 and the sum permits only one 2. A different repeated value solves $3a^2+2a-4=0$, irreducible over the prime field. The other values are $a$ or $4-a$ and the coefficient of $a$ in their sum can vanish only for zero or five copies. Either gives sum zero. Transposition treats the column parameters.

For the pair-mean matrix the product of the two antisymmetric minor arrays expands as four outer products. In the determinant update, $\sum r_u=-1$ and $1/4=-1$ in characteristic five, giving $(-2)^5(G_0-G_0')$. Its five distinct roots, if attained, sum to one. Five distinct parameters yield five means summing to $-1$. Four distinct parameters after translation require two collisions, one zero sum and one sum equal to the remaining nonzero member, giving $a,-a,2a$ up to order and means summing to zero. With multiplicities 2,2,1 the only collisions are $b=2a$ or $b=-a$. The sum condition gives $a=1$ in the first case, $a=-1$ in the second, equivalent after translation. The four shifted means cannot fit the two prime-field roots or coexist with them as four additional roots. This exhausts the cases. No characteristic-five step assumes the field itself has only five elements.

**Quantifiers and sharpness.** R722–799, V2484–2617. The realization of a quotient $p$ by $s$ new elements switches old marginal gains from $r$ to $p$ and new gains from one to zero at $r(A)-p(A)+|J|=s$. This is a monotone switch, and gives both boundary ranks. Contracting the new set realizes $p$. Conversely all test contractions are such quotients since the known labels span. The criterion (Q) is therefore exact. The flat test for a rank-two quotient requires both the loop set and each loop-plus-class union to be actual flats.

With no extra element in the uniform example the five classes violate (Q). For the abstract extension an old-element square could fail only if two additions separately completed different marked sets in a union of size at most five, impossible since the minimum marked union has size six. The other squares follow from decreasing marginal gain of the added element. For either failing profile a pair among the first three blocks is tight, forcing the added element to be a quotient loop. At rank four the quotient on old sets is contraction by that element, giving the last two blocks rank three. At rank two the specified two members of the first block are loops, contradicting spanning with the third block. These arguments agree with the 16- and 18-element rank-table checks.

With one extra represented point on zero or one triple span the described classes are flats by uniformity. On two spans it is their unique intersection and is parallel to no original point. Condition (P) excludes any third span and makes each remaining triple plus that point closed. Both rank-two quotients violate (Q). The signed Vandermonde minors, two annihilator evaluations and determinant tests cover 4,000 disjoint pairs, 1,296,000 fourth-label tests and 216,000 two-point patterns. For the infinite-field assertion one must not reduce the rational example modulo arbitrary primes. With independent indeterminates the fourth vector lies outside at least one of the first two spans, so is independent of their intersection point even when it is a member of one triple. The remaining three fresh vectors extend these to a basis. For two intersection points, (P) gives independence and the remaining central triple is fresh. This proves each polynomial nonzero over each characteristic separately. A finite product then specializes nontrivially over any infinite field.

## 7. Additional adversarial checks using actual matroids

Unsatisfiable formulas deliberately forbid successful arrangements. Demanding that a genuine *successful* instance satisfy the entire formula would be an invalid test. I tested universal constraints separately and, when assigning a full formula, counted the exact failures expected from the forbidden outcomes.

- **New deterministic fuzz run.** With seed 18920261212, I used independently defined rank oracles for a Vámos restriction extended to rank five, non-Pappus and non-Desargues planes extended to rank five, the cycle matroid of $K_6$, binary vector rank, uniform rank, and five parallel classes of size five. The sparse paving cores use distinct forbidden rank-sized sets intersecting in at most rank minus two. I took direct sums with free elements and truncated. Each family supplied ten inputs, including two through five identical rows. All 70 constructed squares preserved every row multiset and had five bases.
- **Actual clauses.** Three sizes of the submitted rank tables gave 8,804,600 clause evaluations. The submitted local axioms on row triples gave 30,067,520 more. All general matroid clauses passed. Exactly 19 local samples met the no-shared-flat hypothesis. Precisely the other 51 failed at least one positive shared-flat clause, as predicted independently by ranks. Applying those clauses before the split would have been unsound.
- **Residual contractions.** For 24 random systems of five contractions with disjoint doubled incidence graphs and two forced coordinate projections of repeated bases, I checked capacity on all 1,024 subsets and the quotient marginal inequalities, including projected loops. I chose the least incidence image and computed reachable states via permutations. In all 26 tests the multiset of falsified clauses was exactly the successful terminal transitions. This tests three residual representatives with real assignments. All nine representatives were separately checked for orbit coverage, transfer clauses and symmetry images.
- **Schedules.** Eight independent binary trials per generator gave 46 rank-three placements, 98 distinct-plane placements, 4,042 admissible schedules and 7,522 forbidden outcomes in the schedule-choice test, including 13 all-eight outcomes. Direct enumeration and clause violation counts agreed in each trial. Fifteen further binary placements passed all 11,851 weighted-table clauses apiece.
- **Local repairs.** I separately generated three tests for each of the eight formula types covering two defects, the three selected sizes, the two isolated sizes and both girth cases. I used binary matroids with circuits and possible parallel occurrences, and truncated circuit examples for girth. Actual row permutations predicted 74,836 violated clauses, including 30 equal-size isolation exposures. The counts agreed separately on all 24 inputs.
- **Submitted controls.** R293–344 and V1573–2006, 2093–2481 reconstruct the listed obstructions from bases, check all rank squares, and retain the three genuine failures of unrestricted local repair. Both reader runs also passed the ten positive controls, 1,152,000 prefix layouts, 600 deliberately unfavorable starts, the four isolated saturation ranks and the two five-copy tests. I checked the rank reconstruction, set versus occurrence bookkeeping, and arithmetic of these counts. These controls are corroboration. The universal implication rests on Sections 3–4 and the refutations.

I found no counterexample in these tests. The sample counts alone would not prove the theorem.

## 8. Literature and publication recommendations as of 12 December 2026

This is a check of attribution and scope. I did not independently verify every external author's proof. R426–434 correctly avoids a definitive priority claim. Preserve that qualification.

1. **Origin and algebra.** Add [Huang and Rota, Discrete Mathematics 128 (1994), 225–236](https://doi.org/10.1016/0012-365X(94)90114-7) and [Onn, American Mathematical Monthly 104 (1997)](https://doi.org/10.1080/00029890.1997.11990616). They give the historical conjecture and the Latin-square and determinantal background. The familiar even-order parity approach does not itself settle the present odd rank.
2. **Rank four and SAT.** Add [Michael Sze-Yu Cheung, 2012 manuscript](https://educ.jmu.edu/~duceyje/undergrad/2012/mike.pdf). Describe it as an unpublished computational announcement. [Kirchweger, Scheucher and Szeider, SAT 2022, Sections 1.3, 5.1 and Table 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol236-sat2022/LIPIcs.SAT.2022.4/LIPIcs.SAT.2022.4.pdf) discuss the unavailable earlier code, verify rank four, and report rank five for girth at least four. Their discussion immediately before Table 2 explicitly distinguishes solver UNSAT from proof generation and checking for $(g,k)=(3,3),(4,4)$. Do not imply that all those rank-five proof artifacts had been verified in 2022. The current proof has its own chain.
3. **Known classes and failed local approaches.** Retain [Geelen and Humphries, 2006, paving matroids](https://www.math.uwaterloo.ca/~jfgeelen/Publications/RBC.pdf) and [Wild, 1994, strongly base-orderable matroids](https://doi.org/10.1006/aima.1994.1073). Keep [Chow's reduction](https://timothychow.net/rotathree.pdf) and [Harvey, Király and Lau's counterexamples to the stronger conjecture](https://www.cs.ubc.ca/~nickhar/papers/Chow/Chow.pdf). Explain the role of the two untouched donors when comparing with the stronger conjecture.
4. **Asymptotic progress.** Cite [Friedman and McGuinness](https://arxiv.org/abs/1908.01216) for near-full packing under high girth and bounded element multiplicity. [Pokrovskiy, 2020 preprint](https://arxiv.org/abs/2008.06045) obtains $n-o(n)$ disjoint rainbow independent sets of size $n-o(n)$. The later [Montgomery and Sauermann result](https://arxiv.org/abs/2508.05601) gives $(1-o(1))n$ disjoint full transversal bases and a $(1+o(1))n$ cover. None implies five disjoint full bases in rank five.
5. **Capacity and online play.** Give direct credit to [Bollen's 2014 thesis, Chapter 5, condition (5.4) and Theorem 5.5](https://pure.tue.nl/ws/portalfiles/portal/47000103/784914-1.pdf#page=40) for the graphic capacity condition. [Bollen and Draisma, Theorem 2.3](https://arxiv.org/pdf/1312.5953#page=3) give a fully online obstruction in odd dimension over fields with the required roots of unity. The last two rows here are jointly disclosed. Credit [Edmonds and Fulkerson](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf) for classical matroid partition theory even though R30 provides a short proof.
6. **Ercan.** I checked [arXiv:2612.11136v1, Theorem A](https://arxiv.org/pdf/2612.11136v1#page=1), which includes dimension and characteristic five. [Theorem 31](https://arxiv.org/pdf/2612.11136v1#page=33) treats the last two irrevocable rows after a repeated basis prefix. [Theorem 34](https://arxiv.org/pdf/2612.11136v1#page=35) gives an $n-2$ sharp witness bound for one last basis with independent normals. [Theorems 43–45](https://arxiv.org/pdf/2612.11136v1#page=41) distinguish online failure from joint completion for specified future spanning trees on six vertices. [arXiv:2612.11180v1, Corollary 14.6](https://arxiv.org/pdf/2612.11180v1#page=67) includes ordinary Rota for regular matroids through rank 121. Retain these citations. The two-point sharpness result here concerns two future bases, and the general square does not assume regularity or representability.
7. **Directly overlapping finite cases.** Add Tomás Correia's 5 December 2026 notes on [rank five with at most eight nonloop parallel classes](https://www.tomdco.com/research/rank-five-rota-eight-parallel-classes), [irrevocable placement for a known matroid with that bound](https://www.tomdco.com/research/online-rota-known-rank-five-eight-parallel-classes) and [the ternary nine-class variant](https://www.tomdco.com/research/online-rota-known-rank-five-ternary-nine-parallel-classes). I checked the author's public result statements. The first includes a four-row placement accepting every fifth basis. The latter two have stronger online guarantees under extra hypotheses. For comparison the no-shared-point branch here already needs at least 13 classes on 25 occurrences. The author's [11 December packing note](https://www.tomdco.com/research/rota-basis-explicit-packing) is broader background.
8. **Random trees.** [Marcus Kühn, arXiv:2612.13854v1, 8 December 2026](https://arxiv.org/abs/2612.13854v1) concerns independent uniformly random spanning trees with probability tending to one. Include it if surveying recent graphic results. It does not settle the deterministic general rank-five claim.

**Editorial recommendations for the proposed paper.** Make the distinctness of $x,y$ explicit in R38, state the occurrence-girth convention at R291, give the committed-state termination score at R287, and publish relative artifact paths with checksums. These are clarifications. The square clauses already use distinct labels, and the actual proof never imposes the girth specialization on the general case. No source artifact needs to be changed to obtain a valid replay.

## Appendix. Reproducible independent audit code

The code below is embedded to keep this report the sole new project file. It uses standard Python and the supplied formula generators. The backward checker bypasses both supplied proof readers. The fault and small-schedule harnesses temporarily intercept a generator's certificate call in their own process only to capture its formula. Their intercepts do not count as any part of the proof replay. The full, unmodified runs are reported in Section 1.

From the track directory the following block extracts the Python listings into a fresh temporary directory, compiles the checker there and runs each test in a separate process. Use ordinary Python with assertions enabled. The sample counts above are for Python 3.14.9. The listings have been formatted and the shared helpers separated from the fuzz driver for readability.

```sh
audit_dir=$(mktemp -d)
python3 -B - "$audit_dir" <<'PY'
from pathlib import Path
import re, sys
doc = Path("R2_REFEREE_AUDIT.md").read_text()
files = re.findall(r"^### ([a-z]+\.py)\n\n```python\n(.*?)^```$", doc, re.M | re.S)
assert len(files) == 7
for name, source in files:
    Path(sys.argv[1], name).write_text(source)
PY
c++ -std=c++17 -O3 proofs_r2/check_ordered.cpp -o "$audit_dir/check" || exit 1
for script in fault orbits fuzz schedules local backwards
do
    PYTHONPATH="$PWD" python3 -B "$audit_dir/$script.py" || exit 1
done
```

### fault.py

```python
import os, zlib, subprocess, pathlib
import verify_r2 as v

v.ORDERED = pathlib.Path(__file__).with_name("check")


def grab(g, name):
    global G
    G = g
    return 244


v.certificate = grab
v.verify_small_split()
g = G
cnf = [(" ".join(map(str, c)) + " 0\n").encode() for c in g.clauses]
header = f"{g.n} {len(cnf)}\n".encode()
rawzip = pathlib.Path("proofs_r2/rank-three.z").read_bytes()
raw = zlib.decompress(rawzip)
lines = raw.splitlines(keepends=True)
print("unit #4214", cnf[4213], "#8", cnf[7])


def run(label, r=raw, cs=cnf, h=header, exp=False):
    p = subprocess.run([v.ORDERED], input=h + b"".join(cs) + r, capture_output=True)
    print(label, p.returncode, (p.stdout + p.stderr).decode().strip())
    assert p.returncode == int(not exp)


run("control", exp=True)
run("sign", b"-" + raw)
run("change lit", raw.replace(b"5 0", b"6 0", 1))
run("change hint", raw.replace(b"4214 8", b"4214 1", 1))
run("no first lemma", b"".join(lines[1:]))
run("no penultimate lemma", b"".join(lines[:-2] + lines[-1:]))
run("no used input", cs=cnf[:4213] + cnf[4214:], h=b"352 4254\n")
run("no used input stale header", cs=cnf[:4213] + cnf[4214:])
run("no empty clause", b"".join(lines[:-1]))
run("truncated", raw[:-2])
run("missing newline", raw[:-1])
run("junk", raw + b"1")
run("tautology", b"5 -5 " + raw)
run("forward", b"0 4256\n")
run("negative", b"0 -1\n")
run("deletion", b"d 4214\n" + raw)
run("overflow", b"0 2147483648\n")
run("after conflict", raw[:-1] + b" 1\n")
run("nonunit", b"0 8\n")
run("variable range", b"353 " + raw)
run("duplicate valid", b"5 " + raw, exp=True)
run("tautological base no false inference", r=b"0 1\n", cs=[b"1 -1 0\n"], h=b"1 1\n")
run("duplicate nonunit", r=b"0 1\n", cs=[b"1 1 2 0\n"], h=b"2 1\n")
for z in [
    rawzip[:-1],
    rawzip[:100],
    rawzip + b"garbage",
    rawzip + rawzip,
    rawzip[:-5] + bytes([rawzip[-5] ^ 1]) + rawzip[-4:],
    zlib.compress(raw[:-1]),
]:
    try:
        v.check_trace(g, z)
    except (zlib.error, AssertionError) as e:
        print("rejected compressed", e)
    else:
        raise AssertionError
```

### orbits.py

```python
from itertools import permutations, product, combinations
from collections import Counter
import verify_r2 as v

S = tuple(range(5))
P = list(permutations(S))
D = [p for p in P if set(i for i in S if p[i] == i) == set()]


def edges(p, m=S):
    return tuple(sorted(tuple(sorted((m[i], m[p[i]]))) for i in S))


def adj(p):
    return [set((i, p[i])) for i in S]


def inc(F):
    return tuple(tuple(i for i, A in enumerate(F) if x in A) for x in S)


def diff(F, G):
    return sum((Counter(inc(F)) & Counter(inc(G))).values())


def images(p, q):
    Fs = [adj(p), adj(q)]
    slots = list(map(inc, Fs))
    for swap in range(2):
        for m in P:
            moves = []
            for r in range(2):
                desired = tuple(tuple(sorted(m[j] for j in pair)) for pair in slots[r])
                target = slots[r ^ swap]
                if sorted(desired) != sorted(target):
                    break
                moves.append([x for x in P if tuple(target[i] for i in x) == desired])
            else:
                for x, y in product(*moves):
                    yield (swap, m, x, y)


def transfer(p, q, ok):
    Fs = [adj(p), adj(q)]
    before = diff(*Fs)
    for r in (0, 1):
        F = Fs[r]
        for k in (2, 3):
            for cycle in permutations(S, k):
                if cycle[0] != min(cycle):
                    continue
                for sent in product(*[F[i] for i in cycle]):
                    G = [s.copy() for s in F]
                    if any(a in F[j] for a, j in zip(sent, cycle[1:] + cycle[:1])):
                        continue
                    for i, a in zip(cycle, sent):
                        G[i].remove(a)
                    for j, a in zip(cycle[1:] + cycle[:1], sent):
                        G[j].add(a)
                    assert all(len(s) == 2 for s in G) and all(len(e) == 2 for e in inc(G))
                    if diff(G, Fs[1 - r]) < before:
                        yield frozenset(-ok[i, sum(1 << (x + 5 * r) for x in G[i])] for i in cycle)


if __name__ == "__main__":
    U = {(edges(p), edges(q)) for p, q in product(D, repeat=2)}
    seen = set()
    tot = 0
    for case, p, q in v.factor_pairs():
        orb = {(edges(a, m), edges(b, m)) for a, b in [(p, q), (q, p)] for m in P}
        assert not seen & orb and orb <= U
        seen.update(orb)
        size = sum((edges(x), edges(y)) in orb for x, y in product(D, repeat=2))
        tot += size
        g, moves = v.residual(p, q)
        ok = g.residual_atoms[0]
        pairs = tuple(
            [sum(1 << (a + 5 * i) for a in b) for b in adj(t)] for i, t in enumerate((p, q))
        )
        h = v.Formula()
        v.reduce_overlap(h, ok, pairs)
        expected = Counter(transfer(p, q, ok))
        assert Counter(map(frozenset, h.clauses[1:])) == expected
        acts = list(images(p, q))
        assert len(acts) == moves
        im = set()
        for sw, m, x, y in acts:
            im.add(
                tuple(
                    ok[m[i], (1 << (x[a] + 5 * sw)) | (1 << (y[b] + 5 * (1 - sw)))]
                    for i in S
                    for a in sorted(adj(p)[i])
                    for b in sorted(adj(q)[i])
                )
            )
        comparisons = []
        old = v.compare_lex
        v.compare_lex = lambda g, x, y: comparisons.append(y)
        v.stabilize_mixed(h, ok, pairs)
        v.compare_lex = old
        assert set(comparisons) == im
        print(case, len(orb), size, moves, sum(expected.values()))
    assert len(D) == 44 and tot == 1936 and seen == U
    print(len(U), "ordered graph pairs", tot, "derangement pairs")
```

### helpers.py

```python
from itertools import combinations as C, product, permutations
from collections import Counter
import random
from orbits import images
import verify_r2 as v

R = random.Random(18920261212)
V = tuple(range(5))
S = list(permutations(V))
E = list(C(range(6), 2))


def graphic(A):
    f = list(range(6))
    for e in A:
        a, b = (f[x] for x in E[e])
        f = [a if t == b else t for t in f]
    return 6 - len(set(f))


def binary(A):
    b = {}
    for x in sorted(A):
        while x and x.bit_length() in b:
            x ^= b[x.bit_length()]
        if x:
            b[x.bit_length()] = x
    return len(b)


def extend(n, k, forbidden):
    special = set(map(frozenset, forbidden))
    assert all(len(a) == k for a in special) and all(len(a & b) <= k - 2 for a, b in C(special, 2))

    def rank(A):
        U = frozenset(x for x in A if x < n)
        return min(5, min(k, len(U)) - int(U in special) + len(A - U))

    return rank


def testsets(items, r):
    return [
        r(frozenset(x for i, x in enumerate(items) if s >> i & 1)) for s in range(1 << len(items))
    ]


def verify(g, values):
    def val(x):
        return values[abs(x)] == (x > 0)

    for a, z in g.gates.items():
        assert z not in values
        values[z] = any(map(val, a))
    assert set(values) == set(range(1, g.n + 1))
    return [i for i, c in enumerate(g.clauses) if not any(map(val, c))]


def put(d, z, t):
    t = t == (z > 0)
    assert d.setdefault(abs(z), t) == t


def rankcnf(n, k):
    g = v.Formula()
    ge = v.rank_table(g, n, k, tuple(((1 << k) - 1) << a for a in range(0, n, k)))
    return g, ge


def cnftest(rows, m, r):
    g, ge = RT[m]
    rk = testsets(sum([a[:m] for a in rows[: 2 if m == 5 else 3]], []), lambda A: min(m, r(A)))
    d = {1: True}
    for s, x in enumerate(rk):
        for j in range(1, m + 1):
            put(d, ge(s, j), x >= j)
    assert not verify(g, d)


def residualtest(rows, r, force=None):
    D, E = rows[-2:]
    flat = sum(rows[:3], [])
    if force is None:
        p = (1, 2, 3, 4, 0)
        q = (2, 3, 4, 0, 1)
        for t in range(3000):
            T = [frozenset(R.sample(flat, 3)) for _ in V]
            if any(r(A) != 3 for A in T):
                continue

            def opts(row, perm):
                return next(
                    (w for w in S if all(r(T[j] | {row[w[j]], row[w[perm[j]]]}) == 5 for j in V)),
                    None,
                )

            a = opts(D, p)
            b = opts(E, q)
            if a is None or b is None:
                continue
            d = [D[i] for i in a]
            e = [E[i] for i in b]
            rr = testsets(d + e, r)
            Q = [testsets(d + e, lambda A: r(A | L) - 3) for L in T]
            if all(sum(x) >= 2 * y for x, y in zip(zip(*Q), rr)):
                break
        else:
            raise AssertionError("no tests")
    else:
        p = q = force
        d = e = list(V)
        T = [set(V) - {j, p[j]} for j in V]
        rr = testsets(d + e, r)
        Q = [testsets(d + e, lambda A: r(A | L) - 3) for L in T]

    def order(a):
        sw, m, x, y = a
        return tuple(
            Q[m[j]][(1 << (x[h] + sw * 5)) | (1 << (y[k] + (1 - sw) * 5))]
            for j in V
            for h in sorted([j, p[j]])
            for k in sorted([j, q[j]])
        )

    sw, m, x, y = min(images(p, q), key=order)
    w = [a + 5 * sw for a in x] + [b + 5 * (1 - sw) for b in y]
    M = [sum(1 << k for j, k in enumerate(w) if i >> j & 1) for i in range(1024)]
    rq = [[Q[m[j]][s] for s in M] for j in V]
    rank = [rr[s] for s in M]
    for i in range(1024):
        assert sum(z[i] for z in rq) >= 2 * rank[i]
        for j in range(10):
            assert all(0 <= z[i | 1 << j] - z[i] <= rank[i | 1 << j] - rank[i] for z in rq)
    g, _ = v.residual(p, q)
    ok, I, hist = g.residual_atoms
    dct = {1: True}
    for (j, a), z in ok.items():
        put(dct, z, rq[j][a] == a.bit_count())
    for a, z in I.items():
        put(dct, z, rank[a] == a.bit_count())
    for j in range(1, 5):
        reachable = {
            (sum(1 << i for i in a), sum(1 << i for i in b))
            for a, b in product(permutations(V, j), repeat=2)
            if all(rq[k][(1 << i) | (32 << u)] == 2 for k, (i, u) in enumerate(zip(a, b)))
        }
        for s, z in hist[j - 1].items():
            put(dct, z, s in reachable)
    # Check every violated clause is precisely a reachable terminal transition.
    failures = verify(g, dct)
    actual = Counter(frozenset(g.clauses[i]) for i in failures)
    expected = Counter(
        frozenset(z for z in [-hist[3][a, b], -ok[4, (31 ^ a) | ((31 ^ b) << 5)]] if z != -1)
        for a, b in reachable
        if rq[4][(31 ^ a) | ((31 ^ b) << 5)] == 2
    )
    assert actual == expected and failures
    return len(failures), sum(z[1 << i] == 0 for z in rq for i in range(10))


def basis(pool, r):
    a = []
    for i in R.sample(pool, len(pool)):
        if r(set(a + [i])) > len(a):
            a.append(i)
        if len(a) == 5:
            return a
    assert False


def local(rows, r):
    L = [e for i in range(3) for row in rows for e in [row[i]]]
    rank = testsets(L, r)
    eligible = all(
        rank[sum(x for group in picked for x in group)] > t
        for t in [1, 2, 3]
        for colors in C(range(5), 3)
        for picked in product(*(C([1 << j, 32 << j, 1024 << j], t) for j in colors))
    )
    return rank, eligible


def eval_local(data):
    g = v.Formula()
    ind = v.independent_bits(g, v.ROWS)
    v.local_axioms(g, ind)
    allbits = (1 << len(data)) - 1
    allowed = sum(1 << i for i, (r, a) in enumerate(data) if a)
    values = {1: allbits}
    for s, x in g.local_atoms.items():
        word = sum(1 << i for i, (r, a) in enumerate(data) if r[s] == s.bit_count())
        assert values.setdefault(x, word) == word
    outside = 0
    for i, c in enumerate(g.clauses):
        hit = 0
        for z in c:
            hit |= values[abs(z)] ^ (allbits if z < 0 else 0)
        if hit != allbits:
            assert all(x > 0 for x in c) and len(c) >= 3 and (allowed & ~hit) == 0
            outside |= allbits ^ hit
    assert outside == allbits ^ allowed
    print(
        "local",
        len(data),
        "eligible",
        allowed.bit_count(),
        "clauses",
        len(g.clauses),
        "evaluations",
        len(data) * len(g.clauses),
    )


RT = {m: rankcnf(10 if m == 5 else 3 * m, m) for m in [3, 4, 5]}
lines = [(0, 1, 2), (3, 4, 5), (0, 4, 6), (1, 3, 6), (0, 5, 7), (2, 3, 7), (1, 5, 8), (2, 4, 8)]
des = [
    (0, 1, 6),
    (3, 4, 6),
    (0, 2, 7),
    (3, 5, 7),
    (1, 2, 8),
    (4, 5, 8),
    (0, 3, 9),
    (1, 4, 9),
    (2, 5, 9),
]
models = [
    (
        "Vamos",
        range(14),
        extend(8, 4, [a + b for a, b in list(C([(0, 1), (2, 3), (4, 5), (6, 7)], 2))[:-1]]),
    ),
    ("nonPappus", range(15), extend(9, 3, lines)),
    ("nonDesargues", range(16), extend(10, 3, des)),
    ("K6", range(15), graphic),
    ("binary", range(1, 32), binary),
    ("uniform", range(25), lambda A: min(5, len(A))),
    ("parallel", range(25), lambda A: len({x % 5 for x in A})),
]
```

### fuzz.py

```python
from helpers import *

tests = []
n = 0
for name, pool, r in models:
    res = []
    good = 0
    for i in range(10):
        rows = [basis(pool, r) for _ in V]
        if i < 4:
            rows[: i + 2] = [rows[0]] * (i + 2)
        cols = v.arrange(rows, lambda t: r(set(t)))
        assert all(r(set(a)) == 5 for a in cols) and all(
            Counter(a) == Counter(b) for a, b in zip(rows, zip(*cols))
        )
        for m in [3, 4, 5]:
            cnftest(rows, m, r)
        t = local(rows, r)
        tests.append(t)
        good += t[1]
        if name == "parallel" and i < 2:
            res.append(residualtest(rows, r, [(1, 2, 3, 4, 0), (1, 0, 3, 4, 2)][i]))
        if i >= 6 and name != "parallel":
            res.append(residualtest(rows, r))
        n += 1
    print(name, "eligible", good, "residual terminal,loops", res, flush=True)
eval_local(tests)
print("arrangements", n, "rank cnf", sum(len(g.clauses) for g, ge in RT.values()) * n)
```

### schedules.py

```python
from helpers import *


def track(g, *args, **kwargs):
    f = orig(g, *args, **kwargs)
    g.query = f
    return f


orig = v.rank_table
v.rank_table = track
g1 = v.rank_four_schedule(True)
g2 = v.rank_four_schedule(False)
g3 = v.three_distinct_planes()
gs = []


def grab(g, name):
    gs.append(g)
    return 244


v.certificate = grab
v.verify_small_split()
g4 = gs[0]


def check(g, A, k, num):
    values = {1: True}
    for i, r in enumerate(testsets(sum(A, []), binary)):
        for t in range(1, k + 1):
            put(values, g.query(i, t), r >= t)
    violations = verify(g, values)
    assert len(violations) == num and num


def new(k, N):
    rows = []
    for j in range(3):
        while True:
            a = R.sample(range(1, N), k)
            if binary(a) == k:
                break
        if j:
            a = list(
                next(
                    p
                    for p in permutations(a)
                    if all(binary(rows[0][:i] + [p[i]] + rows[0][i + 1 :]) == k for i in range(k))
                )
            )
        rows.append(a)
    return rows


def shared(rows):
    return any(binary(sum(x, ())) == k for k in (1, 2) for x in product(*(C(a, k) for a in rows)))


def schedules(rows):
    # Pick the ordered triples, then all ordered assignments to the incident edges.
    for a, b, c in product(*(permutations(row) for row in rows)):
        if a[0] > a[1]:
            continue
        L = (a[0], b[0], c[0])
        H = (a[1], b[1], c[1])
        if binary(L) != 3 or binary(H) != 3 or binary(L + H) != 4:
            continue
        p = [(a[2], b[3]), (b[2], c[3]), (c[2], a[3])]
        if not all(binary(i + j) == 4 for i, j in C(p, 2)):
            continue
        n = 0
        for edge in p:
            n += int(binary(L + edge) == binary(H + edge) == 3)
            for x, y in permutations(edge):
                for U, W in ((L, H), (H, L)):
                    n += int(
                        binary(U + (x,)) == 3 and binary(W + (x,)) == 4 and binary(U + (y,)) == 4
                    )
        yield tuple(sorted([L, H])), n, [list(t) for t in [a, b, c]]


def triples(rows, distinct):
    count = 0
    for b, c in product(*[permutations(a) for a in rows[1:]]):
        cols = list(zip(rows[0], b, c))
        if all(binary(a) == 3 for a in cols) and (
            not distinct or all(binary(a + b) == 4 for a, b in C(cols, 2))
        ):
            count += 1
    return count


for trial in range(8):
    A = new(3, 8)
    n = triples(A, False)
    check(g4, A, 3, n)
    while True:
        B = new(3, 16)
        if not shared(B) and all(binary(a + b) == 4 for a, b in C(B, 2)):
            break
    m = triples(B, True)
    check(g3, B, 4, m)
    while True:
        D = new(4, 16)
        if not shared(D):
            break
    options = list(schedules(D))
    check(g1, D, 4, len(options))
    # Retain this admissible arrangement as the identity. Drop pivot labelling.
    picked = R.choice(options)[2]
    all8 = sum(t == 8 for t in Counter(t for t, x, a in options).values())
    total = sum(x for t, x, a in options) + all8
    check(g2, picked, 4, total)
    print(trial, n, m, len(options), total, all8, flush=True)
# Weighted cyclic tables, actual rank-5 binary points. Deliberately allow parallels between blocks.
g = v.Formula()
ge, blocks = v.contracted_table(g)
for i in range(15):
    while True:
        a, b, c = [basis(range(1, 32), binary) for j in range(3)]
        P = [[a[j], b[j]] for j in V]
        if not all(
            binary(P[j] + P[j - 1]) == 4
            and binary(P[j] + P[j - 1] + P[j - 2]) == 5
            and binary(P[j] + [c[j]]) == 3
            for j in V
        ):
            continue
        if all(any(binary(pair + list(t)) == 4 for pair in P) for t in C(c, 2)):
            break
    values = {1: True}
    for mask in range(1024):
        t = binary(sum([p for j, p in enumerate([[z] for z in c] + P) if mask >> j & 1], []))
        for k in range(1, 6):
            put(values, ge(mask, k), t >= k)
    assert not verify(g, values)
print("weighted", len(g.clauses), 15)
```

### local.py

```python
from helpers import *
import sys


def capture(frame, event, arg):
    if event == "return" and frame.f_code == v.no_repair_high_girth.__code__:
        arg.local_atoms = frame.f_locals["cache"]


def circuit(A, r=binary):
    return [i for i in V if r(A[:i] + A[i + 1 :]) == 4]


def data(kind, d):
    for attempt in range(50000):
        if kind == "girth":
            T = frozenset(range(d))
            H = set(V) | set(R.sample(list(range(7, 15)), 3))
            r = lambda A: min(5, len(A - H) + min(4, len(A & H) - int(T <= A)))
            y = list(V)
            b = list(range(5, 10))
            c = list(range(10, 15))
        else:
            r = binary
            y = (
                [1 << i for i in range(d - 1)]
                + [(1 << (d - 1)) - 1]
                + [1 << i for i in range(d - 1, 4)]
            )
            b = basis(range(1, 32), r)
            c = basis(range(1, 32), r)
            if kind == "double":
                c[-1] = c[0] ^ c[2]
            if kind == "iso":
                b = basis(range(1 << (d - 1), 32), r)
                if [j for j in V if b[j] >= 16] != [d]:
                    continue

        def outside(A, D):
            return [r(set(A + [e])) > r(set(A)) for e in D]

        def perm(A, p):
            return [A[i] for i in p]

        h, k, l = outside(y, b), outside(y[:d], b), outside(y, c)
        if kind == "double":
            if not any(l) and sum(h) < 3:
                continue
            if any(
                sum(outside(y[:i] + y[i + 1 :], c)) < 2 and sum(outside(y[:i] + y[i + 1 :], b)) < 3
                for i in range(d, 5)
            ):
                continue
            order = sorted(V, key=lambda i: (i < d, i in circuit(c), h[i], l[i]), reverse=True)
        if kind == "iso":
            if sum(l) < 3:
                continue
            order = sorted(range(d), key=lambda i: l[i], reverse=True) + list(range(d, 5))
        if kind == "girth":
            if sum(h) < 2 or d == 4 and sum(k) < 3:
                continue
            order = sorted(range(d), key=lambda i: (h[i], k[i]), reverse=True) + list(range(d, 5))
        if kind == "pair":
            if sum(h) < 2 or sum(h) < sum(l):
                continue
            if d == 3 and any(
                sum(outside(u, b + c)) < n
                for u, n in [(y[:3], 8), (y[:4], 5), (y[:3] + [y[4]], 5), (y, 4)]
            ):
                continue
            if d == 4 and sum(k) < 3:
                continue
            if d == 5 and sum(h) == 2 and (sum(l) < 2 or any(a and j for a, j in zip(h, l))):
                continue
            Q = V if d >= 4 and sum(h) >= 3 else range(4) if d == 4 else []
            if any(
                r([y[i], y[j], b[j]]) < 3 and r([y[i], y[j], c[i]]) < 3
                for i, j in permutations(Q, 2)
            ):
                continue
            order = min(
                (p for p in S if set(p[:d]) == set(range(d))),
                key=lambda p: [r(b[:i] + b[i + 1 :] + [y[j]]) == 5 for i in p for j in p if i != j],
            )
        if not all(r(set(t)) == 3 for t in zip(y, b, c)):
            continue
        L = sum([perm(a, order) for a in [y, b, c]], [])
        if any(
            r(set(L[j] for j in sum(p, ()))) <= t
            for t in (1, 2, 3)
            for rows in C(V, 3)
            for p in product(*(C((i, i + 5, i + 10), t) for i in rows))
        ):
            continue
        return testsets(L, r)
    raise RuntimeError(kind, d)


P = [
    [sum(1 << j for j in col) for col in zip(*p)]
    for p in product([(0, 5, 10)], *(permutations((i, i + 5, i + 10)) for i in range(1, 5)))
]


def predicted(kind, d, r):
    n = 0
    ex = 0

    def bits(a):
        return [i for i in range(15) if (a >> i) & 1]

    for cols in P:
        if kind != "double" and all(r[a] == 5 for a in cols):
            n += 1
        for a, b, c in (cols[i:] + cols[:i] for i in range(3)):
            if r[b] != 5 or r[c] != 5 or r[a] < 4:
                continue
            T = [i for i in bits(a) if r[a - (1 << i)] == 4]
            if kind == "double":
                n += len(T)
                continue
            if d < 5 and (r[a] == 5 or len(T) > d):
                n += 5 if kind == "girth" else 1
            if kind == "pair" and r[a] == 4 and len(T) == d < 5:
                m = sum(1 << i for i in T)
                for other in (b, c):
                    if any(r[m | (1 << i)] == d - 1 for i in bits(other)):
                        continue
                    O = [i % 5 for i in bits(other) if r[a | (1 << i)] == 5]
                    if len(O) == 1 and O[0] not in [i % 5 for i in T]:
                        ex += 1
    return n + ex, ex


sys.setprofile(capture)
gs = {d: v.no_repair_high_girth(d) for d in (4, 5)}
sys.setprofile(None)
for kind, d in [
    ("pair", 3),
    ("pair", 4),
    ("pair", 5),
    ("iso", 3),
    ("iso", 4),
    ("double", 4),
    ("girth", 4),
    ("girth", 5),
]:
    g = {
        "pair": v.repair,
        "iso": v.isolated_donor,
        "double": lambda d: v.two_defects(),
        "girth": gs.get,
    }[kind](d)
    for i in range(3):
        ranks = data(kind, d)
        values = {1: True}
        for s, z in g.local_atoms.items():
            put(values, z, ranks[s] == s.bit_count())
        seen = len(verify(g, values))
        expected, ex = predicted(kind, d, ranks)
        print(kind, d, i, seen, expected, ex, flush=True)
        assert seen == expected and seen > 0
```

### backwards.py

```python
# Check by reverse resolution with weakening. No driver serializer or RUP readers.
from pathlib import Path
import zlib, time
import verify_r2 as v

t0 = time.perf_counter()
totals = [0] * 7


def cert(g, name):
    dec = zlib.decompressobj()
    raw = dec.decompress(Path("proofs_r2", name + ".z").read_bytes()) + dec.flush()
    assert dec.eof and not dec.unused_data and not dec.unconsumed_tail and raw.endswith(b"\n")
    db = [None]
    for c in g.clauses:
        assert all(type(u) is int and 1 <= abs(u) <= g.n for u in c)
        assert len(set(c)) == len(c) and not set(c).intersection(-u for u in c)
        db.append(c)
    delta = dups = pivots = skips = references = 0
    count = 0
    for line in raw.split(b"\n")[:-1]:
        assert db[-1]
        z = list(map(int, line.split(b" ")))
        k = z.index(0)
        candidate = z[:k]
        hints = z[k + 1 :]
        assert hints and min(hints) > 0 and max(hints) < len(db)
        assert all(1 <= abs(u) <= g.n for u in candidate)
        A = set(candidate)
        assert not A.intersection(-u for u in candidate)
        dups += len(candidate) - len(A)
        references += len(hints)
        acc = set(db[hints.pop()])
        for h in reversed(hints):
            for x in db[h]:
                if -x in acc:
                    acc.remove(-x)
                    acc.update(y for y in db[h] if y != x)
                    pivots += 1
                    break
            else:
                skips += 1
        assert acc <= A, (name, count, acc - A)
        delta += int(acc != A)
        db.append(tuple(A))
        count += 1
    assert count > 0 and not db[-1]
    result = (1, len(g.clauses), count, references, pivots, skips, delta)
    for i, val in enumerate(result):
        totals[i] += val
    print(name, result, "dups", dups, flush=True)
    return count


v.certificate = cert
v.verify_residual_lemma()
v.verify_small_split()
v.verify_four_schedule()
v.verify_early_steps()
v.verify_repair()
print("main totals", totals, flush=True)
v.verify_two_rows()
v.verify_three_rows()
v.verify_high_girth()
v.verify_repeat()
print("full totals", totals, "time", time.perf_counter() - t0, flush=True)
```

## Publication note by the author

The referee was an independent AI coding agent. Independent human peer review is pending. The published copies replace machine-specific paths with relative paths and remove a link to the earlier phase. Line numbers are preserved. The [release manifest](proofs_r2/SHA256SUMS) updates only the report digest. The verifier, C++ reader and 24 compressed proofs are unchanged.
