# Track 130, round 1 — acyclic edge coloring

**No new universal graph-coloring bound was proved.** There is an exponential counting error in the proof of Lemma 7 of the supplied Kirousis–Livieratos–Singh (KLS) text. A single fixed graph of maximum degree 3 has one unordered witness shape with at least (5^r) distinct validation inputs for (2r+1) calls. The claimed upper bound on the number of inputs is (O_G(2^{2r+1})). A separate terminating execution contradicts Corollary 1(2). Neither example refutes the numerical graph-coloring conjecture or the theorem statement.

The analytic question in the brief has an independent answer. Even granting the proposed per-shape charges, the exact weighted unordered-tree threshold lies between **3.04776 and 3.04777** in the (2+\gamma) normalization. Thus retaining both discarded factors cannot break 3. A static probability estimate below gives a smaller continuation factor under a precisely specified distribution.

The primary text audited here is [KLS, arXiv:2602.14859](https://arxiv.org/abs/2602.14859). The saved copy identifies itself as v1 in the header. Its technical main theorem uses a ceiling and an additional color. No assumption about an unseen revision is needed below.

## 1. Color availability and validation

Put (d=\Delta-1). An edge (uv) to be colored has incident color sets (A_u,A_v) on the other edges. Properness forbids their union. For each common color there is a unique pair of incident edges, one at each endpoint. Simplicity gives at most one edge joining their far endpoints, hence at most one additional color to avoid for this pair to prevent a bichromatic square. The total is at most (|A_u|+|A_v|\le 2d). This proves Lemma 1, including for recoloring after the old color is temporarily removed. The last line of its proof, (2(\Delta-2)), is false. Two disjoint stars with (d) leaves each, joined at their centers by the uncolored edge, can have (2d) different colors on their spokes. This realizes equality for every (d\ge1).

With (Q) colors each prescribed color has conditional assignment probability at most (1/A), where (A=Q-2d), given the chronological past. Lemma 4 follows. If (Q\ge (2+\gamma)d+1), the scalar simplification in Corollary 2 also holds. In fact

\[
(1-1/(\gamma d+1))^d=(1+1/(\gamma d))^{-d}>e^{-1/\gamma}.
\]

The limit as (d\to\infty) is equality. Retaining the finite-degree expression alone gives no uniform improvement of this limiting base.

**Corollary 3.** For a fixed admissible input, the coupling in Lemma 6 is sound for actual executions. Record their chronological calls, and let validation make the same random choices. Properness makes an alternating cycle containing the two specified consecutive edges unique. Disjoint execution events can be summed. The stated Corollary 3 then follows *if* the multi-phase probability estimate in Lemma 5 holds. The supplied proof of that estimate uses a different ordering in the crucial step. The two target colors are read at the beginning of a phase, while candidate assignments may have occurred before either target was sampled. For example, on a hexagon the initial edge order may assign the third traversal edge first and the first two last. Also, the last assignment times and the identities of the candidate edges can depend on the success certificate. Ordering the assignments for one fixed certificate does not show that the conditioning for the whole candidate search predates each of them. The usual product bound on the probability of successive misses requires precisely that measurability. I did not establish or disprove the numerical multi-phase bound. Moreover the paper's definition of admissible marked forests before Lemma 6 omits actual executions, as §2 shows.

A weaker statement has a direct proof. Fix every cycle and pivot in advance and perform every scheduled recoloring whether its check succeeds or fails. Make a variable for each assignment occurrence. At each check identify the current occurrences within each parity of its cycle. The live occurrences start in different equivalence classes. Merging at a check costs \( |C|-2 \) independent identifications. Recoloring the scope leaves exactly one old representative per parity and gives each new occurrence its own singleton class. Hence the live occurrences again have distinct classes. At the end, reveal all assignments chronologically, charging every occurrence except the earliest in each final class. Each charged occurrence must match a particular earlier color. This gives the rigorous fixed-cycle-list bound (A^{-\sum_i(|C_i|-2)}). Summing this bound over cycles does not supply the paper's improvement over a union bound for adaptive path searches.

## 2. Two counterexamples about witness forests

### Sibling cycles can share an edge

Write a cycle by listing its vertices in positive order, with the last joined to the first. Use exactly the union of the following cycles.

\[
 U=(0,1,2,3,4,5),\qquad V=(1,0,6,7,8,9),\qquad P=(1,2,10,6,0,11).
\]

Initially color the indexed edges of (U) with (0,1,0,1,0,1), those of (V) with (0,2,0,2,0,2), and overwrite the edges of (P) with (3,4,3,4,3,4). Give (a=12) first priority and (b=60) second (the notation denotes endpoints). Only (P) is bichromatic initially. Both (a,b) lie in its scope. Recolor (a) to 1 and (b) to 2, retaining the other scope colors. Now exactly (U,V) are bichromatic. The first child ((a,U)) changes (a) to 5 and retains its other colors. The only remaining bad cycle is (V), and the shared edge (01) is outside the first child's scope. The child therefore returns. The parent then calls ((b,V)), which changes (b) to 6 and returns. These two siblings share (01). To check the asserted lists of bad cycles by inspection, colors 1 and 2 live on the two distinct paths around (01); their union outside the color-0 edges cannot close a cycle. The edges of colors 3 and 4 outside those paths are confined to the two connectors of (P). The stress test also enumerates every simple cycle and checks all intermediate states. Every assignment described is legal and has positive probability with a sufficiently large palette. This disproves Corollary 1(2) as written. The weaker statement about distinct sibling pivots survives.

### Five choices for each two calls on one fixed graph

Make a central 12-cycle (C), with vertices (0,1,\ldots,11) in order. At each edge (f=\{2i,2i+1\}), (0\le i<6), attach a new internally disjoint path of length five between its endpoints. Denote by (D_f) the resulting hexagon. The graph has 42 edges and maximum degree 3. Its simple cycles are the six hexagons and the central circuit with any subset of its six attachment edges replaced by their detours. Indeed an internal detour vertex has degree two; contracting each alternative path gives a ring with six doubled edges. In particular there are no squares.

Give the central edges alternating colors 0 and 1, with color 0 on the attachment edges. Along each new path use (2,3,2,3,2). This is proper, and only (C) is bichromatic. All initial choices have positive probability because every partial restriction of this target state is proper. Fix one attachment as globally first edge. Use the displayed traversal of (C), and fix any traversal on each petal.

Suppose a call on (C) starts with pivot (e) an attachment edge. Its ten-edge scope omits two consecutive central edges, exactly one of which is an attachment. Thus it contains **five** eligible attachments. Choose any one, (f). In the central recoloring change just (f) to 3, retaining every other color. Then only (D_f) is bichromatic. The child's pivot must be (f), its only shared edge with the parent's scope. In the petal recoloring change just (f) back to 0. Only (C) is now bichromatic, and its intersection with the petal scope is again just (f). The next call is therefore on (C) with pivot (f), in the original coloring. To end the execution, change the central call's pivot to 4, retain everything else and let every pending call return. These operations are legal regardless of the ordering of the retained assignments. Every detoured central circuit includes a color-1 edge and both detour colors, so none can interfere. A palette of size eight suffices and meets the KLS requirement at its stated coefficient for this graph.

After (r) excursions followed by termination, the calls form one chain alternating between (C) and a hexagon, ending on (C). Padding each call with leaves to its required degree gives exactly the same unordered unmarked shape for every choice string. At the first position where two strings differ, the edge in the corresponding petal validation triple differs. Thus there are at least (5^r) different inputs, with every graph feature, root pivot and cycle orientation fixed. Lemma 7's proposed (O_G(d^{2r+1})) count is (O_G(2\cdot4^r)), giving an unbounded quotient. The hidden constant cannot pay for lost positions of internal children. This disproves the counting premise. An independent probability estimate for the whole union of marks could still, in principle, give the displayed inequality in that lemma.

There is also a direction issue. A positive traversal chosen separately for each cycle need not leave a fixed edge from the same endpoint in every cycle. On (K_{3,3}) one can orient the four hexagons through a fixed edge to give all four possible successor edges, while (d=2). An algorithm could choose direction from the pivot instead. The fixed-graph multiplicity above works even after that repair.

Finally, a bound on the probability of **exactly** (n) calls for finite completed executions says nothing about an atom at infinity. A correct halting proof can instead work with prefixes cut off after (n) calls, with the active stack included. This matters when transferring any repaired estimate to the graph theorem.

## 3. Exact certificate for Lemma 8

Let (T(z)=\sum t_nz^n) count unordered rooted trees by total vertices, with allowed child counts (0,4,6,8,\ldots). Write (p_j=T(x^j)) for (j\ge2), (E=\sum_{j\ge2,\,j\text{ even}}p_j/j) and (O=\sum_{j\ge3,\,j\text{ odd}}p_j/j). The root map at (x), with the first power sum set to (w), is

\[
 F(x,w)=x\left(e^E\cosh(w+O)-(w^2+p_2)/2\right).
\]

Indeed the child multiset generating function by arity (u) is (\exp(\sum_{j\ge1}p_j u^j/j)). Average its values at (+1,-1) and subtract arity two. Equivalently this is the sum of the cycle indices of the allowed arities, all with nonnegative coefficients in the power sums. This establishes monotonicity in each independent power sum despite the subtraction in the formula.

For a crude initial majorant let (C=z(1+C^4/(1-C^2))) count the corresponding plane trees, and let (B=z(1+B^2)) count full plane binary trees. Direct substitution gives (B=C/(1-C^2)) by uniqueness at zero. Thus (T\preceq C\preceq B) coefficientwise, and (t_n\le 2^{n-1}) by the Catalan formula. In particular all (p_j), (j\ge2), are finite at both stated test points. For (N=191,J=64), obtain exact integer coefficients through degree (N) from the product (\prod_{n\ge1}(1-u z^n)^{-t_n}), including only allowed arities when inserting a root. The factor (z) for the root makes this recursion triangular. Each (p_j) is bracketed by its truncation and that truncation plus ((2x^2)^{N+1}/(1-2x^2)). Each of the two discarded tails in (E,O) is at most (x^{J+1}/[(1-x)(1-2x^{J+1})]), since (T(t)\le t/(1-2t)).

At (x=6677/10000) the verifier finds a rational test value enclosed near the minimum of (F(x,w)-w), with (x<w<3) and (F(x,w)<w). Every tree series restricted to a finite height is at most (w) there, by induction and monotonicity. Thus (T(x)<3). At (x=6678/10000) the global lower bound (F_{ww}=x(e^E\cosh(w+O)-1)\ge x^3/2=:m) holds for every (w\ge0), since (E\ge x^2/2). For the selected rational test value (w_0) the verifier proves

\[
 F(x,w_0)-w_0 > (F_w(x,w_0)-1)^2/(2m).
\]

The quadratic tangent bound now gives (F(x,w)>w) everywhere on the positive half-line. Finite (T(x)) would be a fixed point, a contradiction. The radius is therefore in ([6677/10000,6678/10000]). For a fixed positive number of trees the corresponding unordered forest series is bounded above by the ordered product. Adjoining a fixed set of identical trees injects the tree class into that forest class up to a constant size shift. This proves the exponential growth-rate assertion of Lemma 8 by the root test. The script also checks the paper's final scalar comparison at (\gamma=571/500).

This independent certificate is needed because the auxiliary Lemma 13 is false as stated. The entire map (G=z(1+w)) satisfies its hypotheses and yields (y=z/(1-z)) with infinite limit at its finite radius. The appendix also replaces positive-real function bounds by coefficientwise bounds after (18). The specific asserted coefficient domination cannot hold: the coefficient of (w^2) in (H) contains the nonnegative contribution (zT(z^2)/4) from the partition (2+1+1) of arity four. Its radius is finite, whereas the corresponding coefficient in the entire truncation with constant errors is entire. The pointwise supersolution proof avoids both issues.

## 4. Exact Bottleneck / Tight Ray for R2

Let (q=1-e^{-1/\gamma}). Give an internal node of arity (h=4,6,\ldots) the proposed weight (q^{h-1}/\gamma), and leaves weight 1. We now analyze this multiset model on its own. If (n) and (s) count all vertices and internal vertices of a tree, then \(\sum h=n-1\) and its weight is

\[
 q^{n-1}(\gamma q)^{-s}.
\]

This identity includes both savings in the brief. Repeated isomorphic subtrees require the powers of their weights. Put (T(x,a)=\sum_{n,s}t_{n,s}x^n a^s), where (t_{n,s}) counts the corresponding unordered trees. The sum of the proposed weights is (q^{-1}T(q,1/(\gamma q))). In the map of §3 use (p_j=T(x^j,a^j)) for (j\ge2). The new root equation is (w=\Phi(x,a,w)=aF(x,w)+x(1-a)), since only internal roots receive the additional factor (a).

**A short obstruction at 3.** Let (S) be the total weight of trees with internal root. With at most two non-leaf children one can pad every root to every allowed arity. The contribution from unordered pairs of non-leaf children is at least (S^2/2), including repeated children. If (S) were finite it would satisfy

\[
 S\ge b(1+S+S^2/2),\qquad b=\frac{q^3}{\gamma(1-q^2)}.
\]

The quadratic requires (b\le\sqrt2-1). At (\gamma=1), even summing only arities (4,6,\ldots,20) gives a coefficient greater than (5/12>\sqrt2-1). Every individual charge increases as (\gamma) decreases. This is a finite-arity obstruction to the suggested sub-3 route. At (\gamma=103/100), allowing up to four internal children yields (S\ge b\sum_{j=0}^4 S^j/j!). Subtract (S) and use the lower curvature (b) on the nonnegative axis; the exact tangent test at 1 in the script shows strict positivity everywhere.

**Sharp numerical test for this model.** Define (\gamma_*) as the infimum of parameters for which the full tree-weight sum converges. Monotonicity follows directly from the individual charges. The verifier establishes

\[
  1.04776\ \le\ \gamma_*\ \le\ 1.04777.
\]

Here are the tail and rounding details. Compute (t_{n,s}) exactly to (n=61) by the same child multiset product as in §3, tracking internal vertices as a second index. For a divergence certificate round (q) down to (x) on the (10^{-12}) grid; for a convergence certificate round it up. Set (a=1/(\gamma x)) in both cases. This direction of comparison holds because the original weights are products of positive powers of (q) for each internal node. In both tests (1\le a\le(9/8)^4). Since (4s\le n-1), each (x^n a^s\le R^n) with (R=9x/8<1). Write (r=6677/10000). By §3, (t_n\le 3r^{-n}), and (R^2<r). The truncation error for each (p_j), (j\ge2), is bounded by (3(R^2/r)^{62}/(1-R^2/r)). For (J=56), each of the parity tails is bounded by

\[
 \frac{3R^{J+1}}{r(1-R)(1-R^{J+1}/r)}.
\]

These inequalities follow by geometric summation over (n,j), dropping the denominator (j) in the tail. The lower endpoint test uses the curvature bound (\Phi_{ww}\ge ax^3/2) and the quadratic tangent inequality from §3. It proves divergence. The upper endpoint test gives a strict supersolution and hence convergence. Since the upper (x) strictly exceeds the true (q), a tree with (s) internal vertices has at most ((q/x)^{3s}) times its comparison weight, so this test even gives an exponential tail in the ideal model. These two endpoint tests and monotonicity cover the entire parameter rays. The only floating-looking numbers in these bounds are terminating decimals denoting exact rationals.

Both verifiers use Python integers or `Fraction`. The analytic verifier rounds each interval operation outwards on a (2^{-100}) grid. Its exponential routine sums 81 terms for (0\le u\le8); the tail is at most twice the first omitted term because later ratios are at most (8/82). The bisections choose a test point; the strict inequalities at that point carry the proof. Neither an unverified root solver nor a conclusion about equality at the critical parameter is used.

**Cost of restoring positions.** With four distinguishable child slots, even restricting to arity four gives the equation (Y=1+w_4Y^4) for the full nonnegative tree sum. A finite solution requires (w_4\le\max_{y\ge1}(y-1)/y^4=27/256), attained at (y=4/3). At (\gamma=1.142) the proposed (q^3/\gamma) already exceeds (27/256). Multiplying by the general placement factor discards the KLS gain even before longer cycles are counted. The graph in §2 proves that any general replacement for those slots must account for actual probabilities, or supply other recoverable information about the coloring.

**One alternative probability estimate.** Choose a uniformly random *full* proper 4-acyclic coloring with (Q\ge2d+1) colors, and condition on any feasible set of pinned assignments. At a vertex let (B) be a set of (t\ge1) unpinned incident edges, and fix a target hue. The probability of seeing that hue on some edge of (B) is at most

\[
 \frac{t}{A-1+t},\qquad A=Q-2d.
\]

To prove this, every state with a hit has a unique hit edge and at least (A-1) ways to change it to another legal hue. The resulting coloring has no hit and preserves all pins. From each no-hit state there are at most (t) possible inverse changes. Counting these transitions proves the inequality, including when further pins make some inverse changes impossible.

In particular fix an oriented start of two consecutive edges and condition on their colors. To follow their alternating simple path, at each interior step consider only edges to still-unvisited vertices. A specified successful prefix pins just the displayed edges: properness determines its continuation uniquely whenever it exists. Thus each of the (2k-3) intermediate steps has conditional success probability at most (d/(A-1+d)), and a specified closing edge has probability at most (1/A). Consequently in this uniform static law the probability of a cycle of length (2k) with the given oriented start is at most

\[
 \frac1A\left(\frac d{A-1+d}\right)^{2k-3}.
\]

The base is at most (1/(1+\gamma)) when (Q\ge(2+\gamma)d+1). The argument uses reversible changes among equally weighted colorings. A sequential greedy run already gives a different law on a three-edge path: coloring the two end edges first makes their colors equal with probability (1/Q); under the uniform full proper law the probability is (1/(Q-1)), by counting the middle edge's choices. Earlier successful validations can further change the distribution. A next-round proof using the smaller factor would need a resampling rule and a prefix estimate preserving a suitable switching argument across successive calls, and would still have to pay for scope positions. These are concrete missing steps before either the static bound or the analytic threshold could imply a universal record.

**How much further the ordered method would have to move.** Even if the static estimate extended across all validation phases, its ordered-tree threshold is between 3.24675 and 3.24677. Indeed, put \(t=1/(1+\gamma)\). The putative charges would be \(t^{h-1}/\gamma\) after summing the distinguished successor. The plane root sum \(Y\) including the leaf has a finite supersolution precisely when, for some \(t<y=tY<1\),

\[
 D(y)=\gamma(y-t)(1-y^2)-y^4\ge0.
\]

The script certifies opposite signs for the maximum at the stated endpoints by rational tests and \(-D''(y)\ge4\gamma t+12t^2\) on the full interval. Individual charges decrease with \(\gamma\). If one could *also* improve the closing charge from \(1/\gamma\) to \(t\), the charges would be \(t^h\). The exact plane threshold would then be **3**: the necessary and sufficient condition becomes \(t\le\max_{0<y<1} y(1-y^2)/(1-y^2+y^4)=1/2\). Indeed the gap in twice the numerator versus the denominator is \((y^2+y-1)^2\), with equality at the positive zero. This quantifies separately what a continuation improvement, a closing improvement, and a reduction of the slot cost can buy. No repeated-phase or improved-closing estimate is assumed in the graph results of this report.

## Reproduction

Run `python3 r1_cert.py` and `python3 r1_stress.py` in this folder with assertions enabled. Both use the standard library only. The first certifies the two generating-function thresholds and the scalar inequalities. The second explicitly enumerates all unordered trees through 30 vertices, compares their size and internal-node counts with both dynamic programs, enumerates legal partial colorings of (K_4), replays all 625 branch strings at depth four, checks the sibling and direction counterexamples, checks fixed-schedule rank for 1,728 overlapping schedules, and sums exact validation probabilities on a hexagon. It also checks the switching inequality in all indicated pinned (K_4) fibers. The proofs above cover arbitrary (r), tree size, degree and palette in their specified domains. The finite computations certify their stated instances.
