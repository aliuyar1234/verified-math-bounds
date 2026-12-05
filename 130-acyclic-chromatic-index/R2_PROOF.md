# Track 130, round 2 — acyclic edge coloring

**No new universal record was established.** There is an explicit counterexample to the last-assignment probability assertion in GKPT Lemma 4, used in its corrected proof of Lemma 5. FLM Lemma 4.5 imports that proof. A separate six-edge example directly contradicts FLM’s printed coupling inequality (4.7). The numerical success bounds in Lemmas 5 and 4.5 and the two graph-coloring theorems remain unresolved by this audit.

The elementary counting argument gives a genuine bound below 3.569 when the maximum number of common neighbors of two vertices is at most $d/5$, where $d=\Delta-1$. It gives the known coefficient 4 without that restriction. The proposed full switching model has an ideal coefficient between 3.32456792 and 3.32456793. Its path estimate is unproved.

The public problem page lists 3.142 for KLS and 3.569 for FLM. Round 1 gave a counterexample to the KLS witness count. A defective proof does not decide the truth of its theorem or change the public listing. [Problem 55a](https://teorth.github.io/optimizationproblems/constants/55a.html) · [KLS v1](https://arxiv.org/abs/2602.14859v1)

## 1. Audit of GKPT Lemma 5 and FLM Lemma 4.5

GKPT v9 identifies itself as the correction of Lemma 5. In its notation, $\operatorname{CA}(s,c,e)$ means that edge $e$ has color $c$ at the beginning of phase $s$. Its assignment time is the *last* write to that edge before the phase. Definition 3 allows conditioning on a conjunction of color-assignment events at strictly earlier times. Lemma 4 asserts a probability at most $1/(\gamma d+1)$ for an ordinary specified color under such conditioning. A fresh draw at a chosen chronological instant has this bound. The last write can be selected by subsequent decisions that depend on the result of earlier draws. [GKPT v9, Definitions 2–3 and Lemmas 4–5](https://arxiv.org/abs/1407.5374v9) · [FLM, §4](https://arxiv.org/abs/1912.04436)

### A 17-edge counterexample to the last-write estimate

Use the union of two octagons, written in cyclic vertex order,

\[
 D=(0,1,2,3,4,5,6,7),\qquad T=(0,1,2,8,9,10,11,12),
\]

and add edges $\{8,11\},\{9,13\},\{10,14\}$. Set $e=\{9,10\}$. The graph has maximum degree 3. Number the ten colors 0 through 9 (shift every label by one in FLM, which reserves 0 for an uncolored edge) and use $\gamma=5/2$. Thus $d=2$ and $A=\gamma d+1=6$. The first input asks for an octagon starting with $\{0,1\},\{1,2\}$. Orient both octagons in the displayed direction and choose $D$ as the predetermined fallback. For the second input use two consecutive edges internal to the private path of $D$, for example $\{3,4\},\{4,5\}$, with length eight. Its only eligible octagon is $D$, so the edge under observation is outside that cycle altogether.

Put $e$ last in the initial order. Let $J$ prescribe the following initial assignments to every other edge.

- Give the edges of $T$ alternately 0 and 1 starting with 0, omitting $e$.
- Give the six private edges of $D$ alternately 2 and 3, starting at vertex 2 with 2.
- Give the chord color 4 and the pendant edges at 9 and 10 colors 2 and 3, respectively.

Take the edges of $T-e$ in displayed order, then the private edges of $D$, the chord, the two pendants, and finally $e$. The prescribed partial coloring is proper, with no bichromatic square. Every prescribed color is among the first six legal choices whenever it is assigned, since its label is at most 4. Thus $J$ has positive probability both under GKPT's uniform choice from all legal colors and FLM's initial choice among the first six. Every literal in $J$ is a phase-1 CA event. Its time is strictly earlier than either possible last-write time for $e$ at phase 2.

Under $J$, the legal colors for $e$ are exactly $\{0,5,6,7,8,9\}$. Colors 1, 2 and 3 conflict at an endpoint. Color 4 closes the unique square $(8,9,10,11)$. The two octagons through the specified start are exactly $D,T$. The chord gives a shorter route. The default octagon is always multicolored, and $T$ is bichromatic precisely when the initial draw on $e$ is 0.

If the initial draw is 5, the validator recolors $D$. Edge $e$ keeps 5. This already contributes exactly $1/6$ to $\Pr(\operatorname{CA}(2,5,e)\mid J)$. If the initial draw is 0, the validator recolors $T$. There is positive probability that every earlier recoloring retains its old color and the final one changes $e$ to 5. The two events are disjoint. In GKPT Figure 3 the conditional probability of their union is exactly

\[
 \frac{8429569}{50577408}>\frac16.
\]

The second event also occurs in FLM's validator, which leaves the first two edges of $T$ as seeds. With its printed all-legal recoloring policy the analogous lower bound is $131713/790272>1/6$. Both fractions are computed by multiplying the reciprocals of the actual legal-set sizes along the one specified recoloring trajectory. Other trajectories can only increase the probability.

This contradicts GKPT Lemma 4 with exactly the type of anterior conditional in its statement. The validator continues through its prescribed phases after setting its success flag to false, as Figure 3 specifies. That detail matters: one of the two branches uses the fallback. The example alone does not contradict a separate estimate limited to jointly successful validation histories.

### What happens inside the corrected proof of Lemma 5

There are two further problems at the step from the chronological draw bound to equations (3)–(5).

1. **The proposed cycle can fail to exist.** Take a hexagon $(0,1,2,3,4,5)$ with colors $(0,1,2,3,2,3)$ in order. Add a pendant edge $\{2,6\}$ of color 0. For the first two displayed edges as pivots, the unique continuation at 2 in the first pivot color goes to the leaf. The rule immediately before (3) requires that edge whenever it exists. No cycle contains it. This legal coloring has positive probability, for instance with the ten-color palette above. The validator's fallback cycle exists, but it does not satisfy the rule used to define the random variable. A cemetery value could define a failed walk. It would still leave the conditional-probability argument to prove.
2. **Candidate misses can concern the very same future draw.** The following example permits both hits on actual successful validation branches. Use hexagons $(0,1,2,4,5,3)$ and $(0,1,2,6,7,3)$. Color $\{1,2\},\{0,3\}$ with 0. Color the three private edges between 2 and 3 with $(1,0,1)$ in one branch and $(2,0,2)$ in the other. Put two pendant edges at 0 of colors 3 and 4, two at 1 of colors 5 and 6, and the chord $\{2,3\}$ of color 7. Color the pivot $\{0,1\}$ last, with 14 colors and $\Delta=4$. Exactly eight colors are legal: 1, 2, and 8 through 13. The two candidate edges at 2 have already received 1 and 2. Condition on this positive-probability chronological prefix. The first candidate matches with probability $1/8$. Once that match fails, the second matches with probability $1/7>1/8$. Both matches close the appropriate hexagon. In the early-edge convention, both comparisons query the late pivot. The first miss is information *about* that draw. It is not information available before it. This disproves the asserted anteriority justification even on a prefix admitting both successful branches. It does not assert that the same strict inequality persists after averaging over prefixes to obtain the exact conditioning event of (5).

### FLM’s printed coupling inequality fails on one hexagon

FLM's main algorithm recolors using the first $A$ legal colors. Its ColorVal line 3 recolors uniformly from *all* legal colors. For an exact violation of (4.7), take $C_6$, process its edges in cyclic order, and use $\gamma=1$, hence four colors and $A=2$. There is just one cycle. The first two edges are its seeds whenever it is bichromatic initially, and they stay the seeds after a successful repeat. Choose the valuation input to be twice the triple for the last edge of the order, with its prescribed successor in the hexagon. In every two-call main execution this largest edge is the pivot of both calls. The unique forest for such executions has this valuation input.

The first two initial choices fix the target alternating colors. On the successful trajectory, each subsequent target is among the first two legal colors. Indeed the first seed color is 0 or 1, and the second is one of the first two different from it. At each subsequent assignment on that trajectory, the already colored neighbors exclude just the opposite seed hue. Thus the initial bichromatic probability is $2^{-4}=1/16$, and from any such state the main recoloring retains bichromaticity with probability $1/16$ again. The same calculation holds on every repeat. The main probability of exactly two calls is

\[
 (1/16)^2(1-1/16)=15/4096.
\]

ColorVal has the same initial law. During its recoloring all three hues different from the opposite seed hue are legal on each step of the trajectory preserving bichromaticity. It consequently succeeds on both checks with probability $(1/16)3^{-4}=1/1296$. Inequality (4.7) asserts $15/4096\le1/1296$, which is false. Matching the two recoloring rules fixes this particular mismatch. It leaves the proof of (4.5) to supply independently.

**Audit verdict.** GKPT's corrected proof does not justify Lemma 5. FLM Lemma 4.5 appeals to that proof and uniqueness of the alternating continuation. Uniqueness does not resolve the time conditioning, and the same last-write example works under FLM's seed convention. FLM (4.7) additionally fails numerically as printed. None of the examples violates the displayed success bound (4.5) itself or a graph-coloring bound.

## 2. A counting theorem with an explicit structural bound

For a finite simple graph of maximum degree $\Delta\ge2$ put $d=\Delta-1$. Define

\[
 m=\min\!\left(d,\max_{x\ne y}|N(x)\cap N(y)|\right).
\]

For *every* real $b>1$ and every assignment of finite lists of size at least

\[
 Q=\left\lceil 2d+bd+\frac{m}{b(b^2-1)}\right\rceil,
 \tag{1}
\]

there is an acyclic proper edge coloring from the lists. In fact, if $Z(H)$ counts such colorings on an edge subgraph with the inherited lists, then $Z(H)\ge bd\,Z(H-e)$ for every $e\in E(H)$. This is a cycle-count refinement of the standard counting argument. No priority claim is made for the restricted bound. [Wanless and Wood, counting framework](https://arxiv.org/abs/2008.00775) · [Esperet and Parreau, universal coefficient 4](https://arxiv.org/abs/1206.1535)

**Proof.** Write $\beta=bd$. Induct on the number of edges of $H$; the empty graph has one coloring. Fix $e=uv$. For a coloring of $H-e$ write $A_u,A_v$ for the incident color sets. At most $|A_u|+|A_v|-|A_u\cap A_v|$ choices are lost to improperness. A new bichromatic square must use a common color on its two edges incident to $e$. For each such color the two far endpoints are determined. By simplicity at most one edge joins them and therefore at most one extra color is lost. At least $Q-2d$ choices per coloring avoid both defects.

Fix a simple cycle $C$ of length $2k\ge6$ through $e$. Among pairs (coloring of $H-e$, proposed color on $e$), count those for which it becomes a bichromatic cycle in a proper extension. Keep two adjacent edges of $C-e$. Erase the other $2k-3$ edges of $C-e$. The two retained colors, in their known positions, uniquely prescribe the deleted colors and the trial color of $e$. All edges off this fixed cycle are retained. The resulting map is injective into the acyclic list colorings of the smaller graph. Applying the induction hypothesis to the successive deletions from $H-e$ bounds the count by $Z(H-e)\beta^{-(2k-3)}$. This is an upper bound even when a reconstruction fails a list constraint.

To count these cycles, start at $u$ and follow $C-e$ towards $v$. Choose the first $2k-3$ edges in at most $d^{2k-3}$ ways: $e$ is unavailable initially, and immediate reversal is unavailable thereafter. The final two edges run through a common neighbor of the current vertex and $v$. There are at most $m$ choices, since immediate reversal is still disallowed. Every cycle determines its unique such traversal. Summing the upper bounds, allowing repeated charges for a bad pair, gives

\[
 \frac{Z(H)}{Z(H-e)}\ \ge\ Q-2d-m\sum_{k\ge3}b^{-(2k-3)}
 =Q-2d-\frac{m}{b(b^2-1)}\ \ge\ bd.
\]

All denominators are positive by induction. This proves (1).

For all finite simple graphs use $m\le d$. The minimum of the resulting scalar function is exactly 4 since, for $b>1$,

\[
 2+b+\frac1{b(b^2-1)}-4=\frac{(b^2-b-1)^2}{b(b^2-1)}.
\]

Equality holds at $b=(1+\sqrt5)/2$. Thus the explicit unrestricted bound proved here is $4(\Delta-1)$ for $\Delta\ge2$. For $\Delta=1$ one color suffices, and for an edgeless graph zero colors suffice.

Two specific consequences of (1) are

- If $m\le d/5$, choose $b=4/3$. Then $\chi'_a(G)\le\lceil(1481/420)d\rceil$, with coefficient below 3.527.
- If $m\le d/100$, choose $b=27/25$. Then $\chi'_a(G)\le\lceil(880489/280800)d\rceil$, with coefficient below 3.142.

More generally, $m\ge1$ when $\Delta\ge2$. Taking $b=1+\sqrt{m/(2d)}$ and using $b(b^2-1)\ge2(b-1)$ gives the simple bound $\lceil 3d+\sqrt{2dm}\rceil$. In particular the asymptotic coefficient is at most 3 on graph families with $m=o(d)$.

In complete bipartite $K_{d+1,d+1}$, $m=d$. For every fixed $k$ the number of cycles of length $2k$ through one edge is $(d)_{k-1}^2$, where the subscript denotes a falling factorial. Indeed one orders $k-1$ additional vertices in each part. Dividing by $d^{2k-2}$ gives a limit of 1 as $d\to\infty$. Improving the structural cycle count uniformly by a fixed factor for a fixed length cannot close the unrestricted gap.

## 3. What the star switching inequalities prove

Let $Z=Z(H;L)>0$, let $B$ be $t\ge1$ edges at a vertex, and fix a color $c$. Write $X_f$ for the number of colorings with $f=c$, $X=\sum_{f\in B}X_f$ and $U=Z-X$. The sum is disjoint by properness. In $H-f$ let $P_f$ count colorings in which $B-f$ misses $c$, and put $R_f=Z(H-f;L)-P_f$.

**Switching without a list change.** Deletion injects the $X_f$ colorings into the $P_f$ colorings. Every coloring counted in $X-X_f$ restricts to one counted in $R_f$. If each such restriction has at most $M$ extensions and $Z\ge\beta Z(H-f;L)$ for every $f\in B$, then

\[
 X_f+\frac{X-X_f}{M}\le P_f+R_f\le\frac Z\beta,
 \qquad \frac XZ\le\frac{tM}{\beta(M+t-1)}. \tag{2}
\]

With a common palette of size $Q$, one may use $M=Q-(t-1)$. The other $t-1$ edges use distinct colors. For arbitrary lists of size $Q$ drawn from a larger universe, those colors need not belong to $L(f)$ and this choice of $M$ needs separate justification. For a common palette and a **fixed** target in the unconditioned uniform law, color permutation gives the stronger identity $X/Z=t/Q$. The difficulty begins when a target is read from the traversal or a prefix is prescribed.

**Switching with a list change.** For each $f$, form $L_f$ by forbidding $c$ on $B-f$ only. Then $Z(H;L_f)=U+X_f$ and $Z(H-f;L_f)=P_f$. If the extension ratio is at least $\beta>1$ on *these particular instances*, then

\[
 U+X_f\ge\beta P_f\ge\beta X_f,
 \qquad \frac XZ\le\frac{t}{\beta-1+t}. \tag{3}
\]

This implication is exact. For example, (1) with a one-color margin supplies its hypothesis for the modified lists. Both (2) and (3) also hold inside any feasible pinned family disjoint from $B$ **if the indicated extension ratios hold inside that family**. The combinatorial maps preserve pins; the needed lower bounds on their fiber sizes are additional hypotheses.

**Two obstructions to iterating (3).**

- Pin one edge of a hexagon to 0 with four available colors. Deleting it and removing 0 from the lists of its two neighbors leaves 183 properly colored five-edge paths. Exactly three, alternating $j,0,j,0,j$ for $j=1,2,3$, close a bichromatic cycle on restoration. The true pinned fiber has size 180. Even a single-edge prefix retains constraints beyond its two endpoint lists.
- An extension theorem quantified over *every* feasible pinned boundary cannot retain the unconditioned ratio. For $d=3,Q=12$, give $u$ and $v$ three spokes each, with their paired spokes $ux_i,vy_i$ of color $i$ for $i=0,1,2$. Between $x_i$ and $y_i$ put respectively 3, 3 and 2 internally disjoint paths of length three. Color each such path $(j,i,j)$, using a distinct $j$ from 3 through 10. The partial coloring is proper. A cycle using two routes within one group uses at least three colors. A cycle crossing between groups uses two different spoke colors and at least one route color. Adding $uv$ in a spoke color violates properness and adding it in any route color closes a bichromatic hexagon. The sole extension uses 11. The fully pinned boundary is feasible even on the full graph, but its extension ratio and its probability of hitting 11 on $uv$ are both 1. This refutes arbitrary pinning, while leaving open an invariant specialized to a single alternating path.

There is a useful exact exception. Fix the two different colors of two specified adjacent edges in an ordinary common-palette instance. The uniform count in that fiber is $Z/[Q(Q-1)]$, by permutation of the color names. The same divisor applies after deleting another edge. Therefore any unconditioned extension ratio transfers exactly to these **first two pins**. The third edge of an alternating prefix imposes an equality between two nonadjacent edges, and this symmetry argument no longer evaluates the fiber ratio.

### Shared colors and resampling

The estimate $\mathbb E|A_u\cap A_v|\le d^2/Q$ would already fail on $C_4-e$. This graph is a three-edge path and $d=1$. Under its uniform proper, hence acyclic, coloring, the two end edges coincide with probability $1/(Q-1)>1/Q$. At both ends of a double star with the center edge absent one obtains $d^2/Q$ by independence. These examples separate the identity on the disconnected graph from a general estimate. They do not determine the worst possible asymptotic overlap. For fixed $s=|A_u\cap A_v|$, the $s$ rebate for properness can all be consumed by squares. A uniform improvement needs a joint bound on the unused rebate and the number of long alternating paths.

A static heat-bath estimate also needs a transfer argument for a sequence of checks. For an explicit failure of invariance, begin with a uniform proper coloring of $C_6$ using four colors. Recolor a chosen edge uniformly from its legal colors only if the cycle is bichromatic. The initial bichromatic mass is $1/61$ (12 of 732 proper colorings). In each of these 12 states exactly one of three choices preserves bichromaticity, with no incoming transition from the other states. The new mass is $1/183$. This does not model every validator; it shows why stationarity for a fixed unconditional heat-bath move cannot by itself justify a state-dependent repair. In the independent uniform edge-color product space, the elementary two-variable clique-cover criterion for an equality event gives $1/Q\le x/(1+2dx)^2$ in a regular graph. Its right side is at most $1/(8d)$. This particular cluster-expansion certificate loses even before adding the cycle constraints. It does not impose a limitation on other dependency graphs, atomic events or reference measures.

## 4. Exact Bottleneck / Tight Ray for R3

**The base case for the proposed finite hierarchy.** If level 0 is supplied by the unrestricted calculation in §2, then $Q_0\ge4d$ is necessary for that *certificate* for any $b>1$. For any fixed $K$, $Q_0+K$ still has limiting coefficient at least 4. Proving better extension ratios higher up at that larger palette does not establish a coloring at a smaller palette. Starting from a different theorem at a smaller $Q_0$ would change this conclusion about initialization. In particular a graph-existence theorem alone gives no uniform edge-deletion ratio for all list assignments.

**Exact scalar targets.** In the proposed traversal calculation there are at most $d^2$ choices for two starting edges, $2k-4$ continuation steps, and one specified closing edge. If each continuation had a valid conditional factor $t<1$ and the closing edge a factor $1/(bd)$ under the required pins, the loss summed over lengths would be at most

\[
 \frac d b\sum_{k\ge3}t^{2k-4}=\frac d b\frac{t^2}{1-t^2}.
\]

1. With $t=1/(1+b)$ the ideal coefficient is $F(b)=2+b+1/[b^2(b+2)]$ for $b>0$. Its derivative has the sign of $b^3(b+2)^2-3b-4$. The quotient $b^3(b+2)^2/(3b+4)$ increases strictly from zero to infinity. Thus there is exactly one minimizer. Rational bisection and outward bounds for the decreasing reciprocal term give

   \[
   0.92515357<b_*<0.92515358,\qquad
   3.32456792< F(b_*)<3.32456793.
   \]

   This corrects the suggested numerical optimum and identifies the limit of this model. It neither reaches 3.142 nor provides an initialization at $b_*<1$ for the baseline geometric series.

2. Even **granting** fully iterable version (2), its worst-case common-palette input $M=Q-(t_{\rm star}-1)$ at $t_{\rm star}=d$ gives continuation factor $a/b$ in the large-degree limit, where $a=1-1/c$ and $Q/d\to c$. The scalar feasibility condition is now

   \[
   a<b<c-2,\qquad 2+b+\frac{a^2}{b(b^2-a^2)}\le c.
   \]

   Its threshold lies strictly between **3.64824317 and 3.64824318**, already above 3.569. To see the ray property put $b=(c-2)y$. The condition becomes $(c-2)^2y(1-y)[((c-2)/a)^2y^2-1]\ge1$ for some $0<y<1$. Both $c-2$ and $(c-2)/a=(c-1)-1/(c-1)$ increase for $c>2$. At the upper endpoint the verifier gives a rational feasible $b$. At the lower one, $b\mapsto a^2/[b(b^2-a^2)]$ is strictly convex for $b>a$ by its geometric series of positive multiples of $b^{-3},b^{-5},\ldots$. The verifier brackets its linear-plus-reciprocal minimum by derivative signs and bounds the function throughout that bracket from below with a rational tangent. This is a restriction on that choice of $M$ and that scalar model only.

**A different target that avoids all time conditioning.** Fix any full acyclic coloring of $G-w$. For each neighbor $x$ of $w$ make a part whose options $(x,a)$ are the colors $a$ absent at $x$. Two options in different parts conflict if their colors agree. For different colors $a,b$, add a conflict between $(x,a)$ and $(y,b)$ exactly when $G-w$ has an alternating path from $x$ to $y$ starting with $b$ and ending with $a$. A selection of one option per part with no conflict is exactly an acyclic extension to $w$. Indeed any new bichromatic cycle must traverse two edges of the new star, and removing these two edges gives precisely the path in the definition. For fixed $(x,a)$, each $b$ already present at $x$ determines at most one such $y$: the subgraph on $a,b$ is a linear forest and $a$ is missing at $x$. Thus each option has at most $d$ different-color conflicts, as well as at most $d$ same-color conflicts. Every part has size at least $Q-d$. A theorem guaranteeing an independent transversal at part size below $2.569d$ **for these particular conflict graphs** would give the requested improvement by deleting and restoring vertices. Different-color conflicts may concentrate in one opposing part. No such transversal theorem is assumed here. The exact enumeration tests both directions of the reduction by counting all extensions on $K_4$ and $K_{3,3}$.

## 5. Reproduction and limits of the checks

Run `python3 -B r2_cert.py` and `python3 -B r2_stress.py` in this directory, with assertions enabled. Both use the Python standard library. The stress script imports the graph and cycle helpers in the existing `r1_stress.py`. Neither script samples colorings. The universal claims in §2 and the switching implications in §3 follow from their proofs, independently of these finite tests.

The stress script enumerates both sides of FLM (4.7) on the hexagon and checks both validator policies on the 17-edge graph, the two late-pivot alternatives, every target in two $K_4$ list instances, all edge-deletion steps on the 64 edge subsets of $K_4$ with eight colors and on the 64 edge subsets of $C_6$ with unequal four-color lists, fixed-cycle erasure on $C_6,C_8$, the pinned boundary, endpoint overlap and the heat-bath example. The exact unrestricted coloring counts below use labeled colors.

| Graph | Colors | Full graph | One indicated edge deleted |
|---|---:|---:|---:|
| $K_4$ | 5 | 360 | 360 |
| $K_{3,3}$ | 5 | 12,960 | 9,840 |
| Petersen | 4 | 44,160 | 49,728 |
| Double star | 6 | 2,400 | 900 |
| $K_4$ with attached tree | 5 | 103,680 | 103,680 |
| 42-edge petal ring | 3 | 63,751,506 | 204,759,594 |
| 42-edge petal ring | 4 | 139,311,207,855,943,680 | 141,055,460,714,418,816 |

For the petal ring the exact transfer computation enumerates every local coloring, with a state consisting of the connector color and the set of unordered hue pairs that can traverse *every block processed so far*. Each block consists of one direct edge in parallel with a length-five path. Local properness and the petal hexagon are checked there. A nonlocal cycle chooses exactly one route in each block and goes around the ring. Hence it is bichromatic precisely when at least one hue pair survives all six blocks, including the connectors. Only the empty surviving set is accepted after closing the ring. Fixing the starting connector color introduces the exact orbit factor $Q$. Removing one direct edge removes its route and its local hexagon. A separate direct coloring enumeration agrees with this transfer method on two-block rings with length-three detours, before and after the same deletion, for both three and four colors.

There is also a second, independent computation for the full six-block ring. Every route across a block has odd length, so in any alternating global circuit the incoming and outgoing connectors have the same color. Fix that common color. A block supports at most two partner colors, one from its direct edge and one from an alternating detour. Inclusion–exclusion for the partner colors therefore stops at pairs. The count before subtracting those global circuits is the trace of the product of connector transfer matrices, each of which has constant diagonal and constant off-diagonal entries by color symmetry. The script calculates that trace on the constant-vector subspace and its orthogonal complement. This independent sum gives the same four large-graph counts shown above.
