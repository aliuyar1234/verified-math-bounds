# An upper bound for the Schrijver–Seymour–Winkler ring loading constant

**Round 1 research manuscript, 4 December 2026.** This is a computer-assisted proof. The finite computation uses endpoint intervals of greedy walks. Its size is independent of the number of demands.

**Theorem.** For every finite sequence of nonnegative real pairs with $u_i+v_i\le1$, one can choose $z_i\in\{-u_i,v_i\}$ such that, writing $S_k=\sum_{i\le k}z_i$,

$$
\max_{0\le k\le m}|2S_k-S_m|\le 32/25.
$$

Consequently $C_{95}\le32/25=1.28$, improving the published $13/10$ by $1/50$. For the ring loading problem, every split routing can be rounded while increasing each edge load by at most $32D/25$, where $D$ is the largest demand. In particular $L\le L^*+32D/25$. The known lower bound is $9/8$. [Däubel, Theorem 1 and introduction](https://arxiv.org/abs/1904.02119) · [Makarov and Däubel, exact lower-bound examples](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12)

The proof keeps one demand aside. On the other demands it tracks several greedy walks at once. For two walks that always stay apart, the change in their relative order is a difference of two integers, one attached to each walk. Around any cycle of such pairs these differences must sum to zero. A nonzero sum forces two walks close enough to splice. We can then choose how to route the last demand to finish the spliced walk.

## 1. Normalization, rotations, and greedy walks

Put $D=\max_i(u_i+v_i)$. The case $D=0$ is immediate. Otherwise divide all steps by $D$. Multiplying the final bound by $D\le1$ recovers the stated theorem. We work with $D=1$ and put $d_i=u_i+v_i$. A rotation past the first $j$ demands moves them to the end **and exchanges $u_i,v_i$ on the moved demands**. The map on signings sends the moved steps to their negatives. Extend the original step list by $z_{m+i}=-z_i$. Then $S_{m+i}=S_m-S_i$, and the centered differences of the rotated signing are precisely $2S_{j+k}-S_m$, $0\le k\le m$. Their absolute values have period $m$. Negating every step, by exchanging every pair, also preserves the optimum.

For a signed walk $p_k=x+S_k$ starting at $x$ and ending at $y$, discrepancy at cut $k$ is $2p_k-x-y$. In particular a walk in $[0,1]$ has score at most $1+|x+y-1|$. A greedy walk chooses, at each step, the candidate nearest $1/2$. At least one candidate is in $[0,1]$ whenever the input is there, since their distance is at most 1 and the input lies between them. The nearest candidate is therefore in the strip. Ties may be decided either way. The backward rule uses the same construction from a fixed endpoint with inverse steps $+u_i,-v_i$.

Set
$$
\delta=\max_i\min(d_i,1-d_i).
$$
All demands have size in $[0,\delta]\cup[1-\delta,1]$, and a demand of size $\delta$ or $1-\delta$ exists. This classification concerns the **sum** $u_i+v_i$. Rotate a demand attaining the maximum to the last position. Write $d=u_m+v_m$, $t=(v_m-u_m)/2$, so its two steps are $t\pm d/2$. We call the first $m-1$ demands the prefix.

## 2. A splice that keeps both choices for the last demand

Let $P,Q$ be any two prefix walks in $[0,1]$. Write $x=P_0$, $y=Q_{m-1}$, and suppose $e=P_j-Q_j$. Take the steps of $P$ through $j$, the remaining prefix steps of $Q$, and either last step $z$. The resulting signing has score at most
$$
1+|x+y+z-1|+|e|. \tag{1}
$$
Indeed, its actual last height is $y+e+z$. The centered differences on the two prefix pieces are, respectively, $2P_k-x-y-z-e$ and $2Q_k-x-y-z+e$. Both have the bound in (1). The final cut has the same absolute discrepancy as the initial cut. This also proves the direct bound with $P=Q$ and $e=0$. Omitting the reserved demand gives the same splice bound with $z=0$.

For two successive switches with signed mismatches $e_1,e_2$, the three translated pieces have shifts $0,e_1,e_1+e_2$. The three errors in their centered differences are $-(e_1+e_2),e_1-e_2,e_1+e_2$. The largest absolute error is $|e_1|+|e_2|$. Thus a second switch requires information about the pieces' actual extrema to improve this uniform strip estimate. The main proof uses a single switch.

## 3. An integer attached to each greedy walk

Fix $0\le h\le1/4$. Suppose every step has size at most $2h$ or at least $1-2h$. Call the former small and the latter large, assigning any overlap consistently. A greedy walk is proper if its prescribed endpoint lies in $[h/2,1-h/2]$, at the start for a forward walk or at the end for a backward walk. A pair is close if $|P_k-Q_k|\le h$ at some integer time, including either endpoint. Let $N(P)$ count its large steps on which it takes $+v_i$.

**Order identity.** For any two proper greedy walks which are never close,
$$
\mathbf1[P_{\rm end}>Q_{\rm end}]-\mathbf1[P_0>Q_0]=N(P)-N(Q). \tag{2}
$$

To prove this, consider the two walks at a single step. If they choose the same increment, the order is unchanged. For opposite increments at a small step, an order reversal would make the two successive absolute gaps sum to $d_i\le2h$, forcing closeness.

At a large step let $P$ take $+v_i$, $Q$ take $-u_i$. Write $r=P_{i-1}-Q_{i-1}$, so their next difference is $r+d_i$. We show $r<0<r+d_i$. If $r\ge0$, and $P$ is forward, its new height is at most $(1+d_i)/2$, by comparison with the alternative lower height at distance $d_i$. Thus $r\le(1-d_i)/2\le h$. If $Q$ is forward, its new height is at least $(1-d_i)/2$, which gives the same conclusion using $P_i\le1$.

If both are backward and $r>h$, their new gap is greater than $1-h$. Their final prescribed endpoints are at most $1-h$ apart. At the first subsequent step that decreases the signed gap, $P$ takes the downward step and $Q$ the upward one. Immediately before that step their gap $g$ still exceeds $1-h$. In the backward construction, $P$ has chosen the higher predecessor and $Q$ the lower one. The higher predecessor is preferred for inputs below a threshold and the lower one for inputs above it, by comparison of distances to $1/2$. Hence their post-step signed gap is nonpositive. Its magnitude is $d_j-g< h$, since $d_j\le1$. This contradicts separation. Finally, $r+d_i\le0$ is excluded by reversing time and interchanging the two walks, which preserves properness and reduces to the divergent case just considered. This proves the claimed strict reversal. The increment of the order indicator is therefore the difference of the two large-up indicators on each step. Summation gives (2). This local large-step argument is the content of Skutella's Lemma 3. [Skutella, sections 3–4](https://arxiv.org/abs/1405.0789)

In particular, on **any graph** of pairs of walks known to stay apart, the order changes on the directed edges are differences of vertex potentials. They sum to zero on every directed traversal of a cycle, with signs reversed on edges traversed backwards. A contradiction on one cycle suffices even if pairs outside the cycle can meet.

For a five-walk illustration, let $h=1/5$ and reserve steps $z=\pm3/10$. Suppose five proper prefix walks have starting heights $(5,11,17,8,14)/25$ and respective ending heights $1-x_i$. Going around these five positions gives three rises and two falls, reversed at the end. The five order changes in (2) sum to $1$, so some consecutive pair must be close. Consecutive starts differ by $6/25$ or $9/25$. Formula (1) with a suitable last step gives at most $1+1/5+3/50=63/50$. The illustration is conditional on the displayed endpoints. The certificate below handles all possible endpoints.

## 4. The outer ranges without a computer search

Here $h=\delta/2$. Run a backward greedy walk of the prefix ending at $q=(1+d)/2-v_m$. From $q$ both last choices are possible and yield endpoints $(1-d)/2,(1+d)/2$. Both extensions are backward greedy since $|q-1/2|\le d/2$, so that the alternative predecessor $q+d$ or $q-d$ is no nearer to $1/2$. Choose the endpoint closer to $1-x$, where $x$ is the start. By reflection it suffices to treat $0\le x\le1/2$, with chosen end $y=(1+d)/2$. Then $x+y-1\in[-(1-d)/2,d/2]$, giving
$$
1+|x+y-1|\le 3/2-\delta/2. \tag{3}
$$

We also give the three-walk argument for small $\delta$. For a proper greedy walk $A$ from $x$ to $y$, put $s=x+y-1$. Take a forward walk $B$ from $x_b=x-2s/3$, and a backward walk $C$ ending at $y_c=y-2s/3$. Provided the anchors are proper, the score of some signing is at most
$$
1+h+|s|/3. \tag{4}
$$
When $s=0$, take $A$. Otherwise $1-y_c$ is the midpoint of $x,x_b$, and $1-x_b$ is the midpoint of $y,y_c$. If the free endpoint of $C$ lies between the first two points, its direct bound is at most $1+|s|/3$. The same holds for $B$ using the second interval. In the remaining case the circular order of $A,B,C$ reverses. For $s>0$, the start order is cyclically $B,A,C$ and the end order is cyclically $C,A,B$. Both orders reverse for $s<0$. Equation (2) around the triangle precludes this unless two walks are close. Use respectively the splice $B\to A$, $A\to C$, or $B\to C$ for the corresponding close pair. The three endpoint sums minus 1 are $s/3,s/3,-s/3$. This proves (4).

For $0\le\delta\le2/5$, apply this construction to the backward walk ending at $y$ above. Its prescribed endpoint is proper. If $d=1-\delta$ and $x<\delta/4$, the direct bound is at most $1+\delta/2$. For $x\ge\delta/4$, both $x,y$ are proper and each induced anchor is a convex combination of two proper values, namely $x,1-y$ or $y,1-x$. If $d=\delta$, we have $x_b\ge(1-\delta)/3\ge\delta/4$ and $y_c\le(5+\delta)/6\le1-\delta/4$. The other ends follow from $x_b\le1/2\le y_c$. Since $|s|\le(1-\delta)/2$, (4) gives the bound
$$
7/6+\delta/3. \tag{5}
$$
These are the outer estimates of Skutella and Däubel. For the present target, (5) covers $\delta\le17/50$, and (3) covers $\delta\ge11/25$. At $\delta=2/5$ both older estimates give $13/10$. [Däubel, Lemmas 3–6](https://arxiv.org/abs/1904.02119)

## 5. A finite certificate covering real inputs and every sequence length

It remains to consider $17/50\le\delta\le11/25$. Use global reflection to select $t\le0$ and write $\tau=-t$. Work with closed rectangular covers of $(\delta,\tau)$. First partition the delta interval into widths at most $1/100$. On each piece $[l,r]$ consider both $d=\delta,1-\delta$. Cover $0\le\tau\le d_{\max}/2$ by intervals $[a,b]$ of width at most $1/100$, where $d_{\max}=r$ or $1-l$, respectively. Boundary points are included. A rectangle may include additional parameter pairs, which only strengthens the check.

In each rectangle use $h=r/2$, the center diameter $d_0=(l+r)/2$ or its complement, and center offsets $z_\pm=-(a+b)/2\pm d_0/2$. Any corresponding actual last step differs by at most $\eta=(b-a)/2+(r-l)/4$. Changing only that step changes every centered difference by at most $\eta$. The prefix stays exactly as given. Hence it suffices to certify $B=32/25-\eta$ for the two representative offsets. Every prefix demand meets the hypotheses of (2) with this $h$.

For prescribed anchors, construct proper forward and backward greedy walks of the prefix. Each has an endpoint pair $(x,y)$. Suppose that no signing achieves $B$ after appending a representative offset. The following three exclusions then hold.

1. For each walk, $x+y$ is outside the two closed intervals $[2-B-z,B-z]$, one for each representative $z$, by (1) with equal walks. For each fixed anchor we take the closed gaps left by these intervals on the free coordinate in $[0,1]$, then subdivide them into boxes. Including the endpoints of gaps makes this an overestimate of all possible bad endpoints.
2. Given boxes for $P,Q$, form the interval of possible values of $x_P+y_Q$. If it is covered by the union of $[2-B+h-z,B-h-z]$ over the two $z$, the pair must stay farther apart than $h$ at every time. Otherwise (1) constructs a satisfactory signing. The same test applies to $x_Q+y_P$. It suffices that either direction passes. The choice of $z$ can depend on the actual endpoint sum.
3. For each pair certified to stay apart, its start and end intervals must both allow separation strictly greater than $h$. If either does not, discard the combination. If the order at both ends is forced under this separation condition, the two integer potentials must satisfy equation (2). Discard any combination with inconsistent equations.

The computation chooses **one box for every anchor and direction**. The search also admits choices whose free coordinates could come from different inputs. Every actual failing input would nevertheless provide such a choice, and its actual counts of large upward steps would satisfy all retained equations. Excluding every box choice proves the assertion simultaneously for every prefix length, every sequence of step sizes in the stated ranges, and every real splitting of those steps.

Here is the search in pseudocode.

```text
If an anchor has no bad box, certify the rectangle.
Choose an unassigned anchor with the fewest surviving boxes.
For each box at that anchor:
    Add forced potential equations to the selected boxes.
    Discard the choice if they contradict each other or required separation.
    Filter each other domain by temporarily adding each of its boxes.
    Discard the choice if any other domain becomes empty.
    Otherwise recurse on the remaining domains.
Certify only when every choice has been discarded.
A full consistent selection makes this search inconclusive.
```

The Python verifier gives the anchor grids and the exact box subdivisions. A component of the graph stores each potential relative to one additive constant. Inserting a vertex fixes one shift per neighboring component. Two different required shifts for the same component give a contradiction. Components with no connecting edge remain free. A node limit merely abandons an attempted grid. The verifier then tries another grid or partitions the rectangle into two closed children and proves both. It raises an error if any leaf remains unresolved. All interval endpoints, bounds, and comparisons are computed with standard-library `fractions.Fraction`. Potential differences, indices, and counters are integers. The check is reproducible with `python3 -B r1_cert.py`.

**Certification output.** The 510 initial rectangles were covered by 514 certified rectangles. The successful search trees contained 48,396 nodes in total and at most 445 nodes apiece. The verifier returned the following line.

```text
Certified C_95 <= 32/25; 510 initial rectangles; 514 certified rectangles; 48396 search nodes; largest tree 445.
```

The optional `--audit` mode replays every successful tree. It recomputes splice eligibility using the maximum distance to the nearer of the two target sums, attained at an interval endpoint or at the midpoint between targets. For every rejected candidate it rebuilds the graph and checks its integer potentials by traversal. The full replay agreed on all 514 rectangles.

## 6. Consequence for ring loading

Discard already unsplit demands temporarily, retaining their loads as fixed background. If two remaining demands have edge-disjoint connecting paths $P_1,P_2$, move an equal amount of their flow from the complementary paths onto $P_1,P_2$, until one becomes unsplit. On either $P_i$ the two changes cancel, and on the rest both decrease load. Fix the newly unsplit demand and repeat. All remaining split demands are pairwise crossing, so no two share an endpoint. After suppressing non-endpoints there are $2m$ endpoints in cyclic order. Each chord has exactly one endpoint of every other chord on either side and therefore joins opposite endpoints. The same statement with a single residual demand uses its two complementary arcs directly.

Label the residual demands $i\leftrightarrow i+m$. If the clockwise part was $u_iD$ and the other part $v_iD$, rounding changes load by $z_iD$ along the clockwise arc, and by $-z_iD$ along its complement. At the edge after endpoint $k$ the total change is $D(2S_k-S_m)$, and on the opposite edge it is the negative. Restoring all fixed background loads gives the claimed per-edge bound relative to the original split routing. Applying this to an optimal split routing proves $L\le L^*+32D/25$. This is the forward implication used here. Däubel's Lemma 7 also constructs ring instances from lower-bound examples. [Däubel, section 2 and Lemma 7](https://arxiv.org/abs/1904.02119)

## 7. Exact stress tests and lower-bound search

A second program, `python3 -B r1_stress.py`, checks concrete inputs independently of the endpoint-box search. For integer steps and a candidate integer cutoff $A$, store the relation between the doubled starting and current heights in $[-A,A]$. Start on its diagonal, shift the current coordinate by $2v_i$ or $-2u_i$, and clip to the strip at each step. Accept exactly when a reachable pair lies on the opposite diagonal. This accounts for every signing because the required doubled starting height is $-S_m$, an integer in these units. The same translation and clipping over the reals gives the exact relation in the question. A fiber may have gaps, so replacing it by its convex hull can change the answer.

| Construction | Demands | Exact optimum | Minimizing signings |
|---|---:|---:|---:|
| Skutella | 8 | $11/10$ | 22 |
| Däubel, Figure 8 | 7 | $19/18$ | 17 |
| Yadav's exact AlphaEvolve instance | 15 | $47/42$ | 41 |
| Makarov | 14 | $9/8$ | 52 |
| Däubel, repeated six-demand block | 12 | $9/8$ | 32 |

The values in the table were recomputed by full rational enumeration and checked by the strip decision program on both sides of the optimum. The tests include rational members of both eight-demand families in Däubel's Table 2. On 3,600 generated sequences the program checks the single-step and total order identities on separated pairs, the directional splice inequalities on close pairs, the three-walk bound when its anchors are proper, a two-splice bound, the ring edge formula, and feasibility at the claimed upper bound. Independent brute-force optima check the strip program on 600 short cases. A separate exact rational search tested 3,120 mutations at lengths 12 through 24 on the denominator-32 grid, starting from the known $9/8$ examples. Its largest score, including the seeds, was $9/8$. A further 160 runs also found concrete signings within the new bound on inputs of 65, 129, 257, and 513 demands. [Yadav's rational certificate](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/11) · [Makarov's and Däubel's certificates](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12)

## 8. Exact Bottleneck / Tight Instance for R2

**A barrier at $5/4$ for this particular splice test.** Set $\delta=d=1/2$, $h=1/4$, and $z=\pm1/4$. For every anchor $x$ assign the hypothetical endpoint $y=1-x$, in both directions. The direct bound (1) equals $5/4$ for every such pair. At any proposed $B<5/4$, all the intervals in exclusion 2 are empty, since $B-1<h$. Even using the actual separation of two specified endpoints as the splice cost cannot give a strict improvement for this assignment. With anchor difference $s$, the excess above 1 is at least $|s|+\min_\pm|s\pm1/4|\ge1/4$. Thus a continuum of anchors and every cycle equation still leave this endpoint assignment feasible in the abstraction. It is an obstruction to this proof method. No finite sequence realizes this entire reflected graph. For a fixed signing its possible endpoints satisfy $y=x+S_m$, and the reflected line meets each of the finitely many signing lines in at most one point. The certificate uses only the displayed endpoint and separation constraints, which allow the hypothetical assignment.

For a concrete hard **input**, the six pairs $(4,4),(5,11),(12,2),(8,8),(2,12),(11,5)$, repeated twice and divided by 16, have exact optimum $9/8$. This fixes the lower end of the remaining interval. The tests found no input attaining the upper theorem value. To cross the $5/4$ barrier with this approach one would need further information about intermediate heights or more than one reserved demand. A single step can reverse circular order. For $u=v=1/4$, the increasing starts $1/10,9/20,7/10$ go to $7/20,7/10,9/20$. Equation (2) specifies exactly when an order-based argument is available.
