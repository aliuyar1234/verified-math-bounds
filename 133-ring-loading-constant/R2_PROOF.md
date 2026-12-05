# A quarter-demand bound for ring loading

**Round 2 research manuscript, 4 December 2026.** A parity argument gives a universal upper bound of **$5/4$**. A stronger, instance-dependent bound depends only on the second demand closest in size to half the maximum. A strict universal improvement below $5/4$ remains open in this manuscript.

## 1. Statement

Given finitely many nonnegative real pairs $(u_i,v_i)$, let $d_i=u_i+v_i$, $D=\max_i d_i$, and choose each $z_i$ from $\{-u_i,v_i\}$. Set $S_0=0$ and $S_k=\sum_{i=1}^k z_i$. When $D>0$, let $r_1\ge r_2\ge\cdots$ be the decreasing rearrangement of the numbers $\min(d_i/D,1-d_i/D)$. Use $r_2=0$ for one demand.

**Theorem 1.** Some signing satisfies
$$
 \max_{0\le k\le m}|2S_k-S_m|
 \le D(1+r_2/2)\le 5D/4.
$$
The zero-demand case has score zero. In particular all real instances with $D\le1$ satisfy $C_{95}\le5/4$. Ring loading satisfies $L\le L^*+5D/4$.

For example, the bound is at most $1.24D$ if at most one normalized demand has size in $(0.48,0.52)$. The corresponding intervals for $1.23D$ and $1.20D$ are $(0.46,0.54)$ and $(0.40,0.60)$.

| Result | Universal upper coefficient |
|---|---:|
| Schrijver, Seymour and Winkler | $3/2=1.50$ |
| Skutella | $19/14\approx1.357143$ |
| Däubel | $13/10=1.30$ |
| Round 1 manuscript | $32/25=1.28$ |
| Theorem 1 | $5/4=1.25$ |

The last step saves exactly $3D/100$ over Round 1. The published lower examples at $9/8$ leave a gap of $1/8$. The two manuscript rows are local research results. [Schrijver, Seymour and Winkler](https://epubs.siam.org/doi/abs/10.1137/S0036144599356470), [Skutella](https://arxiv.org/abs/1405.0789), [Däubel](https://epubs.siam.org/doi/abs/10.1137/20M1319395), [exact lower examples](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12).

## 2. Walks and cuts

Normalize $D=1$. A rotation past the first $j$ demands moves them to the end and interchanges their two coordinates. For a signing extend $z_{m+i}=-z_i$. Then $S_{m+i}=S_m-S_i$, and the centered differences after rotation are $2S_{j+k}-S_m$. Their magnitudes have period $m$. Thus the minimum score is invariant.

A strip walk has heights $P_k=P_0+S_k\in[0,1]$. A forward greedy walk begins at any specified $x\in[0,1]$ and always takes a candidate closest to $1/2$. At least one candidate is in the strip because they bracket the current height and differ by at most one. A backward greedy walk works from a specified end using inverse steps. Equal distances may be resolved consistently either way. Coincident choices at a zero demand receive the same label for all walks.

Work on a prefix which may be the entire sequence. Optionally append a single step $z$ at the end. Use $z=0$ when the prefix is the entire sequence. Splice a prefix walk $P$ to another walk $Q$ at time $j$, with $e=P_j-Q_j$. Write $x=P_0$ and $y=Q_{\rm end}$. The centered differences on the two pieces are
$$
 2P_k-x-y-z-e,\qquad 2Q_k-x-y-z+e.
$$
The last cut has the same magnitude as the first. Consequently the score is at most
$$
 1+|x+y+z-1|+|e|. \tag{1}
$$
Taking a single walk gives the same bound with $e=0$.

## 3. Order changes of separated walks

Fix $0\le h\le1/4$. Call a demand small if $d\le2h$, and otherwise large. Assume each large demand satisfies $d\ge1-2h$. Write $N(P)$ for the number of large demands at which $P$ goes up, that is, chooses $+v$.

**Lemma 2.** Suppose $|P_k-Q_k|>h$ at all integer times. For one forward and one backward greedy walk, with arbitrary prescribed anchors, we have
$$
 [P_{\rm end}>Q_{\rm end}]-[P_0>Q_0]=N(P)-N(Q). \tag{2}
$$
The formula also holds for two forward walks if $|P_0-Q_0|\le1-h$.

*Proof.* Equal increments preserve order. At a small step, a reversal between separated endpoints requires $d>2h$, which is impossible. At a large step where the increments differ, rename the walks so $P$ goes up and $Q$ down. Their signed gap changes from $g$ to $g+d$.

First exclude $g\ge0$. If $P$ is forward, its upper-choice output is at most $(1+d)/2$, by comparison with the lower candidate. Hence $g+d\le(1+d)/2$. If $Q$ is forward, its lower-choice output is at least $(1-d)/2$, giving the same inequality. In either case $g\le(1-d)/2\le h$, contrary to separation.

For a mixed pair, $g+d\le0$ is excluded by reversing time and interchanging the walks. The same argument applies because one reversed walk is forward. For two forward walks, $g+d<-h$ would give $g<-(d+h)\le-(1-h)$. The initial signed gap was at least $-(1-h)$. Consider the first earlier transition taking it below $-(1-h)$. The first walk must go down and the second up. The upper increment is preferred below a common threshold, and the lower above, so the preceding signed gap $s$ is nonnegative. Now $s-d'<-(1-h)$ with $d'\le1$ gives $s<h$, again contradicting separation. Separation covers equality at zero in all these arguments.

Thus $g<0<g+d$. The order indicator increases by one, exactly the difference of the two large-up indicators. Interchanging the names reverses both signs. Summation gives (2). ∎

## 4. A chain of prescribed anchors

**Lemma 3.** Fix a final step $z$, put $I_z=[0,1]\cap[-z,1-z]$, and let $P_0^*$ be a forward greedy prefix walk from $a$ to $y$. Suppose
$$
 a,\ b=1-z-y\in I_z,\qquad |a-b|\le1-h.
$$
Under the size hypotheses of Lemma 2, for every positive integer $n$ a direct or singly spliced signing has the bound in (1) at most
$$
 1+h+\frac{|a-b|}{2n}. \tag{3}
$$

*Proof.* Divide $[a,b]$, allowing either orientation, into $n$ equal segments with successive vertices $a_0=a,\ldots,a_n=b$. Let $F_i$ be a forward greedy walk starting at $a_i$, using $F_0=P_0^*$. For segment $i=0,\ldots,n-1$, let $B_i$ be a backward greedy walk ending at $1-z-(a_i+a_{i+1})/2$. All prescribed heights lie in the strip by the definition of $I_z$.

Set $\epsilon=|a-b|/(2n)$. For each walk $V$, write $x_V=V_0$, $q_V=1-z-V_{\rm end}$, and $s_V=[q_V>x_V]$. If no direct test succeeds, $|q_V-x_V|>h+\epsilon$ for every walk.

Consider an **ordered** pair $(P,Q)$ with $|x_Q-q_P|\le\epsilon$. If its walks ever come within $h$, (1) gives (3) by taking $Q$ first (splicing $Q$ into $P$). Otherwise, when Lemma 2 applies, the start order indicator is $1-s_P$ and the end order indicator is $s_Q$. Indeed $x_Q$ is within $\epsilon$ of $q_P$, while the direct failures separate $x_P$ from $q_P$ and $x_Q$ from $q_Q$ by more than $\epsilon$. Also $P_{\rm end}>Q_{\rm end}$ is equivalent to $q_Q>q_P$. Formula (2) gives
$$
 N(P)-N(Q)=s_P+s_Q-1.
$$
The two integers $N(P)+s_P$ and $N(Q)+s_Q$ therefore have **opposite parity**.

Apply this to both ordered pairs $(B_i,F_i)$ and $(B_i,F_{i+1})$. Their anchor errors are at most $\epsilon$, and they are mixed pairs. Under failure, consecutive $F_i,F_{i+1}$ must have the same parity. Thus $F_0,F_n$ have the same parity. But the ordered pair $(F_0,F_n)$ has **zero** anchor error since $x_{F_n}=q_{F_0}=b$. Its start gap is $|a-b|\le1-h$, so Lemma 2 applies to this forward pair and forces opposite parity. If $a=b$, the starting walk already passes the direct test. This proves (3). ∎

Only $2n+1$ walks occur, irrespective of sequence length. The absolute bound $1+h+1/(2n)$ follows immediately. Taking $n\to\infty$ gives $1+h$ because a fixed length-$m$ input has finitely many signings and its minimum score is attained. There is no assumption of continuity of a greedy endpoint in its anchor.

## 5. Removing the most exceptional demand

Set $h=r_2/2$. If every size already belongs to $[0,2h]\cup[1-2h,1]$, apply Lemma 3 to the full sequence with $z=0$ and $a=1/2$. Then $b=1-y\in[0,1]$ and $|a-b|\le1/2\le1-h$.

Otherwise exactly one demand is exceptional. Rotate it to the last position, write it as $(u,v)$, and let $d=u+v\in(2h,1-2h)$. Choose
$$
 a\in[u,1-v]\cap[h,1-h].
$$
The intervals intersect since $u+v\le1$, $u,v\le1-2h$, and $h\le1/4$. Make one forward greedy prefix walk starting at $a$ and let $y$ be its endpoint.

* If $y\le1-v$, take $z=v$. Then $I_z=[0,1-v]$ contains both $a$ and $1-v-y$.
* If $y>1-v$, then $y\ge u$. Take $z=-u$. Now $I_z=[u,1]$ contains both $a$ and $1+u-y$.

In either case $b=1-z-y\in[0,1]$, so $a\in[h,1-h]$ ensures $|a-b|\le1-h$. Apply Lemma 3 and take the limit. This proves Theorem 1, including an empty prefix. It also proves the small-$r_1$ bound $1+r_1/2$ by using the unreserved argument alone.

## 6. Ring loading

Fix any split routing with maximum demand $D$. Temporarily retain already unsplit demands as fixed background. If two remaining demands have edge-disjoint connecting paths, send an equal amount of each from the complementary path to its indicated connecting path until one of the demands becomes unsplit. On an edge of either indicated path, these changes cancel. On all other edges the load decreases. Each such operation eliminates at least one split demand.

The remaining chords cross pairwise. Two chords sharing an endpoint also admit a pair of edge-disjoint connecting paths, so the residual endpoints are distinct. After suppressing non-endpoints there are $2m$ cyclically ordered endpoints and each chord joins opposite endpoints, because every other chord has one endpoint on each side. The same description holds directly for one remaining demand.

Let $u_iD,v_iD$ be the two shares of residual demand $i\leftrightarrow i+m$. Rounding changes the load on its chosen indexed semicircle by $z_iD$ and on the complementary semicircle by $-z_iD$. Starting at the edge before the first endpoint gives change $-S_mD$. Passing endpoint $k\le m$ adds $2z_kD$, so the changes on the first half are $D(2S_k-S_m)$, with negatives on the opposite edges. Restoring the fixed background proves that each original edge load increases by at most $5D/4$. The residual maximum demand can be smaller than $D$, which only improves this upper bound. An optimal split routing now gives $L\le L^*+5D/4$.

## 7. A restricted family below the quarter barrier

**Theorem 4.** Suppose every normalized demand is at most $1/2$ or exactly $1$, with at least one half demand. The score is at most $9/8$. For sizes in $\{0,1/2,1\}$ it is at most $1$.

*Proof.* Use a second strip of width $l=1/2$. A quotient height $a\in[0,l]$ represents two original heights $a,a+l$, indexed by sheets $0,1$. A demand at most $l$ is used unchanged in the quotient. For a full demand, write $u=q_u+ml$ with $q_u\in[0,l]$, $m\in\{0,1\}$, choosing $m=0$ for $u\le l$ and $m=1$ otherwise. Give the quotient demand the pair $(q_u,l-q_u)$.

For any legal quotient step $a\to b$ within this strip, mark $(i,j)$ if the original step can take $a+il$ to $b+jl$. For a small demand the identity permutation is available. If its size is exactly $l$, the other choice differs by exactly $l$, giving a third sheet pair. For a full demand the integer $k=(b-a+u)/l$ belongs to $\{0,1,2\}$. A sheet pair is legal precisely when $k+j-i\in\{0,2\}$. Even $k$ permits the identity and odd $k$ the swap. These statements also hold at strip boundaries.

Any composition of these relations contains a permutation. If any factor contains at least three sheet pairs, so does the composition, by retaining a permutation on each side of that factor. Hence the composition contains a pair with different initial and final sheets.

Use the unreserved construction of Lemma 3 scaled to width $l$ on the quotient. If $h'=\tfrac12\max_i\min(d'_i,l-d'_i)$, it supplies, for each $n$, two quotient pieces with starts and ends $x,y$, and splice gap $e$, satisfying $|x+y-l|+|e|\le h'+l/(2n)$. A direct walk counts as a splice with itself. Compose the sheet relations for the first piece followed by the second, identifying sheet indices across the splice. Exactly one occurrence of every demand is present, in particular at least one half demand. Take a pair of different initial and final sheets $i,j$. The gap at the switch remains $e$. The two lifted pieces individually lie in the original unit strip. Their endpoint sum minus $1$ is $x+y+(i+j)l-1=x+y-l$. Formula (1) gives score at most $1+h'+l/(2n)$. Now $h'\le l/4=1/8$, and $h'=0$ for the three sizes in the statement. Pass to the limit. ∎

Even without a half demand, the entire family with every nonunit size at most $1/2$ admits $19/16$. If all sizes are zero or one, Theorem 1 gives $1$. Otherwise let $d$ be the largest size smaller than one. Theorem 1 gives at most $1+d/2$. Alternatively, increase that demand to size $1/2$ by adding $(1/2-d)/2$ to each share. Theorem 4 applies, and restoring the original size changes every centered difference by at most $(1/2-d)/2$. Use the first bound for $d\le3/8$ and the second for $d\ge3/8$.

**Adjacent medium demands in otherwise unrestricted arcs.** A contiguous block may be replaced by the single pair obtained by summing its shares coordinatewise. Expand a signing of the merged demand by routing all block members in its chosen direction. Every intermediate partial sum is between the two block-end sums, so its absolute centered discrepancy is bounded by the larger endpoint value. Thus every upper bound for the merged list also applies to the original. The same reasoning permits disjoint blocks and a prior signed rotation.

For example, pair any number of consecutive demands in disjoint adjacent pairs with individual sizes in $[99/200,101/200]$. Suppose that, apart from at most one other demand, the unpaired sizes all lie in $[0,9/20]$ or $[11/20,1]$. Then the score is at most **$31/25=1.24$**, even when both highest-ranked demands are exactly one half. Indeed each merged size lies in $[99/100,101/100]$. Use strip width $W=101/100$ and cutoff $2h=23/50$ in the original units. The small merged-list sizes are at most $9/20<2h$, and the large ones are at least $11/20=W-2h$. The argument in Sections 4–5 permits one exception and applies after dividing by $W$ regardless of whether the largest demand equals $W$. It gives $W+h=31/25$. This handles separated pairs of blocks as long as each individual pair is adjacent in the chosen order.

## 8. Exact bottleneck for R3

**Two reserved demands.** Let $P$ run from $x_1$ to $y_1$ on the first arc, and $Q$ from $x_2$ to $y_2$ on the second. For chosen intervening and final steps $z_A,z_B$, set $e=y_1+z_A-x_2$ and $H=x_1+y_2+z_B-1$. The heights relative to the beginning are $P_k-x_1$ and $Q_k-x_1+e$. Their centered differences are $(2P_k-1)-H-e$ and $(2Q_k-1)-H+e$. Thus the full score has upper bound
$$
 1+\max(|H+e|,|H-e|)=1+|H|+|e|. \tag{4}
$$
This includes both end cuts even if one arc is empty. If a legal continuation starts $Q$ at $y_1+z_A$, the term $|e|$ vanishes.

Here is an exact obstruction to proving a uniform strict improvement from these endpoint data alone. Take $z_A,z_B\in\{-1/4,1/4\}$. Give the first arc the hypothetical endpoint relation $y_1=1-x_1$. Give the second the relation $y_2=x_2+1/4\bmod 1$, allowing both representatives at the seam in the closed interval. Both relations offer every starting and ending anchor. Yet
$$
 H+e=x_1+y_1-1+y_2-x_2+z_A+z_B\in 1/4+(1/2)\mathbb Z.
$$
Hence $|H|+|e|\ge1/4$ for every choice, including every exact continuation. Equality occurs at $(x_1,y_1)=(1/2,1/2)$, $(x_2,y_2)=(1/2,3/4)$, $z_A=1/4$, $z_B=-1/4$. The obstruction concerns the estimate (4). A finite arc has finitely many signing lines of slope $+1$, so it cannot realize the entire first relation. The test which takes both arcs to be reflections covers only one particular endpoint assignment.

**First divergence.** Two forward walks which use identical increments preserve their signed start gap exactly. At their first different increment, the gap immediately before that increment still equals the start gap. However, using $P$'s increments up to that time and $Q$'s increments afterwards gives precisely $Q$'s entire signing. Even without naming the divergence, if $s=|x_P-x_Q|$, then
$$
 |x_Q+y_Q+z-1|\le |x_P+y_Q+z-1|+s .
$$
Thus any success of this extra sufficient test is already a direct success for $Q$. The backward proof uses the common suffix and gives the direct signing of the first walk. This holds for every tie convention. In particular these proposed additional pair constraints exclude no bad endpoint assignment that survived the direct test.

**One critical step already defeats a purely local parity repair.** Use a real balanced demand $(u,v)=(1/4,1/4)$. Choose forward transitions starting at $0,1/2$ and backward transitions ending at $0,1$. They are
$$
 (0,1/4),\ (1/2,t),\qquad (1/4,0),\ (3/4,1),\qquad
 t\in\{1/4,3/4\}.
$$
Every forward/backward pair has gaps of at least $1/4$ at both ends. Even the gap obtained by joining the forward starting height to the backward ending height using either possible increment has magnitude at least $1/4$. The four order-reversal bits, with forward walks as rows, are
$$
 \begin{pmatrix}1&0\\0&0\end{pmatrix}.
$$
Their sum is odd. Differences of any four individual vertex labels would sum to zero modulo two around this square. Consequently the order identity cannot be repaired for every mixed pair using independent per-transition labels and a separation threshold below $1/4$. The tie choice $t$ makes no difference. This exact obstruction explains a limitation of the proof. The best actual lower example tested here still has score $9/8$.

## 9. Reproducible checks

Run the following commands in this directory.

~~~sh
python3 -B r2_cert.py
python3 -B r2_cert.py --audit
python3 -B r2_stress.py
~~~

The main argument is analytic. It needs no endpoint box enumeration. The certificate checks 23 affine implications over bounded rational polytopes by enumerating their vertices. Audit mode independently appends the strict negation of the claimed conclusion and checks infeasibility by Fourier–Motzkin elimination. Both use standard-library fractions. The additional checks cover the parity table and odd chain, the affine two-arc splice identities, the two lower limits of the proof methods in Section 8, and the finite sheet relations. The arbitrary-$n$ step in Lemma 3 is an induction along a chain. The finite test of small chain lengths is supplemental.

The stress program exhausts all 1,554 nonempty ordered lists of length at most four over the denominator-two alphabet and checks their true optima. On 3,600 additional adversarial inputs it checks the instance-dependent theorem with a strip decision algorithm and tests the walk lemmas, including unconstrained mixed anchors, first divergence, two-arc splices, exact continuations and ties. It checks 12,146 separated pairs and explicitly builds 900 additional parity-chain witnesses. A further 500 inputs exercise the adjacent-pair bound of $31/25$. Another 1,200 inputs test the half-width results, and 120 near-half inputs of lengths 65 through 513 test Theorem 1. Full signing enumeration reproduces $11/10$ for Skutella, $47/42$ for Yadav, and $9/8$ for both the Makarov and repeated-block Däubel examples. The largest value in a further 1,600 exact local mutations, including the seed, is $9/8$. The concrete tests reuse the Round 1 exact strip and enumeration utilities. The upper-bound proof uses Lemmas 2 and 3. [Yadav's example](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/11), [Makarov and Däubel examples](https://github.com/google-deepmind/alphaevolve_repository_of_problems/issues/12).
