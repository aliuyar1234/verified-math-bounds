# Lifting a bounded schedule to a no-three-in-line set

Write $V=\{0,\ldots,n-1\}^2$. A line means the intersection with $V$ of a Euclidean line determined by two sites. A pair always has distinct endpoints. Write $D(n)$ for the largest size of a subset meeting each line in at most two sites. All logarithms are natural.

**Theorem.** For the full square grid, the table and clock in [the integer verifier](verify_r2.py) give
$$
 \liminf_{n\to\infty}D(n)/n\ge 276992615/177209344>1.56308.
$$
This is a computer-assisted argument pending independent review. The equality of the table mass with the stated rational follows from the integer sum $276992615$ divided by $52^2\cdot65536$. The line sweep gives $6815577/3407872<2$ and the earlier risk enclosure gives at most $49999/50000$. Sections 9–12 convert those checks to the inputs of (1). For a finite-probability proof of (1) one can go directly from §1 and the incidence estimates (5) to Appendix A. The alternative path in §§2–7 addresses the continuous process and the stopping questions in detail.

The distinct upper bound $78246850867/50000000000$ in Appendix B concerns **only** the fixed $52\times52$ all-pivot program. It plays no role in the lower-bound deduction.

This proof makes explicit the local stopping argument in R1. The compensated weights, protected directions, saved weights and corrected products build on [agolkjaoi, revision 99df04b, §§3–4d](https://github.com/agolkjaoi/no-three-in-line-lean/tree/99df04bcec54c1990710e7a7329bef9d997f5b95/docs/paper/481-phase/sections). For a different proof with one trial per site see [Prellberg, Theorem 2](https://arxiv.org/abs/2612.12629). No stochastic lifting result from either paper is assumed in §§1–7. The deterministic order and the two certificates are established in §§9–12 and Appendix B. Appendix A gives a separate, finite proof of the required probabilistic implication.

## 1. Statement

On a deterministic partition of $[0,T]$ into at most $J$ intervals, choose deterministic rates $f_i\in[0,1]$ constant within each interval. The constants $T,J$ are independent of $n$. Locations, types, masks, durations and their order can otherwise depend on $n$. Finitely many values at endpoints are immaterial. Put $F_i(t)=\int_0^t f_i(s)\,ds$. Let $\tau_i$ be the end of the last interval of positive rate, zero for unused sites. Write
$$
 A_L=\frac1n\sum_{i\in L}F_i(T),\qquad
 B_p(u)=\frac1{n^2}\sum_{L\ni p}
  \sum_{\{q,z\}\subseteq L\setminus\{p\}}F_q(u)F_z(u).
$$
Suppose for all sufficiently large $n$ that
$$
 A_L\le K_0<2\quad\text{for every line},\qquad
 B_p(\tau_p)\le r\log n\quad\text{for every used site},\qquad 0\le r<1,
$$
with fixed margins. Then
$$
 \frac{D(n)}n\ \ge\ \frac1{n^2}\sum_i F_i(T)-o(1).
 \tag{1}
$$
This includes arbitrary permutations of finitely many phases, unboundedly large **fixed** partitions, and any fixed residue system. No independence, symmetry or regularity of the spatial masks is assumed. The cases $T=0$ and no used sites are immediate, so in the proof take $T>0$ with at least one used site. The proof does not take a union bound over a number of phases growing with $n$. Section 8 explains a reduction for multiple deposits and a separate criterion for arbitrary site orders.

A direction is an unoriented primitive integer vector up to sign. Its height $h$ is the maximum absolute coordinate. There are $4\varphi(h)\le4h$ directions at height $h$ (four at $h=1$). For $h>1$ choose the major coordinate, the sign of the minor coordinate and its coprime magnitude in $[1,h-1]$. A line contains at most $1+\lfloor(n-1)/h\rfloor=\lceil n/h\rceil\le 2n/h$ sites for $1\le h\le n$. In particular $\sum_{L\ni p}|L|^2=O(n^2\log n)$ uniformly in $p$.

## 2. A finite process

Fix $r<b<d<1$, $0<\alpha<1-d$, $K_0<K<2$ with $K>0$, and $0<\delta<1$. Put $B=n^d$ and take $n\ge2$. Designate all directions of height at most $H$, where $2T/H<\delta/2$, and write $g$ for their number. All remaining lines are ordinary, with $A_L<\delta/2$. These parameters are fixed as $n$ grows. Section 7 specifies the order of choices.

Initially sites are active with weights $w_i=1$. At an active site $q$ select it with intensity $\lambda_q=f_q w_q/n$ and remove it from activity with weight zero. Set $\lambda_q=0$ at inactive sites. Let $N_L$ count selections on a line and $\Lambda_L=\sum_{q\in L}\lambda_q$. On a second selection on any line kill every remaining active site there, giving it weight zero. On a first selection on a designated line halve each remaining active weight there. On a first selection on an ordinary line leave the other weights unchanged. For active $i$, denote the resulting multiplier on selection at $q$ by $J_i(q)$, with $J_i(i)=0$. For $q\ne i$ of positive rate it depends just on $L(i,q)$ and its pre-selection occupancy. Terms with inactive causes are zero and need no multiplier. An active site cannot be on a full line. These rules guarantee legality path by path.

Between selections and retirements evolve active weights, designated clocks $k_L$ (initially zero) and ordinary credits $r_L$ (initially one) by
$$
 \dot w_i=w_i\sum_q\lambda_q(1-J_i(q)),\qquad
 a_L=\frac{2-N_L}{2-k_L},\quad \dot k_L=\Lambda_L/a_L,\qquad
 \dot r_L=-\mathbf1_{N_L=1} r_L\Lambda_L .
$$
Use $a_L$ only for $N_L<2$. Freeze clocks and credits on lines with no active site. For each unordered pair start $\eta_{ij}=1$ and evolve
$$
 -\frac d{dt}\log\eta_{ij}=\kappa_{ij}
 =\sum_{q\notin L(i,j)}\lambda_q\mathbf1_{J_i(q)<1,\ J_j(q)<1}
$$
while both endpoints are active. Otherwise $\kappa_{ij}=0$ forever. Neither clocks, credits nor $\eta$ jump at selections.

A positive retirement saves the current weight and removes the site permanently. Retire active sites at their deadlines, at $w_i=B$, and on each incident line reaching $k_L=K$ or $r_L=1-\delta$. A line threshold retires only that line's active sites. The first $\eta_{ij}=1-n^{-\alpha}$ retires all remaining active sites. All applicable retirements at a time are taken together. Unused sites retire at zero. Death and selection are permanent and save nothing.

**Construction and observation.** Use independent marked Poisson processes per site with intensity $(B/n)\,dt\,du$, $0\le u\le1$, and their completed right-continuous natural filtration. Accept a proposal at $q$ if active and $u<f_q w_q/B$ using pre-event data. Use a predictable version of the deterministic masks. Between events the mode is fixed and the ODE is locally Lipschitz on a neighborhood of its permitted region, with $2-k_L\ge2-K$ and $2-N_L\ge1$ wherever used. All variables remain bounded up to the first boundary, so continuation is possible until then. Advance to the next proposal, phase endpoint or first deterministic boundary of the current flow, whichever comes first. Ignore thresholds on already inactive sites, lines with no active site and frozen pairs. Every effective retirement removes a site. There are finitely many proposals almost surely, finitely many endpoints and at most $n^2$ removals. This constructs a unique process up to null events, with no accumulation of changes. Conditional on the current history the next proposal has a continuous waiting-time law, so ties with a scheduled boundary or deterministic flow hit have probability zero. Simultaneous hits by the flow need no such assertion.

Take the state after all updates as the right-continuous state with left limits. At an event use the geometrical update first, then positive retirements. The **intermediate observation** is just after geometry and before the simultaneous positive retirements at that time, retaining all earlier removals. At time zero it is the all-active initial state. It is measurable at that time. A first hit in a continuous flow segment, with the endpoint tested before retirement, is a stopping time. Indeed the planned first hit on that segment and its scheduled end are determined at its start, and one tests against the next proposal as it arrives, restarting on each intervening event. Tests of the intermediate state at an event use only information through that event. This also constructs a first hit capped by an exit time. No marks after the observation are exposed.

## 3. Saved weights and the pivot law

Let $Z_i$ equal the active weight, continued forever at the saved weight on positive retirement and at zero on death or selection. At an active site the continuous derivative of $Z_i$ plus
$\sum_q\lambda_q w_i(J_i(q)-1)$ vanishes identically. Positive retirement has zero jump in $Z_i$. Thus $Z_i$ is one plus a compensated Poisson integral, a true martingale bounded between zero and $B$. Here and below the compensation formula follows first for predictable step integrands by independent increments and then for bounded predictable integrands by approximation in mean square. All intensities and jump sizes are bounded for fixed $n$. The optional sampling identity for bounded stopping times follows also by approximation from above on finite meshes and right continuity.

Define $d\mathbb P_p=Z_p(T)\,d\mathbb P$. Its density on $\mathcal F_\theta$ is $Z_p(\theta)$ for every stopping time $\theta\le T$. This includes hits involving $p$ itself and its incident lines. The value of $Z_p$ is the same at the intermediate observation and after the positive retirements. Under $\mathbb P_p$ a path on which $p$ is killed or selected has measure zero. Such paths are still counted under the original probability.

Let $E_p$ denote positive retirement at time $\sigma_p<\tau_p$, and set $\sigma_p=\tau_p$ off $E_p$ for the following formula. With $S$ the selected set, compensation and integration give
$$
 \mathbb E|S|=
 \frac1n\sum_p\int_0^T f_p(t)\,\mathbb E[w_p(t)\mathbf1_{p\text{ active}}]dt
 =\frac1n\sum_p\Big(F_p(T)-
 \mathbb E_p[\mathbf1_{E_p}(F_p(T)-F_p(\sigma_p))]\Big).
 \tag{2}
$$
Indeed $\mathbb E Z_p(t)=1$ at every deterministic time. After death or selection $Z_p=0$. After positive retirement the excess of $Z_p$ over the active contribution is precisely the saved $Z_p(T)$. Integrating that excess charges exactly the remaining deterministic intensity, even for a site used in several disjoint intervals. Endpoint values have zero time measure. In particular (2) is at least $n^{-1}\sum_p F_p(T)(1-\mathbb P_p(E_p))$. No independence between a hitting time and a saved weight is used.

For an active pivot set
$$
 H_p=\sum_{q\ne p}\lambda_q\mathbf1_{L(p,q)\text{ ordinary},\ N_{L(p,q)}=1},
$$
zero after exit. For each designated incident line put $b_L=1/(2-N_L)$. During a flow $\dot a_L/a_L=\dot k_L/(2-k_L)=b_L\Lambda_L$. At a surviving first selection on that line $a_L$ halves, just as $w_p$ does. A second selection there leaves no active pivot. Every other site lies on exactly one line through $p$, but $p$ itself is in every incident $\Lambda_L$. Consequently until positive retirement, including the intermediate value there,
$$
 \log w_p(t)=\int_0^t H_p(s)\,ds+
 \sum_{L\ni p\text{ designated}}\log a_L(t)+
 \int_0^t\lambda_p(s)\left(1-\sum_{L\ni p\text{ designated}} b_L(s)\right)ds.
 \tag{3}
$$
The sum of absolute logarithms is at most $g\max(\log 2,\log(2/(2-K)))$ since $1/2\le a_L\le2/(2-K)$. The last term has absolute value at most $(1+g)TB/n=o(1)$. Weight retirement thus requires $\int_0^{\tau_p}H_p\ge b\log n$ for large $n$.

## 4. A stopped product inequality

For disjoint, fixed sets of labels $C,D$ require all of $C$ active and all of $D$ already selected. On this event put $s_L=|C\cap L|$, $v_L=1/a_L$ on designated lines containing an active root and $v_L=r_L$ on ordinary lines. Define
$$
 Y_{C,D}=\prod_{i\in C}w_i
  \prod_{L:s_L\ge2}v_L^{s_L-1}
  \prod_{\{i,j\}\subseteq C\cup D}\eta_{ij},
$$
zero if any requirement fails. Factors on full lines are never evaluated when the requirements fail. For deterministic $t\le T$ and any common stopping time $\theta\le t$, for the intermediate or post-retirement observation,
$$
 \mathbb E Y_{C,D}(\theta)\le\prod_{q\in D}\frac{c F_q(t)}n,
 \qquad c=\max(1,(2-K)^{-1})^g.
 \tag{4}
$$
Take $c=1$ whenever no two of $C\cup D$ share a designated line. When $D$ is nonempty, $Y_{C,D}$ by itself generally fails to be a supermartingale. It starts at zero and can acquire a positive value on the birth of the last witness. The supermartingale used to prove (4) is the common sum $M$ below.

**Drift with requirements met.** Allocate continuous derivatives by cause $q$ in units of $\lambda_q$ using the pre-event state. A cause of positive rate cannot be an already selected label. First let $q\notin C$. Group roots on each line through $q$ meeting $C$. A group of size $s\ge1$ has individual relative compensations $d_L=1-J_i(q)$ for each member. The log derivative of $v_L^{s-1}$ from this cause is $-(s-1)d_L$. Thus the net continuous contribution is $d_L$. The full list of group effects before any positive retirements is

| Line before selection | $d_L$ | Group jump multiplier including $v_L^{s-1}$ |
|---|---:|---:|
| Ordinary, empty | 0 | 1 |
| Ordinary, occupied once | 1 | 0 |
| Designated, empty | $1/2$ | $2^{-s}2^{s-1}=1/2$ |
| Designated, occupied once | 1 | 0 |

An external cause leaves relative drift $\sum d_L-1+\prod(1-d_L)$ before the pair factors. This is at most $\sum_{L<M}d_Ld_M$ by the two-term inclusion-exclusion bound applied to independent events of probabilities $d_L$. For two groups with positive losses choose one root in each. Both multipliers are strictly below one, including the designated half-loss. Their joining line misses $q$, since the groups are different lines through $q$. Different group pairs give different unordered root pairs. The corresponding active $\eta$ factors each contribute $-1$ in the same units. All other pair derivatives are nonpositive.

If $q\in C$, each group of $s-1$ **other** roots on a line through $q$ contributes $(s-1)d_L$ exactly cancelled by the shared factor of exponent $s-1$ on that line. This includes singleton groups with no other root. Self-compensation is $1$. The product jumps to zero on selection of $q$ whatever happens to the other roots, contributing $-1$ exactly once. Pair derivatives again cannot increase the drift.

**Drift with requirements unmet.** An inactive required root can never be restored. With roots active, a positive source is possible only when the last missing witness $q\in D$ is selected, and only if $q$ is active. The intensity times the new product is bounded by
$$
 (cf_q/n)Y_{C\cup\{q\},D\setminus\{q\}}
$$
evaluated immediately before the jump. Indeed $w_q$ comes from the intensity. If a line through $q$ contains $s\ge1$ other required roots and was occupied once, the new product is zero. On a shared empty ordinary line the credit is one because occupancy never decreases. On a shared empty designated line set $a_j=(2-j)/(2-k_L)$. The ratio of the updated group to the source group after removing $w_q$ is
$$
 2^{-s}a_0^s/a_1^{s-1}=a_1\le (2-K)^{-1}.
$$
If $s=0$, the source has only $q$ there and the target has no root there. Both correction exponents are zero even when the line becomes full. At most $g$ lines contribute a nontrivial ratio. In both products the pair set is the same $\binom{C\cup D}{2}$. An already selected endpoint has frozen its factors. A newly selected endpoint freezes them without a jump. These factors cancel exactly, irrespective of past values. The unshared-label condition gives $c=1$ for every division of the same label set into roots and witnesses.

**Integration and stopping.** For $0\le u\le t$ sum
$$
 M(u)=\sum_{U\subseteq D}Y_{C\cup(D\setminus U),U}(u)
 \prod_{q\in D\setminus U}\frac{c(F_q(t)-F_q(u))}{n}.
$$
For each $q\in U$ the possible source into term $U$ is paid by differentiating the $q$ factor in term $U\setminus\{q\}$. This works at zero factors too by the product rule without division. All remaining continuous plus compensated jump drift is nonpositive almost everywhere. At a positive retirement each term either stays unchanged or drops to zero. This applies when a label outside $C$ is an auxiliary required root in a different term.

More explicitly, from the all-active state at zero, $M$ equals its initial value plus a compensated Poisson martingale, a nonpositive integrated drift, and the sum of nonpositive jumps from positive retirements. The Poisson part uses the geometrical jump alone. For fixed $n$ the products, deterministic coefficients and integrands are bounded, so the martingale has mean zero at $\theta$. To evaluate **all** terms at the intermediate observation at $\theta$, include the Poisson martingale and the drift through $\theta$ and just the retirement jumps at times strictly less than $\theta$. The same pathwise decomposition holds, omitting only the last nonpositive retirement jump if present. Its expectation is at most the initial value, without any optional sampling assertion for a left limit chosen using future information. For the post-retirement version include the last jump too. Initially only $U=\varnothing$ can contribute, and all initial corrections are one. The term $U=D$ is dominated by the sum. This proves (4).

For a fixed label count $k$, removing $\eta$ costs at most $(1-n^{-\alpha})^{-\binom{k}{2}}=1+o(1)$. Removing the other corrections costs at most $\max((1-\delta)^{-1},2/(2-K))^{\binom{|C|}{2}}$, because $s_L-1\le\binom{s_L}{2}$ for $s_L\ge2$ and each root pair determines exactly one line. Repeated active weights satisfy $w_i^a\le B^{a-1}w_i$. All bounds are uniform over the chosen labels and observation times.

## 5. The global pair guard

For distinct $i,q$ write $l_{iq}=|L(i,q)|$. We use two estimates uniform in the indicated sites and lines, namely
$$
 \sum_{q\notin L(i,j)}l_{iq}l_{jq}\le n^{2+o(1)},\qquad
 \sum_{q\in L}l_{iq}\le n^{1+o(1)}\quad (i\notin L). \tag{5}
$$
Here $n^{o(1)}$ permits a constant times $n^\epsilon$ for each fixed $\epsilon>0$. An integer between $1$ and $2n^2$ has $n^{o(1)}$ divisors. For large primes use $a+1\le2^a\le p^{\epsilon a}$, and for each of the finitely many smaller primes the ratios $(a+1)/p^{\epsilon a}$ are bounded. Take $\epsilon$ arbitrarily small.

Write $q-i=e u$, $q-j=f v$ with positive integer multipliers and signed primitive vectors. In dyadic bands $U\le\|u\|_\infty<2U$, $V\le\|v\|_\infty<2V$, take $U\le V$ by exchanging roots if needed. There are $O(U^2)$ choices of $u$. Then $f$ divides the nonzero determinant $\det(u,j-i)$, so has $n^{o(1)}$ choices. Primitivity fixes $e$ modulo $f$ from $eu\equiv j-i\pmod f$ by Bézout. A coordinate of $u$ of magnitude at least $U$ bounds $e/f$ to an interval of length at most $4V/U$ by $eu-(j-i)=fv$. This gives $O(V/U)$ choices for $e$. Each candidate contributes at most $4n^2/(UV)$. Summing the dyadic bands proves the first estimate.

For the second, parameterize $L$ by $a+t v$ for primitive $v$, $t\in\mathbb Z$. The coordinate gcd $e$ of $q-i$ divides $|\det(v,i-a)|\ne0$. At maximum-norm distance at most $R$ each $e\le R$ permits at most $1+2R/e$ values of $t$, since $t$ is fixed modulo $e$ and lies in an interval of length at most $2R$. The sum of gcds is at most $3R n^{o(1)}$. In the shell $(R/2,R]$ we have $l_{iq}\le 4ne/R$. Adding shells gives (5).

For fixed $i,j$, deterministic time $t$ and fixed integer $s\ge1$ we claim
$$
 \mathbb E\kappa_{ij}(t)^s\le n^{-s+o(1)}B^{s-1}. \tag{6}
$$
Work only with both roots active. Each factor specifies an active cause $q$ off $L(i,j)$. Each of its two lines to $i,j$ is either designated or requires a selected witness. A designated line needs no witness in the upper bound. An ordinary witness cannot be either root or any active cause, and witnesses for the two sides of the same cause are distinct because the lines meet only at $q$. Fix the choices of sides, types of lines, and the complete equality pattern among cause and witness positions. There are boundedly many patterns for fixed $s$. Inconsistent patterns contribute zero. Repetitions of a cause impose the same two lines and, on an ordinary side, the same unique witness.

If there are $j'$ distinct witnesses, there are at most $n^{j'+o(1)}$ geometric assignments. Here are details accounting also for witnesses reused on opposite sides.

* Make a vertex per witness and an edge per distinct cause with two ordinary sides. Record at the ends the roots to which the witnesses are joined. A cause with one ordinary side marks a vertex. A double-designated cause has at most $g^2$ choices from two intersecting lines. Coincident lines would put the cause on the excluded baseline.
* Start a component containing an edge by choosing that edge, its cause and witnesses at cost at most the first sum in (5). For an isolated vertex use a mark. Choose the designated line through one root, missing the other, and sum over its causes and ordinary witnesses at cost at most $g n^{1+o(1)}$ by the second sum.
* Along a spanning tree, a known witness and its specified root fix a line missing the opposite root. Summing over the cause on that line and a new witness on the other line costs at most $n^{1+o(1)}$. Once both witnesses are known their specified lines fix the cause uniquely if feasible. Further marks cost at most $g$ each. These statements also cover parallel edges, cycles and opposite-side reuse. Any duplicate positions forbidden by the pattern can be discarded.

For $k\ge1$ distinct causes the rate product is at most $n^{-s} B^{s-k}$ times their distinct active weights. After specifying the geometric tuple, drop the requirement that the original two roots are active and all other restrictions except active causes and selected witnesses. Apply (4) at time $t$ with the causes as roots and the witnesses as $D$, removing corrections at bounded cost. This gives $O_s(n^{-j'})$ since $F_z(t)\le T$. There is no conditioning on how the tuple arose. Summing proves (6), including $j'=0$.

If the pair guard trips, some integrated $\kappa_{ij}$ is at least $-\log(1-n^{-\alpha})\ge n^{-\alpha}$. By Hölder, (6), Markov, and at most $n^4$ pairs, the probability is at most
$$
 n^{4+\alpha s-s+d(s-1)+o(1)}
 =n^{4-d-s(1-d-\alpha)+o(1)}.
$$
Under every $\mathbb P_p$ the cost is at most $B$, hence the exponent becomes $4-s(1-d-\alpha)+o(1)$. Choose a fixed $s>4/(1-d-\alpha)$. The global stop now has probability $o(1)$ uniformly in the pivot law.

## 6. Local line stops

Fix a used pivot $p$, an incident line $L$ of length $l$, and **one fixed mask** $f$ from the schedule. Throughout the run up to the pivot's exit test
$$
 X_L=v_L\sum_{q\in L\setminus\{p\}\text{ active}} f_q w_q,
 \qquad D_L=\sum_{q\in L\setminus\{p\}} f_q .
$$
Use the intermediate value at a positive retirement, then delete retiring leaves if the pivot continues. Set the test value to zero on geometric loss of the pivot, without evaluating $v_L$ on a full line. There is no upward jump. An off-line selection can only lower weights, a first designated selection on the line doubles $v_L$ and halves the surviving weights, and an ordinary first selection leaves $v_L$ unchanged. The selected leaf disappears. A second selection there leaves no active pivot. Positive retirements delete terms. Changes of phase do not change the test mask. Thus we start at $D_L$ and only continuous motion can reach $D_L+en$, for fixed $e>0$.

Take the first such hit capped at exit of $p$ (including a global stop), testing for a hit before simultaneous positive retirements. This is a stopping time by §2. Write $X$ for the intermediate observation there, zero on geometric loss of $p$. At a hit the pivot is still active in that observation, with $Z_p(\theta)=w_p(\theta)$ even if it is simultaneously saved. By §3 and (4), for each fixed integer $s\ge1$,
$$
 \mathbb E_p X^s\le(1+o(1))\left(D_L^s+C_s\sum_{a=1}^{s-1}(2B)^{s-a}l^a\right). \tag{7}
$$
Indeed expand into ordered tuples of leaves. With $a$ distinct active leaves the pivot supplies another root via the density. All $a+1$ roots lie on $L$, so the **only** shared correction other than $\eta$ is $v_L^a$. Each surplus $v_Lw_q$ costs at most $2B$, since $v_L=(2-k_L)/(2-N_L)\le2$ on an active designated line and $v_L=r_L\le1$ otherwise. For distinct leaves sum their mask products to at most $D_L^s$, and for repeated leaves bound masks by one and count at most $C_s l^a$ tuples. Earlier positive retirements already contribute zero. This uses a common stopping time for every term, with all simultaneous retirements postponed in the observation.

By Markov divide (7) by $(D_L+en)^s$. Uniformly for each mask, the leading terms summed over incident lines have limsup at most
$$
 \sum_{h\ge1}4h\left(\frac2{2+eh}\right)^s
$$
since $D_L\le l\le2n/h$. This tends to zero as $s$ increases, by domination from $s=3$. For each $a<s$ the other terms sum to at most a fixed multiple of
$(B/n)^{s-a}\sum_{h\le n}h^{1-a}$. The sum is bounded for $a\ge3$, logarithmic for $a=2$, and at most $n$ for $a=1$. Take $(1-d)(s-1)>1$. The repeated terms then vanish for fixed $s$. Take the limsup in $n$ first and then let $s$ grow. There are at most $J$ masks, so any hit has probability $o(1)$ under $\mathbb P_p$, uniformly in $p$. Changing this moment order does not change the process.

Before exit with no hit, for the mask actually running at each time,
$$
 v_L\Lambda_L=X_L/n+v_L\lambda_p\le D_L/n+e+2B/n.
$$
Integrating across all phases up to the exit bounds each designated clock increase by $A_L+Te+2TB/n$. On an ordinary line the **linear** decrease is
$$
 1-r_L(u)=\int_0^u\mathbf1_{N_L=1} r_L\Lambda_L\,dt
 \le A_L+Te+2TB/n .
$$
No division by $r_L$ is used. Integration is valid through the exit endpoint by continuity of clocks and credits. Choose $Te<\min(K-K_0,\delta/2)/2$. For large $n$ both bounds are strictly below the respective thresholds $K,\delta$. Thus incident line retirement, including at a simultaneous weight or global stop, requires a hit.

## 7. Weight retirement

Sum over ordered pairs $q,z$ of distinct sites other than $p$ on ordinary lines through $p$. Put
$$
 D_p(t)=n^{-2}\sum_{(q,z)}f_q(t)F_z(t).
$$
It is $O(\log n)$ uniformly by §1. For a fixed integer $m\ge1$ we show
$$
 \mathbb E_p H_p(t)^m\le
 (1+o(1))(1-\delta)^{-\binom{m+1}2}D_p(t)^m
 +o((\log n)^m). \tag{8}
$$
Use the post-event state at a deterministic time. In the expansion, $p$ supplies its weight by the density while active, $q$ supplies $f_q w_q/n$ while active and $z$ is the unique selected witness on the occupied line. For an active pivot every incident line has occupancy at most one. A selected witness cannot be a cause or the pivot. Different radial lines intersect only at $p$.

* Suppose there are $j<m$ distinct radial lines and $a$ distinct causes, $j\le a\le m$. There are exactly $j$ distinct witnesses. For each fixed pattern choose the first cause and witness per line at cost $O(n^2\log n)$ per line by §1, and each additional distinct cause at cost at most $n$. Apply (4) to the pivot, the $a$ distinct causes and the $j$ witnesses. Drop corrections at bounded cost. Repetitions cost $B^{m-a}$. The contribution is at most
$$
 O_m(n^{-m-j}(n^2\log n)^j n^{a-j}B^{m-a})
 =O_m((B/n)^{m-a}(\log n)^j).
$$
* With $m$ distinct radial lines all $2m$ nonpivot labels are distinct. A shared designated line must join two labels from different factors. Fix their positions and the first factor. The designated line through the first label misses $p$ because its radial line was ordinary. By (5), the second label on it and that label's partner cost at most $g n^{1+o(1)}$ choices in place of $O(n^2\log n)$. The total using (4) is at most $O_m(n^{-2m}(n^2\log n)^{m-1}g n^{1+o(1)})$, including all further shared designated lines.
* Otherwise use $c=1$ in (4), with $m+1$ roots and $m$ witnesses. All shared root corrections are ordinary. Their exponent sum is at most $\binom{m+1}2$, and removing $\eta$ costs $1+o(1)$. The remaining product has exact deterministic factors $f_q(t)F_z(t)/n^2$. Enlarge the sum to all deterministic tuples to obtain $D_p(t)^m$.

This proves (8) with absolute errors uniform in $p,t$ for fixed parameters. Taking $m$th roots using subadditivity of the $1/m$ power, then Minkowski for the time integral, gives
$$
 \left\|\int_0^{\tau_p} H_p\,dt\right\|_{L^m(\mathbb P_p)}
 \le (1-\delta)^{-(m+1)/2}\int_0^{\tau_p}D_p\,dt+o(\log n)
 \le (1-\delta)^{-(m+1)/2} B_p(\tau_p)+o(\log n).
$$
The last inequality follows by integrating $f_q F_z+f_z F_q=(F_q F_z)'$ for each unordered ordinary pair. The two factors are evaluated at the same deadline. No lower bound on $D_p(t)$ is needed.

Combining (3), §§5–6 and Markov gives
$$
 \limsup_n\sup_{p\text{ used}}\mathbb P_p(E_p)
 \le (1-\delta)^{-\binom{m+1}2}(r/b)^m.
$$
Given an error tolerance, first take a large fixed $m$ with $\delta=(m+1)^{-3}$. The credit factor tends to one and $r/b<1$. Then choose $H$, then $e$ and the auxiliary moment orders as above, and let $n$ grow. Constants depending on $m,H,J,T$ need no uniformity as the tolerance shrinks. By (2), $D(n)/n$ is at least the normalized mass minus at most $T\sup_p\mathbb P_p(E_p)$. The deterministic maximum dominates each of these processes, so the limsup of the deficit is zero or smaller. This proves (1).

## 8. Splitting intensity and arbitrary arrivals

Equation (2) already credits every deposit made before retirement. The proof of (8) and the tail bound apply with any earlier deterministic horizon $u\le\tau_p$ in place of $\tau_p$ when bounding retirement strictly before $u$. With the same line-load constraint, any initial portion having $B_p(u)\le r\log n$ is therefore protected. The function $B_p$ is continuous and nondecreasing. All times covered by this test form an initial interval. Late unprotected mass need not be paid for in the lower bound.

There is an exact simplification for the resulting **deterministic sufficient condition**. Discard all uncredited deposits. For each site move its entire retained mass to its last retained phase. At every phase end the cumulative mass at every site can only decrease or stay equal. Full line loads cannot increase, and every retained site's tested risk can only decrease. Stretch each new phase to length $T$ if necessary and use constant rates at most one. This preserves credited mass. If a safe cutoff lies inside a phase one may first refine the time mesh and round cutoffs down, losing at most the mesh width per site. For a fixed desired error this is a bounded number of phases. Thus splitting gives no advantage for this test with freely chosen bounded durations. This does not rule out a different theorem crediting mass beyond the test.

For an arbitrary total order of individual sites, even one changing with $n$, there is also a direct route through [Prellberg, Theorem 2](https://arxiv.org/pdf/2612.12629). Set $m_i=F_i(T)/n$, omit unused sites and order by last phase, breaking ties arbitrarily. Its line sum is $A_L$, its earlier-pair sum is at most $B_p(\tau_p)$, and $\max m_i\le T/n$. Any $0<\varepsilon<\min(1/4,2-K_0,(1-r)/2)$ suffices. For an order given directly one can instead test its actual earlier pairs. This alternate route is independent of the number of phases. Appendix A gives the short finite-space proof, so even this route can be checked here. The geometric argument itself uses only (1).

## 9. Residues and the continuum test

Let $Q$ be any fixed positive integer and $G=(\mathbb Z/Q)^2$. Write
$$
 U_Q=\{u\in G:\gcd(u_1,u_2,Q)=1\},\qquad
 |U_Q|=Q^2\prod_{\ell\mid Q,\ \ell\text{ prime}}(1-\ell^{-2}).
$$
For $Q=1$ the unique vector has order one. Each $u\in U_Q$ has order $Q$ by Bézout. For an array of nonnegative bounded spatial fields $W=(W_a)_{a\in G}$ define
$$
 W_{a,u}(X)=Q^{-1}\sum_{j=0}^{Q-1}W_{a+ju}(X).
$$
At each phase end let the cumulative fields be constant on the open cells of a common fixed finite rectangular partition and zero on its boundaries. They increase pointwise to $W$. Apply the field of type $p\bmod Q$ at $p/n$. Nonnegative increments can be implemented with bounded rates by stretching phases. The normalized mass tends to $Q^{-2}\sum_a\int W_a$ by rectangle counting in each residue class.

For a primitive integer direction $v$ of height $h$, set $u=v\bmod Q$. Measure a chord integral $C(P,e;W)$ through $P$ in direction $e$ of maximum norm one by
$$
 C(P,e;W)=\int_{\mathbb R} W(P+t e)\,dt,
$$
extending by zero off the square. For each phase end with fields $W'$ the site sum on a grid line through $p$ of type $a$ is
$$
 (n/h) C(p/n,v/h;W'_{a,u})+O(1). \tag{9}
$$
Within each open rectangle, split the progression $p+\mathbb Z v$ by its step index modulo $Q$. Each subsequence has projected spacing $Qh/n$ and one fixed type. Counting an interval differs from length over spacing by at most a constant even for very short intervals. Lines on subdivision boundaries contribute zero there. This is uniform in $p,v,n$, with constants allowed to depend on the fixed partition and $Q$. Thus for the load test take the supremum of $C(P,v/h;W_{a,u})/h$ over all $P,a,v$, requiring it strictly below two. If every density is at most $M$, heights $h>H_0$ cost at most $M/(H_0+1)$.

For the blocking test take the cumulative fields $W'$ through the pivot's last phase. For each of the four charts $e(s)=(1,\pm s),(\pm s,1)$, $0<s<1$, use
$$
 \mathcal R_a(P;W')=
 \frac{1}{2\zeta(2)|U_Q|}\sum_{u\in U_Q}\sum_e
 \int_0^1 C(P,e(s);W'_{a,u})^2\,ds. \tag{10}
$$
A uniform upper bound strictly below one at used pivots suffices. **Square after averaging along the progression, then average the squares over directions.** In particular modulo two the three nonzero vectors give exactly the three averages $(W_a+W_{a+u})/2$. For composite moduli the primitive vectors need not give different subgroups. Equal subgroups have equal multiplicity $\varphi(Q)$, so they may be grouped with equal weight. No primality assumption is used.

For a concrete family of staggered schedules, partition the types into the stripe $a_1+a_2=0\pmod Q$ and its complement. At the time of a tested pivot let $C_1$ be the earlier chord of the stripe and $C_0$ that of the complement. For $t=a_1+a_2$ and $g=\gcd(u_1+u_2,Q)$, the progression sees a stripe fraction $v=g/Q$ if $g\mid t$ and zero otherwise. This follows by counting solutions $j\bmod Q$ of $t+j(u_1+u_2)=0\pmod Q$. Hence its line formula uses $(1-v)C_0+v C_1$. Averaging the square gives coefficients $1-2\bar v+\overline{v^2},2(\bar v-\overline{v^2}),\overline{v^2}$ on $C_0^2,C_0 C_1,C_1^2$. The numerical generator uses this expression for the distinct choices of $t$. For example modulo two the complement pivot sees $C_0^2/3+2((C_0+C_1)/2)^2/3$ and the stripe pivot sees the same expression with $C_0^2$ replaced by $C_1^2$. The two tests use their respective arrival times. For line loads one must also use the actual direction. For this parity partition the axes see the average and the diagonals each see just one group.

To prove (10), bound each unordered-pair sum by half the squared full line sum including the pivot. Squaring (9) and dividing by $n^2$ costs $O(1/(nh)+1/n^2)$ per direction, hence $O(1)$ overall. Include also any missing short chords in the nonnegative main sum up to height $n$. The axes and diagonals cost $O(1)$. For the other directions, for each fixed $a,u,P,W'$ and chart the function $g(s)=C(P,e(s);W'_{a,u})^2$ has uniformly bounded variation. After reflection and exchange of coordinates, clipping to a rectangle gives a length determined by constants and affine functions of $1/s$. Between slopes to corners, maxima and minima have fixed branches, with zero used for empty intersections. The bounded sum is piecewise monotone with a bounded number of pieces. Squaring preserves monotonicity on each piece. Endpoints or constant-coordinate degeneracies add at most bounded jumps.

For fixed primitive residue pair $(a_0,b_0)$ the sum with $(h,k)\equiv(a_0,b_0)\pmod Q$ satisfies
$$
 \sum_{h\le n}\frac1{h^2}
 \sum_{\substack{0<k<h,\ (k,h)=1\\ (h,k)\equiv(a_0,b_0)\bmod Q}}g(k/h)
 =\frac{\log n}{\zeta(2)|U_Q|}\int_0^1g(s)\,ds+O(1). \tag{11}
$$
Indeed expand coprimality by Möbius inversion with $h=dA,k=dB$. Necessarily $(d,Q)=1$, so $A,B$ are each in one specified residue class modulo $Q$ after multiplication by $d^{-1}$. The inner sum over $0<B<A$ is $(A/Q)\int g+O(\|g\|_\infty+\operatorname{Var}g)$ by the mesh $Q/A$. The harmonic sum over $A\le n/d$ in its class is $Q^{-1}\log(n/d)+O_Q(1)$, also in the zero class. The weights $\mu(d)/d^2$ make all error sums bounded since $\sum_d(1+\log d)/d^2<\infty$. The main coefficient is $Q^{-2}\sum_{(d,Q)=1}\mu(d)/d^2=1/(\zeta(2)|U_Q|)$ by absolute convergence. Changing signs and swapping coordinates permute $U_Q$. This proves (11) in every chart and gives $B_p(\tau_p)\le\mathcal R_a(P;W')\log n+O(1)$ uniformly. The measure $ds$ uses projected lengths already. In Euclidean angular coordinates the factors $1+s^2$ from squared arclength and $1/(1+s^2)$ from the angular derivative cancel.

A continuous ordering can be used via sufficiently fine **fixed** rectangular and time subdivisions whenever the extra contribution of time ties admits a uniform vanishing bound. A useful sufficient condition is a clock whose restriction to each chord is quadratic with a uniformly nonzero quadratic coefficient. More generally the time-slab mass squared integrated over slopes can be used. The order of limits is to fix the positive risk and load margins, choose the finite subdivision preserving them, then take $n$ to infinity. The next section gives the specific bounds for the certificate.

A third comparison is possible directly with [agolkjaoi’s finite input conditions](https://raw.githubusercontent.com/agolkjaoi/no-three-in-line-lean/99df04bcec54c1990710e7a7329bef9d997f5b95/docs/paper/481-phase/sections/01_overview.tex). Use identical parity fields. Take $D_*=607928/10^6$ and the odd primes through 56891. The checker rounds the running sieve product upwards at every factor. Then $D_*/2=303964/10^6$ is exactly the risk multiplier used below. Designate heights through 19. With $L_*$ the certified maximum line bound choose $K=(2+L_*)/2$, $\kappa_H=(2-L_*)/2$. Undesignated loads are at most $8/20$ so use $\lambda=9/20,\kappa_L=1/20,\rho=1/2$. Choose $(r_*,d,\gamma)=(399996,399998,399999)/400000$, $\xi=\zeta=10^{-7}$. This verifies applicability of the stated hypotheses. The two local proofs above and in Appendix A do not rely on that manuscript's conclusion.

## 10. A sweep by changing ellipses

Use the symmetric table and knots in [verify_r2.py](verify_r2.py). In this section $n_c$ is the number of cells per side, unrelated to the eventual grid size $n$. Density $w$ is constant on each open cell, zero on boundaries and off the square. Entries are in units $1/R$, $R=65536$. Every residue type uses this same field and order. The type average in (10) is then the identical scalar expression for every modulus. The verifier checks the mass, symmetry, nonnegativity and $w<8$.

For $P=(x,y)$ put $S=x+y$, $D=x-y$ in the rest of the geometric argument. Let $B(r)$ interpolate the supplied integers divided by $V=262144$ linearly at $r=(j/m)^2$, $0\le j\le2m$, and extend it constantly to the right. This $B$ is a shape parameter, distinct from the stochastic cap in §2. The checker verifies
$$
 1/16\le B<8,\qquad B(4)\le1,\qquad B'\le3/4,\qquad 1\le m\le16.
$$
In particular $|B'|\le 8m^2\le2048$ on the affine pieces. Define the clock $r(P)$ by
$$
 r=S^2+B(r)D^2. \tag{12}
$$
The right side minus $r$ decreases at rate at least $1/4$, is nonnegative at zero and nonpositive at four since $S^2+D^2\le4$. Hence there is a unique solution. **Larger $r$ goes first.** The earlier portion of each chord through $P$ lies outside the ellipse $S_X^2+B(r(P))D_X^2=r(P)$. This uses the strict decrease just proved. Equality adds at most two points along the chord.

The line sweep in the checker uses cell coordinates, exchanging axes by symmetry and reflecting the second coordinate for negative slopes. For major step $h$, minor magnitude $k>0$, the line $h y-k x=c$ cuts cell $(i,j)$ in projected length equal to the overlap of $[ki+c,k(i+1)+c]$ with $[hj,h(j+1)]$ divided by $k n_c$. After division by $h$, these are the terms in the load condition. This piecewise linear function of $c$ changes formula only at integers. The tested parallel families include both signs through height four, with axes handled by row sums. From height five use $\max w/5$. This proves the continuous load bound for all offsets, including grid edges. A line exactly on a subdivision boundary has zero density there.

On the chart $(1,\sigma s)$ with $0<s\le1$, $\sigma\in\{1,-1\}$, let $p=1+\sigma s$ and $q=1-\sigma s$. The other intersection is at major coordinate $z=x+u$ where
$$
 u=-2(Sp+B Dq)/(p^2+Bq^2), \tag{13}
$$
using $B=B(r(P))$. The earlier part consists of the two outer tails relative to $x,z$, in either order. The formula includes tangency $u=0$ and intersections outside the square. For the other two charts exchange $x,y$. To trace a negative slope, after computing (13) in original coordinates reflect the second coordinate and reverse the density rows in that coordinate. All four integrals below use projected length.

### Direct bridge for the ordered proof

The finite-trial proof in Appendix A can use (12) **without any time binning**. Give a site $p$ mass $w(p/n)/n$ and process the positive masses in decreasing order of $r(p/n)$, breaking ties by any fixed rule. The full line estimate (9) is unchanged. For a pivot $P=p/n$, intersect each open cell on each line with the two exterior tails in (13). This leaves at most two intervals per cell, so (9) applies with uniform $O(1)$ error to the sum of earlier density values. Ties add at most two sites to this error since the quadratic on the line has positive leading coefficient.

The same bounded-variation argument used for (11) applies uniformly in $P$. Indeed, in a reflected chart the event positions are the constants $i/n_c$, $x$, the functions $x+(j/n_c-y)/s$, and $x+u(s)$ from (13). Clearing the positive denominators, equality of a pair is a polynomial equation of degree at most three. Identical functions can be kept tied. Thus there are boundedly many intervals of fixed order, independently of $P$. On each, the earlier chord is a linear combination of these same positions, with common denominator $s(p^2+Bq^2)$ and numerator of degree at most three in $s$. Its derivative has a bounded number of zeros unless identically zero. The chord lies in $[0,8]$ even as $s$ tends to zero. This proves uniform bounded variation of its square and gives the earlier-pair bound $R_p\le(49999/50000)\log n+O(1)$ from (11) and the verifier. Appendix A applies with any slightly larger coefficient below one. This shorter route uses only the original $52\times52$ cells and works with the exact clock order on each finite board.

### From the continuous test to finite phases

Here are explicit loose margins to avoid taking any moving-partition limit with $n$. The checker proves the continuous risk with coefficient $303964/10^6$ is at most $49999/50000$. The coefficient exceeds $1/(2\zeta(2))$ by the rational partial sum through 2048 plus the lower integral tail $1/2049$ for $\zeta(2)$.

The clock is $160$-Lipschitz in the maximum norm. Indeed for fixed $r$ the spatial variation in the right side of (12) is at most $(8+4\cdot8)\|P-P'\|_\infty$, and the inverse slope costs at most four. Subdivide each density cell into $10^{27}$ equal parts per axis. Use its small open subrectangles, zero on all subdivision lines. Order their centres by decreasing clock binned into intervals of width $10^{-25}$ on $[0,4]$, with any consistent half-open endpoint convention. Use one phase of duration eight per bin, setting each scheduled rate to $w/8$. The cumulative field through a used pivot's phase can add to strict predecessors only where $r(P)-10^{-24}\le r(X)\le r(P)$. This follows by the Lipschitz bound at both centres and the bin width.

The extra part of a chord is contained where $S_X^2+B(r(P))D_X^2-r(P)$ lies between $-2049\cdot10^{-24}$ and zero. The quadratic coefficient on every chart is at least $1/8$ since $p^2+q^2\ge2$. Completing the square gives total additional length at most $2\sqrt{8\cdot2049\cdot10^{-24}}<10^{-9}$, including tangencies. Both full and earlier masses are at most eight. Hence the risk increases by at most $4(303964/10^6)16\cdot8\cdot10^{-9}$ and remains below $99999/100000$. Loads can only decrease and the integral mass is unchanged. Choose fixed $r$ strictly between this last bound and one in §1, and $K_0$ strictly between the certified load and two. The uniform $O(1)$ remainder in §9 is then absorbed for sufficiently large $n$. In particular the finite prescription proves (1) with the full exact mass in the liminf. No practical value of the sufficiently large threshold is implied.

## 11. Why finitely many integer computations control every pivot and slope

Here is the enclosure used by the checker. A box lies in the closure of a single density cell. For each chart we interpolate the four spatial corners and two angular endpoints. There are two separate errors. The conjugate endpoint $z$ is nonlinear. The pattern of cell crossings can also change. The first is controlled by a rational interpolation remainder. The second is bounded by the changes in derivative at swaps in the order of line events. No regularity of the density across an edge is assumed.

### Spatial interpolation of the shape

For the formulas matched to the code use $W=65536$ ticks per density cell and $Q=n_c W$ ticks per side. Thus $x,y,S,D,d,u,z$ in the remainder of this section are lengths in ticks, $d$ being the box side. Now $r Q^2=S^2+B(r)D^2$. Write $b=VB(r)$, $b_j$ for integer knots and $\Delta=b_{j+1}-b_j$. The segment index is the largest $j$ such that
$$
 V(m^2 S^2-j^2Q^2)+b_j m^2 D^2\ge0 .
$$
Beyond the last knot use the last value. On a segment, solving (12) gives
$$
 b=\frac{V[b_j(2j+1)Q^2+\Delta(m^2S^2-j^2Q^2)]}
          {V(2j+1)Q^2-\Delta m^2 D^2}.
 \tag{14}
$$
Denominators are positive by the verified slope constraint. The code floors this expression. The solution $r$ increases with either $S^2$ or $D^2$ separately, by the strictly decreasing equation. To bound $b$ on the box with lower corner $(x_0,y_0)$ let $D_0=|x_0-y_0|$. Use $S$ endpoints $x_0+y_0,x_0+y_0+2d$ and $|D|$ endpoints $\max(0,D_0-d),D_0+d$. Take the extreme floors from (14) and all intervening knots, adding one to the upper bound. Call these $b_-,b_+$. This also covers a conservative artificial endpoint beyond $r=4$.

Write $E$ for the convex average over the four corners using the usual independent linear interpolation weights in $x,y$. At the point in the box we need $|b-E\hat b_i|\le e_b$, where $\hat b_i$ are the floored corner values. Always take at most $b_+-b_-$. If the enclosing interval stays on a single nonconstant segment, a second bound is
$$
 1+\left\lceil
 \frac{|\Delta|m^2[(V+b_+)d^2+2(b_+-b_-)(D_0+d)d]}
 {2[V(2j+1)Q^2-\Delta m^2 a^2]}
 \right\rceil,
 \quad a=\begin{cases}D_0+d&\Delta>0,\\ \max(0,D_0-d)&\Delta\le0.\end{cases}
 \tag{15}
$$
Indeed subtract the average of the unrounded affine equations for $b_i$ from that for $b$. Move the $(b-Eb_i)D^2$ term to the left. The two variance terms have $\operatorname{Var}S_i=\operatorname{Var}D_i\le d^2/2$ by independence. The covariance of $b_i$ and $D_i^2$ has absolute value at most $(b_+-b_-)(D_0+d)d$ because each covariance is bounded by a quarter of the product of ranges, by Cauchy–Schwarz and the variance bound for an interval. Rounding the corner values costs at most one. For a constant segment the same formulas apply with zero slope.

### Interpolation of the second intersection

Divide the slope interval into $N$ bins with endpoints $k^2/P$, $P=N^2$. For the first bin $[0,1/P]$ just use the uniform bound described below. At a positive endpoint $k/P$ here and in the code $k$ denotes the **squared** numerator. Set $p=P+\sigma k$, $q=P-\sigma k$, $A(b)=Vp^2+b q^2$. Truncate
$$
 \hat u_i=\operatorname{trunc}\left(\frac{-2P(VS_i p+\hat b_i D_i q)}{A(\hat b_i)}\right),
 \qquad v_i=q^2\hat u_i+2PqD_i .
$$
The true endpoint step $u$ differs from $E\hat u_i$ by at most
$$
 e_k=\left\lceil\frac{4A(b_+)+(b_+-b_-)\operatorname{range}(v_i)+4e_b\max|v_i|}{4A(b_-)}\right\rceil.
 \tag{16}
$$
To see this multiply $u-E\hat u_i$ by $A(b)$. Substitute the truncated equations. The rounding error is at most $A(b_+)$, and the remaining difference is $\operatorname{Cov}(\hat b_i,v_i)+(E\hat b_i-b)E v_i$. Apply (15) or the enclosing range, and the same covariance bound.

For an angular bin $[l/P,h/P]$ with $l=k^2,h=(k+1)^2$, $k\ge1$, let $s=(l+\lambda(h-l))/P$, $0\le\lambda\le1$. Use weights $1-\theta,\theta$ on the two endpoint lists, where
$$
 \theta=\lambda h/(l+\lambda(h-l)).
$$
These interpolate $1/s$ exactly. Combined with the spatial weights they reproduce every vertical grid event $iW$, every horizontal event $c_j=x+(jW-y)/s$ in reflected coordinates, and the pivot coordinate $x$. Only $z$ needs an error bound.

Here is the angular remainder used by `rtError`. At a fixed actual pivot write
$$
 A(s)=V(1+\sigma s)^2+b(1-\sigma s)^2,\qquad
 T(s)=-2s[VS(1+\sigma s)+bD(1-\sigma s)],\qquad R(s)=s u(s)=T(s)/A(s).
$$
For this paragraph let bars denote ordinary endpoint interpolation with weights $1-\lambda,\lambda$ and $\Delta s=(h-l)/P$. Subtract $A(s)\overline R$ from $T(s)$. Since $T,A$ are quadratic, the result is
$$
 \lambda(1-\lambda)\left[(A_h-A_l)(R_h-R_l)+
 ((V+b)\overline R+2\sigma(VS-bD))(\Delta s)^2\right].
$$
Divide by $sA(s)$. This bounds the difference between $u(s)$ and interpolation of its true endpoint values with the $\theta$ weights. Use
$\lambda(1-\lambda)(\Delta s)^2/s\le(\sqrt{h/P}-\sqrt{l/P})^2=1/P$,
which follows by expanding a square. Let $p_a=P+\sigma a$, $q_a=P-\sigma a$ for $a=l,h$. Define
$$
 \begin{aligned}
 A_* &= V\min(p_l,p_h)^2+b_-\min(q_l,q_h)^2,\\
 L &= \max_{b'\in\{b_-,b_+\}}|V(p_l+p_h)-b'(q_l+q_h)|,\\
 E_* &= l e_l+h e_h,\qquad
 M=\max_i\max_{a\in\{l,h\}} |a\hat u_{i,a}|,\\
 J &= \max_i|h\hat u_{i,h}-l\hat u_{i,l}|.
 \end{aligned}
$$
Here $i$ ranges over all four corners in $M$ and $J$. Then $A(s)\ge A_*/P^2$, $|A_h-A_l|/\Delta s\le L/P$, $|\overline R|\le (M+E_*)/P$ and $|R_h-R_l|/\Delta s\le(J+E_*)/(h-l)$. The last bound uses the **same** spatial weights at both slopes. Consequently a uniform error in $z$ is
$$
 e=\max(e_l,e_h)+\left\lceil
 \frac{2P(VS_{\max}+b_+|D|_{\max})+(V+b_+)(M+E_*)+L(J+E_*)/(h-l)}
 {A_*}\right\rceil .
 \tag{17}
$$
If either endpoint error or this error is at least $Q$, the implementation permits the full uniform cap.

### Changing orders of events

Consider the vector of positions along the major coordinate consisting of all vertical edges $iW$, horizontal edges $c_j$, the pivot $x$ and the other endpoint $z$. The vertical and horizontal lists are separately sorted. For a vector of positions define $F$ to be the integral, in density integers times ticks, of the indicated cell values on the two outer tails. The value outside the board is zero. At fixed ordering, $F$ is affine in the positions, by summing consecutive gaps times their cell values. It is continuous at exchanges of order. Take the convex hull of the eight corner lists with the truncated roots. On this hull the pivot stays in the closure of the designated cell since the relevant event inequalities are linear.

For two events with separation $v$ varying through zero, adding $c\max(v,0)$ makes up a downward bend of size at most $c$ in the derivative with respect to the separation. Equivalently, if the values on the outer two gaps at a swap are $f_0,f_{12}$ and the two possible intermediate values are $f_1,f_2$, a sufficient coefficient is $(f_0+f_{12}-f_1-f_2)_+$. This follows by differentiating lengths on the two sides. The choice of sign of $v$ is immaterial, since reversing it changes the added term by an affine function. A list of sufficient nonnegative coefficients follows. Use the reflected table for negative slopes and extend by zero.

* For vertical edge $i$ and horizontal edge $j$, the coefficient is
$(f_{ij}-f_{i-1,j}-f_{i,j-1}+f_{i-1,j-1})_+$.
When the meeting is in the omitted middle the actual bend is zero. The code skips edges guaranteed strictly between $x$ and $z$.
* For $z$ and a vertical or horizontal edge use the density jump $\Delta f$ in the increasing coordinate across that edge at the meeting. To the left of $x$ the coefficient is $(-\Delta f)_+$ and to the right it is $(\Delta f)_+$. Take the maximum over possible rows or columns and possible sides. This includes the jumps at the board edges.
* For $z$ and $x$ use twice the pivot cell density. In the relative interior of the hull the pivot is inside that cell. The pivot itself never exchanges order with a grid edge. No two vertical edges, or two horizontal edges, exchange order.

With these coefficients $F$ plus the sum of the hinges is convex on the hull. Indeed restrict to a line segment in its relative interior and follow event order. At simultaneous meetings sort the tied group from its incoming order to its outgoing order by adjacent swaps of inverted pairs. Each reversed pair occurs once. Its contribution to the change in directional derivative is its bend times the absolute difference of velocities. The stated coefficients allow either adjacent row or column at a tie. Permanent ties can be ordered consistently and equal velocities cost zero. Thus the total derivative change after adding the hinges is nonnegative. Extend to boundary segments by continuity. In particular there is no generic-position assumption.

For a separation confined to $[l',h']$ the interpolation gap of its positive part is at most
$$
 G(l',h')=\begin{cases}
 (-l')h'/(h'-l') & l'<0<h',\\0&\text{otherwise}.
 \end{cases}
$$
This is the maximum vertical distance from the graph to the secant joining its endpoints. The code rounds up, or uses $\min(-l',h')$ on a very wide straddling interval. Convexity bounds $F$ at any convex combination by the same combination of the corner integrals plus the sum of the interpolation gaps of the chosen hinges, times their coefficients. For swaps involving $z$ the code uses $G$ uniformly. For vertical–horizontal swaps it uses the following sharper affine bound. For either chosen sign of $v$,
$$
 E(v_i)_+-(Ev_i)_+\le E(v_i)_+ ,
$$
where $E$ now includes both spatial and angular interpolation. Charge the nonnegative hinge itself at each of the eight vertices. This retains the dependence on the corner, and is valid for any choice of sign common to these eight vertices. No factor depending on the number of event permutations is needed.

For clarity, these are the interval tests in the implementation.

1. With $x,y$ now the lower corner after any reflection, a horizontal event $j$ has bounds $L,H$ from $x+(jW-y-d)/s$ and $x+d+(jW-y)/s$, taking the smaller and larger respectively over the two endpoint slopes and rounding outwards. A meeting inside the board requires $yP-(x+d)h\le jWP\le(y+d)P+(Q-x)h$. These bounds include the convex hull because each position is a convex combination. Use $[L-iW,H-iW]$ for edge swaps. A strict straddle is necessary for a nonzero hinge gap. If $iW-L<H-iW$ choose the hinge $(iW-c_j)_+$, otherwise choose $(c_j-iW)_+$. At each vertex round the positive part **up**, multiplying by the positive mixed difference. In the first case the left spatial corner has the larger charge, and in the second case the right does. The other charge is obtained by subtracting $d$ before taking the positive part. Reflection exchanges the two minor-coordinate corners. This explains the corner indexing in the C loop.
2. Take extrema $z_-,z_+$ and $u_-,u_+$ of the eight surrogate roots and steps. For a root swap use $[z_--iW,z_+-iW]$, $[z_--H,z_+-L]$, or $[u_-,u_+]$. For its possible columns include the range $[z_--e,z_++e]$. For rows include $[y,y+d]+[l/P,h/P][u_--e,u_++e]$, using interval multiplication. This row range covers even nonphysical convex combinations. At a surrogate meeting, the effective minor coordinate is a weighted average of $y_i+s_i u_i$ with weights proportional to the convex weights divided by $s_i$, by solving for the row index in $z=c_j$. Bounds are enlarged by a tick at cell ties. Outside-board values contribute zero.
3. Changing only the surrogate $z$ to the true $z$ changes the retained set by at most the interval between these two positions. Its length is at most (17). The same row and column ranges contain this interval along the actual ray. Charge $e$ times the maximum density there. Sum this with the hinge losses, retaining eight separate totals. If **any** total reaches $Q\max f$, the entire bin can use the trivial full chord bound. The implementation then sets all eight errors to $Q\max f$, forcing the common cap decision below or an equally large bound.

### Integrating and covering

The Python reference sorts the events at each corner explicitly. The C loop merges the two sorted edge lists inside the board and intersects each gap with the two exterior tails. Both multiply positions by the positive squared angular numerator to make them integral. The resulting chord and the error are separately rounded up in units $1/R$ after normalizing lengths. Add the corresponding vertex error to each corner chord. By nonnegativity and convexity of the square, the actual square is bounded by the same weighted interpolation of their squares.

For the two corrected squares $a,c$ of a fixed spatial corner, the mean in the angular bin is bounded by
$$
 (a+c)/2 + (c-a)_+ (h-l)/(6l).
$$
Indeed $0\le\theta-\lambda=\lambda(1-\lambda)(h-l)/(l+\lambda(h-l))$. Round upwards. In any bin one may replace the entire vector of four such bounds by a **common** cap. For $s\le 1/n_c$ at most one internal row boundary is crossed up to endpoints, so a full chord is bounded by a prefix of one row plus the suffix of its neighbor. The maximum over crossing abscissae occurs at column edges. Include both reflections, the outside zero row and unsplit rows. This gives the cap used also for the first bin. Elsewhere use the global peak density. The choice to substitute the cap is common to all four corners. Clipping spatial corners independently before interpolation could give an invalid upper bound.

Multiply the bin means by $h-l$ and sum over all bins and charts, undoing the corner permutation under transposition. The spatial weights are identical throughout the sum. Taking the largest of the four totals and dividing by $PR^2$ proves a bound for the full integrated square on the closed box. Multiply by the rational coefficient. Every comparison uses integer arithmetic. The cover starts from all density cells up to transposition. Unresolved squares alone are split into four equal children, retaining one copy of transposed pairs. Diagonal boxes count once, all others twice. The sum of areas must equal $Q^2$ ticks squared, and any unresolved box at unit side fails. Symmetry holds because (12) and the table are symmetric. Boundary fields zero can only lower chord masses. This completes the continuum proof.

## 12. Arithmetic and reproducibility audit

The Python reference uses unbounded integers, including for the final comparisons and the line sweep. A batch has at most 64 boxes and hence at most 256 distinct corners. The compiled loop caches each chart at those exact coordinates and reads only entries 1 through $N$ of each length-$N+1$ buffer. Each batch owns its buffers. A failed allocation yields an invalid negative result. The C accelerator uses signed 64-bit integers and explicitly promoted signed 128-bit intermediates. Positive denominators are guaranteed by the input checks and (12)–(17). C integer division truncates toward zero. It is used in that form only for nonnegative ratios or the signed root step whose whole tick error was included. The functions implementing floor and ceiling adjust the remainder sign. The following loose bounds also apply if the input is changed within the checked limits.

* $Q\le2^{22}$, $P\le2^{22}$, $W=R=2^{16}$, $V=2^{18}$, $m\le16$, $b_+\le 2^{21}$, $\max f<2^{19}$. The 64-bit intermediates $m^2 S^2,j^2Q^2$ in (14) are at most $2^{54}$, the explicitly widened numerator is below $2^{96}$ in absolute value. The denominator is at least $V(2j+1)Q^2/4$. Similarly (15) has widened numerator below $2^{94}$ using $d\le2^{16}$, $D_0+d\le Q$, and denominator at least $V(2j+1)Q^2/2$ with the factor two included. For an explicit bound before clipping, $d\le Q$ bounds the bracket in (15) by $25VQ^2$. Thus the quotient is at most $50\cdot 8V\cdot 16^2<2^{35}$, and after clipping the error is at most $8V$.
* For angular endpoint formulas $p,q\le2P$. Cauchy–Schwarz in (13) gives $|u|\le 2\sqrt{12}Q/\sqrt{1/8}<20Q$ even with a floored shape, since $b_-/V\ge1/16$. The numerator before division is below $2^{94}$. In (16) $|v_i|\le84P^2Q$, $A(b_-)\ge VP^2/8$ and $A(b_+)\le36 VP^2$. The widened numerator is below $2^{104}$ and the rounded quotient below $2^{16}Q$. The code returns a trivial bound if either endpoint error reaches $Q$ before using (17). Otherwise $E_*\le2PQ$, $M\le20PQ$, $J\le40PQ$, $L\le36VP$, $h-l\le4095$, and $A_*\ge VP^2/16$ because one of $p,q$ is at least $P$ throughout a bin. The widened numerator in (17) after multiplication by $h-l$ is below $2^{104}$, the quotient below $2^{18}Q$. The ceiling additions also fit.
* The event scan after scaling by angular numerator has coordinate magnitudes at most $22PQ$. Its weighted lengths are nonnegative and sum to at most $PQ\max f<2^{63}$. Intermediate partial sums have this same bound. In the hinge loop $|c_j|\le (P+1)Q$ before rounding. The box is inside one cell, so at any given row boundary the two numerators $jW-y-d$ and $jW-y$ have the same weak sign. Thus either the lower crossing bound is at least zero or the upper is at most $Q$. For any straddling gap the smaller distance to zero is at most $44Q$, including comparisons to the surrogate root. The product in the exact gap formula is used only for width at most $2^{30}$, otherwise the smaller distance is used. Even charging $(65^2+2\cdot65+2)$ terms of size $44Q\cdot 2\max f$ is below $2^{63}$. The eight totals are jointly capped as described in §11. Each chosen one-sided grid hinge is at most $Q$ ticks because the shorter excursion is used. Bounds outside the board are never used as array indices. Padding by one zero on each side handles boundary jumps.
* Each corrected corner integer is at most $2\max f<2^{20}$. The extra numerator in angular integration is below $2^{52}$. Each accepted bin mean after the common cap decision is at most $(\max f)^2$. Hence the complete weighted total for any one spatial corner is at most $4P(\max f)^2<2^{62}$. The Python caller verifies this output range and checks all mesh limits before each batch.

The verifier's `arithmetic_limits` evaluates these worst-case estimates, including space for ceiling additions, before starting the compiled work. The estimates use the maximum board size, density cap, knot count and angular mesh accepted by the code. Their derivations above are part of the proof.

The independent Python loop sorts both lists of grid events and the two cuts, identifies cells by midpoints of consecutive gaps and scans all potential knots. The compiled loop walks incident cells and uses restricted integer ranges. They agree on the sampled closed boxes, including corners, reflection, unit ticks and knot changes. The compiler is optional for correctness. To rule out an optimizer-dependent acceptance, the data are embedded directly and no optimization software is imported. A numerical optimizer may choose any table subject to these checks.

The two risk rejection tests also have a lower check. At the origin, the two positive charts are fully earlier except at the origin. On a slope bin $[k/N,(k+1)/N]$, $k>0$, keep just the portion of a column in row $j$ for **all** slopes, intersecting with $[jWN/k,(j+1)WN/(k+1)]$ rounded inwards. Ignore the first bin. Summing squared lower masses and dividing by an upper bound for $\zeta(2)$ from the partial sum and integral tail proves a true violation. It persists at nearby used pivots by dominated convergence, since almost every ray avoids seams except at finitely many positions and the two endpoint roots vary continuously.

## Appendix A. A finite alternative, including orders varying with the grid size

For a check independent of continuous-time stopping conventions, here is a proof of the ordered version. It follows the discrete sweep and omitted-line product idea of [Prellberg, §§2–3](https://arxiv.org/pdf/2612.12629), using (5) for its mixed incidence estimate. The methods have common antecedents. The ordered theorem is due to Prellberg. Its inclusion here gives a second derivation of the implication needed for this certificate.

Take any deterministic order of distinct sites and masses $0<m_i\le M/n$, possibly depending on $n$, with $M$ fixed. Assume $A_L=\sum_{i\in L}m_i\le K_0<2$ and
$$
 R_v=\sum_{j<i<v,\ j,i,v\text{ collinear}}m_i m_j\le r\log n,\qquad r<1 .
$$
We prove existence of a legal set of size $\sum_i m_i-o(n)$. This also proves (1) with no bound on the number of phases if the full site integrals are uniformly bounded. Use $m_i=F_i(T)/n$ and order by last use as in §8.

Choose $r<b<d<1$, $0<\alpha<1-d$, $\beta=Mn^{d-1}$, $a=1/\log n$ and a fixed height cutoff $H$ large enough that $2M/H<1/2$. Sites start active with weights one. At an active site's turn $i$, try an independent uniform mark with success probability $p_i=m_i w_i$ using pre-trial weight. Denote the success indicator by $X_i$. End that site's activity. For each later active $v$ multiply its weight by
$$
 (1-b_{vi}X_i)/(1-b_{vi}p_i)
$$
where $b_{vi}$ is one on a line already occupied once, $1/2$ on an empty designated line and zero otherwise. The designated lines have height at most $H$. Kill zero weights and retire weights at least $n^d$. At skipped turns set $p_i=X_i=0$. There is no third success on a line. Each multiplier has conditional mean one and is at most $(1-\beta)^{-1}$. Thus $p_i\le\beta$ and a frozen weight $Z_v$ at retirement, death, global cancellation or just **before** its own trial, whichever applies first, has mean one and lies in $[0,2n^d]$ for large $n$. This is a finite sequence of conditional expectations.

For each line $L$ track $F_L$, the product of its trial multipliers starting at one, only until saturation. Before a trial $i\in L$ on a nonsaturated line write $F_L(i)$ for the current factor. Track the sums
$$
 S_L=\sum_{i\in L\text{ tried}}\frac{p_i}{F_L(i)},\qquad
 Q_{vw}=\sum_{\substack{i\text{ tried off }L(v,w)\\ v,w\text{ active before turn }i}}p_i\mathbf1_{b_{vi} b_{wi}>0}.
$$
Cancel all future trials immediately after the first turn with any $S_L>A_L+a$ or $Q_{vw}>n^{-\alpha}$. A skipped summand is zero even if a denominator would be undefined. On an unsaturated designated line $F_L=(2-N_L)/(2-S_L)$ by induction, since updating $N_L$ by $X_i$ and $S_L$ by $p_i/F_L(i)$ gives exactly the multiplier. An ordinary factor is one through its first success, after which each failure decreases its reciprocal by $p_i/F_L(i)$. Thus $F_L\ge1/2$ until saturation and the last guard increment is at most $2\beta$. These assertions are inductive. Before each trial the guard and the already established identities imply the lower bound. After the trial $S_L\le A_L+a+2\beta$, strictly below two, and below one for ordinary lines. Hence the identities remain valid wherever needed. In particular $F_L\le C$ before use with $C$ depending only on $K_0,M$. Including any cancelling trial,
$$
 \sum_{i\in L}p_i\le C(2M/h(L)+a+2\beta),\qquad Q_{vw}\le n^{-\alpha}+\beta .
 \tag{18}
$$

**Product estimate.** At each of finitely many distinct predetermined labels choose one of
$Z_i, p_i/m_i, X_i/m_i, p_i/(m_i F_L(i))$ with $L\ni i$. The last three vanish on a skipped turn. The last choice omits the multiplier of $L$. Until its turn a factor uses the active weight, excluding the indicated line product if appropriate. On earlier removal freeze $Z_i$ at the saved weight or zero, and set all other choices to zero. This includes removal from an omitted line. At its turn freeze the chosen factor. For a fixed collection, just before a trial let $k$ count the still varying later factors with nonzero $b$ whose update is not omitted. If $k\le1$ the conditional product growth is at most one. For $k\ge2$ an upper bound is
$(1-p_i)^{-k}\le\exp(4p_i\binom{k}{2})$
for $p_i\le1/2$. If the current factor is $X_i/m_i$, only a success contributes, all later multipliers then are at most one and $\mathbb E[X_i/m_i\mid\text{past}]=w_i$. Extra zeroing can only decrease the product. Multiplying by the exponential of the negative cumulative charge therefore gives a nonnegative supermartingale starting at one. By (18) the expected product is at most
$$
 \exp\left(4\sum_{v<w}\left[n^{-\alpha}+\beta+
 C(2M/h_{vw}+a+2\beta)\mathbf1_{\text{neither omits }L(v,w)}\right]\right). \tag{19}
$$
The sum in (19) uses pairs of the chosen labels only. This holds also for growing label counts. The off-line charges are covered by $Q_{vw}$ and the on-line charges by (18). No probability estimate for cancellation was assumed.

**Cancellation.** For $k=\lceil(\log n)^3\rceil$, expand $S_L^k$. Each new label after taking expectations is priced at $m_i$ by (19) with $L$ omitted. Each repeated occurrence costs at most $2\beta$. Thus the moment is at most
$\exp(4\binom k2(n^{-\alpha}+\beta))(A_L+2k\beta)^k$.
To justify such pricing, fix a complete deterministic tuple first, bound repeated factors pathwise, then apply (19) to the retained distinct labels. Sum the resulting deterministic weights in tuple order. The ratio $(A_L+2k\beta)/(A_L+a)$ is at most $1-a/6$ for large $n$, uniformly even when $A_L=0$. This beats every polynomial after Markov.

For the other guard, fix $v,w$ and a large **fixed** $s$. Bound a contributing trial $i$ by $p_i$ times a witness sum on each ordinary side to $v,w$. A witness is a selected $j<i$ on that side. Since $v,w$ must still be active and $i$ is off their common line, $i<v,w$. Thus neither protected root can be a trial or witness in the expansion. A designated side costs one. Expand the $s$th power in groups consisting of a trial followed by its witnesses. As above retain a factor at the first occurrence of each label, even if it later has a different role. Repeated trials cost $\beta$, repeated success indicators at most one. A new retained label costs $m_i$ after applying (19) to the complete tuple, up to a single bounded factor depending on $s$. The following prices are for summing the resulting deterministic products with a fixed prefix.

* An old trial has $O_s(1)$ choices and each side has bounded witness cost from old labels and the line mass. Its total price is $O_s(\beta)$.
* For a new trial call the lines through each root that are designated or pass through an old label exceptional. There are boundedly many. On a nonexceptional side the witness price is at most $M l_{vi}/n$ or $M l_{wi}/n$. On an exceptional side it is bounded. The two witness lists are disjoint, since they meet only at the trial and witnesses strictly precede it. With neither side exceptional, (5) gives total price at most $M^3 n^{-3}n^{2+o(1)}$. With one side exceptional the second estimate of (5) gives $O_s(n^{-2}n^{1+o(1)})$ per such line. With both exceptional at most boundedly many intersections cost $O_s(1/n)$. A baseline line is excluded.

Consequently $\mathbb E Q_{vw}^s\le O_s((\beta+n^{-1+o(1)})^s)$. Markov at $n^{-\alpha}$ and a union bound over at most $n^4$ pairs and $n^4$ lines make cancellation probability $O(n^{-A})$ for any prescribed fixed $A$, choosing $s$ large enough.

**Retirement.** While $v$ survives, its weight is the product of its line factors. Designated lines contribute a bounded amount to its log weight for fixed $H$. Each positive ordinary log increment requires a previous success on the same line and is at most $(1+O(\beta))p_i$. Thus early weight retirement implies
$$
 I_v=\sum_{j<i<v,\ j,i,v\text{ collinear}}X_jp_i\ge b\log n
$$
for large $n$. Under the probability density $Z_v$ we bound the $k$th moment of $I_v$ for fixed $k$. Apply (19) as before, now with the extra label $v$. Call a pair exceptional if either endpoint is old, or if either new endpoint forms a designated line with $v$, its partner or an earlier endpoint. Each exceptional pair costs $O_{k,H}(1)$ after summation. An old endpoint has boundedly many choices and fixes the line of its partner through $v$. For two new endpoints a short joining line to an earlier label or $v$ restricts one to boundedly many lines of bounded mass, then its partner to the line through $v$. A short line of the two new endpoints itself passes through $v$. Ordinary choices cost at most $R_v$. Thus all tuples with at least one exception contribute $O_{k,H}((1+\log n)^{k-1})$. On tuples without exceptions all labels are distinct and all joining heights exceed $H$, so the leading term is at most
$$
 \exp\left(4\binom{2k+1}{2}[n^{-\alpha}+\beta+C(2M/H+a+2\beta)]\right)R_v^k.
$$
This bounds the probability of early weight retirement under $Z_v$ in the limsup by $\exp(O(k^2/H))(r/b)^k$. Cancellation costs at most $2n^d$ times its original probability. Choose $k$ large, then $H$ large, then let $n$ grow. Finally $\mathbb E X_v=\mathbb E p_v$. The difference $m_v-\mathbb E p_v$ equals $m_v$ times the expected frozen weight lost on skipped trials, which is covered by these two bounds since death freezes zero. Summing and using $\sum m_i\le Mn$ proves the assertion. This argument uses no stochastic calculus and includes all tie orders within phases.

## Appendix B. An upper certificate for a restricted optimization problem

**Scope.** Fix the displayed grid of density cells and the displayed clock, allow arbitrary nonnegative real cell entries, require full line loads at most two and impose (10) with threshold one at **every** spatial pivot, using its strict predecessors. This upper certificate concerns only that family. It is not an upper bound on $C_{98}$. In particular the discrete theorem needs risk only at used pivots. An empty cell need not pass the stronger test considered here.

There is no loss for this family in taking symmetric entries. Transposition preserves the problem, and averaging a field with its transpose preserves feasibility because loads are linear and the risk is convex in the entries. More generally, suppose all residue types use the same clock, the same partition and the risk test at every pivot of every type. The type average has no larger loads than the type maximum. For each primitive residue $u$, averaging the coset mean $W_{a,u}$ over $a$ gives exactly the type average. Average the squared chord inequalities over $a$ and apply Jensen's inequality for each $u$ separately. This proves feasibility of the type average with the same mass. It gives no such conclusion for staggered clocks or for omitted pivot tests.

Here is a finite dual proof. The code checks the displayed prices without a numerical optimizer. For each listed pivot, construct linear **lower** bounds on the angular mean of the earlier chord on each slope bin. Work in the ticks of §11 with $N=2048$, $P=N^2$. The pivot is fixed. Let $b$ be its floored shape from (14), and for a positive endpoint $k/P$ put $p=P+\sigma k,q=P-\sigma k$. The surrogate step $\hat u$ uses $b$ as before. Its error is at most
$$
 1+\left\lceil |q^2\hat u+2PqD|/(Vp^2+bq^2)\right\rceil .
$$
This follows from the same substitution as (16), now with no spatial averaging and $b\le VB(r)<b+1$. Apply (17) at this one pivot with $b_-=b,b_+=b+1$ to get the common angular error $e$. Discard the first bin and any bin where an error reaches $Q$. In each remaining bin the code visits only cells met by its midpoint ray, a legitimate restriction by nonnegativity. The Python check finds them column by column. The C check merges increasing edge events. A cell cannot occur twice in this walk.

For a visited cell in a chart, write its left and right intersections with the (unclipped) ray at either endpoint as
$$
 a=\max(iW,c_j),\qquad b'=\min((i+1)W,c_{j+1}).
$$
Round $a$ up, $b'$ down. The code computes two **signed** lengths
$$
 d^- = \min(b',x,x+\hat u-e)-a,\qquad
 d^+ = b'-\max(a,x,x+\hat u+e).
$$
Each true tail length at an intermediate slope is at least the positive part of the corresponding interpolation of signed lengths with weights $1-\theta,\theta$. Indeed $c_j$ interpolates exactly, a minimum is concave, a maximum is convex, and the shifted roots move the cuts inwards by the guaranteed error. For endpoint values $d_0,d_1$, the mean of the true length is therefore at least
$$
 \max\left(0,\left\lfloor(d_0+d_1)/2\right\rfloor
 -\left\lceil (d_0-d_1)_+(h-l)/(6l)\right\rceil\right)
$$
by the bound on the mean of $\theta$ in §11. Sum both tails to obtain $d_{Ij}$ for cell $j$ and chart-bin $I$. Each $d_{Ij}$ lies in $[0,W]$ since this also bounds the full cell chord. The cell index here is the original unreflected, unswapped index.

Let $w_j$ be an arbitrary admissible cell density in real units. Put $q_I=h-l$ and $c_0=303963/10^6<1/(2\zeta(2))$, the last comparison verified by the integral upper tail for $\zeta(2)$. Jensen's inequality on each bin and the pivot test imply
$$
 \sum_I q_I\left(\sum_j d_{Ij}w_j\right)^2\le P Q^2/c_0 .
$$
Use as test vector the nonnegative integers $a_I=\lfloor\sum_j d_{Ij}f_j/Q\rfloor$ with $f_j$ the certificate table in density integers. This particular choice is for sharpness only. Set $D_j=\sum_I q_I a_I d_{Ij}$ and $L=\sum_I q_I a_I^2$. Cauchy–Schwarz gives the valid inequality
$$
 \sum_j(D_j/B)w_j\le1,\qquad B=1+\lfloor\sqrt{L P Q^2/c_0}\rfloor.
$$
The square root is bounded using integer square root of the floored radicand. The C accumulators satisfy $a_I<2^{19}$ since the mean lengths sum to at most $Q$, $L<4P2^{38}\le2^{62}$ and $D_j<4P2^{19}W\le2^{59}$. Signed endpoint lengths before clipping have magnitude at most $(P+24)Q$ and multiplication of their difference by $h-l$ fits in 64 bits. All products involving prices and all final divisions are in Python integers.

Each axis row divided by $2n_c$ gives another inequality with right side one. So does the sum of all cells with fixed $i+j=v$ divided by $2n_c$, by the line of slope minus one through their centres. Multiply these and the pivot inequalities by the nonnegative prices in the checker. The checker rounds **down** the coefficient of every density variable on the left at precision $1/(10^6\cdot\text{PRICE_DEN})$. It verifies that the two transposed coefficients together cover $2/n_c^2$ even after rounding, with the same test for a twice-counted diagonal. By symmetry this dominates the mass functional. The price sum is therefore a rigorous upper bound on the stated program. The numerical search that suggested the prices is irrelevant to this deduction.
