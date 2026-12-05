# Round 2 · A weighted matching bound for Reed colouring

For sufficiently large maximum degree, the coefficient certified here is **\(41/250=0.164\)**. The main improvement comes from using the lengths of individual colour lists. In a critical neighbourhood, a vertex with few missing edges has a long list. Charging that vertex the same price as one with a short list loses enough information to affect the final constant.

**Theorem A.** There is an absolute \(D_0\) such that every finite simple graph \(G\) of maximum degree \(D\ge D_0\) satisfies
\[
 \chi(G)\le\left\lceil\frac{209}{250}(D+1)+\frac{41}{250}\omega(G)\right\rceil .
\]
This is a computer-assisted research result. The finite certificates are exact. Independent peer review of the new structural and probabilistic arguments is outstanding. The published Hurley–de Joannis de Verclos–Kang paper states 0.119 in Theorem 1.10 and identifies a 0.113 alternative in Remark 3.1. The proof below derives its neighbourhood estimates directly. [Hurley, de Joannis de Verclos and Kang, *Advances in Combinatorics* (2022)](https://www.advancesincombinatorics.com/article/38107-an-improved-procedure-for-colouring-graphs-of-bounded-local-density)

**Theorem B.** Put \(g(s)=s/2-s^{3/2}/6\), \(q=\sqrt{s}-s\), and
\[
 B_2(s)=\max\left\{g(s)+\frac{s q^2}{6(2-q)}
             +\frac{[6s-5]_+}{30}+\frac{[15s-14]_+}{840},
 \quad 0.1300975\,\mathbf1_{s\ge7/25},
 \quad 0.218108\,\mathbf1_{s\ge1/2}\right\}.
\]
All terminating decimals here denote exact rationals. For each fixed \(0<s\le1\) and \(\eta>0\), every sufficiently large maximum-degree-\(D\) graph in which each neighbourhood spans at most \((1-s)\binom D2\) edges satisfies \(\chi(G)\le(1-B_2(s)+\eta)D\). This strictly improves the Round 1 function at every positive \(s\). The closed-form endpoint is \(103/280\). For triangle-free graphs the classical asymptotic colouring theorem is stronger.

Run `python3 -B verify_r2.py` in this folder. It uses the Python standard library and the local definitions in `verify_r1.py`. Add `--diagnostic` to print the exact nonzero primal probabilities, tight row IDs, and row-by-row slacks. The compressed data at the end of the verifier encode integer multipliers and row IDs, not precomputed answers. The proof of the colouring transfer is included in Appendix C.

## 1. What the Round 1 relaxation actually minimizes

The recoverable finite LP has one variable for each of the 156 unlabelled six-vertex graphs and an epigraph variable \(v\). The graph masses are nonnegative and sum to one. Impose every distinct hereditary row and square stored in the Round 1 witnesses, including the squares from its generic witnesses, and \(v\ge F_1,F_2\). Minimize \(v\). Generic sparsity thresholds for Theorem B are inapplicable here. This specifies the finite LP uniquely. Requiring every conceivable square or every subset row would define a stronger relaxation.

| Quantity | \(\alpha=1\) | \(\alpha=245/256\) |
|---|---:|---:|
| Exact primal and dual optimum, displayed to 12 places, rounded down | 0.144537157416 | 0.139281473792 |
| Positive graph masses | 53 | 10 |
| Tight hereditary rows | 42 | 161 |
| Tight square rows | 15 | 77 |
| Slack of \(v\ge F_1\) | 0.0009450103 | 0.0014497055 |
| Slack of \(v\ge F_2\) | 0 | 0 |
| Edge / triangle / four-clique probabilities | .28205158 / .13786409 / .06888779 | .26750775 / .12555572 / .06033128 |
| Five- / six-clique probabilities | .03509830 / .01822175 | .02963014 / .01487231 |
| Mean \(b\) given a complementary edge | .51119882 | .53064641 |
| Mean \(h_3\) given a complementary triangle | .50031865 | .51948596 |
| Probability of an induced path with specified centre | .0000015280 | exactly zero |

The ten cluster types, given by component sizes, are \(1^6,21^4,31^3,2^21^2,41^2,321,51,42,33,6\). In mask order these are 0, 1, 35, 36, 615, 616, 5871, 5872, 5905, 32767. At the second point their probabilities are approximately .0743991, .1893783, .2743764, .0378245, .2154943, .0656823, .0885469, .0236555, .0157704, and .0148723. At the first point these same types carry more than 0.9999772862 of the mass. The full 53-type support is available from the diagnostic command. The finite dual lower bound printed at \(\alpha=1\) in Round 1 was rounded down to .14453696. At \(245/256\) the older weakest interval certificate used an interval-wide cost and did not reoptimize its dual multipliers at the endpoint.

The verifier solves a stored basis and its transpose by integer elimination, substitutes each rational solution back into its original equations, tests every primal and dual inequality, and verifies equality of objectives. The two distributions are optimizers of this finite relaxation. Graph realizability is unnecessary.

## 2. A harmonic list bound

Use the notation of Appendix A. A minimal non-\(k\)-colourable induced subgraph \(C\) has maximum degree at most \(D\) and clique number at most \(W\). Write \(E=D+1-k\). On any nonempty \(S\subseteq V(C)\), set \(H=C[S]\), \(Q=\overline H\). A colouring of the outside leaves an uncolourable list assignment of sizes at least \(|S|-E-d_Q(v)\). All errors below are uniform for \(|S|\le D\).

**Weighted pairing.** Give the vertices nonnegative weights \(a_v\), process them in decreasing order, and match the current vertex to an already-processed unmatched neighbour in \(Q\) if one exists. Unmatched vertices after every prefix are independent in \(Q\), hence number at most \(W\), and every matched pair formed so far lies inside that prefix. In the final partition into pairs and singletons, the number of parts meeting a prefix of size \(j\) equals \(j\) minus the number of matches made within that prefix. This is at most \((j+W)/2\). Integrating the prefix bound over the level sets of the weights gives
\[
 \sum_{P}\max_{v\in P} a_v\le \tfrac12\sum_{v}a_v+\tfrac W2\max_v a_v. \tag{H1}
\]
Ties cause no ambiguity because each weight level set is a whole prefix.

For lists of sizes \(\ell_v\ge\delta D\), choose \(a_v=1/\ell_v\). If the right side of (H1) is at most \(1-\delta'\), the graph is list colourable for fixed positive \(\delta,\delta'\) and large \(D\). To see this, group parts in a fixed number of bins by the smaller list size in the part, rounding it down on a sufficiently fine multiplicative grid. One can truncate lists at \(2D\) in our application, since the total outside palette has size at most \(D+1\). A bin with \(m\) parts and rounded lower list size \(L\) needs a fraction \(m/L\) of the palette. The sum of these fractions remains below one by a fixed margin. Distribute that spare margin amongst the bins, then assign each colour independently to a bin with the resulting probabilities. A Chernoff bound and a union bound over at most \(D\) vertices give at least \(m\) assigned colours in every relevant list, with positive probability. Each bin is a subgraph of a complete \(m\)-partite graph with parts of size at most two, and is \(m\)-choosable by the elementary matching list lemma in Appendix A, padding singleton parts to pairs if necessary. Colour the bins separately. This proves the claimed sufficient condition.

**The density inequality.** Normalize \(x=|S|/D\), \(e=E/D\), \(w=W/D\), \(H_0=x-e\), \(d=\Delta(Q)/D\), and \(y=2|E(Q)|/D^2\). Consider limiting parameters along any sequence with \(D\to\infty\) and \(x>2e\). If \(H_0-d>0\), criticality and (H1) force
\[
 2\le D^{-1}\sum_{v\in S}\frac1{H_0-d_Q(v)/D}+\frac{w}{H_0-d}+o(1)
]
along a subsequence on which the denominator stays bounded below. Equivalently this inequality holds in the limit. The chord of \(1/(H_0-t)\) on \([0,d]\) gives the upper bound \(1/H_0+t/[H_0(H_0-d)]\). Consequently
\[
 d\ \ge\ H_0-\frac{y+wH_0}{x-2e}. \tag{H2}
\]
When \(H_0-d\le0\) in the limit, (H2) follows immediately since its subtracted numerator is nonnegative. These alternatives also prove uniform vanishing error on compact subintervals of \(x>2e\), by subsequence contradiction.

Peel a maximum-degree vertex from the current complement repeatedly. Interpolate the ordered edge count divided by \(D^2\) linearly between successive sizes. Its slope is twice the degree of the removed vertex divided by \(D\), and all interpolants are uniformly 2-Lipschitz. Along any convergent subsequence of \((e,w)\) take a uniformly convergent subsequence of the interpolants. Integrating (H2) on compact intervals strictly above \(2e\) proves for the limiting absolutely continuous curve \(Y\), almost everywhere with \(u=x-2e>0\),
\[
 (u^2Y)'\ge 2u^3+2(e-w)u^2-2ew u.
\]
The boundary term at \(u=0\) is zero since \(Y\) is bounded. Integration yields
\[
 Y(x)\ge u^2/2+2(e-w)u/3-ew. \tag{H3}
\]
Thus a hereditary affine row of slope \(v\ge0\) has valid cost
\[
 C_H(v)=2ev+ew+\tfrac12\big(v-2(e-w)/3\big)^2 . \tag{H4}
\]
For \(x\le2e\) its affine lower bound is nonpositive. For \(x>2e\), complete the square in (H3). One may replace \(e,w\) by upper bounds throughout the list argument: weakening the available lists and increasing the clique bound preserve the necessary condition. This justifies using \(e=z u_0,w=1-l_0\) on an \(\alpha\)-interval \([l_0,u_0]\). Actual normalizations differ by \(O(1/D)\).

Padding a neighbourhood in the regular embedding adds universal vertices to \(Q\). In the peeling proof, choose such a vertex first while any remain. Its normalized degree is \(x-O(1/D)\), which satisfies (H2) in the limit. Thus (H3) still applies. At \(w=0\), (H3) adds \(2eu/3\) to the older quadratic matching bound \(u^2/2\). This is the structural gain used by Theorem A.

## 3. Four-cliques, five-cliques and subset tests

Let \(f\) be the piecewise-linear degree bound (6) in Appendix A. A \(K_4\)-free complementary remainder has all its neighbourhoods triangle-free, hence its maximum degree is at most \(2E+3W\). Inverting (6) gives order at most \(28E/5+6W\). The same argument for a \(K_5\)-free remainder gives \(302E/25+57W/5\). In both inversions the upper degree limit is on the last inverse branch, including its endpoint. The latter bound exceeds \(D\) at the small-clique endpoint for the coefficient in Theorem A.

Take a maximal disjoint four-clique packing with remainder of order \(r\). Its packed part is a subgraph in \(H\) of a complete multipartite graph with \((h-r)/4\) parts of size four. Kierstead, Salmon and Wang proved that its choice number is \(\lceil(3k-1)/2\rceil\) for \(k\) equal-sized parts. The remainder has choice number at most \(\max(r/3+E/3+W,4r/9+E/9+W/3)+O(1)\) by Appendix A. The choice numbers of two parts of an \(O(D)\)-vertex graph add with \(o(D)\) error. This follows by the same random palette split as in §2: if the part choice numbers are \(k_1,k_2\), start with lists of size \(k_1+k_2+2\lceil D^{3/4}\rceil\) and split proportionally to \(k_i+\lceil D^{3/4}\rceil\). Thus the whole list bound is at most
\[
 3h/8+\max(E/3+W,E/2+3W/4)+o(D).
\]
Subtract \(3r/8\) in the two remainder branches and use \(r\le28E/5+6W\). Peeling gives the additional degree lower bound \(5x/8-e-\max(e/3+w,e/2+3w/4)\). The verifier integrates the smaller of the inverse slopes for this and (6), and compares with (H4) and (4). [Kierstead, Salmon and Wang, *European Journal of Combinatorics* 58 (2016), 1–16](https://doi.org/10.1016/j.ejc.2016.05.001)

The mere existence of \(\Omega(D)\) disjoint triangles does not give a positive normalized triangle density. For example, a union of disjoint triangles has triangle density tending to zero. A valid higher-order hereditary test is to apply an edge row inside \(N_Q(x)\). The resulting edge term counts triangles through the anchor. Tests using common neighbourhoods analogously count four-cliques. The verifier also tests selectors depending on vertex degree, as described in §5.

## 4. A partition inequality for neighbourhoods

Partition the whole initial padded neighbourhood into \(A,B\). In the proof below, work first with integer vertex and edge counts. At each deletion step, start from a fresh outside colouring and give colours independently to parts with probabilities \(p_A=\rho/(1+\rho),p_B=1/(1+\rho)\), with \(\rho>0\) fixed; on the current remaining induced subgraph all list proportions concentrate to additive \(O(D^{2/3})\) simultaneously. If each vertex in its own part of current size \(a_i\) has either more than its internal degree in list colours, or at least \(\lceil(a_i+W)/2\rceil\), then that part is list colourable. Remove the vertices satisfying the greedy condition, apply the matching bound to the rest, and reinsert in reverse order. Thus on each deletion step at least one vertex in a part \(i\) satisfies
\[
 d_H(v,S)\le E +\frac1{p_i}\min\{d_H(v,A_i),(a_i+W)/2\}+O(D^{2/3}).
\]
Each step may start from a fresh outside colouring. An isolated padding vertex in \(H\) satisfies the displayed inequality itself.

Use weights \(\lambda_i\in\{0,1\}\) to upper bound the minimum by either term. When a vertex is removed, charge its incident \(H[S]\)-edges, lowering the total edge count by exactly its current degree. Summing to a remaining normalized size \(t\in[0,1]\), use normalized part sizes \(a_i\) for the initial set and \(b_i\) for what remains. Write \(h_i\) for the number of initial internal \(H\)-edges in part \(i\) divided by \(D^2\). Summing the size term is a sum of consecutive integers. The resulting full-set inequality is
\[
 \frac{|E(H)|}{D^2}\le e+
 \sum_i\frac{(1-\lambda_i)h_i+\lambda_i(a_i^2/4+wa_i/2)}{p_i}
 -\mathcal C+o(1). \tag{P}
\]
For the stopping credit set \(u_i=\min(1,(1-\lambda_i)/p_i)+\lambda_i/(2p_i)\), \(\beta=1-1/(1/u_A+1/u_B)\), and
\(\mathcal C=\max_{0\le t\le1}(et-\beta t^2/2)\).
Indeed the residual right side minus residual edge count is at least
\(et-t^2/2+\sum_i u_i b_i^2/2\): bound cross edges by all possible cross pairs, and bound internal edges by zero or \(b_i^2/2\) according to the sign of their coefficient. The discarded \(w\)-terms are nonnegative. Weighted Cauchy–Schwarz gives (P). If \(\beta>0\), stop at the nearest integer to \(D\min(1,e/\beta)\). When \(\lambda_A=\lambda_B=0\) this gives \(\mathcal C=e^2\) in our range. For an interval use its upper \(e,w\) from the outset. The function \(e-\mathcal C\) is nondecreasing since all admissible \(t\) are at most one.

## 5. Priority offers and exact six-vertex bounds

Appendix B gives the comparison model and joint survival integral. In its split version, conditional on a surviving independent \(j\)-set, let \(d\) be the number of real candidate comparison variables used. At most \(M-d\) further candidates can extend the set. Each extension has its own priority and at least \(M-d\) comparisons independent of the conditioning. Summation gives \((j+1)m_{j+1}\le m_j\) for every fixed \(j\), where \(m_j=\mathbb E\binom Zj\). The odd, seventh Bonferroni truncation therefore gives
\[
 \Pr(Z=0)\ge 1-m_1+m_2-m_3+m_4-m_5+6m_6/7
 \ge m_2-m_3+4m_4/5+6m_6/7.
\]
A six-clique contributes leading joint weight at least one, since each comparison union for \(i\) vertices has size at most \(iM\). This adds \(\mathbb E K_6/840\) to the two older polynomials. A five-clique alone counts eligible five-sets. Its joint survival weight also depends on the intersections of their comparison sets.

There is also a positive six-vertex correction to the fifth-moment charge. Given a surviving four-set, let \(U\) be the union of its real comparison neighbours, \(B=M-|U|\), and \(C\) its common complementary neighbours. For \(v\in C\) set \(a_v=|U\setminus N_H(v)|\). At least \(B+a_v\) comparisons are independent of the conditioning. Since \(|C|\le B\) and \(B+a_v\le M\), subtracting the individual reciprocal bounds from \(1/B\) yields a total extension probability at most \(1-\sum_{v\in C} a_v/M^2\). Each surviving four-set has probability at least \((M+1)^{-4}\) by (9). Thus one may add \(\mathbb E[K_5 Q_{56}(1-\prod_{i=1}^4 Q_{i6})]/120\) to the polynomial lower bounds, up to sampling error. The numerical certificates discard this nonnegative term.

A separate upper bound is \(m_5\le\mathbb E[K_5 j!]/120+O(1/M)\), where \(j\) is the number of the five roots adjacent in \(H\) to a fresh sixth sample. For each ordering in (9) the normalized union deficit for prefix length \(i\) is the mean of \((j_i-1)_+/i\), where \(j_i\) counts the sample's neighbours in that prefix. Jensen upper bounds the product of reciprocal factors by its expectation on one common sample, by joint log-convexity. Averaged over the orders with exactly \(j\) marked roots, the resulting weights for \(j=0,\ldots,5\) are \(1,1,2,6,24,120\), obtained by summing the products over the at most ten possible marked-position sets of each size. The verifier tests both fifth-moment improvements on the finite stress graphs.

The new objective family uses Hermite interpolation. For a smooth function \(f\), let \(H[f;t_1,\ldots,t_j]\) denote the degree-at-most-\(j-1\) polynomial matching values and successive derivatives at repeated nodes. The remainder has the sign of \(f^{(j)}\prod_i(t-t_i)\), by repeated Rolle's theorem. All reciprocal functions below have nonnegative derivatives on their stated domains.

* For a pair replace \((1-b/2)^{-1}\) from below by its interpolant at \(0,c,c,3/4,3/4\), with \(0\le b\le1\).
* For a triple use \(((1-x)(1-y))^{-1}=\int_0^1(1-tx-(1-t)y)^{-2}dt\). Here \(0\le x\le1/2\), \(0\le y\le2/3\). Majorize the integrand by substituting \(tx+(1-t)y\) into \(H[(1-u)^{-2};0,a,a,2/3]\). If its coefficient of \(u^m\) is \(c_m\), the integrated term is \(c_m\sum_{i=0}^m x^i y^{m-i}/(m+1)\).
* For four roots Appendix B bounds the leading weight below by \(J(b)=\prod_{t\in\{1/2,2/3,3/4\}}(1-tb)^{-1}\) at the average pair overlap. Use \(H[J;0,b_0,b_0]\) as its quadratic minorant.

The corresponding polynomial is half the pair term minus a sixth of the triple term plus a thirtieth of the quartet term and \(\mathbb E K_6/840\), each term multiplied by its clique indicator before averaging. The rational interpolation nodes are in `OFFER_NODES` and every coefficient is reconstructed from the interpolation conditions.

For the continuous statement put \(s=\mathbb E K_2\), \(t=\mathbb E K_3\), \(B=\mathbb E[K_2 b]\). Appendix B gives \(B\ge t-s^2-o(1)\) and \(t\le s^{3/2}\). Its exact pair charge contains \(\mathbb E[K_2 b^2/(6(2-b))]\). Cauchy–Schwarz lower bounds this by \(B^2/[6(2s-B)]\). The resulting bound is decreasing in \(t\) up to \(s^{3/2}\): writing \(v=[t-s^2]_+/s\), we have \(0\le v\le1/4\) and \((4v-v^2)/(2-v)^2\le15/49<1\). Substitute \(t=s^{3/2}\). Union bounds give \(\mathbb E K_4\ge[6s-5]_+\) and \(\mathbb E K_6\ge[15s-14]_+\), up to sampling errors. This proves the continuous term of Theorem B. It is increasing: \(g'\ge1/4\), \(s q'\ge-1/2\), and the derivative of \(s q^2/[6(2-q)]\) is at least \(-15/(12\cdot49)\). The denominator \(6(2-q)<12\) when \(0<s<1\), yielding a strict gain there. At \(s=1\) the six-clique term yields the strict gain. Both certified step values also strictly improve their Round 1 counterparts.

For the finite proof sample six distinct labelled vertices in \(Q\). Replacing a bounded number of independent samples by distinct samples costs \(O(1/D)\). There are three ways to test a structural inequality:

1. Fix up to four ordered roots and their induced type. A set of binary adjacency patterns to these roots defines \(A\) and its complement \(B\). Test the hereditary affine row \(2|E(Q[A])|/D^2-v|A|/D+C\) and the partition row (P), multiplied by the indicator of the root type.
2. Given the full \(Q\), independently include each vertex \(x\) in \(A\) with probability \((1-d_x/c)^2\) or its complement, where \(d_x=d_Q(x)/D\) and \(1/2\le c\le1\). These probabilities belong to \([0,1]\). Test the same inequalities and average. Two fresh samples per endpoint suffice for the squared term, since its unbiased feature is \(1-(Q_{x1}+Q_{x2})/c+Q_{x1}Q_{x2}/c^2\). The feature itself may be signed. Its conditional expectation is the inclusion probability. Use disjoint samples for the two endpoints.
3. For generic sparsity, impose the ordered edge-density threshold after conditioning on each stored anchor type, using two fresh endpoints. For both theorems add squares of rooted flag expectations: conditional on an ordered rooted type, two disjoint extension groups represent the product of two independent copies up to sampling error. Thus the expectation of the product of the same real flag vector is nonnegative in the limit.

For each witness form the convex mixture of offer polynomials and subtract the nonnegative linear combination of its rows. Its smallest value across all 156 graph orbits is a universal lower bound on the no-offer probability up to \(o(1)\). The code uses units of \(10^{-10}\) and checks the mixture sums exactly to one. Orbits are generated by permuting all six labels and use the smallest lexicographic-edge bit mask as representative. For square vectors the extra vertices are unlabelled and roots are fixed pointwise. Fractions in row construction, objective evaluation, and interval acceptance use Python's `Fraction`.

## 6. Completion, fixed schedules and other engines

The verifier covers \([3/5,1]\) by adjacent closed intervals. On each interval the exact lower bound exceeds \(z\alpha\) by more than \(10^{-6}\). For \(10^{-9}\le\alpha\le3/5\), the matching density in Appendix A gives \(s_D(\alpha)=\alpha(1-2z)(1-(1/2+z)\alpha)\). The composition \(g\circ s_D\) is concave and vanishes at zero, since \(s_D\) is concave and \(g\) is increasing and concave. Its secant slope from zero is decreasing in \(\alpha\), and the rational upper-square-root calculation at \(3/5\) certifies \(g(s_D(\alpha))>(z+10^{-3})\alpha\). Thus the absolute margin on this range exceeds \(10^{-12}\). Appendix C transfers the statistics of the original critical neighbourhoods through the colouring. In the hard range choose \(h=10^{-8}\), \(T=30/h\), and in the middle range \(h=10^{-14},T=50/h\). In each case \(2h/(1-h)+2^{-hT}\) is below the available margin. The resulting colouring contradicts criticality. For \(\alpha<10^{-9}\), Reed's published large-clique theorem yields the conjectured midpoint bound at large \(D\), which implies Theorem A. All parameter cuts and schedules are fixed before \(D\) tends to infinity. Theorem B follows from Appendix C with the palette overhead chosen below \(\eta\). [Reed, *ω, Δ, and χ*, Journal of Graph Theory (1998)](https://doi.org/10.1002/%28SICI%291097-0118%28199804%2927%3A4%3C177%3A%3AAID-JGT1%3E3.0.CO%3B2-K)

The cover has **31 intervals**. Its smallest margin over the upper endpoint's required saving is
\[
 \frac{4341904463075323968779}{949314240000000000000000000}
 \quad\text{on}\quad[57/64,143/160].
\]
The two generic witnesses give exactly \(22767117397/175000000000\) and \(2181080783653/10^{13}\) as their smallest orbit coefficients. The verifier also checks the polynomial remainder signs over their entire domains and tests finite examples independently: 1,278 offer graphs, 33,947 critical induced subsets, 511,225 five-colour list assignments up to within-part reordering for \(K_{4,4}\), and 180 larger multipartite assignments. A direct two-list obstruction checks the other side of \(\chi_\ell(K_{4,4})=3\). These finite examples supplement the general proofs.

The search also tested \(z=1/6\) and \(z=0.17\). The tested inequalities did not certify either universally. The difficult region moved towards \(\alpha\approx0.90\), where the clique term in (H2) has a material effect. The weakest interval of the present step certificate is not an upper bound on the best possible coefficient.

**Finite activation.** In this model truncating priorities at any \(p\) cannot improve the normalized saving \(1-\Pr(Z_p>0)/\mathbb E Z_p\). Count all surviving offers except the earliest one. Given that candidate \(v\) survives at priority \(s\), all its comparisons exceed \(s\). Its adjacent candidates cannot give an earlier offer. For every other candidate with priority below \(s\), comparisons shared with \(v\) pass automatically. On all remaining independent variables the probability that at least one such earlier offer exists is a nondecreasing function of \(s\): raising the cutoff retains each earlier success in this reduced experiment. Every candidate has the same survival density \((1-s)^M\,ds\). The normalized saving is the average of these nondecreasing conditional probabilities over \(0\le s\le p\) with this common weight, hence is nondecreasing in \(p\). This also holds with unsplit external comparisons. In particular full activation dominates every finite \(\gamma/M\) in the stated normalized experiment. An empty candidate graph with private comparisons still has marginal \([1-(1-p)^{M+1}]/(M+1)\), including its external comparisons.

**Non-uniform rounds.** A class-dependent retention rule changes the local statistic the next round sees. For instance, take two equal classes with all complementary edges inside the first class only. With retention rates \(1/2,1\) the limiting edge density changes from \(1/4\) to \(1/9\); interchanging the rates gives \(4/9\). A vertex's internal degree can also depend on which neighbour is the root. The present proof uses unequal palette shares for structural list colouring and uniform retention for the global iteration. A general multi-rate improvement would require global classes and valid conditional statistics at every root.

**Small clique number.** Published small-clique results provide strong bounds when the clique number grows slowly relative to the maximum degree. For example the explicit local theorem of Bonamy, Kelly, Nelson and Postle includes a term \(72d\sqrt{\log\omega/\log d}\). For fixed \(\omega/d=c>0\) this term divided by \(d\) tends to 72. Its other terms depend on clique growth or an additional neighbourhood-chromatic-number parameter. This theorem does not supply the desired constant from \(\omega\le0.05D\) alone. The bound proved here covers that regime by the critical-neighbourhood argument. [Bonamy, Kelly, Nelson and Postle, *Bounding χ by a fraction of Δ for graphs without large cliques*, JCTB](https://doi.org/10.1016/j.jctb.2022.06.002)

Molloy's published Theorem 2 gives the list bound \(200rD\log\log D/\log D\) for excluded clique order \(r\ge4\). At linear \(r\) this exceeds \(D\) for large \(D\). [Molloy, *Journal of Combinatorial Theory B* 134 (2019), 264–284](https://www.cs.toronto.edu/~molloy/2427-25/readings/k3f.pdf)

## Appendix A. Criticality, matching and triple packing

Suppose Theorem A fails. Fix the original $D,\omega$, let $k=\lceil(1-z\alpha)(D+1)\rceil$, and take a vertex-minimal induced subgraph $C$ which cannot be coloured with $k$ colours. Put $E=D+1-k$ and $W=\omega$. Thus $\Delta(C)\le D$ and $\omega(C)\le W$. Every proper induced subgraph of $C$ is $k$-colourable. The ambient degree scale continues to be **the original $D$**.

Let $H=C[S]$, $h=|S|$, and $Q_S=\overline H$. Colour $C-S$ with $k$ colours. A vertex $x\in S$ has a residual list of size at least
$$
 k-(D-d_H(x))=h-E-d_{Q_S}(x).
\tag{1}
$$
This list assignment on $H$ is uncolourable. We apply the following estimates to all subsets of each neighbourhood.

### A.1. The matching estimate with a stopping condition

For every matching of $m$ edges in $Q_S$,
$$
 e(Q_S)\ge (m-E)_+(h-m-E)_+ . \tag{2}
$$

Here is the list lemma used in the proof. A complete graph on $h$ vertices with a matching of $m$ edges deleted is list-colourable if each matched vertex has at least $m$ colours, the two lists of every matched pair have total size at least $h$, and each unmatched vertex has at least $h-m$ colours. If a pair has a common colour, give both that colour and delete it from the other lists. All three hypotheses hold with $(h-2,m-1)$, proving this case by induction. Otherwise each pair has disjoint lists. A set containing a whole pair has list union of size at least $h$. A set meeting each pair at most once has size at most $h-m$ and has a list this large if it contains an unmatched vertex. If all its vertices are matched, its size is at most $m$. Hall’s theorem finishes the proof. This is Kelly–Postle’s Lemma 4.2. [Kelly and Postle, *A local epsilon version of Reed’s conjecture*, JCTB 141 (2020)](https://doi.org/10.1016/j.jctb.2019.08.001)

Prove (2) by induction on $h$. Stop when either factor vanishes. Otherwise both untruncated factors are positive integers. Since even the subgraph $H$ cannot be coloured, at least one hypothesis of the list lemma fails. If a matched vertex has fewer than $m$ colours, its complement degree exceeds $h-m-E$ by (1). Removing it reduces the product in (2) by exactly $h-m-E$. If an unmatched vertex has fewer than $h-m$ colours, its complement degree exceeds $m-E$, exactly the decrease of the product upon its removal. If a matched pair has total list size less than $h$, its complement degrees sum to more than $h-2E$. Deleting the pair removes at least $h-2E$ edges and reduces the product by $h-2E-1$. Apply the induction hypothesis to the remaining set and matching in each case. Its residual lists can be obtained from a fresh colouring of the outside.

A maximal matching leaves at most $W$ vertices, as they form a clique of $H$. Write $x=h/D$, $e=E/D$, and $w=W/D$. Consequently, for $x\ge 2e+w$,
$$
 {2e(Q_S)\over D^2}\ge { (x-2e)^2-w^2\over2}.
\tag{3}
$$
Here and below $e(Q_S)$ denotes an edge count and $e$ without an argument is the parameter $E/D$. For every $v\ge0$, completing the square in (3) gives the hereditary affine bound
$$
 {2e(Q_S)\over D^2}\ge vx-C_K(v),\qquad
 C_K(v)=2ev+(v^2+w^2)/2. \tag{4}
$$
For $x\le2e+w$ its right side is at most $vw-(v^2+w^2)/2\le0$. Evaluating (3) at $x=1$ recovers $s_D(\alpha)$ up to $O(1/D)$, now with the stopping argument supplied.

### A.2. Removing independent triples before estimating list sizes

By (1), every nonempty $S$ has a vertex with complement degree at least $h-E+1-\chi_\ell(H)$. A maximal complementary matching gives $\chi_\ell(H)\le(h+W)/2$ by the list lemma just proved. In particular, if $Q_S$ is triangle-free then each of its neighbourhoods is independent in $Q_S$ and has size at most $W$. Therefore
$$
 |S|\le 2E+3W \quad\text{whenever }Q_S\text{ is triangle-free}. \tag{5}
$$
This uses criticality of the ambient graph. A clique bound on a general graph alone would not give (5).

Remove disjoint triangles of $Q_S$ until its remainder, of size $r$, is triangle-free. The ordinary colouring of $H$ can use one colour per removed triple and at most $(r+W)/2$ on the remainder. By (5),
$$
 \chi(H)\le (h-r)/3+(r+W)/2\le h/3+E/3+W.
$$
Use the published theorem of Noel, West, Wu and Zhu that $\chi_\ell(H)\le\max\{\chi(H),\lceil(h+\chi(H)-1)/3\rceil\}$. The $+1$ in the complement-degree estimate absorbs rounding. Combining with the matching estimate shows that $Q_S$ has a vertex of degree at least $f(h-2E,W)$, where
$$
 f(u,w)=\max\{0,(u-w)/2,\min(2u/3-w,5u/9-w/3)\}.
 \tag{6}
$$
The four successive formulas are $0$, $(u-w)/2$, $2u/3-w$, and $5u/9-w/3$, with breaks at $w,3w,6w$. [Noel, West, Wu and Zhu, European Journal of Combinatorics 43 (2015)](https://wrap.warwick.ac.uk/id/eprint/104278/)

Peel such a vertex from every remaining subset. Each complement edge is counted once. Monotonicity and homogeneity of $f$ give
$$
 {2e(Q_S)\over D^2}\ge 2\int_0^x f(y-2e,w)\,dy.
$$
The integral is convex. The cost of a supporting line of slope $v\ge0$ is
$$
\begin{split}
 C_P(v)={}&2ev+w b_1+b_1^2/2
   +3w(b_2-b_1)/2+3(b_2^2-b_1^2)/8\\
 &+3w(v-b_2)/5+9(v^2-b_2^2)/20,\\
 b_1={}&\min(v,2w),\qquad b_2=\min(v,6w).
\end{split}\tag{7}
$$
Indeed, the inverse of the positive slope $2f(y-2e,w)$, after subtracting $2e$, has successive formulas $w+v$, $3w/2+3v/4$, and $3w/5+9v/10$. Integrating that inverse from zero to $v$ gives (7). Together (4) and (7) prove
$$
 2e(Q_S)/D^2\ge vx-\min(C_K(v),C_P(v)). \tag{8}
$$

We also need neighbourhoods of exactly $D$ vertices. Embed $C$ as an induced subgraph of a $D$-regular graph by repeatedly doubling the current graph and joining corresponding deficient vertices by a matching. Each such edge adds an isolated vertex to each endpoint’s neighbourhood, and leaves triangles at every old root unchanged. Inductively each final neighbourhood is an original one padded with isolates. In its complement the added vertices are universal. Both underlying density lower bounds (3), truncated to zero below $2e+w$, and the integral following (6) extend to every subset after padding, up to $O(1/D)$. To see this, adding $j$ universal vertices to a set of size $h$ raises the normalized ordered edge count by $((h+j)^2-h^2-j)/D^2$. Both continuous lower bounds have derivative at most $2x$ for $0\le x\le1$. Integrate the derivative and use $j\le D$. This proves (8) with uniform $O(1/D)$ error. The same embedding pads any $s$-sparse graph while preserving its neighbourhood edge bound.


## Appendix B. Proof of the base offer and density estimates

The independent-set procedure in this section applies to any graph $J$ with maximum degree at most $M$. Give every vertex an independent uniform priority on $[0,1]$. It receives an offer if it beats all its neighbours by having smaller priority. Give each vertex $M-d_J(v)$ additional private uniform comparisons. Offers form an independent set and each vertex receives one with probability $1/(M+1)$.

For a test set of at most $M$ candidates, split any comparison variable outside the set used at several candidates into independent copies. This can only increase the chance of at least one offer. Conditional on all other priorities, assign the old variable to the eligible candidate of smallest priority among its users, and fresh independent variables to the others. If the old variable permitted any offer among its users, it permits this one. The choice of recipient is independent of the old variable. Repeat for every shared outside variable. Add isolated candidates with all-private comparisons up to $M$ candidates in total. The original chance of no offer is at least the chance of no offer in this split and padded experiment.

Let $H$ be the candidate graph and $Q=\overline H$. For an independent $j$-set of $H$ let $U_i(\pi)$ be the number of different comparisons of the first $i$ candidates in an ordering $\pi$. Its joint survival probability is exactly
$$
 \sum_{\pi}\prod_{i=1}^{j}(U_i(\pi)+i)^{-1}. \tag{9}
$$
After the transform $t=-\log(1-\xi)$ the variables are independent exponentials of rate one. Order the candidate times in decreasing order. On integrating over the consecutive nonnegative time differences, each difference has decay rate $U_i+i$, from the comparisons and candidate densities respectively. This proves (9). The **leading weight** is obtained by multiplying by $M^j$ and dropping $+i$ in the denominators. Since $U_i\ge M$, its difference from $M^j$ times (9) is at most $j!j(j+1)/(2M)$, uniformly for fixed $j$. For any two different vertices the joint offer probability is at most $2/((M+1)(M+2))$, including before splitting.

Let $Z$ count offers in the padded model and $m_j=\mathbb E\binom Zj$. We have $5m_5\le m_4$. Given a surviving independent four-set, let $d$ be the number of *candidate* variables appearing in its comparison union. At most $M-d$ other candidates can extend it. For each eligible extension, its own priority and at least $M-d$ of its comparison variables are independent of the conditioning. Its conditional survival probability is at most $1/(M-d+1)$. Sum and divide by five. Since $\mathbb EZ=M/(M+1)$, the fifth Bonferroni bound now gives
$$
 \Pr(Z=0)\ge m_2-m_3+4m_4/5. \tag{10}
$$
We record two six-vertex polynomial bounds for (10). All displayed moment formulas from here carry a uniform additive $O(M^{-1})$ when independent samples are replaced by injective samples. There are finitely many monomials with bounded coefficients. Fractions involving $1-b$ below are used *before* this replacement and are eliminated by the finite charging argument.

Write $K_j$ for the indicator that the first $j$ candidates form a clique in $Q$. Sample uniformly. For a pair let $b=b_{12}$ be the fraction of all candidates adjacent to both in $H$, $c$ the fraction adjacent to both in $Q$, and $d=1-b-c$. On a triangle of $Q$ put
$$
 x=b_{12}/2,\quad z_3=(b_{12}+b_{13}+b_{23})/3,\quad
 h_3=|N_H(1)\cap N_H(2)\cap N_H(3)|/M,\quad y=z_3-h_3/3 .
$$
Here $0\le x\le1/2$ and $0\le y\le2/3$. Formula (9) gives the leading pair weight $(1-b/2)^{-1}$ and gives the leading triple weight by averaging $((1-x)(1-y))^{-1}$ over its orderings.

On a four-clique of $Q$, write $\bar b$ for the mean of its six pair overlaps. For a random ordering, the expected normalized union of the first $i$ comparison sets is at most $i-(i-1)\bar b$. This follows by subtracting each subsequent set’s intersection with the first. The product of reciprocals of positive coordinates is convex, by log-convexity. Apply Jensen in (9) and expand the first three terms of the resulting product $\prod_{a\in\{1/2,2/3,3/4\}}(1-a\bar b)^{-1}$. Thus the common contribution to either bound from fourth moments is at least
$$
 F_4={1\over30}\mathbb E K_4(1+23\bar b/12+355\bar b^2/144). \tag{11}
$$

**Polynomial $F_2$.** Let
$$
 \Psi(x,y)=\sum_{i+j<3}x^iy^j+6x^3+3x^2y+3xy^2+3y^3,
$$
where indices in such sums are nonnegative. It upper bounds $((1-x)(1-y))^{-1}$ since the remainder after total degree two is $x^3/((1-x)(1-y))+(x^2y+xy^2+y^3)/(1-y)$. The truncated geometric series for the pair gives
$$
 F_2={1\over2}\mathbb E K_2\sum_{i=0}^4(b/2)^i
       -{1\over6}\mathbb E K_3\Psi(x,y)+F_4. \tag{12}
$$
Equations (9)–(11) prove $\Pr(Z=0)\ge F_2-O(1/M)$ directly.

**Polynomial $F_1$.** Retain the saving from the triple intersection in the union of comparison sets. Replacing $y$ with $z_3$ in the triple upper bound adds exactly
$$
 {h_3\over3(1-x)(1-z_3)(1-y)}
 \ \ge\ {h_3\over3}\sum_{i+j+k\le2}x^i z_3^j y^k .
$$
For finite distinct triples $z_3<1$. Convexity of $1/(1-u)$ and Chebyshev’s sum inequality show that averaging $((1-x)(1-z_3))^{-1}$ over the pair in the triple is at most the mean of $1/((1-b/2)(1-b))$ over its three overlaps. Indeed the factor $1/(1-z_3)$ is at most the mean of $1/(1-b)$, and the product of means of the two increasing functions is at most their mean product.

Allocate the excess over one of this last bound to the three constituent pairs. A pair extends to exactly $cM$ triangles of $Q$. After extracting the base pair and triangle counts, the remaining lower bound on $m_2-m_3$ per pair, in units of $M^{-2}$, is
$$
 {b\over2-b}-{cb(3-b)\over3(2-b)(1-b)}
 ={b^2\over3(2-b)}+{db(3-b)\over3(2-b)(1-b)}. \tag{13}
$$
This identity holds with $d=1-b-c$. For the incidence monomial $d$, the fraction with exactly one adjacency to the two endpoints in $Q$ differs from this $d$ by $O(1/M)$. Use that substitution only after replacing its coefficient by the bounded polynomial below. In fact $(3-b)/(3(2-b)(1-b))=2/(3(1-b))-1/(3(2-b))$. Expanding both summands on the right of (13) gives nonnegative series. In the ordered-sample expectation, with the factor $1/2$ for the pair included, put
$$
 P(b,d)=\sum_{i=2}^{4}{b^i\over3\,2^i}
    +{d\over2}\sum_{i=1}^{3}\left({2\over3}-{1\over3\,2^i}\right)b^i .
$$
We obtain $\Pr(Z=0)\ge F_1-O(1/M)$, where
$$
 F_1={\mathbb E K_2\over2}-{\mathbb E K_3\over6}
      +\mathbb E[K_2P(b,d)]
      +{1\over18}\mathbb E\left[K_3 h_3\sum_{i+j+k\le2}x^i z_3^j y^k\right]+F_4 .
 \tag{14}
$$

**A bound valid at every density.** Put $s=\mathbb E K_2$, $t=\mathbb E K_3$, and $B_1=\mathbb E[K_2 b]$, using independent sampling. If $W_{ij}$ is the adjacency indicator of $Q$, let $p_i$ be the normalized degree of its $i$th vertex. Expanding $\mathbb E(W_{12}-p_1-p_2+s)^2\ge0$ gives $2\mathbb E p_1^2\le s+s^2$. Thus $B_1=s-2\mathbb E p_1^2+t+O(M^{-1})\ge t-s^2-O(M^{-1})$. The trace bound on the adjacency matrix gives $t\le s^{3/2}$ by the $\ell^2$ bound on the $\ell^3$ norm of its eigenvalues. By (13) and Cauchy–Schwarz the extra pair contribution is at least $B_1^2/(12s)$. For fixed $s>0$ the lower bound on $m_2-m_3$ is therefore $s/2-t/6+[t-s^2]_+^2/(12s)-o(1)$. This is decreasing in $t\in[0,s^{3/2}]$ and substitution of the upper endpoint gives $g(s)+s^2(1-\sqrt s)^2/12$. The four-clique density is at least $[6s-5]_+$ by the union bound on its six edges. This proves the weaker continuous estimate used as a baseline in §5. It is increasing on $[0,1]$ since $g'\ge1/4$ and the derivative of the added smooth term is at least $-1/12$.


## Appendix C. From local offers to a proper colouring

Here is the transfer argument, including the statistics that must survive a round. This detail matters because criticality of the initial graph need not persist after vertices receive colours.

Start with the $D$-regular embedding from Appendix A, called $Y$. Fix a rational $0<h<1/2$ and an integer $T$ before $D$ tends to infinity. Write $\mu=1-h$, $R_i=\mu^i$ for $0\le i\le T$. At round $i<T$ let $J$ be the subgraph induced by uncoloured vertices. Use
$$
 M_i=\lceil R_iD+D^{9/10}\rceil,\qquad
 L_i=\min\{L\in\mathbb N:(M_i/(M_i+1))^L\le\mu\}.
 \tag{18}
$$
We shall have $M_i\ge\Delta(J)$. The lists all have size $L_i$. Initially use $L_0$ common fresh colours. For each distinct colour in the working lists generate a fresh independent offer set on **all** of $J$, independently across colours. A vertex may take an offer only from its own list. Give each vertex with at least one such offer one of them, using any deterministic tie rule. Each colour is offered on an independent set, so this is a proper partial colouring. At remaining vertices delete from the working list every colour offered to a neighbour who had it in their list. Refill from a common block of globally fresh colours and trim to the next working size. Each surviving or added colour is available. Vertices removed in a round are exactly those with at least one eligible offer.

**One-round estimates.** Fix the entire history so far. The probability of retention at each vertex is $(1-1/(M_i+1))^{L_i}=\mu+O(D^{-1})$. For a fixed tuple of $j\le6$ distinct vertices, the chance they all remain is the product of their individual retention probabilities plus $O(D^{-1})$, uniformly over the lists. For one colour, exclude all vertices not listing it. Among the others the individual probabilities are $1/(M_i+1)$ and each pair probability is $O(M_i^{-2})$ by (9) with unsplit comparisons. Two terms of Bonferroni bound the difference from the independent no-offer product by $O_j(M_i^{-2})$. Multiply over $O(D)$ colour labels using that all factors are at most one. The number of labels is $O(D)$ because $T$ is fixed, each round uses a common fresh block of at most $O(D)$, and $M_i=\Theta(D)$.

At every vertex $f$ of the original host, track the number of ordered distinct $j$-tuples in its original neighbourhood that remain uncoloured and induce each prescribed labelled graph, for $1\le j\le6$. After a round the conditional expectation of each count is its starting value times $\mu^j$ with error $O(D^{j-1})$. At a vertex with a working list, also track the number of its colours offered to an eligible neighbour, whether or not the vertex itself remains. Its expectation is at most $(p+o(1))L_i$ whenever $p+o(1)$ bounds the chance that the independent set for a single colour hits the current neighbourhood. Its summands are independent over colours.

These estimates hold simultaneously with errors $O(D^{j-1/4})$ for tuple counts and $O(D^{3/4})$ for list deletions, for some outcome of the round. Here are the concentration and dependency details. For each fixed root and colour, in its current neighbourhood of size at most $D$, the chance of any offer with priority above $r=(\log D)^2/M_i$ is at most $D\exp(-M_i r)$. The number of priorities below $r$ has mean $O(\log^2 D)$ and is a sum of independent Bernoulli variables. Chernoff’s inequality shows that more than $\log^3 D$ such priorities occur with probability smaller than $D^{-A}$ for each fixed $A$ and sufficiently large $D$. For the analysis at this root, truncate a colour’s offers there to the empty set if they exceed $\log^3D$. The probability that any truncation occurs is smaller than every inverse polynomial. Its contribution to expectations is negligible because counts are at most $D^j$.

The independent coordinates for bounded differences at a fixed root are the random data for each colour. Changing one truncated coordinate changes the retention status of at most $2\log^3 D$ neighbours and hence at most $2jD^{j-1}\log^3D$ ordered tuples. McDiarmid’s inequality at deviation $D^{j-1/4}$ gives tail probability $2\exp(-\Omega(D^{1/2}/\log^6D))$. The untruncated bad event inherits a superpolynomially small probability. Hoeffding’s inequality gives the same required inverse-polynomial control of the colour-deletion count. A bad event uses underlying priority variables within distance two of its root in $Y$ and the private comparisons at neighbours. Disjoint radius-two balls give independent event families even though the same named colours are used. There are a fixed number of events per root and dependency degree $O(D^4)$. The symmetric Lovász local lemma, for example in the form $4p_{\rm bad}(d+1)\le1$, supplies the simultaneous outcome. This conditional argument is applied afresh after fixing the preceding successful rounds.

**Iteration.** Induction now gives the round-$i$ counts equal to $R_i^j$ times their original counts plus $O(D^{j-1/4})$ at every original root. In particular current degrees at uncoloured roots are $R_iD+O(D^{3/4})$, giving $M_i\ge\Delta(J)$ for large $D$. The induction starts with degree $D$ and the exact initial counts. After dividing by $M_i^j$, the frequencies of all patterns of order at most six agree with their original frequencies up to $o(1)$. Padding the current neighbourhood with $M_i-|N_J(f)|=o(D)$ isolates affects those frequencies by $o(1)$. Consequently every six-vertex lower bound on $\Pr(Z=0)$ obtained in §5 continues to apply to every root in every round, with uniform $o(1)$. For the continuous bound in §5 the edge-density lower bound is retained and the continuous bound is increasing. For the threshold rows in Theorem B an $o(1)$ error in the original density threshold contributes only $o(1)$ in the finite linear witness. This also explains why no new clique-number assumption on the residual graph is needed.

**Palette cost.** Suppose the local no-offer bound is at least $1-p-o(1)$ throughout. We have $L_i=(-\log\mu)R_iD+o(D)$ by (18), and $L_{i+1}\le L_i$. After each round the number of new colours needed to restore every list is at most $pL_i+o(D)$, since the same fresh block can be used at every vertex. The residual graph has a greedy completion with $R_TD+o(D)$ fresh colours. Using $\sum_{i<T} R_i=(1-R_T)/h$ and $-\log(1-h)\le h/(1-h)$, the total divided by $D$ is at most
$$
 -\log\mu+p(-\log\mu)(1-R_T)/h+R_T+o(1)
 \le p+2h/(1-h)+R_T+o(1). \tag{19}
$$
All $o(1)$ errors are uniform in the graph and in $\alpha$. They may depend on the fixed $h,T$. The schedule is an exact geometric recurrence. In particular $(1-h)^{1/h}<1/2$ when $1/h$ is integral, by Bernoulli’s inequality applied to $(1+h/(1-h))^{1/h}$.

For the density theorem choose $h$ small enough and then $T$ large enough that $2h/(1-h)+R_T<\eta/2$. Apply (19) with $p=1-B_2(s)$ and take $D$ large. Here use the Round 2 value of the no-offer bound in §5.

