# A fractional coloring bound below 7/2 for triangle-free graphs of maximum degree four

**Round 1 research proof, 4 December 2026.** For every finite simple triangle-free graph of maximum degree at most four, and every nonnegative real vertex weight, some independent set carries at least **2323/8018** of the total weight. Consequently its fractional chromatic number is at most **8018/2323 ≈ 3.451571244**. For maximum degree at most five the corresponding bound is **31899/8240 ≈ 3.871237864**. The first bound reduces the gap between the known example at 3.25 and the Molloy–Reed upper bound at 3.5 by more than 0.0484.

The proof keeps the positive remainder when a vertex at distance two loses a neighbor. A polynomial for each two-edge path pays for part of that remainder in a weighted deletion induction. The proof uses finite graphs throughout. The only analytic ingredients are elementary real calculus and compactness of a finite-dimensional cube. The table gives convenient weaker rational bounds with denominator dividing 10000. Section 5 certifies the sharper headline fractions from the same recurrence.

| Degree cap $d$ | Bound $C_d$ | $(d+3)/2$ |
|---:|---:|---:|
| 4 | 3.4516 | 3.5 |
| 5 | 3.8713 | 4 |
| 6 | 4.2674 | 4.5 |
| 7 | 4.6454 | 5 |
| 8 | 5.0087 | 5.5 |
| 9 | 5.3600 | 6 |
| 10 | 5.7010 | 6.5 |
| 11 | 6.0332 | 7 |
| 12 | 6.3577 | 7.5 |
| 13 | 6.6754 | 8 |
| 14 | 6.9870 | 8.5 |
| 15 | 7.2931 | 9 |
| 16 | 7.5942 | 9.5 |

## 1. Weighted statement and reduction to regular graphs

Write $\mathcal I(G)$ for the independent sets and $\alpha_w(G)=\max_{I\in\mathcal I(G)}\sum_{v\in I}w_v$. We prove $\alpha_w(G)\ge w(V)/C_d$ for every $w\ge0$. The finite fractional coloring LP minimizes $\sum_I x_I$ over $x_I\ge0$ with $\sum_{I\ni v}x_I\ge1$ for every $v$. Its dual maximizes $\sum_v w_v$ over $w\ge0$ with $w(I)\le1$ for every independent set. Thus the weighted inequality bounds the dual objective by $C_d$, and strong LP duality bounds the primal by the same number. Conversely, multiplying the vertex constraints by arbitrary nonnegative weights and summing gives $w(V)\le C_d\alpha_w(G)$ from any coloring of cost at most $C_d$. Normalizing the coloring masses by $C_d$ and assigning unused probability to the empty set gives inclusion probability at least $1/C_d$ at every vertex.

Take two disjoint copies of a graph of maximum degree at most $d$. Join corresponding copies of each vertex of degree less than $d$. These new edges form a matching between the copies, so no triangle is created. Every deficient vertex gains one in degree. After at most $d$ doublings the graph is $d$-regular and contains the original as an induced subgraph. Extend $w$ by zero and restrict the resulting independent set. The empty graph satisfies the claim directly. Henceforth fix a finite $d$-regular triangle-free ambient graph $G$, $d\ge4$. All neighborhoods in polynomials refer to this fixed graph even when vertices have been deleted.

## 2. A finite weighted deletion induction

Give each vertex an auxiliary coordinate $a_v\in[0,1]$. Its support $H=\{v:a_v>0\}$ is the current vertex set. The objective weights $w_v$ are arbitrary and remain fixed. Let $b_v=\sum_{y\sim v}a_y$. Write $a^{[z]}$ for $a$ with every coordinate in $N[z]$ set to zero. At a fixed support define the operator
$$
 Lh(a)=D_F h(a)+\sum_{z\in H}a_z\big(h(a^{[z]})-h(a)\big),
 \qquad F_v=a_v(b_v-d).
$$
Here $D_F$ is the one-sided derivative along $a+\epsilon F$ at $\epsilon=0$. This direction stays feasible for small positive $\epsilon$, because $0\le b_v\le d$. No evolution equation has to be solved.

Use the function
$$
 f(x)=\int_0^1\frac{1-t}{1-t+tx}\,dt
 =\frac{1-x+x\log x}{(x-1)^2},
 \quad f(0)=1,\quad f(1)=1/2.
$$
The closed form applies for $x>0$, $x\ne1$. Integration gives the displayed values by continuity. The integral shows that $f$ is decreasing and convex, $0\le f\le1$, and the closed form gives $f(x)\to0$ as $x\to\infty$. Differentiation for $x>0$ gives
$$
 x(x-1)f'(x)+(1+x)f(x)=1. \tag{1}
$$
Put $h_v(a)=f(b_v/a_v)$ on $H$, and $h_v(a)=0$ off $H$.

**Deletion lemma.** Suppose $P_v$ is a polynomial with nonnegative coefficients, every monomial of which contains the variable $a_v$. If throughout the cube, on each support,
$$
 a_v+L(h_v+P_v)(a)\ge0 \qquad (v\in V), \tag{2}
$$
then
$$
 \alpha_w(G[H])\ge \Phi(a),\qquad
 \Phi(a)=\sum_v w_v\big(h_v(a)+P_v(a)\big).
$$

**Proof.** Induct on $|H|$, starting at the empty set. On the fixed positive support $H$, take a sequence approaching the supremum of $\Phi$. Scaling all live coordinates by the same positive factor preserves every ratio and makes every polynomial weakly increase when the factor is at least one. We may therefore take the largest coordinate to be one. Pass to a convergent subsequence in the closed cube, with limit $a^*$ and nonempty support $S\subseteq H$.

If $S\ne H$, let $B$ be the vertices in $H\setminus S$ adjacent to $S$, and let $T=H\setminus(S\cup B)$. At vertices of $S$, the demands converge to their values at $a^*$. At vertices of $B$ the ratios go to infinity and their demands go to zero. Every polynomial converges to its value at $a^*$ and vanishes there if its root is outside $S$. At vertices of $T$, restricting each vector in the sequence to $T$ removes nonnegative mass from the numerator of its ratio, so only increases its demand. Positivity of the polynomials and the induction hypothesis on $T$ bound the sum of these weighted demands by $\alpha_w(G[T])$. Consequently the supremum is at most
$$
 \Phi(a^*)+\alpha_w(G[T])
 \le\alpha_w(G[S])+\alpha_w(G[T])
 \le\alpha_w(G[H]).
$$
The last inequality holds because there are no edges between $S$ and $T$.

If $S=H$, continuity on the fixed support gives a global maximizer $a^*$. At this maximizer $D_F\Phi\le0$. An isolated live vertex has constant demand one on this support, so requires no derivative at zero. Sum (2) against $w_v\ge0$. Subtracting the nonpositive directional derivative gives
$$
 \sum_{z\in H}a_z^*\big[w_z+\Phi((a^*)^{[z]})-\Phi(a^*)\big]\ge0.
$$
At least one summand has a nonnegative bracket. Apply induction after deleting $N[z]$, then add $z$ to that independent set. This reaches the supremum, completing the induction. ∎

## 3. The gain along a two-edge path

For $0\le r\le x$, $x>0$, write
$$
 D(x,r)=f(x-r)-f(x)+r f'(x),\qquad D_d=D(d,1)>0 .
$$
For fixed $x$, $D(x,0)=0$ and $D(x,r)$ is convex as a function of $r$. Therefore $D(x,r_1+r_2)\ge D(x,r_1)+D(x,r_2)$ when the sum is at most $x$. This follows by bounding each term by its proportional share of $D(x,r_1+r_2)$ on the chord from zero.

Fix a live vertex $v$ with $b_v>0$ and put $x=b_v/a_v$. For $z\notin N[v]$, deletion at $z$ reduces the ratio by
$$
 r_z=\sum_{y\in N(v)\cap N(z)} a_y/a_v .
$$
The directional derivative of the ratio is
$$
 D_F x=\frac{1}{a_v}\sum_{y\sim v}a_y b_y-xb_v .
$$
Triangle-freeness places every neighbor of $y\sim v$ other than $v$ outside $N[v]$. Therefore
$$
 \sum_{z\notin N[v]}a_z r_z
 =\frac{1}{a_v}\sum_{y\sim v}a_y(b_y-a_v),
 \qquad D_Fx-\sum_{z\notin N[v]}a_zr_z=x(a_v-b_v).
$$
Deletions centered in $N[v]$ remove the demand at $v$. Combining these identities, the constant and linear terms in $a_v+Lh_v$ sum to
$$
 a_v\,[1-(1+x)f(x)+x(1-x)f'(x)]=0
$$
by (1). The remaining expression is exactly $\sum_{z\notin N[v]}a_zD(x,r_z)$.

For the integrand of $f$, the corresponding remainder is
$$
 \frac{(1-t)t^2 r^2}
 {(1-t+tx)^2(1-t+t(x-r))},\qquad 0<t<1.
$$
Substitute $r=a_y/a_v$ for a live $y\sim v$. Clearing the three factors of $a_v$ gives numerator $(1-t)t^2 a_v a_y^2$ and denominator
$$
 [a_v(1-t)+t b_v]^2 [a_v(1-t)+t(b_v-a_y)].
$$
Since $a_v\le1$, $b_v\le d$ and $b_v-a_y\le d-1$, this denominator is at most $[1-t+td]^2[1-t+t(d-1)]$. Integrating gives $D(x,a_y/a_v)\ge a_v a_y^2D_d$. Using superadditivity when several paths end at the same $z$ now gives the pointwise inequality
$$
 a_v+Lh_v(a)\ \ge\ D_d\sum_{v\sim y\sim z,\ z\ne v} a_v a_y^2 a_z . \tag{3}
$$
A zero coordinate contributes zero on the right. If $v$ is dead both sides vanish. If $v$ is live with $b_v=0$, deletion at $v$ costs exactly its constant demand one and both sides again vanish. Counting paths separately in (3) is valid even in the presence of four-cycles.

## 4. Converting the gain into a finite polynomial

For each path $v,y,z$ in (3), start with an exponent vector $m$ giving exponents $1,2,1$ at the three distinct vertices. Write $M_m=\prod_{i:m_i>0}a_i^{m_i}$, $k=\sum_i m_i$, $S=\operatorname{supp}m$, and $s=|S|$. All extensions below increase one exponent in $N[S]$. Hence $S$ stays connected, contains the original path, and the original middle vertex has exponent at least two.

For $j\in N[S]$ define $c_m(j)=\sum_{i\sim j}m_i-1$. Every such $j$ has a neighbor in $S$, including $j\in S$ because $S$ is connected and has at least three vertices. Thus $c_m(j)\ge0$. Differentiating the monomial contributes $M_m(\sum_i m_i b_i-dk)$. Deleting at a vertex of $N[S]$ destroys the monomial. These statements also hold if a factor already vanishes. It follows that
$$
 LM_m=-dk M_m+\sum_{j\in N[S]}c_m(j)M_{m+e_j}. \tag{4}
$$
Here $e_j$ increases only coordinate $j$.

Take the cutoff $K=28$. Define $Q_m=0$ at $k=K$ and recursively, for $k<K$, set
$$
 Q_m=\frac{M_m+\sum_{j\in N[S]}c_m(j)Q_{m+e_j}}{dk}. \tag{5}
$$
All coefficients are nonnegative, and every term contains the whole original path. Descending induction using (4) proves $LQ_m\ge-M_m$. The base is $0\ge-M_m$. At the induction step the terms $c_m(j)M_{m+e_j}$ cancel. Taking
$$
 P_v=D_d\sum_{v\sim y\sim z,\ z\ne v}Q_{e_v+2e_y+e_z}
$$
in the deletion lemma proves (2) by (3). Equations (3)–(5) are the extra contribution beyond the first-order local Shearer bound.

It suffices to evaluate a lower bound for (5) at the all-ones vector. Let $C=\sum_{j\in N[S]}c_m(j)$ and $A=\sum_{j\in S}c_m(j)$. Since $G$ is $d$-regular and $G[S]$ has at least $s-1$ edges,
$$
 C=dk-|N[S]|\ge dk-(d-1)s-2=:B.
$$
Indeed at most $ds-2(s-1)$ edges leave $S$, and every vertex of $N[S]\setminus S$ uses at least one. Also
$$
 A=\sum_{i\in S}m_i\deg_{G[S]}(i)-s\ge k-1 .
$$
The unweighted internal degrees sum to at least $2(s-1)$. The extra $k-s$ units of exponent each contribute at least one, and one extra unit at the original middle vertex contributes at least two.

For $3\le s\le k-1$ set $T_{K,s}=0$ and
$$
 T_{k,s}=\frac{1+(k-1)T_{k+1,s}+[dk-(d-1)s-2-(k-1)]T_{k+1,s+1}}{dk}. \tag{6}
$$
The last coefficient equals $(d-1)(k-s)-1\ge0$. Each row is nonnegative and nonincreasing with $s$, by descending induction since the last coefficient and both child values are nonincreasing. Suppose the child polynomials are at least the indicated child values at the all-ones vector. Their weighted sum in (5) is at least
$$
 C T_{k+1,s+1}+A(T_{k+1,s}-T_{k+1,s+1})
 \ge B T_{k+1,s+1}+(k-1)(T_{k+1,s}-T_{k+1,s+1}).
$$
Thus $Q_m(\mathbf 1)\ge T_{k,s}$. Every root starts $d(d-1)$ paths. The deletion lemma, first on the regular graph and then by extension by zero, proves
$$
 \boxed{\alpha_w(G)\ge \big[f(d)+d(d-1)D_d T_{4,3}\big]w(V).} \tag{7}
$$
The induction works with every nonnegative real objective vector. It has no assumption on minimum degree, girth beyond triangle-freeness, connectivity, or order in the final bound.

## 5. Rational certificates

Identity (1) gives
$$
 d(d-1)D_d=1+d(d-1)f(d-1)-(d^2+1)f(d).
$$
To bound $f(j)$ by rationals put $z=(j-1)/(j+1)$. For $j>1$,
$$
 0\le \log j-2\sum_{i=0}^{127}\frac{z^{2i+1}}{2i+1}
 \le \frac{2z^{257}}{257(1-z^2)}.
$$
Integrating the geometric series for $1/(1-z^2)$ proves the expansion and bounding the denominators of the omitted terms proves the tail estimate. Denote the resulting endpoints for $f(j)$ by $l_j,u_j$. The exact rational expression checked against $1/C_d$ in each row is
$$
 l_d+T_{4,3}\,[1+d(d-1)l_{d-1}-(d^2+1)u_d].
$$
The bracket is positive in every row. As a short independent check of the headline threshold, even discarding every child in (5) gives $T_{4,3}\ge1/(4d)$. At $d=4$ the same rational test with $1/16$ in place of $T_{4,3}$ already gives $\alpha_w(G)>(25/87)w(V)$ for positive total weight, or $\chi_f(G)\le87/25=3.48$. At cutoff 28 the verifier also checks the same lower expression against $2323/8018$ at degree four and $8240/31899$ at degree five. These yield the sharper headline fractions.

### A short rational-function proof of the strict degree-four threshold

There is also a certificate for $C=349/100=3.49$ with one quartic monomial per path, no deeper recursion, and no logarithms. This gives a smaller first target for formalization.

Set $N=512$ and replace $f$ throughout sections 2–4 by the rational function
$$
 g(x)=\frac1N\sum_{j=1}^{N-1}\frac{1-t_j}{1-t_j+t_j x},\qquad t_j=j/N.
$$
It is decreasing, convex, tends to zero at infinity and has $g(0)=(N-1)/N\le1$. For $x>0$ the expression $(1+x)g(x)+x(x-1)g'(x)$ is the right-endpoint average of
$$
 K_x(t)=\frac{(1-t)((1+x)(1-t)+2xt)}{(1-t+tx)^2}.
$$
The omitted right endpoint $t=1$ contributes zero. With $u=xt/(1-t)$ this equals $(1+x+2u)/(1+u)^2$, whose derivative in $u$ is $-2(x+u)/(1+u)^3$. Thus $K_x$ is decreasing. The rational function $A_x(t)=t(1+x-t)/(1-t+tx)$ has derivative $K_x(t)$ and endpoint values zero and one. The mean-value theorem on each grid interval gives $K_x(t_j)/N\le A_x(t_j)-A_x(t_{j-1})$. Summing gives $(1+x)g+x(x-1)g'\le1$. Accordingly the linear terms in section 3 are nonnegative. At an isolated vertex their contribution is $a_v(1-g(0))\ge0$.

The remainder estimate holds term by term for $g$. Use just $Q_m=M_m/16$ for each initial path at $d=4$. Equation (4) gives $LQ_m\ge-M_m$ immediately. The exact starting coefficient is
$$
 \frac1{512}\sum_{j=1}^{511}
 \left(\frac{1-t_j}{1+3t_j}
 +\frac34\frac{(1-t_j)t_j^2}{(1+3t_j)^2(1+2t_j)}\right)
 >\frac{100}{349}>\frac27 .
$$
The verifier checks this single rational sum directly. The deletion lemma therefore gives the stated weighted bound on every finite graph in the class.

For the lower example $C_{13}(1,5)$, the four generators are $\pm1,\pm5$. Their pairwise differences avoid the generator set, so there is no triangle. The vertices $0,2,4,6$ form an independent set. If five vertices were independent, their five positive cyclic gaps would each be at least two and sum to 13. The possible multisets are $5,2,2,2,2$, $4,3,2,2,2$ and $3,3,3,2,2$. The first contains a gap of five. Each other case has consecutive gaps of two and three somewhere on the cycle, producing distance five. Thus the independence number is four. The uniform objective therefore gives $\chi_f\ge13/4$. Translating a size-four independent set by a uniform residue includes each vertex with probability $4/13$, giving equality. The value 3.25 remains a lower bound for the universal optimum.

## 6. An additional bound at girth seven

For maximum degree four and girth at least seven, the random-priority greedy independent set gives
$$
 \chi_f(G)\le\frac{162701549018239795200000}{50140097512491670794133}
 <\frac{649}{200}=3.245<\frac{17}{5}.
$$

Attach disjoint finite trees at each deficient original vertex to give it degree four, branching each new vertex to degree four until depth three from its attachment root. Around any original root $v$ the nonbacktracking paths out to depth three then form distinct tree vertices. Otherwise their union would yield a cycle of length at most six. Edges between depth-three vertices may occur and will play no role.

Give all vertices independent uniform arrival times in $[0,1]$, and add a vertex in arrival order if it has no previously added neighbor. To lower-bound admission at the root, treat every depth-three vertex as a possible blocker at its own arrival time, regardless of its true status. At depth two, a vertex earlier than its parent is certainly admitted if none of its children is a possible earlier blocker. At depth one, an earlier vertex is a possible blocker only if no earlier child was certainly admitted. Finally $v$ is admitted whenever no child is a possible earlier blocker. All child tests along this recursion concern only children earlier than their parent, so the parent could not have stopped such a child. Distinct branches use disjoint arrival times. These implications hold for each arrival ordering, including when a depth-three vertex has neighbors elsewhere.

Write $q_1(x)=1-x$ for the probability that a leaf arrival is later than $x$, and put $q_{i+1}(x)=1-\int_0^x q_i(t)^3\,dt$ for $i=1,2$. Conditioning on the time of each child and using independence of its three branches shows that a depth-two child has no certified admission before $x$ with probability $q_2(x)$, and a depth-one child has no possible admission before $x$ with probability $q_3(x)$. The root is therefore admitted with probability at least
$$
 \int_0^1 q_3(t)^4\,dt
 =\frac{50140097512491670794133}{162701549018239795200000}.
$$
The verifier integrates these polynomials over the rationals. Restrict the resulting independent set to the original graph and use linearity for arbitrary weights. This improves the stated Pirot–Sereni girth-seven comparison. Random-priority tree analyses have substantial prior literature. No separate priority claim is made for this corollary. The strict girth-five Hall-ratio target remains unresolved here. [Lauer and Wormald (2007)](https://www.sciencedirect.com/science/article/pii/S009589560700024X) · [Gamarnik and Goldberg (2010)](https://arxiv.org/abs/0807.1277)

## 7. Literature and scope of verification

Molloy and Reed's Theorem 21.7 gives $(\omega+\Delta+1)/2$. Pirot and Sereni's Theorems 7 and 9 and Table 3 give the comparison in the first table. Their Lemma 7 also constructs obstructions to a greedy fractional coloring using distributions supported on maximum independent sets. The proof above permits arbitrary objective weights at each deletion. [Pirot and Sereni (2021)](https://arxiv.org/abs/1904.05618)

Martinsson and Steiner give the pointwise lower bound $f(d)$ for triangle-free graphs. At degree four $f(4)<2/7$. At degrees 5 through 16 their theorem already beats $2/(d+3)$ in the required direction, including $1/f(5)=16/(5\log 5-4)<4$. The new table improves on $1/f(d)$ at every listed degree. Davies's Appendix B describes the first-order directional cancellation in section 3 using vertex clocks. Maximizing over auxiliary weights to prove a deletion inequality also occurs in the later work of Davies and coauthors. The quantitative path remainder (3), its polynomial compensation (4)–(6), and their explicit consequences are the contributions claimed here. The search located no prior degree-four bound as strong as the headline constant. Priority and independent review remain open. [Martinsson and Steiner (2025)](https://doi.org/10.1017/fms.2025.10112) · [Davies (2026), Appendix B](https://arxiv.org/html/2609.04654v1) · [Davies et al. (2026)](https://arxiv.org/abs/2611.04297)

The supplied file named 1211.4229v4 is Chun-Hung Liu's paper proving $43/15$ for the subcubic case. The $14/5$ theorem is by Dvořák, Sereni and Volec, published in the *Journal of the London Mathematical Society*. Their refined local demands involve a nail condition. Neither subcubic theorem is an assumption of (7). [Liu](https://arxiv.org/abs/1211.4229) · [Dvořák, Sereni and Volec](https://arxiv.org/abs/1301.5296)

Run `python3 -B verify_r1.py` from this directory. The standard-library verifier checks every table inequality using `Fraction`, including outward log enclosures, every coefficient and monotonicity comparison used in (6), and the girth-seven polynomial integral. It checks the cleared algebraic identities and exercises the local formulas at rational auxiliary states on named graphs. An independent check expands a path polynomial to cutoff seven, differentiates each term, applies each deletion explicitly, and checks its one-step inequality. The combinatorial and compactness arguments are in the proof above.

As an independent regression check, the script enumerates all 5,789 labeled triangle-free graphs on six vertices and all 64 binary weight profiles for each. It also checks 3,000 further distinct labeled graphs, split evenly between actual maximum degrees four and five, using 6,000 rational or sparse profiles. Its 194 named-graph checks cover the Ramsey circulant, Chvátal graph, Clebsch graph, $K_{4,4}$ and three Mycielskians including the Grötzsch graph. For the latter, weights 3 on the original cycle, 2 on the shadows and 4 on the apex give total 29 and maximum independent weight 10. Each tested optimum is computed exactly by include/exclude recursion. The proof of (7) covers all remaining graphs and weights.
