# Round 1 · A universal Reed coefficient of 18/125

For every finite simple graph of sufficiently large maximum degree, the argument below gives

$$
\boxed{\displaystyle
 \chi(G)\leq \left\lceil {107\over125}(\Delta(G)+1)+{18\over125}\omega(G)\right\rceil .}
$$

The coefficient is **0.144**, an increase of **0.025** over the published 0.119 statement. The change in the proof is to keep information about *every subset* of a neighbourhood. A critical graph must have missing edges inside these subsets. Testing that requirement after fixing up to four vertices gives enough information to bound the probability that a colour gets used nearby. A single removal rate suffices throughout the colouring.

**Research status.** This is a new computer-assisted proof submitted here for scrutiny. Its finite inequalities pass an exact standard-library verifier. It has not undergone independent peer review. A targeted literature search on 4 December 2026 located no stronger previously stated universal coefficient. The previous constants are reported in Theorem 1.10 and Remark 3.1 of Hurley, de Joannis de Verclos and Kang. Wang’s recent preprint concerns the strong chromatic index and supplies the inspiration for the offer calculation. All probability inequalities used from that approach are derived below. The Delcourt–Postle announcement and Wang’s numerical certificates are unnecessary for either theorem here. [Hurley, de Joannis de Verclos and Kang](https://www.advancesincombinatorics.com/article/38107-an-improved-procedure-for-colouring-graphs-of-bounded-local-density) · [Wang, v2](https://arxiv.org/abs/2611.22031v2)

## 1. Statements and reproduction

**Theorem A.** There is an absolute integer $D_0$ such that the boxed bound holds for every $G$ of maximum degree $D\ge D_0$. The graph may have any clique number.

**Theorem B.** Put $g(s)=s/2-s^{3/2}/6$ and $[x]_+=\max(x,0)$. For $0<s\le1$, set
$$
B(s)=\max\left\{
g(s)+{s^2(1-\sqrt s)^2\over12}+{[6s-5]_+\over30},
\quad {13009\over100000}\,\mathbf1_{s\ge7/25},
\quad {21809\over100000}\,\mathbf1_{s\ge1/2}
\right\}.
$$
For each fixed $s$ and $\eta>0$, whenever $D$ is sufficiently large, every graph of maximum degree $D$ in which each neighbourhood spans at most $(1-s)\binom D2$ edges satisfies
$$
\chi(G)\le (1-B(s)+\eta)D.
$$
The closed form strictly improves the 2022 function $g$ throughout $0<s\le1$. For example, at $s=1/2$ the certified saving is at least $0.21809$, compared with $g(1/2)=1/4-\sqrt2/24$. Wang’s generic no-offer bound $L_0(1/2)$ from (4.19) is $0.2175$. At the triangle-free endpoint stronger classical bounds already exist. These comparisons concern the stated quantitative bounds.

Run `python3 -B verify_r1.py` from this directory. The script contains the witnesses, rebuilds their coefficients from labelled graphs, checks an interval cover, and tests small concrete graphs. It requires Python 3.10 or later. Linear programming and numerical eigenvectors were used to discover the witnesses. The proof uses the stored rational witnesses and exact coefficient comparisons.

## 2. Where the old constants bind

Write $\alpha=1-\omega/(D+1)$ and $z$ for the proposed Reed coefficient. The two old scalar inputs are
$$
s_K(a)=a(1-2z-a/2),\qquad
s_D(a)=a(1-2z)(1-(1/2+z)a).
$$
For the coefficients under consideration both quadratics are nonnegative on $[0,1]$. Each is strictly concave, and $g$ is increasing and concave on $[0,1]$. Thus $g(s(a))$ is strictly concave and vanishes at zero. Its secant slope $g(s(a))/a$ is strictly decreasing. **The exact worst endpoint is $a=1$ for both curves.** For a finite graph with an edge this is a limiting value. It includes sequences whose clique number grows while remaining $o(D)$.

| Old structural input | Printed $z$ | $g(s(1))$ rounded down | Supremum of $z$ allowed by that curve |
|---|---:|---:|---:|
| Kelly–Postle as used in Remark 3.1 | 0.113 | 0.1130957790 | $(0.1130550992,0.1130550993)$ |
| Delcourt–Postle as used in §3.2 | 0.119 | 0.1190893408 | $(0.1190573917,0.1190573918)$ |

An exact specification of either supremum is the unique root $z\in(0,1/4)$ of $(3s(1)-6z)^2=s(1)^3$ with $3s(1)-6z>0$. Indeed $s(1)$ decreases strictly in $z$ there. At the opposite endpoint the limiting secant slope is $1/2-z$. This gives the limiting small-$a$ threshold $z=1/4$. The verifier encloses both roots by sign-preserving rational bisection and prints values along both curves.

## 3. Two hereditary bounds from criticality

Suppose Theorem A fails. Fix the original $D,\omega$, let $k=\lceil(1-z\alpha)(D+1)\rceil$, and take a vertex-minimal induced subgraph $C$ which cannot be coloured with $k$ colours. Put $E=D+1-k$ and $W=\omega$. Thus $\Delta(C)\le D$ and $\omega(C)\le W$. Every proper induced subgraph of $C$ is $k$-colourable. The ambient degree scale continues to be **the original $D$**.

Let $H=C[S]$, $h=|S|$, and $Q_S=\overline H$. Colour $C-S$ with $k$ colours. A vertex $x\in S$ has a residual list of size at least
$$
 k-(D-d_H(x))=h-E-d_{Q_S}(x).
\tag{1}
$$
This list assignment on $H$ is uncolourable. We apply the following estimates to all subsets of each neighbourhood.

### 3.1. The matching estimate with a stopping condition

For every matching of $m$ edges in $Q_S$,
$$
 e(Q_S)\ge (m-E)_+(h-m-E)_+ . \tag{2}
$$

Here is the list lemma used in the proof. A complete graph on $h$ vertices with a matching of $m$ edges deleted is list-colourable if each matched vertex has at least $m$ colours, the two lists of every matched pair have total size at least $h$, and each unmatched vertex has at least $h-m$ colours. If a pair has a common colour, give both that colour and delete it from the other lists. All three hypotheses hold with $(h-2,m-1)$, proving this case by induction. Otherwise each pair has disjoint lists. A set containing a whole pair has list union of size at least $h$. A set meeting each pair at most once has size at most $h-m$ and has a list this large if it contains an unmatched vertex. If all its vertices are matched, its size is at most $m$. Hall’s theorem finishes the proof. This is Kelly–Postle’s Lemma 4.2. [Kelly and Postle, §4](https://arxiv.org/pdf/1911.02672)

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

### 3.2. Removing independent triples before estimating list sizes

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

## 4. Two polynomial lower bounds on the chance that no offer appears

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
This is Wang’s six-vertex objective. Equations (9)–(11) prove $\Pr(Z=0)\ge F_2-O(1/M)$ directly. [Wang, §§4.4–4.5](https://arxiv.org/html/2611.22031v2)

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

**A bound valid at every density.** Put $s=\mathbb E K_2$, $t=\mathbb E K_3$, and $B_1=\mathbb E[K_2 b]$, using independent sampling. If $W_{ij}$ is the adjacency indicator of $Q$, let $p_i$ be the normalized degree of its $i$th vertex. Expanding $\mathbb E(W_{12}-p_1-p_2+s)^2\ge0$ gives $2\mathbb E p_1^2\le s+s^2$. Thus $B_1=s-2\mathbb E p_1^2+t+O(M^{-1})\ge t-s^2-O(M^{-1})$. The trace bound on the adjacency matrix gives $t\le s^{3/2}$ by the $\ell^2$ bound on the $\ell^3$ norm of its eigenvalues. By (13) and Cauchy–Schwarz the extra pair contribution is at least $B_1^2/(12s)$. For fixed $s>0$ the lower bound on $m_2-m_3$ is therefore $s/2-t/6+[t-s^2]_+^2/(12s)-o(1)$. This is decreasing in $t\in[0,s^{3/2}]$ and substitution of the upper endpoint gives $g(s)+s^2(1-\sqrt s)^2/12$. The four-clique density is at least $[6s-5]_+$ by the union bound on its six edges. This proves the continuous term of Theorem B. It is increasing on $[0,1]$ since $g'\ge1/4$ and the derivative of the added smooth term is at least $-1/12$.

## 5. The rational six-vertex certificate

For an unlabeled six-vertex graph $T$ let $[A]_T$ denote a labelled expression averaged over its $6!$ relabellings. Sampling six distinct candidates expands any bounded expression used below as $\sum_T[A]_T p(T,Q)$, where $p(T,Q)$ is its induced density. These densities are nonnegative and sum to one. For formulas using independent additional samples the error is $O(M^{-1})$. The following three kinds of inequalities are the entire list of constraints.

1. **Subset constraints.** Fix an ordered set of $t\le4$ anchors and an exact labelled induced graph $r$ on them. Let $I_r$ indicate that graph. Fix a collection $A$ of the $2^t$ adjacency patterns to the anchors. Let $X$ indicate that the next vertex has a pattern in $A$, and $Y$ indicate that the next two vertices both do and are adjacent in $Q$. Conditional on the anchors, the qualifying vertices constitute a single subset in (8). Thus
   $$
   \mathbb E[I_r(Y-vX+C)]\ge-o(1),\qquad C\ge\min(C_K(v),C_P(v)).
   \tag{15}
   $$
   The anchors can be excluded from this subset at cost $O(1/M)$. This constraint is evaluated in the original padded neighbourhood at scale $M=D$. Section 6 transfers it through finitely many rounds by preserving its six-vertex expansion.

2. **Squares.** Fix a labelled type $r$ on $t\in\{0,2,4\}$ anchors and a rational vector $a$ indexed by the possible extensions with $(6-t)/2$ unlabelled vertices. For two independent groups of extension vertices, with respective flags $L,R$, the conditional expectation of $a_La_R$ is a square. Thus $\mathbb E[I_r a_La_R]\ge-O(1/M)$ for six distinct samples. Root ordering is fixed and isomorphisms fix each root. The stored integer entries represent $100a_L$.

3. **General sparsity.** When the whole complement has normalized ordered edge density at least $s_0-o(1)$, $\mathbb E[I_r(A_{t+1,t+2}-s_0)]\ge-o(1)$ for any fixed anchor type. Conditional on the anchors, the two additional independent vertices have the original edge probability. This also applies without anchors. For Theorem B we use these rows and the squares.

For an $\alpha$ interval $[l,u]$, the value $C$ in (15) is obtained in two ways. For (4), set $e=z a$, $w=1-a$, and maximize the resulting convex quadratic in $a$ at $l,u$. For (7), take $e=zu$ and $w=1-l$. Its value is nondecreasing in these two arguments because increasing either decreases the density lower bound at every $x$. Use the smaller of the two interval upper bounds. The true parameters satisfy $E/D\le z\alpha+O(1/D)$ and $W/D=1-\alpha+O(1/D)$, giving a uniform vanishing error. All reported $v$ are nonnegative rationals of the form $j/20$.

Each witness gives $\lambda_1,\lambda_2\ge0$ summing to one and nonnegative rational multipliers $m_i$ for the rows $A_i$ above. The exact test is
$$
 L=\min_{T}\Big[\lambda_1F_1+\lambda_2F_2-\sum_i m_i A_i\Big]_T . \tag{16}
$$
Averaging (16) and using (10)–(15) gives $\Pr(Z=0)\ge L-o(1)$. In particular, even a rank-deficient square requires no eigenvalue computation; it is specified by its vector. This argument proves a universal lower bound from every feasible witness, independently of how the multipliers were found.

For reproducibility, the masks in the script use lexicographic unordered edges of vertices $0,\ldots,5$, the first edge at the least significant bit. A pattern to ordered anchors uses bit $i$ for adjacency to anchor $i$, and a set of patterns uses one bit per pattern. For a square flag, order the cross edges by anchor then extra vertex, followed by lexicographic edges among the extras. Take the smallest mask over permutations of extras and sort these masks. Multipliers and mixture weights are in units of $10^{-8}$. The script partitions all $2^{15}$ labelled graphs by permutation, obtaining 156 orbits. Each distinct labelling within an orbit has the same number of preimages in the permutation group.

There is one additional sample for each factor of a conditional moment. In (12)–(14), a fresh vertex attached in $Q$ to $j$ of the relevant roots contributes $\mathbf1_{j=0}$ for $b$ on a pair, $\mathbf1_{j=1}$ for $d$ on a pair, and $\mathbf1_{j=0}$ for $h_3$ on a triple. It contributes $\binom{3-j}{2}$ for $3z_3$, $[2-j]_+$ for $3y$, and $\binom{4-j}{2}$ for $6\bar b$. This gives the integer labelled monomials used in `objective_terms` after multiplying by common denominators.

For Theorem B, witnesses G and H in (16) give respectively at least $0.1300973106$ at threshold $7/25$ and $0.2180964290$ at threshold $1/2$, rounded down. These justify the slightly smaller rationals in the statement.

For Theorem A the verifier covers $[3/4,1]$ recursively. It accepts a closed interval only when the maximum over its available witnesses of the minimum in (16) exceeds $zu+10^{-5}$. Otherwise it bisects. All arithmetic in acceptance and subdivision is exact. There are 42 accepted intervals. The smallest absolute margin over $zu$ is
$$
 {169906171877\over16384000000000000}>10^{-5},
 \qquad [l,u]=[489/512,245/256].
 \tag{17}
$$
Taking the lower bound constant on each accepted interval (at common endpoints take the lower adjacent guarantee), the smallest ratio to $\alpha$ is $2258089906171877/15680000000000000$, attained at $245/256$. This identifies the weakest point of the **certified step curve**. Subdivision affects that point. The mathematical minimizer of the optimal six-vertex relaxation is not determined. At $\alpha=1$ the pointwise saving certified in (16) is at least $0.14453696$.

## 6. From a no-offer bound to a proper colouring

Here is the transfer argument, including the statistics that must survive a round. This detail matters because criticality of the initial graph need not persist after vertices receive colours.

Start with the $D$-regular embedding from §3, called $Y$. Fix a rational $0<h<1/2$ and an integer $T$ before $D$ tends to infinity. Write $\mu=1-h$, $R_i=\mu^i$ for $0\le i\le T$. At round $i<T$ let $J$ be the subgraph induced by uncoloured vertices. Use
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

**Iteration.** Induction now gives the round-$i$ counts equal to $R_i^j$ times their original counts plus $O(D^{j-1/4})$ at every original root. In particular current degrees at uncoloured roots are $R_iD+O(D^{3/4})$, giving $M_i\ge\Delta(J)$ for large $D$. The induction starts with degree $D$ and the exact initial counts. After dividing by $M_i^j$, the frequencies of all patterns of order at most six agree with their original frequencies up to $o(1)$. Padding the current neighbourhood with $M_i-|N_J(f)|=o(D)$ isolates affects those frequencies by $o(1)$. Consequently every six-vertex lower bound on $\Pr(Z=0)$ obtained in §5 continues to apply to every root in every round, with uniform $o(1)$. For the closed form in §4 the edge-density lower bound is retained and the continuous bound is increasing. For the threshold rows in Theorem B an $o(1)$ error in the original density threshold contributes only $o(1)$ in the finite linear witness. This also explains why no new clique-number assumption on the residual graph is needed.

**Palette cost.** Suppose the local no-offer bound is at least $1-p-o(1)$ throughout. We have $L_i=(-\log\mu)R_iD+o(D)$ by (18), and $L_{i+1}\le L_i$. After each round the number of new colours needed to restore every list is at most $pL_i+o(D)$, since the same fresh block can be used at every vertex. The residual graph has a greedy completion with $R_TD+o(D)$ fresh colours. Using $\sum_{i<T} R_i=(1-R_T)/h$ and $-\log(1-h)\le h/(1-h)$, the total divided by $D$ is at most
$$
 -\log\mu+p(-\log\mu)(1-R_T)/h+R_T+o(1)
 \le p+2h/(1-h)+R_T+o(1). \tag{19}
$$
All $o(1)$ errors are uniform in the graph and in $\alpha$. They may depend on the fixed $h,T$. The schedule is an exact geometric recurrence. In particular $(1-h)^{1/h}<1/2$ when $1/h$ is integral, by Bernoulli’s inequality applied to $(1+h/(1-h))^{1/h}$.

For Theorem B choose $h$ small enough and then $T$ large enough that $2h/(1-h)+R_T<\eta/2$. Apply (19) with $p=1-B(s)$ and take $D$ large. This proves Theorem B.

## 7. Completion of Theorem A

Take $z=18/125$. For $\alpha\in[3/4,1]$, (17) allows $p=1-z\alpha-10^{-5}$. Choose $h=10^{-6}$ and $T=20/h$. Then $R_T<2^{-20}<10^{-6}$ and $2h/(1-h)+R_T<1/300000$. The remaining strict gap absorbs all vanishing errors.

For $10^{-9}\le\alpha\le3/4$, apply (3) to complete padded neighbourhoods. Their complement edge density is at least $s_D(\alpha)-O(1/D)$. By §2 and the rational square-root check at $3/4$, $g(s_D(\alpha))>(z+1/1000)\alpha$ throughout this interval. Use the continuous no-offer estimate in §4. The gain over $z\alpha$ is at least $10^{-12}$. Choose $h=10^{-14}$ and $T=50/h$ in (19), so $R_T<2^{-50}<h$ and the rational palette overhead is strictly below $10^{-12}$. For both ranges the result colours the host, hence $C$, with at most $(1-z\alpha)D$ colours for sufficiently large $D$. This contradicts the choice of $C$.

If $0\le\alpha<10^{-9}$, then $\omega\ge(1-10^{-9})(D+1)$. Reed’s published large-clique theorem gives the conjectured midpoint bound at sufficiently large $D$ in this range. Since $z<1/2$, the midpoint bound implies the stated ceiling. The cut at $10^{-9}$ keeps every asymptotic error allowance in the other two ranges bounded uniformly away from zero. There is one absolute $D_0$ for the three ranges. This proves Theorem A. [Reed, *ω, Δ, and χ* (1998)](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291097-0118%28199804%2927%3A4%3C177%3A%3AAID-JGT1%3E3.0.CO%3B2-K) · [Large-clique theorem as quoted in HJK, Theorem 1.8](https://arxiv.org/abs/2007.07874)

## 8. Verification scope and the remaining bottleneck

| $\alpha$ | Pointwise six-vertex saving, rounded down | Required saving $0.144\alpha$ |
|---:|---:|---:|
| 0.75 | 0.13539130 | 0.10800 |
| 0.95 | 0.13822533 | 0.13680 |
| 0.96 | 0.13970446 | 0.13824 |
| 0.98 | 0.14220978 | 0.14112 |
| 1 | 0.14453696 | 0.14400 |

The proof of universality is (16) on the full interval cover. As a separate check, the script tests all labelled candidate graphs of orders one through five. It computes the split-model joint offer probabilities exactly from (9), checks the triple and quartet estimates, the fifth moment and the degree-moment inequality. Its 1,119 cases include induced tests from Turán graphs, independent and clique blow-ups of the five-cycle, the Schläfli graph and its complement, a Schläfli blow-up, and fixed-seed random graphs at four densities. It checks the Schläfli parameters $(27,16,10,8)$ against the constructed adjacency relation. It independently checks vertex-criticality and tests the finite matching, triangle-free remainder, and peeling inequalities on every nonempty subset of $K_6$, $C_5$, the wheel with rim $C_5$, the join of two five-cycles, and $C_{15}$. The long odd cycle tests subsets where the triple-packing estimate strictly improves the matching-only peeling bound. The script also checks every pair charge and the triangle and four-clique moment bounds in the full structured and random examples and in every nonempty neighbourhood of those graphs.

The small-$\alpha$ side has considerable slack. In the high-$\alpha$ range a larger proposed $z$ increases $E/D$ in both hereditary bounds, at the same time that it increases the required saving. The pointwise endpoint gap in the table is only $0.00053696$ before this feedback. A concrete extension is to bound the maximal leftover set after packing four-cliques in the neighbourhood complement. In a $K_4$-free remainder, every complementary neighbourhood is triangle-free, so its order is bounded by (5). Combined with (6), this yields another list-size constraint to test in (15). The current proof establishes $0.144$ and does not determine the largest coefficient obtainable by this method.

The structural peeling approach draws on Bonamy, Perrett and Postle’s density lemma. The probabilistic transfer uses McDiarmid’s bounded-differences inequality, Chernoff–Hoeffding bounds, and the Lovász local lemma. The large-clique theorem, the list-colouring theorem in §3.2 and these standard results are the externally invoked theorems. All new structural estimates, offer bounds, finite witnesses and palette costs are justified above. [Bonamy, Perrett and Postle, §2](https://arxiv.org/pdf/1810.06704) · [Kelly and Postle, §4](https://arxiv.org/pdf/1911.02672) · [Noel et al.](https://doi.org/10.1016/j.ejc.2014.08.032)
