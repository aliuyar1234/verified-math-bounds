# The order-23 maximum determinant and quantitative stability for orders 3 modulo 4

**Stage 2 · Track 179 · 12 December 2026**

## Main result

**Theorem H (computer-assisted).** Among all $23\times23$ matrices of signs,
\[
 \boxed{\quad g(23)=2^{22}\cdot662\,671\,875=2\,779\,447\,296\,000\,000.\quad}
\]
Equivalently the greatest absolute determinant of a $22\times22$ zero-one matrix is $662\,671\,875$.

The example published in 2003 is optimal. Every maximizing sign matrix has the same row Gram after the parity convention of §1 and permutation of rows. The fourteen previously known signed equivalence classes exhaust the possibilities. There are ten if transposition is allowed. The corresponding zero-one matrices give 1,258 classes under ordinary row and column permutations and 674 if also allowing transposition. Section 9 gives exact counts, representatives, and the equality cases for simplices in the 22-dimensional cube.

**How the proof works.** The rows of any proposed improvement have pairwise inner products on a short list. We enumerate possible arrays of these inner products, keeping only arrays that could come from sign rows. For each remaining array we then determine whether 23 actual sign columns could produce it. The two steps answer different questions. The first must cover every possible answer, and the second must exclude every spurious answer. Equality is included in the search from the outset. The one realizable array at the end must pass exactly the same tests as all others.

**Verification status.** The primary enumeration retained 432,385 candidates. A separate individual-column program checked the full archive, excluding every strict improvement and all but one of the 258 candidates at equality. That proof is in §10.6. The independent Python multiplicity calculation has also passed, with the same unique witness Gram. The separate audit verified every archived Gram, regenerated all 7,983,464 size-19 prefixes and checked selected completions. It did not repeat the entire branch enumeration. A further method using reverse cloning checks the higher cutoffs. Four auxiliary algebraic lemmas are checked in Lean. Independent human peer review is pending.

**Separate general results.** For $n\equiv3\bmod4$, write $U_n$ for the maximum determinant in the integral Gram relaxation of §1. The distinctions between three bounds matter.

* In the relaxation we find the exact second-largest value at every order $n\ge63$ where seven parts are optimal, and the largest value outside all block forms. The respective relative losses multiplied by $n^2$ tend to $98/121$ and $50/11$.
* For actual sign matrices, apart from equality with seven equal parts, the squared determinant loses a fraction at least $1/(20n)$ for every $n\ge7$. From 11 onward it also loses at least $363/(28n^2)$, with the coefficient sharp for that range. From 19 onward one can use $13/n^2$. The lower limit of $n$ times the relative loss is at least $1/3$ as $n$ tends to infinity.
* For a set of relative density one the equality alternative is impossible. At most $O(\sqrt X/\log X)$ orders up to $X$ pass the stated arithmetic conditions. These characterize rational equivalence on the square family. Infinitely many orders pass, starting with 511. No sufficiency for sign matrices is inferred.

**Reading guide.** The order-23 proof alone needs §1, the bounds of §2.1–2.3 and the direct alphabet argument of §2.5, the primary enumeration in §4.1–4.6, the column tests in §5 and the exhaustion in §10. The extra exceptional extrema and §4.7–4.8 support the second implementation. Section 3 and the smaller cases supply independent calibrations. Section 9 classifies equality. Sections 6–8 concern the infinite progression and are independent of the large order-23 search. Section 11 audits both arithmetic and coverage.

## 1. Normalizations and the comparison point

Write $g(n)=\max_{X\in\{-1,1\}^{n\times n}}|\det X|$. All orders below are $3\bmod 4$. By changing signs of rows and columns, make the first row and column positive, subtract the first row from all other rows, and divide the remaining $(n-1)$-square by $-2$. This gives a reversible construction from zero-one matrices, with determinant magnitude divided by $2^{n-1}$. Thus $g(23)/2^{22}$ is also the maximum absolute determinant of a zero-one matrix of order 22.

For the Gram search use a different normalization. Negate rows of $X$ to make the number of negative signs in each row even. This is possible since $n$ is odd. Pairwise distances are now even, so $G=XX^\top$ has diagonal $n$ and off-diagonal entries $-1\bmod4$. There is no assumption on connectivity, block shape, column parities, the number of exceptional entries or whether $X$ embeds in a Hadamard matrix.

A **relaxed** Gram of size $j$ is a positive definite integral symmetric matrix with that diagonal and congruence, keeping $n$ fixed. A singular matrix cannot improve a positive lower bound. Write
\[
  D(G)=\det(G)/4^{j-1},\qquad U_j=\max_G\det G,\qquad
  D(\varnothing)=4,\quad U_0=1,\quad a=n-3 .
\]
Every minor of size $j>0$, including nonsymmetric minors of a larger Gram, is divisible by $4^{j-1}$ by subtraction of rows. At full size the sign problem requires $D(G)=k^2$ for the **integer** $k=|\det X|/2^{n-1}$. We use the strict test $D>T$ with $T=k_0^2$ to exclude improvements of $k_0$, and $T=k_0^2-1$ when equality is to be included.

### Sources and scope of the comparison

* [Orrick, Solomon, Dowdeswell and Smith, p. 4](https://arxiv.org/pdf/math/0304410#page=4) give the order-23 construction used here. The exact integer is $662\,671\,875=3\cdot5^6\cdot67\cdot211$. The verifier includes its entries and checks both normalizations. [Orrick's order-15 paper](https://arxiv.org/abs/math/0401179) and [Brent, Orrick, Osborn and Zimmermann](https://arxiv.org/abs/1112.4160) give historical comparison values. The latter's appendix on completions, including repeated columns, is relevant prior work. The order-19 control is taken from [Brent's gallery](https://maths-people.anu.edu.au/~brent/maxdet/order19/).
* [Browne, Egan, Hegarty and Ó Catháin, §§7–8](https://arxiv.org/pdf/2104.06756#page=20) discuss the classical bounds and the equality obstructions of Cohn and Tamura. [Orrick's overview](https://willorrick.wordpress.com/2012/10/23/binary-matrices-determinant-bounds-and-gram-matrices/) discusses Gram construction and decomposition. In particular neither the relaxation nor the idea of searching Grams is new.
* [Tamura, D-optimal designs and group divisible designs](https://doi.org/10.1002/jcd.20103) and [his account of Ehlich block matrices, pp. 65–69](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1465-8.pdf) are particularly relevant. The latter explicitly gives the six-to-seven transition at 63. Its Theorems 4, 6 and 8 and Corollary 7 anticipate, for block forms, several of the decomposition and divisibility arguments below. We use 63 on the strength of the direct proof in §6.
* [OEIS A003432](https://oeis.org/A003432) records a question mark at the corresponding zero-one order 22. [Butbaia et al., version 3, 1 October 2026, p. 1](https://arxiv.org/pdf/2608.22518v3#page=1) also describe maximality at sign order 23 as conjectural.
* Yuta Kawakami, [An upper bound for the determinant of a sign matrix of order 23](https://doi.org/10.5281/zenodo.24684642), 30 November 2026, gives the strongest prior unconditional upper bound we found, $679\,499\,999$ in normalized units. This leaves a gap of $16\,828\,124$. If either normalized Gram contains $-5$, the bound there is $668\,499\,999$. That work also uses duplication, local invariants and sign-column exclusions. Our inclusive search instead orders principal minors and restores the relative positions of two final profiles. No external numerical upper bound is assumed. We make no claim of publication priority.

The calculations below rederive all bounds used in the search. No earlier log, solver transcript, network access, precomputed graph catalogue or unverified literature endpoint is an input to the replay.

## 2. Upper bounds and the entire exceptional alphabet

### 2.1 The relaxation and a deletion inequality

For a partition $p=(r_1,\ldots,r_s)$ of $j$, let
\[
 P(p)=aI+4\bigoplus_iJ_{r_i}-J,\qquad
 B_n(p)=a^{j-s}\prod_i(a+4r_i)
           \left(1-\sum_i\frac{r_i}{a+4r_i}\right).
\]
Here $J$ denotes an all-ones matrix of the indicated size. The matrix determinant lemma gives $\det P(p)=B_n(p)$. Positivity follows by the rank-one criterion since the sum is at most $j/(n+1)<1$.

**Lemma 1.** For $n\ge7$, $U_j=\max_{p\vdash j} B_n(p)$ and
\[
 R_j:=U_j/U_{j-1}\ge a+\frac{3a}{a+3(j-1)}>a+\tfrac12\qquad(1\le j\le n).
\]

**Proof.** The relaxed maximum exists by the two-by-two principal minors. We first prove the ratio assertion without assuming a partition. We have $R_1=n$. In a maximizer of order $j-1$ the Schur complement $s$ at a chosen coordinate is at least $R_{j-1}$. Append a copy of that coordinate with mutual entry 3. The two-coordinate Schur block has diagonal $s$ and off-diagonal $s-a$, so the determinant ratio is $2a-a^2/s$. This positive extension gives $1/(R_j-a)\le 1/(R_{j-1}-a)+1/a$. Induction gives the displayed formula.

In any relaxed Gram of order $j$ with $\det G>aU_{j-1}$, all one-coordinate Schur complements exceed $a$. Delete two coordinates, leaving $H$. Write $x,y$ for their profiles toward $H$ and $z$ for their mutual entry. Put
\[
 A=x^\top H^{-1}x,\quad B=y^\top H^{-1}y,\quad c=x^\top H^{-1}y,\quad
 F=\det G/\det H=(n-A)(n-B)-(z-c)^2 .
\]
The cost $v^\top H^{-1}v=\max_w(2v^\top w-w^\top Hw)$ cannot increase upon restriction to fewer coordinates. Thus $A,B<3$, whence $|c|<3$. If $z\le-5$ or $z\ge7$, one step of four towards the central entries $-1,3$ increases $F$ by $8(|z-c|-2)>0$. The two-coordinate Schur test preserves positive definiteness.

Call a Gram with only the two central off-diagonal values **binary**, drawing an edge at 3. For an edge with $x\ne y$, replace one profile by a copy of the other, keeping $z=3$. The mean of the two new values of $F$, less the old one, is
\[
 3(A+B-2c)-(AB-c^2)>0
\]
since $AB-c^2\le A(A+B-2c)$ and $A+B-2c>0$. Use the improving direction. This operation is called cloning. The ratio inequality places every maximizer above the threshold, so no exceptional pair or edge with unequal profiles occurs there. Adjacent vertices therefore have identical closed neighborhoods (are true twins), and the connected components are cliques. This proves the lemma. $\square$

The exact values at $n=23$ are
\[
 \begin{split}
 U_{21}&=19\,351\,404\,648\,857\,600\,000\,000\,000\,000,\\
 U_{22}&=414\,861\,628\,538\,880\,000\,000\,000\,000\,000,\\
 U_{23}&=8\,894\,085\,385\,420\,800\,000\,000\,000\,000\,000.
 \end{split}
\]
The last is attained by $(4,4,4,4,4,3)$. The raw integer floor is $711\,034\,613$. The sufficient one-coordinate inequality $4^{22}T>20U_{22}$ has boundary $\lfloor\sqrt{20U_{22}}/2^{22}\rfloor=686\,762\,743$. The next two lemmas replace that hypothesis.

### 2.2 Improving clones throughout the record range

In this section let $(n,k_0)$ be $(15,25\,515)$, $(19,3\,411\,968)$ or $(23,662\,671\,875)$, and take any $T\ge k_0^2-1$. Call a relaxed Gram of full size **high** if $D>T$. Every pair in a high Gram satisfies
\[
 F>\frac{4^{n-1}T}{U_{n-2}}>a^2-4>(a-4/n)^2 .
\]
At 23 even the middle lower bound exceeds 399. At $T=662\,671\,875^2$ its exact value is $1\,798\,692\,921/4\,505\,600$.

**Lemma 2.** On an edge of value 3 with distinct profiles in a high Gram, at least one clone increases the determinant.

**Proof.** Put $r=(A+B)/2-3$ and $u=(A-B)/2$. The better clone has value $a^2-2ar+2a|u|$, whereas $F=(a-r)^2-u^2-(3-c)^2$. If neither improved, we would have $r^2\ge u^2+(3-c)^2+2a|u|$. On a differing coordinate the two entries differ by at least four. Restricting the inverse quadratic form to it gives
\[
 16/n\le A+B-2c=2(r+3-c)\le 2(r+|r|).
\]
Hence $4/n\le r<a$ and $F\le(a-4/n)^2$, a contradiction. The better clone is positive definite since its Schur diagonal is positive and its Schur determinant increases. $\square$

### 2.3 Quantitative inward moves

**Lemma 3.** Write $P=\det G$, $V=U_{n-2}$. For any exceptional pair in a high Gram, one inward step preserves positive definiteness and increases the determinant. With either $\delta=0$ or $\delta=3/5$, put $b_\delta=(n-3-\delta)^2-4$. Then
\[
 P'-b_\delta V\ \ge\
 \left(1+\frac4{n-5-\delta}\right)(P-b_\delta V). \tag{1}
\]

**Proof.** Let $t=|c|$. By Cauchy and arithmetic-geometric mean, $(n-A)(n-B)\le(n-t)^2$. If $t\ge5$ this contradicts $F>(n-5)^2$. Otherwise
$F\le(n-t)^2-(5-t)^2$, so $t<3$ by the lower bound $a^2-4$. Thus $|z-c|>2$, its sign before taking absolute values is that of $z$, and the change in $F$ is $8(|z-c|-2)>0$.

For the sharper estimate put $j=n-2$. The largest eigenvalue of $H$ is less than $l=10j/3$. Indeed its trace is $nj$ and $\lambda((nj-\lambda)/(j-1))^{j-1}$ decreases for $\lambda\ge n$. At $\lambda=l$ this upper bound on $\det H$ times $n^2$ is smaller than $4^{n-1}(k_0^2-1)$, checked by integer powers for each order. But $F\le n^2$. Every entry of $x+y$ is $2\bmod4$, so
\[
 A+B+2c\ge \|x+y\|^2/\lambda_{\max}(H)>4j/l=6/5.
\]
Let $u=|z-c|-5$. For $z\le-5$ we have $u\ge c$, giving $(A+B)/2\ge\delta-u$. For $z\ge7$ we have $u\ge2-c$ and $(A+B)/2\ge c$, again sufficient. Thus
\[
 F\le(n-\delta+u)^2-(5+u)^2
    =b_\delta+2(n-5-\delta)(3+u).
\]
The gain is $8(3+u)$. Multiply by $\det H$ and use $\det H\le V$ to obtain (1). $\square$

At 15 and 19 the bound on $P'$ already exceeds $U_n$. This excludes all exceptional entries even at equality. At 23 the weaker recurrence gives the factor $11/9$ above $396V$, allowing at most 14 steps. The stronger one gives **$107/87$ above $(9309/25)V$ and at most five steps**. These assertions follow by iterating at $P=4^{22}(k_0^2-1)$ until the next lower bound exceeds $U_{23}$. The verifier checks every step.

### 2.4 An exact one-step ceiling and a four-entry alphabet

The 690 million calculation in §3 only uses Lemmas 1–3. It proves that the largest possible normalized determinant of **any high exceptional Gram above that cutoff** is
\[
 M=479\,110\,748\,291\,015\,625,\qquad \lfloor\sqrt M\rfloor=692\,178\,263.
\]
Indeed, (1) forces every inward parent above $695\,000\,000^2$ in normalized units. A first outward step from every binary parent there has been evaluated. Their maximum is $M<695\,000\,000^2$, which forbids another high step. This makes $M$ an absolute ceiling for exceptional Grams, since values at or below $690\,000\,000^2$ are smaller. This argument uses no restriction to a four-entry alphabet.

For $T=k^2$ the first integer $k$ at which the lower bound for an inward parent from (1) reaches $M$ is $686\,439\,876$ for $\delta=0$ and **$682\,727\,865$ for $\delta=3/5$**. At and above these cutoffs the corresponding estimate guarantees at most one outward step. These are thresholds for the stated inequalities. They need not be the actual maximum for the two-step class.

Finally, if $|z|\ge9$ in the record range, then $F\le448-28t$ and one step gains at least $8(7-t)\ge(2/7)(F-252)$. Its normalized determinant is strictly larger than
\[
 (k_0^2-1)+\tfrac27\left(k_0^2-1-252U_{21}/4^{22}\right)>696\,707\,165^2>M .
\]
It would still have an exceptional entry. This contradiction proves that the direct search of §4 may use exactly $-5,-1,3,7$ everywhere. In particular it allows different exceptional pairs simultaneously.

### 2.5 A direct alphabet proof and sharp exceptional thresholds

There is a second, purely analytic way to restrict the alphabet. It also permits a small separate enumeration giving **sharp** ceilings at depths one, two and three.

**Theorem 1 (exceptional extrema).** In the order-23 relaxation let the depth be the number of steps of four needed to bring every off-diagonal pair back to its central entry. The largest $D$ among Grams of depth at least $s$ is $M_s$ below. The same maxima hold if we require at least $s$ *distinct* exceptional unordered pairs.

| $s$ | $M_s$ | $\lfloor\sqrt{M_s}\rfloor$ |
|---:|---:|---:|
| 1 | 479,110,748,291,015,625 | 692,178,263 |
| 2 | 456,242,187,500,000,000 | 675,457,021 |
| 3 | 436,642,578,125,000,000 | 660,789,359 |

Thus throughout the record range there are **at most two exceptional entries counted by unordered pair**, each $-5$ or $7$. For the strict relaxed cutoff $D>k^2$ the first integer $k$ guaranteeing at most one step is $675\,457\,022$. For sign improvements alone $k=675\,457\,021$ already suffices by integrality of the sign root. The difference between these thresholds and the sufficient thresholds in §2.4 is material.

**Direct alphabet reduction.** Write $V=U_{21}/4^{22}$. The pair estimates used for Lemmas 2 and 3 hold even for $D\ge M_3$. Indeed $M_3/V=1\,117\,805/2816>396$, and the eigenvalue comparison at 70 still holds. If $|z|\ge9$, put $u=|z-c|-9$. Then $(A+B)/2\ge3/5-u$ just as before, using $u\ge c$ for negative $z$ and $u\ge2-c$ for positive $z$ (at least 11). Therefore
\[
 F\le (23-3/5+u)^2-(9+u)^2
    =7169/25+2(14-3/5)(5+u).
\]
Move the pair inward by **eight**. The increase of $F$ is $16(5+u)>0$, so positivity is preserved. The new normalized determinant is at least
\[
 M_3+\tfrac{40}{67}(M_3-\tfrac{7169}{25}V)>U_{23}/4^{22},
\]
a contradiction. This argument alone gives the four-symbol alphabet needed in §4, independently of §3 and any prior computer search.

**Reduction to at most six distinguished rows.** For $s=1,2,3$ the values $M_s$ occur as follows. Start with the ordinary cliques in the next table. Append a center joined to the indicated ordinary clique, and $s$ leaves each joined to the indicated other clique and to all other leaves. The center-to-leaf scores are $-5$ and all other scores follow the binary convention. The two specified cliques are distinct even if of equal size.

| $s$ | Ordinary clique sizes | Center joins size | Leaves join size |
|---:|---|---:|---:|
| 1 | $4,4,4,3,3,3$ | 3 | 3 |
| 2 | $4,4,3,3,3,3$ | 4 | 3 |
| 3 | $4,4,3,3,3,2$ | 4 | 2 |

`lower_examples` verifies positive definiteness by all leading pivots and the exact determinants. For an upper bound take a maximizer of depth at least $s$. It has $D\ge M_s\ge M_3$, so each exception needs only a single step. Mark $s$ of them. There can be no others, since correcting an unmarked exceptional pair still leaves the $s$ marked pairs and strictly increases $D$. Let the $k$ incident vertices be distinguished. Along a binary edge between two ordinary vertices, cloning preserves all marked scores. By Lemma 2 such an edge must join true twins in the **entire** Gram. Thus the remaining $23-k$ vertices form disjoint cliques and each distinguished vertex selects whole ordinary cliques. No assertion that a nonmaximizing Gram has this form is needed.

**Scaled Schur matrix.** Let $p=(r_i)$ be the ordinary partition, $H=B_{23}(p)/4^{22-k}$, and define
\[
 L=\operatorname{lcm}_i(5+r_i),\quad w_i=Lr_i/(5+r_i),\quad
 b=4L-\sum w_i,\quad E=Lb.
\]
For a selected subset $I$ put $u_I=\sum_{i\in I}w_i$ and $m_I=L-u_I$. The Schur complement of the ordinary part, divided by four and multiplied by $E$, is an integer matrix $A$ with entries
\[
 s_I=6E-bu_I-m_I^2,\qquad
 A_{IJ}=tE-bu_{I\cap J}-m_I m_J
\]
for a mutual entry $-1+4t$. This follows by the rank-one inverse formula or polarization of (6). A repeated subset is allowed. The determinant test is $D=H\det A/E^k$, so exceeding $M_s$ requires
\[
 \det A\ge g=\left\lceil (M_s+1)E^k/H\right\rceil .
\]

**Finite upper tests.** Here are details of the small verifier `exceptional_r2.py`. For each profile use its positive diagonal $s_I$ and let $s_*$ be the largest. Write $P_{IJ}$ for the two-row principal determinant of a marked edge. By the Schur complement, for any tree on distinguished coordinates,
\[
 \det A_{\rm tree}\le
 \frac{\prod_{IJ\ {\rm tree\ edges}}P_{IJ}}
      {\prod_I s_I^{\deg(I)-1}} .
\]
Indeed root the tree, take a parent-before-child order, and bound each new conditional diagonal by conditioning just on its parent. Disjoint groups of rows also satisfy the determinant product bound by the same restriction principle. Thus every marked edge must satisfy $P_{IJ}s_*^{k-2}\ge g$.

For an initial upper bound, group equal ordinary sizes. For a size occurring $c$ times and profile counts $i,j$, the intersection count lies between $\max(0,i+j-c)$ and $\min(i,j)$. Hence the weighted intersection is in the corresponding summed interval. For either exceptional $t=-1,2$, replace $|A_{IJ}|$ by the distance to the interval after the displayed affine transformation. This can only increase the pair determinant. Keep the larger estimate. Edges failing the necessary bound above need not contribute. Call the resulting bounds $P_{ij}$ for count profiles $i,j$, let $P_i=\max_j P_{ij}$ and $P=\max_i P_i$, with zero for empty sets. The code uses the following bounds, flooring the determinants of scaled integer submatrices as appropriate.

| Marked shape | Necessary upper bound on the scaled determinant |
|---|---|
| One edge | $P$ |
| Two incident edges, or a triangle with one edge ignored | $W=\max_i\lfloor P_i^2/s_i\rfloor$ |
| Two disjoint edges | $P^2$ |
| Three-edge star | $\max_i\lfloor P_i^3/s_i^2\rfloor$ |
| Three-edge path | $\max_{ij}\lfloor P_{ij}P_iP_j/(s_i s_j)\rfloor$ |
| Two incident and one disjoint edge | $WP$ |
| Three disjoint edges | $P^3$ |

This exhausts the simple graphs of one, two or three edges after removing isolated vertices. The one-edge and three-edge path cases need no further checks. For the other survivors, expand **all** subsets of ordinary cliques, so relative positions are now exact, and enumerate $t=-1,2$ for marked pairs and $t=0,1$ otherwise.

For a star, fix the center and enumerate the leaves with repetition up to permutation, dropping combinations whose product of incident determinants fails the tree bound. In the triangle the last leaf-to-leaf edge is also marked. For a disjoint additional pair first require the three-vertex determinant times $P$ to reach $g$, then try all remaining pair choices that could suffice and all six cross entries. For a matching, order the profiles within each edge and the edges themselves, with repetitions. For two edges compute the four-coordinate determinant for all 16 cross assignments. With diagonal blocks $B,C$ and cross block $R$, the expanded formula used is
\[
  \det B\det C-\operatorname{tr}(\operatorname{adj}B\,R\,\operatorname{adj}C\,R^\top)+\det(R)^2 .
\]
For three edges, save every four-coordinate trial that could reach $g$ on multiplication by the best remaining pair. Combine all compatible triples of these trials, checking all three four-plus-two product bounds and finally the full six-coordinate determinant. The three cross blocks have disjoint entries, so no further choices are concealed.

In all, 2,591 ordinary partitions across sizes 17 through 21 suffice. The exact final tests included 1,741,974 triangle assignments, 4,448 two-leaf assignments (including the disjoint-pair case), 9,872 four-coordinate matching tests at size four, 400 four-vertex star tests, 370,816 five-coordinate tests, 2,104,624 four-coordinate tests within size six and 8,306 six-coordinate tests. No strict improvement of any of the three displayed peaks survives. This proves Theorem 1. $\square$


## 3. First exhaustive method — connected graphs and outward steps

The executable built from `search_r2.cpp` covers high Grams without assuming squareness along the way. It serves both as an independent search and as the proof of the ceiling $M$ in §2.4.

### 3.1 Catalogue coverage

A connected binary graph on $f$ vertices is admissible if it occurs as a whole component of some high binary graph on $n$ vertices. Such a component has a high completion with the other vertices partitioned into cliques. Indeed one can clone only in its complement, leaving all cross-entries $-1$. Each step strictly increases the determinant, so the procedure terminates in the finite relaxed set. Call the cliques added in this way a pad.

Construct admissible connected graphs by increasing size. Keep only candidates admitting a high pad completion.

1. Insert the clique.
2. Take a previously listed connected graph $H$ and a nonempty collection of cliques, occupying $f-1$ vertices altogether. Add a vertex joined completely to those cliques and to a nonempty subset of $H$.
3. Close the list at size $f$ under deleting a member of a true-twin pair and adding a vertex joined to a nonempty subset of what remains. The other twin preserves connectivity after the deletion.

Here are the coverage proof and the exact restrictions used by the implementation. Fix a high completed graph with a nonclique connected component $C$. An eligible edge joins two non-cut vertices of $C$ that are not true twins. Among eligible edges choose one maximizing the lexicographic triple
\[
 (|N_i\triangle N_j|,\ |N_i|+|N_j|,\ \max(|N_i|,|N_j|))
\]
for **closed** neighborhoods. Lemma 2 improves in one direction. The result is connected and has a true-twin pair, so rule 3 reverses it. In reversing the deletion write $u$ for the restored neighborhood. If $|u|\ge2$, every non-cut vertex of the smaller graph remains non-cut after restoration. Thus no edge between two such old vertices may score above the best edge incident to the new vertex. Ties are allowed and the latter comparison even allows cut neighbors. The function `possible` imposes just this necessary restriction, giving twins score zero. The integer weights 2048 and 32 used there preserve the stated order for $n\le23$.

If there is no eligible edge, some vertex is a cut vertex. Choose a root that is not one, for example a leaf of a spanning tree. Among cut vertices take $v$ minimizing the number of vertices outside the root component of $C-v$, excluding $v$. All vertices outside that component other than $v$ are non-cut in $C$. Otherwise a cut vertex there separates a strictly smaller nonempty set from the root, since the root side and $v$ stay connected. Thus each of those other components is a clique, and all its vertices are adjacent to $v$ by connectivity and the twin property. For any one of them, say $w$, the edge $vw$ has unequal profiles. If the improving clone replaces $w$, connectivity is preserved and rule 3 applies. The restriction just proved cannot reject this case, since all non-cut to non-cut edges of $C$ join twins. If the clone replaces $v$, the root side remains a whole, smaller, connected component of a high graph. It occurs by induction and rule 2 restores $v$.

For rule 2, any non-cut to non-cut edge of the old $H$ with unequal closed neighborhoods must have an endpoint that becomes a cut vertex. This is possible only if that endpoint is the **sole** vertex selected in $H$. The function `pendant_options` intersects the endpoint sets of all such edges. With none it allows every nonempty selection, with any it allows just a singleton from the intersection. This reasoning applies because rule 2 is needed only in the no-eligible-edge case.

Induct at a fixed size on decreasing determinant of the **full** completion for connected cloning steps. All required predecessors thus come earlier, either by strict increase or by smaller size. All selections are sorted within the **current** twin classes after deletion. Permutations within those classes fix the smaller graph. An old class may split into new ones. In particular no restriction forces formerly cloned vertices to stay twins.

### 3.2 Exact tests for adding one vertex

Here put $h=(n+1)/4$ and $B=hI+A$ with $A$ the simple adjacency matrix, so $G=4B-J$. Store
\[
 m=\det B,\quad w=\mathbf1^\top\operatorname{adj}(B)\mathbf1,\quad S=w/m .
\]
Then $D=4m-w$, and disjoint union multiplies pairs by $(m,w)\circ(x,y)=(mx,wx+my)$. A clique of order $r$ has $m=(h-1)^{r-1}(h-1+r)$ and $S=r/(h-1+r)$. Each old $B$ is positive definite. The old union has positive definite $G$ exactly when $D>0$, and the extension then requires a positive last Schur complement. For each pad size retain the upper hull of $(x,d)$ with $d=4x-y$. A pad contributes $md-wx$ for a fixed component, so domination by a vertical comparison or a chord is sufficient. `make_pads` checks this for **every** omitted pad. This works also after fixing the final extension, without requiring the same best pad for all extensions.

Write $(m,w)$ for the old connected part, $(a_0,b_0)$ for the pendant cliques, $(M_0,W)=(m,w)\circ(a_0,b_0)$, and $z=b_0/a_0$. An empty collection has pair $(1,0)$. For the selected nonempty indicator $u$ on the old connected part put $q=u^\top\operatorname{adj}(B)u$, $c=u^\top\operatorname{adj}(B)\mathbf1$. With a particular pad let $E=M_0d-Wx$, the old normalized determinant on $n-1$ vertices. The extended determinant is
\[
 E(h-z-q/m)-\frac{x}{M_0}(M_0-a_0c-mb_0)^2 . \tag{2}
\]
Indeed the new profile is $4u_{\rm full}-\mathbf1$, with ones on all pendant cliques and zeros on the pad in $u_{\rm full}$. Applying the rank-one inverse formula to $4B_{\rm full}-J$ gives (2).

The proof at 690 million formerly permitted the shortcut $z+1/6<1$. **No such shortcut is used here.** Restrict the old Schur calculation to just one selected coordinate, the pendant cliques and the pad. For $z_1=z+1/h$, necessary conditions are
\[
 d/x>z_1,\qquad
 E\left(h-z_1-\frac{(1-z_1)^2}{d/x-z_1}\right)>T,\qquad
 (h-z_1)\frac{U_{n-1}}{4^{n-2}}>T.
\]
The last one follows also from $q/m\ge1/h$. All divisors used in `make_plan` are positive. Floors of ratios are followed by strict integer comparisons.

For a prefix of the connected part take its determinant $e$ and the three corresponding numerators $q_i,c_i,w_i$. The same restriction argument gives
\[
 q_i/e+z+\frac{(1-z-c_i/e)^2}{d/x-z-w_i/e}<h-T/E . \tag{3}
\]
Use the largest surviving $d/x$ on the left and independently the largest $E$ on the right. To test (3) in integers, `Grow` uses $s=2^{44}$ and $Z=\lfloor sz\rfloor$. It rounds $e(h-T/E-z)$ up by using
$\lfloor e(hs-\lfloor sT/E\rfloor-Z)/s\rfloor+1$.
It rounds $e(d/x-z)-w_i$ up using
$\lfloor e(\lfloor sd/x\rfloor+1-Z)/s\rfloor+1-w_i$.
The center $e(1-z)$ is enclosed between $\lfloor e(s-Z-1)/s\rfloor$ and $\lfloor e(s-Z)/s\rfloor+1$. The distance from $c_i$ to this interval is a lower bound for the numerator's absolute value after scaling by $e$. All rounding is therefore in the permissive direction. Equation (2) is tested exactly with each actual surviving pad at a leaf.

The Bareiss trace stores $\ell=-v^\top\operatorname{adj}(B_{\rm old})$ for the next incidence vector $v$. If the last pivot was $e_0$ and the bit is $\varepsilon$, put $b=\ell u_{\rm old}+e_0\varepsilon$ and $y=\ell\mathbf1+e_0$. Block inversion gives
\[
 (q_i,c_i,w_i)=\{e(q_{i-1},c_{i-1},w_{i-1})+(b^2,by,y^2)\}/e_0 .
\]
The coefficients of earlier right-hand sides occupy the vacated columns of elimination. A later row with entry $t$ is updated by $(e\,\mathrm{row}-t\,\mathrm{pivot})/e_0$, and the new right-hand-side coefficient is $-t$ since the pivot's current right-hand-side coefficient was $e_0$. Hence these are precisely the coefficients obtained by eliminating against the identity.

### 3.3 An extra edge-count test

For the pendant rule, let the old connected part have $r$ vertices, $b$ edges, $k\ge1$ selected and $l=r-k$ unselected vertices. Its exact full cost on the left of (3) is the maximum over $\lambda\in\mathbb R$ of
\[
 z(1-\lambda)^2+2\lambda-(d/x)\lambda^2+
 (u-\lambda\mathbf1)^\top B^{-1}(u-\lambda\mathbf1).
\]
Complete the square to see this identity. If $l>0$ there is at least one crossing edge. Hence the quadratic energies of the two indicator vectors under $B$ are at most
\[
 P=hk+\min(k(k-1),2b-2[l>0]),\qquad
 Q=hl+\min(l(l-1),2b-2)
\]
with $Q=1$ by convention for $l=0$. In the variational formula for the last term take the vector equal to $(1-\lambda)k/P$ on selected indices and $-\lambda l/Q$ elsewhere. For $0\le\lambda\le1$ this gives the lower bound
\[
 (z+k^2/P)(1-\lambda)^2+2\lambda-(d/x)\lambda^2
       +(l^2/Q)\lambda^2+2kl\,\lambda(1-\lambda)/(PQ).
\]
Round $z,k^2/P,l^2/Q,kl/(PQ)$ down and $d/x$ up in units of $2^{-30}$. Maximize the resulting quadratic on the unit interval using both endpoints and the vertex if interior and concave, rounding the gain down. Take the minimum over $k$. At $\lambda=0$ the lower bound already supplies $z+k/(h+k-1)$ with the indicated floors. This is nondecreasing in $k$, justifying early termination. The resulting lower bound on cost in `screen` only increases the threshold on $E$.

### 3.4 Unions and exceptional descendants

Enumerate every size partition and, at repeated sizes, every multiset of listed components by nondecreasing indices with repetition. To bound unfinished products set $t=72/101$ and $x_i=tS_i-(4t-1)|C_i|/n$. Applying $y\le\exp(y-1)$ to $y=t(4-\sum S_i)$ gives
\[
 D=(4-\textstyle\sum_iS_i)\prod_i m_i
 \le (h^n/t)\prod_i[(m_i/h^{|C_i|})\exp(-x_i)].
\]
For each factor use $\exp(x_i)\ge(1+x_i/64)^{64}$, with positive base. Round down the base and each of six squarings in units of $2^{-30}$, then round the quotient up. All subsequent products round up. The denominator is checked positive. Sorting these upper scores permits a break only if even the largest available scores in all remaining slots give at most $tT/h^n$. At every retained full leaf use the exact $4m-w$.

For a high Gram $G$ put $K=4DG^{-1}$. A symmetric change $4\eta$ at one pair, $\eta=\pm1$, gives by the rank-two determinant lemma
\[
 D'=D+2\eta K_{ij}-(K_{ii}K_{jj}-K_{ij}^2)/D. \tag{4}
\]
The last quotient is the normalized complementary principal minor, by Jacobi's identity. The code rebuilds the parent inverse by integral bordering of $B=(G+J)/4$, followed by the rank-one update. In particular, if $R=\operatorname{adj}B$ and $v=R\mathbf1$, then $K=(DR+vv^\top)/\det B$.

Starting from each binary parent capable of an outward step by (1), try every unordered pair. Move $-1,-5,\ldots$ down by four or $3,7,\ldots$ up by four. Recurse on a child whenever it exceeds the necessary parent floor, **including nonsquares**. The unchanged principal submatrix and the positive new determinant ensure positive definiteness. Require nondecreasing pair order with repetition. Every target can be corrected in reverse order since (1) holds for every exceptional pair at every high intermediate step. This covers all multisets of moves, even repeated moves on one entry. Different descriptions can give isomorphic signed graphs. Only final candidates need be squares, and every such description is sent to Python.

For the 690 million check the parent floor is deliberately weakened to $695\,000\,000^2$. At 685 million the weaker $\delta=0$ version of (1) deliberately exercises the second outward level. At other cutoffs the code uses $\delta=3/5$.

## 4. A second exhaustive method — a maximum principal minor

The search in `pairs_r2.cpp` builds arbitrary symmetric matrices over the four-entry alphabet directly. It does not construct components by cloning. Both programs share low-level bit, graph and integer utilities. Section 4.8 supplies a separate implementation of those operations. The direct alphabet inequality of §2.5 makes the order-23 calculation logically independent of the connected enumeration.

### 4.1 Choosing a core and bounding all preceding levels

Fix a hypothetical high Gram. Among all principal submatrices of order $n-2$ take one of **maximum determinant**, $H$, with $d=D(H)$ and $K=4d H^{-1}$. For a proposed extra profile $v$ put
\[
 e=D(H+v)=\tfrac d4(n-v^\top H^{-1}v),\qquad b(v)=Kv/4 .
\]
Here $H+v$ denotes bordering, with diagonal $n$. Deleting old coordinate $i$ after appending $v$ gives determinant $(eK_{ii}+b_i(v)^2)/d$ in normalized units. This follows by the block inverse formula, which gives the bordered $K$ as
\[
 \begin{pmatrix}(eK+b b^\top)/d&-b\\-b^\top&d\end{pmatrix}.
\]
Thus $eK_{ii}+b_i(v)^2\le d^2$ for both actual extra rows. For the other profile $w$ use $f$ for its one-row determinant and $y$ for the mutual entry. Schur complementation gives
\[
 z=(dy-b(v)^\top w)/4,\qquad dD=ef-z^2 . \tag{5}
\]
The quantities $b_i,z$ are integral, being suitably normalized bordered minors. With $k=\max_iK_{ii}$, (5) and $ek,fk\le d^2$ imply $d^3>T k^2$.

Now delete a coordinate of maximum $K_{ii}$ from $H$, and repeat the same greedy deletion down to one coordinate. At any reached matrix of size $j$ write $d,k$ for its analogous quantities. Then
\[
 d^{n-j+1}>T k^{n-j}.
\]
Indeed if its successor has normalized determinant $e$, the deletion that gave the current matrix was maximal **in that successor**. Hence $ek\le d^2$, and the necessary inequality on that successor is $e^{n-j}>T d^{n-j-1}$. Combining them gives the claim. In the forward construction it suffices to admit every extension above the floor of $(T d^{n-j-1})^{1/(n-j)}$ satisfying all the substitution inequalities. The floor is by GMP integer root. Ties are allowed throughout. No nested sequence of globally maximal minors is assumed.

### 4.2 Profile enumeration

Write $v=4u-\mathbf1$ with each coordinate of $u$ in $\{-1,0,1,2\}$. The pair of bit graphs in `Marks` encodes positivity and exceptional status separately. The diagonal has marker 1. Identical marked rows represent true twins. Within each current twin class take weakly decreasing coordinates of $u$, since permutation there preserves the parent. The processing order prioritizes large such classes without affecting feasibility.

For a leading prefix $H_i$ let $d_i=D(H_i)$ and $e_i=D(H_i+v_i)$ with $d_0=4,e_0=n$. Write $K_i=4d_iH_i^{-1}$. Then
\[
 b_i=(K_i v_i)_i/4,\qquad e_i=(d_i e_{i-1}-b_i^2)/d_{i-1}.
\]
This is the old-coordinate deletion formula. The diagonal coefficient of the new bit $u_i$ in $b_i$ is $d_{i-1}$. Hence the updates for bit $t$ from bit zero cost $-2t b_i(0)-t^2 d_{i-1}$. The ratio $e_i/d_i$ is a Schur complement divided by four and is nonincreasing by restriction. If the required final $e$ exceeds $L$, it is necessary that $e_i>\lfloor Ld_i/d\rfloor$. This proves the prefix test also for a rejected prefix with nonpositive extended determinant.

At order $n-2$ one of the two one-row determinants in (5) must exceed $R=\lfloor\sqrt{Td}\rfloor$. Collect those profiles, retaining the largest $E$. If none survive, this core is finished. Otherwise include all the remaining profiles with $Td/E<f\le R$. Any actual partner must satisfy this since $ef>Td$. Optional necessary tests in §§4.4–4.5 are applied before computing $E$, so this maximum remains sufficient for any actual sign realization. Combine all unordered profile pairs with repetition, in decreasing determinant order while the product is large enough.

### 4.3 Restoring relative order and testing squares

The two profiles cannot simply be sorted independently and laid side by side. Fix the first and allow the second every relative arrangement within old twin classes. When either has exceptional coordinates the program uses multiset permutations, retaining decreasing order within equal entries of the first. If one profile is constant in a class, no further arrangement there is needed.

For two binary profiles start with their ones aligned in each class. If the class has size $s$ and the two counts are $i,j$, the intersection can decrease by any integer from 0 to $\min(i,j,s-i,s-j)$. All arrangements with the same intersection are equivalent under a simultaneous permutation. Since $H$ acts by $a$ on differences in the class, each lost intersection increases $z$ in (5) by $4d/a=d/(h-1)$, regardless of the class. Where this increment is used the code checks its integrality. Test every total loss from zero to the sum of the class capacities, and each of the four mutual entries. For a high square, restore every allocation of that total among the classes. This compression preserves even cases where the profiles coincide before the rearrangement.

The square test first checks an exhaustive residue table modulo $64\cdot9\cdot5\cdot7$, then uses integer Newton iteration and multiplication. A rejection by the table is conclusive since every residue of an integer root was included. Every accepted weighted graph is serialized in full. At the final levels the program deduplicates children locally within a parent and allows visits through distinct tied parents. Consequently its core and pair counters count visits. The square output uses a global set with equality of the complete packed graphs, never equality of a hash alone.

### 4.4 Local quadratic forms

The following necessary test accelerates the search. It is also run on earlier unscreened lists in a different way in Python. If $G=XX^\top$ with rational invertible $X$, its quadratic form is equivalent to the identity and its Hasse invariant is $+1$ at every prime. The Hilbert symbol conventions are given in §8.2. Successive Gaussian pivots of a positive definite Gram have square classes $d_i/d_{i-1}$, since powers of four are squares. Bilinearity and $(u,u)_p=(u,-1)_p$ give
\[
 \epsilon_p(H)=\prod_{i=1}^{n-2}(d_{i-1},-d_i)_p .
\]
Appending one row of determinant $e$ and a final row of square determinant multiplies this by $(d,-e)_p(e,-1)_p$. Thus each proposed profile must satisfy
\[
 (-d,e)_p=\epsilon_p(H)(d,-1)_p .
\]
The code checks 2 and all odd primes through 131. For an odd prime not dividing $d$, $H$ has a unit orthogonal basis over the local integers. Indeed, some vector has unit norm by polarization, and a unit pivot splits off integrally. Repeat in its unimodular complement. Hence $\epsilon_p(H)=1$ there and it suffices to require even valuation of $e$ when $-d$ is a nonsquare unit. All other cases use the full symbol formulas and a finite table of allowed unit and valuation classes. At two we retain the odd unit modulo eight and the valuation parity. At odd primes only the Legendre class and valuation parity are needed.

Python recomputes the full leading minors in its own row order after canonicalization. It can skip an odd prime that does not divide the square root by the same unit argument on the full Gram. The finite prime set is sufficient for every recorded rejection. Passing it is only a necessary condition.

**An elementary necessity proof.** For §§4–5 the following short verification suffices, without using the local or global classification of quadratic forms. Use the symbol formulas of §8.2, taking residues of a rational unit by inverting its denominator. They are symmetric, multiplicative in each argument, invariant under square factors, and satisfy $(x,-x)_p=1$. At two, multiplicativity follows because $(u-1)/2$ and $(u^2-1)/8$ add modulo two under multiplication of odd units.

For rational $x\ne0,1$ these formulas also give $(x,1-x)_p=1$. If the valuation of $x$ is negative, factor $1-x=-x(1-1/x)$ and reduce to positive valuation. Otherwise interchange the arguments when needed. Two units at an odd prime give 1, and if one valuation is positive, the other unit is 1 modulo that prime. At two we may now write $x=2^m u$, $m>0$. For $m\ge3$ the other argument is 1 modulo eight. At $m=2$ it is 5 modulo eight and the valuation is even. For $m=1$ the exponent is
\[
            -u(u-1)/2+u(u-1)/2=0 .
\]

Thus for positive rationals $a,b$ and $c=a+b$, applying this relation to $a/c$ gives $(a,b)_p=(c,ab/c)_p$. This proves that the product of symbols over all unordered pairs in a positive rational diagonalization is invariant under replacing $a,b$ by $a+b,ab/(a+b)$. Symbols paired with a third coordinate are unchanged in product. Permutations and rational square rescalings are harmless too. These moves suffice for invariance under every rational change of orthogonal basis. To make any prescribed first vector in the new basis, rescale the old vectors occurring with nonzero coefficients so that it is their sum, then combine two summands at a time. Two orthogonal vectors $v,w$ of squared lengths $a,b$ are replaced by $v+w,(bv-aw)/(a+b)$ of the displayed squared lengths. Induct in the rational orthogonal complement of the prescribed vector. The identity matrix has product 1, proving the necessary condition used here. The odd-prime unit argument above may likewise be performed with rational operations whose denominators are prime to $p$.

### 4.5 A finite-field obstruction using the sign entries

Here $n=23$. This test applies to **partial** rows of a putative realization and uses that their entries have absolute value one. It need not hold for arbitrary relaxed Grams. Let $Y$ consist of $j$ rows of $X$ and $H=YY^\top$. Within each class of identical rows of $H-20I$ take the formal differences from one fixed representative. Suppose their numbers in the nonsingleton classes are $p_1,\ldots,p_s$, and put $t=\sum p_i$. Order them so that the largest two are $u,v$, padding with zeros.

**Lemma 4.** Over $\mathbb F_5$ the span of the corresponding differences of rows of $Y$ has dimension at least the largest applicable bound below.

| Condition | Lower bound |
|---|---:|
| Always | $\min(t,3)$ |
| $t\ge4,\ u\ge2$ | 4 |
| $u+v\ge5$ or $t\ge6,\ v\ge2$ | 5 |
| $u\ge6$ | 6 |

**Proof.** Denote the map from the formal difference space to the row differences by $x\mapsto Y^\top x$. For a nonzero vector in its kernel modulo five take any integral lift $x$ with zero sum on each class. Then $Hx=20x$. The vector $y=Y^\top x/10$ is integral, by the congruence and the even sum of the coordinates, and nonzero by positive definiteness. We have
\[
 \|x\|^2=5\|y\|^2,\quad Yy=2x,\quad
 10\mid\|x\|^2,\quad \|x\|^2\ge10\|x\|_\infty,\quad \|x\|_1\ge10 .
\]
Indeed $\|x\|^2$ is even, $2|x_i|\le\|y\|_1\le\|y\|^2$, and some entry of $10y$ is nonzero.

The small finite check in `rank_r2.py` is as follows. Enumerate all coefficient vectors over $\mathbb F_5$ whose first nonzero coefficient is 1, **allowing zeros**. For the vector and its double, append in each class the negative of its sum modulo five to represent the designated row. Take residues in $\{0,\ldots,4\}$ and subtract five from the largest $b$ residues if their sum is $5b$. Apply the three necessary tests just displayed. It suffices to try these particular lifts, since every lift of a true dependence must pass.

There are no surviving directions for any partition of $t\le3$, any partition of 4 except $1+1+1+1$, or for $(3,2),(4,1),(5),(6)$. For $(2,2,2)$ and $(2,2,1,1)$ there are respectively 324 and 432 surviving projective directions. No two span a plane of surviving directions, checked by trying $x+by$ for $b=1,2,3,4$ for each distinct pair and including all nonzero scalar multiples in the membership table. Thus on these six formal differences the kernel has dimension at most one. These cases imply exactly the table by choosing subsets of differences inside classes. In particular if $v\ge2$ but $u+v<5$, the first two classes each supply two differences and another two may be chosen wherever available. $\square$

For the upper bound, let $r$ be the rank of $H$ modulo five and $c$ the determinant class of its nonsingular quotient. The row space of $Y$ contains a nondegenerate subspace of dimension $r$ with determinant class $c$. The differences lie in the radical of the row space since $Hx=20x$, and hence in a totally isotropic subspace of the orthogonal complement of this nondegenerate part. Its dimension is at most
\[
 W=\lfloor(23-r)/2\rfloor-
 [\,23-r\text{ even and }c\text{ nonsquare}\,].
\]
The first bound follows from orthogonality. In dimension $2b$ equality with $b$ forces a matrix of the form $\left(\begin{smallmatrix}0&I\\I&C\end{smallmatrix}\right)$ in a suitable basis, of determinant $(-1)^b$, a square modulo five. The ambient determinant is one, so this is impossible for nonsquare $c$. This proof needs no sufficiency assertion from the classification of finite-field forms.

One representative per class suffices for elimination, since the omitted differences are radical. The code diagonalizes symmetrically modulo five, replacing a zero diagonal by the norm of the sum of two basis vectors with nonzero pairing if necessary. The product of nonzero pivots gives $c$. A faster initial upper bound on twice the dimension is $23-j+\nu_5(D(H))$, since the corank of an integral matrix modulo five is at most the valuation of its determinant. This follows by elementary elimination or Smith form. It can only reject when the dimension inequality already fails.

If an additional row splits an old twin class by its proposed entries, its inner product is a nonzero functional on the old difference span. Indeed the four entries are distinct modulo five. The differences **retained** within the equal-entry subgroups lie in the kernel of that functional, so their dimension must be strictly less than $W$. Apply Lemma 4 again just to those subgroups. This test can be made as soon as the entries on all nonsingleton classes are known, independently of entries still to come. It never asserts that two profiles must be sorted in the same relative order.

### 4.6 Sharing the last three rows

The full order-23 run reuses computations over a common parent of size 20. This version is called `fast`. The version called `rank` uses the very same local and finite-field restrictions and independently enumerates the extensions of each 21-row core. The version called `sieve` uses only the local restriction, and `plain` uses neither. For the next paragraph use $d$ for the **20**-row normalized determinant, $e$ for a chosen 21-row child and $p,q$ for its 22-row extensions.

First generate all eligible 21-row children as in §§4.1–4.2. Among those retained let the largest determinant be $C$. For either of the remaining rows let $f$ be its determinant when appended just to the 20-row parent. Maximality of the 21-row minor gives $f\le e$. If we undo one extension we have $p\le ef/d$ by (5), and likewise $q\le e^2/d$. A high completion requires $pq>Te$, so necessarily
\[
  p>Td/e,\qquad T d^2/C^2\le T d^2/e^2 < f\le e\le C .
\]
This proves that **one** list of profiles over the 20-row parent, formed using only the two outer bounds, suffices for all children. In this list we do **not** require the 20-row parent to be maximal in the matrix of determinant $f$. Both successive divisions used for each lower bound round down. This is safe even if their composition rounds further down than a single division. It avoids ever forming the product $Td^2$.

For a fixed child restore every relative order of a profile from this common list against the child's defining row, testing every allowed mutual entry. Equation (5) now computes $p$ exactly. Require $p>Td/e$, apply the local tests and maximality inequalities for the **21**-row child and retain all survivors. The binary overlap method removes the last one in the intersection and adds the first available zero in the complement. This preserves order within the split classes. In the exceptional case the permutation routine explicitly sorts within each equal subgroup. If the child's defining row is itself a new true twin, require the final entry of the profile to be no larger than the preceding twin's. Hence the resulting profiles are sorted within the current child's classes. Section 4.3 can now be applied again to the two 22-row extensions, including all their relative orders. These two applications of the symmetry reduction have different parent matrices.

Keeping one isomorphic copy of a 21-row child suffices even when its distinguished 20-row predecessor can be embedded in several ways. For any one such embedding, replacing the distinguished row by a prospective endpoint still gives a 21-row minor of the full matrix, so $f\le e$ and the same proof covers its profile. The implementation uses the same order within the first twenty coordinates for all these computations. It obtains the new inverse from the displayed bordering identity, and still checks all twenty-one substitution inequalities.

### 4.7 Why the largest 21-row core must be binary

Here is a separate structural check on the large search. It allows a second implementation to use binary cores from the outset. The first implementation deliberately allows the entire four-entry alphabet at every step.

**Theorem 2 (one-coordinate extremum).** Fix $j\in\{21,22,23\}$, $p=23-j$. On relaxed $j$-row Grams $A$ of diagonal 23 over the four-entry alphabet, prescribe the score $z$ of a marked pair, one of whose endpoints is $i$. Put $d=D(A)$ and $k_i=D(A-i)$. The exact maxima of $d^{p+1}/k_i^p$ are as follows.

| $j$ | $z=-5$ | $z=7$ |
|---:|---:|---:|
|21| $2331534488906250000000/5329$ | $6159543750000000000000/14641$ |
|22| $3195100390869140625/7$ | $351132475078125000000/787$ |
|23| $479110748291015625$ | $474490722656250000$ |

In particular the square-root floors of the first row are $661\,451\,585$ and $648\,617\,858$. By §4.1 a maximum 21-row core of a full Gram at or above the record must have $d^3/k_i^2>T$ for **every** $i$. Hence it is binary. Equivalently, every exceptional pair touches at least one of the two removed rows. This holds before imposing squareness or any sign constraints.

**A weighted-diagonal reduction.** Put $u=d/k_i$, so $0<u\le23/4$. For any $v>0$,
\[
 (p+1)v^p d-pv^{p+1}k_i\le d^{p+1}/k_i^p,
\]
with equality at $v=u$. Indeed $x^p(p+1-px)\le1$ for $x=v/u\ge0$. At an extremizer fix $v=u$ and reduce the diagonal at $i$ to $w=23-4pv/(p+1)$. The normalized determinant becomes $d-pv k_i/(p+1)=d/(p+1)$, positive with the remaining principal submatrix unchanged. Thus the modified matrix is positive definite. Maximizing this new determinant at fixed $w,z$ and then raising the diagonal again gives a maximizer of the original ratio, by the inequality. Here $23/3\le w\le23$.

Keep the two marked vertices fixed and maximize over successively larger sets of ordinary vertices. The first extension using two $-1$ entries has cost
\[
  (w+23-2z)/(23w-z^2)<3 .
\]
This follows already at $w=23/3$, and the comparison after clearing denominators only improves with $w$. Thus the first ratio of maximum **unnormalized** determinants exceeds 20. Cloning an ordinary vertex as in Lemma 1 propagates this strict bound to all later ratios. All ordinary one-coordinate Schur complements at an optimum exceed 20. Inward moves and improving clones between ordinary vertices preserve the marked data and the alphabet. Therefore the ordinary vertices form cliques of true twins, including identical profiles to the marked pair. They may have exceptional scores toward either endpoint.

**Two-profile calculation.** Use the notation $H,L,b,E,w_i$ of §2.5 on the ordinary partition of $j-2$, with $H$ its normalized determinant. Each endpoint selects a vector of integer scores $u_i\in\{-1,0,1,2\}$, meaning entry $4u_i-1$ on ordinary part $i$. For the two vectors $u,v$ let $m_u=L-\sum w_i u_i$. The two diagonal entries of the scaled Schur matrix and the off-diagonal entry are
\[
 x=6E-b\sum w_i u_i^2-m_u^2,\quad
 y=6E-b\sum w_i v_i^2-m_v^2,\quad
 Z=E(z+1)/4-b\sum w_i u_i v_i-m_u m_v .
\]
Order the profiles so $x\ge y>0$. Deleting the endpoint with diagonal $x$ gives the larger objective. Its value is
\[
    \frac{H(xy-Z^2)^{p+1}}{E^{p+2} y^p}.
\]
It is at most $Hx^{p+1}y/E^{p+2}$. An upper bound for both $x,y$ is $6E-b\sum w_i/4$. Indeed $u_i^2\ge u_i$ and completing the square in $\sum w_i u_i$ gives the bound.

The verifier `anchor_r2.py` first checks both displayed peaks at each size on explicit examples by ordinary determinants. For the upper tests it uses the smaller peak to drop partitions, individual profiles and pairs only if the upper bounds just proved cannot improve either peak. Profiles are multisets of scores on equal-sized ordinary parts. For each pair, the rearrangement inequality gives the largest and smallest possible weighted inner product by aligning or reversing the sorted scores **within each size**. This follows by swapping inverted pairs. Replacing $|Z|$ by the distance to the resulting interval gives an upper bound without guessing any relative labeling. Every such bound is at most its indicated peak. The checks use 216,619, 91,047 and 18,944 profile pairs respectively, with both marked values on each. This proves Theorem 2. $\square$


### 4.8 Independent binary-core implementation

The extra checker `alternate_r2.cpp` is written separately, using no header from the two main programs. It uses Theorem 2 for binary prefixes and Theorem 1 for at most two exceptional pairs at full size. It uses the same mathematical maximum-minor chain, so a mistake in that theorem would affect both implementations. The connected reverse-cloning check in §3 is independent of that theorem.

The alternate program need not construct canonical graph labels. At each of the first levels through size 19 it groups potential duplicates by a function of determinant and vertex degrees and the degrees of neighbors. Within such a group it deletes a copy only after finding a bijection. Each vertex starts with possible images of matching degree. Mapping one vertex intersects the possibilities for all other vertices with the image's neighbors or nonneighbors as required, always removing the image itself. The procedure tries all surviving choices. Thus a completed match certifies actual isomorphism. At sizes 20 and 21 use equality of determinant to propose comparisons locally among siblings. A missed comparison can at worst cause extra visits.

The optional range argument divides the size-19 list by an invariant integer residue of the graph. Every range regenerates all earlier levels. The residue is formed by assigning the same integer to every vertex of a fixed degree, then summing a fixed function of the vertex integer and its neighbors' sum. Unsigned arithmetic here takes place modulo $2^{64}$. All isomorphic presentations have the same residue. The checker requires consecutive disjoint ranges covering all residues and checks the total size. The optional concurrency file is read at batch boundaries. It changes only the number of workers sharing an entire index interval.

For each selected 20-row parent the alternate code stores the inverse images $b(v)$ for the whole common list of §4.6. For a profile whose digits change by $\Delta$ in a permutation of twin classes, $b$ changes by $d\Delta/5$ since $H\Delta=20\Delta$. If $u$ defines the chosen 21-row child of determinant $e$ and $z$ is as in (5), the inverse image for the extension by $v$ is
\[
  \left((e b(v)-z b(u))/d,\ z\right).
\]
This follows by multiplying the bordered inverse in §4.1. In both applications of the relative-order test the alternate code enumerates **individual allocations** of intersections before determinant testing. For a fixed allocation, changing a mutual entry by $4t$ changes the determinant by $-2tz-t^2d$. One exact division suffices for all mutual entries. Squares pass three independent necessary residue tables followed by integer bisection. The alternate code retains duplicate square descriptions and compares decoded graphs in Python.

Three settings separate the checks. `raw` omits the local and dimension tests. `local` enforces the same 32 prime tests as §4.4 by computing successive pivot square classes. At 2, the two nonconstant bits of an odd unit modulo eight add by exclusive-or, as does valuation parity. At odd primes, use valuation and nonresidue bits. Thus in either case if $x,y$ denote consecutive determinant classes, the pivot class is their exclusive-or. Each Hilbert symbol is computed on the preceding determinant and that pivot. For the last two pivots use the classes of $e/d$ and $1/e$ in §4.4's notation.

The `short` setting applies a shorter list of dimension bounds to more principal submatrices. It uses only these three lower bounds from Lemma 4, namely $\min(t,3)$, 4 if $t\ge4,u\ge2$, and 5 if $u+v\ge5$. It performs **no elimination modulo five**. For a size-$j$ Gram with $t$ formal differences, let $v_5$ be the valuation of its normalized determinant. The dimension is at most $\lfloor(23-j+v_5)/2\rfloor$. If $v_5=t$, the rank is $j-t$ and the determinant square class of its nonsingular quotient is the 5-unit part of the normalized determinant times the product of the class sizes. To see this, change basis to one representative per class and the formal differences. The cross terms with the differences are multiples of 20. The difference block is $20\bigoplus (I+J)$. Divide each of its $t$ rows by five and reduce the whole matrix modulo five. The top right rectangle vanishes and the bottom right determinant is $4^t$ times the product of class sizes. The entire determinant is a unit by hypothesis. This proves the claimed square class since powers of four and the square of the product of sizes are squares. In this case apply the one-unit improvement of §4.5 in even complementary dimension and nonsquare class. If this upper bound just equals the required lower bound, also test the split by a new row as in §4.5. Other optional split tests may be omitted.

Two more applications are useful. For **each** profile over the common 20-row parent, apply the dimension bound to the 21-row matrix consisting of that parent and the profile. For each profile over the chosen 21-row core, apply it to the resulting 22-row matrix too. In either case take the old true-twin classes split by the values of the new profile and make the new row a singleton. These classes give actual twin differences of the enlarged matrix. A larger class could include the new row as well. Using a subset of the differences is legitimate throughout the lower-bound and upper-bound proofs. In the valuation-equality case the determinant calculation uses that chosen list of groups, with all unlisted vertices singletons.

Thus the two screened searches need not keep identical lists. The comparison recomputes an actual largest 21-row principal minor of a discrepant graph from the complementary two-by-two minors of its full inverse, followed by two maximum-diagonal deletions. It tests the dimension and split conditions on this chain. For a graph omitted by the alternate calculation, the comparison also tries adding each omitted row separately to the 20- and 21-row matrices. If needed it can check every principal submatrix of orders 22 and 21. One failed test on **any** actual principal submatrix suffices, even when the generating path is unknown. The Python calculation uses ordinary elimination on all rows modulo five to pick a basis of the nonsingular quotient, then computes that principal determinant directly in the field. Thus no claim that a particular chain of tied choices was used by both programs enters the verification.

**A second proof of Lemma 4's finite input.** The checker `rank_span_r2.py` does not use small integral lifts. Take the $t$ row differences of signs from the fixed representatives and divide by two. They have Gram $5\bigoplus(I+J)$. Within each class any one column of this difference array has entries in $\{0,1\}$ or in $\{0,-1\}$. Enumerate these possible columns $v$ up to overall sign, ignoring zero. For a dependence vector $x$ modulo five, every actual column must obey $x^\top v=0\bmod5$. Hence $5\bigoplus(I+J)$ must be in the span **modulo 31** of the products $vv^\top$ satisfying that condition. Test this by ordinary elimination on the upper triangles. On all fourteen patterns claimed independent in §4.5 no direction survives. For $(2,2,2)$ and $(2,2,1,1)$ the respective 756 and 1,296 possible projective directions contain no projective line, meaning no two-dimensional linear subspace has all its directions possible. This is checked by testing $x+by$ for $b=1,2,3,4$ on every pair. The two computations use different necessary conditions, so their intermediate direction counts need not agree.


## 5. From a square Gram determinant to actual signs

The independent Python verifier receives the entire weighted Gram for every square. For each square it checks the determinant, tests necessary column equations, solves remaining nonnegative integer multiplicities, and searches the actual signs wherever necessary.

### 5.1 Class sums and the inverse test

For clique partitions the class-sum quadratic, pair and integer multiplicity conditions already appear in [Tamura, Theorem 4 and its consequence](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1465-8.pdf#page=3). Here we derive the identities for arbitrary true-twin quotients, including singular quotient score matrices, and use the cofactor congruence in the exhaustive algorithm.

Write $D=k^2$. Group equal rows of $G-aI$ into $m$ classes of sizes $s_i$. With $Z$ the class incidence matrix and $S=\operatorname{diag}(s_i)$ we have
\[
 G=aI+Z H Z^\top,\qquad C=aI_m+HS,\qquad
 \det G=a^{n-m}\det C .
\]
The action of $G$ on class-constant vectors is $C$ and on within-class differences is $aI$. In particular $C$ is similar by a positive diagonal change to a positive definite symmetric matrix. The verifier computes $\det C$ and solves $CR=-DH$ by fraction-free elimination and exact back substitution. The identity
\[
 D(aG^{-1}-I)=ZRZ^\top
\]
follows by multiplication. Thus $R$ is symmetric and integral, the latter by $4DG^{-1}$ integral and $4\mid a$. The verifier compares the resulting determinant with $k^2 4^{n-1}$. On locally tested lists the independent whole-Gram Bareiss computation of §4.4 checks it again.

A sign column $v$ gives $b=Z^\top v$ with $b_i\in\{-s_i,-s_i+2,\ldots,s_i\}$. In any realization $G=XX^\top$, the identities $X^\top G^{-1}X=I$ and $G^{-1}X=X^{-\top}$ require
\[
 b^\top Rb=-3D,\qquad Rb\equiv0\pmod k .
\]
Indeed every sign minor of order $n-1$ is divisible by $2^{n-2}$ by row subtraction. Hence $2kX^{-\top}$ is integral. Whole-column negation lets us identify $b,-b$. The zero vector of class sums is impossible since $n$ is odd.

### 5.2 Two exhaustive enumerations of column types

The first enumerator chooses one row $r$ of $R$ and uses the necessary congruence with $b_i=2x_i-s_i$, $0\le x_i\le s_i$. Divide $\sum 2r_i x_i\equiv\sum r_i s_i\bmod k$ by $\gcd(k,2r_1,\ldots,2r_m)$, rejecting immediately if the right-hand side is indivisible. Enumerate two halves, storing **all** indices per residue and looking up the complementary residue on the other side. Decode matched indices in the mixed radices $s_i+1$. Every match is checked on every row of $R$ and on the quadratic equality.

When that projection is too weak the verifier starts over with the second enumerator. Divide the quadratic equation by a common divisor and write it as $Q(b)=c+b^\top M b=0$. Group up to 4096 combinations on the left. Both algorithms retain the first $\lceil L/2\rceil$ of $L$ lexicographic combinations there, including the zero left half when present. Negation reverses the order. The right half is unrestricted and on the combined vector we require the first nonzero entry in that same order to be negative. Thus one representative of every sign pair is covered.

In the second enumerator pack the left coordinates and their pairwise products as signed sums of powers of $B=2^w$, evaluated by unbounded Python integers. The width is chosen so that $|c|+n^2\max |M_{ij}|<B/2$. For each right half compute
\[
 z=\sum_i(B/2+Q(b_i))B^i,\quad U=\sum_i B^i,\quad H_0=(B/2)U .
\]
Here $i$ indexes the packed combinations. Every digit of $z$ is strictly between zero and $B$, so subtracting $U$ borrows across no boundary. The bitwise expression `z & ~(z-U) & H0` marks exactly the high bits where the digit was $B/2$. Every hit undergoes the original unscaled quadratic and modular tests. Thus the tuning thresholds that select an enumerator cannot change the feasible set. The earlier square lists are used to compare both methods, and a third scalar projection checks the positive controls.

### 5.3 Necessary moment, pair and rank conditions

The products $b_i b_j$ summed across the $n$ columns have target $s_i s_jH_{ij}+[i=j]a s_i$ by $Z^\top G Z$. For the set $V$ of current products the target must lie between $n\min V$ and $n\max V$ and must be $n v_0$ modulo $\gcd_{v\in V}(v-v_0)$. A singleton requires equality. At an attained extreme all columns must attain that extreme. These implications hold with repetitions and can be iterated.

For two distinct actual columns of types $b,c$, their ordinary dot product must be $-b^\top Rc/D$. In a class the numbers of plus signs are fixed, so the possible overlap of the two plus sets is a full integer interval. Therefore the proposed dot product must be an integer in
\[
 \left[\sum_i(|b_i+c_i|-s_i),\quad\sum_i(s_i-|b_i-c_i|)\right]
\]
congruent to the lower endpoint modulo four. This defines compatibility, including a test for using two copies of one type. For each proposed type keep that type and all currently compatible types, then rerun the moment conditions. Delete the proposed type if the necessary tests fail. Iterate until stable. By induction the support of any true solution is preserved. Finally, $Z^\top X$ has rank $m$ because $X$ is invertible. Thus at least $m$ types up to sign are needed.

**An extra parity check on a large example.** One binary candidate, with $k=668\,860\,416$ and all 23 classes singletons, permits 7,806 column types. A small additional test gives a much shorter exclusion than enumerating its cliques. Put $A=Z^\top G Z$, take any reference class $r$ of odd size and form
\[
 u_i(b)=(s_r b_i-s_i b_r)/2\in\mathbb Z .
\]
This is integral by the parities of the class sums. If $b$ runs through the columns with multiplicity,
\[
 \sum_b u_i(b)u_j(b)=
 \frac{s_r^2 A_{ij}-s_r s_i A_{rj}-s_r s_j A_{ir}+s_i s_j A_{rr}}{4}.
\]
Thus the right sides must be integral and their reductions modulo two must lie in the span of the product vectors of the candidate types. Append a leading coordinate 1 to each product vector and the total $n$ to the target. Each column sign cancels, even when some class sums vanish. Gaussian elimination on this binary system is just exclusive-or, with the right sides carried along. A reduced equation $0=1$ suffices for exclusion.

The full example is `DENSE` in `parity_r2.py`. Its 7,806 distinct columns up to sign are re-enumerated by the packed quadratic calculation, and the system is inconsistent. All odd reference classes at the three known sign witnesses pass. The independent full-column program also finds exactly 7,806 and its ordinary product system modulo 31 is inconsistent. The two arguments use different fields and different column enumerations.

### 5.4 Exact multiplicities and sign reconstruction

A feasible support is contained in a maximal clique of the compatibility graph on distinct types. The recursive pivot search in `cliques` starts with all types possible and none excluded. At a node, every as-yet-unreported maximal extension must contain a possible non-neighbor of the pivot, counting the pivot as its own non-neighbor. Otherwise it could add the pivot or was already excluded. Branch on those vertices, intersect both lists with the selected vertex's neighbors, and move each processed vertex to the excluded list. A terminal clique is output only when both lists are empty. This covers all maximal cliques.

On each large enough clique solve for counts $x_j$ with $\sum x_j=n$ and all the moment equations of §5.3. Give $x_j$ cap 1 if two copies are incompatible, otherwise cap $n$, and permit zero. Reduce the linear system modulo the prime 1009 to row echelon form with cleared pivot columns. Enumerate all free variables within their caps and remaining total. Each pivot residue has at most one possible representative in $[0,n]$. Check every recovered count vector again in the **integer** equations. This is a complete finite algorithm for the nonnegative multiplicities.

For surviving counts enumerate actual sign columns with the indicated numbers of plus signs per class. Once a column is chosen, restrict every remaining option to the exact required Hamming distance from it. Distinct columns must be distinct vectors by invertibility. Within each set of rows of the same original class having identical entries on all columns already placed, require the next plus signs to form an initial segment. A permutation in that cell fixes the target Gram and all previous choices, so this preserves a representative of every completion. The next type may be chosen by the smallest option list since columns can be reordered. At full length verify $XX^\top=G$ and $|\det X|=2^{n-1}k$ directly.

The positive controls check the types of **every column** of the supplied witnesses, their pair compatibility and their actual multiplicities. The sign solver then rebuilds a witness from the Gram. A different sign matrix with the same Gram is equally valid.

### 5.5 A second sign exclusion using individual columns

The independent checker `columns_r2.cpp` contains none of the C++ generators' headers and uses no Python sign solver. It starts again with the full $G$. On $[G\mid4I]$ it uses fraction-free Gauss–Jordan elimination with starting divisor 4. At pivot $p$ in position $i$, replace every other row $j$ by $(p\,\mathrm{row}_j-a_{ji}\,\mathrm{row}_i)/d$, with $d$ the previous pivot. The pivot at step $i$ is the normalized leading determinant by the Bareiss identity, using the same recurrence below the diagonal as ordinary fraction-free elimination. All pivots are checked positive and all divisions exact. At the end the array is $[D I\mid K]$, $K=4DG^{-1}$, since these are row operations on the original array. It also checks $D=k^2$, symmetry and $G K=4 D I$ by ordinary multiplication.

Use the $2^{22}$ **individual** sign vectors $v$ with first coordinate positive. A potential column must have
\[
 v^\top Kv=4D,\qquad Kv\equiv0\bmod 2k .
\]
The congruence follows from the sign cofactor divisibility in §5.1. Put $v=\mathbf1-2\mathbf1_W$, $s=K\mathbf1$. If any $s_i$ is odd no column is possible. Otherwise the checker chooses an index $i$ and matches
\[
 \sum_{j\in W}K_{ij}\equiv s_i/2\pmod k .
\]
It splits the 22 free positions into halves of eleven, retaining **every** subset of the second half in a list for its hash bin. It visits all first-half subsets in reflected binary Gray order and checks exact residue equality in the complementary bin. The Gray code $u\mapsto u\mathbin{\mathrm{xor}}(u\!\gg\!1)$ is a bijection by triangularity. The bit changed at a positive index $u$ is the index of its least significant set bit. Thus the cross sums are updated by one signed row. For disjoint halves $A,B$ of $W$, put $f(A)=\sum_{i\in A,j\notin A} K_{ij}$. The exact quadratic test is
\[
 f(A)+f(B)-2\sum_{i\in A,j\in B}K_{ij}
      =\mathbf1^\top K\mathbf1/4-D .
\]
Adding $i$ to a subset $A$ changes $f$ by $s_i-K_{ii}-2\sum_{j\in A}K_{ij}$. These identities follow by expansion. All hits are checked on the full congruence, and the quadratic identity is checked again by multiplication on the congruence survivors.

Fewer than 23 distinct columns are insufficient. For the other cases, only **now** form sums $b=Z^\top v$ over classes, retaining one representative per $b$ up to sign. Two vectors with the same sums up to sign are related by a sign and independent within-class permutations, which preserve $G$ and $K$. Write $M(b)=(1,(b_i b_j)_{j\le i})$. The target
\[
    t=(23,((Z^\top G Z)_{ij})_{j\le i})
\]
must be in the linear span of the $M(b)$ over $\mathbb F_{31}$. With a particular column $v$ chosen, $t-M(Z^\top v)$ must similarly be in the span from columns $w$ with $v^\top K w=0$. Test that condition on the **full raw column list** for each representative. Delete a type when this conditional span test fails and repeat. Standard pivot elimination suffices. All columns of any solution survive by induction. This proof uses neither integer multiplicity solving nor the interval compatibility formula of §5.3.

A live type set is only a necessary condition. The checker requires every live Gram to match the explicit record example by an actual permutation and verifies that all 14 designs of §9 use only columns in its raw list. The checker operates on the square archive. Its conclusion concerns the listed matrices. Completeness of the archive requires the separate generation proof in §4 and its replay.


## 6. The exact runner-up in the relaxed problem

The stability arguments use the general deletion and cloning lemmas in §2. Their finite certificates are in `stability_r2.py` and `nonblock_r2.py`. Write $U=U_n$, $a=n-3$, $p_s$ for the balanced $s$-part partition of $n$, $P(p)=aI+4\bigoplus J_{r_i}-J$ and $B(p)=\det P(p)$. In §§6–8, a decimal is a terminating rational. The determinant gaps are measured **before taking square roots**.

**Theorem A (exact relaxed gap).** For every $n\equiv3\pmod4$, $n\ge63$, the unique maximum up to simultaneous permutation is $B(p_7)$. The largest determinant of any other positive definite symmetric integer matrix with diagonal $n$ and off-diagonals $-1\bmod4$ is attained uniquely up to simultaneous permutation as follows.

* At 63 and 67 it is $B(p_6)$.
* For $n\ge71$, write $n=7q+r$. In $p_7$ replace two copies of $q$ by $q-1,q+1$. If $r=6$, replace two copies of $q+1$ by $q,q+2$ instead. Call the resulting partition $p'$. The answer is $B(p')$.

If the runner-up is $U(1-c_n/n^2)$, then
\[
 \min_{n\ge63}c_n=\frac{2391641}{6488064},\qquad
 \min_{n\ge71}c_n=\frac{5625}{10528},\qquad
 \lim_{n\to\infty} c_n=\frac{98}{121}.
\]
All orders in these statements are $3\bmod4$. The minima occur at 63 and 75 respectively. These constants are sharp for the relaxation. At 59 the balanced six-part value strictly exceeds the seven-part value.

### 6.1 Comparing partitions

Write $d_i=a+4r_i$, $f_i=r_i/d_i$, $h=1-\sum f_i$. When two sizes vary at fixed sum, expansion of $B$ gives an affine function of their product with slope
\[
 16a^{n-|p|}\prod_{\ell\ne i,j} d_\ell
 \left(\tfrac12-\sum_{\ell\ne i,j} f_\ell\right).
\]
A zero part may be erased. On unequal parts differing by at least two, balance by a unit if the slope is positive, otherwise merge. The pair (number of parts, sum of squared sizes) decreases lexicographically, while the determinant never decreases.

Even a balanced partition with $s\ge8$ permits a strictly improving merge of two smallest parts. For $s\ge9$ the sum of the other $f_i$ is at least $(s-2)/(s+4+s/n)>1/2$. For $s=8$ write $n=8u+3$ or $8u+7$. The other sizes sum to $6u+3$ or $6u+6$, and the largest denominator is $12u+4$ or $12u+8$. Thus it suffices to end at $s\le7$. This also explains why no table of partitions growing with $n$ is needed.

For $s\le6$ the balanced value divided by $a^{n-7}$ is bounded above by
\[
 M_s=a^{7-s}(a+4n/s)^{s-1}(a+4n/s-n).
\]
Indeed, even during real averaging of the balanced integer sizes, the sum over the other $s-2$ parts is at most $(s-2)(n/s+1)/(a+4(n/s+1))<1/2$ for $2\le s\le6$, $n\ge63$. The last inequality follows by multiplication, with the tightest case $s=6$. Repeatedly average the extremes. The variance decreases by half their squared difference, so the sizes converge to $n/s$. The one-part formula is exact.

Here are reproducible polynomial certificates for the remaining comparisons. They specify the whole finite test, including the direction of every rounding-free comparison. Put $V=B(p_7)/a^{n-7}$. Index the seven sizes in nondecreasing order. Write $L_{ij}$ for the loss in $V$ from decreasing the $i$th and increasing the $j$th, $i<j$, and $L$ for the choice in Theorem A. For each of the seven progressions starting at $71,75,\ldots,95$ with step 28, the following polynomials, in the nonnegative step index, have nonnegative forward differences at zero through their indicated degrees.

| Polynomial | Degree bound | Constant term |
|---|---:|---|
| $(n^2-1)V-n^2 M_s$, $1\le s\le6$ | 9 | positive |
| $L_{ij}-L$ | 7 | nonnegative |
| $n^2 L-(5625/10528)V$ | 9 | nonnegative |
| $98V-121n^2L$ | 9 | positive |
| $(100n-1)V-100nM_s$, starting instead at the first term $\ge350$ | 8 | positive |

The last line is used in §7. The degrees follow immediately from the product and slope formulas. `large_orders` uses only rational substitution, differences, and a check of the next zero difference. Newton's identity $P(t)=\sum_j\binom tj\Delta^jP(0)$ proves the comparisons for all integers $t\ge0$. The slope formula gives degree at most five for $L$. Comparing the seventh differences of $n^2 L$ and $V$ gives the stated limit, with positive denominator. At 63 and 67 direct substitution gives $n^2(1-B(p_6)/B(p_7))=2391641/6488064,55273057/123306625$ respectively, strictly smaller than every $n^2L_{ij}/V$. At both orders $p_6$ wins among $s\le6$.

The last step into $p_7$ can also be a merge. If the merged size is $x$, the fractional increase relative to the final determinant is at least
\[
 \frac{16(x-1)(1/2-h-f_x)}{a d_x h}.
\]
Here $x-1\ge8$, $f_x\le1/10$, $h\le.37$, $d_x\le(11/7+1/63)n$. The gain exceeds $1/n^2$. The bounds follow from $x\le n/7+1$ and $d_{\max}\le11n/7+1$. The last-step argument proves the asserted runner-up among partitions, including paths that may have had a zero slope earlier.

The runner-up partition is also unique. For $n\ge71$ the constant terms of $L_{ij}-L$ are strictly positive whenever the resulting sorted partition differs from $p'$, checked on the seven starting orders in `uniqueness`. The forward differences preserve strictness. Equal sorted partitions stay equal on a progression since all sizes increase together. At 63 and 67 the six-part partition strictly beats all balanced lengths through five.

It remains to exclude a different partition tying the runner-up by earlier zero-gain moves. At the proposed runner-up one has
\[
 h+\max f_i<\tfrac12<h+2\min f_i .
\]
This is direct at 63 and 67. Otherwise every size lies between $(n-13)/7$ and $(n+8)/7$. For the left side use $h\le1-7n/(11n+11)$ and $f_i\le(n+8)/(11n+11)$. For the right side Jensen gives $h\ge(4n-21)/(11n-21)$ and $f_i\ge(n-13)/(11n-73)$. Both comparisons are weakest at 71. Thus any merge entering this partition has strictly negative product slope before merging, and any balancing entering it has strictly positive slope. No earlier tie can enter it.


### 6.2 Ruling out any closer non-block matrix

Suppose a non-block Gram reaches or exceeds the proposed runner-up. Its determinant exceeds $(1-1/n^2)U$. By Lemma 1 all deletion Schur complements exceed $a+.49$, using $3a/(4n-6)>.7$ for $n\ge63$. In particular $A,B<2.51$ in §2. An inward correction would increase the two-by-two determinant by more than $8\cdot.49>3$, and $(1-1/n^2)(1+3/n^2)>1$, impossible. Improve by cloning up to a partition. This must be $p_7$.

Delete the changed vertex of the last clone, leaving $H$ with parts $r_i$ on $n-1$ vertices. Keep $a=n-3$ throughout. A binary extension $v=4u-\mathbf1$ chooses $k_i$ vertices in part $i$. Direct inversion of $aI+4\bigoplus J_{r_i}-J$ gives
\[
 Q(k)=v^\top H^{-1}v=-1+\frac{16}{a}\sum_i(k_i-4k_i^2/d_i)
  +\frac{(1-4\sum_i k_i/d_i)^2}{h}. \tag{6}
\]
The coefficient of $k_i^2$ is $-\beta_i$, with
\[
 \beta_i=\frac{16}{d_i^2}\left(4d_i/a-1/h\right).
\]
For this deletion $d_i/n\in[11/7-11/n,11/7+1/n]$, $h\ge(4n-18)/(11n-25)>.35$ by concavity of $r/(a+4r)$, and $r_i-1\ge n/7-3$. Therefore $\beta_i(r_i-1)>1/n$. An interior coordinate costs at least $\beta_i k_i(r_i-k_i)$ over the cheaper endpoint by the exact chord identity for a quadratic. That endpoint has positive Schur complement and hence yields determinant at most $U$. Since $U\le n\det H$ by the optimal extension, the loss already exceeds $U/n^2$.

At corners (6) reduces to $F(z)=-1+16z+(1-4z)^2/h$ where $z$ is the sum of $f_i$ over full parts. Zero or one full part gives a partition. For two or more, compare to the specific optimal extension filling one part, with argument $z_0$. With $f_-=7/88$, $f_+=1/10$, we have $z\ge2f_-$, $f_-\le z_0\le f_+$, and
\[
 F(z)-F(z_0)=16(z-z_0)(h-1/2+z+z_0)/h>1/n.
\]
This proves Theorem A.

## 7. A larger gap for sign matrices

**Theorem B (two-sided stability).** Let $n\equiv3\pmod4$, $n\ge7$. If a sign matrix satisfies
\[
    (\det X)^2>\left(1-\frac1{100n}\right) U_n, \tag{7}
\]
then $n\ge63$, $7\mid n$ and its parity-normalized row and column Grams both have seven **equal** blocks. In particular it attains $U_n$. Thus the entire open interval from $(1-1/(100n))U_n$ to $U_n$ is free of squared sign determinants. Section 8 gives a density-one family where the upper endpoint is also impossible.

The exceptional equality alternative matters. The theorem makes no claim that an equal-block sign design exists. The larger gap uses the two Grams together. Theorem A shows why its order in $n$ cannot hold in the one-Gram relaxation.

### 7.1 Finite part through 347

For $7\le n<350$, generate the partitions satisfying (7) by starting at **all** balanced partitions satisfying it and reversing the nondecreasing moves in §6.1. In reverse one can split any part, or take an ordered pair $2\le x\le y$ to $x-1,y+1$. Keep every high output, including ties. These rules cover every such partition by the terminating forward argument, even without the extra merge for $s\ge8$.

For any high relaxed Gram the deletion ratio is $>a+.49$. An exceptional entry would give an improvement factor $>1+8\cdot.49/n^2$, contradicting maximality of $U_n$ since $n\le347$. If a high non-block exists, its last improving clone leaves a high partition. For every one-vertex deletion of such a partition, check $\beta_i>0$ from (6). A high non-block extension then implies one at a corner with two or more full parts, or with one strictly interior coordinate at $1$ or $r_i-1$ and the others at corners. Indeed, keep one partial coordinate partial while minimizing over the other coordinates, then minimize it on its own interior integer interval. This keeps at least one partially filled part and cannot increase the cost.

`small_orders` checks 86 orders, 416 high partitions and 726 distinct deletions (counted separately by order). None of 84,902 multiple-full corners and 632,224 one-partial tests is high. The latter count includes both descriptions of the unique interior value for size two. The only squares among all 416 partitions are the equal seven-part values at 91 and 147. This proves the implication in this range even before applying §8.

### 7.2 High partitions for $n\ge350$

In §§7.2–7.5 call (7)'s strict Gram inequality high. We first prove that every high partition has seven parts with
\[
 .131 n\le r_i\le .155 n,\qquad
 V_p:=\sum_i(r_i-n/7)^2\le 12/7+n/25<.045n. \tag{8}
\]
The path in §6.1 ends at $p_7$ by the final line of the polynomial table. Argue backwards starting there. Suppose the current partition satisfies (8). Then
\[
 h\ge 1-1/(1-3/350+4/7),\quad
 h\le1-1/(1+4\cdot.155),\quad
 \frac{.131}{1+4\cdot.131}\le f_i\le\frac{.155}{1-3/350+4\cdot.155}.
\]
The lower bound on $h$ is Jensen's inequality. The merge formula in §6.1 now gives a fractional gain greater than $.01/n$, excluding a preceding merge. If the last balancing changed $x-1,y+1$ into $x,y$ with $x\le y$, the gain divided by $U$ is
\[
 \frac{B(p)}{U}\frac{16(1+y-x)(h-1/2+f_x+f_y)}{d_xd_y h}
 >\frac{1+y-x}{2n^2}.
\]
The drop in $V_p$ was $2(1+y-x)$. Sum the losses back from the optimum, whose variance is $r(7-r)/7\le12/7$. Highness forces (8)'s variance bound for the preceding partition too. Each squared deviation is at most $6V_p/7$ by the zero sum of deviations. This gives the size bounds and closes the induction. All numerical comparisons in the large-order proof are checked in `sparse_constants` at their indicated worst endpoints.

### 7.3 A local determinant estimate

Allow $P$ to have seven parts of sizes in $[.128n,.158n]$ and total size $n$ or $n-1$, with the same diagonal $n$. For a symmetric perturbation $E$ with zero diagonal and entries in $4\mathbb Z$ put
\[
 m(E)=\sum_{i<j}(E_{ij}/4)^2.
\]
Suppose $P+E$ is positive definite and $m=m(E)\le.015n$. Then
\[
 \det(P+E)\le \det P\exp(-\gamma m/n^2),\quad
 \gamma=\frac{16(1-2\cdot.015\cdot1.55)^2}{1.04}-8\cdot1.55. \tag{9}
\]
Consequently if the full matrix is high, so is $P$, and $m<.0065n$.

Indeed, $P^{-1}-I/a$ is constant on block rectangles with value
\[
   -\frac{4[ i=j ]}{a d_i}+\frac{1}{h d_i d_j}
\]
for block indices $i,j$. Each absolute value is at most $1.55/n^2$. To check, use $a/n\ge1-3/350$, $d_i/n\ge 1-3/350+4\cdot.128=:l$, $.36<h<.39$ and the sharper upper bound $h\le H=1-(1-1/350)/(1+4\cdot.158)$. For the within-block magnitude, $4/(A t)-1/(H t^2)$ decreases for $t\ge l$ when $A=1-3/350$. The cross-block bound is $1/(.36l^2)$.

The set $S$ of touched indices has size at most $2m$. On this set $C=(P^{-1})_{SS}$ has eigenvalues in $[(1-2\cdot.015\cdot1.55)/n,(1.009+2\cdot.015\cdot1.55)/n]$ by the row sum bound. The determinant ratio equals $\det(I+M)$ for $M=C^{1/2}E_{SS}C^{1/2}$. The Frobenius norm of $E$ is $\sqrt{32m}$, hence $\|M\|_{\rm op}\le.04$. Also
\[
 \operatorname{tr}M\le8\cdot1.55 m/n^2,\qquad
 \operatorname{tr}M^2\ge32m\lambda_{\min}(C)^2.
\]
The first uses $|u|\le u^2$ on the integer entries of $E/4$. The second follows by diagonalizing $C$. Apply $\log(1+t)\le t-t^2/(2\cdot1.04)$ for $|t|\le.04$, by integrating $1/(1+t)$, to obtain (9). Since $\exp(z)\ge1+z$, $\gamma\cdot.0065(1-.01/350)>.01$ gives the consequence.

### 7.4 Every high relaxed Gram is a sparse perturbation

We show that every high Gram of full order has the description
\[
 G=P+E,\qquad P\text{ satisfies (8)},\qquad m(E)<.0065 n. \tag{10}
\]
For $n\ge350$ the deletion bound exceeds $a+.7$ at the optimum and $a+.69$ throughout the high region. The inward moves and improving clones therefore lead to a high partition. Reverse that sequence. For each reversal it suffices to find a representation inside the larger neighborhood of (9), since (9) and (8) then give (10) again.

**Reversing an exceptional step.** One pair changes by four, so $\sqrt{m_{\rm new}}\le\sqrt m+1$. For $n\ge700$ this suffices since $(.081+.038)^2<.015$. At smaller orders the gain on correcting any exception exceeds $8\cdot.69$ in the two-row Schur determinant. For magnitude at least nine it exceeds $8\cdot4.69$ since $|c|<2.31$. Thus no high exception occurs through 500 and none of magnitude at least nine through 699. In the remaining range the outward change can increase $m$ by at most three, which suffices.

**Reversing a clone.** Delete its changed vertex from the current Gram, leaving $H=P_0+E_0$. Here $P_0$ is obtained from the current $P$ by the same deletion. Its sizes lie in the larger interval of (9), and $\det H\le\det P_0$. In the preceding binary Gram let $v=4u-\mathbf1$ be the row being restored. Put $Q=v^\top H^{-1}v$, $Q_0=v^\top P_0^{-1}v$. Write $Q_*$ for the smallest cost on $P_0$ among extensions filling just one part. Since $U\ge(n-Q_*)\det P_0$ and $Q_*\ge0$, highness implies
\[
 Q<Q_*+.01.
\]
Set $w=P_0^{-1}v$. The variational formula $Q=\max_z(2v^\top z-z^\top H z)$ yields $Q\ge Q_0-w^\top E_0w$. By the entry bound in §7.3, $\|w\|_\infty\le7.7/n$. Hence
\[
 Q_0-Q_*<.01+8(7.7)^2\cdot.0065/n<.019.
\]

Round $k_i$ independently to $0,r_i$ with mean $k_i$. The expected value of (6) at the rounded vector is $Q_0-\sum_i\beta_i k_i(r_i-k_i)$. Here $\beta_i>19/n^2$. Every corner except a single full part costs at least $Q_*+.04$ by the identity in §6.2 with $f_i\in[.128/(1+4\cdot.128),.158/(1-3/350+4\cdot.158)]$ and $h\in[1-1/(1-3/350+4/7),H]$, including the comparison to $z=0$. Consequently
\[
 L=\sum_i\min(k_i,r_i-k_i)<.016 n,
\]
since $k_i(r_i-k_i)\ge(r_i/2)\min(k_i,r_i-k_i)$. By a union bound, rounding gives the nearest corner with probability at least $1-.016/.128$. This corner must fill just one part because $.04(1-.016/.128)>.019$.

For a sharper estimate set $z=\sum k_i/d_i$. Then $z\le\max f_i+.016/l<1/4$. On part $i$, with coordinate $j$, the exact inverse gives
\[
 w_j=\frac4a\left(u_j-4k_i/d_i\right)+\frac{4z-1}{h d_i}.
\]
This shows $\|w\|_\infty\le4.1/n$. Also $r_i-\min(k_i,r_i-k_i)\ge.112 n$. Repeating the preceding estimate yields
\[
 19\cdot.112 L/n <.01+8(4.1)^2\cdot.0065/n
 <19\cdot.112\cdot.008.
\]
Assign the restored vertex to the single part of the nearest corner. Its addition contributes exactly $L$ to $m$. The new partition differs from the old full partition by at most one unit per part, so its sizes are in the larger interval of (9). The total error is less than $(.0065+.008)n<.015n$, closing the induction.

### 7.5 Why both sign Grams must be exact partitions

Normalize both Grams. After making all row negative counts even the number of columns with odd negative counts is even, by counting all negative entries. Negating these columns gives even counts on both sides and leaves the row Gram unchanged. Put $G=XX^\top$, $G'=X^\top X$, $B=G-aI$, $B'=G'-aI$. By (10), both have partition descriptions with sparse errors. Call touched indices dirty and the others clean. Denote the two sets of dirty indices by $S,S'$, of sizes $s,s'<.013 n$. By transposing if necessary, let $s\ge s'$.

Suppose $s>0$. Choose a dirty index $i$ of smallest positive number $k$ of errors in its row and a clean $j$ in the same part. Then
\[
 w=B(e_i-e_j)\ne0,\qquad |\operatorname{supp}w|=k,
 \qquad k s'\le k s\le2m<.013n,\qquad k<.0061 n.
\]
The last inequality follows from $k\le s$ and $n\ge350$. By (8) and $\|E\|_{\rm op}\le\sqrt{32m}$ the spectra of $G,G'$ lie in $[n/2,2n]$ since the partition term $Z(4I_7-J_7)Z^\top$ has spectrum in $[-3r_{\max},4r_{\max}]$ for class indicator matrix $Z$. Each squared column norm of $B$ is at most $n+8r_{\max}+40m\le2.5n$, since $(b+4u)^2-b^2\le40u^2$ for $|b|\le3$, integer $u$.

Write $y=X^\top w=B'X^\top(e_i-e_j)$. Then $y$ is constant on the clean indices of each dual part. Every entry is bounded by $\sqrt k\|w\|_2$ because $X$ is a sign matrix. Thus $\|y_{S'}\|_2^2\le.013n\|w\|_2^2$ and $\|y_{\rm clean}\|_2\ge.69\sqrt n\|w\|_2$. On clean indices each dual part still has at least $(.131-.013)n$ positions. On their constant subspace the clean principal block of $B'$ has least singular value at least $3(.131-.013)n$ because in orthonormal class coordinates it is $D^{1/2}(4I_7-J_7)D^{1/2}$ with $D$ the clean class sizes. The clean-by-dirty rectangle has norm at most $3\sqrt{ns'}$. Consequently
\[
 \begin{aligned}
 \|B'y\|_2 &\ge [3(.131-.013)\cdot.69-3\cdot.013] n^{3/2}\|w\|_2,\\
 \|B'y\|_2 &=\|X^\top Bw\|_2\le\sqrt{2n}\sqrt{2.5nk}\,\|w\|_2.
 \end{aligned}
\]
The lower coefficient exceeds $\sqrt{5\cdot.0061}$. This contradiction eliminates every dirty index, even if the compressed matrix on true twins were singular.

### 7.6 Why the partitions must be equal-sized

For a common row and column partition, constancy of rectangle sums and the coprime-size obstruction are [Tamura's Theorem 6 and Corollary 7](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1465-8.pdf#page=4). We allow the two partitions to differ and require only a determinant inequality to begin with.

Now $B$ and $B'$ have rank seven with images the two class-constant spaces, since $4I_7-J_7$ is invertible. The relation $BX=XB'$ and its transpose imply that each rectangular sign submatrix of $X$ has constant row sums and constant column sums. For row size $x$ and column size $y$, let its row sum be $b$. Then $y\mid xb$. If either size is odd, $b\ne0$ since one of the two kinds of sums is odd. For $x\ne y$ this forces
\[
 |b|\ge y/\gcd(x,y)\ge y/|x-y|.
\]
In orthonormal class coordinates the entry is $b\sqrt{x/y}$. The squared row norm is $a+3x\le1.465n$, by restricting $XX^\top$ to the class space.

Choose any odd size $x$ on either side. If exactly $j\ge3$ sizes on the opposite side differ from $x$, let $D$ be the sum of their squared differences from $x$. If $j<7$, $D\le7 V_p/(7-j)$ for that opposite partition, by centering at its mean and applying Cauchy to the sum of the $j$ differences. If $j=7$, $D=V_p+7(x-n/7)^2\le7\max(V_p,V_{p'})$. Cauchy on the reciprocals now gives a row norm squared at least
\[
 (.131n)^2 j^2/D\ \ge\ (36/7)(.131n)^2/(.045n)>1.465n.
\]
Thus every odd size has at least five matches opposite it. Odd sizes exist on both sides. There is only one possible odd size $x$, with at least five occurrences on each side. If any $y\ne x$ remains, it faces at least five odd $x$'s. On its own side the variance is at least $5(y-x)^2/6$ by minimizing the variance on these six entries. The squared row norm for $y$ is then at least $(25/6)(.131n)^2/(.045n)>1.465n$, again impossible. This proves Theorem B.

### 7.7 The exact maximum outside every block form

The estimates above also give the sharp answer when **all** clique partitions are excluded. This distinction matters because the second-best Grams in Theorem A are themselves clique partitions. Write $W_n$ for the maximum determinant of a relaxed Gram which is not any $P(p)$. Exceptional entries are allowed in defining $W_n$.

**Theorem B.1.** The following list is complete, up to simultaneous permutation. In the indicated partition change just one within-part pair from 3 to $-1$.

| Orders | Partition before the change | Part containing the pair |
|---|---|---|
| 7 | $(3,1,1,1,1)$ or $(3,2,1,1)$ | 3 |
| 11 | balanced five | 3 |
| 15 | balanced five | 3 |
| 19 through 67 | balanced six | a smallest part |
| 71 and above | balanced seven | a smallest part |

For $c'_n=n^2(1-W_n/U_n)$, the minimum over all orders $n\ge7$ in the progression is $45/13$, attained only at 15. For $n\ge63$ it is $3904271/912384$, at 63. We have
\[
 c'_n>50/11\quad(n\ge71),\qquad \lim c'_n=50/11 .
\]
In particular the asymptotic gap for non-block Grams is strictly larger than the relaxed runner-up gap $98/121$.

**Value and finite comparisons.** With $d_i,h$ as in §6, write $c_i=-4/(ad_i)+1/(h d_i^2)$. The inverse within the indicated part has diagonal $1/a+c_i$ and off-diagonal $c_i$. The determinant of the proposed Gram is therefore
\[
 W=B(p)\left(1-16/a^2-8(1+4/a)c_i\right). \tag{13}
\]
This follows from the rank-two determinant formula. It is positive in all cases below. Deleting one endpoint leaves a positive definite principal submatrix, so the resulting matrix is positive definite. The chosen part always has size at least three, and losing the edge prevents it being a clique partition.

For $n\ge71$ put $d=d_1$ for a smallest part, $Z=\prod d_i$ and $H=hZ$ on $p_7$. Then $n^2(1-W/U_n)=J/K$ where
\[
 J=n^2(16d^2H-32(a+4)dH+8a(a+4)Z),\quad K=a^2d^2H .
\]
On each progression from §6.1 these are polynomials of degree at most eleven. The forward differences at zero of $11J-50K$ are positive through order ten and vanish above. Those of $5K-J$ are positive through order eleven. Starting instead at the first term $\ge500$ gives the same positivity for $23K-5J$. The eleventh difference of $K$ is positive. Thus $50/11<J/K<5$, the limit is $50/11$, and $J/K<23/5$ for $n\ge500$. The computations, including all endpoint inequalities below, are in `nonblock_r2.py`.

For $11\le n<500$ the claimed $W$ satisfies
\[
 W>(1-5/n^2)U_n,\quad e=W/U_{n-1}-a>0,\quad
 W(1+8e/n^2)>U_n .
\]
Here both maxima are computed over balanced partitions of every length, sufficient by the terminating procedure of §6.1 applied to the appropriate total size. At determinant at least $W$ we have $|c|\le 3-e$ in §2. Hence an exceptional entry would give an improvement of at least $8e$ on $F\le n^2$, contradicting the last comparison.

At 7, $W=64\cdot4^6$ and $F\ge W/U_5=64/3$. An exception must be $-5$. Writing $t=|c|$, first $t<5$ and then $F\le24-4t$ force $t\le2/3$. If either profile has any entry other than $-1$, restriction to that coordinate costs at least $9/7$, so $F\le40-(5-2/3)^2<64/3$. Otherwise $A=B=c\ge1/7$ and $F=24-24c<64/3$. This excludes exceptions. The proof of Lemma 2 applies since $64/3>(4-4/7)^2$.

Now a maximizing non-block Gram at any of these finite orders must admit an improving clone. The result must be a partition by maximality over non-blocks. Generate every partition above $(1-5/n^2)U_n$, or at least $W$ at 7, as in §7.1. For each distinct one-vertex deletion the coefficients $\beta_i$ in (6) are strictly positive. Strict coordinatewise concavity implies that a maximizing extension has either at least two full parts and the rest empty, or one partial part selected at $1$ or $r_i-1$ with the others full or empty. Indeed if two coordinates are partial, moving one to an endpoint strictly improves and leaves the other partial. The same strict argument applies on the interior integer interval for a single partial coordinate.

For all 124 orders from 7 to 499 there are 2,553 high partitions and 4,078 distinct deletions counted by order. Interchanging equal-sized parts reduces the tests to 144,308 corners and 759,115 one-partial choices. The only extensions reaching $W$ have equality. They either fill all but one vertex of just one part, or select two singletons and nothing else. The latter is a three-vertex path, the same as removing an edge of a triangle. The verifier checks the entire set of resulting shapes against the table. The finite minima and the two values at 63 and 67, $3904271/912384$ and $6722542351/1517620000$, are checked by integer comparison.

**All larger orders.** Suppose $n\ge500$ and the non-block determinant is at least $W$. Since $5/n^2\le .01/n$, (10) holds. The proof of §7.2 also gives $V_p\le12/7+4\cdot5<22$ by using the actual loss of at most $5/n^2$ in its sum. Thus each size differs from $n/7$ by less than five. In (9), $4\gamma(1-5/500^2)>5$ forces $m\le3$. On at most six touched vertices the eigenvalue lower bound there improves to $.981/n$ and the bound on $\|M\|_{\rm op}$ to $.021$. In detail,
\[
 1-6(1.55)/500>.981,\qquad
 (500/497+6(1.55)/500)\sqrt{96}/500<.021 .
\]
Rerunning (9) with $\gamma'=16(.981)^2/1.021-8(1.55)$ gives $2\gamma'(1-5/500^2)>5$. Hence $m=1$. The Gram is a single change of four in either direction from a high partition.

To compare those changes, set $\mu=n/7$, $\bar d=a+4\mu$. The exact identity
\[
 h=1-\frac n{\bar d}
       +\frac{4a}{\bar d^2}\sum_i\frac{(r_i-\mu)^2}{d_i}
\]
follows by expanding $1/d_i$ around $1/\bar d$ to first order with remainder. Since $d_i/n\ge l=11/7-23/500$, $V_p<22$ and $4\cdot22/l<3n\bar d/(\bar d+3)$, we get $.36<h\le4/11$. In particular $2hd_i>a$. Thus $c_i<0$ increases with $d_i$ at fixed $h$ and
\[
 |c_i|n^2\le4/((497/500)l)-1/((4/11)l^2)<1.46 .
\]
Between parts the inverse entry is positive and at most $1/(.36l^2 n^2)<1.2/n^2$.

The scaled fractional loss **relative to the changed partition** on a cross-part pair is at least $16(1-2(1.55)/500)-8(1.2)>6$ by the rank-two formula. Increasing a within-part entry to 7 costs more than 16 in the same units since $c_i<0$ and $32/a<8$. Decreasing it to $-1$ costs more than $16-8(1+4/497)1.46>21/5$ by (13). If the base partition is unbalanced, its additional cost relative to $U_n$ is at least $5625/10528$ by Theorem A, giving in total at least
\[
 5625/10528+(1-5/500^2)21/5>23/5 .
\]
The only remaining possibility is a deletion within $p_7$, where $c_i$ is least at a smallest part. This proves Theorem B.1. $\square$

### 7.8 All bounded limiting deficits

**Theorem B.2.** Fix any residue of $n\bmod7$, with $n\equiv3\bmod4$. As $n$ tends to infinity, the set of possible finite limits of
\[
       n^2(1-\det G/U_n)
\]
for relaxed Grams is exactly the additive semigroup with zero generated by
\[
 \boxed{\quad 98/121,\qquad 50/11,\qquad 78/11,\qquad 302/11 .\quad}
\]
No generator can be omitted. This describes the relaxation. Theorem B prevents any finite **positive** limit for sign Grams at this scale.

**Proof.** If the scaled deficit is bounded by a fixed $C$, then for sufficiently large $n$ the hypothesis of (10) holds. Equations (8)–(10) and the loss sum of §7.2 give
\[
 \sum_i(r_i-n/7)^2\le12/7+4C,\qquad
 \gamma m(1-C/n^2)\le C.
\]
Write $n=7q+r$, $r_i=q+z_i$. Both the $z_i$ and the number and magnitudes of changed pairs are bounded. Up to permutation there are just finitely many ways to place these changes, since one need specify only the touched vertices, their parts and the changed entries. We may pass to a subsequence on which this data is fixed.

The excess variance over the balanced partition is $2b$ where $b=\sum_i z_i(z_i-1)/2\ge0$. Balance the sizes one unit at a time. In the formula of §7.2 the scaled cost per unit of decrease of $b$ tends to $98/121$, since $h\to4/11$, $f_i\to1/11$, $d_i/n\to11/7$. There are boundedly many moves, so the partition contributes $(98/121)b$ to the limit.

Put $E_{ij}=4e_{ij}$ for $i<j$. On the bounded set of touched vertices, $P^{-1}_{ii}=1/n+O(n^{-2})$ and $n^2P^{-1}_{ij}$ tends to $-63/44$ within a part and $49/44$ between parts. In the determinant expansion for $I+(P^{-1})_{SS} E_{SS}$, terms of degree at least three are $O(n^{-3})$. The trace term gives the linear contribution and the second elementary symmetric function gives $-16\sum e_{ij}^2/n^2+O(n^{-3})$. Thus one change by $4e$ contributes to the limiting loss
\[
 (176e^2+126e)/11\quad\text{within a part},\qquad
 (176e^2-98e)/11\quad\text{between parts}.
\]
For $e=\pm1$ the four contributions are $50/11,302/11,78/11,274/11$. For $|e|=s$ the contribution is $\binom{s+1}{2}$ copies of the unit change in the same direction and $\binom{s}{2}$ in the opposite direction. Also $274/11=78/11+22(98/121)$. This proves necessity for each subsequential limit.

To see that every $b\ge0$ occurs for every residue, first take $r\le3$. Choose three pairs of offsets $t_i+x_i,t_i-x_i$ and the singleton $r\bmod2$. With centers $(0,0,\lfloor r/2\rfloor)$ they sum to $r$ and give $b=\sum x_i^2$. If $b$ is not a sum of three squares, by the [Gauss–Legendre three-square theorem](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/threesquare-theorem-of-gauss-and-legendre/F5E4C8F7CD8BEC11CCB4F89488414648) it is $4^a(8u+7)$. Then $b-2$ is $2,5$ or $6\bmod8$, hence is a sum of three squares. Use centers $(-1,1,\lfloor r/2\rfloor)$, which contribute the extra two. For $r>3$ use the solution for $7-r$ and replace every $z_i$ by $1-z_i$.

Finally place any desired fixed number of the three needed kinds of unit change on disjoint pairs, which exist once the parts are large. The base minimum eigenvalue is at least $a-3\max r_i$ and the perturbation norm is bounded, so the resulting Grams are positive definite for large orders. This proves sufficiency. Multiplying the generators by $121/2$ gives $49,275,429,1661$. Direct bounded integer sums, checked in `spectrum`, show none is generated by the others. $\square$


### 7.9 A uniform bound for actual signs

**Theorem B.3.** For every $n\equiv3\bmod4$, $n\ge11$, a sign matrix either attains $U_n$ with both Grams of the equal seven-part form, or satisfies
\[
  \boxed{\quad(\det X)^2\le
   \left(1-\max\left\{\frac{6}{n^2},\frac1{100n}\right\}\right)U_n.\quad} \tag{14}
\]
The term $6/n^2$ is a uniform improvement at the lower end of the range. No assertion that 6 is sharp for signs is needed. The sharp relaxation constants are given by Theorems A and B.1. At order 7 the exact scaled deficit for signs is $7/4$, since $U_7/4^6=84$ and the six cyclic shifts of $(0,0,1,0,1,1)$ form a zero-one matrix of absolute determinant 9.

For $n\ge600$ Theorem B suffices. Here is a separate finite proof for all remaining orders, implemented in `uniform_r2.py`. Set $\rho=1-6/n^2$, $T=\lfloor \rho U_n\rfloor$. Direct evaluation gives
\[
   8\rho\big(\rho U_n/U_{n-1}-a\big)>6
\]
at every tested order. For $n\ge39$ only balanced lengths through eight need be tried for either maximum. At $j=n-1$ or $n$, if $s\ge9$ is balanced, the sum of the $f_i$ of all but the smallest two parts is at least $(s-2)(n-1)/(s(n+1)+4(n-1))>1/2$. This uses the mean as a lower bound for the mean of the largest $s-2$ parts and $a+4\lceil n/s\rceil\le n+1+4(n-1)/s$ for these integer sizes. Hence there is a strictly improving merge as in §6.1. The computation can start the reverse partition procedure at lengths at most eight, while still allowing longer partitions to appear.

The one-coordinate Schur complements at determinant above $T$ are greater than $a+\delta$ with $\delta=\rho U_n/U_{n-1}-a>0$. An exceptional entry would improve the determinant by a factor at least $1+8\delta/n^2$, impossible by the displayed test. Therefore all such Grams are binary. Every one reaches a high partition by strictly improving clones. Starting with the partitions, reverse this process on **whole graphs**. Delete a member of any true-twin class of size at least two in an already obtained graph, then try all high binary extensions of the smaller graph. Continue to closure. The number of graphs is finite. This argument also allows disconnection and arbitrary changes to class memberships.

To spell out the finite check, write a deletion as $H=aI+Z L Z^\top$, where $Z$ is the indicator matrix of its $m$ true-twin classes, $r$ the size vector and $L$ the score matrix on classes with diagonal 3. Put
\[
 C=aI+L\operatorname{diag}(r),\qquad h=\det C,\qquad R=h C^{-1} L.
\]
Use fraction-free elimination and multiply back to check $CR=hL$. An extension with $k_i$ selected neighbors in class $i$ has $b_i=4k_i-r_i$ as its sum of scores there. By the inverse identity in §5.1 its unnormalized determinant divided by $a^{n-2-m}$ is the integer
\[
  h\left(na-(n-1)-8\sum_i k_i\right)+b^\top Rb. \tag{15}
\]
All exponents in use are checked nonnegative. Replace each $k_i$ independently by $0$ or $r_i$ with its original mean. The expected increase of (15) is exactly
$16\sum_i R_{ii} k_i(r_i-k_i)$.
Each summand is nonnegative, verified on every deletion. The expected result is bounded above by $\lfloor U_n/a^{n-2-m}\rfloor$. If $H$ is already outside the partition family, every extension contains that same non-block principal submatrix, so one may replace $U_n$ by $W_n$. A nonpositive determinant at a rounded corner is also below the bound. Hence in recursing on the $k_i$ we may discard a partial choice if even this upper bound minus its accumulated increase is at most $\lfloor T/a^{n-2-m}\rfloor$.

The implementation orders counts only between equally sized classes whose transposition is an actual symmetry. On a hit it forms the selected and unselected subclasses, admits the new vertex and merges identical closed neighborhoods. The key is obtained by trying every vertex permutation of each connected component of this **quotient**, keeping its least sized and weighted description, then sorting the list of components. Determinants of new non-block graphs are checked again by the determinant of their quotient times $a^{n-m}$ with the new class count $m$.

For the 148 orders from 11 through 599 there are 4,130 high partitions. The search uses 8,460 distinct deletions counted by order. Of 2,277,777 completed count profiles, 18,483 give high extensions, including repetitions. The closure has 5,093 distinct graphs, 963 outside the partition family. At every tested order from 39 onwards every one of these non-block graphs differs from a clique partition by exactly one missing edge. None of the 963 non-block determinants is square.

The entire square list is as follows, with exponents indicating multiplicities of part sizes.

| Order | Square partitions in the interval | Disposition |
|---:|:---|:---|
| 15 | $(1,2,3^4)$ and $(3^5)$ | Both fail at 2 |
| 83 | $(8,12^3,13^3)$ | Fails at 2 |
| 91 | $(13^7)$ | Fails at 2 |
| 147 | $(21^7)$ | Fails at 3 |
| 183 | $(25^3,27^4)$ | Impossible class sums |
| 399 | $(57^7)$ | Fails at 11 |
| 511 | $(73^7)$ | Equal seven-part alternative |

The stated prime failures use the whole-form test in §4.4 on leading determinants obtained from the partition formula. The example at 183 illustrates why one needs both Grams. Its determinant is $180^{176}280^3 288^4(5/14)$, a square. All local tests pass at $2,3,5,7$, which suffice because no other prime divides twice the determinant. However, the column Gram is also in the interval and thus must have the same partition. By §7.6, a size-25 row class facing a size-27 column class needs a nonzero row sum divisible by 27. The corresponding contribution to the squared norm in orthonormal class coordinates is at least $25\cdot27=675>180+3\cdot25$. This contradiction proves (14). $\square$


### 7.10 The best uniform constant for signs

**Theorem B.4 (sharp uniform sign gap).** For $n\equiv3\bmod4$, $n\ge11$, either both parity-normalized Grams have seven equal parts and $(\det X)^2=U_n$, or
\[
  \boxed{\quad(\det X)^2\ \le\
  \left(1-\max\left\{\frac{363}{28n^2},\frac1{100n}\right\}\right)U_n .\quad} \tag{16}
\]
The coefficient $363/28$ cannot be increased on this range. With lower endpoint 15 the best coefficient is $675/52$. For $n\ge19$ one can use 13. With lower endpoint 7 the best coefficient is $7/4$.

The $n^{-2}$ coefficients are sharp where stated as **uniform** constants. As $n$ tends to infinity it is the $n^{-1}$ term that gives more. No sharpness is claimed for its coefficient. The shorter Theorem B.3 is included as a separate check using a different enumeration of extensions. The additional calculations for (16) are in `sharp_r2.py`.

**Proof for $n\ge350$.** It suffices to study Grams with determinant exceeding $\rho U_n$, where $\rho=1-13/n^2$. We give the refinements of §§7.2–7.5 explicitly.

**Partitions.** In the first row of the polynomial table in §6.1 replace $n^2-1$ by $n^2-13$ and start at $351,355,\ldots,375$. The 42 forward-difference checks all pass, so a high partition must end at $p_7$ under the improvement procedure. We claim every partition on its path has seven parts with
\[
   V_p<54,\quad |r_i-n/7|<7,\quad .122 n<r_i<.163 n .
\]
For the backwards induction suppose this holds at the current partition. The bound on a single deviation follows from $6V_p/7<49$. The sum of the magnitudes of any two negative deviations is less than nine by Cauchy, using $10V_p/7<81$ for the square of their sum.

We will use estimates valid also for a single deletion or transfer from this partition. Write $\mu=n/7,\ \bar d=a+4\mu,\ A=347/350,\ D=11/7-3/350$. The sizes lie in $[.12n,.166n]$, their squared deviations from $\mu$ sum to less than $54+2+4\cdot7<85$, and for $j$ their sum,
\[
 h=1-\frac{n}{\bar d}+\frac{a(n-j)}{\bar d^2}
       +\frac{4a}{\bar d^2}\sum_i\frac{(r_i-\mu)^2}{d_i}.
\]
Thus $.36<h<.37$, with $h\le4/11$ at full size. For the latter bound the last summand is at most $340/(D^2(A+.48)n^2)$, whereas $n/\bar d-7/11\ge3(7/11)^2/n$.

A reverse merge is too costly by §6.1, since
\[
 \rho\frac{16(.122n-1)(1/2-4/11-.163/(A+4\cdot.163))}
       {(1+4\cdot.163)(4/11)}>13 .
\]
For a reverse balancing we still have the gain bound $(1+y-x)/(2n^2)$ in §7.2. Indeed when $x+y\le2\mu$, use $d_xd_y\le(11n/7)^2$ and
$f_x+f_y\ge2/11-9/[nD(A+.48)]$, by the deviation bound and $f_x-f_\mu=a(x-\mu)/(d_x\bar d)$. Otherwise use $d_xd_y\le n^2(1+4\cdot.163)^2$ and $f_x+f_y\ge 1/11+.122/(1+4\cdot.122)$. Both give the stated gain on substitution at $n=350$. Summing back from the optimum gives $V_p\le12/7+4\cdot13<54$, as required.

**Up to twelve changes.** Set $K=3/2$. For the indicated neighborhoods of size $n$ or $n-1$ the entries of $P^{-1}-I/a$ are bounded by $K/n^2$ in absolute value. This follows as in §7.3 using $d_i/n\in[A+.48,1+.664]$ and the new $h$ bounds. For $1\le m=m(E)\le12$ put $b_i=\sum_j|E_{ij}|/4$. Then
\[
 \sum b_i^2\le 2m+\left(\sum_{i<j}|E_{ij}|/4\right)^2-m
          \le m(m+1).
\]
In fact any two distinct edges can meet at only one vertex.

Use $C=(P^{-1})_{SS}$ and $M=C^{1/2}E_{SS}C^{1/2}$ as in §7.3. We have $\operatorname{tr}M\le8Km/n^2$ and
\[
 \begin{split}
 \|M\|_{\rm op}&\le R_m:=(1/A+2mK/n)\sqrt{32m}/n ,\\
 \tfrac12\operatorname{tr}(M^2)
   &\ge\frac{m}{n^2}
   \left(16-\frac{16K(m+1)}{An}-\frac{32mK^2}{n^2}\right).
 \end{split}
\]
For the second inequality expand $C=I/a+F$. The mixed term $\operatorname{tr}(FE^2)/a$ has absolute value at most $16K\sum b_i^2/(an^2)$, and the term $\operatorname{tr}(FEFE)/2$ is bounded by $K^2(8m)^2/(2n^4)$.

By differentiation, $\log(1+t)\le t-t^2/2+t^3/3$ for $t>-1$. Consequently $\det(P+E)\le\det P\exp(-m\gamma_m/n^2)$ where
\[
  \gamma_m=\left(16-\frac{16K(m+1)}{An}-\frac{32mK^2}{n^2}\right)(1-2R_m/3)-8K .
\]
At $n=350$ all twelve $\gamma_m$ are positive and $\rho m\gamma_m>13$ for $4\le m\le12$. The verifier uses the upper bound $(1+\lfloor\sqrt{32m\cdot10^6}\rfloor)/1000$ for the radical. The bounds only improve at larger $n$. Thus in this neighborhood a high full matrix must have a high base partition and $m\le3$.

**Reversing the moves.** Every high relaxed matrix can be improved to a partition as before, since $\rho U_n/U_{n-1}>a$ by Lemma 1. Reverse the moves. Undoing an inward change increases $\sqrt m$ by at most one, so $m$ stays within the twelve-change estimate. In undoing a clone, §7.4 applies with $\|w\|_\infty\le(3/A+3K)/n<7.6/n$. Indeed the deletion retains $m\le3$ and its determinant cannot exceed that of its base partition, by the perturbation estimate. Therefore
\[
 Q_0-Q_*<13/n+8(7.6)^2\cdot3/n^2<17/n .
\]
Here $\beta_i>22/n^2$ in (6) by $16(4/1.664-1/(.36\cdot1.664^2))>22$. The expression $4/t-1/(.36 t^2)$ decreases throughout the interval for $d_i/n$. At corners $.081<f_i<.101$, giving cost at least $Q_*+.09$ at every corner other than one full part by the difference formula in §6.2. Rounding first gives $22\cdot.06L<17$ and hence $L\le12$, then $22(.12-12/350)L<17$ and hence $L\le9$. The nearest corner fills just one part, because $.09(1-9/(.12\cdot350))>17/350$. Restoring this vertex contributes at most nine changes. The new partition is within one transfer of the old one. The twelve-change estimate closes the induction.

**Excluding changes for signs.** Both normalized Grams thus have $m\le3$. Repeat §7.5, choosing the side with more dirty indices. Any nonzero error has magnitude four. Its graph of at most three edges has minimum positive degree $k=1$ or 2. In the first case $s'\le6$, in the second $s'\le3$. The spectral bounds are now $[.47n,2n]$ and the squared column norm bound is $2.7n$, using $.122n<r_i<.163n$ and $\|E\|_{\rm op}<10$. We have $\|y_{\rm clean}\|_2\ge .67\sqrt n\|w\|_2$ because $ks'\le6$. For either pair $(k,s')=(1,6),(2,3)$ one has
\[
 3(.122-s'/350)\cdot .67-3s'\sqrt k/350
      >\sqrt{2\cdot2.7k/350}.
\]
This is exactly the contradiction of §7.5, also valid for smaller $s'$. Hence both Grams are partitions.

For $351\le n\le1299$, with $n=7q+r$, write $r_i=q+z_i$. Try the sorted septuples of integers from $-6$ to 7 with $\sum z_i=r$ and $7\sum z_i^2-r^2<378$. There are respectively $317,331,342,344,344,342,331$ possibilities for the seven residues. Of the 79,934 evaluations, 28,782 exceed the cutoff. The square cases are equal partitions at $399,511,931,1099$ and $(81^4,85^3)$ at 579. The last must occur on both sides if at all, impossible by §7.6 since $81\cdot85>576+3\cdot81$ and $\gcd(81,85)=1$. For $n\ge1303$, Theorem B gives the asserted gap directly.


**The finite proof through 347.** Retain $\rho=1-13/n^2$ for all orders from 11 to 347. We first exclude all exceptional entries, even before requiring signs. In this range the following inequalities hold by direct substitution, evaluating $U_j$ on the balanced partition of each length. Set $w=2(n-2)/(3n)$ and $v=\rho U_n/U_{n-2}$. Then
\[
 \rho U_n>aU_{n-1},\qquad
 \rho U_n>3n\left(\frac{n(n-3)}{n-1}\right)^{n-1},\qquad
 16\rho>13,\qquad
 4\rho\left(\frac{v}{n-5-w}-(n-1-w)\right)>13 .
\]
By the trace and arithmetic-geometric mean inequality the largest eigenvalue of any high Gram is less than $3n$. Indeed the bound on the product using one eigenvalue and the mean of the others decreases above $n$. In §2.1 put $m=(A+B)/2<3$ by the deletion estimate. All $n-2$ entries of $x+y$ are $2\bmod4$, so
\[
  2m+2c=(x+y)^\top H^{-1}(x+y)\ge4(n-2)/(3n)=2w .
\]
An entry of 7 or more gives an inward gain greater than 16 in $F$. For an entry at most $-5$ we have
\[
   v<F\le(n-m)^2-(5+w-m)^2=(n-5-w)(n+5+w-2m).
\]
The inward gain is at least $8(3+w-m)>4(v/(n-5-w)-(n-1-w))$. In both cases $\rho$ times the gain exceeds 13. Since $F\le n^2$, even the first correction would exceed $U_n$. Thus the whole interval is binary.

We use the closure in §7.9 with an alternative exhaustive test of (15). For one deletion let $J(k)$ denote the integer in (15) and $g$ its cutoff, rounded down after dividing by $a^{n-2-m}$. Here $m$ again counts quotient vertices. For any high choice of counts $k$ at least one of its possible rounding corners $u$ satisfies
\[
       J(u)>g+16\sum_i R_{ii} k_i(r_i-k_i)
\]
by expectation. All terms on the right after $g$ are nonnegative, verified on every deletion. Start from **every** corner above $g$. Recursively change any subset of its coordinates to any strictly interior values, paying the displayed penalties from the initial surplus $J(u)-g$. Test the resulting integer $J(k)$ directly at every stage with positive remaining surplus. The corner need never be changed to its opposite endpoint, since any endpoint of $k$ was fixed by the rounding.

For clarity the implementation expands
\[
 J(k)=J(0)-8\sum_i (h+(Rr)_i)k_i+16\,k^\top Rk.
\]
It orders the corner flags within groups of equal sizes whose adjacent transpositions preserve the quotient. With a corner fixed it orders the final coordinates only within groups having the **same** corner flag. A simultaneous permutation always attains both conventions. Every newly seen graph is checked again by its quotient determinant. Each deletion is processed only on its first appearance at that order.

Across these 85 orders there are 12,076 partitions and 115,682 distinct one-vertex deletions processed. There are 34,169,586 corner tests and 319,263 high corners. The resulting 2,239,763 profile tests include 404,700 high extensions with repetitions. The closure has 68,994 graphs, **44** with square determinant. Five of those are already within the asserted ceilings at 11 and 15. Of the other 39, twenty-one fail at 2, four at 3 and four at 5. Seven more fail the class sums below, one fails an eigenspace condition and two fail the sign conditions of §5.

For each remaining square the checker constructs the exact list of leading determinants by applying the class formula to successive prefixes. It first tests the primes up through 103. Then it pairs each survivor with every locally passing option of the **same determinant** on the opposite side. When the two quotient score matrices $L,L'$ are nonsingular, the two class counts must agree by rank, and §7.6 again gives constant sums throughout each rectangle. For a row class of size $x$ let $v_j$ be the column sum on the rectangle facing a class of size $y_j$. Then
\[
 v_j\in\{-x,-x+2,\ldots,x\},\quad
 2x\mid y_j(v_j+x),\quad
 \sum_j y_jv_j^2=x(n-3+3x).
\]
The divisibility follows from the required integral row sum of parity $y_j$, the last identity by squaring the sum of those $x$ rows. The checker accumulates all reachable partial sums up to the target, for each class on each side.

The last finite spectral obstruction is the even-multiplicity condition of [Tamura, Theorem 8](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1465-8.pdf#page=5). At 79 the unique square option has partition $(1,13^6)$. After arranging both partitions alike the sign matrix commutes with the common Gram. Its eigenspace at $76+4\cdot13=128$ consists of the five contrasts on the six size-13 parts. Indeed a class-constant eigenvector at this eigenvalue must have total sum zero by any of those six equations, then value zero on the singleton. The eigenspace is defined over the rationals. A rational similarity of scale 128 in dimension five would make $128^5$ square by taking determinants. This excludes the option.

At 23 the two remaining cases have $k=703\,125\,000$. One fails the moment test and the other the pair test. There is also a short direct check. On either side the three singleton classes are isolated or form a path, and the other four classes have size five, are cliques and are isolated from the rest. The checker verifies these as the only shapes of rank seven for $G-20I$ at this root after the local tests. Write $A$ for the three-by-three singleton array, $Z$ for the three-by-four array of signs from singleton rows to the large classes, $Y$ for the four-by-three analogue on singleton columns, and $S$ for the four-by-four array of row sums in large rectangles. All these are defined because both quotients are nonsingular.

The off-diagonal entries of $AA^\top+5ZZ^\top$ must be $-1$ or 3. Since a dot product of four signs is even, $ZZ^\top=4I$. A path would force the central row of $A$ identical to both other rows but the outer rows to have product $-1$, impossible. Similarly for the transpose. Thus $AA^\top=A^\top A=4I-J$, $Y^\top Y=4I$ and $A^\top\mathbf1=\epsilon\mathbf1$ for $\epsilon=\pm1$. Complete $Z$ to four orthogonal rows by taking their coordinatewise product $w$. For corresponding rows $y,s$ of $Y,S$, regarded as columns, the quotient Gram gives
\[
     \|s\|^2=20,\quad Ay+Zs=-\mathbf1 .
\]
The first follows since the diagonal quotient entry is 35 and the singleton contribution is 15. Put $u=\sum y_i$. Then
\[
 (w^\top s)^2=80-\|\mathbf1+Ay\|^2=64+(u-\epsilon)^2 .
\]
For $u\in\{-3,-1,1,3\}$ this is square only at $u=\epsilon$. Yet then $\|Y\mathbf1\|^2=4$ instead of 12. This completes the second exclusion.

Finally the order-11 matrix in `witness` has Gram $P(2,2,2,5)$ by direct multiplication and normalized determinant 320. The order-15 witness is verified in §10.2. The exact scaled losses at these orders are respectively $363/28$ and $675/52$. Together with §7.9 at 7 this proves all sharpness claims in Theorem B.4. $\square$



### 7.11 An asymptotic gap for signs at the larger scale

**Theorem B.5.** Let $n\equiv3\bmod4$ tend to infinity through any sequence, and let $X_n$ be sign matrices excluding the equal seven-part equality case. Then
\[
  \boxed{\quad \liminf n\left(1-\frac{(\det X_n)^2}{U_n}\right)\ge \frac13.\quad} \tag{17}
\]
For comparison the limiting cost on this scale of splitting a singleton from one balanced part is only $2/11$. The result therefore has to address high examples with more than seven parts even as $n$ tends to infinity. We make no assertion that the constant is best possible.

**Proof.** Write $q=n/7$, which need not be integral. Consider the region
\[
             \mathcal L(G)=n\log(U_n/\det G)\le1/3 .
\]
It suffices to show that for all large orders the only possible sign Grams here are equal seven-part partitions. Indeed this implies the claimed lower bound since $n(1-\exp(-1/(3n)))\to1/3$. In this proof high refers to this region. The scalar identities and strict margins are checked in `limit_r2.py`.

**1. Approximation by seven large parts.** Give each vertex one of seven labels, or leave it aside. Predict the score 3 between two *different* vertices precisely if they have the same nonempty label. Predict $-1$ on other pairs. Write $u$ for the number set aside, $r_i$ for the seven sizes, $V=\sum_i(r_i-q)^2$, $m$ for the number of incorrect unordered pairs, $d_v$ for their degrees and
\[
                 b_2=\sum_{v\ {\rm labeled}}\min(2,d_v).
\]
Here $m$ counts pairs even in the nonbinary case. We will prove that high Grams have a description satisfying
\[
 \begin{split}
 u&\le1,\qquad V/n\le121/147+o(1),\\
 m/n&\le11/87+o(1),\qquad b_2/n\le11/75+o(1). \tag{18}
 \end{split}
\]
The Frobenius norm of the error will be $O(\sqrt n)$.

First suppose the Gram is binary, and consider **any sequence** of high binary examples admitting provisional descriptions with $u=O(1)$ and $V,m=O(n)$. Minimize $m$ over all assignments, with no size restriction. The minimizing assignment still has $u=O(1)$ and $V=O(n)$. Indeed the predictions before and after differ in only $O(n)$ pairs. The largest new labeled intersection with each old part of size $r$ must have size $r-O(1)$. Otherwise the sum of correctly retained ordered pairs there, at most $r$ times the largest intersection size, falls short of $r(r-1)$ by more than $O(n)$. The seven intersections have distinct new labels since merging two would change order $n^2$ pairs.

For this minimizer we claim the following three simultaneous lower estimates, understood as liminf inequalities for the differences:
\[
 \mathcal L(G)\ \ge\ \frac{49}{121}\frac Vn+
 \max\left(\frac{29}{11}\frac mn,\ \frac{25}{11}\frac{b_2}n,\ \frac2{11}u\right)-o(1). \tag{19}
\]
To prove them remove the $u$ vertices and the $J$ labeled vertices of largest error degree, for an arbitrary fixed positive integer $J$. Denote the remaining matrix by $H=P_0+E_0$, the predicted partition by $P_0$ and its error count by $m_0$. With constants independent of $J$ in the $O(1/J)$ term,
\[
 n\log(\det P_0/\det H)\ \ge\ \frac{50}{11}\frac{m_0}{n}-O(1/J)-o_J(1).
\]
Here $o_J(1)$ tends to zero for fixed $J$. In fact $C=P_0^{-1}=I/a+R$ with $|R_{ij}|\le(63/44+o_J(1))/n^2$ by §7.3. Put $M=C^{1/2}E_0C^{1/2}$. Its norm is $O(n^{-1/2})$, and
\[
 \operatorname{tr}M\le (8\cdot63/44+o_J(1))m_0/n^2,\quad
 \operatorname{tr}M^2=
 \frac{32m_0}{a^2}+\frac2a\operatorname{tr}(R E_0^2)+\operatorname{tr}(R E_0 R E_0).
\]
In absolute value the middle trace before its coefficient is at most $16\max|R_{ij}|\sum_{v\in H}d_v^2=O(1/J)$, since the maximum remaining degree is at most $2m/J$. The last trace is at most $(8m_0\max|R_{ij}|)^2$ in absolute value. The total log expansion error beyond the quadratic is $O(\|M\|\operatorname{tr} M^2)=o(1/n)$ by summing the scalar power series. These estimates give the claim.

We next compute the cost of the finitely many deleted vertices. For a profile toward $H$ let $p_i$ be the fraction of 3's in the remaining part $i$, and put $S=\sum p_i$. Its cost on $H$ differs by $o_J(1)$ from its cost on $P_0$, since $\|H^{-1}-P_0^{-1}\|=O(n^{-3/2})$ by subtracting inverses and $\|v\|^2\le9n$. At leading order a row filling a single part has cost $Q_*=69/44$ by (6). The excess cost is, uniformly,
\[
     C(p)+o_J(1),\qquad
     77 C(p)=14+22S+28S^2-64\sum p_i^2 . \tag{20}
\]
To see how these costs enter $\mathcal L$, extend $P_0$ to a reference seven-part partition by assigning each removed vertex to any one part. Its variance is $V+O_J(\sqrt n)$. The log formula in §7.12, or the transfer formula of §7.2, gives normalized loss $(49/121)V/n+o_J(1)$. Indeed in the log formula $c\to7/16$, $n/\bar d\to7/11$, and $\max |v_i|=O(n^{-1/2})$. The reference Schur determinant for $t=u+J$ added vertices is $n^t(1-tQ_*/n+o_J(1/n))$, since its off-diagonals are bounded. For the actual extension, the product of the $t$ Schur diagonals is an upper bound. Taking logarithms proves that the deleted profiles contribute at least the sum of their $C(p)$, up to $o_J(1)$, in addition to the variance term and the preceding error cost on $H$.

All profile inequalities below can be taken on limiting profiles, by compactness for fixed $J$. A labeled deleted vertex must have its own $p_i$ maximal and at least $1/2$, by optimality under reassignment to another part or to no part. Indeed the change from predicting all $-1$ to filling part $i$ saves $(2p_i-1)(n/7+o(n))$ errors toward the remaining rows, and only $O_J(1)$ other errors are affected. Write $p_i=1-\delta$, $h=S-p_i$. The error count toward $H$ divided by $n$ tends to $D=(\delta+h)/7$. By (20),
\[
 77 C(p)\ge50\delta-36\delta^2+(78-56\delta)h+28h^2
             -64\min(h^2,(1-\delta)h)\ge32(\delta+h).
\]
The coefficient of $h$ after combining the last terms has minimum $42-20\delta$ at $h=1-\delta$. For a vertex set aside, all $p_i\le1/2$ and $D=S/7$. Now
\[
 77 C(p)\ge\max(14+22S-36S^2,14-10S+28S^2)\ge\max(14,29S).
\]
For the last bound use the negative discriminant of $14-39S+28S^2$ and the overlapping intervals $S\le11/18$, $S\ge5/14$.

Thus every removed vertex costs at least $(29/11)D$ and each vertex set aside costs at least $2/11$. The errors inside the removed set contribute $O_J(1)$ pairs. An error inside $H$ contributes at most two to $b_2$, a crossing error at most one on the $H$ side, while the removed labeled rows together contribute at most $2J$. The error estimate for $H$ and these charges give (19), first letting $n$ tend to infinity on any subsequence and then $J$ tend to infinity. In particular (18) follows for each such sequence of minimizing assignments.

The provisional hypothesis is automatic. At the high level, all one-coordinate Schur complements exceed $a+1/3$ for large $n$, by Lemma 1 and $\exp(-1/(3n))=1-1/(3n)+O(1/n^2)$. Cloning takes a high binary matrix to a high partition, then §6.1 takes it to the balanced seven-part optimum since the other six balanced limits are strictly lower. Those limits in units of $n^7a^{n-7}$ are $(1+4/s)^{s-1}4/s$. An improving merge can be carried out by single transfers from the smaller part to the larger, with no decrease by the product slope. Thus we can return from the optimum by a path of high binary matrices changing only one row and its column per step. If a member first lacked a description with $u\le1$, $V\le n$, $m\le n$, reuse the preceding description. It has at most $2n$ errors. A sequence of such first failures at unbounded orders would contradict (19), which restores all three bounds with strict room on $V/n,m/n$ and gives $u\le1$ by integrality. This proves (18) for high binary matrices without any uniformity assumption about path lengths.

For high nonbinary matrices first correct all exceptions inward. The largest eigenvalue of any such high Gram is below $4n$ for large $n$. Otherwise the trace bound of Lemma 3 would give a limiting determinant ratio to $n^n$ at most $4e^{-3}$, below $(11/7)^6(4/7)e^{-3}$ at the optimum. Hence in the two-row notation $A,B<8/3$ and
\[
       c\ge 2(n-2)/(4n)-(A+B)/2>-9/4
\]
using $x+y$ as in Lemma 3. Also $c\le(A+B)/2$. For a pair requiring $j\ge1$ more inward steps, its next gain in $F$ exceeds $6+32(j-1)$. The log gain is at least the determinant gain divided by the new determinant, so the decrease of $\mathcal L$ is at least $(6+32(j-1))/n$. This covers the cost of one pair and two incidences in (19) when the step is undone. Moreover the sum of the squares of all original depths is $O(n)$, which ensures the asserted Frobenius estimate. This proves (18) in full.


**2. The two sign Grams have no errors.** Suppose $G=XX^\top$, normalize both sides and use $B=G-aI$, $B'=X^\top X-aI$ as in §7.5. Let $s,s'$ count the labeled vertices of positive error degree on the two sides. Transpose if needed so $s\ge s'$. On each side the difference between $B$ or $B'$ and the rank-seven matrix $Z(4I-J)Z^\top$ of the seven class indicators has norm $O(\sqrt n)$ by (18), including the at most one row set aside. In particular $\|X\|=O(\sqrt n)$.

Suppose $s>0$. We produce a nonzero $w=B(e_i-e_j)$ on the first side, with $i,j$ in the same part, having support size $k=O(\sqrt n)$ and
\[
                        2k(s'+u')\le .6n
\]
for large $n$. If every part has a clean member, take a dirty labeled index $i$ of smallest positive degree and a clean $j$ in that part. Then $k=d_i\le s+1$ and $ks\le2m$, as needed by (18). Otherwise an entire part of size $n/7+o(n)$ is dirty. At least $(2/7-11/75-o(1))n$ members of that part have degree one, using $b_2$. This number exceeds $m$ by (18). They cannot all have the same error row, since each would then give a distinct edge to a single common neighbor. Take two with different error rows. Now $k\le2$ and $4(s'+u')\le(44/75+o(1))n$.

For such a sparse $w$, $\|Bw\|=O(\sqrt{nk})\|w\|=o(n)\|w\|$, by the bounded entries of the rank-seven part. Hence $y=X^\top w$ satisfies
\[
 \|y\|^2=(n+o(n))\|w\|^2,\qquad
 \|B'y\|=\|X^\top Bw\|=o(n)\|y\| .
\]
The projection of $y$ on the dual class constants has norm $o(\|y\|)$, since the seven nonzero singular values of the dual rank-seven part are at least $3\min r'_i$. It follows that the sum of the $y$ coordinates on each dual part is $o(n)\|w\|$ by Cauchy. On its clean positions $y$ is constant because $y=B'X^\top(e_i-e_j)$. Thus the sum of **absolute values** on clean positions is at most that on dirty positions plus the absolute part sum.

To account for $k$ that might grow, a quantitative bound is useful. On the dirty positions, $\|y_{\rm dirty}\|^2\le k(s'+u')\|w\|^2$ since every entry is at most $\sqrt k\|w\|$ in magnitude. If $k$ stays bounded, the preceding absolute-value inequality gives
\[
 \|y\|^2\le\|y\|_\infty\|y\|_1
 \le (2k(s'+u')+o(n))\|w\|^2,
\]
a contradiction. If $k\to\infty$ on a subsequence, $s'+u'=o(n)$. On any part with $c$ clean positions, the squared norm there is the square of the clean sum divided by $c$. Here $c=n/7+o(n)$ and the dirty sum is $o(n)\|w\|$ by Cauchy. Thus the clean squared norm is $o(n)\|w\|^2$ in total, also impossible. The two cases exhaust subsequences.

This leaves $s=s'=0$. If one side still has a vertex $o$ set aside, choose one index $i_j$ in each of its seven parts. Then
\[
 B\left(e_o-\tfrac13\sum_{j=1}^7 e_{i_j}\right)=\tfrac{16}{3}e_o .
\]
The same argument for $k=1$ gives a contradiction since $X^\top$ of this right side is again constant on dual clean indices within each part. Hence both Grams are exactly seven-part partitions.

**3. Matching the two partitions.** Suppose now that an infinite sequence of such sign matrices has unequal part sizes. Write $x_i,y_j$ for the two sets of seven sizes, $w_{ij}$ for the mean sign in rectangle $(i,j)$, and $R_i,C_j$ for the total row and column sums of individual rows and columns in those classes. By §7.6, $y_jw_{ij},x_iw_{ij}$ are the constant row and column sums in that rectangle. In particular they are integers of the respective parities. The identity $BX=XB'$ gives
\[
                  (x_i-y_j)w_{ij}=(C_j-R_i)/4 . \tag{21}
\]
All fourteen sums therefore have the same residue modulo four. Introduce
\[
 z_i=(x_i-q)/\sqrt q,\qquad t_j=(y_j-q)/\sqrt q,\qquad
 M_{ij}=\sqrt{x_i y_j/q}\,w_{ij}.
\]
The two variances $V$ agree by equality of the traces of $B^2,(B')^2$, which are $n^2+8\sum x_i^2$ and $n^2+8\sum y_j^2$. The vectors $z,t$ are bounded by (18), and $M$ by the quotient Gram equation. Pass to limits on a subsequence, using the same letters for the limits when considering that subsequence. In particular
\[
 \|z\|^2=\|t\|^2\le121/21,\qquad MM^\top=M^\top M=11I-J .
\]
Indeed before passage to the limit the normalized quotient row Gram is $\big(\operatorname{diag}(a+4x_i)-(\sqrt{x_i x_j})_{ij}\big)/q$. In the limit $M\mathbf1=M^\top\mathbf1=\sigma\mathbf1$ with $\sigma=\pm2$ by the simple eigenvalue 4. We can replace $X$ by $-X$ so that $\sigma=2$.

All differences in (21) are bounded and can be fixed on a subsequence. The unweighted means of the $R_i$ and $C_j$ agree for large $n$, since their weighted totals agree, and after subtracting one common reference sum the weights differ from $q$ by $O(\sqrt q)$ while all centered entries are bounded. Hence $\sum R_i-\sum C_j=O(q^{-1/2})$, an integer. Call the common mean $b$ and put $\alpha_i=(R_i-b)/4,\ \beta_j=(C_j-b)/4$. These two vectors are constant on the chosen subsequence. Passing to the limit in (21) and summing gives
\[
         7\alpha=Mt-2z,\qquad 7\beta=M^\top z-2t .
\]
Both squared norms are equal, and at most $(\sqrt{11}+2)^2(121/21)/49<10/3$. Differences within either vector are integral. The width is at most two because a pair differing by three would contribute at least $9/2$ to the squared norm. If the width is two and the high and low multiplicities are $u,v$, the squared norm is $u+v-(u-v)^2/7$, leaving only $(1,1),(2,1),(1,2)$. These give squared norms $2,20/7,20/7$ respectively, larger than every width-one norm. Equality of means, residues and squared norms now forces identical lists of sums on the two sides. Indeed the mean modulo four relative to the common residue determines the high multiplicity for width one and distinguishes the two reflected cases for width two.

Since there is an odd $x_i$, some $y_j$ opposite the same sum equals $x_i$. This follows from (21), since the column sum of that rectangle is odd. The spectra force the **whole** size lists to agree. To see this, set $Q(T)=\prod_i(T-4x_i)$. The characteristic polynomial of $B$ on the class constants is $(T Q'(T)-3Q(T))/4$ by the rank-one determinant formula. Hence the two size polynomials differ by a multiple of $T^3$. Their common positive root forces this multiple to vanish. Relabel to align the partitions. By (21), equal sizes on either side now always have equal sums.

We use three further exact facts.
* Sizes on adjacent sum levels have opposite parity, since subtracting the two rectangle sums in (21) gives a difference of one in absolute value. A level containing an odd size has just one size since a rectangle having an odd dimension cannot have mean zero. Each size belongs to only one level.
* A size $x$ of even multiplicity $r$ forces $a+4x$ to be an integer square. Indeed $X$ commutes with the common Gram. Its rational eigenspace at $a+4x$ consists exactly of the contrasts among the $r$ classes of that size. The within-class differences have eigenvalue $a$, and in the remaining class-constant equation any coordinate of size $x$ forces the total sum to vanish, hence every other size coordinate vanishes. The restriction of $X$ is a rational similarity of scale $a+4x$ on a space of odd dimension $r-1$. Taking determinants gives the claim. In particular **two distinct sizes of even multiplicity are impossible** for large $n$. The square roots would be distinct even integers asymptotic to $\sqrt{11q}$, giving a size difference at least $(\sqrt{11}-o(1))\sqrt q$. Two copies of each already force $V/q\ge11-o(1)>121/21$.
* From $G\mathbf1=X(X^\top\mathbf1)$ and (21) we have
\[
 4x_i-3=R_i^2+4\sum_{j:\,R_j\ne R_i}
                  \frac{x_j(\alpha_j-\alpha_i)^2}{x_i-x_j},\qquad
 4n-21=7b^2-12\|\alpha\|^2 .
\]
The second equality follows by pairing the terms after summation. Constant sums immediately give equal sizes, the excluded case. For any one sum level, the first equation has at most one size in each interval between consecutive sizes on the other levels, including the two unbounded intervals, since its right side is decreasing there.


**4. Two levels.** The odd size $x$ occurs on one level, with odd multiplicity $r$. Write $C$ for the other sum. Every size $y$ at that other level satisfies
\[
             (4y-3-C^2)(y-x)=4rx .
\]
If there are two such sizes they are $x+A,x-B$ with $A,B>0,\ AB=rx$. Let their multiplicities be $u,v$ respectively. By the pairwise-difference formula for variance,
\[
 \begin{split}
 7V &=ru A^2+rv B^2+uv(A+B)^2\\
    &\ge (2\sqrt{uv(r+u)(r+v)}+2uv)r x .
 \end{split}
\]
Since $7V/q\le121/3+o(1)$ and $x/q\to1$, this leaves only $r=1$, $\{u,v\}=\{1,5\}$ or $\{2,4\}$ by testing $r=1,3,5$ and $u+v=7-r$. The latter pair would give two even multiplicities. In the first case arrange $u=1,v=5$, allowing both $A,B$ to be negative if necessary. The two equations for the sizes give
\[
 C^2=4AB+4A-4B-3,\qquad
 \epsilon C=B-3A+1 ,
\]
where the singleton sum is $C+4\epsilon$, $\epsilon=\pm1$. Both $|A|,|B|$ have order $\sqrt q$, since their product is $x$ and their squares are $O(q)$. The limiting ratio $B/A$ on any convergent subsequence solves $(B/A-3)^2=4B/A$ in the limit. The limit 9 violates the variance bound since $7V/x=6A/B+10B/A+10$. For the limit 1, set $e=B-A=o(A)$. The exact equation becomes
\[
                       e(e-8A+6)=4A-4 .
\]
Thus $e\to-1/2$, impossible for integers.

This leaves a single size on each level. Relabel so that the first multiplicity $r$ is **even**. Denote the two sizes by $x,y$, multiplicities $r,s=7-r$ and sums $R,R+4\epsilon$. They have $\Delta=x-y\ne0$, and $k=x/\Delta$ is an integer by (21) on a cross rectangle. Here $k$ may be negative. The row equations give
\[
 R^2=4k\Delta-4s(k-1)-3,\qquad
 (R+4\epsilon)^2=4(k-1)\Delta+4rk-3 .
\]
Therefore $2\epsilon R=7k-s-4-\Delta$. Also $n=(7k-s)\Delta$. Substitution gives
\[
       D^2-(a+4x)=4rk,\qquad D=\epsilon R+\Delta+4 .
\]
We have $|k|\to\infty$ since $\Delta=O(\sqrt q)$ and $x/q\to1$. Pass to a limit of the bounded positive $\Delta/k$. Dividing the first equation for $R^2$ by $k^2$ gives $(7-\Delta/k)^2=16\Delta/k+o(1)$. Hence the limit is $15\pm4\sqrt{11}$ and $D/k\to11\pm2\sqrt{11}$. Give the integer square root $d$ of $a+4x$ the sign of $D$. Then
\[
                  D-d=\frac{4rk}{D+d}\ \longrightarrow\
                  \frac{2r}{11\pm2\sqrt{11}},
\]
an irrational limit of integers, impossible. Here $r$ can be held fixed on a subsequence.

**5. Three levels.** First suppose the multiplicities are $1,5,1$. Parity forces the middle level to have one odd size $x$. Write the extreme sizes $x-A,x-B$ with $A,B$ odd, nonzero divisors of $x$ by (21). The middle sum is the mean $b$. Since $\|\alpha\|^2=2$, the summed equation gives $4n=7b^2-3$. The middle equation now reduces to
\[
                    A+B+8=7(x/A+x/B).
\]
If $AB<0$, then $(A+B)(7x/(AB)-1)=8$ forces $A+B<0$ and $x/A+x/B>0$. The latter is even, a contradiction. If $AB>0$, then $|A+B|\to\infty$, since the nonzero sum of the two same-sign reciprocals times $x$ could not stay bounded with $A,B$ bounded. It follows that $AB/x\to7$. But $7V=5(A^2+B^2)+(A-B)^2\ge10AB$, again impossible.

Finally let the extreme multiplicities be 2 and 1 in either order. The extremes have odd sizes and the four middle sizes are even, by parity. We show that all middle sizes lie between the two extremes, so they coincide by the monotonicity above. This will give two sizes of even multiplicity, the last contradiction.

For this step return to the limits, with the two partitions aligned. The identities of part 3 imply $M\beta=z-2\alpha$. Consequently for $d_0=\sqrt{11}-2$,
\[
       \|z+d_0\alpha\|^2=
       \tfrac{\sqrt{11}}2\left(\|z\|^2-d_0^2\|\alpha\|^2\right).
\]
For an adjacent pair of levels $i,j$ the absolute error in approximating $z_i-z_j$ by $-d_0(\alpha_i-\alpha_j)$ is thus at most
\[
           \sqrt{\sqrt{11}(121/21-d_0^2\cdot20/7)}
             < d_0+1/3 .
\]
For example, $3.3166<\sqrt{11}<3.3167$ suffices. Distinct levels cannot coincide in the limit since $(z_i-z_j)M_{ij}=\alpha_j-\alpha_i$. The two extreme levels must be in the predicted order since $2d_0>d_0+1/3$. Thus a middle size outside the extreme interval would have a nonzero limiting distance less than $1/3$ from the nearer extreme, after taking a subsequence.

But for a middle index $i$, the size equation after division by $4\sqrt q$ and removal of the common leading term gives
\[
                  z_i-4\alpha_i=\sum_{j\ {\rm extreme}}\frac1{z_i-z_j}.
\]
Here $b/\sqrt q\to2$, $b^2=4q+O(1)$ by the summed equation, and $|\alpha_i|=1/7$. The left side has magnitude at most $\sqrt{121/21}+4/7<3$. On the right all terms would have the same sign and one would have magnitude greater than three. This proves the required ordering. The last contradiction completes the proof of (17). $\square$

### 7.12 A stronger explicit gap at every order

**Theorem B.6.** Throughout the progression $n\equiv3\bmod4$, $n\ge7$, every sign matrix outside the equal seven-part equality case satisfies
\[
  \boxed{\quad(\det X)^2\ \le\ \left(1-\frac1{20n}\right)U_n.\quad} \tag{23}
\]
This replaces $1/100$ by $1/20$ in (7), (14) and (16). In particular from order 19 we can use the larger of $13/n^2$ and $1/(20n)$. This explicit result uses just the finite proof of §7.10 through 259 and the estimates below. The separate large-order arguments above give cross-checks and the stronger asymptotic coefficient $1/3$.

**Proof.** The claim through 259 follows from Theorem B.4 and the order-7 calculation. Write $N=260$, $A=1-3/N$, $\rho=1-1/(20n)$, $\rho_0=1-1/(20N)$ and assume $n\ge N$. In this section high means $\det G>\rho U_n$. All the numerical inequalities are checked in `bridge_r2.py`. Its square-root upper bounds use $(1+\lfloor10^6\sqrt t\rfloor)/10^6$ for a nonnegative rational $t$, computed by an integer square root.

**Partition variance.** A high partition has seven parts with
\[
   V_p<.18 n,\qquad \alpha n<r_i<\beta n,\qquad
   \alpha=.118,\quad\beta=.168,\quad |r_i-n/7|<.025n.
\]
To see this, compare $p_7$ with the other balanced lengths by the 42 forward-difference tests for $(20n-1)V-20nM_s$ of degree at most eight, on the progressions from $263,267,\ldots,287$. The differences through degree eight are nonnegative with positive constant term. Work backwards from $p_7$. The variance bound implies the size bounds by Cauchy. A deletion or one transfer stays in the wider interval $[.114n,.172n]$ with total squared deviations from $n/7$ below $.29n$, since these increase by at most $4\cdot.025n+2$. In that neighborhood $.358<h\le4/11$, using §7.10's identity with $\bar d=a+4n/7$ and
\[
  \frac{1+4\cdot.29/(A+4\cdot.114)}{(A+4/7)^2}<3(7/11)^2 .
\]
An incoming merge is impossible by §6.1 since
\[
  \rho_0 \frac{16(\alpha-1/N)(1/2-4/11-\beta/(A+4\beta))}
                   {(1+4\beta)4/11}>1/20 .
\]

For transfers use the exact cost compared with the real balanced value $B_*=a^{n-7}\bar d^7(1-n/\bar d)$. Put $v_i=4(r_i-n/7)/\bar d$ and $c=a/[4(\bar d-n)]$. Then
\[
 \log\frac{B_*}{B(p)}
   =\sum_i(v_i-\log(1+v_i))
       -\log\left(1+c\sum_i\frac{v_i^2}{1+v_i}\right).
\]
Here $7/16\le c<.442$ and $|v_i|<.075$, even one transfer beyond the claimed bounds. Thus $n^2$ times the left side is at least $.305 V_p$. Indeed the logarithm inequality of §7.10 bounds it below by
\[
   n^2\sum_i v_i^2\left(\tfrac12-v_i/3-.442/(1+v_i)\right),
\]
and the parenthesis is concave, so checking both endpoints suffices. For the integer balanced partition $|v_i|<.01$ and $c\sum v_i^2/(1+v_i)<.0001$. Using $v-\log(1+v)\le v^2/(2\cdot.99)$ in this interval and $\log(1+u)\ge u/(1+u)$ for $u\ge0$ gives
\[
 n^2\log(B_*/U_n)\le
 \frac{16(12/7)}{(A+4/7)^2}
 \left(\frac1{2\cdot.99}-\frac{7/16}{1.01\cdot1.0001}\right)<1 .
\]
Therefore highness gives $.305 V_p/n<1/N+1/(20\rho_0)<.305\cdot.18$, closing the induction.

**Perturbed partitions.** In the wider neighborhood the inverse-entry estimate holds with $K=3/2$ and $\beta_i>22/n^2$ in (6), by the checks of §7.10 with the new endpoints. Use its trace-square argument with $s=m/n$. A valid coefficient in $\det(P+E)\le\det P\,\exp(-m\gamma(s)/n^2)$ is
\[
 \gamma(s)=
 \left(16-\frac{16K(s+1/N)}{A}-\frac{32K^2s}{N}\right)
 \left(1-\tfrac23(1/A+2sK)\sqrt{32s/N}\right)-8K .
\]
Both factors before subtraction are positive decreasing through $s=.06$. The coefficient there is positive. For every successive pair $l,r$ of $.020,.025,.035,.050,.060$, one has $\rho_0 l\gamma(r)>1/20$. Thus any high full matrix represented with $m\le.06n$ has a high base and $m<.02n$.

The reverse steps of §7.10 preserve this description. The initial Schur complements exceed $a$ by Lemma 1. On undoing an inward change use $(\sqrt{.02}+1/\sqrt N)^2<.06$. For a reverse clone we have
\[
 Q_0-Q_*<.05+8(7.6)^2\cdot.02/N<.086 .
\]
Every corner other than one full part costs at least $Q_*+.1$ by the difference identity in §6.2 with $f_i\in[.114/(1+4\cdot.114),.172/(A+4\cdot.172)]$. Rounding gives the chord penalty at least $11\cdot.114 L/n$, with $L$ the number of discrepancies from the nearest corner. If the nearest corner is wrong, its probability is at least $1-L/(.114n)$. The penalty plus the contribution from that corner would be at least $.1$, since $11(.114)^2>.1$. Thus it fills one part. Initially $L<.069n$. The inverse formula of §7.4 now gives $\|w\|_\infty<4.1/n$, so $Q_0-Q_*<.061$ and $L<.049n$. Finally
\[
               22(L/n)(.114-L/n)<.061
\]
forces $L<.04n$ by monotonicity on this interval. The total stays within $.06n$, as required.

**No errors for signs.** Use the notation of §7.5. We have $\|E\|,\|E'\|<.05n$ by the Frobenius bound. For $s>0$ dirty indices, the smallest positive error degree $k$ satisfies $ks'\le ks<.04n$, and $k/n\le.01$ by $k(k+1)<.04n$ for $k\ge3$ and $n\ge260$ otherwise. On vectors supported on $k$ positions the $-J$ term costs at most $k$ times the squared norm. Hence
\[
 \|y\|^2>.928n\|w\|^2,\quad
 \|y_{\rm dirty}\|\le .2\sqrt n\|w\|,\quad
 \|y_{\rm clean}\|>.94\sqrt n\|w\|.
\]
Also $\|X\|^2<1.73n$ and each squared column norm of $B$ is at most $n+8\beta n+40\cdot.02n<3.15n$.

Let $\Pi$ project onto the dual class constants. The dirty fraction of each part is at most $u=.34$ for $k=1$ and $.17$ for $k\ge2$, by $s'/n<.04/k$. Since $y$ is constant on the clean positions in each part, its clean restriction, extended by zeros, retains at least a fraction $1-u$ of its squared norm under $\Pi$. The dirty restriction retains at most $u$ by Cauchy. Thus $\|\Pi y\|\ge\sqrt{1-u}\|y_{\rm clean}\|-\sqrt u\|y_{\rm dirty}\|$. On the constant subspace the unperturbed $B'$ has least singular value at least $3\alpha n$, while $E'y=E'y_{\rm dirty}$. As in §7.5 this contradicts $\|B'y\|=\|X^\top Bw\|$, since
\[
 3\alpha(.94\sqrt{1-u}-.2\sqrt u)-.05\cdot.2
        >\sqrt{1.73\cdot3.15\,k/n}.
\]
Use $k/n\le1/N$ in the first case and $.01$ in the second.

**A quantitative row-sum test.** Both Grams are now exact partitions. Use the sizes $x_i,y_j$ and sums $R_i,C_j$ of (21). The two variances $V_p$ agree by equality of the traces of $B^2,(B')^2$, which are $n^2+8\sum x_i^2$ and $n^2+8\sum y_j^2$. Put $e=\mathbf1/\sqrt n$, $b=e^\top Xe$, $z=Xe-be$ and $t=X^\top e-be$. Then
\[
 \|z\|=\|t\|=:w,\qquad b^2+w^2=4(n/7+V_p/n)-3<4n/7.
\]
For $\Pi_0=I-ee^\top$ we have $\Pi_0Ge=bz+\Pi_0Xt$ and
\[
 \|\Pi_0Xt\|^2\ge(a+4\alpha n-w^2)w^2 .
\]
Indeed $t$ is class-constant on the column side and perpendicular to $e$, and $e^\top Xt=w^2$. On the other hand $G\mathbf1$ has entries $4x_i-3$, so $\|\Pi_0Ge\|^2$ is sixteen times the variance of $x_i$ with weights $x_i/n$. Centering at $n/7$ gives the upper bound $16\beta V_p$. Therefore
\[
 4\sqrt{\beta V_p}\ \ge\
 (\sqrt{a+4\alpha n-w^2}-|b|)w
 \ \ge\ (\sqrt{A+4\alpha}-\sqrt{4/7})\sqrt n\,w
 > .45\sqrt n\, w
\]
when $w>0$. The second inequality follows by rationalizing the difference of the two square roots, using $b^2+w^2<4n/7$. If $w=0$, all sizes on both sides are equal.

For $w>0$ the variance of $R_i/4$ with the same weights, and likewise of $C_j/4$ with weights $y_j/n$, is $w^2/16<\beta\cdot.18/.45^2<.15$. All differences are integral by (21). Two values differing by at least two already contribute at least $2\alpha$ to the variance, by minimizing their contributions over the center. For two consecutive levels, having at least two classes at each costs at least $2\alpha(1-2\alpha)>.15$. Thus there is just one outlier on each side. The two weighted means are equal, and each differs from its majority level in units of four by less than $\beta<1/2$. Consequently the majority levels agree, the directions of the two differences agree and the outlier sizes agree.

The end of §7.11 now applies with the singleton **level** of size $y$ and multiplicity one. If the six other classes had two distinct sizes, its variance argument gives $7V_p\ge(2\sqrt5+20)y>24\alpha n>7\cdot.18 n$. Thus both sides have six parts of size $x$ and one of size $y$. For completeness the following last obstruction works for every even multiplicity $r=2,4,6$ of the first size, with $s=7-r$, provided the two sums differ by four.

Use $\Delta,k,D,d$ from §7.11, with $d$ the signed square root. We have $|k|\ge2$. The cases 0 and 1 give an empty part, while $k=-1$ makes $y=2x$ and $n$ even. Since $\Delta/k>0$, $D/k=(7+(4-s)/k+\Delta/k)/2\ge11/4$. Thus $z=D-d=4rk/(D+d)$ is a positive integer less than nine. Substitute
\[
  z\Delta=(4r-7z)k+(z+s-4)z
\]
into
\[
 (7k-s-4-\Delta)^2=16k\Delta-16sk+16s-12 .
\]
For each of the 24 choices of $r,z$, multiply by $z^2$ and test the resulting quadratic in $k$ by its discriminant and exact divisions. None gives integral $k,\Delta$. This finishes the proof of (23). $\square$



## 8. Arithmetic coverage and a quantitative exceptional set

**Theorem C.** For $n\equiv3\pmod4$, $n\ge7$, the inequality
\[
 g(n)^2\le (1-1/(100n)) U_n \tag{11}
\]
holds unless $n\ge63$ is of the form
\[
 n=7q=112t^2+28t+7,\qquad t\in\mathbb Z,
\]
and the local tests below all pass. Among orders at most $X$, at most $O(\sqrt X/\log X)$ remain undecided by these necessary conditions. In particular (11) holds on a set of relative density one in the progression, **and** on a set of relative density one within the sparse square family. Passing the tests does not establish a sign realization.

Theorem B.6 replaces $1/100$ in (11) by $1/20$. From order 11 one can also use the sharp uniform coefficient of (16), and Theorem B.5 gives the asymptotic improvement (17) on the same family. At 7 the explicit computation in §7.9 settles the gap. The arithmetic tests leave infinitely many orders, even after fixing any residue class containing a passing parameter, as shown in §8.7.

Even the weaker (14) survives integer rounding. Let $F=\sqrt{U_n}/2^{n-1}$. On every order $n\ge11$ covered by the exclusion, the new normalized upper root drops by at least $3 F/n^2$, since $1-\sqrt{1-x}\ge x/2$. The singleton partition $(1^n)$ gives $F\ge((n+1)/4)^{(n-1)/2}\ge3^{(n-1)/2}$. Consequently $3 F/n^2\ge729/121>6$, using the initial order 11 and $9n^2>(n+4)^2$ for the step of four. Thus even the integer endpoint drops by at least six units.

The square restriction is credited to Cohn. The local form obstruction is associated with Tamura. Both are discussed in [Tamura's account, pp. 65–67](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1465-8.pdf) and [Orrick's overview](https://willorrick.wordpress.com/2012/10/23/binary-matrices-determinant-bounds-and-gram-matrices/). The following proofs avoid conflating the smooth Ehlich estimate with the value at the discrete balanced partition.

### 8.1 Exact squareness in all seven residues

At $n=7q$, $U_n=(n-3)^{n-7}(11q-3)^6(4q-3)$ for $n\ge63$. Thus $4q-3$ must be a square. Since $q\equiv1\pmod4$, its root is $\pm1\bmod8$, giving $q=16t^2+4t+1$ for signed integer $t$, and conversely.

For completeness the next argument proves nonsquareness for every $r=1,\ldots,6$, even without using Theorem B. Set $n=7q+r$, $q=4i+((r+1)\bmod4)$, $A=(11q+r-3)/4$, $B=A+1$, $C=A(4q+1)-(7-r)q$. Direct expansion gives
\[
 U_n/(n-3)^{n-7}=4^6 A^{6-r} B^{r-1} C .
\]
Thus $L C$ must be square with $L=A$ for odd $r$, $B$ for even $r$. Write $L=11i+u$, $C=176i^2+vi+w$.

| $r$ | $u$ | $v$ | $w$ | $R=176u^2-11uv+121w$ |
|---:|---:|---:|---:|---:|
|1|5|155|33|−132|
|2|9|251|89|176|
|3|0|−5|0|0|
|4|4|91|12|264|
|5|6|187|50|44|
|6|10|283|114|264|

For $r=3$ we obtain $11i^2(176i-5)$, with odd 11-valuation. Otherwise a common squarefree part $g$ of $L,C$ divides $R$ by substituting $11i\equiv-u\pmod L$ in $121C$. Test $L=gx^2,C=gy^2$ modulo each of $3,5,8,9,11,61$. In 29 cases there is a modulus for which no $i$ works. The three remaining cases $(r,g)=(4,1),(4,3),(6,6)$ satisfy $11 C=16 L^2-37L+24$. Hence
\[
 X^2-11g Y^2=-167,\qquad X=32L-37,\quad Y=8y.
\]
Here $X,Y>0$ (take $y>0$). For $D=11g$ use the norm-one unit $U+V\sqrt D$ given respectively by $(10,3),(23,4),(65,8)$. Replacing $(X,Y)$ by $(UX-DVY,UY-VX)$ keeps $Y$ positive. It strictly decreases $X$ and keeps it nonnegative when $X^2\ge167(U^2-1)$, by the norm equation. Thus all positive solutions arise from the seeds with $0\le X^2\le167(U^2-1)$ by repeated forward multiplication. The six seeds, grouped by unit, are $(3,4),(102,31)$, then $(19,4),(91,16)$, then $(47,6),(113,14)$. Use $m=\operatorname{lcm}(1056,32g)$, so that each test below is invariant under lifting a residue pair. The forward map is invertible modulo $m$ because it has determinant one. Starting at each seed, iterate $(X,Y)\mapsto(UX+DVY,VX+UY)$ modulo $m$ until the initial pair returns. The respective periods are 176, 176, 264, 264, 264, 264. No state in these cycles satisfies all three requirements
\[
 Y\equiv0\pmod8,\qquad X+37\equiv0\pmod{32g},\qquad X+37\equiv32u\pmod{11}.
\]
There is also a direct exclusion for $g=6$. Both seeds have $Y\in\{6,14\}$, and $Y'=8X+65Y\equiv Y\pmod8$. Thus every iterate has $Y\equiv6\pmod8$, so $8\nmid Y$. The routine `square_criterion` reproduces the local and orbit tests. This proves the equivalence for the exact balanced determinant.

### 8.2 Rational-form tests on the square family

Suppose equality occurs. By Theorem B the two normalized partitions are equal after permutations. Arrange $XX^\top=X^\top X=G$. Then $X$ commutes with $G$. On the differences within the seven classes the eigenvalue is $a=7q-3$, on the block-constant vectors perpendicular to $\mathbf1$ it is $d=11q-3$, and on $\mathbf1$ it is $4q-3$. These eigenvalues are distinct. The corresponding rational subspaces are preserved by $X$. On each, the ordinary dot product is carried by $X$ to the product times the corresponding eigenvalue.

For the first two subspaces the dimensions and determinant square classes of the restricted dot products are $(7(q-1),q)$ and $(6,7)$. Indeed differences from the last coordinate give $I+J$ of determinant $q$ within a class. On the block constants they give $q(I_6+J_6)$ of determinant $7q^6$. Write $(u,v)_p$ for the Hilbert symbol. Scaling an even-dimensional form of dimension $b$ and determinant $c$ by $z$ changes its Hasse invariant by $(z,-1)_p^{b(b-1)/2}(z,c)_p^{b-1}$, by bilinearity in the diagonal product formula for the [Hasse invariant](https://encyclopediaofmath.org/wiki/Hasse_invariant). Thus we require
\[
 (a,q)_p=(d,-7)_p=1\quad\text{for every prime }p. \tag{12}
\]
Their product is $(-a,d)_p$, the usual whole-Gram condition. Indeed $(a,q)_p=(d,-aq)_p$ since $a+4q=d$, and $(d,-7q)_p=1$ since $d-7q$ is a square. The same product is the invariant ratio for the whole space, since the restrictions have unchanged determinant square classes. By the standard rational classification this product test at all primes, with the positive real signature and square determinant, is exactly the rational-equivalence test for the full Gram. The separated tests use the simultaneous row and column information. Section 8.4 proves that on this square family they are equivalent, taken globally, to the product test.

For reproducibility use $u=p^i u_0,v=p^j v_0$ with $p$-units $u_0,v_0$. For odd $p$ the value is $(-1)^{ij(p-1)/2}(u_0/p)^j(v_0/p)^i$ in Legendre notation. At two use $(-1)^{((u_0-1)/2)((v_0-1)/2)+i(v_0^2-1)/8+j(u_0^2-1)/8}$. Only primes dividing $14qad$ need be tested. The primes failing the product test are $2,5,7,11$ at 91, $3,19$ at 147 and $11,13$ at 399. Order 511 passes. It remains an open equality candidate here.

One explicit additional family has $t\equiv9,10\pmod{11}$ excluding $t\equiv75,76\pmod{121}$. There $11\parallel a$ and $d\equiv12/7\pmod{11}$ is a nonsquare. So $(-a,d)_{11}=-1$.

### 8.3 Counting the undecided orders

Here are details of the quantitative density statement. Put $b=8t+1$. Then $4a=7b^2+9$, $4d=11b^2+21$. For primes $p\nmid 462$ define $\alpha=(p/7)$, $\beta=(p/3)$ and $\gamma=(p/11)$, again Legendre symbols. Consider these disjoint cases.

* $\alpha=1,\beta=-1$. The polynomial $a(t)$ has two simple roots modulo $p$ since $(-7/p)=\alpha$. At a root, $d\equiv12/7$ has character $(21/p)=\alpha\beta=-1$. Thus $p\parallel a$ is forbidden.
* $\alpha=-1,\beta\gamma=-1$. The polynomial $d(t)$ has two simple roots modulo $p$ since $(-231/p)=\alpha\beta\gamma=1$. At a root $-a\equiv12/11$ has character $(33/p)=\beta\gamma=-1$. Thus $p\parallel d$ is forbidden.

All character identities follow from quadratic reciprocity. Each family accounts for 30 of the 120 reduced classes modulo 231, checked also by `local_checks`. Exactly $2(p-1)$ residues of $t\bmod p^2$ are forbidden at each of these primes, since each root has a unique lift that remains zero modulo $p^2$.

For clarity we give the sieve estimate. For squarefree $l$ supported on this union of primes let $\rho(l)=\prod_{p\mid l}2(p-1)$, $g(l)=\rho(l)/l^2$, $h(l)=\prod_{p\mid l}g(p)/(1-g(p))$, with empty products one. On an interval of $N$ integers the number hitting all forbidden sets for $p\mid l$ differs from $Ng(l)$ by at most $\rho(l)$ by the Chinese remainder theorem. Let $G(z)=\sum_{l\le z}h(l)$, sums and weights always restricted to this squarefree support. Choose weights by
\[
 \sum_{l\le z,\ r\mid l}\lambda_l g(l)=\mu(r)h(r)/G(z).
\]
Möbius inversion gives $\lambda_1=1$ and $|\lambda_l|\le1$ because the numerator for the absolute value is $\prod_{p\mid l}(1+h(p))\sum_{k\le z/l,(k,l)=1}h(k)\le G(z)$ by expanding over divisors of $l$. Majorize the survivor indicator by the square of the sum of weights over $l$ whose prime conditions all hit. The result is
\[
 N\sum_{l,m\le z}\lambda_l\lambda_m g([l,m])+O(z^6)
 =N/G(z)+O(z^6).
\]
Indeed $1/g((l,m))=\sum_{r\mid(l,m)}1/h(r)$ diagonalizes the sum. The error uses $\rho([l,m])\le\rho(l)\rho(m)\le l^2m^2$.

For $y=z^{1/8}$ the product $\prod_{p\le y}(1+h(p))$ on the sieve primes is of order $\log y$ by [Mertens' theorem in arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) and $g(p)=2/p+O(p^{-2})$. Under its normalized expansion the mean of $\log l$ is $\sum_{p\le y}g(p)\log p\le4\log y$ by using $\lfloor y/p\rfloor\ge y/(2p)$ in $\log(\lfloor y\rfloor!)$. Thus at least half the weight has $l\le z$ by Markov's inequality. We obtain $G(z)\gg\log z$. Taking $z=N^{1/8}$ gives $O(N/\log N)$ survivors. The parameters $t$ with $n\le X$ lie in an interval of length $O(\sqrt X)$, proving Theorem C.

### 8.4 Exactly which square orders pass the rational test?

**Theorem D (norm criterion and a rational converse).** Suppose $n=7q\ge63$ with $q=16t^2+4t+1$ and $b=8t+1$. The following conditions are equivalent.

1. The balanced Gram is rationally equivalent to the identity.
2. Both separated tests in (12) pass everywhere.
3. The two integers
   \[
     a/4=28t^2+7t+1,\qquad d/4=44t^2+11t+2
   \]
   are respectively of the forms $x^2+xy+y^2$ and $u^2+uv+2v^2$.
4. There is a rational matrix $X$ with $XX^\top=X^\top X=G$ and with each of its 49 blocks having constant row and column sums that are **odd integers** of magnitude at most $q$.

Thus a direct test of the remaining family is to check prime exponents. Every prime $2\bmod3$ must have even exponent in $a/4$, and every prime $3,5,6\bmod7$ must have even exponent in $d/4$. Failure implies the full gap (11). This criterion precisely describes what the rational obstruction can decide. It gives no sufficiency statement for signs.

**Proof.** The whole-form test in §8.2 is the familiar one, also stated in [Ó Catháin, Egan and Browne, Theorem 49](https://riccota2023.math.uniri.hr/wp-content/uploads/2023/07/L2_HasseMinkowski-Jun23.pdf#page=19). We first show
\[
 (a,q)_p=(a,-3)_p .
\]
Indeed $21q=9+3a$ is a norm from $\mathbb Q(\sqrt{-3a})$. It is also a norm from $\mathbb Q(\sqrt{-3})$ since $21=3^2+3\cdot2^2$ and $4q=b^2+3$. By multiplicativity of Hilbert symbols, $(a,21q)_p=1$. Also $4a=7b^2+9$, so $(a,-7)_p=1$. Factoring $21=(-3)(-7)$ gives the identity.

The two symbols $(a,-3)_p$ and $(d,-7)_p$ can both be negative only at 3. At 2, $-7$ is a square. At 7, $7\nmid a$. The other odd primes that could divide both $a,d$ divide $11a-7d=-12$. If the product test passes everywhere, a separate symbol could therefore be negative only at 3. Hilbert reciprocity excludes that possibility, since each symbol is positive at the real place. This proves the equivalence of 1 and 2.

For $D=3,7$ the norm ring $\mathbb Z[(1+\sqrt{-D})/2]$ is Euclidean. In the complex plane round the imaginary coefficient first, then the real coordinate, giving squared error at most $D/16+1/4<1$. A positive integer is represented by its norm precisely when every inert prime occurs to even exponent. For completeness, an inert prime divides both coordinates whenever it divides the norm, by reduction to the field of order $p^2$. A split or ramified prime $p$ has a root of $T^2-T+(1+D)/4$ modulo $p$. A greatest common divisor of $p$ and the difference of the generator from that root is a nonunit by the reduction homomorphism, and is not associated to $p$ since the generator has coefficient one. Its norm is therefore $p$. Multiplication of norms proves the criterion. The inert odd primes are exactly those with $(-D/p)=-1$ by the discriminant, and at two the polynomial is irreducible for 3 and split for 7. These are precisely the exponent restrictions stated above by quadratic reciprocity. The local symbol at each inert prime also requires even valuation by the formulas in §8.2. Conversely every integral norm makes the corresponding symbol trivial everywhere. This proves 2 equivalent to 3, since division by four does not affect a Hilbert symbol.

To prove 4, write $d=c^2+7e^2$ using 3, taking $c=2u+v,e=v$. Choose the sign of $c$ with $c\equiv b\bmod7$ since $d-b^2=7q$. Let $C$ be the skew matrix of order seven with zero diagonal and entry $+1$ when the row minus column is $1,2,4\bmod7$, and $-1$ otherwise. Direct multiplication gives $C\mathbf1=0$ and $CC^\top=7I-J$. Set
\[
 S=cI+eC+\frac{b-c}{7}J .
\]
Then $SS^\top=S^\top S=dI-qJ$ and row and column sums are $b$. Entries are odd since $c,e$ have the same parity. Their magnitudes are at most $\sqrt{10q-3}<q$ for $q\ge13$, which covers the square family here. Take $X$ to act by $S$ on the space of block indicators, each of squared length $q$. On the rational orthogonal complement the ordinary form is equivalent to its multiple by $a$ by (12), the scaling calculation in §8.2 and the rational classification. Choose such a similarity there. The orthogonal direct sum gives the required rational $X$. Since the transpose preserves the two subspaces too, $S$ records both block row and column sums. Conversely 4 implies 1 directly. $\square$

As quick exclusions, $t\equiv1\bmod3$ makes $3$ divide $d/4$ exactly once, $t\equiv3\bmod4$ makes $2$ divide $a/4$ exactly once, and $t\equiv-1\bmod7$ makes $d/4$ have 7-valuation one and its remaining unit a nonsquare modulo 7. In the last case use $4d=11b^2+21$ to get $d/7\equiv3/4\bmod7$, and apply $(d,-7)_7$. For the first case $3\mid b$ and $4d\equiv21\bmod9$. The independent checks in `arithmetic_r2.py` compare the local symbols, actual representations, exponent restrictions and quotient construction for $1\le |t|\le300$. Exactly 42 of these 600 parameters pass. The first five orders passing are $511,1687,5299,7399,10927$.

### 8.5 The exact reach of congruence tests

**Theorem D.1.** On the square family of Theorem D the following two conditions are also equivalent to its norm criterion.

* There is a single odd integral quotient $S$ such that, for **every** positive integer $M$, some odd integral matrix $Y_M$ has the specified row and column sums $S_{ij}$ on block $(i,j)$, as **integer equalities**, and
  \[
       Y_M Y_M^\top\equiv Y_M^\top Y_M\equiv G\pmod M .
  \]
* For a single such $S$ and **every** positive integer $M$ there is a rational $Y$ satisfying both Gram identities and all block sums exactly. Its entries are odd at two and their denominators in lowest terms are coprime to $M$.

In fact the sufficiency proof works for every odd integral $S$ with $SS^\top=S^\top S=dI-qJ$. Thus neither a larger modulus nor a test of integrality at any fixed finite list of primes can strengthen these particular equations. Individual sign constraints such as $Y_{ij}^2=1$ are **not** included in the congruence test. If a single odd integral matrix worked in the exact Gram identities, each of its rows would already have to consist of signs, by its squared norm $n$.

**Proof.** Write $W$ for the vectors of sum zero on each class and $V$ for the class constants. We first construct $p$-integral solutions over $\mathbb Q_p$ for every prime, odd at two. Use the $S$ of Theorem D, or any of the stated quotients. The elementary lifting arguments below use only the following observation. A simple zero modulo $p$ of a polynomial in one variable with $p$-integral coefficients lifts from modulus $p^i$ to $p^{i+1}$ by adding a multiple of $p^i$, since the resulting linear correction has a unit coefficient.

If $p\nmid q$, the orthogonal projections on $V,W$ are integral at $p$. On $V$ use $S$ in the basis of indicators. On $W$ we need an integral similarity of scale $a$. The lattice on $W$ has rank $m=7(q-1)$ divisible by four and determinant $q^7$, a unit.

* At an odd prime write $a=p^j u$ with $u$ a unit. If $j$ is even, choose an orthogonal basis with unit lengths squared, by splitting off unit vectors as in §4.4. Every pair of basis directions admits a similarity of scale $u$. After dividing the binary form by a unit it is $x^2+c y^2$ with $c$ a unit. It represents $u$ modulo $p$ since the sets of $x^2$ and $u-cy^2$ each have $(p+1)/2$ elements. One coordinate has unit derivative, so the representation lifts. Multiplication in the quadratic algebra with generator squaring to $-c$ gives the similarity by multiplicativity of the norm. Multiply the resulting map by $p^{j/2}$.
* If $p$ is odd and $j$ odd, (12) gives $(q/p)=1$. The lattice splits integrally into hyperbolic planes. Indeed in dimension at least three, the binary unit representation just proved supplies a nonzero isotropic vector with a unit coordinate, by representing the negative of a third diagonal coefficient. Choose a vector pairing to one with it and subtract half that vector's squared norm times the isotropic vector. This gives another isotropic vector still pairing to one. The plane has unit determinant $-1$ and splits off. The last binary determinant is minus a square since $4\mid m$ and $q^7$ is a square unit by lifting. This final plane is also hyperbolic, by diagonalizing and solving the binary equation. Scale one of each plane's two isotropic vectors by $a$.
* At two the lattice is even and unimodular. Split it into binary planes with matrices $\left(\begin{smallmatrix}2c&v\\v&2e\end{smallmatrix}\right)$ for $v$ odd, by successively taking two vectors with unit pairing. We can make $c$ odd by swapping them or taking their sum as the first vector. Dividing the squared norm by $2c$ gives $x^2+(v/c)xy+(e/c)y^2$. This represents every odd unit by lifting from $(1,0)$ in the second coordinate. It is the norm for a generator with trace $v/c$ and norm $e/c$, so multiplication again gives an integral similarity. The exponent of two in $a/4$ is even by Theorem D. Apply the unit construction and a scalar power of two to get scale $a/4$, then multiply the map by two. Its contribution on $W$ has even entries, whereas the contribution on $V$ is $S\otimes(J_q/q)$ with odd entries.

If $p\mid q$, then $p$ is odd and $p\ne3$, since $3\mid q$ would give $3\mid b$ and $3\parallel d$, forbidden by Theorem D. Thus $a$ is a unit. Starting with $A=S$, the error $E=AA^\top-aI$ is initially $q(4I-J)$. Replace $A$ by $A-E(A^\top)^{-1}/2$. The new error is a product of two corrections, so its valuation at least doubles at each step. The limit satisfies $AA^\top=A^\top A=aI$ and $A\equiv S\bmod q$ over $\mathbb Z_p$. Now
\[
  Y_p=A\otimes I_q+(S-A)\otimes(J_q/q)
\]
is integral at $p$ and acts as required on both orthogonal summands. In every case the transpose preserves the two subspaces too, proving the two Gram identities and the block sums.

Reduce these solutions modulo the prime powers in $2M$ and combine the entries by the Chinese remainder theorem. The deficits from the required sums on the rows and columns of each block are multiples of $2M$ with equal totals. Correct all but the last row via the last column and all but the last column via the last row. The corner then corrects both remaining sums. This proves the first assertion. Conversely, solutions for every prime power give a $p$-integral solution by taking a subsequence constant modulo each successive power, since there are finitely many residue matrices at each level. The form must therefore pass every local test of §8.2, proving necessity.

Here is an elementary approximation argument for the second assertion. Start with one rational similarity on $W$ from Theorem D. For each prime dividing $2M$ compare it with the local similarity just constructed. Their ratio acts isometrically on $W$. By composing the local map on the right with a swap of two coordinates in one class, if needed, we may give each ratio determinant one. This preserves all required local conditions and acts trivially on $V$.

Over each $\mathbb Q_p$ such an isometry is a product of exactly $2m$ reflections in vectors of nonzero squared norm. Indeed for a vector $v$ of nonzero norm and its image $v'$, at least one of $v'-v,v'+v$ has nonzero norm. Reflecting in the former sends $v'$ to $v$. Reflecting in the latter followed by reflection in $v$ also does so. Induct on the orthogonal complement and pad the resulting even list by identical pairs. Approximate the $2m$ lists of coordinates in a rational basis simultaneously at the selected primes by rational numbers. This uses the Chinese remainder theorem after clearing fixed local denominators. Each reflection $x\mapsto x-2(x,z)z/(z,z)$ varies continuously near the specified vector $z$. Consequently the rational product can approximate all the local ratios as closely as desired. Composing with the fixed rational similarity and retaining $S$ on $V$ yields an exact rational solution integral at every selected prime and odd at two, since those are open conditions. The converse follows from rational equivalence alone. $\square$


### 8.6 A further obstruction at 511

**Theorem E.** If a sign matrix attains the balanced determinant at 511, its group of signed row and column automorphisms has no prime divisor greater than 7. In particular every matrix of that order with a row-transitive such group, including every circulant, satisfies the stronger gap (11). The unrestricted equality question at 511 remains open in this analysis.

**Proof.** By Theorem B put both normalized Grams in the same seven-block form, with block size 73. Conjugation preserves the signed automorphism group. In a signed permutation preserving either Gram, all signs must be equal, since neither of the nonzero off-diagonal scores $3,-1$ has its negative among the scores. For a prime divisor $p>7$ take an element of order $p$ by Cauchy's theorem. It acts by ordinary permutations, which fix each of the seven classes setwise because $p>7$. The two permutations are intertwined by invertible $X$, so both have the same number $m>0$ of $p$-cycles.

Label each moving cycle by $\mathbb Z/p$ so that both permutations act by translation. Each square between two moving cycles is circulant. For any nontrivial $p$th root of unity $\zeta$, its action on the corresponding character space is a matrix $M(\zeta)$ of order $m$ whose entries are Fourier sums of sequences of $p$ signs. Fixed coordinates contribute nothing on this space. All these character vectors have sum zero in each class, so $M(\zeta)M(\zeta)^*=508 I$. Summing squared norms for one row of $M$ over the $p-1$ nontrivial characters, the elementary orthogonality identity for roots of unity gives
\[
 508(p-1)\le m(p^2-1),\qquad m\le7\lfloor73/p\rfloor .
\]
Indeed each sign sequence contributes $p^2$ over all characters and at least one at the trivial character since $p$ is odd. The inequalities exclude every prime $p>7$ except 73, where $m=7$.

Let $F(T)$ be the determinant of the matrix of the seven-by-seven Fourier polynomials in the ring $R=\mathbb Z[T]/(1+T+\cdots+T^{72})$. Evaluation at all nontrivial 73rd roots gives
\[
  F(T)F(T^{-1})=508^7 .
\]
In $R/127R$, inversion of $T$ agrees with the eighteenth iterate of Frobenius since $127^{18}\equiv-1\bmod73$. The ring is reduced because $T^{73}-1$ is separable modulo 127. The displayed product thus forces $F$ to be zero modulo 127. Divide $F$ by 127 and the right side by $127^2$ and repeat. This is legitimate since $R$ is free over $\mathbb Z$. The odd 127-valuation of $508^7$ is impossible. This proves the assertion. Row transitivity would force divisibility by 73 by orbit-stabilizer. $\square$

The last part applies more generally to any prime $p>7$ acting within classes, with $a$ in place of 508 and exponent $m$. If $\ell\ne p$ divides $a$ to odd order and $\ell^j\equiv-1\bmod p$ for some $j$, the number of cycles $m$ must be even. In particular all $t\equiv2\bmod(73\cdot127^2)$ forbid a fixed-point-free element of order 73, since $73\mid q$, $127\parallel a$ and $7q/73$ is odd. This gives another explicit family for the circulant subclass.


### 8.7 Infinitely many orders elude the rational obstruction

**Theorem D.2.** There are $\Omega(\log X)$ different orders at most $X$ that pass the norm criterion of Theorem D. More generally, fix any passing parameter $t_0$ and any positive modulus $m$. There are $\Omega_{t_0,m}(\log X)$ passing orders up to $X$ with $t\equiv t_0\bmod m$. In particular the order-73 symmetry obstruction at the end of §8.6 excludes circulant equality at infinitely many orders **which pass the full rational test**. This does not construct an optimal sign matrix at any of them.

**An explicit sequence.** Write $b=8t+1$ and put $A(b)=7b^2+9$, $B(b)=11b^2+21$. The local product criterion is equivalent to the existence of rational $u,h$ with
\[
                       u^2+A(b)h^2=B(b). \tag{22}
\]
Indeed $A=4a,B=4d$ so the Hilbert symbols are $(-A,B)_p=(-a,d)_p$. The conic is soluble over the rationals if and only if it is soluble over all completions, by the quadratic form theorem used in §8.2. The real condition is automatic, and a nonzero rational solution of the homogeneous version has nonzero last coordinate by positivity.

Take
\[
   y_j+b_j\sqrt{37}=(34+\sqrt{37})(73+12\sqrt{37})^j .
\]
Then $y_j^2-37 b_j^2=1119$, $y_j$ is even and $b_j\equiv1\bmod8$. This follows by multiplication, since $73^2-37\cdot12^2=1$. The identity
\[
      25^2 B(b_j)=4y_j^2+31^2 A(b_j)
\]
proves (22). Positive $j$ give increasing orders at most exponential in $j$, the first being $404\,887$. The inverse step $j=-1$ gives $196\,399$.

**Prescribing any passing residue.** Fix $b_0=8t_0+1$ and abbreviate $A=A(b_0),B=B(b_0)$. We show that in (22) at $b_0$ one may choose $h$ with $11-7h^2$ positive and nonsquare. There is an odd prime $p\mid A+1$ with $(p/7)=-1$, since $A+1$ is odd and $3\bmod7$. By reciprocity $(-7/p)=-1$. Moreover $-A\equiv1\bmod p$.

Take any rational point $(u_0,h_0)$ of (22). Intersecting with the lines of slope $z$ in the form $u-u_0=z(h-h_0)$ gives
\[
        h=h_0-2\frac{zu_0+Ah_0}{z^2+A} .
\]
At the real place there is an open interval of slopes with $h^2<11/7$, by taking a line through a point with $h=0$ or by large slopes if $h_0=0$. At $p$, approach the simple root of $z^2+A=0$ lifting 1. The numerator does not vanish at that root, since simultaneous vanishing would give $u_0^2+Ah_0^2=0$. Hence an open $p$-adic choice of slopes makes the valuation of $h$ negative. A rational slope can meet both requirements. Indeed approximate the root to sufficiently high finite precision, then take an integer numerator in the prescribed residue class over an arbitrarily large positive denominator prime to $p$, fitting the real interval. Now $11-7h^2$ has nonsquare unit part at $p$ since its quotient by $h^2$ reduces to $-7$.

Write $u=y_0/d_0,\ h=c/d_0$ with integral $c,y_0,d_0$ and $d_0>0$. Put $D=11d_0^2-7c^2>0$. This is a nonsquare integer and
\[
            y_0^2-D b_0^2=21d_0^2-9c^2>0 .
\]
An integral unit $U+V\sqrt D>1$ of norm one exists. For a short proof, the pigeonhole principle applied to the fractional parts of $j\sqrt D$ gives infinitely many positive approximations $r,s$ with $|r-s\sqrt D|<1/s$. Among $r+s\sqrt D$ take an infinite subsequence with the same nonzero integer norm, bounded in absolute value by $2\sqrt D+1$, and the same two residues modulo its absolute value. Dividing a larger by a smaller element of this subsequence yields the required integral unit by rationalizing the denominator. A positive power is 1 modulo $8m$ in the finite ring $\mathbb Z[\sqrt D]/8m$ since its inverse is its conjugate.

Multiply $y_0+b_0\sqrt D$ by successive powers of that last unit. This preserves $b\equiv b_0\bmod8m$ and the norm identity, hence gives (22) with the same $h$ at each new $b$. The absolute values of $b$ are eventually strictly increasing and grow exponentially, as seen by subtracting the conjugates. This proves the claimed lower bound. For the last application take $t_0=2,\ m=73\cdot127^2$. $\square$



## 9. Exact classification for the record Gram

The order-23 construction used as positive control has a particularly rigid Gram. The following classification uses just this fixed row Gram. The role of the global search is to determine whether any other Gram can occur at or above the record.

**Theorem F.** Up to independent signed row and column permutations, exactly 14 matrices realize the parity-normalized record Gram up to simultaneous permutation of its indices. Six of these classes are equivalent to their transposes. The other eight make four transpose pairs. There are ten classes if transposition is also allowed.

[Orrick, §3 and Table 1](https://arxiv.org/pdf/math/0511141#page=3) previously reported 14 distinct examples at the record determinant, giving a lower bound. The contribution here is the exhaustive check. `designs_r2.txt` lists one matrix per class, with its stabilizer order and its transpose class.

### 9.1 The block structure of every realization

Use the row order of the witness in `verify_r2.py` after parity normalization. The classes in §5 have sizes
\[
  1,1,1,\ \underbrace{2,2,2,2,2,2}_{R_1,\ldots,R_6},\
   \underbrace{4,4}_{A,B}.
\]
Negate whole columns to make the first row negative. The class-sum calculation leaves twenty types. Their compatibility graph has exactly two maximal cliques of size eleven, and the moment equations give one possible positive count vector on each. `patterns` checks the following facts for both solutions.

* Three types occur once. They are constant on every class.
* Six types $D_i$ occur twice each. A column of type $D_i$ is balanced (sum zero) on $R_i,A,B$ and constant on all other classes.
* Two types $U_A,U_B$ occur four times each. Type $U_A$ is balanced on all $R_i$, constant on $B$ and has sum $2z$ on $A$ for a fixed sign $z$. The roles of $A,B$ are reversed for $U_B$.

The two columns of $D_i$ have dot product 3 by §5.3 with equal types. They therefore differ in ten positions, exactly all the positions on $R_i,A,B$. Put first the column starting with $+1$ on $R_i$. Let its two balanced four-vectors on $A,B$ be $a_i,b_i$. The half-difference of the two columns is then $(1,-1)$ on $R_i$, $a_i,b_i$ on the respective four-classes, and zero elsewhere.

Each column of $U_A$ has entries $z$ on $A$ except at one index $j$ where it has $-z$. Its dot product with the two columns of $D_i$ must be the same, by §5.3. Taking its dot product with their half-difference gives $2x-2z a_i(j)=0$, where $x$ is its first entry on $R_i$. Thus this column is determined by $j$. Repetition of the same column is impossible by invertibility, so the four indices each occur once. The $U_B$ columns are determined in exactly the same way using $b_i$.

### 9.2 A matching on six indices

For $i\ne j$ take the dot product of the two half-differences. It is zero since all four original dot products are equal by their types. Hence
\[
 a_i^\top a_j+b_i^\top b_j=0.
\]
Every balanced sign vector of length four lies on one of three mutually perpendicular axes represented by $(++--),(+-+-),(+--+)$. Two $a$-vectors use the same axis if and only if the corresponding $b$-vectors do. When they do, their relative signs in the two classes must be opposite. Thus an axis can occur at most twice. All three axes must occur twice, giving a perfect matching of the six indices.

Permuting coordinates in either four-class induces every permutation of the three axes, up to signs, as checked on the 24 permutations. Assign the axes in both classes in order of the three matched pairs. Swapping the two rows of $R_i$ and exchanging the two columns of $D_i$ changes the signs of both $a_i,b_i$. Hence we can take all the $a_i$ to be the indicated positive-first representatives. Within each matched pair choose the sign of the first $b_i$ freely, with the other forced. This leaves
\[
 2\ \text{count vectors}\ \times 15\ \text{matchings}\ \times 2^3
   =240
\]
matrices to test. The verifier constructs all of them and checks $XX^\top=G$ for each.

### 9.3 Exact equivalence and counts

A signed row permutation preserving $G$ can use only a common row sign, since all its off-diagonal entries are in $\{-1,3\}$. Absorb it into the column signs. A row permutation permutes classes preserving sizes and all entries of the quotient. Checking the $3!\,6!\,2!$ possible maps leaves 12. For each, allow every permutation inside each class.

For a proposed correspondence of rows between two matrices, use column signs to align the first row. The columns in each matrix are then partitioned by their relative sign patterns on rows already fixed. A further row must split corresponding cells into two parts of the same sizes. The routine `row_matches` tries every unused row in its prescribed class consistent with those sizes. At all rows this is exactly equality of the column multisets. Since no two columns agree up to sign, every successful row map determines its signed column correspondence uniquely. Thus the procedure tests full signed equivalence, and twice its self-match count gives the stabilizer order with the common sign restored.

Classifying the 240 matrices in this way gives 14 classes. For the transpose check normalize the new rows to even parity, relabel its Gram to $G$ by a quotient map and repeat the same test. In the numbering of the supplied list the nontrivial transpose pairs are $(1,13),(2,14),(3,9),(4,10)$. Classes $1,2,11,12,13,14$ have signed stabilizer order 48 and the others have order 16. This proves Theorem F. $\square$

The action on labeled sign matrices has group order $(2^{23}23!)^2$. The sum of reciprocal stabilizer orders is $6/48+8/16=5/8$. The transformation of §1 has exactly $2^{45}$ sign preimages of each labeled zero-one matrix, since the common simultaneous change of all row and column signs acts trivially. Thus the constructions in Theorem F give precisely
\[
 \frac54(23!)^2
 =835\,408\,461\,834\,486\,278\,081\,026\,480\,366\,682\,112\,000\,000\,000
\]
labeled zero-one matrices of order 22, counting both signs of their determinant.


### 9.4 Ordinary zero-one equivalence

For a fixed signed representative $X$, distinguish a row $i$ and a column $j$. The zero-one matrix after normalizing and deleting them has entries
\[
  \frac{1-X_{ij}X_{ib}X_{aj}X_{ab}}{2}\qquad(a\ne i,\ b\ne j).
\]
Two such matrices are equivalent by ordinary row and column permutations precisely if a signed equivalence carries the distinguished pair of one to that of the other. The forward implication follows by adjoining the all-positive border and undoing the two sign normalizations. The reverse implication follows immediately from the four-factor expression. Thus for each representative take the orbits of its 529 cells under the signed stabilizer, with its common sign factored out.

The routine `binary_orbits` records the actual permutations from §9.3 and verifies every match entrywise after first-row alignment. It checks the orbit-stabilizer formula at each orbit. On a self-transpose class the same procedure with the normalized transpose, followed by exchanging the two coordinates, records which cell orbits are fixed by transposition.

The result is **1,258 ordinary row and column permutation classes**. Each of the six signed representatives of stabilizer order 48 gives 43 cell orbits and each of the other eight gives 125. Exactly 90 zero-one classes are equivalent to their transposes. Thus transposition reduces the count to $(1258+90)/2=674$. The stabilizer orders and frequencies for the ordinary zero-one action are

| Order | 1 | 2 | 3 | 4 | 8 |
|---:|---:|---:|---:|---:|---:|
| Frequency | 376 | 300 | 12 | 480 | 90 |

As a check, the sum of the reciprocal orders with these multiplicities, times $(22!)^2$, agrees with the labeled count of §9.3.

These counts use both determinant signs. Row interchange gives a bijection between the two signs on labeled matrices. For comparison, the conventions of [OEIS A051752](https://oeis.org/A051752/internal) and [A188895](https://oeis.org/A188895) count the positive determinant, while [A111368](https://oeis.org/A111368) counts signed equivalence classes.

### 9.5 Rigidity on the full real cube and the associated simplices

There is a useful additional check on the 14 classes. For each representative put $P=2kX^{-\top}$ with $k=662\,671\,875$. This is an integral matrix by cofactor divisibility. The routine `geometry` verifies $PX^\top=2kI$ by integer multiplication. Across all fourteen representatives the 529 numbers $X_{ij}P_{ij}$ have the same frequency distribution, with 28 distinct values. The smallest is $16\,593\,750$ with multiplicity 12 and the largest $113\,578\,125$ with multiplicity three. The complete distribution is printed by the verifier. These numbers are unchanged as a multiset by signed permutations.

The matrix determinant lemma shows that flipping entry $(i,j)$ changes the normalized determinant magnitude to $|k-X_{ij}P_{ij}|$. In particular **every single flip strictly decreases it**. All cofactors are nonzero. The largest absolute order-22 minor in any of these matrices is exactly $113\,578\,125\cdot2^{21}$.

Once the exhaustion in §10 establishes that the listed signed classes contain all maximizers, the maximum on the entire real box $[-1,1]^{23\times23}$ is attained only at sign vertices. Indeed, the determinant of any point is the expectation at independent signs with those entries as means, by multilinearity. Equality in absolute value forces every corner of positive probability to have the same extremal determinant. A fractional entry gives two such corners differing just there, contradicting the flip calculation. This also settles the equality cases over $\{-1,0,1\}$, and the same assertion about vertices holds for the box $[0,1]^{22\times22}$ by bordering as in §1.

For the geometric interpretation see the [cube simplex problem](https://www.sciencedirect.com/science/article/pii/0024379595005412). Given 23 vertices $x_a$ of a simplex in $[0,1]^{22}$, form the matrix with rows $(1,\mathbf1-2x_a)$. Its absolute determinant is $2^{22}22!$ times the Euclidean volume by row subtraction. Hence the largest volume is
\[
   \frac{662\,671\,875}{22!},
\]
and **all** maximizing simplices have cube vertices. The center is strictly inside each. In fact, distinguish a column $j$ of a representative and multiply each row by its entry in that column. The barycentric coordinates of the center are then precisely $X_{ij}P_{ij}/(2k)$, since their weighted sum of the normalized rows is the unit vector at $j$. Their positivity follows from the same flip calculation.

Up to symmetries of the ambient cube, these simplices are counted by the orbits of **columns** of each signed representative. This follows by the same bordering argument as §9.4 with only the column distinguished. Column signs on the other coordinates give exactly coordinate reflections, and their permutations give coordinate permutations. In a fixed cube the number of unordered maximizing vertex sets is $(5/8)2^{23}23!$, by fixing one column to all ones and forgetting the row order.

For ordinary Euclidean congruence one needs only the complete distance matrix up to a common permutation of its indices. Indeed translating a vertex to the origin recovers the inner-product matrix of a basis by polarization. With distinguished column $v$, the squared distances are $(23-v_iG_{ij}v_j)/2$, the Hamming distances of the normalized rows since their distinguished coordinates agree. Equality up to permutation therefore requires an automorphism of $G$ taking one distinguished vector to the other up to sign, since $\{3,-1\}$ is disjoint from its negative. This is equivalent to equality of their class sums up to sign and the twelve quotient permutations, because permutations within a class can align any two vectors of equal sum there.

There are **104 classes under cube symmetries**. The stabilizers have orders $1,3,4,8$ with respective frequencies $8,6,60,30$. These classes give just **four Euclidean shapes**, occurring $14,30,30,30$ times among the 104. The four shapes also have distinct multisets of barycentric coordinates of the center. All the counts follow from explicit column orbits and class sums in the verifier.


As an independent check, `geometry_check` in `verify_leaves_r2.py` constructs the zero-one coordinates in all $14\cdot23=322$ choices of representative and distinguished column, before any reduction by stabilizers. It computes the squared distances $d_{ij}$ by counting differing bits. For each array it uses the positive pivots and determinant $662\,671\,875^2$ of the edge Gram
\[
  \left((d_{0i}+d_{0j}-d_{ij})/2\right)_{1\le i,j\le22}
\]
to verify volume again. Sort each row of the distance array and take the multiset of the resulting rows. There are four such multisets, with the following statistics.

| Choices | Distinct sorted rows | Edges of squared length 10 | 11 | 12 | 13 |
|---:|---:|---:|---:|---:|---:|
| 42 | 10 | 27 | 108 | 100 | 18 |
| 84 | 10 | 24 | 111 | 97 | 21 |
| 84 | 11 | 28 | 103 | 105 | 17 |
| 112 | 8 | 24 | 111 | 97 | 21 |

In particular two noncongruent maximizing simplices have the same multiset of edge lengths. Their numbers of distinct sorted distance rows separate them.


### 9.6 Counting the same realizations independently

A separate argument checks the classification without the integer multiplicity solver. It starts with the 1,382 individual columns of §5.5 for the specified record Gram. The module `mass_r2.py` recomputes the full inverse by rational elimination. The columns give 20 types up to sign. Six types have one possible column, twelve have 72 each and two have 256 each. Test compatibility of each type with every other by fixing a representative of the first and testing inverse orthogonality against all individual columns of the second, as justified in §5.5. The graph on distinct types is the union of two complete graphs of size eleven sharing the two types with 256 columns. In particular there are no edges between their disjoint remainders.

Use the positive inner product given by $G^{-1}$. In any realization the columns are orthonormal. The orthogonal projection of a column of type $t$ onto the class-constant space has entries $t_i/s_i$ within class $i$, as the complement has the same within-class differences for this inner product. The projection has squared norm
\[
  1-\frac{23-\sum_i t_i^2/s_i}{20}
  =\frac{\sum_i t_i^2/s_i-3}{20}.
\]
Indeed the difference subspace has eigenvalue $1/20$ under $G^{-1}$. All columns of one type project to the same vector up to sign. By Bessel's inequality the reciprocal of its squared norm bounds the multiplicity. On either clique the eleven bounds are three 1's, six 2's and two 4's. They sum to exactly 23, so **every bound must be attained** and the two count vectors of §9.1 are forced. The checker verifies the required constant, balanced and imbalanced classes of each type separately.

With the row labels of $G$ fixed, count unordered full column sets modulo individual column signs. Section 9.2 gives an upper bound
\[
 2\cdot15\cdot(3!)^2\cdot2^6\cdot2^3=552\,960 .
\]
Here the extra factors restore the assignments of axes independently in the two four-classes and the six choices of signs of the $a_i$. The ordering convention in the two columns of each $D_i$ makes this enumeration unambiguous. No permutation of the columns themselves is counted.

For an independent lower count, normalize any sign matrix $Y$ to
\[
 Y^0_{ij}=Y_{ij}\left(\prod_b Y_{ib}\right)\left(\prod_a Y_{aj}\right)
                 \left(\prod_{a,b}Y_{ab}\right).
\]
Since the order is odd, this is unchanged by any row or column negation and commutes with permutations. Every row and column product is $+1$. Thus signed equivalence is ordinary two-sided permutation equivalence of these normalized matrices, and for each such match there are two signed lifts differing by the common sign.

Use a graph on 46 vertices in two distinguished sets of 23. Across the two sets an edge records a positive normalized entry. Within either set an edge records inner product 3 between the appropriate rows or columns, redundant information for faster matching. For two graphs refine corresponding cells by their vectors of neighbor counts into all cells, rejecting unequal multiplicities. At stability fix a vertex in a nonsingleton cell and try each possible image in its corresponding cell. Once every cell is a singleton this checks every adjacency. It gives the exact number of isomorphisms by induction on cell size. All 91 cross comparisons between different representatives fail. The numbers of automorphisms are eight for eight representatives and 24 for six. On the size-colored row quotient of $G$ the same method gives twelve automorphisms, so the full permutation group of $G$ has order $L=12\cdot2^6(4!)^2$.

The representatives therefore account for $L(8/8+6/24)=552\,960$ distinct sets with the row Gram fixed, by orbit-stabilizer. This reaches the independent upper bound exactly. It also checks the factor of two in the signed stabilizers and precludes any unlisted realization of this Gram.


### 9.7 Direct enumeration of unordered columns at three orders

A further check in `decompositions_r2.py` counts every realization with a fixed labeled row Gram and unordered columns, up to negating individual columns. It uses no matching-on-six reduction. This both tests the count 552,960 in another way and repeats an entire small-order classification with the same code. For each of the realized row Grams take all integer multiplicity solutions of §5.4. The two order-19 inputs have different weighted graph keys. The explicit sign witnesses for both, together with the exhaustive list size in §10.2, suffice to identify the two realized graphs. At order 23 we are discussing only the fixed record Gram until §10.

For a type $i$ with count $m_i$ construct its full list $V_i$ of sign columns by taking all the specified numbers of plus signs in each class. Fix orientations according to the type, and precompute the allowed partners of each individual column in each list from the exact Hamming distances of §5.3. An unordered choice of the indicated multiplicities satisfying all pair distances is a full solution. Indeed every chosen column is a unit vector for the inner product given by $G^{-1}$ and every pair is orthogonal. Conversely any realization supplies such a choice.

The group of within-class row permutations is transitive on $V_i$ and fixes all type multiplicities. Double counting pairs of a solution and a marked column of type $i$ shows that the total number is the number containing the first column of $V_i$ multiplied by $|V_i|/m_i$. Use this for one type. After fixing that column, a state consists of the remaining positive multiplicities and the masks of all still-available columns of those types. Choose a type with fewest available columns, try each possible **least** member of its remaining set, remove the preceding indices of that type and intersect all masks with its allowed partners. With one column remaining the count is the size of its mask. An empty requirement counts once. Equal states have exactly the same number of completions. This recursion counts each choice once by induction, including different choices that share a later state.

In the table $L$ is the permutation group order of the fixed Gram. Each integer count vector on a given line leads to the same number of column sets. Effective stabilizers have the common sign factored out.

| Order and class sizes | Count vectors | Sets per vector | Total sets | $L$ | Effective stabilizers |
|---|---:|---:|---:|---:|---|
| 15, $3,4^3$ | 2 | 13,824 | 27,648 | 497,664 | 18 |
| 19, $1,3^6$ | 16 | 15,552 | 248,832 | 2,239,488 | 9 |
| 19, $1^4,2^3,3^3$ | 12 | 1,728 | 20,736 | 62,208 | 6, 6 |
| 23, $1^3,2^6,4^2$ | 2 | 276,480 | 552,960 | 442,368 | eight of 8, six of 24 |

For each line the check retains actual solutions and computes their effective stabilizers by the parity graph method in §9.6. For 23 it uses all fourteen listed representatives. It requires the pairwise inequivalent representatives to account for the entire count by summing $L$ divided by each stabilizer order. Hence the counts certify coverage even though only a sample of solutions needs to be stored. The results of one signed class at 15 and three at 19 agree with [Orrick's classification](https://arxiv.org/abs/math/0401179) and [Brent et al., §5.2](https://arxiv.org/pdf/1112.4160#page=15). Their intermediate search counts use other conventions. The two corresponding labeled zero-one counts, including both determinant signs, are $(15!)^2/18$ at order 14 and $4(19!)^2/9$ at order 18 by §9.3.



## 10. Exhaustion and cross-checks

### 10.1 Conventions for checking the computation

An entry of the form `S k depth mask0 ... mask22 change1 ...` represents an entire square Gram. Bit $j$ of mask $i$ gives positivity of the score at $(i,j)$, with a set diagonal bit. Set the diagonal to $n$ and the other entries to 3 or $-1$. Each sorted change code $ni+j$ for $j<i$ then adds four in that pair's existing sign direction, symmetrically. The number of codes is the depth. This allows repeated changes. The same convention applies to the two smaller orders with fewer masks.

The comparison uses full weighted graphs. To form a key in `gram_key`, first quotient out true twins, retaining their class sizes. Split into components using all scores different from $-1$. For each component refine the size classes by the multisets of scores towards each current class, ordered canonically. If a class remains ambiguous, individualize each possible vertex and take the least recursively obtained description. When two vertices agree towards every third vertex, their transposition is an automorphism and only one branch is needed. A leaf retains all sizes and all lower-triangular scores of the quotient. Sort the component descriptions and give each its own size prefix. The result recovers the full Gram up to simultaneous permutation. In particular two distinct weighted graphs cannot have equal keys.

A **description** counts one serialization. A **graph** counts one isomorphism class under simultaneous permutations. An integer **root** is a value $k$, possibly shared by many graphs. A **visit** to a partial matrix or a profile pair counts work, including possible repetitions at ties. The mathematical exclusions below use the graphs and their contents. Hashes of the serializations and keys serve as checksums for reproducibility.

### 10.2 Full smaller-order calibrations

**Theorem G.** $g(15)=25\,515\cdot2^{14}=418\,037\,760$ and $g(19)=3\,411\,968\cdot2^{18}=894\,426\,939\,392$.

Both the reverse search and the direct search with no local or dimension filter were run twice, including and excluding equality. Here the component and full binary counts are from the reverse search, and the unfiltered square graph sets agree between the two methods. Lemma 3 excludes exceptional entries in both inclusive ranges.

| Order | Test | Components | Binary graphs | Square graphs | Realizable row Grams |
|---:|:---|---:|---:|---:|---:|
| 15 | $\ge25\,515$ | 22 | 191 | 4 | 1 |
| 15 | $>25\,515$ | 22 | 189 | 2 | 0 |
| 19 | $\ge3\,411\,968$ | 175 | 2,296 | 9 | 2 |
| 19 | $>3\,411\,968$ | 173 | 2,294 | 7 | 0 |

At 15 the strict squares fail once each at the moment and pair tests. Of the two equality graphs one fails a moment and one gives the witness. At 19 all seven strict squares fail a moment. Both equality graphs give witnesses. Running the local screen separately on the inclusive intervals leaves one and seven square graphs respectively, in exact agreement with the independent whole-form evaluations. The independent individual-column test also retains precisely those realized Grams. At 15 it excludes two by the span and one by the conditional span. At 19 it excludes three by insufficient columns and four by the span. For each of the three realized Grams it checks every column of the reconstructed witness against the raw list. Every rebuilt witness has its entire row Gram and absolute determinant verified. This proves Theorem G. $\square$

The distinction between two row Grams and three inequivalent matrices at 19 agrees with [Brent et al.](https://arxiv.org/abs/1112.4160) and [Brent's three representatives](https://maths-people.anu.edu.au/~brent/maxdet/order19/). A direct check of every clique partition at 19 gives $3\,360\,000$ as the largest integer square root of the normalized determinant. The realized maximum exceeds it by $51\,968$. This tests the part of the proof that reaches graphs outside the partition family.

A separate Python loop enumerates every labeled graph up through six vertices. It checks connectivity by propagation and tests the padding criterion on an orbit representative using ordinary determinants and **all** clique partitions of the remainder. For each orbit it explicitly generates all relabelings. It compares the union of admitted labeled orbits with the union from the compiled lists, checks that the latter are disjoint, and checks the auxiliary $m,w$ by determinants. At six vertices this covers all $2^{15}=32\,768$ labeled graphs. The admitted counts by size from 1 to 6 are

| Order and test | 1 | 2 | 3 | 4 | 5 | 6 |
|:---|---:|---:|---:|---:|---:|---:|
| 15, either | 1 | 1 | 4 | 35 | 286 | 931 |
| 19, either | 1 | 1 | 4 | 38 | 713 | 10,006 |
| 23, above 690 million | 1 | 1 | 4 | 38 | 728 | 26,673 |
| 23, above 685 million | 1 | 1 | 4 | 38 | 728 | 26,679 |

### 10.3 The reverse search at order 23

In this table all cuts are strict, and in millions. The count of parents is the number of binary graphs with determinant above the computed inward floor. The two outward columns give the numbers of trials, followed in parentheses by the numbers of high children. At depth two only pairs in the allowed nondecreasing order are tried.

| Cut | Components | Binary graphs | Parents | First outward | Second outward |
|---:|---:|---:|---:|---:|---:|
| 690 | 114,101 | 1,106,525 | 52,381 | 13,252,393 (1,044) | 0 |
| 685 | 3,441,741 | 23,650,145 | 849,571 | 214,941,463 (51,214) | 119,629 (0) |
| 680 | 114,276,609 | 508,676,130 | 2,211,873 | 559,603,869 (1,231,018) | 493,621 (0) |

The final row is the longer catalogue audit (`--audit-680`). The parent floors used are $483\,025\,000\,000\,000\,000$, $476\,697\,222\,222\,222\,222$ and $474\,538\,850\,574\,712\,643$. The first outward maximum in each run is $M_1$ of Theorem 1. When tried, the second outward maximum is exactly $M_2$. Sections 2.5 and 4 give separate ways to check these facts and to cover the region where depth two actually contributes.

At 690 million, the new compiled code and the frozen Python calculation agree in each of the 23 component bins, with counts
\[
 1,1,2,6,21,109,651,2295,4808,9633,20373,19550,16262,
 17294,16251,5611,1017,171,45,0,0,0,0.
\]
There are 957,888 distinct binary determinant values, 45,316 among the eligible parents. The 1,044 high outward changes have 16 distinct values. The 226 squares are all binary, giving 74 distinct roots. Python rejects 54 for lack of column types, 157 by moments, 14 by pairs and one by rank, matching the first calculation. At 685 million the 1,012 binary square descriptions and 84 one-step descriptions give 1,015 graphs and 263 roots. At 680 million the 5,430 binary and 252 one-step descriptions give 5,459 graphs and 1,202 roots. The corresponding direct calculation produces exactly the same sets, with three and 29 distinct exceptional graphs at the latter two cuts.

### 10.4 Deeper comparisons at order 23

In the next table the first four rows use **all** square graphs with no local or dimension exclusion. In the last row the sole advance restriction is the local quadratic form test. Each entry under an exclusion is a graph, counted at its first failing stage. The column labeled counts means that no nonnegative integer multiplicities were possible.

| Cut | Graphs tested | No type | Moment | Pair | Rank | Counts | Realizable |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 690 | 226 | 54 | 157 | 14 | 1 | 0 | 0 |
| 685 | 1,015 | 345 | 632 | 31 | 2 | 5 | 0 |
| 680 | 5,459 | 2,179 | 3,163 | 101 | 4 | 12 | 0 |
| 675 | 29,471 | 14,790 | 14,318 | 306 | 20 | 37 | 0 |
| 670 | 55,967 | 28,984 | 26,074 | 697 | 64 | 148 | 0 |

At 675 the unfiltered result consists of 29,208 binary and 263 exceptional graphs. A run with global deduplication through size 21 had 6,501,969 such cores and tested 49,061,376,054 profile pairs. At 670 the local-only run with per-parent deduplication visited 51,689,076 cores and tested 16,868,275,418 pairs, producing 15,256 distinct roots. Of the graphs, 55,246 are binary, 717 have one exception and **four have two exceptions**. This last number is an important check that the implementation actually reaches the multiple-exception range. The count at the higher cut uses a different deduplication convention, so the two work counts are not a direct measure of growth.

The separate binary-core implementation at 670 million, also applying only the local tests, visits the same 51,689,076 size-21 cores. It tests 20,277,696,572 profile pairs after expanding the relative allocations and retains 191,482 descriptions before removal of duplicates. The graph comparison gives **55,967 common keys and zero keys in either difference**. Both key sets have SHA-256 `f7826850c3bc085ae88e7cae8f53a9c8787731e2332c98ba0082792cacacbfe8`. The two raw hashes differ as expected. The log `verified_670_r2.log` records this separate comparison.

For cuts 690, 685, 680, 675 the full-form local test leaves $31,131,1051,7319$ graphs respectively. The main dimension test leaves $30,114,770,4414$. For each difference, Python finds a failed dimension bound on an actual principal submatrix or a forbidden split, using a recomputed chain and ordinary elimination over $\mathbb F_5$. At 680 the versions with and without sharing produce byte-for-byte identical square lists when the dimension and local tests are enabled. At 690 and 685 both enumerators of §5.2 are also compared on every reverse-search square.

The optional longer comparisons are included to distinguish a change of search algorithm from a change of conclusion. For example, on the 55,967 graphs at 670, the independent raw column test of §5.5 gives 28,984 empty lists, 14,446 lists too short, 12,533 failed spans and four failures of the conditional span, with no pending case. On the 29,471 unfiltered graphs at 675 the same four counts are 14,790, 8,383, 6,295 and three. These calculations already exclude every strict improvement above 670 million with a second method of handling columns.


### 10.5 A direct test that nonsquare parents are needed

The four depth-two survivors of the 670 million local-only search give particularly sensitive test cases. In each, two pairs change from $-1$ to $-5$ and share an endpoint. **Neither the binary ancestor nor either single-change ancestor has square determinant.** Both orders of correction are checked directly by full integer determinants. The middle determinant happens to be the same in either order for each of these four graphs.

| Final root | Binary $D$ | Intermediate $D$ | Second-step trials | Second-step high | Square descriptions |
|---:|---:|---:|---:|---:|---:|
| 670,781,250 | 492,555,541,992,187,500 | 470,041,259,765,625,000 | 31,932 | 99 | 45 |
| 671,484,375 | 495,929,718,017,578,125 | 472,038,574,218,750,000 | 32,131 | 15,897 | 90 |
| 671,484,375 | 495,662,750,244,140,625 | 471,971,832,275,390,625 | 31,914 | 84 | 18 |
| 672,890,625 | 498,006,134,033,203,125 | 473,155,883,789,062,500 | 31,880 | 2,387 | 5 |

The inward floor is $457\,935\,402\,298\,850\,574$. The controller sends just the four binary ancestors and their recomputed $D$ values into the ordinary compiled outward recursion. On each root all 253 first changes are high. All 158 square descriptions at depth two are reproduced and tested individually in Python. They give exactly the four distinct graphs above. The middle two even have the same final determinant. All pass the local screen and all fail the column moments.

These controls are **tests** of the recursion. Neither direct exhaustive generator at order 23 receives any of the four graphs or their ancestor data. The argument for coverage of all depth-two cases is given in §§2–4.

### 10.6 Full enumeration including equality at order 23

Set
\[
  k_0=662\,671\,875,\qquad T=k_0^2-1=439\,134\,013\,916\,015\,624 .
\]
An improving or tying sign matrix has $D>T$. There is no gap between the last excluded value and the construction. All larger sign determinants have an integer root strictly larger than $k_0$.

The table counts principal submatrices before and after removing isomorphic copies. The independent audit reproduced every level through size 19. The initial entry is the single diagonal matrix $[23]$. From size two through 19 both the number of accepted extensions before deduplication and the number of resulting matrices agree at every step. The first implementation allows exceptional scores at these stages. It obtains zero such accepted extensions.

| Size | Before deduplication | After | Size | Before deduplication | After |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 11 | 2,262 | 623 |
| 2 | 2 | 2 | 12 | 5,351 | 1,411 |
| 3 | 5 | 4 | 13 | 12,937 | 3,448 |
| 4 | 13 | 9 | 14 | 33,109 | 9,170 |
| 5 | 24 | 13 | 15 | 88,170 | 26,574 |
| 6 | 50 | 25 | 16 | 248,568 | 85,038 |
| 7 | 97 | 43 | 17 | 808,232 | 317,039 |
| 8 | 193 | 82 | 18 | 3,174,812 | 1,421,431 |
| 9 | 435 | 146 | 19 | 16,011,196 | 7,983,464 |
| 10 | 952 | 289 | | | |

In the primary calculation, the two next levels together admit 1,145,909,933 extensions through the substitution tests before the child test of Lemma 4 and sibling deduplication. No such extension has an exceptional entry. There are 517,460,599 visits to 21-row cores. All the quantities below count operations on these paths, including ties. In particular a pair containing exceptional digits refers to the profiles alone, before choosing their mutual score.

| Primary calculation | Count |
|---|---:|
| Profiles in common lists over 20-row matrices | 25,161,433,645 |
| Comparisons of such profiles with distinguished children | 311,429,527,325 |
| Retained 22-row extensions | 26,349,638,180 |
| Of these, profiles with exceptional digits | 47,278,131 |
| Pairs passing the determinant product test | 546,643,450,643 |
| Of these, pairs with at least one exceptional profile | 552,265,602 |
| High determinant evaluations, with binary overlap totals combined | 327,943,642,697 |
| Distinct square graphs written | 432,385 |

The output `squares_r2.txt.gz` contains full descriptions, in order of depth, root, row masks and change codes. Its uncompressed SHA-256 is `98bbe6216d3b4f02f7c5f92b9c71704420e1ebefe2ee6fd247aadfdbbefc3723`. Both the generating program's controller and an independent decompression give this value.


Here are cumulative counts for that **same** output, sorted by lower endpoint. The last row uses equality alone. A graph contributes once to a given row. These are counts after necessary tests, unlike a catalogue of every relaxed square.

| Root condition | Roots | Graphs | Binary | One exceptional pair | Two exceptional pairs |
|---|---:|---:|---:|---:|---:|
| $>690\,000\,000$ | 22 | 30 | 30 | 0 | 0 |
| $>685\,000\,000$ | 71 | 114 | 113 | 1 | 0 |
| $>680\,000\,000$ | 356 | 770 | 758 | 12 | 0 |
| $>675\,000\,000$ | 1,606 | 4,414 | 4,344 | 70 | 0 |
| $>670\,000\,000$ | 6,476 | 27,351 | 26,664 | 683 | 4 |
| $>665\,000\,000$ | 28,551 | 175,119 | 169,571 | 5,528 | 20 |
| $>663\,000\,000$ | 57,102 | 378,889 | 365,492 | 13,347 | 50 |
| $>662\,671\,875$ | 64,258 | 432,127 | 416,659 | 15,416 | 52 |
| $=662\,671\,875$ | 1 | 258 | 230 | 28 | 0 |

The smallest strictly larger surviving root is $662\,671\,900$, and the largest $703\,125\,000$. The cases with two exceptions are genuine survivors of the square and local tests. The program did not have to infer their nonexistence from the absence of one-exception square parents.

**Independent Python elimination.** All 432,385 serialized descriptions have distinct weighted graph keys. They give 64,259 different roots. Python recomputes positive leading pivots, determinants and local conditions on each complete matrix, then carries out §§5.1–5.4. The primary run uses the full clique search even on the example from the extra parity check. It gives the following disjoint counts at the first exclusion that applies.

| Result of the class-sum calculation | Graphs |
|---|---:|
| No possible type | 212,721 |
| Moment obstruction | 214,020 |
| Pair obstruction | 4,394 |
| Fewer than the required number of types for full rank | 361 |
| No admissible integer multiplicities on a sufficiently large clique | 888 |
| Multiplicities survive but signs fail | 0 |
| Explicit sign realization | 1 |
| **Total** | **432,385** |

The 888 figure includes the case of no clique of sufficient size. Searching actual signs on the remaining Gram produces a witness whose product and determinant are verified afresh. Its graph key is the key of the published example. Among the 258 candidates at equality, 257 therefore fail. The higher-cut subsets of this output match the earlier primary searches exactly through 675 million.

**An independent column check of the full list.** Running `verify_leaves_r2.py` from §5.5 gives the following disjoint counts. In particular no failure to find an integer solution by a general-purpose solver is being used as an infeasibility certificate.

| Result of individual-column enumeration | Graphs |
|---|---:|
| No possible column | 212,721 |
| At least one but fewer than 23 columns | 127,329 |
| Inconsistent moment equations modulo 31 | 92,324 |
| Failed conditional span test modulo 31 | 10 |
| Retained | 1 |
| **Total** | **432,385** |

The sole retained graph has no exceptional entries and has root $662\,671\,875$. It has 1,382 individual columns available before the span tests, grouped into twenty types. An explicit permutation carries its Gram to the positive control. All 23 columns of each of the fourteen representatives, after that permutation and first-entry normalization, occur in the computed list. This check also recomputes all fourteen Grams.

**Conclusion of the proof of Theorem H.** A maximizing matrix exists since there are finitely many sign matrices. Its normalized absolute determinant is at least $k_0$ by the displayed witness in the sources. By §1 and the eight-unit correction in §2.5 its row Gram lies in the four-score alphabet. The maximum-minor chain in §4.1 and the profile arguments of §§4.2–4.3 and 4.6 cover it, including ties. It must pass §§4.4–4.5 since it consists of actual sign rows. Its determinant is a square in the prescribed units, so its Gram is isomorphic to a graph in the full list. The individual-column check just described excludes every graph but the witness Gram. This proves Theorem H. Section 9 applies to that unique Gram and proves the equality classification. No stronger extremal assumption on exceptional entries, large-order theorem, or assertion about the second implementation is needed for this implication. $\square$

## 11. Adversarial audit

### 11.1 Where a missed matrix could enter

* **Normalization.** An odd-order row has a unique choice of sign making its negative count even. If columns are subsequently negated to normalize their own parities, the row Gram is unchanged. Within the parity-normalized Gram, a relative row sign would change a residue $3\bmod4$ into $1\bmod4$. There is no further sign switching on a subset of Gram indices hidden in a graph key. The only possible common sign has been accounted for in the stabilizers.
* **Strict and non-strict comparisons.** The sign root is integral and so is $D$ throughout. All main tests are written as $D>T$. The equality search sets $T=662\,671\,875^2-1$. The ceiling in §2.5 tests strict improvement of an integral $M_s$ by a lower target of $M_s+1$. The rank-two update is tested in Python on all 253 pairs of a maximizing partition, then another 253 pairs including repetition, recomputing each changed determinant from scratch.
* **Relaxation.** Neither intermediate square tests nor sign-realizability tests apply to the improving moves of §§2–3. The improving parents need only be positive definite and high. In the direct algorithm, on the other hand, each prefix in the proof is a principal submatrix of the proposed sign Gram, so necessary conditions on **partial sign rows** are available. No assumption about a chain of optimal designs of consecutive orders is made.
* **Symmetry.** The graph packing uses all 253 unordered pairs. Its four 64-bit words retain every bit. The exceptional graph gets four more words. The vertex masks include at most 23 bits. For the unweighted refinement the product of the radices $|C|+1$ over cells $C$ is at most $2^{23}$. The weighted refinement uses a 64-bit fingerprint. A collision there can merely delay splitting a cell. Ambiguous cells are individualized to actual permutations, with branches suppressed only for proven transpositions. The winning label is always a permutation of the whole graph. The hash tables compare complete packed words under a lock. A hash value alone never proves equality. The alternate implementation requires an explicit adjacency-preserving bijection and does not remove final square duplicates.
* **New versus old classes.** Every class used to order a profile belongs to its current parent. In particular a pair that was cloned may cease to be twins. The relative positions of two rows can change their mutual Schur determinant even when each one-row determinant is unchanged. Sections 4.3 and 4.6 cover those positions twice, on different parent sizes. Omitting either set of relative orders would be unsound. A tie for any maximal minor is retained, subject only to isomorphism of the actual submatrix.
* **No square-root inference.** Two different graphs can have the same root. The full graph is checked even when an earlier graph with that root failed realization. Neither local equivalence nor a nonnegative multiplicity solution proves existence. Every positive answer must supply an actual sign matrix and pass the full matrix-product and determinant checks. For the classification the search for one witness is replaced by the exhaustive structural argument in §9.
* **Column signs.** The class-sum list may include types with some zero entries. Negation acts freely on the complete list since 23 is odd. Lexicographic truncation includes the all-zero half if it exists. Repeated types are allowed unless the two-column equation itself forbids two copies. In the separate individual-column enumeration the first *entry* is fixed instead, so no class-sum choice needs to be carried across from the other program.
* **Finite-field tests.** Each prime gives a necessary condition on an actual realization. No conclusion that all local obstructions were found is needed. The two versions of Lemma 4's finite check use different predicates. The main and alternate generation methods share the principal-minor argument and the necessity of the local test. Their software paths for graph comparison, arithmetic and screening differ. The high-cut reverse-cloning runs require neither the maximal-minor rule nor any finite-field screen. The independent column checker needs only the supplied square list and elementary linear algebra. These distinctions delimit the verification supplied here.

### 11.2 Arithmetic and storage

All comparisons use integers, rationals or inequalities proved with rational endpoints. The only roles of elapsed time and thread scheduling are reporting and allocation of work. Python uses arbitrary-size integers and `Fraction`. Every binary is built with assertions enabled, and the controller refuses optimized Python where assertions could be removed. The following details are checked arithmetically in `analytic`, `exact_controls` and `bounds_r2.py`. They concern the stated inputs on a platform with 64-bit `long`, 32-bit vertex masks, 64-bit words and compiler support for signed and unsigned 128-bit integers.

1. For the fixed orders write $h=(n+1)/4$, $M=h^n$, $V_i=U_i/4^{i-1}$ for $i>0$ and $V_0=4$. Then $4M<2^{63}$ and $32M^2<2^{127}$. Hadamard's inequality bounds a positive definite $B$-minor of order $r$ by $h^r$. Cauchy applied to exterior powers gives the same absolute bound for a mixed minor, or one may take the two lists of vectors in a Gram representation and apply Cauchy to their exterior products. In particular all entries of the adjugate are bounded by $h^{r-1}$. For a positive Gram $G$ at size $r$, $|K_{ij}|\le V_{r-1}$ by the diagonal cofactor bound and positivity. At order 23 the last three $V_i$ are $17\,600\,000\,000\,000\,000$, $94\,328\,613\,281\,250\,000$, $505\,570\,220\,947\,265\,625$.
2. Products of two signed words are formed after promotion. Even the difference between two such products fits in signed 128 bits, since $2^{126}+2^{63}(2^{63}-1)<2^{127}$. Exact signed division by a positive word $d=2^s u$ is accelerated by inverting odd $u$ modulo $2^{64}$. The update $x\gets x(2-ux)$ squares the error $1-ux$ and reaches 64 correct bits from the initial odd seed in six iterations, or five from $x=u$ since $u^2=1\bmod8$. Each resulting signed quotient is certified by multiplication back to the full input. Thus an incorrect quotient or one outside the range fails the run. The same unsigned inverse gives the prime divisibility test. If $b=ap^{-1}\bmod 2^{64}$ in $[0,2^{64})$, then $p\mid a$ exactly when $b\le\lfloor(2^{64}-1)/p\rfloor$, in which case $b=a/p$. This follows by reducing $pb$ and observing that it is already in range under the comparison. The only other deliberate word wraparounds are in hashing and bit packing.
3. For the deletion chain the powers $Td^{p-1}$ and their integer roots are evaluated by GMP, with $p=n-j$. The inputs fit the 64-bit interfaces. The returned root is checked for word range. At a prefix of size $j\le n-2$, each inverse-image entry is at most $7jV_{j-1}/4$ in magnitude. Even a failed border has absolute normalized determinant at most $nV_j/4+49j^2 V_{j-1}/16$. Adding $(7j+4)V_{j-1}$ still stays below $2^{63}$, which covers the intermediate steps of the four digit updates. Products with $T$ use 128 bits. The two divisions of §4.6 avoid triple products. In the pair loop each one-row border is positive. Hence $|c|<n$ in §2.1, so $|z|\le(n+7)d/4$ in (5), and the absolute final value, even for an indefinite rejected Schur block, is bounded by $(n+7)^2 d/16$. The unsimplified dot product uses entries of magnitude at most $d$ after the substitution tests. The bounds $(4j+4)V_j<2^{63}$ also allow the multi-bit sums and the last unused loop increment. At the intermediate shared step the same argument applies to the selected first child. The alternate implementation additionally checks the full exact division before evaluating the other three mutual entries.
4. In §3, $0<w<4m$ for an individual admitted component. Pairs for unions use checked signed narrowing, including incomplete unions. At a pendant plan the old multiplier $v=h a_0$ and $k=vd-(a_0+hb_0)x$ with $x,d$ for the pad satisfy $v\le h^{n-1}$ and $0<k\le4h^{n-1}$ when used. Cancellation by $v$ in `make_plan` is exact by expansion and checked by a remainder. The potentially large products before cancellation are bounded by $64h^{2n-2}<2^{127}$. The hull calculation checks all discarded points. A separate rational hull has exactly $r$ vertices for a pad of size $1\le r\le n$, and one for the empty pad. This bounds the fixed trial arrays. The additional edge screen uses at most 253 edges and the inputs to the scaled quadratic are bounded by the displayed formulas in §3.3.
5. For the walk of §3.2, let $d$ now be the preceding $B$ determinant. At a visited prefix $q/d<h+2$ by the rounded budget. For the following incidence $v$, $v^\top\operatorname{adj}(B)v<hd$ by the next positive pivot. Cauchy therefore bounds $|\ell u|$ by $\sqrt{h(h+2)}d<7d$. Also $e\le hd$. Even trying the other bit before pruning gives an intermediate $q$ of at most $(2h(h+2)+15)d\le111d$. Here $d\le h^{n-2}$ and $111h^{n-2}<2^{63}$. The mixed term is bounded by Cauchy with $w_i<4e$ or certified directly on division. At a leaf the square being subtracted in (2) has inner magnitude below $10 M_0$ by $q/m<h+2$, $w/m<4$ and $z<4$ (using the sharper $|1-z|\le3$). The product with the pad multiplier and remaining terms fits since $100h^{2n-2}+4M^2<2^{127}$. In the exceptional rebuild $|(G_{ij}+1)/4|\le2$ off the diagonal by §2.5, or by Lemma 3 at 15 and 19. The sum of products with an adjugate row fits by $2(n-1)h^{n-2}<2^{63}$. The final adjugate row sum is bounded by $nh^{n-1}<2^{63}$. No sign assumption on the new determinant is needed for (4).
6. In the component score $-2<x_i<3$. The scaled initial denominator is between $62\cdot2^{30}/64$ and $67\cdot2^{30}/64$. The six repeated downward squarings remain positive and end below $64\cdot2^{30}$. The upward division numerator fits in unsigned 128 bits, as does each rounded product of two unsigned words. The product routine also checks the scaled result before narrowing. The final integer square tests use residue tables populated by all roots modulo the indicated periods, followed by multiplication of the candidate root. At most 60 bits are needed for the positive full determinants. Both the Newton starting value and the alternate bisection interval are upper-bounded safely by the word range.
7. For the raw sign checker the inverse is multiplied back in full. The cut sums use 128-bit accumulators, bounded for example by $4n^2 V_{n-1}$. There are at most $2^{11}$ entries on either side of the congruence and $2^{22}$ full sign columns up to negation. All residue-bin collisions are traversed. For the two local encodings Python checks all $8^2+31\cdot4^2=560$ pairs of square classes, both Hilbert symbol formulas and the two ways of computing the last pivots.
8. The 64-bit work counters are diagnostics, separate from the conditions for keeping branches. All observed counts are far below their limits. Work is divided by atomic increments of disjoint ranges. Threads join before reductions or the next level. Worker-local lists are combined only after joining. All global insertions compare the original key, with the index capacity checked in the custom table. An allocation failure, nonzero process status, missing terminator, failed assertion, or dropped block of expected output fails the controller.

As a separate runtime check, `sanitize_r2.py` builds all four C++ programs with Clang's AddressSanitizer and UndefinedBehaviorSanitizer and disables recovery on detected errors. The two full smaller-order calibrations, the four depth-two controls, the 7,806-column example, and the 690 million comparisons passed under these builds. This includes all three modes of the independent binary-core program. The sanitizer run covers these inputs only. The integer range arguments and exact rechecks apply to the full runs.

### 11.3 Remaining trust and scope

This is a computer-assisted mathematical proof. It depends on the argument that the stated programs implement the exhaustive loops and on correct execution of ordinary integer arithmetic, compilation and the small set of cited classical theorems. Source and logs are included so that these can be challenged separately. There is no probabilistic primality test, randomized isomorphism rejection, approximate eigenvalue routine, numerical optimization, external integer solver or assumption that a long run which has so far found no witness will never find one.

`CoreR2.lean` checks four cleared-denominator implications over integers or natural numbers, namely the failed-clone estimate, the stronger inward recurrence, the last-two-row inequality and its propagation. It uses only `Std`. It does not formalize the passage from matrices to those scalar inequalities, the enumerations, sign reconstruction or the asymptotic arguments. The proof as a whole has no claim of Lean certification or external peer review.


### 11.4 Reproduction and independent checks

The archived six-worker run including the full inclusive generation took 32,164,723 ms (8.93 hours), of which 28,031,085 ms (7.79 hours) were spent in that generator. The independent AI audit replayed all 432,385 archived candidates with a separate column checker and regenerated all 7,983,464 size-19 prefixes. It compared shared and separate completions on 58,274 selected parents, obtaining the same 4,420 graphs. It also tried targeted recovery for 388 archived graphs. With the rank filter on, 387 were recovered along the chosen paths. The remaining graph has a rank obstruction on its selected core, has no feasible column and was recovered with the filter off. These checks do not constitute a second complete enumeration from scratch. The upper bound still depends on correct execution of the original search.

The audit verdict for Theorem H was **SOUND (NO ERRORS FOUND)**. The supplementary verdict was **MINOR_FIXABLE_GAP**. The modular argument in §8.1 now retains the full modulus of each divisibility test. The sharp gap itself does not use this arithmetic refinement. The release pairs the controller with the matching reverse and alternate programs. The sanitizers, reduced search and supplementary checks are distinct from the original full run.

AI coding agents operated by Ali Uyar assisted with mathematical development, implementation, exposition and adversarial checking. Independent human peer review is pending.
