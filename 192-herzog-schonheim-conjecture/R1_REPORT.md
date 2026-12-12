# Track 192 — DECISIVE_THEOREM_OR_REDUCTION

**Herzog–Schönheim, Phase 1.** A DICP is a partition into at least two left cosets with distinct subgroup indices. Write HS for admitting no DICP.

## Results

* **Theorem I — PROVED.** Every finite group whose order has at most three distinct prime divisors is HS. In particular this covers $2^a3^bp^c$ for *every* prime $p>3$, with unrestricted exponents, subgroups and extensions.
* **Theorem II — PROVED with exact finite arithmetic.** Every finite group with four distinct primes in its order and largest prime at least 151 is HS. Section 5 bounds the largest prime of a least counterexample explicitly in terms of its number of distinct primes. This argument does not require solvability or any list of simple groups.
* **Theorem III — PROVED with exact finite certificates.** Suppose a finite group has a subnormal series with factors cyclic of prime order, $A_5$ or $A_6$. Write $m,n$ for the numbers of $A_5,A_6$ factors. The group is HS if any of the following holds.
  1. There are no primes above 5 in its order, with $m,n$ unrestricted.
  2. $m+n\le1$, with the primes, multiplicities and positions of all cyclic factors arbitrary.
  3. $7\nmid |G|$ and $(8/7)^m(6/5)^n\le 5/3$. For example, three $A_5$ factors or two $A_6$ factors are allowed.

  Section 6 gives a more general condition depending on the primes present. No splitting hypothesis is imposed. In particular case (2) permits arbitrary solvable groups below and above the single simple factor.

**OPEN_GAP.** The general yes/no question remains open in this report. A least counterexample would require at least four distinct primes. With exactly four, all would be at most 149. The proofs are mathematical arguments with a small deterministic verification program, without a proof-assistant check. Priority is unconfirmed.

**Literature context, EXTERNAL_SOTA.** The two permitted results are [Menon, solvable groups](https://arxiv.org/abs/2611.11002) and [Garonzi–Margolis, simple and symmetric groups](https://arxiv.org/abs/2509.25118). Neither is needed as a proof premise below. The largest-prime localization and quotient counting strategy are due to Menon. The earlier three-prime result with middle prime greater than 3 is described in the [Ginosar–Schnabel theorem summary](https://erdosproblems.ai/wiki/library/group_theory/ginosar_schnabel_2011_prime_factorization_conditions_multiplicities_coset_partitions_groups). Related partial results include [homogeneous factors](https://stepsunbounded.com/results/R005/) and [a normal prime-power kernel below $A_5$](https://stepsunbounded.com/results/R004/). No classification, database, union inequality or local-index theorem is imported from these sources.

## 1. Partitions and fibers — PROVED

Cosets of one subgroup have equal size and partition the group, by the equivalence relation $x^{-1}y\in H$. Consequently subgroup orders divide the group order. An orbit has size the index of its point stabilizer by the map from cosets to images of the point. The order of a product set $HK$ is $|H||K|/|H\cap K|$ by counting representations of each product. A nonempty intersection of two left cosets is a left coset of the intersection, by translating a common point to the identity.

In a DICP the indices $d_i$ are greater than 1 and $\sum 1/d_i=1$. They are pairwise noncoprime. Indeed $[G:H\cap K]$ is a common multiple of the two indices and at most their product by the injection into pairs of cosets. If coprime, the injection is onto and every pair of cosets meets.

In a least-order counterexample the intersection of all subgroup cores is trivial. Here $\operatorname{core}_G H=\bigcap_{g\in G}gHg^{-1}$ is the largest normal subgroup contained in $H$. Any nontrivial common normal subgroup gives a smaller quotient partition with the same indices. Index 2 is also impossible. The other parts would lie in the complementary coset of the index-2 subgroup, so their subgroups lie in it by taking differences of points. Translating gives distinct indices divided by 2 in a smaller group, or just one other part of index 2. These minimality statements also work inside classes closed under the relevant operations.

For **any** $N\triangleleft G$ write
\[
 X_i=g_iH_iN/N,\qquad h_i=[G:H_iN],\qquad
 \ell_i=[N:H_i\cap N],\qquad d_i=h_i\ell_i.
\]
The product formula proves the last equality. Call $h_i$ the head or quotient index and $\ell_i$ the local index. The coset meets every fiber above $X_i$ in a translate of $H_i\cap N$, occupying a fraction $1/\ell_i$ of that fiber. Thus
\[
 \sum_{i:\,x\in X_i}1/\ell_i=1\quad (x\in G/N).
\]
Call a part active if $\ell_i>1$. The others fill every fiber they touch. The union of the active parts is exactly the preimage of the union of their projections. Write $\rho(J)$ for the fraction of $G/N$ covered by the projections of a subfamily $J$ and $\nu$ for this fraction for the active family. Then $\nu=\sum_{\rm active}1/d_i$. If two active parts meet a common fiber, translation into $N$ gives disjoint cosets there. Their local indices cannot be coprime. Neither projected nor local indices are assumed distinct.

Take $p$ largest in $|G|$ and $F$ generated by the elements of $p$-power order. This subgroup is normal because conjugation preserves order. We will use $N=F$ and $Q=G/F$. The order of $Q$ is prime to $p$, since $F$ contains a full Sylow $p$-subgroup. Here is a proof of the Sylow facts used throughout. If $|L|=q^a b$ with $q\nmid b$, let $L$ act by left translation on subsets of size $q^a$. Their number is $b$ modulo $q$, by comparing coefficients of $z^{q^a}$ in $(1+z)^{q^a b}\equiv(1+z^{q^a})^b\bmod q$ (the intermediate binomial coefficients for exponent $q$ vanish). Some orbit has size prime to $q$. Its stabilizer has order divisible by $q^a$ and acts freely on the subset, hence has order $q^a$. Any $q$-subgroup acting on cosets of such a stabilizer fixes a coset since every nontrivial orbit has size divisible by $q$. This gives containment up to conjugacy and conjugacy of Sylow subgroups.

Every proper local index in $F$ is at least $p$. Otherwise all $p$-elements act trivially on that coset space, since their cycles have $p$-power lengths, which contradicts transitivity. If there are no active parts, the partition descends to $Q$ with unchanged indices.

## 2. Bounding a projected union — PROVED

Write $v_q(d)$ for the exponent of $q$ in $d$. For a finite set $S$ of primes let $\mathcal M_S$ consist of products of these primes with nonnegative exponents, including 1. For a set of positive integers $U$ put
\[
 W(U)=\sum_{d\in U}1/d,\qquad P_S=\prod_{q\in S}\frac q{q-1}=W(\mathcal M_S).
\]
The second equality follows by multiplying geometric series. Write $\uparrow D=\bigcup_{d\in D}d\mathcal M_S$ and note $W(mU)=W(U)/m$ for any positive integer $m$. The fraction $\delta(D)=W(\uparrow D)/P_S$ for finite $D\subseteq\mathcal M_S$ is the density of integers divisible by some $d\in D$. Both expressions have inclusion-exclusion terms $1/\operatorname{lcm}(d_1,\dots,d_j)$ by intersecting sets of multiples. Equivalently $\delta$ is a probability with independent exponents $V_q$ satisfying $\Pr(V_q\ge k)=q^{-k}$.

Say $L$ has union constant $C$ if every finite family of left cosets of indices $d_i$ has union fraction at least $\delta(\{d_i\})/C$. It suffices to take one coset per divisibility-minimal index. The arithmetic union stays unchanged and the actual union can only shrink. Prime-order cyclic groups have constant 1, since proper cosets are singletons.

**Extension lemma.** If $N\triangleleft L$ and $N,L/N$ have constants $C_1,C_2$, then $L$ has constant $C_1C_2$. In each fiber apply the first inequality to the cosets actually touching it. Average over fibers and independent exponents $V$ for local divisibility. For each fixed $V$ apply the second inequality to the projections with $\ell_i\mid V$ (meaning coordinatewise divisibility). We get a lower bound
\[
 (C_1C_2)^{-1}\Pr(\exists i:\ \ell_i\mid V,\ h_i\mid V')
\]
with $V'$ independent of $V$. Merge the two coordinates for one prime $q$, holding the other primes fixed. Before merging, the union of the surviving rectangular events has probability at least the largest individual probability $q^{-v_q(\ell_i)-v_q(h_i)}$, or zero if none survive. After merging use one geometric exponent with threshold the sum. The events are now nested and the probability is precisely that maximum. Repeating gives the desired bound for $d_i$. In particular a series of cyclic prime factors gives constant 1 by applying the lemma up the chain.

Use $S$ containing the primes of $|G|$ other than $p$, omitting $p$. For any active subfamily $J$ let $U_J=\uparrow\{h_i:i\in J\}$, and write $U$ for the whole active family. If $Q$ has constant $C$, then
\[
 W(U_J)\le P_S C\rho(J). \tag{1}
\]
The following simple estimate will be used repeatedly. If $V\subseteq U$ are upward closed, then for any $q\in S$
\[
 W(qU\cup V)\le W(U)/q+(1-1/q)W(V), \tag{2}
\]
because the intersection contains $qV$. Apply it recursively, from the inside out, to nested sets. For example, with $S=\{2,3\}$,
\[
 W(2U\cup3U\cup V)\le(2W(U)+W(V))/3. \tag{3}
\]
The infinite sets estimate the sum over **distinct global indices**, never the number of occurrences of a head $h_i$. A finite nonempty subset of such an infinite set has strictly smaller weight.

## 3. Why two-prime quotients have constant 1 — PROVED

Here is a self-contained two-prime solvability argument, included to avoid taking Burnside's theorem as a premise. A finite group has a subnormal series of simple factors by recursion through proper maximal normal subgroups. A subnormal series means a chain from the identity to the group with each term normal in the next. A solvable group, defined by a series with abelian factors, therefore has a series of prime cyclic factors by refining each abelian factor and lifting its subgroups. A simple abelian factor is cyclic of prime order, as is seen by taking cyclic subgroups. A nontrivial $r$-group has nontrivial center, since all noncentral conjugacy classes have sizes divisible by $r$. Suppose a nonabelian simple group $L$ has order $r^a s^b$ for distinct primes. Choose $1\ne x$ central in a Sylow $r$-subgroup. Its conjugacy class has size $s^j>1$ by the centralizer formula and triviality of the center.

We give the required complex representation and integrality details. An algebraic integer is a root of a monic integer polynomial. Sums and products of finitely many such numbers are algebraic integers. Indeed the ring they generate over $\mathbb Z$ is spanned over $\mathbb Z$ by bounded powers using their monic equations. Multiplication by any element on that list of generators has an integer matrix, so that element is an eigenvalue by evaluating the generators, which include 1. A rational algebraic integer is an integer by clearing denominators in lowest terms.

Use the complex left regular representation, with the group elements an orthonormal basis. Its invariant subspaces have invariant orthogonal complements, so it decomposes into irreducibles. A map commuting with the action between irreducibles is zero or an isomorphism by kernel and image. On one irreducible such an endomorphism is scalar by taking an eigenspace. These are ordinary finite-dimensional linear algebra facts over $\mathbb C$ (existence of a complex polynomial root also follows by minimizing the modulus, which grows at infinity, and choosing a small increment whose first nonconstant Taylor term points opposite a putative nonzero minimum). The multiplicity of an irreducible $V$ of dimension $d$ is $d$, because equivariant maps from the regular representation to $V$ are determined freely by the image of the identity basis vector, and each isomorphic summand contributes one dimension to this space.

Write $\chi$ for its trace function. The eigenvalues of $x$ are roots of unity and the matrix diagonalizes since its order polynomial $z^{|x|}-1$ has distinct roots. Thus $\chi(x)$ is integral in the algebraic sense. The sum of the matrices of the elements in the conjugacy class commutes with the action, so on this summand it acts by $s^j\chi(x)/d$ by taking traces. This scalar is an algebraic integer since the class sum has integer matrix on the regular representation. If $s\nmid d$, Bézout's identity for $s^j,d$ gives integrality of $\alpha=\chi(x)/d$.

For clarity, an integral average of roots of unity is zero or has modulus 1. All conjugates of the average have modulus at most 1. In detail, write the roots as powers of one root $\zeta$ of unity. Each root of the rational minimal polynomial of $\alpha$ induces an embedding of $\mathbb Q(\alpha)$ by substitution, and this extends to $\mathbb Q(\alpha,\zeta)$ by taking a root of the transported minimal polynomial of $\zeta$. It is still a root of unity since that polynomial divides $z^m-1$, where $m$ is the multiplicative order of $\zeta$. All the conjugates are integral since they satisfy the same monic integer equation. Their product is rational by the constant coefficient of the minimal polynomial, hence an integer. If nonzero its modulus is at least 1, forcing every modulus to be 1. Equality in the triangle inequality for the original average forces all eigenvalues equal.

Every nontrivial irreducible here is faithful, since its kernel is proper and normal. Thus $x$ cannot act as a scalar, which would make $x$ central. It follows that $\chi(x)=0$ for every nontrivial summand type with $s\nmid d$. The regular trace at $x$ is zero because left translation has no fixed points. Its trivial summand contributes 1 and all other contributions $d\chi(x)$ lie in $s$ times the algebraic integers. This makes $-1/s$ an algebraic integer, impossible. This proves that groups having at most two primes have a cyclic prime series, as required in Section 2.

## 4. Proof of Theorem I — PROVED

For at most two primes take a least-order counterexample in that class. By Section 1 no index is 2. If all indices are divisible by 2, the sum is strictly below $2(3/2)/2-1/2=1$ by summing the infinite series of even indices other than 2 (a missing prime only decreases this). Otherwise an odd index, when 2 is a prime of the order, forces a common odd prime by pairwise noncoprimality. With only odd primes the same conclusion follows by taking a prime-power index if there is one, and otherwise every index has both primes. For a common odd prime $s$ the sum is strictly below $2/(s-1)\le1$ using the geometric series. This excludes every case.

Now let the primes be $r<s<p$. The quotient $Q$ has at most two primes, so it has constant 1 and is HS. Thus any DICP would have $\nu>0$. Put $S=\{r,s\}$. By Section 1, all active local indices are at least $p$.

**Two elementary restrictions when $p=5$.**

1. No subgroup of $F$ has index 8. Otherwise the transitive image of $F$ on eight points contains a 5-cycle, since its generating 5-elements cannot all act trivially. For a fixed support $A$ of size 5 the average intersection of $A$ with its translates is $25/8$ by transitivity. Thus some conjugate support $B$ meets $A$ in 2 or 3 points. If the intersection has size 2, some power of the cycle on $A$ moves these two points off themselves since at most four shifts are forbidden. Then $B$ and its image meet in exactly the three points outside $A$. In either case two 5-cycles have supports meeting in three points. They generate a group transitive on their seven-point union, forcing 7 to divide $|F|$, impossible.
2. If local index 6 and a local index prime to 5 occur over the same fiber in different parts, the second is divisible by 6. Let $Y_0,Y\le F$ be their local subgroups. A Sylow 5-subgroup $P\le Y$ acts nontrivially on $F/Y_0$, since the kernel is normal and containing $P$ would put all 5-elements in it. Thus the $P$-orbits have sizes 1 and 5. The $Y$-orbit of the fixed point is either that point alone or the entire space. Transitivity would give $YY_0=F$ and force the cosets to meet. Otherwise $Y$ lies in a conjugate of $Y_0$ as required. The same proof works with $p,p+1$ in place of $5,6$.

**Counting for 2, 3 and 5.** Let $a$ be the projection fraction for local indices that are pure positive powers of 5, and $b$ for active local indices prime to 5. Their supports in $Q$ are disjoint by local coprimality, so $a+b\le\nu$. Write $A,B$ for the upward sets of their respective heads $h_i$, using Section 2. Here $P_S=3$.

For a fixed $j\ge1$, the indices with exact 5-exponent $j$ lie in
\[
 5^j(2U\cup3U\cup A).
\]
Indeed $h_i$ is prime to 5, and any extra factor in $\ell_i/5^j$ contains 2 or 3. By (1), (3) and $\sum_{j\ge1}5^{-j}=1/4$, the total contribution of all these layers is at most $(2\nu+a)/4$.

Among the $b$ family let $d,e,f$ denote the projection fractions for $\ell=6$, pure 2-powers, pure 3-powers respectively, and $D,E,L$ their upward sets. Their supports are pairwise disjoint by restriction 2 and coprimality, hence $d+e+f\le b$. Every mixed local index is divisible by 6. Its global index belongs to $6(2B\cup3B\cup D)$, so the mixed contribution is at most $(2b+d)/6$. Pure 2-powers start at 16 by restriction 1, and pure 3-powers start at 9.

Here the **overlap of the arithmetic sets** is essential. The pure families contribute global indices in $16E$ and $9L$. The mixed bound already counts $48E\subseteq 6(2B)$ and $18L\subseteq 6(3B)$ since $E,L\subseteq B$ are upward closed. Only the following extra weights are needed, regardless of which family actually realizes an index.
\[
 (1/16-1/48)W(E)\le e/8,\qquad
 (1/9-1/18)W(L)\le f/6.
\]
Thus the $b$ family costs at most $(2b+d)/6+e/8+f/6\le b/2$. In all,
\[
 \nu < (2\nu+a)/4+b/2\le\nu.
\]
Strictness holds because at least one of the arithmetic sets being counted is infinite and the actual set is finite. We charge weights to a union, so omitting overlap never discards necessary weight.

**Counting for $p\ge7$.** If $(r,s)=(2,3)$, use $a,b$ as above with $p$ replacing 5. The $p$-layers cost at most $(2\nu+a)/(p-1)$. Mixed $p'$ local indices are divisible by 6 but cannot equal 6, so their indices lie in $6(2B\cup3B)$ of weight at most $b/3$. The pure families now lie in $8E,9L$. Their overlaps $24E,18L$ are already counted, so the extra weights are at most $e/4,f/6$. The pure families have disjoint projections by coprimality. The bound is
\[
 (2\nu+a)/6+b/3+b/4\le 11\nu/12.
\]
If $(r,s)\ne(2,3)$, now use $E,L$ and $e,f$ for pure $r$-powers and pure $s$-powers, respectively. Then $P_S\le5/2$. All local multiples of $p$ cost at most $P_S\nu/(p-1)\le5\nu/12$. The mixed $p'$ set $rsB$ costs at most $b/((r-1)(s-1))\le b/4$. For a pure $r$-power take the least $r^k\ge p$ and count $r^k E$ outside $sr^k E\subseteq rsB$. This costs at most $(r/(r-1))e/r^k\le e/4$ since $r^k\ge8$. Likewise the other pure family costs at most $f/4$. Again $e+f\le b$ and the total is at most $11\nu/12$. This proves Theorem I.

## 5. A bound without any hypothesis on the quotient

**Antichain estimate — PROVED.** Let $S$ be the primes below $p$ dividing $|G|$. Take the divisibility-minimal active heads $H$ and one projected coset per such head. Their relative sizes in $Q$ are $w_h=1/h$. If $M=\sum_H w_h$, then
\[
 M\le K_S\nu,\qquad
 K_S=\sum_{\substack{z\in\mathbb Z^S\\\sum_q z_q=0}}\prod_{q\in S} q^{-|z_q|/2}. \tag{4}
\]
Indeed let $Z$ count the selected cosets containing a uniform point of $Q$. By squaring the sum on their support (or expanding a sum of squares around its mean), $M^2\le\nu\,\mathbb E Z^2$. Pair intersections have fraction at most $1/\operatorname{lcm}(h,k)$ by Section 1. This equals
\[
 \sqrt{w_hw_k}\prod_{q\in S}q^{-|v_q(h)-v_q(k)|/2}.
\]
Using $\sqrt{w_hw_k}\le(w_h+w_k)/2$ and symmetry, it suffices to bound the sum of the product kernel in each row by $K_S$. For fixed $h$ the difference vectors form an antichain in coordinate order, since the heads were minimal. We prove the required weighted antichain statement next.

**Weighted antichain lemma — PROVED.** In the integer box $[-m,m]^d$ with weights $\prod_j t_j^{|z_j|}$, $0<t_j<1$, the weight of an antichain is at most the weight of the layer $\sum z_j=0$.

Here are details of the chain argument. A positive sequence on an integer interval, extended by zeros, is log-concave when consecutive ratios decrease weakly. Equivalently all two-row, two-column minors with increasing row and column numbers of the matrix $T_{ij}=a_{j-i}$ are nonnegative. Indeed the diagonal pair in each minor uses two indices between the two outer indices on the other diagonal with the same sum, so the ratio test applies, and adjacent minors give the converse. Convolution preserves this property, since the associated matrices multiply, and each two-by-two minor of a product is the sum over $k<l$ of the products of the corresponding minors through $k,l$ by expanding the determinant. All sequences here have finite support. Thus layer totals for any product of the chains are log-concave by convolution, and symmetric, so their maximum is the central total.

There is a random increasing chain through all layers whose marginal on each layer is proportional to the weights. This is immediate in one dimension. To append a coordinate, let $a_i$ be the old layer totals and $b_j$ the new coordinate weights. On layer $s$, the old rank $I_s$ must have probability proportional to $a_i b_{s-i}$. Couple all these ranks by the same uniform quantile, meaning the first index where the cumulative probability reaches a common uniform number in $(0,1)$. Then
\[
 I_s\le I_{s+1}\le I_s+1.
\]
For the first inequality the ratio of the new masses to the old is proportional to $b_{s+1-i}/b_{s-i}$, increasing in $i$. The support endpoints also move weakly right. Normalized masses thus switch from a deficit to a surplus at most once, so the cumulative probabilities decrease. For the other inequality compare $I_{s+1}$ to $I_s+1$, with ratio proportional to $a_i/a_{i-1}$ decreasing and support endpoints weakly to the left. This proves both inequalities including endpoints. Independently sample the old chain and at step $s$ use its rank $I_s$ point together with coordinate $s-I_s$. Exactly one coordinate increases by one and the required product marginal follows. The chain hits an antichain at most once, so the sum of the fractions of each layer occupied by the antichain is at most one. Multiplying by the largest layer total proves the lemma. A box containing all the differences and $t_q=1/\sqrt q$ prove (4) by enlarging its central layer to the infinite one.

**Largest-prime criterion — PROVED.** Set
\[
 T_S(p)=\frac{P_S}{p-1}+
 \sum_{\substack{u\in\mathcal M_S\\u\ge p}}\frac1u.
\]
Every active global index has form $h v$ for some $h\in H$ and $v\ge p$ with primes in $S\cup\{p\}$, since a minimal head divides the actual head and $\ell_i\ge p$. The sum over all such multipliers $v$ is $T_S(p)$, separating multiples of $p$. Hence
\[
 0<\nu<M T_S(p)\le K_S T_S(p)\nu \tag{5}
\]
whenever active parts exist. The strict inequality uses finiteness. Thus $K_ST_S(p)\le1$ forces descent to $Q$.

For example, for a least counterexample with $r$ distinct primes let $q_j$ be the $j$th prime in increasing order. Since $1/v\le 1/\sqrt{pv}$ for $v\ge p$, bounding (4) by the full lattice sum gives the necessary bound
\[
 p<
 \left[
 \prod_{j=1}^{r-1}\frac{1+q_j^{-1/2}}{1-q_j^{-1/2}}\,
 \prod_{j=1}^{r}\frac1{1-q_j^{-1/2}}
 \right]^2.
\]
This bound concerns the primes, not the exponents in the group order.

**Four primes — PROVED with COMPUTATIONALLY_VERIFIED arithmetic.** Write $S=\{a,b,c\}$ with $a<b<c$. Define $A,B,D$ to be $1/(\sqrt{xy}-1)$ for the pairs $(a,b),(a,c),(b,c)$. Then
\[
 K_S=1+2(A+B+D+AB+AD+BD).
\]
The vectors with two nonzero coordinates give the three single series and their negatives. For three nonzero coordinates one sign is isolated and its magnitude is the sum of the other two, giving the three products and their negatives.

For $p\ge151$ bound $T_S(p)$ at 151 since both terms decrease weakly. In the first two rows below use $P_S-\sum_{u<151,\ u\in\mathcal M_S}1/u$ for the tail. For the other rows take coordinatewise lower bounds $(a,b,c)$ as indicated. Write $u=a/(a-1)$, $v=ub/(b-1)$, $w=vc/(c-1)$. Let $N$ count pairs $i,j\ge0$ with $b^ic^j<151$ and $L$ count $j$ with $c^j<151$. A uniform upper bound is
\[
 T_S(p)\le (uN+vL+w)/151+w/150.
\]
Indeed, for each such pair sum the eligible $a$-powers from the first product at least 151, costing at most $u/151$. For each of the $L$ possible $j$ sum all remaining $b$-powers beginning at $b^ic^j\ge151$ with arbitrary $a$-powers, costing at most $v/151$. The remaining $c$-tail costs at most $w/151$. The counts and geometric factors only decrease as the primes increase.

| Smaller primes | Upper bound on $K_S$ | Upper bound on $T_S(p)$ |
|---|---:|---:|
| $2,3,5$ | $5442/1000$ | $237017/1296000$ |
| $2,3,7$ | $4760/1000$ | $2046277/12700800$ |
| at least $2,3,11$ coordinatewise | $4123/1000$ | $16811/75500$ |
| at least $2,5,7$ coordinatewise | $3736/1000$ | $9847/54360$ |

Each row product is strictly below 1. `four_prime_check` replaces each square root by its floor at four decimal places using integer square root, decreasing the denominator and thus rounding the bound upward. These rows exhaust all choices of three primes. By (5) all parts descend, and $Q$ has at most three primes. Theorem I completes Theorem II.


## 6. Proof of Theorem III

### 6.1. Local indices for a series of $p$-groups and $p'$-groups — PROVED

A $p$-element has order a power of $p$, and a $p'$-group means a group of order prime to $p$. Suppose $G$ has a subnormal series in which every factor has order either a power of $p$ or prime to $p$. This property passes to subgroups by intersection, since successive quotients embed in the old factors, and to quotients by taking images, since the new factors are homomorphic images. We claim every proper local index in $F$ is divisible by $p$ or by some
\[
 q^{o_p(q)},\qquad o_p(q)=\min\{j>0:q^j\equiv1\bmod p\},\quad q\mid |G|,\ q\ne p. \tag{6}
\]
Existence and the divisibility of any other such exponent by the minimum follow from repetition of powers of the nonzero residue and division with remainder.

Here are the coprime-action details needed for this extension of the local argument. Let a $p$-group $P$ act by automorphisms on a $p'$-group $N$, with $P$-invariant subgroup $K$. Write $C_N(P)$ for the elements fixed by $P$, and similarly for other subgroups. Every $P$-fixed coset in $N/K$ contains a fixed representative, as its cardinality is prime to $p$. The number of fixed cosets is therefore $t=[C_N(P):C_K(P)]$.

For a prime $q\mid |N|$, a $P$-invariant $q$-subgroup $T$ extends to a $P$-invariant Sylow $q$-subgroup. If $T$ is not Sylow, its normalizer has larger $q$-part than $T$. To see this, embed $T$ in a Sylow subgroup $R$ and let $T$ act on $R/T$. The number of fixed cosets is a multiple of $q$ and includes the identity coset, so $N_R(T)>T$. The Sylow $q$-subgroups of $N_N(T)$ are permuted by $P$ and their number divides $|N_N(T)|$ by conjugacy. Thus one is invariant. It contains $T$ since $T$ is normal in the normalizer and the product with any Sylow there is a $q$-subgroup. Iterate. Also any two invariant Sylow subgroups are conjugate by a fixed element, since the set of conjugators is a $P$-stable coset of a normalizer, of size prime to $p$. Applying extension to a Sylow subgroup of $C_N(P)$ and then this conjugacy shows that $C_R(P)$ is Sylow in $C_N(P)$ for every invariant Sylow $R$ of $N$.

Choose $T$ invariant Sylow in $K$ by the same orbit count and extend to invariant Sylow $R$ in $N$. Put $m=[N:K]$. Denote the largest powers of $q$ dividing $m,t$ by $m_q,t_q$. Then $[R:T]=m_q$ and $[C_R(P):C_T(P)]=t_q$. Counting fixed cosets again on $R/T$ proves $m_q\equiv t_q\bmod p$ and $m_q\ge t_q$. All primes of $t$ divide $|N|$. Thus if $P$ acts nontrivially on $N/K$ then $t<m$, and for some $q$ the two powers are $q^a>q^b$ with $p\mid q^{a-b}-1$. This gives the divisor in (6).

To apply this, take a proper $Y<F$ whose index is prime to $p$, and a maximal subgroup $M\ge Y$ of $F$. Conjugate so that a Sylow $p$-subgroup lies in $Y$. Factor the transitive action on $F/M$ by its kernel, obtaining a faithful group $L$ with maximal point stabilizer $D$. Let $P$ be the image of the chosen Sylow subgroup. It fixes the base point but acts nontrivially, since otherwise normality of the kernel and generation by $p$-elements make the whole action trivial.

A minimal nonidentity normal subgroup $N$ of $L$ is a $p$-group or a $p'$-group. For detail, intersect the series of $L$ with $N$ and take the first nonidentity term, a subnormal subgroup of one of these two types. For either type, the product of all normal subgroups of that type is characteristic and of that type by the product formula. A nonidentity subnormal subgroup of the type forces this product to be nonidentity, by climbing its subnormal chain and using that a characteristic subgroup of a normal subgroup is normal. Applying this inside $N$ gives a nonidentity characteristic subgroup normal in $L$, hence all of $N$. Now $N$ is transitive, since $N\le D$ contradicts faithfulness and otherwise $ND=L$ by maximality. Its orbit size $[F:M]>1$ is prime to $p$, excluding the $p$-group case. Identify the points with $N/(N\cap D)$, on which $P$ acts by conjugation because it fixes the base point. The coprime-action argument proves (6) for $[F:M]$, hence for $[F:Y]$. No claim about the order of a primitive nonabelian socle is needed.

### 6.2. The prime 7 — PROVED

Suppose (6) applies, $p=7$, $S=\{2,3,5\}$ and $Q$ has constant $C$. Here $P_S=15/4$. The local indices are divisible by 7, 8, $3^6$ or $5^6$ since the three orders modulo 7 are 3, 6, 6. We show
\[
 \nu\le C\nu\left(\frac{25}{32}+\frac{15}{4}(3^{-6}+5^{-6})\right). \tag{7}
\]
For active parts form nested families, with capital letters for upward sets of heads and corresponding lower-case letters for projection fractions.

| Set | Condition on $\ell$ |
|---|---|
| $X$ | divisible by 7 and odd |
| $T$ | divisible by 7 and prime to 6 |
| $A$ | a power of 7 |
| $B$ | prime to 7 |
| $Z$ | prime to 7 and 5 |
| $Y$ | a power of 2 |

Thus $A\subseteq T\subseteq X\subseteq U$, $Y\subseteq Z\subseteq B\subseteq U$, and
\[
 x+y\le\nu,\quad t+z\le\nu,\quad a+b\le\nu
\]
because the corresponding local indices on opposite sides have disjoint prime supports. For each fixed 7-exponent $j\ge1$, divide the global indices by $7^j$. The results lie in $2U\cup3X\cup5T\cup A$ by considering the first additional prime in order $2,3,5$. For the 7-free family with $8\mid\ell$, divide by 8. The results lie in $5B\cup3Z\cup Y$ by considering 5 then 3. The other 7-free parts lie in $3^6 U\cup5^6 U$ before division.

Apply (2) inside out. For example $5T\cup A\subseteq T$ has weight at most $W(T)/5+4W(A)/5$, so the next union with $3X$ costs at most $W(X)/3$ plus two thirds of this bound. Applying (1) and summing the geometric 7-layers gives a bound for the first two families together of
\[
 P_SC\left[
 \frac16\left(\frac{\nu}{2}+\frac{x}{6}+\frac{t}{15}+\frac{4a}{15}\right)
 +\frac18\left(\frac b5+\frac{4z}{15}+\frac{8y}{15}\right)\right].
\]
Replace $b,z,y$ by $\nu-a,\nu-t,\nu-x$. For $\nu>0$, $(x,t,a)/\nu$ is a convex combination of $(0,0,0),(1,0,0),(1,1,0),(1,1,1)$ with weights $1-x/\nu,(x-t)/\nu,(t-a)/\nu,a/\nu$. At these vertices the bound divided by $C\nu$ is at most $25/32$ by substitution. Adding the last family proves (7). Its coefficient times $6/5$ is strictly less than 1.

### 6.3. All larger primes — PROVED with COMPUTATIONALLY_VERIFIED arithmetic

Use all primes below $p$ as $S$ or just the ones dividing $|G|$. By (6), the active indices lie in the $p^j U$ layers with $j\ge1$, or in $q^{o_p(q)}U$ for $q\in S$. Thus
\[
 \nu\le C\nu\, c(p,S),\qquad
 c(p,S)=P_S\left(\frac1{p-1}+\sum_{q\in S}q^{-o_p(q)}\right). \tag{8}
\]
We give details that $c(p,S)<3/5$ for $p\ge11$. It suffices to include all smaller primes. For $11\le p<1000$ the function `numeric` enumerates primes by trial division and replaces each order by its minimum with 10, an upper bound on the resulting sum. Exact rational comparison gives a maximum upper bound at 13, still below $3/5$.

For $p\ge1000$ the product over primes below 100 has square less than 99 by direct multiplication. For each subsequent odd $j$, $(j/(j-1))^2\le j/(j-2)$, so multiplication over all odd $j=101,\dots,p-2$ telescopes to give $P_S<\sqrt p$. Every order is at least 3. Order 1 is impossible and order 2 would require $q=p-1$, even and greater than 2. Write $t=\lfloor p^{1/3}\rfloor\ge10$. For $q\le t$ use $q^{o_p(q)}\ge p+1$, and above $t$ sum $j^{-3}$, bounded by $\int_t^\infty x^{-3}dx=1/(2t^2)$ by monotonicity. The parenthesis in (8) is at most
\[
 \frac{t-1}{p}+\frac1{p-1}+\frac1{2t^2}
 \le \left(\frac{11}{10}+\frac{121}{200}\right)p^{-2/3}
\]
since $p^{1/3}<t+1\le 11t/10$ and $1/(p(p-1))\le p^{-2/3}/10$. Multiplying by $\sqrt p$ gives a bound at most $(11/10+121/200)/\sqrt{10}<3/5$.

### 6.4. Verifying the quotient constants and finishing the induction

**COMPUTATIONALLY_VERIFIED.** The union constants $8/7$ for $A_5$ and $6/5$ for $A_6$ suffice. Use the complete subgroup spectra verified in Section 7. For each antichain of indices choose one coset per index. If the sizes are $D$, the union cardinality is at least
\[
 \max_{E\subseteq D}\left(\sum_{e\in E} e-\sum_{\{e,f\}\subseteq E}\gcd(e,f)\right).
\]
Indeed pairwise intersections have order dividing both sizes if nonempty, and a point counted $k$ times contributes $k-\binom{k}{2}\le1$ for $k\ge1$. The function `union_bound` enumerates all index antichains, counts the cyclic comparison union directly over one period, and divides by this lower bound. The maximum ratios are exactly $8/7,6/5$ respectively. This is a sufficient bound, without a sharpness assertion for $A_6$. The groups are simple by the verified absence of other normal subgroups.

**PROVED.** A quotient of a group in Theorem III inherits a series with the same allowed factors and no larger counts, since each factor maps onto either itself or the trivial group by simplicity. In particular $Q$ has union constant at most $C=(8/7)^m(6/5)^n$ by the extension lemma. For $p\ge7$, all the noncyclic factors have order prime to $p$, so (6) applies. If $m+n\le1$, we have $C\le6/5$ and (7) or (8) forces $\nu=0$. In case (3) the prime 7 is absent and $C\le5/3$ suffices by (8). Descent to the smaller quotient preserves the conditions, and once $p\le5$ Theorem I applies. This proves Theorem III.

More generally for any such series one can require $C\,c(p,S)<1$ only for the actual primes $p\ge11$ of $|G|$, taking $S$ to consist of the smaller primes of $|G|$. If 7 is present also require $C$ times the parenthesis in (7) to be less than 1. These inequalities persist under descent as the prime sets and factor counts can only shrink. Equations (7) and (8) themselves work for arbitrary groups with the stated $p$-series and quotient constant.


## 7. Exact searches and finite certificates — COMPUTATIONALLY_VERIFIED

Run `python3 verify.py` in this directory. The script is deterministic, uses only the standard library, refuses optimized mode and uses integer masks, integer square roots and exact fractions. It checks finite assertions. The arguments for infinite families are the proofs above.

**Group construction and completeness.** The script constructs permutation groups by enumeration and parity, determinant-one matrix groups modulo 5 and 7 directly, the projective case by identifying signs, and direct products by componentwise multiplication. The two affine groups $16{:}A_5$ and $8{:}7$ use the even-weight binary vectors of length 5 with even coordinate permutations, and a binary three-space with a linear map of order 7, respectively. All table groups have identity, two-sided inverses and associativity checked. For associativity the program finds elements $s$ whose words reach all points, and checks $L_sL_x=L_{sx}$ pointwise for every $x$. This propagates to all left factors by induction. More explicitly, the set of good factors contains the identity and the generators and is closed under multiplication, since for good $s,t$ we have $L_{st}L_x=L_sL_tL_x=L_{s(tx)}=L_{(st)x}$. The operation of taking the subgroup generated by all commutators $xyx^{-1}y^{-1}$ is iterated to stability. Its terminal order $D$ is greater than 1 in every nonsolvable example. Indeed any series of abelian factors would drop the iterated commutators at least one step per iteration. Normality is checked by conjugation by generators.

Starting at the identity subgroup, extend a representative of every discovered conjugacy class by each possible extra generator. It suffices to visit one $x$ per orbit under inversion, left multiplication by the old subgroup $H$, and conjugation by its normalizer. The first two preserve $\langle H,x\rangle$ and the third preserves its conjugacy class. This reaches every subgroup by induction on a generating list, conjugating the next generator along with the prefix. All conjugates are generated and every resulting set is checked for identity and closure. In a finite group closure supplies inverses by positive powers. No completeness assumption about a list of maximal subgroups enters the calculation.

**Exact cover.** Column $L$ counts all subsets of the proper index spectrum with reciprocal sum 1 and pairwise noncoprime indices. A memoized include-or-skip recursion computes this exactly. The search then uses actual cosets, smallest index first. Any first coset may be translated to a subgroup and conjugated to a listed representative, processing the entire partition by the same bijections. After that all cosets of each eligible index contained in the remaining bit mask are available. Each chosen index is removed and the remaining cardinality and gcd conditions are reapplied. Empty mask is the sole success state. A zero in column $L$ proves impossibility before geometric search. Every row produced **zero DICPs**. $F$ denotes the subgroup generated by elements of largest-prime-power order.

| Group | Order | Subgroups | $D$ | Order of $F$ | $L$ | Proper index spectrum |
|---|---:|---:|---:|---:|---:|---|
| A5 | 60 | 59 | 60 | 60 | 0 | 5, 6, 10, 12, 15, 20, 30, 60 |
| A6 | 360 | 501 | 360 | 360 | 0 | 6, 10, 15, 20, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360 |
| A5 × C2 | 120 | 164 | 60 | 60 | 2 | 2, 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120 |
| SL2(5) | 120 | 76 | 120 | 120 | 0 | 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120 |
| A5 × C3 | 180 | 148 | 60 | 60 | 0 | 3, 5, 6, 10, 12, 15, 18, 20, 30, 36, 45, 60, 90, 180 |
| A5 × C4 | 240 | 269 | 60 | 60 | 65 | 2, 4, 5, 6, 10, 12, 15, 20, 24, 30, 40, 48, 60, 80, 120, 240 |
| S5 × C2 | 240 | 535 | 60 | 60 | 65 | 2, 4, 5, 6, 10, 12, 15, 20, 24, 30, 40, 48, 60, 80, 120, 240 |
| A5 × S3 | 360 | 628 | 60 | 60 | 124 | 2, 3, 5, 6, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 60, 72, 90, 120, 180, 360 |
| SL2(7) | 336 | 224 | 336 | 336 | 0 | 7, 8, 14, 16, 21, 24, 28, 42, 48, 56, 84, 112, 168, 336 |
| PSL2(7) × C2 | 336 | 547 | 168 | 168 | 0 | 2, 7, 8, 14, 16, 21, 24, 28, 42, 48, 56, 84, 112, 168, 336 |
| A5 × C7 | 420 | 118 | 60 | 7 | 0 | 5, 6, 7, 10, 12, 15, 20, 30, 35, 42, 60, 70, 84, 105, 140, 210, 420 |
| 8:7 | 56 | 25 | 1 | 56 | 0 | 7, 8, 14, 28, 56 |
| A5 × C12 | 720 | 628 | 60 | 60 | 6125 | 2, 3, 4, 5, 6, 10, 12, 15, 18, 20, 24, 30, 36, 40, 45, 48, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720 |
| 16:A5 | 960 | 1708 | 960 | 960 | 0 | 5, 6, 10, 12, 15, 16, 20, 30, 40, 60, 80, 96, 120, 160, 192, 240, 320, 480, 960 |
| A6 × C2 | 720 | 1523 | 360 | 360 | 146 | 2, 6, 10, 12, 15, 20, 30, 36, 40, 45, 60, 72, 80, 90, 120, 144, 180, 240, 360, 720 |

**Four additional direct products.** Write $I(L)$ for the displayed spectrum with 1 adjoined. For $L\times R$ the full spectrum is exactly $\{ij:i\in I(L),j\in I(R)\}$, with duplicates suppressed. One direction is the factorization at the normal direct factor and the other uses product subgroups. This does not assert that every subgroup splits. The program prints the complete spectra and maximizes the reciprocal sum of a pairwise noncoprime subset by including or skipping each index. The resulting upper bounds already exclude exact covers.

| Group | Order | Maximum mass |
|---|---:|---:|
| $A_5\times(2^3\rtimes C_7)$ | 3360 | $733/840$ |
| $A_6\times(2^3\rtimes C_7)$ | 20160 | $4343/5040$ |
| $A_5\times C_{151}$ | 9060 | $1178/2265$ |
| $A_6\times C_{151}$ | 54360 | $418/755$ |

**Stress tests.** For each table group, every normal subgroup and every subgroup are tested for the factorization identities. Actual fiber sizes are checked for representatives, sufficient by conjugacy and translation. The program checks the coprime index product condition, the minimum local index, exclusion of 8 when $p=5$, and the $p+1$ restriction against all local subgroup pairs where applicable. It checks (6) on the subgroups generated by 7-elements in the affine control and in $A_5\times C_7$. On $A_5\times C_2^3$ with the 7-action on the second factor it tests fixed-coset counts and the prime-part congruence for every $H\times W$ with $H\le A_5$ and $W$ zero or the whole vector group. The tests include 7,323 nested head sequences on the $A_5$ spectrum and 1,636 on a two-prime test spectrum, the mixed-family overlaps in Section 4, and all 980 antichains of a $3\times3\times3$ box with rational product weights.

## 8. Adversarial Self-Audit

* **Normality, maximality and cores.** No part subgroup is required to be normal, core-free, maximal or subnormal. The quotient in Section 6.1 is taken only after passing from an arbitrary local subgroup to a maximal overgroup. Its degree divides the original index. Its core may be nontrivial. Intersecting all cores in Section 1 is a separate operation. The noncyclic factors used for quotient inheritance in Theorem III have their simplicity checked directly.
* **Mixed behavior and multiplicity — COMPUTATIONALLY_VERIFIED negative control.** In $A_5\times C_2$ start with the five left cosets of an order-12 subgroup in $A_5$. Keep the first times $C_2$ and split each of the other four into its two single-coordinate copies. This is a genuine partition with global indices $5,10,\dots,10$. Only the first subgroup contains the central factor. Projection to $A_5$ repeats both indices and entire cosets. Restriction to $A_5\times1$ takes a 5 and a 10 to the same local index 5. Thus even a pair distinct globally can collapse. The proof uses the actual projection union fractions and only invokes distinctness on the original indices.
* **Failure of unrestricted union compression — COMPUTATIONALLY_VERIFIED.** Number the even permutations of $0,\dots,4$ in lexicographic order from 0. The sets $\{0,3\},\{0,19,37\},\{3,23,29,37,57\}$ are actual left cosets in $A_5$ of indices $30,20,12$. Their union has size 7 while the cyclic comparison on 60 points has size 8. The program also checks the lifts in $A_5\times C_7$. Thus the constant $8/7$ is sharp. Treating every nonsolvable quotient as having constant 1 would invalidate the method.
* **Failure of unrestricted local divisibility — COMPUTATIONALLY_VERIFIED.** The 5-elements generate $A_5$, which has a subgroup of index 6. None of $5,2^4,3^4$ divides 6. The proof of Theorem I allows this index. The hypothesis on the series in Section 6 is essential for that proof of (6). In the affine group of order 56, cosets of indices 8 and 14 can be disjoint, although 8 and 7 cannot. The proof does not assert that local indices meeting 8 must all be multiples of 8.
* **Overlap accounting — PROVED.** Pure 2-powers starting at 16 alone would have bound $3e/16$, too large to substitute for $e/6$. The valid extra bound $e/8$ subtracts the whole arithmetic set $48E$ inside the already budgeted mixed set. This subtraction is legitimate even when no mixed part is realized, because the upper bound is for a union of possible integers. The corresponding 3-power subtraction is $18L$. For $p=7$ in Theorem III the nested count uses (2), which only subtracts a subset of an intersection. The proof never adds the full weights of repeated global indices as if they were distinct.
* **Small and exceptional cases.** Theorem I treats all orders with one or two primes, then handles 5 separately and 7 inclusively. Theorem II uses just prime divisors and intersections. These conclusions hold for every simple factor compatible with the specified orders, irrespective of family. Theorem III explicitly limits the noncyclic factors. There is no claim to have classified or excluded other Lie-type, alternating or sporadic factors. All numeric cutoffs use strict rational bounds or the finite-versus-infinite argument.
* **Minimality and induction.** A least counterexample is nonsolvable and neither simple nor symmetric by the two permitted headline results. It has at least four distinct primes. With exactly four, its largest prime is at most 149, since 150 is composite. A proper quotient being HS is useful only after forcing all parts to contain the chosen normal subgroup. Neither an arbitrary quotient nor an arbitrary fiber was treated as a smaller DICP.

## 9. Remaining problem and Stage 2

**OPEN_GAP.** The first unresolved prime support for the general method is $\{2,3,5,7\}$. For a concrete obstruction, at $p=7$ the 7-generated subgroup can have a local index **9**. This happens in the alternating group on nine points by the natural point stabilizer. Indeed 7-cycles generate it. Products of two 7-cycles with the same first six letters and differing final letters, inverting the second cycle, give a 3-cycle. Their conjugates by arbitrary permutations yield every 3-cycle. Even permutations are products of 3-cycles by pairing transpositions, since two sharing a letter give a 3-cycle and a disjoint pair satisfies $(a\,b)(c\,d)=(a\,c\,b)(a\,c\,d)$ with rightmost factor acting first. The program checks the permutation identities, including each ordered triple for the 7-cycle construction. The order $9!/2$ has just these four primes. Index 9 is outside (6), and its entire arithmetic contribution cannot simply be added to (7). The simple group itself is covered by the permitted result. Its occurrence as a section is the issue.

The next concrete targets are as follows.

1. For the four-prime support, decompose projected cosets by local actions of degrees $7,8,9,10,12,15$. For a local subgroup of index $m<2p$ a nontrivial Sylow $p$ image on its cosets has one orbit of length $p$, since every other nontrivial orbit would require at least $p$ more points. For a second subgroup of $p'$ index containing that Sylow, its orbit through the large orbit is a union of Sylow orbits. Enumerate which stabilizers of the remaining subsets can occur in a nontransitive action. The case $m=p+1$ is exactly Section 4. The next step is to bound the joint projected supports of indices 8 and 9 against the mixed multiples of 7. A mere lower bound $\ell\ge7$ loses this information.
2. Strengthen (5) by retaining overlaps between different minimal heads in the multiplier sets. For example $h\mathcal M_S$ and $k\mathcal M_S$ have intersection $\operatorname{lcm}(h,k)\mathcal M_S$, and the cutoff for the product value is $p\max(h,k)$. The same pairs that inflate the second moment also force this overlap. Budget both with a common inequality before optimizing the antichain. This would lower the four-prime cutoff without any classification assumptions.
3. For many simple factors the current quotient constant multiplies at each step. The explicit $A_5$ triple rules out a lossless universal inequality. A more focused target is an inequality for the nested unions in (7) simultaneously, where the families on opposite sides have disjoint projections. Any improvement must survive the lifted triple and the mixed partition above.

These are proposed further investigations. No step requiring them is included in Theorems I–III.

