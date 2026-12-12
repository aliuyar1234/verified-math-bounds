# Track 190 — Fuglede for cyclic groups with one repeated prime

**Stage 2 verdict — FULL_PNM_BREAKTHROUGH.** This is a proposed proof. All statements below are proved here. The exact computations are tests of the proof and its consequences. There has been no external refereeing or formal proof checking. No priority claim is needed for the verdict.

The key is a cut through the character matrix. The rank and the operator norm of the resulting submatrices force the two lists of zero orders to match in reverse. At a matched digit, one can keep any one child of each prefix, on both sides independently, and erase the digit. The smaller matrix is still spectral. Two points that could spoil the proposed tiling can always be kept together through every erasure.

## 1. Results

Write \(C_m=\mathbb Z/m\mathbb Z\), with \(C_1\) trivial, and \(\operatorname{ord}_m(x)=m/\gcd(x,m)\) for additive order. Write \(v_p(k)\) for the largest \(a\ge0\) with \(p^a\mid k\), for positive \(k\). All sets in a tiling or spectral pair are nonempty. A tile \(A\) admits a set \(D\) with \(A\oplus D=G\), meaning that each element of \(G\) has exactly one representation as a sum. A spectral pair \(A,B\) consists of sets of the same size \(k\) for which the matrix of characters from \(B\) on \(A\) has mutually orthogonal columns. We call \(B\) a spectrum of \(A\). All columns have squared norm \(k\). The matrix is square, so the rows also have Gram matrix \(kI\).

**Theorem A.** For every prime \(p\), \(n\ge1\) and square-free \(m\) coprime to \(p\), a subset of \(C_{p^n m}\) is spectral if and only if it tiles. Every spectral size divides the order. The complement for the spectral-to-tile direction can be chosen from the spectrum alone, with the factorization fixed.

**Theorem B (prescribed size).** Let \(p\) be prime, \(0\le v\le n\) integers, and \(s,t\) positive integers with \(\gcd(s,t)=\gcd(p,st)=1\). In \(C_{p^n st}\) at size \(p^v s\) the same equivalence and common-complement conclusion hold whenever the largest power of \(2\) dividing \(t\) is less than \(p\). Neither \(s\) nor \(t\) has to be square-free. In particular this covers every odd size of index \(2p^\ell\) for odd prime \(p\), including \(\ell=0\). For every spectral pair in Theorem B the projections of both members past the whole \(C_t\) coordinate are injective and form a spectral pair in \(C_{p^n s}\). This also applies to the \(s,t\) of Theorem A.

Here is the common complement in both theorems. For a fixed digit position the complement either allows all \(p\) digits or only zero. The test for which positions are free uses only character sums of the spectrum. In Theorem A set \(s=\gcd(k,m)\), \(t=m/s\), \(v=v_p(k)\). In the coordinates \(C_{p^n}\times C_s\times C_t\), let \(J=J_p(B)\) be the set of exponents of the pure \(p\)-power zeros of the spectrum, defined below. Then \(|J|=v\) and the complement is
\[
  C_J\times\{0\}\times C_t,\qquad
  C_J=\left\{\sum_{\substack{1\le j\le n\\j\notin J}} c_j p^{n-j}
                        \ \middle|\ 0\le c_j<p\right\}.                 \tag{1}
\]
In particular a complementary set of a different shape is never necessary in the proposed gap. The common choice need not be the only complement.

**Theorem C (a second repeated prime).** Let \(p,q\) be distinct primes with \(p\) odd, \(n,a\ge1\), and \(m\) square-free and prime to \(pq\). Fuglede's equivalence and the common-complement conclusion hold for \(C_{p^n q^a m}\) under the following sufficient conditions.
* For odd \(q\), require \(p>\gcd(2,m)\,q^{a-1}\).
* For \(q=2\), require \(p>2^a\).

For example, this includes every odd \(p^n q^2 m\) with \(p>q\) and the indicated square-free cofactor. The tile-to-spectral implication in Theorem C needs neither inequality. Under the stated inequalities the spectral-to-tile complement has the form (1) with a digit factor for each of \(p,q\), as proved at the end of Section 6.

These are finite cyclic statements. The argument does not resolve general cyclic orders or the real line.

## 2. Elementary tools

### 2.1. Pairing and cyclotomic facts

Write \(\zeta_b=\exp(2\pi i/b)\). In a coprime product with moduli \(b\) and total order \(N\), use reduction modulo \(b\) on the space side and \((N/b)^{-1}\lambda\bmod b\) on the dual side for each \(b>1\). The Chinese remainder idempotents \((N/b)(N/b)^{-1}\), with inverse taken modulo \(b\), sum to \(1\bmod N\). Hence the product of the coordinate pairings is \(\zeta_N^{z\lambda}\). Trivial factors contribute 1. Once in product coordinates, the pairing is symmetric. Regrouping factors can introduce a unit on a dual coordinate, which preserves orders and all pure zero tests. In a cyclic group a character of exact order \(d\) takes a generator to a primitive \(d\)-th root.

For clarity, we recall the polynomial argument behind all zero tests. Define \(\Phi_d\) as the product of \(X-\xi\) over primitive \(d\)-th roots. The factorization \(X^h-1=\prod_{d\mid h}\Phi_d\) and monic division inductively give integer coefficients. Here is the irreducibility argument. Monic rational factors of a monic integer polynomial are integral by the primitive polynomial lemma. Indeed a product of primitive integer polynomials is primitive, since reduction at any prime gives a product of two nonzero polynomials. Clearing denominators and comparing contents and leading coefficients gives the assertion for monic factors. Let \(f\) be a monic irreducible rational factor of \(\Phi_d\), with root \(\xi\). For a prime \(r\nmid d\), if \(\xi^r\) belonged to a different factor \(g\), then \(f\mid g(X^r)\) over the integers. Modulo \(r\) this would give \(\bar f\mid \bar g^r\), so the reductions of \(f,g\) share a nonconstant factor. Their product divides \(X^d-1\), square-free modulo \(r\) by the derivative test. This contradiction proves closure under powering by every such prime. Factoring any positive representative coprime to \(d\) into primes reaches all primitive roots, proving irreducibility. The case \(d=1\) is linear.

Consequently any integral mask vanishing at a character of exact order \(d\) vanishes at all characters of that order. This includes signed masks and multiplicities. For \(\gcd(b,p)=1\) the minimal polynomial of any primitive \(p^j\)-th root over \(\mathbb Q(\zeta_b)\) is
\[
    \Phi_{p^j}=\sum_{t=0}^{p-1} X^{t p^{j-1}} .
\]
Indeed the two roots generate \(\mathbb Q(\zeta_{bp^j})\) by coprimality, and the degree ratio is \(\varphi(bp^j)/\varphi(b)=\varphi(p^j)\) by counting units in the coprime product. This includes \(b=1\). The identical degree argument gives irreducibility of \(\Phi_d\) over \(\mathbb Q(\zeta_b)\) for any \(d\) coprime to \(b\).

In \(C_{p^n}\times C_b\) use the matrix
\[
 H_{(z,x),(w,y)}=\zeta_{p^n}^{zw}\zeta_b^{xy}.                       \tag{2}
\]
Coordinates use the least nonnegative representatives. A prefix of length \(h\) in the first factor means a residue modulo \(p^h\), starting with the low digits. The prefix of length zero is unique. For a set \(B\), write \(B_\beta\) for its subset at a specified prefix, with the length understood. We include empty prefixes.

**Weighted child test.** Assign arbitrary weights in \(\mathbb Q(\zeta_b)\) to the elements of \(B\). Their sum against a primitive \(p^j\)-th root raised to \(w\) vanishes exactly when, at every prefix \(\beta\bmod p^{j-1}\), the weight sums on the \(p\) children \(\beta+t p^{j-1}\bmod p^j\) are equal. Fold the polynomial to degree below \(p^j\) by adding weights in each residue. A multiple of \(\Phi_{p^j}\) of that degree has quotient of degree below \(p^{j-1}\), or is zero. Comparing its disjoint blocks proves both directions. Each parent then gives zero separately, so restriction to any fixed shorter prefix still gives zero.

For two distinct rows whose first-coordinate difference has order \(p^j\), orthogonality gives this test with weights \(\zeta_b^{(x-x')y}\). Interchanging the roles of the rows and columns gives the test on \(A\) with weights \(\zeta_b^{(y-y')x}\) when the column difference has first-coordinate order \(p^j\).

### 2.2. Pure levels and digits

Let \(J_p(B)\subseteq[1,n]\) consist of all \(j\) for which the test holds with weights 1. This is precisely vanishing at pure order \(p^j\). Project to the \(p\)-coordinate counting multiplicities. The distinct irreducible factors \(\Phi_{p^j}\) for \(j\in J_p(B)\) divide that polynomial jointly, by coprimality over the rationals and monic division. At 1 each factor has value \(p\), so
\[
                          |J_p(B)|\le v_p(k).                       \tag{3}
\]
For two distinct elements of \(C_{p^n}\), a first differing digit at place \(n-j\), numbered from zero, means their difference has order \(p^j\). This only uses divisibility by \(p^{n-j}\) and failure of divisibility by \(p^{n-j+1}\), which are unchanged by wraparound.

If a set of first coordinates has all distinct-point difference orders indexed by \(J\), recording the digits at \(n-j\) for \(j\in J\) is injective. Its size is at most \(p^{|J|}\). At equality it tiles with \(C_J\) in (1), since the nonzero difference orders of \(C_J\) are disjoint from the allowed orders and the sizes multiply to \(p^n\). In a spectral pair this bound applies to \(A\) at each fixed \(x\), using \(J=J_p(B)\). Inside a prefix of length \(h\) it gives at most \(p^{|J\cap[1,n-h]|}\) points at that \(x\). The column bound uses \(J_p(A)\) at each fixed \(y\). These statements allow empty and full \(J\), \(p=2\), and an interval with no levels.

We will repeatedly use two elementary tiling facts. If a quotient is injective on a set and its image tiles, the full inverse image of the image complement works. The projected sum determines the original first summand by injectivity and subtraction then gives the second. Also two sets of product size \(|G|\) tile together exactly when they have no common nonzero difference. This follows by rewriting equality of two sums as equality of two differences.

### 2.3. Removing an unused odd prime power

**Lemma 1.** If \(n\ge1\), \(p\) is an odd prime and \(p\nmid bk\), a spectral pair of size \(k\) in (2) projects injectively on both sides to a spectral pair in \(C_b\).

We give the full Gram argument used in Stage 1. Put \(h=p^{n-1}\), and write a column coordinate \(w=g+ht\) with \(0\le g<h\), \(0\le t<p\). Fix \(g\). For each \(t\) strip the first-coordinate phase from its group of columns. This is a unitary row scaling within that group. The resulting matrix \(W_t\) has entries \(\zeta_b^{xy}\) and \(W_t^*W_t=kI\). Thus \(Q_t=W_tW_t^*\) satisfies \(Q_t^2=kQ_t\), also for an empty group. Block the rows by \(z\bmod p\). On different blocks the difference has order \(p^n\) in the first coordinate, so the weighted child test makes every off-block entry of \(Q_t\) independent of \(t\). Write \(Q_t=D_t+E\) with \(D_t\) block diagonal and \(E\) zero on the diagonal blocks.

Put \(S=\sum_tD_t\). The columns at this \(g\), with their common row phase \(\zeta_{p^n}^{zg}\) removed, have row Gram \(S\). Within blocks the residual twists cancel in the inner product. Between blocks the common entry of \(E\) is multiplied in the sum by \(\sum_t\zeta_p^{(z-z')t}=0\). Hence \(S^2=kS\). If a vector \(u\) is in \(\ker S\) and supported in one block, then \(\sum_t\|W_t^*u\|^2=u^*Su=0\). Each \(Q_tu=0\), and its component outside that block gives \(Eu=0\). Such vectors span the kernel. Since \(S/k\) is the orthogonal projection onto its range and \(E=E^*\), this gives \(ES=SE=kE\).

Summing \(Q_t^2=kQ_t\) and taking off-block entries now yields
\[
       p(E^2)_{uv}=k(p-2)E_{uv} \quad\text{for different blocks}.     \tag{4}
\]
In \(R=\mathbb Z[\zeta_b]\), if the entries of \(E\) lie in \(p^l R\), the left side belongs to \(p^{2l+1}R\). Since \(\gcd(k(p-2),p)=1\), integer Bézout with \(p^{2l+1}\) puts every entry of \(E\) in that latter ideal. Starting at \(l=0\) gives unbounded exponents. The powers \(1,\zeta_b,\ldots,\zeta_b^{\varphi(b)-1}\) are a free integral basis of this ring as an abelian group by monic reduction and independence, so the intersection is zero. Hence \(E=0\).

Now replace \(z\) by \(\lfloor z/p\rfloor\) and \(w\) by \(g\), using modulus \(h\). For rows in the same old block the old first-coordinate difference is \(p\) times the new one and the inner product is unchanged. For rows in different blocks every partial sum over a fixed \(g,t\) is zero by \(E=0\), and the new phase is constant within that group. The new square matrix has row Gram \(kI\). It has no repeated rows or columns, so the maps on the two sets are injective. Iteration deletes the first coordinate. Only the final deletion needs to be a quotient map. \(\square\)

## 3. Matching the two lists of levels

Throughout Sections 3 and 4 assume that \(n\ge0\), \(p\) is an odd prime, \(\gcd(b,p)=1\), and (2) is a spectral pair with
\[
           k=p^v c,\qquad p\nmid c,\qquad b<pc.                    \tag{5}
\]
No divisibility of \(b\) by \(c\) is assumed. Write \(I=J_p(A)\) and \(J=J_p(B)\). By (3) and the bounds on the \(b\) fibers on each side,
\[
           p^v c\le b p^{|J|},\qquad p^v c\le b p^{|I|}.
\]
Thus \(|I|=|J|=v\le n\). In the parity case \(b=2s,\ c=s\), (5) holds even at \(p=3\).

**Lemma 2 (complementary cuts).** At a row prefix \(\alpha\) of length \(h\) and a column prefix \(\beta\) of length \(n-h\), the submatrix \(H_{\alpha\beta}\) has row Gram squaring to \(k\) times itself and
\[
         \operatorname{rank} H_{\alpha\beta}
                      = |A_\alpha|\,|B_\beta|/k.                   \tag{6}
\]
If both classes are nonempty its squared operator norm is \(k\).

Indeed rows in different length-\(h\) classes have first-coordinate difference of order \(p^j\) with \(j\ge n-h+1\). Their inner product restricted to \(B_\beta\) is zero by the last assertion of the weighted child test. Thus the row Gram of all columns in \(B_\beta\) is block diagonal in \(\alpha\). Its square is \(k\) times itself by column orthogonality. Each diagonal block inherits that identity. The trace of the block is \(|A_\alpha||B_\beta|\), proving (6) and the norm assertion. For \(h=0\) the block decomposition has one block. For \(h=n\) it uses all columns. \(\square\)

**Lemma 3 (reflection).** One has
\[
       i\in I\quad\Longleftrightarrow\quad n+1-i\in J.               \tag{7}
\]

Set \(a_h=|I\cap[1,h]|\) and \(d_h=|J\cap[1,n-h]|\). The minimum of the \(p\)-valuations of the nonempty row prefix sizes at length \(h\) is \(v-a_h\). In fact it starts at \(v\), never increases because each parent size is a sum of its child sizes, and decreases by exactly one at each level in \(I\) by the equal-child test. There are \(v\) such levels and the minimum cannot become negative. Applying this same argument to the column counts from length 0 through \(n-h\) gives minimum \(v-d_h\) at that length. Choose a row class and a column class realizing the two minima independently. Equation (6) is integral, so
\[
                    v\le(v-a_h)+(v-d_h),\qquad a_h+d_h\le v.        \tag{8}
\]

For the other inequality note that on this rectangle
\(zw\equiv z\beta+\alpha w-\alpha\beta\bmod p^n\).
Up to unitary row and column scalings the rectangle is just the matrix \((\zeta_b^{xy})\) with repetitions of rows and columns. If the respective largest multiplicities of any \(x,y\) are \(M_A,M_B\), the squared norm is at most \(b M_A M_B\). Indeed the full Fourier matrix on \(C_b\) has squared norm \(b\) by the geometric series, and a coordinate selection with repetitions has squared norm its largest multiplicity by summing squared entries of the selected vector. The adjoint selection on the column side has the same norm. The prefix digit bounds give \(M_A\le p^{d_h}\) and \(M_B\le p^{a_h}\). For a nonempty rectangle,
\[
                 p^v c=k\le b p^{a_h+d_h}.
\]
By (5) this forces \(a_h+d_h\ge v\). Equality holds in (8) at every \(h\). Taking consecutive differences proves (7). \(\square\)

## 4. Erasing a matched digit

### 4.1. A local matrix identity

**Lemma 4.** Let \(p\ge3\), \(k>0\). Suppose \(Q_t=D_t+E\), \(0\le t<p\), are Hermitian matrices with \(Q_t^2=kQ_t\), where \(D_t\) is block diagonal and \(E\) is common to all \(t\) and zero on the diagonal blocks. If
\[
        \sum_t D_t\le kI,\qquad \|D_t\|<k\ \text{for all }t,         \tag{9}
\]
then all \(Q_t\) coincide. The matrix inequality means the difference is positive semidefinite.

Each \(Q_t\) is positive semidefinite, as are its diagonal blocks. In the block diagonal part of the quadratic identity,
\[
                kD_t-D_t^2=\operatorname{blockdiag}(E^2)=Z.          \tag{10}
\]
In particular every \(D_t\) commutes with the common \(Z\). Suppose \(D_t u=\lambda u\) for a unit vector and \(k/2\le\lambda<k\). Then \(Zu=\lambda(k-\lambda)u\). On that eigenspace of \(Z\), each \(D_{t'}\) is Hermitian with eigenvalues in \(\{\lambda,k-\lambda\}\) by (10). It follows that
\[
  \left\langle u,\sum_{t'}D_{t'}u\right\rangle
         \ge \lambda+(p-1)(k-\lambda)=k+(p-2)(k-\lambda)>k,
\]
contradicting (9). Hence all eigenvalues of each \(D_t\) lie in \([0,k/2)\). On that interval the function \(x\mapsto kx-x^2\) is strictly increasing, so on each eigenspace of \(Z\) all \(D_t\) are the same scalar. This proves the claim without any initial assumption that the \(D_t\) commute with each other. \(\square\)

### 4.2. Applying the strict norm bound

Fix \(j\in J\), \(i=n+1-j\in I\), and prefixes \(\alpha,\beta\) of lengths \(i-1,j-1\). Write their children as \(\alpha_u=\alpha+up^{i-1}\), \(\beta_t=\beta+tp^{j-1}\), at lengths \(i,j\). Put
\[
       W_t=(\zeta_b^{xy})_{(z,x)\in A_\alpha,\,(w,y)\in B_{\beta_t}},
       \qquad Q_t=W_tW_t^* .
\]

**Lemma 5.** The \(Q_t\) are identical, including their entries within each \(A_{\alpha_u}\).

The lengths \(i-1,j\) add to \(n\), so the row and column phase separation of Lemma 3 and the Gram statement of Lemma 2 give \(Q_t^2=kQ_t\). In different row children the first-coordinate difference has order precisely \(p^j\). The weighted child test gives common off-block entries in \(Q_t\). Write \(Q_t=D_t+E\) as in Lemma 4.

For any \(u\), restrict to \(A_{\alpha_u}\) and take all columns of \(B_\beta\). The lengths \(i,j-1\) also add to \(n\), so after stripping phases this matrix has squared norm at most \(k\). Its row Gram is exactly the \(u\)-block of \(\sum_tD_t\). This proves the first inequality of (9) with a single choice of row scaling for the union of the children.

For a fixed \(u,t\) the stripped matrix on \(A_{\alpha_u}\times B_{\beta_t}\) has multiplicities bounded by \(p^{d_i}\) and \(p^{a_{i-1}}\). Here \(d_i=d_{i-1}-1\) because \(j\in J\). By Lemma 3 their product is at most \(p^{v-1}\). The Fourier norm estimate now gives
\[
             \|D_t\|\le b p^{v-1}<p^v c=k.                         \tag{11}
\]
For an explicit phase check on the child pair, \(zw\equiv z\beta+\alpha w-\alpha\beta+p^{n-1}ut\bmod p^n\). The last term contributes a constant on this pair. In particular (11) concerns the stripped matrix itself. Lemma 4 proves the assertion. \(\square\)

### 4.3. Independent choices of children

**Lemma 6 (erasure).** Choose one child of every row prefix of length \(i-1\) and one child of every column prefix of length \(j-1\). The choices can vary by prefix and the two families of choices are independent. Retain all the points of the chosen children. Erase digit \(i-1\) of each retained row and digit \(j-1\) of each retained column, leaving the \(C_b\)-coordinates unchanged. The result is a spectral pair of size \(k/p\) in \(C_{p^{n-1}}\times C_b\). Its column zero levels are
\[
                     J'=(J\cap[1,j-1])\ \cup\
                                 \{d-1:d\in J,\ d>j\}.             \tag{12}
\]
The row levels obey the formula with \(I,i\).

For place \(l\) the erasing map is
\[
         e_l(z)=(z\bmod p^l)+p^l\lfloor z/p^{l+1}\rfloor .
\]
On retained points it is injective because the prefix determines the erased digit. Pure zeros \(i\in I,j\in J\) give equal child counts at every parent, so both new cardinalities are \(k/p\).

Take two distinct retained rows. If their prefixes \(\alpha\) agree, both have the same chosen next digit. Their original first-coordinate difference \(\delta\) is divisible by \(p^i\), and their new difference is \(\delta/p\). Its character on the new first coordinate agrees with the old one on corresponding columns since both depend only on \(w\bmod p^{j-1}\), left unchanged by column erasure. In each \(\beta\) the old first-coordinate phase is constant, and Lemma 5 makes the other-coordinate sums equal for all \(t\). Explicitly the contribution of the chosen child to the new inner product is
\[
  \zeta_{p^n}^{\delta\beta} (Q_t)_{(z,x),(z',x')}
   =\frac{1}{p}\sum_{a=0}^{p-1}
         \zeta_{p^n}^{\delta\beta}(Q_a)_{(z,x),(z',x')}.
\] Keeping one child therefore divides the whole inner product by \(p\), giving zero. This includes \(\delta=0\).

If their prefixes differ, the old first-coordinate order was \(p^d\) with \(d>j\). The first differing place survives unchanged and the new order is \(p^{d-1}\). The old weighted child test at level \(d\) used weights \(\zeta_b^{(x-x')y}\). Any new column prefix of length \(d-2\) uniquely reconstructs an old prefix of length \(d-1\) by inserting the prescribed digit at place \(j-1\). This is possible even for \(d=j+1\), when the new prefix has length exactly \(j-1\). Its \(p\) new children receive precisely the weights on the corresponding \(p\) old children, since all points in that reconstructed prefix were retained. Thus the child test holds at level \(d-1\). It gives zero for every primitive root of that order, including the actual new row character. This argument needs no equality between the old and new primitive roots.

This proves row orthogonality and hence spectrality. For a pure zero below the erased level, every relevant count is divided by \(p\), since it is a sum over complete parents of the erased digit. For a pure zero above it the prefix insertion argument preserves the child equalities one level lower. These give \(v-1\) distinct levels on each side, all possible by (3). This proves (12) and the asserted row formula. \(\square\)

### 4.4. Keeping both points of a possible collision

**Proposition 7 (transfer of a common complement).** Under (5), fix the column choices once and for all, for example always choosing child 0 and erasing levels in decreasing order of the current column level. After \(v\) erasures and deleting the residual \(p\)-power by Lemma 1, the resulting spectrum \(B_0\subseteq C_b\) has size \(c\) and depends only on \(B\). If a set \(D\) complements every set with spectrum \(B_0\) in \(C_b\), then \(C_J\times D\) complements every \(A\) with spectrum \(B\).

At each step \(b,c\) are unchanged, so (5) persists. If \(n-v=0\) there is no residual factor to delete. Otherwise Lemma 1 applies since \(p\nmid bc\). When \(v=0\) only this last step is needed.

Now suppose two distinct rows have equal first coordinates or a first-coordinate difference of order \(p^d\) with \(d\notin J\). At an erased row digit the two points either have different parents, in which case both required children can be chosen independently, or they have the same parent and the same digit. Different digits at the same parent would give exactly the excluded matched order \(p^j\) with \(j\in J\). After erasure, equality of first coordinates persists, an order below \(j\) is unchanged and an order above \(j\) decreases one level. By (12) a forbidden level remains forbidden. Thus both points can be kept through every step, for the fixed column choices. They project to distinct elements of one set with spectrum \(B_0\) by injectivity at the last step. Their \(C_b\)-difference therefore cannot belong to \(D-D\).

A collision with \(C_J\times D\) would have exactly the first-coordinate property just considered and a second-coordinate difference in \(D-D\). This is impossible. The complementary product size is \(p^{n-v} b/c\), giving unique sums. The choices of row children can depend on the pair of points under consideration, because the spectrum \(B_0\) and \(D\) remain fixed. \(\square\)

## 5. Spectral sets in the stated families

### 5.1. Size and the common digit complement

For Theorem A put \(s=\gcd(k,m),\ t=m/s,\ v=v_p(k)\). Since \(m\) is square-free, no prime of \(t\) divides \(k\). Remove its odd primes by Lemma 1, applied with each such prime in place of \(p\). The spectral pair now lies in
\[
           C_{p^n}\times C_s\times C_\epsilon,\qquad
           \epsilon=\gcd(2,t).
\]
Pure \(p\)-order zeros are unchanged because the deleted factors were ignored and the projection was injective. Since \(s\mid k\) and \(p\nmid s\), the fiber bound and (3) give
\[
                sp^v\mid k,\qquad k\le\epsilon s p^{\min(n,v)}.
\]
If \(v>n\), then \(p^{v-n}\le\epsilon\), impossible since \(\epsilon=1\) or else \(p\) is odd and \(\epsilon=2\). Thus \(k/(sp^v)\le\epsilon\). In the case \(\epsilon=2\) the quotient is odd. It follows that \(k=sp^v\mid p^n m\), even if divisibility was initially unknown.

For Theorem B the size is given. Every odd prime power dividing \(t\) can be removed in full by Lemma 1. The remaining group has the same displayed form with \(\epsilon=2^{v_2(t)}<p\).

If \(\epsilon=1\), the \(s\) fibers have upper bounds \(p^{|J|}\le p^v\) and total \(sp^v\). Thus \(|J|=v\), every fiber attains its bound, and Section 2.2 gives the complement \(C_J\times\{0\}\). This handles \(p=2\).

If \(\epsilon>1\), apply Proposition 7 with \(b=s\epsilon,\ c=s\), so \(p\) is odd and \(b<pc\). In the final group \(C_s\times C_\epsilon\) every spectral set of size \(s\) projects injectively onto \(C_s\). Two distinct points over the same \(s\)-coordinate would force a pure zero of order a positive power of 2 in a spectrum of odd size, contrary to (3) at the prime 2. Each image fills \(C_s\), giving the common complement \(\{0\}\times C_\epsilon\). Proposition 7 therefore supplies the desired product. Lifting through the removed odd factors gives (1) in both theorems.

In particular, at every \(x\in C_s\) the projected first coordinates are distinct for the points over \(x\) and their distinct-point orders are indexed by \(J\). For \(\epsilon>1\) this follows directly from the two-point argument in Proposition 7, since the final projection to \(C_s\) was injective. For \(\epsilon=1\) it was the original fiber bound. Summing over \(x\) shows that each such fiber has exactly \(p^v\) points. These statements also hold for the columns, interchanging \(A,B\) in the spectral pair.

**Common versus unique.** In \(C_{27}\times C_s\times C_2\) take \(s=5\) or \(35\) and
\[
  B=\{(w,y,0):0\le w<3,\ y\in C_s\},\qquad
  A_f=\{(9u+f(x),x,0):0\le u<3,\ x\in C_s\}.
\]
For every function \(f:C_s\to C_{27}\), \(B\) is a spectrum of \(A_f\). Different \(x\)'s give cancellation over \(y\), and equal \(x\)'s on distinct rows give cancellation over \(w\). All these sets tile with (1), here \(\{0,\ldots,8\}\times\{0\}\times C_2\). The additional set \(D=\{(c,-c,e):0\le c<9,\ e\in C_2\}\) complements \(A_0\), because the first coordinate modulo 9 fixes \(c\), and then all summands are determined. For \(f(0)=1,\ f(x)=0\) elsewhere, it fails. Indeed \((1,0,0)+(0,0,0)=(0,1,0)+(1,-1,0)\) gives two representations in \(A_f+D\).

### 5.2. Spectrality survives projection past the unused factors

Delete the odd prime powers of \(t\) by Lemma 1. If \(\epsilon=1\) this proves the projection assertion. Otherwise write each row as \((z,x,e)\), with \(x\in C_s\), \(e\in C_\epsilon\), and columns as \((w,y,f)\). Here \(\epsilon\) is a power of 2 with \(2\le\epsilon<p\), and \(s,p,k\) are odd. Projection past \(C_\epsilon\) is injective on both sides by the pure 2-power test. We prove projected orthogonality first by induction on \(n\) for \(v=0\), then by induction on \(v\) for all \(n\ge v\).

We work in the product coordinates throughout. If both original integer labels are instead reduced modulo \(p^n s\), the quotient's dual coordinates of a column are the retained dual coordinates multiplied by the unit \(t\). Multiplication of the dual label by this unit applies the same cyclotomic automorphism to each term, preserving zero sums.

When \(v=0\), both members project bijectively to \(C_s\) by Section 5.1. For \(n=0\) the projected matrix is the full Fourier matrix on \(C_s\). Otherwise write \(z=z(x)\) for the row coordinate, and let
\[
        L=\{u\in C_s:z(x+u)\equiv z(x)\pmod p
                                  \text{ for every } x\in C_s\}.
\]
It is a subgroup. For \(u\notin L\) choose a pair above \(x+u,x\) with different low digits. In the first step of Lemma 1, \(E=0\) for every \(g\). Hence for **each** fixed full column label \(w\), the sum over columns at \(w\) of \(\zeta_s^{uy}\zeta_\epsilon^{(e-e')f}\) is zero, where \(e,e'\) are the chosen row coordinates in \(C_\epsilon\).

Let \(U_w(X)\) have coefficient 1 at each \(y\) with that column label and 0 elsewhere. For each \(u\notin L\) the version with weights \(\zeta_\epsilon^{(e-e')f}\) vanishes at \(\zeta_s^u\). If its order is \(d\), irreducibility over \(\mathbb Q(\zeta_\epsilon)\) and monic division give divisibility by \(\Phi_d\) in \(\mathbb Z[\zeta_\epsilon][X]\). The map to \(\mathbb F_2\) sending \(\zeta_\epsilon\) to 1 is well defined since \(\Phi_\epsilon(1)=2\). It sends every such weighted mask to the same binary mask. Hence the reduction of \(U_w\) is divisible by the reduced \(\Phi_d\) for every \(d\mid s\) with \(d\nmid |L|\), since a cyclic subgroup of size \(|L|\) contains exactly the elements whose orders divide \(|L|\). The polynomial \(X^s-1\) is square-free in characteristic 2 because \(s\) is odd. Consequently the factors divide jointly and their product is
\[
                 \frac{X^s-1}{X^{|L|}-1}.
\]
The quotient of the mask by this product has degree below \(|L|\) or is zero. Its copies in the successive blocks agree modulo 2, hence over the integers because \(U_w\) is binary. Thus the **unsigned** sum at each \(u\notin L\) is also zero, separately at every \(w\). This handles all rows in different low-digit blocks. For rows in the same block erase one digit as in Lemma 1. The resulting pair is spectral with \(v=0\) and exponent \(n-1\). Its projected inner product is zero by induction, and agrees with the old projected inner product within the old block. This proves the base for all \(n\).

Let \(v>0\). In each projected column fiber over \(y\) there are \(p^v\) points, and the allowed first differing places are \(j-1\) for \(j\in J\) by (7) and Section 5.1. All patterns there occur exactly once by the digit bound. Two points agreeing in the earlier recorded digits agree in the whole earlier prefix, since a first discrepancy at any other place is forbidden. Hence at every \(j\in J\) its \(p\) children have equal counts in that fiber. This gives the projected row orthogonality immediately if the row first-coordinate difference has order indexed by \(J\), by the child test separately at every \(y\).

For any other row pair choose \(j\in J\) and retain both rows as in Proposition 7. Lemma 6 permits every column choice, and induction gives projected orthogonality for each compressed pair. If the first-coordinate difference is zero or its order is \(p^d\) with \(d<j\), the first-coordinate phases agree on corresponding columns before and after erasure. Sum the \(p\) compressed inner products obtained by choosing the same \(t\) at all column parents, once for each \(t\). This counts every original column exactly once and gives zero. If \(d>j\), fix any old column prefix of length \(d-1\) and choose \(t\) so it survives. The compressed weighted child test at \(d-1\), now with unsigned weights \(\zeta_s^{(x-x')y}\), gives equal child sums at that old prefix by insertion. Doing this for every such prefix proves the original unsigned child test at \(d\). This concludes the induction.

In particular, when \(\epsilon=2\) the off-block \(E\) of the parity pencil vanishes here. Indeed the original cross-parity inner product is the difference of the two bit-group contributions, whereas the projected one is their sum, and both are zero.

### 5.3. Two repeated primes

For Theorem C, if \(p\nmid k\), delete \(p^n\) by Lemma 1 and use Theorem A for \(q^a m\), lifting its common complement. If \(q\) is odd and \(q\nmid k\), delete \(q^a\) and use Theorem A for \(p^n m\). In all remaining cases put \(s=\gcd(k,m)\). Delete all odd primes of \(m/s\) by Lemma 1 and let \(\epsilon=\gcd(2,m/s)\). Now
\[
       b=q^a s\epsilon,\qquad c=k/p^{v_p(k)},\qquad s\mid c .
\]
For \(q\) odd we have \(qs\mid c\), and \(b/c\le q^{a-1}\gcd(2,m)<p\). For \(q=2\) the cofactor \(m\) is odd, so \(b/c\le 2^a<p\) even if \(k\) is odd. Proposition 7 reduces to a genuine spectral pair of size \(c\) in \(C_b\), to which Theorem A applies because \(s\epsilon\) is square-free and prime to \(q\). Its common complement passes back through Proposition 7 and the initial quotient lifts. This proves the forward implication without guessing the prime factors of \(k\).

## 6. Every tile in the three statements is spectral

**Dilation.** If \(U\oplus V=C_N\) and a prime \(r\) does not divide \(|U|\), then \(rU\oplus V=C_N\), with dilation injective on \(U\). Write \(U(X),V(X)\) for their indicator polynomials and \(T=1+\cdots+X^{N-1}\) in the group ring with \(X^N=1\). Modulo \(r\),
\[
 U(X^r)V(X)=U(X)^r V(X)=U(X)^{r-1}T=|U|^{r-1}T=T .
\]
The last equality follows from multiplication by a unit permuting the nonzero classes modulo \(r\). Before reduction the coefficients are nonnegative integers of sum \(N\), each congruent to 1, so all are 1. This also excludes repeated dilated points. Iteration permits every unit modulo \(N\), since the size divides \(N\) and a positive unit representative factors into primes coprime to \(N\).

For a tiling, the two masks multiply to zero at each nontrivial character by summing over the whole group. On a prime-power factor \(r^l\) the pure levels of the two sets therefore partition \([1,l]\). Indeed (3) bounds the two counts by the two valuations of their sizes, which sum to \(l\), so every level is covered exactly once and both upper bounds are attained.

**A group with at most two distinct prime factors.** We prove an additional fact for \(G=C_{p^n}\times C_{q^a}\) with distinct primes, allowing either exponent to be zero. In any tiling \(F\oplus H=G\), the mask of \(F\) vanishes at every nontrivial character whose nontrivial component orders all belong to its own lists of pure zeros.

Proceed by induction on the sum of the exponents. The trivial group has nothing to check. The two sets cannot both have a difference of full order. A unit sends any one generator to any other and dilating the first set by that unit would break unique sums. Thus one set has no generator difference. With one prime present all its elements agree modulo that prime. With two present reduce modulo \(p\) and \(q\). Every two points share a first or a second residue. If two first residues differ, those points have the same second residue, and any point with a different second residue would have to agree with both first residues. Hence one residue is constant throughout the set.

Call the corresponding prime \(r\), and translate that set so its \(r\)-coordinate is a multiple of \(r\). Translations preserve zeros and the tiling property. Removing the fixed low digit identifies it with a set in the smaller group having one fewer \(r\)-digit. For each low residue of the opposite set, removing that residue and dividing its remaining \(r\)-coordinate by \(r\) gives a fiber tiling this smaller group with the fixed set. This follows by fixing the low residue of the target sum. All fibers are nonempty and of equal size.

If the fixed set is \(F\), it has no pure zero at level 1 of \(r\). Its zeros above level 1 descend one level on division, and the other prime's levels are unchanged, directly by evaluating characters. Any character in the claimed list therefore restricts to a nontrivial one covered by induction on the smaller \(F\).

If the fixed set is \(H\), its descended pure zeros obey the same shift just proved for a fixed set. The partition of pure levels then implies that each smaller fiber of \(F\) has all of \(F\)'s other-prime levels and the \(r\)-levels of \(F\) above 1 shifted down by one. For a character in the claimed list, restriction to the smaller group either remains nontrivial, in which case every fiber sum is zero by induction up to its scalar phase, or becomes trivial. The latter case is a pure order \(r\) character and its sum vanishes by the equal fiber sizes. This proves the assertion.

It follows that a spectrum for \(F\) is the product over the present primes \(r\) of the digit sets
\[
       \left\{\sum_{j\in J_r(F)} b_j r^{l-j}:0\le b_j<r\right\},
       \quad r^l\text{ the corresponding factor}.                  \tag{13}
\]
Its size is \(|F|\) by the partition counts. Every nonzero difference has the required component orders by the first differing digits. For a fixed tiling partner \(H\) the spectrum is common to all such \(F\), because the partition specifies their lists.

**Returning to the given orders.** Write the group as \(G\times C_s\times C_t\), with \(G\) a one- or two-prime group as above, all three orders pairwise coprime. For Theorems A and C assign each prime of the square-free remaining factor to \(s\) or \(t\) according as it divides \(|A|\) or its tiling partner's size. For Theorem B take the prescribed \(s,t\). If \(A\oplus D\) is the group then \(|A|=fs,\ |D|=ht,\ fh=|G|\). Dilate \(A\) by \(t\) and \(D\) by \(s\), applying the dilation argument once for each prime factor with multiplicity. These operations are by units on \(G\), and by units on the retained side coordinates. The dilated \(A\) has zero last coordinate, the dilated \(D\) zero middle coordinate. The original projection of \(A\) to \(G\times C_s\) is injective because its dilation is.

For every \(x\in C_s,y\in C_t\) the respective \(G\)-fibers \(F_x,H_y\) of the dilated sets tile \(G\) together, by unique sums with these two coordinates fixed. None is empty. Fix \(y=0\) to see all \(|F_x|\) equal, hence equal to \(f\), and then all \(|H_y|=h\). Formula (13) provides a common spectrum \(\Lambda\) for all \(F_x\) from \(H_0\). Undoing the unit scalings on \(G\) preserves the component orders and the zero conditions, and multiplication by \(t\) on \(C_s\) just permutes the fibers. Thus in product dual coordinates
\[
                       \Lambda\times C_s\times\{0\}
\]
is a spectrum for the original \(A\). A difference nonzero on \(G\) gives zero within each fiber. A difference only on \(C_s\) gives zero by equal sizes and the geometric series. The cardinality is \(fs\). This also covers \(s=1,\ t=1\) and trivial digit sets. It completes all three equivalences. \(\square\)

### Explicit form for Theorem C

Write \(s=\gcd(k,m),\ t=m/s\) in Theorem C. For \(r=p,q\) use \(C_{J_r(B)}\) as in (1), with the corresponding prime and exponent. The common complement is
\[
               C_{J_p(B)}\times C_{J_q(B)}\times\{0\}\times C_t.    \tag{14}
\]
If one repeated factor was deleted in full by Lemma 1, its prime is absent from the size, so its zero list is empty by (3). Its digit factor is the whole deleted group. Theorem A gives the other digit factor.

In the reduction of Section 5.3 that uses Proposition 7, fix the choices on both sides, producing a pair \(A_0,B_0\) in \(C_b\). The complement constructed there uses \(J_q(B_0)\) for the \(q\)-digit factor. To see that this is precisely \(J_q(B)\), take the complement \(D_0\) from Theorem A for all sets with spectrum \(A_0\). In particular \(B_0\oplus D_0=C_b\). Apply Proposition 7 with roles interchanged, now fixing the choices leading to \(A_0\). It gives a tiling of the set on the \(B\) side with \(C_{J_p(A)}\times D_0\) before lifting through the initially deleted odd factors. The pure \(q\)-levels of this product complement, also after lifting, are exactly those of \(D_0\), since the extra factors just multiply the \(q\)-mask by positive integers. The pure-level partition for the two tilings forces \(J_q(B)=J_q(B_0)\). This proves (14).

The reverse proof also gives a check on the structure of the original tiles in all three theorems. All prime-power levels belonging to \(s\) occur, none belonging to \(t\) occur, and for each prime of the core \(G\) the pure levels of the whole tile are those of any one dilated fiber. Indeed equal sizes give all nontrivial zeros on \(C_s\), and the common pure zeros on \(G\) already attain the valuation bounds. Every nontrivial product of these allowed component orders gives a zero on the whole tile by the same fiber summation as in (13). This mixed-zero conclusion was derived only after proving the tilings.

## 7. Stage 1 referee audit log

I checked the mathematical claims in Sections 2–7 of the [archived report](/Users/user/Developer/math/190-fuglede-conjecture-r1-zn/R1_REPORT.md) separately from the erasure proof. It credits the unused-prime method to Tan–Zhang, its prime-power version to Hexagon and the dilation argument to Tijdeman and Coven–Meyerowitz. These are attributions from that archive. The proofs above are included in full. I found no fatal error in those claims. The following records the checks, the points needing care and the changes in the presentation. The literature survey in Stage 1 is outside this proof audit.

### 7.1. Stage 1 §2

* The inverse in the dual coordinates is in the right direction. For a product-coordinate column \((w,y)\), its inverse dual CRT map is \(bw+p^ny\bmod p^n b\). Reducing this label as a space label would give units \(b,p^n\) on the two coordinates. Section 2.1 distinguishes these maps explicitly.
* A character may be imprimitive for the ambient group. Its value at a generator is primitive for its **own** order. The monic divisibility argument applies to the actual mask with multiplicity, including integer signs. The distinct pure factors give the valuation bound in one direction only.
* A first discrepancy determines divisibility of the integer difference, including a negative difference and a change of representatives. Recording the indicated digits is injective even when unrecorded digits depend on earlier ones. With no recorded place the bound is 1 and the complement the whole factor. With all places recorded the complement is \(\{0\}\). Prefixes, \(p=2\) and \(n=1\) require no extra convention beyond an empty sum being zero.
* The lifting step uses injectivity on the summand being lifted. A non-injective projection of a multiset would not suffice.

### 7.2. Stage 1 §3

* Removing phases is a row scaling separately for each fixed column label. Applying different row scalings to different groups does not automatically preserve cross-group orthogonality. For the larger group at a fixed \(g\) only the common \(g\)-phase is stripped when computing \(S\). Lemma 1 gives both computations.
* Off-block constancy uses exact order \(p^n\) and the extension degree in Section 2.1. A zero polynomial gives all coefficients zero. Repeated \(x\) or \(y\) labels before deletion are allowed. A missing row block is harmless. An empty column child makes its Gram zero and forces the common off-block entries zero.
* The kernel argument applies first to vectors supported on one block. The equality of quadratic forms there uses the zero diagonal blocks of \(E\). Block diagonality of \(S\) gives spanning of the full kernel. Taking adjoints gives both products with \(S\). In the sum of the quadratic identities the cross term is \(SE+ES=2kE\), giving exactly the sign and factor \(k(p-2)\) in (4).
* The divisibility iteration concerns \(E\) only. Products put \(E^2\) in the doubled ideal exponent, multiplication by \(p\) adds one, and integer Bézout cancels \(k(p-2)\). Freeness of the power basis suffices. No assertion about prime ideals above \(p\) is used.
* Representatives in one old block have difference exactly \(p\) times the difference of their floors. Across blocks, constancy of the new phase in each old column group suffices because the corresponding partial sum was zero. Invertibility of the new square matrix excludes all collisions. For \(n=1\) the new modulus is 1. For \(b=1\) the ring is \(\mathbb Z\). For \(k=1\) the assertions just describe singletons.
* At prime 2 with one binary digit, \(S=kI\), \(D_1=kI-D_0\), \(D_0^2+E^2=kD_0\) and \(D_0E+ED_0=kE\), where \(E\) has the two off-diagonal blocks \(F,F^*\). Thus \(E^2\) has diagonal blocks \(FF^*,F^*F\). Equation (4) gives no restriction there. The Stage 1 example at 2 has **even** size. It does not demonstrate a nonzero \(E\) for an odd spectral size. Even the abstract odd-\(k\) identities permit \(k=5,\ D_0=\operatorname{diag}(1,4),\ D_1=\operatorname{diag}(4,1),\ F=(2)\). This is only a matrix example. Section 5.2 proves \(E=0\) for the actual odd pairs at issue by using their other coordinates.

### 7.3. Stage 1 §4

* Put \(P=p^n,\ M=Ps\). Both odd projections are injective because a collision would force a sum of an odd number of signs to vanish. For a product-coordinate column \((w,y)\) let \(z\) be its **spatial** CRT packing modulo \(M\), so \(z\bmod P=w,\ z\bmod s=y\). A row difference \((u,h)\) contributes
\[
       \zeta_P^{uw}\zeta_s^{hy}=(\zeta_M^{su+Ph})^z .
\]
The root has exact order \(\operatorname{ord}_P(u)\operatorname{ord}_s(h)\), since the moduli are coprime. The binary row difference selects \(U\) or \(V\) with exactly the archived signs, including for nonunit \(u,h\). This removes any ambiguity about repacking a dual label.
* Each order can select a different sign mask. Reduction modulo 2 gives the same polynomial. The derivative of \(X^M-1\) is \(X^{M-1}\) in characteristic 2, so the reductions of its distinct cyclotomic factors are pairwise coprime. For all orders \(p^j d\) with \(j\ge i,\ d\mid s\), the product is \((X^M-1)/(X^L-1)\), \(L=p^{i-1}s\). Division of the binary mask yields equal length-\(L\) blocks as in Section 5.2. The subgroup generated by \(L\) has order \(p^{n-i+1}\), and a pure order \(p^i\) character takes \(L\) to a root of order exactly \(p\) because \(p\nmid s\). This works at \(i=1,\ i=n,\ s=1\) and for repeated factors in \(s\). The binary step would fail for unrestricted integer multiplicities.
* At size \(sp^{n-1}\), \(2sp^{n-2}<sp^{n-1}\) for \(n\ge2\) and odd \(p\), so (3) and the two parity bounds leave exactly one missing level \(i\). For \(n=1\) the upper bound on the number of zeros is already 0.
* At \(j>i\), fixing the low prefix leaves \(j-1\) recorded places per parity and fixing the next digit leaves \(j-2\). If the projected order \(p^j\) is missing, the bound per cell \(2p^{j-2}\) is strictly below \(p^{j-1}\). If \(p^jd\) is missing for \(d>1\), the vertices \(x,x+s/d,x+2s/d\) are distinct with all differences of order \(d\), since \(2\) is a unit modulo odd \(d\). Two occupied vertices force every point in the occupied vertices to share the next digit. The two bounds for a triple are \(2p^{j-1}\) and \(6p^{j-2}\), both strictly below \(3p^{j-1}\), including \(p=3\). Each vertex is counted three times over all starts even at \(d=3\). Empty cells and empty prefixes only lower the sums. Multiplying the per-prefix bound by \(p^{n-j}\) gives a contradiction. When \(i=n\) there is no such \(j\).
* At \(j=i\), at least one order must be missing by the period argument. A fixed next digit leaves only \(p^{i-1}\) distinct positions across both parities by projected injectivity. For \(d=1\) this caps each cell and the sum of caps equals the size. For \(d>1\) at most one occupied vertex gives at most \(2p^{i-1}\), strictly short of \(3p^{i-1}\). Otherwise the shared digit gives at most \(3p^{i-1}\). The triple caps sum to three times the size, forcing equality at each triple and filling every cell. These arguments include \(i=1\), the empty low prefix and \(s=1\), where only \(d=1\) occurs. No ordering of the primes of \(s\) is used.

### 7.4. Stage 1 §§5–6

* Square-freeness makes \(s,t\) coprime and every deleted odd prime absent from the size. The bound and the parity of the residual quotient in Section 5.1 rule out both excessive valuations and new primes in \(k\). If \(v=0\), the entire unused odd \(p\)-power can be deleted. At \(v=n\) the injective projection fills the odd group. At \(v=n-1\) the single missing level argument applies. The alternatives can overlap without changing the complement.
* Dilation works in the group ring with multiplicity until the nonnegative coefficient count proves injectivity. Factors \(s=1\) or \(t=1\) make the corresponding dilation empty. Each fixed pair of side residues occurs in a target, proving both fibers nonempty. Holding one opposite fiber fixed proves equality of the sizes and identity of the pure zero lists. A unit scaling of a prime-power factor does not change those lists. The two types of differences of the proposed spectrum give the two exact cancellations in Section 6.

### 7.5. Stage 1 §7

* Here \(W\) counts the nonzero coefficients of the marginal of \(B\) on \(C_{p^n}\) reduced modulo 2, and \(K\) lists its reduced pure cyclotomic divisors by exponent. A level \(j\in K\) gives equal child parities by first reducing modulo \(X^{p^j}-1\), itself a multiple of the reduced \(\Phi_{p^j}\). Every odd parent gives \(p\) odd children there, and at least one at every other level. The root is odd. Hence \(p^{|K|}\le W\le k\), with \(J\subseteq K\). A pure projected row difference gives a level in \(K\) by reducing its signed or unsigned sum. This proves the claimed sufficient test. The count uses parity of the marginal, without assuming that marginal is binary.
* When \(H=[1,n]\setminus J\) is nonempty, define \(D_j\) to be the set of divisors \(d\mid s\) for which the parity projection of \(A\) has no difference of order \(p^j d\). For \(i=\max H\), every level \(j>i\) has all low prefix places recorded. With \(l=|J\cap[1,j]|\) there are at most \(2p^l\) points per cell or \(2p^{l-1}\) with a fixed next digit. The \(d>1\) bound \(\max(2p^l,6p^{l-1})<3p^l\) and the \(d=1\) bound \(2p^{l-1}<p^l\) yield precisely the claimed contradiction since \(v=n-j+l\). The period argument gives \(D_i\ne\varnothing\).
* If one \(d>1\) is absent at every forbidden level in the sense of the intersection criterion, fix one recorded digit pattern. At most two points occur per vertex, one per parity. In a triple with two occupied vertices all their first coordinates agree, since a disagreement would first occur at a forbidden level. Projection injectivity then gives at most one per occupied vertex. With at most one occupied vertex the bound is two. Total saturation forces exactly one at each vertex and agreement across each triple for every pattern. One endpoint of an alleged forbidden within-fiber difference can therefore be moved to the next vertex with unchanged first coordinate, contradicting the omitted order. For \(d=1\) the assertion is direct.
* For the converse, a tiling with (1) gives a tiling in each projected first-coordinate fiber with \(C_J\). Indeed any projection collision would collide after adding the full kernel in the complement. Every element of order \(p^j\) is \(u p^{n-j}\) for a unit \(u\) modulo \(p^n\). It is **the unit multiplier** whose positive representative is factored for dilation. Factoring the difference itself into primes coprime to \(p\) would generally be wrong. For \(j\notin J\), the elements \(0,p^{n-j}\) belong to \(C_J\), so such a difference would collide with a permitted unit dilation. The conclusion now proved in Section 5.1 is the stronger \(1\in D_j\) for every \(j\notin J\).
* The archived example with first coordinates \(0,9,3\) over each element of \(C_5\) has no pure \(3\)-power zeros. Its order 3 evaluation is nonzero, its order 9 evaluation is \(5(2+\zeta_3)\) up to conjugacy, and at order 27 its degree is too small. The bound of ten on a possible spectrum is valid. The failure of the simple counting iteration is genuine.

## 8. Adversarial self-audit of Stage 2

1. **Can one infer a rank from a submatrix of a unitary matrix?** A general submatrix need not be a scaled partial isometry. The exact support of the weighted child sums makes the row Gram of a full column class block diagonal at the complementary cut. The identity before restriction and that block structure are both used in (6). Empty classes never enter a valuation minimum.
2. **Why do the two inequalities point in opposite directions?** Integrality at independently minimizing prefixes gives \(v\le2v-a_h-d_h\). The norm of a nonzero rectangle equals \(\sqrt{k}\) and gives \(k\le b p^{a_h+d_h}\). The strict hypothesis \(b<pc\) is essential for the inference from the latter bound. For example, the argument makes no assertion at a cut where this hypothesis fails. The minimum valuations cannot drop at any extra level once \(v\) compulsory drops have been counted.
3. **Is the small-root choice circular?** Equation (10) alone has two possible scalar roots. The upper endpoint \(k\) is excluded by (11) and the upper half of the interval is then excluded by summing \(p\) Rayleigh quotients. The strict comparison uses \(p>2\), including \(p=3\). If the strict norm inequality is replaced by a weak one, taking \(E=0\) and distinct complementary scaled projections gives a false conclusion. The odd-\(k\) two-block example in Section 7.2 shows why two children do not suffice. Neither test assumes the abstract examples are Fourier matrices.
4. **Do the stripped matrices use compatible scalings?** For each \(Q_t\) only its own quadratic identity is needed. The sum of the \(u\)-blocks is computed by stripping the whole complementary rectangle \(A_{\alpha_u}\times B_\beta\) at once. The repeated labels counted in (11) are full \(C_b\) labels, including parity. No projection past 2 enters this estimate.
5. **Can a digit be erased in the middle?** Ordinary quotienting would change the wrong orders. The two branches of Lemma 6 distinguish exact preservation of phase from a possible change of primitive root. Reconstruction of each longer prefix uses only its first \(j-1\) retained digits. Allowing selections to depend on later digits or on the \(C_b\)-coordinate would invalidate this proof. No such choice is made.
6. **Can two witnesses require incompatible row choices?** Only if they first differ at the erased place, an allowed order. The proof follows one putative collision at a time. All use the same fixed column selections. The terminal complement is common for the reduced spectrum, so the freedom on the row side does not change it.
7. **Does projection past parity require an unproved sign rule?** The tiling proof only needs projection in the residual group at the very end. The stronger projection assertion uses the binary period argument in the size-\(s\) base and the independent choices in Lemma 6 for the induction. Injectivity alone would not prove projected orthogonality. For example signs \(+,+,-,+,+\) on \(0,3,6,1,2\) give signed counts \((1,1,1)\) modulo 3 and unsigned counts \((3,1,1)\).
8. **Does \(K=J\) follow?** No. At \(p=3,n=3,s=5\) or \(35\), let \(h(0)=0,\ h(1)=1,\ h(y)=2\) otherwise. In product coordinates take
\[
 A=\{(9u,x,x\bmod2)\},\qquad B=\{(w+3h(y),y,w\bmod2)\}
\]
with \(0\le u,w<3\) and \(0\le x,y<s\). If row \(x\)'s differ the \(y\)-sum is zero since \(9\cdot3h(y)\equiv0\bmod27\). For identical \(x\)'s the \(w\)-sum is zero on different rows. The column first-coordinate multiplicities in the three consecutive triples are \(1,1,s-2\) per position. Thus \(W=9\), \(J=\{1\}\) and \(K=\{1,2\}\). Both bits vary. These are actual pairs in the gap at orders 270 and 1890. In this example erasure keeps a fixed \(u\) on the row side and a fixed \(w\) on the column side. Deleting the highest row digit and lowest column digit leaves first coordinates \(0\) and \(h(y)\) in \(C_9\). The size is now \(s\), so the unused \(C_9\) can be removed completely. Formula (1) gives the eighteen-element complement \(\{0,\ldots,8\}\times\{0\}\times C_2\) in either case regardless of the extra binary zero.
9. **Is Theorem C using a two-prime conjecture?** The forward reduction uses only Theorem A on the remaining order, with the reduced spectrum fixed. The reverse induction uses the unit orbit of a generator and the explicit two-residue argument. With three independent exceptional prime coordinates the absence of generator differences need not give a single constant residue, so that induction is confined to the stated core.
10. **Logical status.** No step uses a classification of vanishing sums, a general mixed-zero conjecture, an external preprint, or any finite calculation as a universal premise. The checks below can catch errors in sampled identities, implementations and examples. A proof audit by another mathematician would still be valuable.

## 9. Independent exact verification

The verifier is [verify_r2.py](/Users/user/Developer/math/190-fuglede-conjecture-r1-zn/verify_r2.py). It uses the Python 3.10+ standard library and imports no Stage 1 code.

```sh
python3 /Users/user/Developer/math/190-fuglede-conjecture-r1-zn/verify_r2.py
```

### Independent oracles

For a signed integer mask \(w\) the main zero oracle computes
\[
  \sum_{\operatorname{ord}(\xi)=d}\left|\sum_x w_x\xi^x\right|^2
  =\sum_{l\mid d}\mu(d/l)\,l\sum_{r\bmod l}
                           \left(\sum_{x\equiv r\bmod l}w_x\right)^2 .
\]
Summing first over all \(l\)-th roots gives the inner expression by the geometric series. The divisor weights remove every smaller order, since \(\sum_{d\mid h}\mu(d)\) is 1 at \(h=1\) and 0 otherwise by expansion over the distinct primes of \(h\). Thus zero is tested by integer equality. The independent small-matrix oracle multiplies polynomials and reduces them in \(\mathbb Z[X]/(\Phi_b)\). Tiling is checked by actual distinct sums.

For each tested complementary rectangle, after stripping phases the verifier checks \(WW^*W=kW\) entry by entry. Dividing the entry at \(x,y\) by \(\zeta_b^{xy}\) reduces the check to a sum of \(\zeta_b^{(x-x')(y'-y)}\) over all labels with their multiplicities, minus \(k\). Identical difference histograms reuse the same integer zero test. As a separate check, elimination computes the predicted rank in a prime field with an explicitly tested primitive \(b\)-th root and nonzero \(k\). This rank comparison supplements the exact characteristic-zero identities.

For the unrestricted small search, independent translations let each member contain zero. Spectra are found by exact character zeros against all candidate difference-order sets. Complements are found separately by disjoint actual nonzero differences. Above half the order a proper candidate spectrum would realize every difference since each translate intersects it. A corresponding indicator would have all nonconstant Fourier coefficients zero, hence would be constant by summing the geometric series for Fourier inversion. That range can be rejected directly. The higher-exponent triple search uses all normalized three-element sets, including those outside the digit construction.

### Exhaustive parity test on the fixed benchmark projections

For the points in Section 8, item 8, the projected matrix is the full Fourier matrix of \(C_3\times C_s\), since the extra multiple of 3 in each column pairs trivially with \(9u\). Write \(k=3s\). Packing both indices by ordinary residues gives a Fourier matrix on \(C_k\) up to the unit \(s+3\bmod k\). Give the rows and columns arbitrary bit functions \(e,f\), respectively. A row difference \(d\) between unlike bits forces the Fourier coefficient of \((-1)^f\) there to vanish. Consequently all its nonzero coefficients must lie in the subgroup of periods of \(e\). Conversely that condition suffices, as rows of equal bit use the ordinary Fourier sum. The unit twist preserves every subgroup of the cyclic group.

If the period subgroup has size \(h\), exactly \(2^h\) choices of \(f\) work. Indeed a function with Fourier support in that subgroup is constant on the cosets of its annihilator by Fourier inversion. The converse follows by summing over each coset. The annihilator consists of multiples of \(h\) in \(C_k\), giving \(h\) cosets. There are \(2^{k/h}\) row bit functions having at least those periods, so inclusion-exclusion gives the total number of admissible lifts as
\[
                 \sum_{h\mid k} 2^h
                        \sum_{d\mid k/h}\mu(d)\,2^{k/(hd)} .
\]
Subtracting \(4\cdot 2^k-4\) removes all the cases where either bit is constant.

At \(N=270\) the verifier also checks this independently by enumerating every one of the \(2^{15}\) column bit functions. With a fixed column function, join two rows when the signed sum on their difference is nonzero. An admissible row bit function is exactly an assignment constant on each connected component. This accounts for all \(2^{30}\) lifts, of which 131,428 are spectral and 360 have both bits varying. For \(N=1890\) the formula gives 412,450,936,992 admissible lifts with both bits varying. The latter count is obtained by the formula with representative tests for each subgroup. These counts concern the two **fixed projections**. They are not enumerations of every pair of subsets in either group.

### Run record

The prescribed command above finished with **exit 0**. Both optimized modes `-O` and `-OO` were separately rejected with exit 1. The archived verifier also ran successfully, and the two archived files had unchanged SHA-256 digests before and after the audit.

* The independent small search covered 262,143 nonempty normalized subsets through order 18. It found 1,159 normalized tiles and 2,465 ordered normalized spectral pairs, including 2,334 with a nongenerating member. The higher-exponent triple search found 1,701 ordered normalized spectral pairs of triples at order 54 and 20,412 at order 162.
* There were 1,488 complementary cuts with 31,702 nonempty rectangles. The triple-product calculations covered 10,408,521 entries including repetitions. All 31,702 finite-field ranks agreed with (6). The run checked 62,182 strict child bounds, 941 full cyclotomic Gram calculations, 210 empty column children and 781 nonzero common off-block examples at matched digits.
* There were 13,650 checks of erasures with independently chosen children, 3,069 nonconstant selectors and 1,147,012 checks of joint retainability. The tests include choices at both ends and in the middle, equal first coordinates, changed primitive roots, and multiple successive erasures in different orders. In 128 transfer tests the two row choices gave different terminal sets with the same spectrum, including four explicit changes of the \(q\)-fibers in Theorem C.
* The 99 constructed parity examples include \(n=3,4,\ v=1,2\), \(s>p\), and 16 examples with repeated factors in the odd cofactor. The run checked 11,234 odd projections, 2,314 with both bits varying. The families include primes \(2,3,5,7,11\), unused powers of 2 up to 8, \(n=0\) in Theorem B, and exponents through 6. The tests include 40 two-prime reductions and explicit complements (14).
* Local regression tests include 66,484 digit subsets, 132,690 binary period comparisons, 22,140 ternary masks and 4,184 compatible triples. Negative controls include signed-only zeros, the Stage 1 counting obstruction, excluded Gram hypotheses, a failed weak version of (9), damaged benchmark sets and the non-common complements from Section 5.1.
* Across all routines the final run recorded 93,434 spectral-pair checks, 35,126 direct unique-sum checks and 1,596 tile-to-spectrum constructions. These are operation counts, including subproblems and repeated tests. Only the explicitly described finite domains were exhaustively searched.

Verifier SHA-256 at this run was `e5490f1adbcabc022443a9ce442713a39d7668a1fdf9a0a58057da094e047498`. The infinite claims rest on Sections 2–6.
