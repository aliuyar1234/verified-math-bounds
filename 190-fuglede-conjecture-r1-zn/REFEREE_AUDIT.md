# ACCEPTED_NO_GAPS

**Independent referee report on Theorems A, B and C**

I find all three theorems proved as stated, including the common complements, the projection assertion in B, and the explicit two-prime formula (14). I found no counterexample, missing hypothesis or necessary mathematical repair. The key checks were the two different phase removals in Lemma 5, the adjacent levels in Lemma 6, and the order of the choices in Proposition 7. The universal claims stand on the proofs in §§2–6. The computations provide additional tests.

Line numbers below refer to [R2_REPORT.md](/Users/user/Developer/math/190-fuglede-conjecture-r1-zn/R2_REPORT.md) and, in the verifier section, to [verify_r2.py](/Users/user/Developer/math/190-fuglede-conjecture-r1-zn/verify_r2.py). I reviewed the mathematical argument independently of the finite test outcomes. This verdict concerns correctness. It does not certify priority or constitute formal verification.

## 1. Pairing, zeros and deletion

**Lines 35–53.** For a factor \(r>1\), put \(M_r=N/r\) and \(u_r=M_r^{-1}\pmod r\). The coordinate pairing has exponent \(M_r u_r z\lambda\) when written with base \(\zeta_N\). Summing those exponents recovers \(z\lambda\) modulo \(N\). Conversely, dual coordinates \(w_r\) pack as \(\sum_r M_rw_r\). Regrouping changes a surviving dual coordinate at most by a fixed unit. Independent units across coprime factors combine into one unit by CRT. This preserves orders and vanishing of integral masks. A factor of order one contributes no phase.

The monic factor argument works over the integers. Reduction at a prime \(r\nmid d\) keeps the degrees of the monic factors. If \(f\mid g(X^r)\), a nonconstant irreducible factor of \(\bar f\) divides \(\bar g\), contradicting square-freeness of \(X^d-1\) modulo \(r\). Iteration applies to each successive primitive root of \(f\). This proves the conjugacy assertion, also for signed integer coefficients. For coprime orders the compositum contains a primitive root of the product order, so the degree ratio gives the full cyclotomic degree over the other field.

For the weighted test, write \(L=p^{j-1}\). The folded polynomial of degree \(<pL\) is zero at a primitive root exactly when it has form
\[
  \left(\sum_{a=0}^{L-1} c_a X^a\right)
  \left(1+X^L+\cdots+X^{(p-1)L}\right).
\]
Thus all \(p\) sums at a fixed parent \(a\) coincide, including the all-zero case. Each parent contributes zero individually. A prefix of any length **at most** \(j-1\) is a union of whole parents. This includes equality at the cut used in Lemma 2. A restriction to a single child would generally fail, and the proof never needs that restriction to vanish by this test.

**Lines 57–65.** The projected mask has integer multiplicities. Joint divisibility follows over the rationals and descends by monic division. Evaluation at 1 gives \(p^{|J|}\mid k\). A first difference in place \(l\) has valuation \(l\) modulo \(p^n\), regardless of the sign or higher digits. Thus recording the permitted places is injective at a fixed auxiliary label, with only levels \(\le n-h\) left inside a length-\(h\) prefix. At saturation the two difference sets intersect only at zero, and cardinalities give a tiling. This also proves the extreme cases of an empty or full list. The quotient lift uses injectivity on the projected summand.

**Lemma 1, lines 69–81.** For a fixed full label \(w=g+p^{n-1}t\), a single unitary diagonal on the rows strips its phase. Therefore \(W_t^*W_t=kI\) and \(Q_t^2=kQ_t\), even for an empty child. For different low row digits the old difference has full first-coordinate order, so the weighted test makes the stripped off-block part \(E\) independent of \(t\).

For the union at \(g\), remove only the common \(g\)-phase. The residual row diagonals have entries \(\zeta_p^{zt}\). Conjugating \(Q_t\) by these diagonals preserves \(D_t\) and annihilates the sum of the off-block parts by the geometric series. Hence \(S=\sum_tD_t\) really is the Gram of that column union and \(S^2=kS\). A vector in \(\ker S\) supported on one block has \(\sum_t\|W_t^*u\|^2=0\). Its images under all \(Q_t\) vanish, hence so does \(Eu\) by projection off the block. The kernel splits over the blocks, giving \(E=E(S/k)=(S/k)E\) by self-adjointness. Off the blocks, summation of the quadratic identities now reads
\[
  2kE+p\,\mathrm{off}(E^2)=pkE.
\]
There is no sign reversal. Since \(p\nmid k(p-2)\), Bézout raises entrywise divisibility from \(p^l\) to \(p^{2l+1}\). The abelian power basis of \(\mathbb Z[\zeta_b]\) has finite rank, so \(E=0\) for each \(g\). This step would fail at \(p=2\).

For rows of equal low digit, \(z-z'=p(\lfloor z/p\rfloor-\lfloor z'/p\rfloor)\) as integers. With \(h=p^{n-1}\), pairing that quotient difference against \(g\bmod h\) gives the old phase. For unequal digits the auxiliary sum is already zero at every \((g,t)\), so any new phase constant there works. The new square matrix has Gram \(kI\). Repetition of either a row label or a column label would make it singular. Iteration retains the two original auxiliary labels and proves injectivity and spectrality of the final projection. No homomorphism property of the floor map is used. This includes \(n=1\), \(b=1\) and \(k=1\).

## 2. Complementary cuts and reflection

**Lines 85–102.** If either list had at most \(v-1\) levels, its opposite fiber bound would give \(k\le bp^{v-1}<p^vc\). Thus both have size \(v\le n\), with no premise \(c\mid b\). For different row prefixes of length \(h\) the difference has exponent \(j\ge n-h+1\), so the restriction to a length-\((n-h)\) column prefix vanishes by the whole-parent argument. For \(T=H_{*,\beta}\), \(T^*T=kI\) and \(TT^*\) is block diagonal. Therefore each block \(H_{\alpha\beta}H_{\alpha\beta}^*\) squares to \(k\) times itself. Its trace is the product of the two class sizes. An empty class gives rank zero. Otherwise the trace is positive, so the largest eigenvalue is \(k\). At \(h=0\) there is one row block, at \(h=n\) all columns are present, and at \(n=0\) both descriptions apply together.

**Lemma 3, lines 109–120.** Let \(\mu_h\) be the minimum over positive parent counts. Pick a parent of valuation \(\mu_h\). If every nonzero child were divisible by \(p^{\mu_h+1}\), the sum, including zeros, would be too. Hence \(\mu_{h+1}\le\mu_h\). At a balanced level every positive parent splits into \(p\) positive equal parts, so the minimum drops by exactly one. Starting at \(v\), the \(v\) compulsory drops exhaust the entire possible decrease. Any extra drop would force a negative final valuation. Thus the minima are exactly \(v-a_h\) and \(v-d_h\). They can be attained independently because every row class meets every column class in a rectangular array of characters. Integrality of (6) gives \(a_h+d_h\le v\).

For the reverse inequality \((z-\alpha)(w-\beta)\) is divisible by \(p^n\). Stripping the resulting row and column phases leaves \(R_A F_b R_B^*\) with \(F_b\) the unnormalized Fourier matrix and \(R_A,R_B\) the coordinate selections. A selection has \(R^*R\) diagonal with its label multiplicities, so the squared norm is bounded by \(bM_AM_B\) even with repetitions on both sides. The two prefix bounds give \(k\le bp^{a_h+d_h}\). Strict \(b<pc\) forces \(a_h+d_h\ge v\).

Consequently \(a_h+d_h=v\) for **every** \(0\le h\le n\). Subtracting at \(h-1,h\) gives \(\mathbf 1_{h\in I}=\mathbf 1_{n+1-h\in J}\) for \(1\le h\le n\), including both end digits. The endpoint pairs of counts are \((0,v),(v,0)\). At \(v=0\) both lists are empty, at \(v=n\) both are full, and at \(n=0\) there is no comparison to make.

## 3. The matrix identity and the two phase removals

**Lemma 4, lines 126–141.** Hermitian \(Q_t^2=kQ_t\) gives eigenvalues in \(\{0,k\}\), so all principal blocks and their direct sum \(D_t\) are positive semidefinite. The diagonal blocks of \(D_tE+ED_t\) vanish. Consequently \(Z=kD_t-D_t^2\) is common and commutes with each \(D_t\). Each \(Z\)-eigenspace is invariant under every \(D_t\). On the eigenspace for \(\lambda(k-\lambda)\), the only possible eigenvalues of each restriction are \(\lambda,k-\lambda\). If a unit eigenvector realizes \(k/2\le\lambda<k\) for one \(t\), the sum of Rayleigh quotients is at least
\[
 \lambda+(p-1)(k-\lambda)=k+(p-2)(k-\lambda)>k .
\]
This stays strict at \(p=3\) and at \(\lambda=k/2\). The norm bound excludes \(\lambda=k\). On \([0,k/2)\) the quadratic is injective, so each restriction is the same scalar for every \(t\). At \(Z=0\) that scalar is zero. No simultaneous diagonalization of the \(D_t\) was assumed.

**Lemma 5, lines 145–161.** The relative phase raised in the audit request really occurs. Write \(z=\alpha+p^{i-1}(u+pZ_1)\), \(w=\beta+p^{j-1}(t+pW_1)\). Because \(i+j=n+1\),
\[
 zw\equiv z\beta+\alpha w-\alpha\beta+p^{n-1}ut\pmod{p^n}.
\]
It is important which index is fixed.

* For fixed \(t\), the extra \(\zeta_p^{ut}\) is a row phase on \(A_\alpha\). Removing it with the other separated phases preserves the quadratic identity by unitary conjugation at the \((i-1,j)\) cut. The stripped off-block entries are the sums of \(\zeta_b^{(x-x')y}\) over the column child. Different row children have exact order \(p^j\), so those sums agree by the weighted test.
* For fixed \(u\), the extra factor is a column phase on **all** of \(B_\beta\). The \((i,j-1)\) cut strips to the horizontal concatenation of the restrictions of the \(W_t\). Its Gram is precisely the \(u\)-block of \(\sum_tD_t\), with norm at most \(k\). This proves the inequality block by block.
* On a fixed child pair, \(M_A M_B\le p^{d_i+a_{i-1}}=p^{v-1}\), since \(d_i=d_{i-1}-1\). The squared Fourier norm bound is strictly below \(k\). Taking the maximum over row blocks proves (11).

All three statements refer to the same stripped entries. If a parent is nonempty all its children are equally populated and positive. An empty parent gives zero matrices or a zero-dimensional row space. At \(i=1\) or \(j=1\) one prefix is trivial, at \(i=n\) or \(j=n\) one child label is full, and the same congruence applies even at \(n=1\).

## 4. Erasure and the quantifiers in the transfer

**Lemma 6, lines 165–187.** The erased digit is a function of the retained lower prefix, so reinsertion recovers each retained point uniquely. Balanced counts give \(k/p\) points on both sides.

If the row parents agree, the chosen digits agree too. Then \(\delta=z-z'\) is divisible by \(p^i\), and the new difference is exactly \(\delta/p\). With \(w'=e_{j-1}(w)\) we have \(p^{j-1}\mid w-w'\). Thus
\[
  \zeta_{p^{n-1}}^{(\delta/p)w'}
  =\zeta_{p^n}^{\delta w'}
  =\zeta_{p^n}^{\delta w},
  \qquad p^n\mid\delta(w-w')
\]
because \(i+j-1=n\). This includes \(\delta=0\) and a trivial new modulus. Within each column parent the old phase is constant, and Lemma 5 equates the auxiliary sums even within one row child. The selected contribution is exactly a \(1/p\) share of the old one.

If the parents differ, their first discrepancy is below \(i-1\), so its location survives. The order drops from \(p^d\) to \(p^{d-1}\) with \(d>j\). To check this branch explicitly, write a new length-\((d-2)\) parent as \(r=r_0+p^{j-1}r_1\) with \(0\le r_0<p^{j-1}\). If the chosen digit is \(t(r_0)\), its unique old retained parent is
\[
 R=r_0+p^{j-1}t(r_0)+p^j r_1\pmod{p^{d-1}}.
\]
The child \(r+u p^{d-2}\) corresponds to \(R+u p^{d-1}\) for each \(u\). All points there survive, and their auxiliary weights are unchanged. At \(d=j+1\) one has \(r_1=0\) and the same correspondence holds. Equal weighted sums therefore pass to the new test regardless of the primitive root now used.

Below the erased level, every child count is divided by \(p\) because it is a union of whole parents at the erased place. Above it the insertion argument transfers equalities one level down. The images of the two ranges are disjoint, giving \(v-1\) pure levels. Since \(v_p(k/p)=v-1\), (3) forbids even one extra level. The same proof applies to rows, proving (12) in both orientations.

**Proposition 7, lines 191–197.** Fix the order and all column selectors first. For each \(A\) and each single potential collision choose row selectors afresh. Different row parents can accommodate both points. At one parent a conflict would mean a first difference precisely at the matched digit, excluded by the collision hypothesis. After erasure, zero stays zero, exponents below \(j\) stay fixed, and exponents above \(j\) decrease by one. Formula (12) ensures an excluded exponent cannot enter the new list. Injectivity at every step, including final deletion, keeps the two points distinct. Their auxiliary difference is unchanged.

The terminal row set may depend on the pair of witnesses, but its spectrum \(B_0\) is fixed. The same \(D\) complements every such row set, excluding the witnessed difference from \(D-D\). This suffices for the no-collision test one pair at a time. Existence of this \(D\) itself gives \(c\mid b\). The size of the lifted complement is \(p^{n-v} b/c\). For \(v=0\) there is just residual deletion, for \(n=v\) there is no residual deletion, and for \(n=v=0\) this is the original common-complement hypothesis.

The extra complement on lines 222–227 works for \(A_0\) because reduction modulo 9 fixes \(c\). The displayed collision for the modified \(f\) uses two legitimate different rows and two legitimate different summands for both \(s=5,35\). It demonstrates exactly why a complement tied to one terminal set would be insufficient.

## 5. Spectral to tile and projection

**A and B, lines 203–220.** In A, square-freeness makes the primes of \(t=m/s\) absent from \(k\). Deleting its odd factors preserves cardinality and all retained pure zeros. Since \(sp^v\mid k\) and \(k\le \epsilon s p^{\min(n,v)}\), excessive \(v>n\) would force \(p\le\epsilon\). If \(\epsilon=1\) this is impossible, and if \(\epsilon=2\) then \(p\) is odd. The residual integer \(k/(sp^v)\le\epsilon\) must be 1, since for \(\epsilon=2\) it is odd. This rules out extra prime factors as well as excessive powers. In B, \(\gcd(s,t)=\gcd(p,st)=1\) and the prescribed size permit deletion of the full odd primary factors of \(t\).

With \(\epsilon=1\) saturation in all \(s\) fibers proves (1), including \(p=2\). Otherwise \(s\) and \(k\) are odd, \(p>\epsilon\), and (5) holds for \(b=s\epsilon,\ c=s\). In the terminal pair a collision over \(C_s\) would force a pure 2-power zero on an odd number of points, violating (3). Every terminal set therefore fills \(C_s\) injectively and has the same complement \(\{0\}\times C_\epsilon\). Transfer and quotient lifting give (1). The two-point argument also excludes equality or a forbidden first-coordinate difference over one \(x\) in the original set. Summing the fiber bounds forces \(p^v\) points in each. Symmetry gives the column statement. For the odd-size index example in line 13 one takes \(v=v_p(k)\), \(s=k/p^v\), \(t=2\), \(n=v+\ell\), including \(\ell=0\).

**Projection in B, lines 231–246.** After the odd deletions, a collision on either side past \(C_\epsilon\) alone would force a pure 2-power zero on the opposite side. The two projections are injective. For an original integer column \(\lambda\), reduction modulo \(M=p^n s\) replaces \((Mt/r)^{-1}\lambda\) by \((M/r)^{-1}\lambda\) on each retained factor \(r\). Thus the new dual labels acquire the common unit \(t\), which applies a field automorphism to the projected sums.

For \(v=0\) each side is a graph over the full \(C_s\) by §5.1. At \(n=0\) this leaves the full Fourier matrix. At \(n>0\), the period subgroup \(L\) of the row low digit is well defined. For every \(u\notin L\) some pair above \(x+u,x\) crosses blocks. Lemma 1 applies to \(p\) since \(k=s\), so \(E=0\) separately for each \(g\) and hence the weighted sum is zero at **each full** \(w=g+p^{n-1}t\). No summation across \(w\) is needed.

For \(\epsilon=2^r\) with \(r\ge1\), the map used in line 242 has the presentation
\[
 \mathbb Z[T]/(T^{2^{r-1}}+1)\longrightarrow\mathbb F_2,\qquad T\longmapsto 1.
\]
Its kernel is \((2,\zeta_\epsilon-1)=(\zeta_\epsilon-1)\), since \(2=1-\zeta_\epsilon^{2^{r-1}}\). This includes \(\epsilon=2\). It extends coefficientwise fixing \(X\). The order \(d\mid s\) is odd, so \(\Phi_d\) is irreducible over the coefficient field. Monic division in \(\mathbb Z[\zeta_\epsilon][X]\) has the same zero remainder as field division. No denominator is reduced modulo 2. Although different \(u\)'s may give different weighted masks, every weight maps to 1. The underlying mask \(U_w\) is binary because each \(y\) occurs only once.

Writing \(l=|L|\), the missing orders are precisely \(d\mid s,\ d\nmid l\). The reductions of their factors are pairwise coprime since \(X^s-1\) has derivative \(X^{s-1}\) in characteristic 2 and no zero root. Their product is \(1+X^l+\cdots+X^{s-l}\). Its quotient into \(U_w\bmod 2\) has degree \(<l\) unless zero, so the blocks are identical. Binary coefficients lift that equality to the integers. Thus all required unsigned sums vanish at each \(w\), even when \(L\) is trivial or the entire group. Within the same row block the first floor step of Lemma 1 preserves the projected phase exactly, allowing induction on \(n\) with \(v=0\).

**Lines 248–252.** Induct on \(v\) simultaneously for all \(n\ge v\). Within a projected column fiber of size \(p^v\), the allowed first differences are at \(n-i=j-1\) with \(i\in I,\ j\in J\) by reflection. Every recorded pattern occurs exactly once. Earlier recorded digits determine the entire earlier prefix, since a first discrepancy elsewhere is forbidden. Thus the children at a recorded digit have equal counts in that fiber. This handles \(d\in J\) by summing separately at each \(y\).

For every remaining row pair select a matched level \(j\) and retain both rows. The compressed hypotheses hold with \(n-1,v-1\), and the projected rows remain distinct by injectivity for the compressed pair. For zero first difference or \(d<j\), the phase identity from Lemma 6 applies. Summing the \(p\) projected orthogonality identities for the \(p\) constant column choices counts each original column once. For \(d>j\), choose the column digit to retain a specified old parent, then apply the compressed unsigned child test and the explicit insertion above in reverse. Each old parent may be tested in its own compression. This covers \(d=j+1\), too. When \(\epsilon=2\), sum and difference of the two bit-group contributions both vanish on cross-parity rows, so each contribution vanishes individually.

**C, lines 256–260 and 299–305.** If \(p\nmid k\), delete \(p^n\) and apply A at \(q\). If \(q\) is odd and absent from \(k\), its full power can instead be deleted and A applied at \(p\). In either deletion branch the missing prime's list is empty by (3), giving the whole deleted digit factor. This includes simultaneous absence when both are odd.

Otherwise \(s\mid c=k/p^{v_p(k)}\). For odd \(q\) we also know \(q\mid c\), hence \(qs\mid c\) and \(b/c\le q^{a-1}\gcd(2,m)<p\). For \(q=2\) one has \(\epsilon=1\) and \(b/c\le2^a<p\) from \(s\mid c\) alone. There is no assumption \(2\mid c\) and no application of Lemma 1 at 2. Proposition 7 now produces an actual pair of size \(c\) in \(C_{q^a s\epsilon}\). A applies there because \(s\epsilon\) is square-free and coprime to \(q\), proving the requisite divisibility and common complement. The side factor assigned to the size is still \(s\), since a leftover factor \(\epsilon=2\) is absent from \(k\).

For (14) distinguish the complement computed from \(B_0\) for the forward transfer from the auxiliary complement \(D_0\) computed from \(A_0\) for the reverse transfer. Fix any one history producing \(A_0,B_0\). Its row choices can be frozen as column choices on interchanging the sides, using the corresponding reflected deletion order. The terminal full deletion keeps the same auxiliary labels in either orientation. A gives \(B_0\oplus D_0=C_b\) and makes \(D_0\) common for spectrum \(A_0\). The reversed transfer then tiles the original \(B\) with the product of \(D_0\), the \(p\)-digit complement and the lifted unused coordinates. These extra factors multiply the pure \(q\)-sum of \(D_0\) by positive integers, up to harmless unit relabeling. The pure-level partitions of the two tilings give
\[
 J_q(B)= [1,a]\setminus J_q(D_0)=J_q(B_0).
\]
This proves the claimed formula without assuming that arbitrary digit selections preserve an unrelated prime's zeros. If \(p\nmid k\), ordinary projection already preserves the \(q\)-mask up to a unit.

## 6. Tile to spectrum

**Lines 264–270.** The Frobenius identity holds in the quotient group ring even when \(r\mid N\). Before reduction the coefficients count representations with multiplicity. There are \(N\) nonnegative coefficients congruent to 1 modulo \(r\), summing to \(N\), so all are 1. This also proves injectivity of the dilation. Iteration allows any unit because the summand size divides \(N\). At each pure prime-power character the two masks multiply to zero. The two upper bounds (3) sum to the number of levels, forcing disjointness and saturation. This partition uses no mixed-zero assertion.

**Lines 272–280.** If both difference sets contain a generator, a unit maps one chosen generator to the other. The dilated tiling then has a common nonzero difference, impossible. With one prime present, absence of generator differences forces one residue. With two present, view the reductions as pairs \((x,y)\). If \(x_1\ne x_2\), the two chosen pairs must have \(y_1=y_2\). Any third pair with different \(y\) would have to satisfy \(x=x_1\) and \(x=x_2\) at once. Thus all \(y\)'s agree. If no such initial pair exists, all \(x\)'s agree. This handles repeated residue pairs and singletons. A union of two crossing residue classes fails the pairwise condition at points off their intersection.

After translation the fixed summand lies in the index-\(r\) subgroup. Restriction of a character to it lowers an \(r\)-order \(r^j\) to \(r^{j-1}\), leaves a trivial component trivial and preserves the other component. The low digit of a target specifies the opposite fiber. Dividing off the low digit gives a bijective smaller tiling for each residue, so every fiber is nonempty and all have the same size.

* If \(F\) is fixed, it lacks the pure level 1 at \(r\). An allowed nontrivial character therefore remains nontrivial and is covered by induction on the descended \(F\).
* If \(H\) is fixed, its own pure lists shift exactly under restriction. By partition, every descended \(F\)-fiber has precisely the complementary lists in the smaller group. Hence a nontrivial restriction gives zero in every fiber, even after the coset phase. A trivial restriction of a nontrivial character means pure order \(r\). The equal sizes give a multiple of the sum of all \(r\)-th roots, which is zero. In particular an order-\(r\) component coupled to a nontrivial other component falls in the first case.

The induction terminates at the trivial group. Formula (13) has size \(|F|\) by saturation, and the first differing digits supply exactly the permitted component orders. A fixed \(H\) determines the lists for every \(F\) tiling with it.

**Lines 289–295 and 307.** For A and C, each prime of the remaining square-free factor divides exactly one summand size. In B the same separation of the full \(s,t\) factors follows from the prescribed size. Dilation by \(t\) on \(A\), then by \(s\) on \(D\), is legitimate prime by prime, including repetitions. The first map factors through projection to \(G\times C_s\), proving its injectivity on \(A\). Fixing the two side coordinates of a target yields \(F_x\oplus H_y=G\) for every \(x,y\). One fixed \(H_0\) gives equal fiber sizes and a common spectrum. Undoing the unit on \(G\) preserves the allowed component orders, so the very same spectrum works for the original fibers. The sum for a difference nonzero on \(G\) vanishes fiberwise. A difference only on \(C_s\) vanishes by the full geometric sum with equal coefficients. The number of columns is \(fs\). This includes \(s=1,\ t=1\), and a trivial core. It proves the reverse implication in C without either numerical bound. The common core zeros already saturate their pure counts in the whole tile. Equal fibers supply the \(s\)-zeros, and no \(t\)-zero is possible by (3). The same summation proves the mixed statement on line 307.

## 7. Additional claims and examples

I checked the supporting arguments on report lines 311–369 separately from the proof dependencies. The parity support bound counts odd child multiplicities after folding. It does not require the marginal itself to be binary. For the triple counts, \(d>1\) odd makes the three vertices distinct, with all differences of order \(d\), and each vertex occurs three times. Above the largest missing level the two caps \(2p^l,6p^{l-1}\) are both below \(3p^l\) even at \(p=3\). At the single missing level the sharper \(p^{i-1}\) bound at a fixed digit comes from injectivity. For a common omitted order, pattern saturation across the triples forces agreement at neighboring vertices. The converse dilation uses the **unit** multiplying \(p^{n-j}\). In the \(0,9,3\) obstruction the degree bound \(9<18\) and the two lower-order evaluations indeed leave no pure levels.

The \(p=2\) abstract matrices meet the strict norm inequality but fail equality of the diagonals. The weak-norm example has eigenvalue \(k\). The signed-only example has the asserted unequal unsigned counts. In the two larger examples the first-coordinate multiplicities are constant on each of three consecutive triples, with values \(1,1,s-2\). All nine are odd. The level 2 equality holds modulo 2 only, and the degree excludes level 3 even after reduction. Thus \(W=9,\ J=\{1\},\ K=\{1,2\}\). The extra \(3h(y)\) pairs trivially with \(9u\). These checks agree with the reported complement and erasure.

For the lift count on lines 393–404, ordinary packing gives the unit \(s+3\bmod 3s\). A row difference outside the period subgroup occurs across unlike bits, so the signed column transform must vanish there. The converse follows by row orthogonality. For period subgroup size \(h\) its annihilator has index \(h\), hence \(2^h\) column assignments. Möbius inversion of the counts of row functions with at least the specified periods gives the displayed formula, and inclusion-exclusion removes \(4\cdot 2^k-4\) assignments with a constant bit. The numerical claims are confined to the fixed projections.

## 8. Verifier audit

I read the full verifier and ran it under Python 3.14.9 with bytecode writes disabled. The ordinary run exited 0 and reproduced the report's counts. Both optimized modes exited 1 at the explicit guard on lines 15–16. I found no false-positive path in the energy or rank oracle and no skipped assertion that invalidates a reported result.

**Energy and spectrality, lines 22–189.** Divisors are complete even for squares and 1. Möbius is zero exactly on nonsquare-free inputs, with \(\mu(1)=1\). For real integral weights the all-root energy at \(l\) is \(l\sum_r(\sum_{x\equiv r\bmod l} w_x)^2\) by geometric summation. The coefficient \(\mu(d/l)\) isolates order \(d\). There is no missing complex conjugation since the coefficients are real. Counter subtraction retains negative values, repeated labels count with multiplicity, and testing identical tuples by immediate equality is valid. For the zero test, all primitive evaluations are conjugate. Difference **orders** therefore suffice for spectrality. The code checks uniqueness, size, and both orientations. Spatial and dual CRT packing are inverse to the corresponding splits. The auxiliary-order version of the weighted test is justified by the same conjugacy. At \(j=0\) the code tests the auxiliary sum directly.

**Local matrices and ranks, lines 192–421.** Monic division computes exact remainders, the cyclotomic recursion divides out all proper factors, and ring multiplication uses convolution. The pencil uses row differences with the correct conjugate sign. Its tests explicitly check both orders of multiplication with \(S\). The stronger \(S^2=kS\) check in a matched pencil is valid blockwise by the second complementary cut.

For the triple product, removing the entry phase leaves exponent \(xy'-x'y'+x'y-xy=(x-x')(y'-y)\). The histogram signs are correct, multiplicities multiply, and the coefficient at zero starts at \(-k\). Equal histograms really give equal polynomials. Only 7,504 distinct polynomial tests were needed for the 10,408,521 entries counted with repetition. The rank function finds a prime avoiding \(k\) and tests the root against every prime divisor of \(b\). For \(b=1\) the root is 1. Removing repeated stripped rows and columns and transposing do not change rank. Pivot normalization and elimination count independent rows without using the target rank. Line 383 then compares against the integer trace prediction. A modular rank alone would be insufficient evidence for the complex rank. Here the separate characteristic-zero triple-product identity supplies the scaled partial isometry.

**Coverage and control flow, lines 423–1542.** The unused descent tests the discarded phases at fixed full column labels and checks intermediate pairs. The erasure checks reconstruct labels, recompute pure lists and test compressed spectrality. The retention rule is a digit identity checked for each eligible pair at that step. Transfer tests additionally compute actual terminal pairs and direct tilings. The period, parity and negative controls exercise signed masks, weak norms, forbidden choices and damaged sets. The reverse checks visit the opposite fibers and verify actual sums and spectra. The slice of at most two constant-residue choices on line 969 loses no orientation, because for each prime at most one summand can have constant residue in a tiling.

The normalized search tests spectrality using candidate order profiles and tiling using actual differences, independently. Retaining one complement per difference mask suffices for existence. The shortcut for proper sizes above half is valid by intersection with every translate and Fourier inversion. The benchmark graph imposes equality of endpoint bits exactly when the signed coefficient is nonzero. Its connected-component count is valid. The final coverage assertions do not substitute for the underlying identity checks.

### Independent attempts to falsify the computations

I ran additional checks in memory, without changing the verifier on disk.

1. **Every energy call.** On an instrumented rerun, 772,471 calls with at most 16 stored coefficients were checked by the pairwise trace \(\sum_{x,y}w_xw_y c_d(x-y)\), computing \(c_d(t)=d\,\mathbf1_{d\mid t}-\sum_{l\mid d,\,l<d}c_l(t)\). For 32,812 larger calls I recursively subtracted the proper-order energies from the all-root energy. Both checks used independent factorization and divisor enumeration. All 805,283 integer **values** agreed, including nonzero results.
2. **Every rectangle.** In a different prime field of characteristic greater than \(k\), I constructed a root \(\omega\) of exact order \(p^n b\) and formed the original entries \(\omega^{bzw+p^nxy}\) with phases and repetitions intact. Direct elimination agreed with both the supplied rank and (6) on all 31,702 rectangles, covering 10,408,521 entries. I also counted 151,115 different-parent comparisons with \(\delta_{\rm new}\not\equiv\delta_{\rm old}\pmod{p^{n-1}}\), so the new root genuinely differed even from the old root raised to \(p\) in these tests.
3. **Separate small search.** I used explicit cyclotomic polynomials for the tested orders, reduced actual powers \(X^{xd}\) modulo \(\Phi_N\), and searched directly for compatible column residues containing zero. I encoded the reduced vectors at base 256 after checking each coefficient had magnitude at most 1, so a sum of at most 18 such vectors cannot give a spurious zero by carrying. A separate exact-cover recursion added disjoint translates through the first uncovered point. There was no half-size shortcut. This reproduced 262,143 normalized sets, 1,159 tiles, 2,465 ordered spectral pairs and 2,334 with a nongenerating member through order 18. The triple counts were 1,701 at 54 and 20,412 at 162.
4. **C with \(p\nmid k\).** All supplied examples in the dedicated C driver use at least one free \(p\)-digit. I added eight cases in memory, testing both orientations. The factor tuples \((p^n,q^a,s,t)\) were \((49,9,5,2)\), \((25,4,3,7)\), \((25,4,3,1)\) and \((121,27,5,1)\). For the first two I used free \(q\)-digit sets \(G=\varnothing,\{0\},\{1\}\), respectively giving sizes \(5,15,15\) and \(3,6,6\). The last two used \(G=\{0,1\},\{0,2\}\) respectively, giving sizes 12 and 45. To reproduce them with the tree routine on lines 1154–1169, let \(z\) range over the tree with parameters \((q,a,G,x)\) and \(w\) over the untilted tree on the reflected places \(a-1-G\). For all \(x,y\in C_s\) use rows \((x^2+3x+1,z,x,x+z^2+\lfloor z/q\rfloor)\) and dual columns \((w+1,w,y,0)\), reduced in each factor. Both \(p\)-labels varied in 12 of 16 orientations. All passed deletion, the A reduction, equality of the lifted complement with (14), preservation of \(q\)-levels and the reverse construction.
5. **B with two active digits and higher powers of 2.** I used \((p,\epsilon)=(5,4),(11,8)\), \(n=3,s=3,v=2\), with rows and columns
\[
  (u+p((x+2u)\bmod p)+p^2v_1,\ x,\ (x+u)\bmod\epsilon),\qquad
  (t+p((2t+1)\bmod p)+p^2h,\ y,\ t\bmod\epsilon)
\]
for all \(p\)-digits \(u,v_1,t,h\) and \(x,y\in C_3\). Both unused coordinates range over their full groups. The pairs have \(J=\{1,3\}\). I checked both matched levels and every combination of constant row and column selections, giving \(2(5^2+11^2)=292\) projected compressed pairs. All passed. These cases realize both \(d=2>j=1\) and \(d=2<j=3\).

### Editorial and test-coverage remarks only

* On report lines 214 and 231, “full odd primary factors” makes explicit that a prime is removed with its entire exponent, so the retained modulus is coprime to it.
* On line 305, naming the forward and reverse complements separately would make the quantifiers easier to follow.
* The verifier samples large selector families on lines 457–469 and 526–533. It samples detailed local tests by size and pattern, while testing the stated normalized existence domains exhaustively. The 1,147,012 retention checks measure individual compatibility at one step. The 40 dedicated C reductions count both orientations of 20 constructed examples. Adding a permanent \(p\nmid k\) case would improve regression coverage. None of these limits affects the general proof.

The input SHA-256 digests for the report and verifier were respectively `f42c0c0f0fa130f1eb92e12973f21cb6f9dcd3c29362d22e30330dbbb3bc9e87` and `e5490f1adbcabc022443a9ce442713a39d7668a1fdf9a0a58057da094e047498`. All four source files retained their original digests. Only this audit was written.
