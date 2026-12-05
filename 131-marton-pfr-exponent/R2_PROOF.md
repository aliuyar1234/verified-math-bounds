# Rational certificates for Marton-type inverse inequalities

Both entropic coefficients are strictly below the Round 2 targets. The certified covering exponent improves the independent Round 1 calculation. Song–Yue retain the stronger covering bound among the results compared here.

| Result | Covering $C_{18}$ | Two-law $c_{\rm ent}$ | One-law $c_{\rm sym}$ |
|---|---:|---:|---:|
| Gowers–Green–Manners–Tao, coarse comparison | 12 | 12 | 6 |
| Liao | 9 | 10 | 5 |
| Song–Yue v2, stated results | 5.286816985 | 7.792457 | 3.1434084925 |
| Round 1, independent | $1810/221$ | $7790427/887735$ | $5537/1346$ |
| Round 1, using three Song–Yue source bounds | — | $\approx 6.133858851$ | $\approx 2.888514718$ |
| **Round 2, entirely replayable rational upper bounds** | **$2828757/500000$** | **$1477589/250000$** | **$2773797/1000000$** |
| Round 2, same upper bounds in decimal | **5.657514** | **5.910356** | **2.773797** |

The six-place Round 2 ceilings are exact rational weakenings. The checker verifies each one against the stronger fraction in the data. The two entropic bounds improve even the conditional Round 1 results. Liao credits GGMT with the sharper two-law coefficient 11, which gives $11/2$ on the diagonal. The first table row retains the requested coarse baseline. [GGMT](https://arxiv.org/abs/2311.05762) · [Liao, Theorem 4](https://arxiv.org/html/2404.09639v1) · [Song–Yue, Corollary 4.17, Theorem 4.21 and Corollary A.5](https://arxiv.org/html/2608.30336v2)

The proof uses Liao's penalties and Song–Yue's cyclic comparison framework. Appendix B of Song–Yue describes a finite feasibility problem and reports success. Its witnesses were not replayed here. All 23 cyclic pairs, their contractions, and the final inverse estimates below have independent witnesses in `r2_weights.json`.

## 1. Statements

All groups are finite binary vector spaces. Logs and entropies are in bits. A sum of probability laws denotes independent convolution. Write
$$
d(P,Q)=H(P+Q)-\tfrac12[H(P)+H(Q)],\qquad
d(P,U_V)=H(\pi_V P)+\tfrac12[\log|V|-H(P)] .
$$
Here $\pi_V$ is projection onto $G/V$. The second identity follows because adding $U_V$ makes the law uniform within each occupied coset. The two-law conclusion is $\min_V[d(X,U_V)+d(Y,U_V)]\le c_{\rm ent}d(X,Y)$. The one-law conclusion is $\min_V d(X,U_V)\le c_{\rm sym}d(X,X)$. The covering conclusion gives at most $2K^{C_{18}}$ translates of one subspace of size at most $|A|$ for every nonempty $A$ with $|A+A|\le K|A|$. The inequalities include zero-distance cases without division.

## 2. Elementary initialization

Use continuous translation-invariant penalties on laws such that
$$
|\tau(P\mid D)-\tau(P)|\le I(P:D)/2 .
$$
A function of a conditional law is evaluated on each posterior and averaged. For independent summands, conditioning on $Q$ gives $|\tau(P+Q)-\tau(P)|\le [H(P+Q)-H(P)]/2$. Let $M=\min_V 2\tau(U_V)$. A diagonal coefficient $c$ proves $M\le2\tau(X)+c d(X,X)$. A cyclic pair $(a,b)$ proves
$$
M\le 2\tau(A\mid C)+ax+bs,\qquad
x=I(A:B),\quad s=I(A:C)+I(B:C)
$$
whenever the jointly distributed variables satisfy $A+B+C=0$.

For independent $A,B,C,D$ write $P=A+B,\ Q=C+D,\ R=A+C,\ S=P+Q$. Direct expansion gives
$$
d(P,Q)+d(A\mid P,C\mid Q)+ I(P:R\mid S)=d(A,C)+d(B,D).
$$
Indeed $H(A\mid P)=H(A)+H(B)-H(P)$, $H(R\mid P,Q)=H(R\mid S)-I(P:R\mid S)$ and $H(R\mid S)=H(R)+H(B+D)-H(S)$. The two fibre labels here are independent.

Minimize $d(X,Y)+[\tau(X)+\tau(Y)]/16$ over all pairs. Compactness gives a minimizer. Write $k=d(X,Y)$, $q=[d(X,X)+d(Y,Y)]/2$, and $t_0=\tau(X)+\tau(Y)$. Take independent $X_1,X_2,Y_1,Y_2$. Put $T=X_1+Y_1$, $V=X_1+Y_2$, $W=X_1+X_2$, $S=X_1+X_2+Y_1+Y_2$, and $\bar Z=S+Z$. Set $i=I(T:V\mid S)$ and $j=I(T:W\mid S)=I(V:W\mid S)$, the last equality by swapping the two $Y$'s. The independent-four-input identity on the mixed cut $(T,\bar T)$ and the same-type cut $(W,\bar W)$ gives respective sum-plus-fibre distance totals $2k-i$ and $2k-j$. On the mixed cut reverse the matched endpoints. The alternatives in a posterior of two inputs given their sum are known translates, so its fibre distance agrees and $2q=2k+j-i$. All distances are nonnegative, giving $q\le2k$.

On the mixed cut the two sum penalties together cost at most $t_0+k$, as do the two fibre penalties. The corresponding bounds on the same-type cut are $t_0+q$. Apply the conditioning and convolution rules from each summand, using $I(X:X+Y)=H(X+Y)-H(Y)$. Compare the sum pair and each realization of the fibre pair to the minimizing objective and add. This gives $i\le2k/16$ and $j\le2q/16$.

For any cyclic triple, condition on $C$ and take independent copies $Z_1,Z_2$ of $A\mid C$. With $t=H(A\mid C)$, the tuples $(Z_1,Z_2)$ and $(C+Z_1,C+Z_2)$ have common function $Z_1+Z_2$ and jointly determine $C,Z_1,Z_2$. Subadditivity given their common function gives
$$
 H(Z_1+Z_2\mid C)+H(C)+2t\le 2H(A)+2H(B).
$$
Thus $H(Z_1+Z_2\mid C)-t\le x+s$. Apply this at fixed $S$ to $T,V,\bar W$, choosing $F=T\mid W,\bar W$. Its averaged self-distance using the same conditioning label is at most $i+2j$. Its two summands are independent given the two labels. The fibre penalty bound and the convolution rule give $2\tau(F)\le t_0+q+(2k-j)\le t_0+4k$. Compare $F,F$ on each common label with the same minimum. Then $k\le i+2j+4k/16\le14k/16$, so $k=0$. Equality in convolution entropy implies that all supported translates of either minimizing law by the other input coincide. Both laws are invariant under the other's support differences. Their difference spans therefore coincide, and each law is uniform on a coset of this common span. Comparison with the starting pair proves $M\le\tau(X)+\tau(Y)+16d(X,Y)$. Applying the diagonal case to each common cyclic label proves the initial cyclic pair $(16,16)$.

## 3. From laws to ensembles

For a finite ensemble $\mathcal F=(p_i,F_i)$ write $h_F=\sum p_iH(F_i)$ and $D(F,G)=\sum p_iq_jd(F_i,G_j)$ with independent draws of the labels. If the diagonal bound holds throughout the penalty class, then
$$
M\le2\tau(\mathcal F)+cD(F,F).
$$
Define $\tau^{[N]}(Z)=\sum_j\tau(Z_j\mid Z_{<j})$. The chain rule proves the conditioning bound, and finite posterior averages are continuous, including at a zero-mass label. For $H\le G^N$, let $V_j$ be its $j$-th coordinate image when all preceding coordinates are zero. Conditional coordinates of $U_H$ are uniform on cosets of $V_j$. Hence $M_{\tau^{[N]}}=NM$, with equality on a product of minimizers. Let $Z\mid I=i$ have law $F_i^{\otimes N}$. Then $\tau^{[N]}(Z)\le N\tau(\mathcal F)+H(I)/2$ and $d(Z,Z)\le ND(F,F)+2H(I)$ by conditioning on independent labels. Divide by $N$ and take the limit. A mixture of ensembles has weights $p_i p_j$ in its distance, in particular $p^2,2p(1-p),(1-p)^2$ for two components.

The general coefficient $c+1$ follows on the mixed cut of Section 2. Apply the ensemble diagonal bound to the sum family and to the posterior family. Each costs at most $t_0+k$ in doubled penalty. Their two distances total $2k-i$. Averaging proves $M\le t_0+(c+1)k$. The posterior families on opposite sides have matching laws up to translations determined by their sum labels.

## 4. The finite comparison

**Outer diagram.** Take independent input copies. In the diagonal experiment all have law $X$. Set $t=H(X)$ and $t_0=2\tau(X)$. In the general experiment average two orientations that interchange $X,Y$ globally, with $t=[H(X)+H(Y)]/2$ and $t_0=\tau(X)+\tau(Y)$. A binary row subspace $W$ represents the tuple of linear forms whose coefficients form any basis. Use $E(W)=H(Z_W)-t\dim W$, with the orientation average in the general experiment. A flag $f=(W,v)$, $v\notin W$, denotes $Z_v\mid Z_W$. Let $h_f=E(W+v)-E(W)$, the averaged entropy offset from $t$, and $R_f=2\tau(f)-t_0+h_f$. The objective is $L=M-t_0$.

**Inner diagram.** Given $C$, take independent $Z_i$ of law $A\mid C$ from a cyclic triple. Use conditional entropy averaged over $C$ in $E$, $t=H(A\mid C)$, and $t_0=2\tau(A\mid C)$. Let $U(W)$ be unconditional tuple entropy on $(C,Z_1,\ldots)$ minus $\dim(W)t$, averaged over the experiment and the reflection $Z_i\mapsto C+Z_i$. Then $U(C)=s-x$ and $U(Z_i)=U(C+Z_i)=s/2$. If the row of $C$ belongs to $W$, then $U(W)=s-x+E(W^\circ)$, where projection deletes that coordinate. Otherwise $U(W)\ge E(W^\circ)$ by conditioning. These formulas follow from $H(A,B)=H(C)+t$. Unconditional flags have the corresponding averaged $R_f$. They agree with their conditional flags when their conditioning includes $C$.

A further experiment uses independent pairs $(C_i,A_i)$ from the same cyclic law. Its tuples use ordinary entropy minus rank times $t$, averaged over global reflection $A_i\mapsto A_i+C_i$. Independent blocks add and a single pair agrees with the unconditional experiment on $(C,Z_1)$. Permutations move whole pairs.

**Elementary rows.**

1. For $F=E,U$, or the independent-triple entropy, $F(P)+F(Q)-F(P\cap Q)-F(P+Q)\ge0$. The intersection tuple is a common function. Conditional subadditivity proves the inequality, and the dimensions cancel. Ordinary entropy is monotone. For independent inputs $E(P)\ge0$ by conditioning on nonpivot inputs, leaving an invertible linear image of independent pivot inputs. The same proof applies to a matrix of independent labelled posterior blocks after conditioning on their labels, with their averaged input entropy subtracted. These are the `fiberpos` rows.
2. A reflection row applies the preceding inequality to $P$ and its reflection $Q$. If $P$ is a direct sum of listed row spaces, subadditivity bounds its entropy above by the sum of their entropies, and likewise on the reflected side. The verifier checks the span and dimension sum.
3. Further conditioning from $g$ to $f$ gives $0\le R_g-R_f\le2(h_g-h_f)$. For an independent conditional convolution $f=g*h$, $0\le R_f-R_g\le2(h_f-h_g)$. Both follow from the penalty definition. Output representatives can be shifted by known conditioning vectors. An independent conditioning block contributing only a known translate can be removed. More generally put $f=(W,v),g=(K,u)$ and $B=W+K+\langle u+v\rangle$, with $u\notin B$. The outputs agree up to a known translate after conditioning on $B$. Applying the conditioning bounds twice gives $R_f\le R_g+2(h_f-h_{u\mid B})$.
4. An inverse row uses $D(f,g)=H(Z_{v+u}\mid Z_W,Z_K)-[H(f)+H(g)]/2$ on disjoint supports. A general comparison applies at each independent pair of labels. A diagonal comparison uses matching ensembles or a weighted union and Section 3. Replicas preserve the input types.
5. For a cyclic quotient take $K\subset W\subset T=W+\langle v\rangle$ with both codimensions one. Take $b\in W\setminus K$, $J=K+\langle v\rangle$, $J'=K+\langle v+b\rangle$. Given $Z_K$, the three middle spaces supply a cyclic triple. For the selected posterior $Z_v\mid Z_W$, the charges are $x_f=F(J)+F(J')-F(T)-F(K)$ and $s_f=2F(W)+F(J)+F(J')-2F(T)-2F(K)$. The row is $a x_f+b' s_f+R_f-h_f-L\ge0$ for a licensed pair $(a,b')$. The unconditional and independent-triple experiments can use any selected flag with its corresponding penalty. One can also rotate the original triple. From $A\mid C$ to $A\mid B$ the doubled penalty increases by at most $I(A:C)+I(A:B)$. Averaging with the reflected orientation gives the pair $(1+b',(1+a+b')/2)$.
6. In ordinary reference diagrams the entropy coordinates are unnormalized. Use $\tau(P)=d(X,P)$ for one law and $\tau(P)=[d(X,P)+d(Y,P)]/2$ for two. Disjoint reference inputs compute these costs exactly. For independent $R$, the change of $d(R,P)$ under conditioning is $I(P:D)/2-I(R+P:D)$. Data processing proves admissibility.

**Coordinate identities.** The checker stores a row space by a binary reduced basis. For entropies of independent copies, disjoint support components of this basis are independent. Small codes are identified by their column multiplicities up to change of basis and color-preserving permutation. A distinguished column marks the output coset in a flag. Taking the orthogonal code preserves equivalence under column permutations and is used only for testing equivalence. Equal columns of a generator or parity-check matrix can be collapsed, retaining the colors of the entire block. Expansion recovers the code up to allowed permutations. Larger unresolved codes retain their labelled basis. The unconditional experiment allows simultaneous reflection and the general experiment allows global exchange on averaged quantities.

**Contraction.** Each entry expands to $\gamma N-L=\sum_j w_j r_j$ with rational $w_j>0$. Here $N$ is the original distance or the target charge $a_i x+b_i s$. Start at a scale $\lambda\ge1$ large enough for Section 2's bound 16 to imply every diagonal and cyclic source at that scale. Equivalently, the unscaled hypotheses hold for $\tau/\lambda$ on every chain power. All penalty comparisons used in the arithmetic are valid for this scaled penalty. In the ensemble step for a chain power of $\tau/\lambda$, the needed higher powers are the corresponding higher powers of $\tau$ divided by $\lambda$. Let $\rho$ be the maximum of the outer output divided by the input $c$ and all inner output ratios. Exact replay gives $\rho<1$. Rescaling establishes all hypotheses at $\max(1,\lambda\rho)$. Finitely many iterations reach one, and one last outer comparison gives the saved diagonal coefficient. Every following comparison uses an independently established source.

## 5. Subgroup transfer for the entropic bounds

The ordinary two-law theorem with coefficient $b_2$ implies the following statement for any two finite ensembles. There is **one subgroup** satisfying
$$
\mathbb E_i d(F_i,U_V)+\mathbb E_j d(G_j,U_V)\le b_2D(F,G).
$$
For equal ensembles the doubled one-law coefficient $b_1=2c_{\rm sym}$ applies. To prove this, draw a common label and form $Z\mid i\sim F_i^{\otimes N}$, and independently $Z'\mid j\sim G_j^{\otimes N}$. For any subgroup $H\le G^N$, use its successive coordinate fibres $V_l$ as in Section 3. Conditioning additionally on the label and the preceding individual inputs to the sum gives
$$
H(Z+U_H)\ge \sum_l\mathbb E_i H(F_i+U_{V_l}).
$$
Also $H(Z)\le N\mathbb E_i H(F_i)+H(i)$ and $\log|H|=\sum_l\log|V_l|$. Therefore $d(Z,U_H)\ge\sum_l\mathbb E_i d(F_i,U_{V_l})-H(i)/2$, with the corresponding inequality for $Z'$. Conditioning on the two independent labels gives $d(Z,Z')\le ND(F,G)+H(i)+H(j)$. Apply the ordinary theorem, choose a coordinate at most the average, and let $N$ increase. For equal input distributions use the ordinary one-law inequality on $Z$.

For a fixed reference $R$ and candidate ensemble $f$, put
$$
J_R^\pi(f)=\max_{W\le G}\,[H(\pi_W R)-\mathbb E H(\pi_W f)] .
$$
For every subgroup $V$,
$$
d(R,U_V)-\mathbb E d(f,U_V)
\le J_R^\pi(f)+\tfrac12[h_f-H(R)] ,
$$
where $h_f$ in this section is actual averaged entropy. The maximum is outside the posterior average. Each projected entropy decreases on conditioning, by at most the ordinary entropy loss. It increases on independent convolution, by at most the ordinary gain, since the gain is mutual information with the added independent summand. These inequalities hold for every fixed $W$, so their two-sided difference bounds pass to the maximum. The reference itself has transfer cost zero, and $W=G$ proves nonnegativity.

For output $Z_v\mid Z_D$, extend $D$ to $L$ with $v\notin L$. Choose $u=v+\ell$, $\ell\in L$, with a coordinate $i$ of type $R$ in $u$, and let $K=\{t\in L:t_i=0\}$. Given $Z_K$, the output $Z_u$ contains a fresh $R$. For every $W$, $H(\pi_W Z_u\mid Z_K)\ge H(\pi_W R)$. Revealing $Z_L$ costs at most $I(Z_u:Z_L\mid Z_K)$. At that refinement $Z_u,Z_v$ differ by a known translate. Thus $J_R^\pi(f)\le I(Z_u:Z_L\mid Z_K)$. For the overlapping flags in Section 4 the same argument gives $J_R^\pi(f)\le J_R^\pi(g)+h_g-h_{u\mid B}$.

For one law, an inverse move to $f$ costs $2J_X^\pi(f)+h_f-H(X)+b_1D(f,f)$, by the subgroup transfer and the ensemble theorem. A mixture averages the transfer costs and uses its independently sampled distance. For a general move to $f,g$, the two-law coefficient applies with transfer costs from $X$ to both components. For two laws the corresponding cost is
$$
 J_X^\pi(f)+J_Y^\pi(g)+\tfrac12[h_f+h_g-H(X)-H(Y)]+b_2D(f,g).
$$
A matched ensemble uses $b_1$ and both reference transfers to the same ensemble.

For two references there is a further choice. Let the witness subgroup satisfy the one-law theorem for the union of ensembles with probabilities $p,1-p$. Assign the two reference laws to its components by any nonnegative two-by-two matrix with row sums $1,1$ and column sums $2p,2(1-p)$. Summing the pointwise subgroup comparisons with these four weights pays each original reference exactly once. The mixture distance still uses independent labels. The `qcouple` rows use the two endpoint assignments, including the direct pairing at $p=1/2$.

Finally a cyclic or matched move may use an intermediate reference ensemble. Define
$$
 B_R(f)=\inf_g[D(g,f)+J_R^\pi(g)+(h_g-H(R))/2].
$$
The two labels in $D(g,f)$ are independent. Each stored `proxycap` bounds this quantity above using an explicit $g$. For the cyclic lower row, use the common penalty $P\mapsto\mathbb E_g d(g,P)$. The cyclic theorem bounds its subgroup minimum by $2D(g,f)+ax_f+bs_f$. Transfer from $g$ to the original reference at that subgroup. After taking the infimum this gives $2\min_V d(R,U_V)\le 2B_R(f)+ax_f+bs_f$. For two references, use the average of their two proxy penalties and choose the two proxy ensembles independently. This gives the charge $B_X(f)+B_Y(f)$. The same proof with a diagonal inverse source gives the matched rows. The infima are finite since entropies on a fixed group are bounded. Different moves can produce different subgroups because the common left side is a minimum.

The data first certifies the ordinary entropic bounds using exact reference entropies. Each subsequent transfer entry uses only previously proved one-law and two-law bounds. The verifier checks the direction of their caps. Several inputs are rounded upward to keep the arithmetic compact. This is a finite induction.

## 6. The KL calculation and the covering loss

Put $a=|A|$, $J(P)=\inf_T D_{\rm KL}(P\|U_A*T)$ and $\tau_A(P)=J(P)+[H(P)-\log a]/2$. Translates of $U_A$ have a convex hull containing $U_G$. KL joint convexity gives convexity of $J$ and $J+H$ is an infimum of affine cross-entropies, hence concave. For continuity, smooth each candidate law with a positive fraction $\epsilon U_G$. This changes the infimum by at most $-\log(1-\epsilon)$ and gives a continuous minimum over a compact set. Jensen's inequality for the two functions gives
$$
 0\le \mathbb E J(P\mid D)-J(P)\le I(P:D).
$$
Thus the averaged penalty is admissible. Adding independent noise contracts $J$, by data processing. The reverse bound follows by viewing a summand as a known translate of the sum after revealing the other summand. The same two directions hold for posterior ensembles on disjoint supports. A fresh $U_A$ summand makes $J$ zero.

In the notation of the fresh-coordinate comparison in Section 5, take $i$ of type $U_A$. Given $Z_D$, sample the refinement $Z_L$, use an independent draw from the law of $Z_u\mid Z_K$, and shift by $Z_\ell$. This comparison is a convolution with $U_A$ since $K$ omits the fresh coordinate. Retaining $Z_L$ in the actual and comparison experiments gives KL divergence $I(Z_u:Z_L\mid Z_K)$ after averaging. Discarding $Z_L$ proves $\mathbb E J(Z_v\mid Z_D)\le I(Z_u:Z_L\mid Z_K)$. The overlapping-flag comparison $J(f)\le J(g)+h_g-h_{u\mid B}$ also follows immediately from the conditioning bounds applied to the common refined posterior. KL and projection transfer use different functionals in their respective diagrams.

At $U_V$ let $v=|V|$ and $m=\max_t|A\cap(t+V)|$. Every candidate $Q=U_A*T$ satisfies $Q(V)\le m/a$. Hence $D_{\rm KL}(U_V\|Q)\ge-\log Q(V)\ge\log(a/m)$. Using $T=t+U_V$ for a maximizing coset gives $Q(z)=m/(av)$ on $V$ and equality. Consequently
$$
2\tau_A(U_V)=\log(a/m)+\log(v/m).
$$
Both terms are nonnegative. At $U_A$ the penalty vanishes. The independently certified KL comparison gives $2\tau_A(U_V)\le c_{\rm KL}\,d(U_A,U_A)$ for some $V$, and $d(U_A,U_A)\le\log K$ by the support of the sum.

Take a densest slice $B=A\cap(t+V)$ and one representative from each $V$-coset meeting $A$. Their translates of $B$ are disjoint in $A+A$, so the coset count is at most $Ka/m$. When $v>a$, pass to a subspace of $V$ of size $2^{\lfloor\log_2 a\rfloor}$, paying at most $2v/a$. Thus $2K\max(a,v)/m\le2K^{1+c_{\rm KL}}$ suffices. The common diagonal coefficient is also available for $c_{\rm KL}$.

The factor $K$ has a concrete obstruction if the only information about the witness is its dense slice. Take a subspace $V_0$ of size $N$ and $t$ linearly independent new directions modulo $V_0$. For $A=V_0\cup\{e_1,\ldots,e_t\}$ and $V=V_0$, the parameters are $v=m=N$, $a=N+t$, the coset count is $t+1$, and $|A+A|=(t+1)N+\binom{t}{2}$. Let $N$ grow much faster than $t^2$. Both $av/m^2$ and $\max(a,v)/m$ tend to one while the coset count and $K$ grow together. This excludes dropping the factor for that particular witness by an inequality in the slice parameters alone. The special case $a=v=m$ itself is just a coset with $K=1$. The example places no lower bound of $1+c_{\rm KL}$ on the optimal covering exponent.

### A dedicated recurrence for the KL objective

The ten `klstep` entries improve the direct KL comparison by reusing a theorem specific to the covering objective. The intermediate reference can be nonuniform, so define for **every** law $P$
$$
 m(P,V)=\max_t P(t+V),\qquad
 \mathcal K(P)=\min_V[\log|V|-H(P)-2\log m(P,V)] .
$$
For $J_P(f)=\inf_T D_{\rm KL}(f\|P*T)$ the subgroup formula is $J_P(U_V)=-\log m(P,V)$. Indeed the coset-mass argument above applies unchanged and smoothing by the uniform subgroup attains equality. The continuity, conditioning, convolution, and fresh-coordinate proofs also apply to arbitrary $P$. Consequently both the common diagonal bound and the initial KL certificate supply universal bounds $\mathcal K(P)\le b\,d(P,P)$. The verifier excludes the optional uniform-reference-only positivity row from the universal KL chain.

Here is the transfer needed to iterate such a bound. For any finite ensemble $F_i$,
$$
\mathcal K(P)\le bD(F,F)+2\mathbb E_i J_P(F_i)+h_F-H(P).
\tag{1}
$$
First, $\mathcal K(P^{\otimes N})=N\mathcal K(P)$. For any $H\le G^N$, expose the coordinates of a fixed coset in order. Given a compatible prefix, the next coordinate belongs to one coset of the successive fibre $V_j$. Independence bounds the total mass by $\prod_j m(P,V_j)$. Use $\log |H|=\sum_j\log|V_j|$ for one inequality and the product of a minimizing subgroup for the other.

For rational ensemble weights choose a periodic label word of length $m$ with those frequencies. Repeat it to length $N$, a multiple of $m$, and take a uniformly random cyclic shift. Given that shift, draw the coordinates independently from the indicated $F_i$. Choose comparison laws $Q_i=P*T_i$ achieving $J_P(F_i)$, or within $\epsilon$ and positive on the support. Under each shifted product, the mean per-coordinate log likelihood ratio against the product of the $Q_i$ is at most $\bar J+\epsilon$, where $\bar J=\mathbb E J_P(F_i)$. Its variance is $O(1/N)$ because the alphabets and list of laws are finite. On each shift trim to the event that the per-coordinate ratio in logarithms is at most $\bar J+2\epsilon$ and renormalize. The discarded mass is $o(1)$ uniformly in the finitely many shifts.

Let $Z$ be the mixture of the trimmed laws. Pointwise it is bounded by $2^{N(\bar J+2\epsilon)+o(N)}$ times a single convolution with $P^{\otimes N}$, since mixing the comparison products mixes their shift laws. Thus for **every** $H$, $m(Z,H)\le 2^{N(\bar J+2\epsilon)+o(N)}m(P^{\otimes N},H)$. Applying this at the optimizer for $Z$ gives
$$
 N\mathcal K(P)\le\mathcal K(Z)+2N(\bar J+2\epsilon)+H(Z)-NH(P)+o(N).
$$
The untrimmed mixture has entropy $Nh_F+O(\log m)$. Its self-distance is at most $ND(F,F)+O(\log m)$ because two independent shifts give independent labels with the prescribed marginals at every coordinate. Trimming changes each entropy by $o(N)$. For instance couple the two laws with mismatch probability $\delta=o(1)$; the mismatch indicator gives an entropy difference at most $H_{\rm bin}(\delta)+\delta N\log |G|$. The self-sums have mismatch probability at most $2\delta$. Apply $\mathcal K(Z)\le b\,d(Z,Z)$ and take the two limits. Arbitrary real weights follow by continuity, or the rational case alone suffices for the stored rows. This proves (1).

In each recursive KL identity the doubled cost is $2J_P(f)+h_f-H(P)$. Equation (1) licenses matched or mixed moves at the previously certified KL coefficient. The cyclic and general moves still use their common-penalty coefficients. The exact chain goes from $4.665741902245$ as an upward-rounded direct bound to an upper bound below $4.657514$.

## Exact bottleneck for R3

The common comparison starts at $c=9351/2000$. All 23 cyclic targets contract simultaneously, with maximum ratio below $0.999866$ including the diagonal. The independent diagonal output is below $4.674793$ and the general output is below $5.262048$. The first KL-specific outer comparison lowers the diagonal to $4.665742$. The recurrence (1) lowers it again to $4.657514$. Beating Song–Yue through this conversion would require a KL coefficient below $4.286816985$. The remaining gap is about $0.371$. The requested covering exponent below 5 requires a coefficient below 4.

Two rational feasible primal points isolate a finite obstruction. Start with **all** scalar flags on four copies, ordinary submodularity, normalized entropy positivity, the two directions of conditioning and convolution, matched and general inverse moves, mixtures with weights $1/5,1/4,1/2,3/4,4/5$, and every licensed cyclic pair. Cyclic rows range over all labelled quotient flags. Penalty chains start from representatives after removal of independent irrelevant conditioning. The KL test also includes both basic positivity inequalities and all its fresh-coordinate flags for refinements fitting these four copies. The general inverse charge in these obstruction tests is the trial diagonal charge plus one.

| Four-copy test | Trial charge | Feasible primal objective at $d=1$ | Distinct inequalities |
|---|---:|---:|---:|
| Common penalty | 4 | 4 | 1,084 |
| Uniform-reference KL | $857363397/200000000$ | $857363397/200000000$ | 1,212 |

The matching root row supplies the reverse inequality in either finite LP. The optima in the table are therefore exact. The checker regenerates all the inequalities and tests every stored primal coordinate in rational arithmetic. The Song–Yue number in the second row is a **trial parameter** in a noncontraction test. It licenses no step of the inverse proof. These abstract feasible points need not arise from distributions. They identify a limitation of the specified four-copy programs, and leave open stronger cyclic charges, other entropy constraints and different covering arguments.

In a separate numerical control, restricting each evaluated marginal to six, seven or eight inputs in the sparse exact-reference menu gave symmetric coefficients about $3.03630,3.03630,3.03630$ and two-law coefficients about $6.31654,6.31654,6.26685$. All 23 cyclic pairs were present. Larger structured diagrams and the subgroup transfers in Section 5 gave the certified improvements. In the corresponding six-, eight- and ten-copy KL menu the symmetric tilt returned the direct diagonal row at about $4.674792$ on each run. More copies alone gave no gain in that menu.

For the asymmetric control, let $\tau_\alpha=[J+\alpha(H-\log |A|)]/[2\max(\alpha,1-\alpha)]$. Its conditioning charge is at most half the entropy loss, so the common source coefficients apply. At a subgroup the doubled penalty is the weighted mean of $\log(a/m)$ and $\log(v/m)$ divided by $\max(\alpha,1-\alpha)$, with weights $1-\alpha,\alpha$. Turning it into the maximum needed for the cover can cost a factor $\max(\alpha,1-\alpha)/\min(\alpha,1-\alpha)$. At both $\alpha=2/5$ and $3/5$ the six-, eight- and ten-copy controls gave a covering exponent about $8.01219$, compared with $5.67480$ for $\alpha=1/2$ in the same control. These are exploratory solver outputs. The proved covering bound uses the symmetric KL recurrence.

## Reproduction and tests

Run `python3 -IBS r2_cert.py` from this directory. The isolated interpreter disables site packages. The checker imports only the standard library, constructs the typed rows and checks 73 identities with 6,131 positive rational multipliers. It also checks both primal obstructions. All numerical claims of the proof can be replayed with `r2_cert.py` and `r2_weights.json` alone.

Run `python3 -B r2_stress.py` for the separate distribution tests with NumPy and SciPy. With seed 13122026, all 1,324 distinct typed row instances passed 3,000 affine-product experiments in dimensions 2 through 8 and 2,048 additional biased binary experiments per row. Binary laws can be embedded on a line of any of these ambient groups. For the latter experiments, ranks up to eight use a full Walsh transform. Larger ranks use all patterns with zero, one or two rare input flips and renormalize. For $n$ active inputs the omitted mass is at most $\binom n3(2\cdot10^{-6})^3$. This part of the stress run is a controlled numerical approximation. Another 3,000 unrestricted-bias binary experiments per tractable row and 2,500 ambient experiments included random nonproduct laws, exact subgroup-reference divergences, and nonsubgroup covering sets in the four-element group. The smallest measured row slack was about $-7.4\cdot10^{-13}$, within floating-point tolerance. These tests are separate from the exact proof.

The discovery programs use SciPy sparse matrices and HiGHS. `r2_search.py` constructs, separates and solves template rows. Its `iterate` mode samples frontier directions and intersects adjacent support lines. For example, `R2_CUT=1 R2_PEEL=1 R2_RECT=36 python3 -B r2_search.py iterate --steps 2 --progress candidate.json` runs two discovery rounds on structured rectangles. The peel step discards a row when a nontarget coordinate could have only one uncancellable sign. The cut step prices omitted rows against the current LP solution. `R2_FROM=r2_weights.json` adds the previously certified common-comparison row geometries. `comparison --mode two --resume r2_weights.json --cap 4 --large 6 --depth 6` runs the copy-limited reference control. `r2_transfer.py` searches the reference-transfer, coupled-mixture, and intermediate-reference rows. Its `--kl` option searches the dedicated min-entropy recurrence. For its optional optimization runs, use a separate copy of the certificate as `--data`; it appends improved stages to that file.
