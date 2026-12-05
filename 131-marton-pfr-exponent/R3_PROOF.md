# Track 131 R3 — rational bounds for Marton's conjecture over binary vector spaces

The independently replayed covering exponent is **5.416866**. It improves R2 by 0.240648 at the displayed precision. Song–Yue's stated exponent remains lower. Both entropic bounds also improve R2. The three requested target inequalities remain open in this calculation.

| Result | Covering $C_{18}$ | Two laws $c_{\rm ent}$ | One law $c_{\rm sym}$ |
|---|---:|---:|---:|
| Gowers–Green–Manners–Tao, coarse comparison | 12 | 12 | 6 |
| Liao | 9 | 10 | 5 |
| Song–Yue v2, stated results | 5.286816985 | 7.792457 | 3.1434084925 |
| R1, independently replayed | $1810/221$ | $7790427/887735$ | $5537/1346$ |
| R1, conditional on three published source bounds | — | 6.133859 | 2.888515 |
| R2, independently replayed | 5.657514 | 5.910356 | 2.773797 |
| **R3, exact rational ceilings** | **$2708433/500000$** | **$1444509/250000$** | **$1350411/500000$** |
| R3, same ceilings in decimal | **5.416866** | **5.778036** | **2.700822** |

The GGMT row uses the coarse common baseline. Liao credits GGMT with the sharper two-law coefficient 11, giving $11/2$ on the diagonal. The published numerical comparisons come from the papers. Every nontrivial source coefficient in the R3 proof is constructed below. The arXiv v2 TeX bundle inspected for this calculation contained the paper sources and figures. The separate witness archive named in Appendix B was absent from that bundle. [GGMT](https://arxiv.org/abs/2311.05762) · [Liao](https://arxiv.org/abs/2404.09639) · [Song–Yue v2](https://arxiv.org/abs/2608.30336v2)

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

**Additional finite rows used or tested in Round 3.** All entropy statements below hold after fixing the inner label and averaging. In a two-type experiment they also hold before averaging the two global orientations.

* `direct` uses $R_f\le 2E(\langle u\rangle)$ for **each** representative $u$ of the output modulo the conditioning space. Conditioning lowers $R$, so it suffices to bound the unconditioned sum. Choose any one summand. Convolution admissibility bounds the increase in doubled penalty by the increase in entropy. A single input has mean penalty $t_0/2$ and mean entropy $t$. Adding the entropy offset a second time proves the claim. In the KL coordinate system the inequality reads $J_P(f)+h_f\le E(\langle u\rangle)$. A sum containing a fresh independent reference has $J_P=0$, and revealing labels can increase $J_P$ by at most the entropy loss. This proves `klupper`.
* `usub_multi` uses $\sum U(P_i)-U(\sum P_i)\ge0$. The checker requires the input dimensions to sum to the rank of the joined space and accepts up to 33 blocks. Ordinary subadditivity applies to the joint tuple and the centering terms cancel.
* For `minor`, split the independent input coordinates into $S$ and $S^c$. First observe the rows of $W$ supported inside $S$. Complete these to a basis of $W$. Revealing **all** inputs in $S$ can only reduce the remaining conditional entropy. What survives is the entropy of the projected code $W|_{S^c}$. Thus $H(W)\ge H(W\cap\mathbb F_2^S)+H(W|_{S^c})$. The rank-nullity identity gives the same inequality for centered entropies.
* `column_gain` has two versions. For deletion, choose a generator matrix of $W$ and view its image on a set $S$ of input columns as a sum $Y_S$ of independent vector-valued summands. Adding column $j$ raises entropy by $I(X_j;Y_S+v_jX_j)$, where $v_j$ is that column. Extra independent summands can only lower this mutual information. The checker compares a smaller set with the full set minus $j$ and checks that adding $j$ preserves rank in both comparisons. For contraction use the codewords supported on $S$. The checker requires that adjoining $j$ raises the dimension by one in both comparisons. A new basis vector supported on the smaller set together with $j$ also serves for the larger extension. Conditioning its output on more old basis values can only lower entropy. Both proofs give the exact signed four-term row.
* In the inner experiment write $I_W=U(W)-E(W^\circ)$ when $C\notin W$. This is the averaged information that the tuple carries about $C$. If $W\subseteq\sum M_i$ and the $M_i$ use disjoint sets of conditional copies, their tuples are independent given $C$. Data processing and subadditivity give $I_W\le\sum I_{M_i}$, the `uinfo` row. For `uminfo`, the $C$-coefficient on $W$ defines a linear functional on $W^\circ$. Extend it to the full input-coordinate space. Each input is then observed as either $Z_i$ or $C+Z_i$, and these observations determine $W$. Each costs $s/2$ on average over reflection, giving $I_W\le |\operatorname{supp} W^\circ|s/2$.

**Coordinate identities.** The checker stores a row space by a binary reduced basis. For entropies of independent copies, disjoint support components of this basis are independent. Small codes are identified by their column multiplicities up to change of basis and color-preserving permutation. A distinguished column marks the output coset in a flag. Taking the orthogonal code preserves equivalence under column permutations and is used only for testing equivalence. Equal columns of a generator or parity-check matrix can be collapsed, retaining the colors of the entire block. Expansion recovers the code up to allowed permutations. Larger unresolved codes retain their labelled basis. The unconditional experiment allows simultaneous reflection and the general experiment allows global exchange on averaged quantities.

In the literal two-law entropic and reference-transfer experiments we average each whole inequality over the two global assignments $(X,Y)$ and $(Y,X)$. The objective and normalizing distance are symmetric. Swapping the colors must simultaneously swap the reference name of a projection-transfer or proxy coordinate. Equality of ensembles used by a diagonal inverse is still checked within a single assignment. Thus an $X$-only ensemble cannot be matched with a $Y$-only ensemble merely by this averaging.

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

The `klstep` entries improve the direct KL comparison by reusing a theorem specific to the covering objective. The intermediate reference can be nonuniform, so define for **every** law $P$
$$
 m(P,V)=\max_t P(t+V),\qquad
 \mathcal K(P)=\min_V[\log|V|-H(P)-2\log m(P,V)] .
$$
For $J_P(f)=\inf_T D_{\rm KL}(f\|P*T)$ the subgroup formula is $J_P(U_V)=-\log m(P,V)$. Indeed the coset-mass argument above applies unchanged and smoothing by the uniform subgroup attains equality. The continuity, conditioning, convolution, and fresh-coordinate proofs also apply to arbitrary $P$. Consequently both the common diagonal bound and the initial KL certificate supply universal bounds $\mathcal K(P)\le b\,d(P,P)$. The universal KL chain excludes the uniform-reference positivity row `klplus`. For a uniform reference only, every candidate convolution has mass at most $1/a$ at each point, giving $J(P)+H(P)-\log a\ge0$.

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

In each recursive KL identity the doubled cost is $2J_P(f)+h_f-H(P)$. Equation (1) licenses matched or mixed moves at the previously certified KL coefficient. The cyclic and general moves still use their common-penalty coefficients. 

## 7. A reusable cyclic comparison for the KL penalty

The common proof gives a diagonal coefficient below $4.480527$ and a general coefficient $g<5.088$. Its exact inputs are $c=4480639/10^6$ and 82 cyclic pairs. The largest common contraction ratio, including the outer step, is below $0.999975102$. The first pair is $(1.0209,347.244412)$. The list contains $(3.997853,3.535922)$.

The first dedicated KL comparison gives $\mathcal K(P)<4.454063\,d(P,P)$ when $d(P,P)>0$. Twelve applications of (1) take this below $4.431201$. A second family of 32 pairs then exploits the better diagonal coefficient specifically for KL penalties. Here is why the same 32 identities can be reused at successive KL caps.

Let $B=4418337/10^6$, let $(a_i,b_i)$ be the second family, and suppose $\mathcal K(P)\le b_0 d(P,P)$ for all laws. Put $s_0=\max(1,b_0/B)$. Fix any reference $P$. The penalty $\sigma=\tau_P/s_0$ is admissible. By (1), **every ensemble** satisfies $M_\sigma\le 2\sigma(F)+B D(F,F)$. This follows by dividing (1) by $s_0$, since $M_{\tau_P}=\mathcal K(P)$. The general coefficient $5.0881$ is available for $\sigma$ from the common proof. These facts continue to hold for $\sigma/t$ whenever $t\ge1$.

Start with $t$ large enough for the cyclic initialization $(16,16)$ to license the 32 pairs for $\sigma/t$. Each `klbranch` witness uses the fixed diagonal cap $B$, the common general cap, and those same 32 cyclic pairs. The largest output ratio is below $0.999973808$. Scaling as in Section 4 sends $t$ to $\max(1,t\rho)$, eventually reaching one. The resulting valid pairs for the original $\tau_P$ are therefore **$s_0(a_i,b_i)$**. This reasoning never assumes that $B$ has already been proved for $\mathcal K$.

For each later KL outer identity the checker reads an upward rounding of the previous universal KL cap, recomputes $s_0$, and licenses the common pairs and the scaled KL pairs. Every `klself` charge uses (1) at that previous cap. This finite induction reaches $\mathcal K(P)\le b\,d(P,P)$ with $b<4.416866$. Every stored identity on this path is valid for nonuniform references. A final search also admitted uniform-only positivity. Its selected witness used zero such rows and is recorded as the last universal step. The final covering conversion is Section 6 with this $b$.

The full signed differences are checked as rational identities, including the $d=0$ case. For positive distance the unrounded numerical upper coefficients are $5.416865609553$ for covering, $5.778035133409$ for two laws and $2.700821006267$ for one law, displayed to twelve decimal places. The six-place rational ceilings in the table are strict upward roundings.

## 8. A sharper conversion for some sets

There is a second way to use the general coefficient $g$. It gives a covering exponent below $5.18$ under a condition on an identified subgroup. It also explains why the unconditional conversion above still loses something.

Fix any subgroup $V$. Put $X=U_A$, $Q=\pi_V X$, $S=\operatorname{supp}Q$, $n=\log|S|$, $q=H(Q)$, $k=\log K$, $D=\log(a/m)$, $E=\log(v/m)$ and $z=\log(a/v)=D-E$. Pick one representative in $A$ uniformly over $S$ and independently of $X$. Their sum lies in $A+A$. Its projection has law $Q+U_S$. After specifying both projection labels and the representative, its remaining entropy is $H(X|\pi_VX)$. Hence
$$d(Q,U_S)\le k-(n-q)/2.$$
For independent $R,T$, comparison of the true joint law of $(R,R+T)$ to the product of its marginals gives $J_R(T)\le I(R;R+T)=H(R+T)-H(T)$ by pushing forward to $T$. Thus $\tau_R(T)\le d(R,T)$ and $\tau_R(R)=0$. Applying the general theorem to $R,T$ gives $\mathcal K(R)\le(g+1)d(R,T)$.

Lift a minimizing subgroup for $Q$ through $\pi_V$. The mass of a lifted coset equals the corresponding $Q$-mass, and its log size increases by $\log v$. Section 6 now gives a cover by at most twice $2$ to the power
$$\min\{n+(-z)_+,\ k+q-z+(g+1)[k-(n-q)/2]\}.$$
If $v\le a$, $D+E\le bk$ and $Y=q-D$, the minimum is at most
$$\left(b+\frac{2(g+2-b)}{g+3}\right)k+Y-\frac{g-1}{g+3}E.$$
Indeed the first expression grows linearly with $n$ and the second decreases. Equating them and using $D\le bk-E$ gives the bound. In particular, if the KL witness satisfies $v\le a$ and $H(Q)-H_\infty(Q)\le k/10$, the rational ceilings $b=4.416866$ and $g=5.088$ give **$872389171/168500000<5.178$**. The unrestricted certificate supplies no such entropy-gap condition.

There is also a fibre bound. Translate a largest fibre into $V$ and call it $B$. Let $F_i$ be the uniform laws of the individual translated fibres, with the fibre index drawn uniformly over $S$. The sets $B+A_i$ occupy distinct $V$-cosets before translation. Jensen's inequality gives $\mathbb E\log|B+A_i|\le\log(Ka)-n$. With $Z=D_{\rm KL}(U_S\|Q)$ this gives
$$\mathbb E d(U_B,F_i)\le k-(n-D-Z)/2.$$
Apply the general theorem with reference $U_B$ to each $F_i$ and average. For every $W\le V$, an $A$-coset of $W$ captures at least $m/a$ times the largest $U_B$-coset mass. It follows that $\mathcal K(U_A)\le D+(g+1)[k-(n-D-Z)/2]$. Here the reverse divergence $Z$ is unrestricted. The distribution tests check both entropy estimates directly on random sets.

## 9. What the finite programs establish

The covering target needs $b<4.286816985$ through the unconditional dense-slice conversion. The remaining difference from the strongest certified $b$ is about **0.130048625**. The entropic transfer stops at about $5.778035$ and $2.700821$. A one-law constant of $2.55$ on its own would give $1+2(2.55)=6.10$ by the same dense-slice argument, since $H_\infty(\pi_V X)\le H(\pi_V X)$.

There is an exact obstruction for a specified smaller program. With the new common curve, the verifier enumerates the scalar four-copy submodularity, positivity, conditioning, convolution, inverse, complete two-component mixtures on the specified grid, and cyclic rows in `four_copy_test`. The KL version adds the fresh-coordinate bounds and both KL positivities. For the trial $857363397/200000000$ both programs have a rational feasible point with $d=1$ and objective equal to that trial. The direct matched row gives the reverse inequality. The common and KL programs contain 3,444 and 3,572 distinct nonzero rows, respectively. Their optima are **exactly** the trial. These feasible points concern four-copy programs with the stated source menu. They supply no lower bound for the full inverse theorem or for the larger search.

Discovery explored diagonal grids through 36 inputs, inner grids through 32, repeated sums and conditional fibres, triples of independent cyclic pairs, overlapping flags, column deletion/contraction, and mixtures. Larger composed comparisons can use additional literal replicas for their independently sampled distances. For a fixed LP evaluation the two-component mixture charge is $Ap^2+Bp+C$. We use its interior vertex when $A>0$ and $-B/(2A)\in(0,1)$, rationalize to denominator at most 1,000, and check the resulting rational row. The supplied pricing implementation evaluates the coefficients exactly at the dyadic point returned by HiGHS before rounding the vertex. Only the rational row and its rational multiplier enter the proof. Endpoint and previously stored weights remain available. On a numerically priced clique of three or more components we also minimized the full quadratic on the probability simplex, rounded to integer frequencies, and repriced the row. The largest denominator used by an ordinary `mix` witness is 695. Convex interpolation of source pairs cannot strengthen a fixed primal minimum of $ax+bs$ beyond the stored vertices, since the charge is linear in $(a,b)$.

The re-rooted three-variable experiment and three-pair search gave no additional positive paired-block weights in the final certificate. The winning weights include the direct representative bound, unconditional block subadditivity, column-gain rows, overlapping flags, KL recurrence, coupled entropic mixtures, and intermediate-reference costs. All 6,000 positive standalone block-subadditivity multipliers use two blocks. Some matched moves use 48 active input copies after replication. The larger block counts, paired-triple rows, `fiberpos` rows, and three-component ensembles were candidate families and have zero weight in the final data. A solver's failure to find a stronger 36-copy witness has no force as an impossibility result.

## 10. Replay

From this directory run `python3 -IBS r3_cert.py` and `python3 -B r3_stress.py`. The proof checker needs only its own source, the JSON data and the Python standard library. The separate distribution tests use NumPy and SciPy. The weights contain **180 identities and 38,343 positive rational multipliers**. Their exact sums prove all three displayed ceilings.

The stress run uses seed 13122026. Each certified row was exercised on 3,000 affine-product experiments in dimensions 2 through 8 and 2,048 nonlinear biased-binary experiments. For output ranks above eight, the latter use the probabilities of zero, one and two rare input flips and renormalize. If $N$ independent inputs have flip probability at most $2\cdot10^{-6}$, the discarded probability is at most $\binom N3(2\cdot10^{-6})^3$. For tractable ranks, 3,000 additional unrestricted-bias Bernoulli experiments use the full distribution. The KL-restricted inner tests use the actual arbitrary-reference KL projection on the binary alphabet. Independent ambient tests include nonproduct laws, exact posteriors for uniform-set fibres, and the two quotient/fibre estimates in Section 8. These floating-point experiments are falsification tests. Exactness comes from the rational identities and the row proofs.


On the delivery machine the final exact replay took 7.00 seconds. The default stress run took 90.55 seconds and completed with minimum measured nonlinear slack about $-1.73\cdot10^{-12}$. Use `python3 -IBS r3_cert.py --fractions` to print the three unrounded exact rational coefficients.

The optional discovery programs use SciPy and HiGHS. `r3_search.py` generates copy diagrams and prices cyclic and mixture rows. The subdirectory `r3_discovery` contains the large-template searches, supplementary experiments, rational recovery, and compact candidate menus. The menus supply candidate geometries to the solver. They are unnecessary for proof replay. To search the saved menus from the track directory:

```sh
python3 -B r3_discovery/run.py finish --bootstrap-only --output r3_bootstrap.json
python3 -B r3_discovery/run.py modes --data r3_bootstrap.json --output r3_proved_entropy.json
python3 -B r3_discovery/run.py modes --kl --data r3_bootstrap.json --licensed-gen r3_proved_entropy.json --output r3_proved_kl.json
python3 -B r3_discovery/run.py specialize --output r3_weights.rebuilt.json
python3 -IBS r3_cert.py --data r3_discovery/r3_weights.rebuilt.json
```

These optional programs use the existing R1 numerical recovery and R2 search helpers. The standard-library checker and the distribution tests have no R1 or R2 imports.
