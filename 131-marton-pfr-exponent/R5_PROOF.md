# Track 131, Round 5

If a nonempty finite subset $A$ of a binary vector space satisfies $|A+A|\le K|A|$, then at most $2K^{4.9980864}$ translates of a single subspace of size at most $|A|$ cover $A$. Both entropic bounds cross their requested thresholds as well. The proof starts from the elementary coefficient 16. Song–Yue's published diagonal bound implies the universal KL comparison used in the fourth column.

| Quantity | Strict R5 upper bound | Gain over R4 | Gain over Song–Yue | Margin below 5, 4, 5.25 or 2.5 |
|---|---:|---:|---:|---|
| Covering $C_{18}$ | 4.9980864 | 0.077917 | 0.288730 | 0.0019136 |
| Universal $c_{\rm KL}$ | 3.9980864 | 0.077917 | 0.288730 | 0.0019136 |
| Two-law $c_{\rm ent}$ | 5.2156652 | 0.158970 | 2.576791 | 0.0343348 |
| One-law $c_{\rm sym}$ | 2.4347052 | 0.088041 | 0.708703 | 0.0652948 |

The three margin columns round down. The comparison uses Song–Yue’s $1057363397/200000000$ for covering, $857363397/200000000$ for the diagonal, $7792457/1000000$ for the two-law coefficient, and $1257363397/400000000$ for the one-law coefficient. The terminal uniform-set and universal KL witnesses are checked separately. [Certificate data](r5_weights.json) · [Standalone verifier](r5_cert.py) · [Song–Yue manuscript](https://arxiv.org/abs/2608.30336v2)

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

**Further finite inequalities.** All entropy statements below hold after fixing the inner label and averaging. In a two-type experiment they also hold before averaging the two global orientations.

* `direct` uses $R_f\le 2E(\langle u\rangle)$ for **each** representative $u$ of the output modulo the conditioning space. Conditioning lowers $R$, so it suffices to bound the unconditioned sum. Choose any one summand. Convolution admissibility bounds the increase in doubled penalty by the increase in entropy. A single input has mean penalty $t_0/2$ and mean entropy $t$. Adding the entropy offset a second time proves the claim. In the KL coordinate system the inequality reads $J_P(f)+h_f\le E(\langle u\rangle)$. A sum containing a fresh independent reference has $J_P=0$, and revealing labels can increase $J_P$ by at most the entropy loss. This proves `klupper`.
* `usub_multi` uses $\sum U(P_i)-U(\sum P_i)\ge0$. The checker requires the input dimensions to sum to the rank of the joined space and accepts up to 33 blocks. Ordinary subadditivity applies to the joint tuple and the centering terms cancel.
* For `minor`, split the independent input coordinates into $S$ and $S^c$. First observe the rows of $W$ supported inside $S$. Complete these to a basis of $W$. Revealing **all** inputs in $S$ can only reduce the remaining conditional entropy. What survives is the entropy of the projected code $W|_{S^c}$. Thus $H(W)\ge H(W\cap\mathbb F_2^S)+H(W|_{S^c})$. The rank-nullity identity gives the same inequality for centered entropies.
* `column_gain` has two versions. For deletion, choose a generator matrix of $W$ and view its image on a set $S$ of input columns as a sum $Y_S$ of independent vector-valued summands. Adding column $j$ raises entropy by $I(X_j;Y_S+v_jX_j)$, where $v_j$ is that column. Extra independent summands can only lower this mutual information. The checker compares a smaller set with the full set minus $j$ and checks that adding $j$ preserves rank in both comparisons. For contraction use the codewords supported on $S$. The checker requires that adjoining $j$ raises the dimension by one in both comparisons. A new basis vector supported on the smaller set together with $j$ also serves for the larger extension. Conditioning its output on more old basis values can only lower entropy. Both proofs give the exact signed four-term row.
* In the inner experiment write $I_W=U(W)-E(W^\circ)$ when $C\notin W$. This is the averaged information that the tuple carries about $C$. If $W\subseteq\sum M_i$ and the $M_i$ use disjoint sets of conditional copies, their tuples are independent given $C$. Data processing and subadditivity give $I_W\le\sum I_{M_i}$, the `uinfo` row. For `uminfo`, the $C$-coefficient on $W$ defines a linear functional on $W^\circ$. Extend it to the full input-coordinate space. Each input is then observed as either $Z_i$ or $C+Z_i$, and these observations determine $W$. Each costs $s/2$ on average over reflection, giving $I_W\le |\operatorname{supp} W^\circ|s/2$.

**Symmetrizing the cyclic input.** Fix a cyclic triple and take $N$ independent copies. A single independent fair bit selects either $(A^N,B^N,C^N)$ or $(B^N,A^N,C^N)$. Write the resulting triple as $(A',B',C')$. It is cyclic and its first two coordinates are exchangeable. At every label $C'=c$, the law of $A'$ is invariant under translation by $c$. The joint law of $(C',Z_1,\ldots,Z_m)$ is therefore invariant under replacing any chosen subset of the conditionally independent $Z_i$ by $Z_i+C'$.

For the chain penalty of Section 3, revealing the fair bit after observing $C'$ changes the averaged penalty by at most $1/2$. Given the bit, one obtains the original product posterior or its translate by $C'$, hence exactly $N\tau(A\mid C)$ in either case. Also $H(C')=NH(C)$, $H(A',C')=NH(A,C)+e_1$ and $H(A')=H(B')=N[H(A)+H(B)]/2+e_2$, with $0\le e_1,e_2\le1$ by conditioning on the bit. Consequently $x'=Nx+O(1)$ and $s'=Ns+O(1)$. A comparison proved for exchangeable triples on every chain power holds for the original triple upon dividing by $N$ and taking $N$ to infinity. This reduction applies at each fixed bootstrap scale.

In the KL-specific inner proof one uses $P^{\otimes N}$ as reference. The KL projection of a product target $F_1\otimes\cdots\otimes F_N$ onto the convolutions of $P^{\otimes N}$ is $\sum_i J_P(F_i)$. Under any comparison convolution, the output at coordinate $i$ given its preceding outputs is a convolution of $P$ with the posterior of the shift at $i$. The KL chain rule gives the lower bound. Products of optimal comparisons give equality. Section 6 proves additivity of the subgroup minimum for product references. These facts give the same symmetrization reduction at every fixed scaling of the KL penalty.

When a row space $W$ omits the label axis $C$, projection onto the copy axes is injective on $W$. The coefficient of $C$ is a linear functional of this projection and extends to the full copy space. Flipping coordinates according to that functional removes all label bits. For a flag with output $v$, the extension also removes its label bit if $v^\circ$ is outside the projected conditioning space. Otherwise $v$ differs from $C$ by an observed form, so the output can be represented by $C$. If the conditioning already contains $C$, the ordinary conditional calculation applies. This proves both stronger coordinate identifications used by the checker.

**Channel comparisons added in Round 5.** Let $f,g,h$ be posterior experiments on independent inputs, after conditioning on their independent labels and, in an inner diagram, on the common outer label. Use $h(f)$ for mean output entropy, with the common offset removed when required. An offset cancels in each comparison below.

* For `noise_gain`, let $F,G,H$ be independent conditional draws. The increase from $G$ to $G+F$ is $I(F;G+F)$. Adding independent $H$ can only reduce it. Thus $H(F+G)+H(G+H)\ge H(G)+H(F+G+H)$. Conditioning on $G$ as an extra summand also shows $H(F+H)\le H(F+G+H)$, yielding the entropic Ruzsa triangle used by `triangle`.
* Write $f\star g$ for one input observed through the sum of the two, including both component labels. For `series_gain` take $G$ as the central input and observe $G+F$ and $G+H$. These observations are independent given $G$. Consequently $I(G;G+H\mid G+F)\le I(G;G+H)$, and $h(f\star g)+h(g\star h)\le h(g)+h((f\star g)\star h)$. The second-stage observations determine the two differences with $G$ and conversely. Translation by a known observation preserves posterior entropy.
* For `channel_loss`, refine the conditioning of output $V$ from $K$ to $W$, with $K\subseteq W$. Let $N$ be independent noise from a further posterior experiment. Condition first on its label. Data processing gives $I(V+N;W\mid K)\le I(V;W\mid K)$. At the fine label either output may be shifted by a known quantity. Subtract the two conditional entropy losses and average.
* A conditional coordinate cover on $m\ge2$ forms uses all $m$ faces obtained by omitting one form. Given the common base, expand face entropies in the same coordinate order. Each retained coordinate in a face has at most the conditioning it has in the full tuple. Each occurs $m-1$ times. The sum of face entropies is therefore at least $(m-1)$ times the full conditional entropy. The binary forms extend the chosen base independently, so the centered rank terms also cancel. This proves the `shearer` and `ushearer` rows.
* For `lift_ineq`, replace each formal input by a disjoint copy of a fixed posterior experiment $f$. Condition on all its component labels. Entropy of a formal code is the entropy of its expanded rows and labels, minus the entropy of those labels. Center by $\dim(W)h(f)$. A marked posterior has the expanded conditioning and marked output; subtract $2\tau(f)+h(f)$ from its potential. These are precisely the coordinates of the elementary comparison on independent posterior blocks. The allowed primitives are entropy inequalities for independent inputs, or the direct upper bound proved in this section. The latter uses one constituent summand and then averages the component labels. Replicating an odd-width flag in a typed diagram rounds the spacing up to the next even position. In the exact parity check, replicating one $X$ in the `fiberpos` sum gives positions 0 and 2, both of type $X$. Reverting to positions 0 and 1 makes this check fail.
* In the independent-pair experiment every block may independently flip its own endpoint by its own label. More generally, draw two independent blocks, each with a label $C_i$ and two conditionally independent endpoints. Fixing both labels leaves four independent endpoint draws, and each law is invariant under translation by its own label after the product symmetrization. Thus any subset of the four flips, either within-block permutation, and exchange of the blocks preserve the joint law. A row space supported separately on the two blocks has additive entropy; otherwise its orbit is represented by the lexicographically least transformed reduced basis. Shannon submodularity on these six coordinates proves `cluster_sub`. The finite reduction from a general cyclic law is the same symmetrization argument above. Independent pairs with only one endpoint per label admit the corresponding independent flips.

**Coordinate identities.** The checker stores a row space by a binary reduced basis. For entropies of independent copies, disjoint support components of this basis are independent. Small codes are identified by their column multiplicities up to change of basis and color-preserving permutation. A distinguished column marks the output coset in a flag. Taking the orthogonal code preserves equivalence under column permutations and is used only for testing equivalence. Equal columns of a generator or parity-check matrix can be collapsed, retaining the colors of the entire block. Expansion recovers the code up to allowed permutations. Larger unresolved codes retain their labelled basis. The symmetrized unconditional experiment allows independent label flips as proved above. The general experiment allows global exchange on averaged quantities.

In the literal two-law entropic and reference-transfer experiments we average each whole inequality over the two global assignments $(X,Y)$ and $(Y,X)$. The objective and normalizing distance are symmetric. Swapping the colors must simultaneously swap the reference name of a projection-transfer or proxy coordinate. Equality of ensembles used by a diagonal inverse is still checked within a single assignment. Thus an $X$-only ensemble cannot be matched with a $Y$-only ensemble merely by this averaging.

**Simultaneous contraction.** Write $c$ for the diagonal trial and $g$ for the general trial. The latter asserts $M\le\tau(X)+\tau(Y)+g\,d(X,Y)$. The initialization in Section 2 supplies a finite initial scale for both and for every proposed cyclic source. In each identity the verifier checks $\gamma N-L=\sum_j w_j r_j$ with exact positive rational $w_j$. The outer and general normalizations are their respective original distances. A cyclic branch normalizes by its proposed charge $a_i x+b_i s$. All bootstrap identities may use the three trial hypotheses together. Let $\rho$ be the maximum of the outer output divided by $c$, the general output divided by $g$, and the cyclic branch ratios. Every ratio is strictly below one.

Suppose the three hypotheses hold for all admissible penalties with the proposed coefficients multiplied by $\lambda\ge1$. Since $M_{\tau/\lambda}=M_\tau/\lambda$, division by $\lambda$ gives the unscaled trial coefficients for $\tau/\lambda$. The same implication holds on each chain power because $(\tau/\lambda)^{[N]}=\tau^{[N]}/\lambda$. Conditioning and convolution bounds still hold for the scaled penalty. The identities now reduce each trial coefficient by a factor at most $\rho$. Multiplication by $\lambda$ proves the three hypotheses at scale $\max(1,\lambda\rho)$. Finite iteration reaches one, including when a normalizing distance or charge vanishes. The subsequent general and reference identities use only earlier certified coefficients.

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

For a mixture of any finite number of components with probabilities $p_i$, the same argument gives `qensemble`. Assign reference $X$ weight $\alpha_i$ and $Y$ weight $2p_i-\alpha_i$, where $0\le\alpha_i\le2p_i$ and $\sum_i\alpha_i=1$. Both reference row sums are one and each component receives total weight $2p_i$. Summing the pointwise projection transfers and applying the one-law ensemble theorem yields the stored comparison with distance $\sum_{i,j}p_i p_jD(f_i,f_j)$.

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


## 7. The KL-specific cyclic comparison

Let $B$ and $(a_i,b_i)$ be the positive rational inputs named in the certificate. Suppose $\mathcal K(P)\le b_0 d(P,P)$ has been proved for every law. Set $s_0=\max(1,b_0/B)$ and fix $P$. The scaled penalty $\sigma=\tau_P/s_0$ is admissible. Dividing Section 6, equation (1), by $s_0$ gives $M_\sigma\le 2\sigma(F)+B D(F,F)$ for every ensemble. The common general coefficient applies to this admissible penalty. These statements continue to hold for $\sigma/t$ for all $t\ge1$ and for all product references used in the inner symmetrization.

Start with $t$ large enough for $(16,16)$ to imply every supplied cyclic pair for $\sigma/t$. Each KL branch uses the diagonal cap $B$, the common general cap, and those same cyclic pairs. Its rational output is strictly below one. Reducing the scale to $\max(1,t\rho)$, where $\rho$ is the maximum of the branch ratios, eventually reaches one. Thus $s_0(a_i,b_i)$ are valid for the original KL penalty. This argument also applies while $b_0>B$.

Each universal KL step starts with a proved universal KL or common diagonal bound. The checker recomputes $s_0$ and licenses the common curve and the scaled KL curve. A recursive matched or mixed row uses equation (1) at the previously proved universal cap. All universal KL identities exclude uniform-only positivity. Only a terminal identity for $U_A$ may invoke it. Section 6 then gives the covering exponent.

## 8. Exact replay and discovery limits

The common bootstrap uses 48 cyclic directions and has maximum contraction ratio below 0.999975052531. The KL bootstrap uses 64 directions and has maximum contraction ratio below 0.999983260486. In the 29 subsequent universal KL transfers every output is strictly smaller than its input cap. The largest output-to-cap ratio is below 0.999999962760. The common diagonal output is below 4.0307340796 and the simultaneous general output is below 4.5315107276. The verifier checks 182 identities and 52,497 positive multipliers. Each identity encodes the multipliers as positive integer numerators with one common denominator. Integer accumulation and rational cancellation check every coordinate.

At the same input cap the universal and uniform terminal outputs are exactly equal. The terminal witness uses 0 uniform-only positivity rows. A failed search for a smaller exponent gives no lower bound for Marton's conjecture. [Discovery notes](r5_discovery/README.md)

**What closed the gap.** Round 4 gave 4.08106698 for the common diagonal and 4.07600391 for universal KL. Round 5 lowers the common diagonal to 4.03073408, and a separate KL recurrence removes another 0.03264772. In one numerical test at input 4, removing the coarsenings of marked row spaces raised the output from 4.00607370 to 4.01445540. One active Shannon inequality compares two sets of differences to the same input, each omitting a different observation. Pricing two independently conditioned blocks across a grid of lengths moved a later output at the same cap from 4.00062351 to 3.99975854. Refining the cyclic directions and the comparison rows then gave the certified descent. Universal step 9 is the first exact step below four. A numerical test at input 3.95 gave 3.96833740, above its input. [Removed-family comparisons](r5_discovery/price_at_four.log) · [Before the grid](r5_discovery/map4.log) · [After the grid](r5_discovery/mapstar.log) · [Final trial map](r5_discovery/mapdeep.log)

**What changed in the entropic bounds.** Before the final typed search the certified one-law and two-law bounds were 2.4475734 and 5.2352848. The last seven pairs of identities used additional coarsenings of conditioning spaces, preserving the two input types. Across the certificate there are 788 positive channel-loss multipliers, 238 minor inequalities, 32 two-label cluster inequalities, 25 substituted inequalities, 829 recursive KL matches and 21 recursive KL mixtures. All selected rows with an ensemble tag use two components. [Final entropic transfers](r5_discovery/entropic_finish.log)

**Separating the effects.** These one-step numerical solves hold scalar input caps fixed at 4.030735 for the common diagonal, 4.532 for the general coefficient, 5.045494 for the doubled one-law cap and 5.374637 for the two-law cap. Only the available rows or the common cyclic curve change. For the one-law theorem, changing the rows alone moves the output below 2.5. At universal KL input 4 the R5 rows give 4.012366 with the R4 common curve, 4.002979 with the R5 common curve, and 3.999288 after adding the dedicated KL curve. The proof uses the unrounded rational identities. [Controlled comparisons](r5_discovery/curve_ablation.log)

| Output | R4 rows, R4 curve | R4 rows, R5 curve | R5 rows, R4 curve | R5 rows, R5 curve |
|---|---:|---:|---:|---:|
| Common diagonal | 4.052787 | 4.041637 | 4.042146 | 4.030679 |
| One-law | 2.519390 | 2.513113 | 2.480807 | 2.473905 |
| Two-law | 5.368795 | 5.357702 | 5.326048 | 5.315683 |

From this directory run `python3 -IBS r5_cert.py` and `python3 -B r5_stress.py`. Add `--fractions` to print the unrounded rational coefficients. The exact replay finished in 19.70 seconds and the full stress suite in 324.40 seconds. The stress tests include 65,536 exact paired-flip mass comparisons, 192 directly enumerated Dirichlet experiments on the four-element group, and 512 small-bias tests of the decisive star overlaps through rank 123. The latter sum all observations by Hamming weight. Independent Bernoulli inputs have absolute parity bias at most 0.12. Separately, each certified row received 3,000 affine-product and 2,048 sparse nonlinear trials. In the high-rank sparse trials the omitted mass for three or more flips is at most $\binom{n}{3}p^3$ when independent flip probabilities are at most $p$. The numerical tolerance is $7\times 10^{-8}$. [Exact replay](r5_discovery/replay.log) · [Stress run](r5_discovery/stress.log)

### Unrounded rational bounds

These are the certificate upper bounds. The decimals in the opening table round strictly upward.

- Covering $C_{18}$ is at most `75173051388683142440262189718184607296371431355029279407377491046372231346864683627370038503805240546134540434006685253709856649315765063184504337759538717112443078863694852071285434149096431329244690474669286622959181340616682763783166141900372379301811095025426033345425558489013101467243158782402033690673525440705286334604852909064561778856761017655603767384387573639132643395594050445576840307685722987001081287609/15040366673940686789379790388245483194711727792206402541770871701823114866942298997626811379107663889003973956776738153119498740648268838391307721395552192254900946314677509389890091057918600853341591586657345053618314748564433747116297981611550248988344755156256031139940802157424252100887394840397445739353156526947177497280367662048429977476366939802539005811854510736524196947388898949255978193682940830987066125000`.
- Universal $c_{\rm KL}$ is at most `60132684714742455650882399329939124101659703562822876865606619344549116479922384629743227124697576657130566477229947100590357908667496224793196616363986524857542132549017342681395343091177830475903098888011941569340866592052249016666868160288822130313466339869170002205484756331588849366355763942004587951320368913758108837324485247016131801380394077853064761572533062902608446448205151496320862114002782156014015162609/15040366673940686789379790388245483194711727792206402541770871701823114866942298997626811379107663889003973956776738153119498740648268838391307721395552192254900946314677509389890091057918600853341591586657345053618314748564433747116297981611550248988344755156256031139940802157424252100887394840397445739353156526947177497280367662048429977476366939802539005811854510736524196947388898949255978193682940830987066125000`.
- Two-law $c_{\rm ent}$ is at most `5133234178953101946890033602437896909043300475930404802766615950132196265831141711091233092003241225254549462226144459141/984195501670762038067850426594598860439270974317921592225647498295113982137723205415355308074371907032811825876955455000`.
- One-law $c_{\rm sym}$ is at most `3401756895453828317883475074565277541634113490632024605133544482987361055659850565924615746820477687653933098009677006853175375371555404672623626302310130649698888321155321561499272862309516844039233625387379958703519700297061264337506991469928927726571389157924913/1397194578654181427631643621514503988895766693955686174518410021274948036258699813362682880803634194310588788023373815097606060468387455403600002387769092801635821512888428398346811243455252416938904590089753683286858150944301699918654590306354689234520794052040000`.
