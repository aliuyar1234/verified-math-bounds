# Round 1 · Entropic and covering bounds in binary vector spaces

For every finite nonempty $A\subseteq\mathbb F_2^n$ with $|A+A|\le K|A|$, this calculation proves a cover by at most $2K^{1810/221}$ translates of a subspace of size at most $|A|$. The exponent is $8.19004525$. The same self-contained argument gives the two-law coefficient $7790427/887735\approx8.77562223$ and the one-law coefficient $5537/1346\approx4.11367013$.

Using three stronger theorems of Song and Yue in the final six-copy calculation gives the following improvements to the entropic coefficients stated in their preprint.

| Inequality | Song–Yue v2 | Six-copy consequence |
|---|---:|---:|
| $d(X,U_V)+d(Y,U_V)\le c_{\rm ent}d(X,Y)$ | $7.792457$ | $1032616484658480431809631069/168346959031151334879576710\approx6.133858851$ |
| $d(X,U_V)\le c_{\rm sym}d(X,X)$ | $3.1434084925$ | $456734552347/158120901910\approx2.888514718$ |

All coefficients are **upper bounds** for the universal constants. The supplied checker replays every multiplier in the independent bound and in the extension. The extension takes the numerical statements of Song–Yue Lemma 4.14, Corollary 4.15 and Lemma A.4 as inputs. Their Appendix B feasibility computations have not been independently replayed here. Their Theorem 4.21 already claims the stronger covering exponent $1057363397/200000000=5.286816985$. The problem tracker still lists 9. [Song and Yue, v2](https://arxiv.org/html/2608.30336v2) · [Problem 18a](https://teorth.github.io/optimizationproblems/constants/18a.html)

The proof uses Liao's penalties and the chain-power and cyclic-comparison ideas of Song and Yue. The independent computation uses five explicit coefficient pairs, four copies in the comparison itself and a conditioning variable for the inner comparison. The final calculation computes reference penalties as exact entropies. This keeps information lost when every change in a penalty is replaced by a bound on its absolute value. [Liao](https://arxiv.org/abs/2404.09639) · [Song and Yue](https://arxiv.org/abs/2608.30336v2)

## 1. Entropy notation and penalties

Work on a finite $G=\mathbb F_2^n$. Write $h(P)$ for Shannon entropy in bits. A sum of laws denotes independent convolution. Define $d(P,Q)=h(P+Q)-(h(P)+h(Q))/2$. For a conditional law $P\mid D$, evaluate any one-law function on each posterior and average over $D$. In a two-law distance, explicitly independent labels are drawn independently. Conditioning both laws on the same label uses one draw of that label and then an independent draw from each resulting law.

Use continuous translation-invariant penalties $\tau$ satisfying
$$
  |\tau(P\mid D)-\tau(P)|\le I(P:D)/2. \tag{1}
$$
Taking $P=Z+Y,D=Y$ for independent $Z,Y$ gives $|\tau(Z+Y)-\tau(Z)|\le (h(Z+Y)-h(Z))/2$. Both rules apply after further conditioning when their independence hypotheses hold in each fibre. Put $M=\min_{V\le G}2\tau(U_V)$. We will prove a diagonal inverse bound
$$
   M\le 2\tau(X)+c\,d(X,X). \tag{2}
$$
A cyclic bound with coefficients $a,b$ means that whenever $A+B+C=0$,
$$
 M\le 2\tau(A\mid C)+ax+bs,\qquad
 x=I(A:B),\quad s=I(A:C)+I(B:C). \tag{3}
$$
Here $A,B,C$ are random variables of arbitrary joint law. Either assertion can be applied at each value of a conditioning variable and averaged. The number $M$ on the left is fixed.

## 2. A finite starting bound and the four-copy calculation

We prove $M\le\tau(X)+\tau(Y)+16d(X,Y)$ to initialize the proof without importing a numerical inverse theorem.

Take four independent copies $X_1,X_2,Y_1,Y_2$ of the indicated laws. Write $T=X_1+Y_1,\ V=X_1+Y_2,\ W=X_1+X_2,\ S=X_1+X_2+Y_1+Y_2$. A bar on a pair sum adds $S$. Set $k=d(X,Y)$, $q=(d(X,X)+d(Y,Y))/2$, $i_1=I(T:V\mid S)$ and $i_2=I(T:W\mid S)=I(V:W\mid S)$. Swapping the two $Y$ copies gives the last identity.

For independent $A,B,C,D$, put $P=A+B,\ Q=C+D,\ R=A+C,\ U=B+D,\ S=P+Q$. Then
$$
 d(P,Q)+d(A\mid P,C\mid Q)+I(P:R\mid S)=d(A,C)+d(B,D).
$$
Indeed $h(A\mid P)=h(A)+h(B)-h(P)$, and likewise for $C\mid Q$. Also $h(R\mid P,Q)=h(R\mid S)-I(P:R\mid S)$, and $h(R\mid S)=h(R)+h(U)-h(S)$ by independence of $R,U$. Substitution gives the identity.

Let $t_T=d(T,\bar T)$, $f_T=d(X_1\mid T,Y_2\mid\bar T)$, $t_W=d(W,\bar W)$ and $f_W=d(X_1\mid W,Y_1\mid\bar W)$. The identity gives
$$
 t_T+f_T=2k-i_1,\qquad t_W+f_W=2k-i_2,\qquad 2q=2k+i_2-i_1. \tag{4}
$$
For the last equality swap the two opposite inputs in the mixed split. Given $X_2+Y_2$, $X_2$ and $Y_2$ differ by the known sum, so the two fibre distances agree. All distances are nonnegative since a convolution has entropy at least that of either summand. In particular $q\le 2k$.

A cyclic triple gives a conditional-copy inequality. Given $C$, draw $Z_1,Z_2$ independently from $A\mid C$ and put $t=h(A\mid C)$. The sum $Z_1+Z_2$ is a function of each of $P=(Z_1,Z_2)$ and $Q=(C+Z_1,C+Z_2)$. Conditional subadditivity given this common function gives
$$
 h(Z_1+Z_2\mid C)+h(C)+2t\le h(P)+h(Q)\le2h(A)+2h(B).
$$
The joint tuple $P,Q$ determines $C,Z_1,Z_2$. Rearranging gives $h(Z_1+Z_2\mid C)-t\le x+s$, since $h(A,B)=h(C)+t$. This bounds the averaged self-distance of the posterior with a common conditioning label.

Minimize $d(P,Q)+\eta(\tau(P)+\tau(Q))$ over pairs of laws with $\eta=1/16$. Compactness gives a minimizer $X,Y$. Write $\tau_0=\tau(X)+\tau(Y)$. Each mixed candidate (sum or fibre) has expected penalty at most $\tau_0+k$. Each same-type candidate has penalty at most $\tau_0+q$. These follow by (1), the convolution rule, and $I(A:A+B)=h(A+B)-h(B)$ for independent $A,B$. Comparison at the minimum and (4) yield $i_1\le 2\eta k$ and $i_2\le2\eta q$.

Choose the terminal posterior $F=T\mid W,\bar W$. Condition first on $S$ and apply the cyclic inequality to $T,V,\bar W$. The averaged self-distance of $F$ is at most $i_1+2i_2$. Given $W,\bar W$, the two summands of $T$ are independent. Using the convolution rule once from each summand gives
$$
 2\tau(F)\le \tau(X_1\mid W)+\tau(Y_1\mid\bar W)+f_W
           \le\tau_0+q+f_W\le\tau_0+4k.
$$
Compare $F,F$ at each common label with the same minimizer. It follows that $k\le i_1+2i_2+4\eta k\le14\eta k$, so $k=0$. Equality in convolution entropy then gives coset-uniform laws on translates of one subgroup. Indeed both marginal entropies equal the convolution entropy. Equality in entropy concavity forces every positive-probability translate of each law by the other's support to be the same law. Thus each law is invariant under the other's support differences. Each support contains a translate of the other's difference span, so both difference spans coincide. On the resulting coset each law is constant. Comparing the minimum with the starting pair proves the coefficient 16. The same coefficient applied at each cyclic posterior gives $M-2\tau(A\mid C)\le16(x+s)$.

### Where Liao's $1/8$ comes from

In Liao's notation, (5) and (7) bound the two mixed penalties by $\tau_0+k$, while (6) and (8) bound the same-type penalties by $\tau_0+q$. Applying minimality (9)–(10) yields (11), namely $i_1\le2\eta k$ and $(1-\eta)i_2\le2\eta k-\eta i_1$. For (12)–(14), condition the chosen pair sum first on $S$, then on the other pair sum. The two entropy losses give the sum-side distance and the corresponding conditional mutual information. For (15)–(17), condition the two independent blocks first, then convolve their posteriors. This costs the fibre-side distance. The three resulting fibres use the same-type split once and the mixed split twice. Translation invariance identifies the two descriptions in each branch. Summing both estimates for each branch and substituting (4) gives (18), an increase of at most $6k+i_2-i_1$ across the three terminal penalty pairs. The cyclic copy inequality gives the distance sum at most $3i_1+6i_2$.

The terminal excess before subtracting the three original distances is therefore bounded by $(3-\eta)i_1+(6+\eta)i_2+6\eta k$. Substituting (11) gives at most $24\eta k-[(3-10\eta)/(1-\eta)](2\eta k-i_1)$. Strict descent follows when $24\eta<3$. The coefficient of $i_1$ in this expansion is $3-\eta$. At the endpoint the original inverse argument takes a limit from below after minimizing over the finitely many subspaces. A further strict improvement using just the fibre-side estimate appears in Song–Yue v1. [Liao, Section 3](https://arxiv.org/html/2404.09639v1) · [Song–Yue v1, Lemma 4.1](https://arxiv.org/html/2608.30336v1)

## 3. Passing from one law to an ensemble

For any $N$, define $\tau^{[N]}(Z)=\sum_i\tau(Z_i\mid Z_{<i})$ on $G^N$. The triangle inequality and the chain rule for mutual information prove (1) for this penalty. Continuity follows from continuity of the finite posterior averages, including zero-probability labels, since $\tau$ is bounded. For a uniform subgroup of $G^N$, the $i$-th conditional coordinate is uniform on a coset of the projection of the subgroup with its first $i-1$ coordinates fixed to zero. Consequently its doubled penalty is at least $NM$. Equality holds for the $N$-fold product of any minimizer for $M$.

Suppose (2) holds with coefficient $c$ on all these chain powers. For a finite ensemble $P_I$, take one common label $I$ and give $Z\mid I$ law $P_I^{\otimes N}$. From (1), $\tau^{[N]}(Z)\le N\mathbb E\tau(P_I)+h(I)/2$. For independent $I,J$, conditioning the sum of two independent copies on both labels gives $d(Z,Z)\le N\mathbb E d(P_I,P_J)+2h(I)$. Divide (2) by $N$ and let $N\to\infty$. We obtain
$$
   M\le2\mathbb E\tau(P_I)+c\,\mathbb E_{I,J}d(P_I,P_J). \tag{5}
$$
This covers a mixture of two ensembles with probabilities $p,1-p$, with independent-label distance weights $p^2,2p(1-p),(1-p)^2$.

It also gives $M\le\tau(X)+\tau(Y)+(c+1)d(X,Y)$ for arbitrary $X,Y$ when the diagonal bound holds universally. Apply (5) to the mixed-sum ensemble and the mixed-fibre ensemble of (4). In the latter ensemble the two marginal posterior families agree up to translations at the same sum label. The two costs are bounded above by $\tau_0+k+ct_T$ and $\tau_0+k+cf_T$. Averaging and using (4) proves the claim.

## 4. A finite exact certificate for the independent bounds

Every weight and every primal coordinate is embedded under CERTIFICATES in the companion verifier. Each identity has the form $\gamma D-L=\sum_j w_j R_j$, $w_j>0$. The verifier expands both sides as rational vectors and checks equality coordinate by coordinate.

**Linear forms.** For independent copies $Z_i$ and a binary vector $v$, let $Z_v=\sum_i v_i Z_i$. A coefficient subspace $W$ represents the tuple of forms for any basis of $W$. Changing the basis is a bijection. The basic entropy rows on this lattice are
$$
 H(W+\langle v\rangle)+H(W+\langle w\rangle)-H(W)-H(W+\langle v,w\rangle)\ge0.
$$
This is $I(Z_v:Z_w\mid Z_W)\ge0$. The program enumerates the independent one-dimensional extensions of every $W$, plus top conditional entropies in the ordinary entropy model. Copy permutations preserve joint entropy. Spaces which split on disjoint coordinate supports have additive entropy. These reductions preserve all joint entropies of linear forms of the copies.

**Outer diagram.** Take four iid inputs. Write $h_0=h(Z_1)$ and use normalized coordinates $E(W)=h(Z_W)-\dim(W)h_0$. For a state $f=(W,v)$, $v\notin W$, use $h_f=E(W+\langle v\rangle)-E(W)$, the posterior entropy minus $h_0$. Put $d=E(\langle e_1+e_2\rangle)$ and $L=M-2\tau(Z_1)$. The rank terms cancel in every CMI. Each $E(W)$ is nonnegative. To see this, condition on the nonpivot inputs in a row-reduced basis. The remaining pivot inputs are independent and form an invertible linear image.

**Inner diagram.** Start with a cyclic law $A+B+C=0$. Given $C$, draw four independent copies of $A\mid C$. Write $h_0=h(A\mid C)$. Use $E(W)=h(Z_W\mid C)-\dim(W)h_0$ on those copies and $L=M-2\tau(A\mid C)$. In addition use $U(P)$ for unconditional entropy on the variables $(C,Z_1,\ldots,Z_4)$, averaged over this experiment and its reflection $Z_i\mapsto Z_i+C$, minus $\dim(P)h_0$. Reflection fixes $C$ and interchanges $A,B$. Thus $U(\langle C\rangle)=s-x$, $U(\langle Z_i\rangle)=s/2$, and for spaces containing $C$, $U(P)=s-x+E(P^\circ)$, where the projection $P^\circ$ deletes the $C$ coefficient. For spaces avoiding the row $C$, $U(P)\ge E(P^\circ)$ by conditioning on $C$. Conditional CMI, unconditional CMI averaged over reflection, and $x,s\ge0$ supply the remaining entropy rows. Conditioning the reflected copies on $C$ only translates their laws, so all conditional costs agree. All inner comparisons with independently drawn replicas are made at fixed $C$, followed by an average.

**State costs.** Write $p_f=2(\tau(f)-\tau(\text{input}))$, with posterior averaging. For any representative $u=v+w,\ w\in W$,
$$
 p_f\le 2E(\langle u\rangle)-h_f .
$$
First convolve the copies forming $u$, using one summand as the base, then condition on $W$. The known translate $w$ leaves the penalty unchanged. If $W$ splits across disjoint coordinate blocks, the posterior is a convolution of the independent block posteriors. For a contributing block state $g$ with any representative $u_g$, the convolution rule also gives $p_f\le 2E(\langle u_g\rangle)+h_f-2h_g$. Projection onto a block is used only when $W$ splits. These are the upper bounds generated in the code.

**Inverse rows.** For disjoint replica states $f=(W,v)$, $g=(W',v')$, with $J=W+W'$, the independent-label distance is
$$
 D(f,g)=E(J+\langle v+v'\rangle)-E(J)-(h_f+h_g)/2 .
$$
A matching pair has cost $p_f+cD(f,g)-L\ge0$ by (5), using either upper bound on $p_f$. A mixture uses the three distances of (5) and the weighted cost bounds. The same formulas hold inside a conditional experiment. The states in each cross distance use disjoint coordinates.

**Cyclic rows.** Let $K\subset T$ have codimension two in $T$, with its three intermediate hyperplanes $W_i,W_j,W_k$. Given $Z_K$ the three quotient forms make a cyclic law up to known translations. For the posterior on $T$ conditioned on $W_i$, the two charges of (3) are
$$
 x_i=F(W_j)+F(W_k)-F(T)-F(K),\qquad
 s_i=2F(W_i)+F(W_j)+F(W_k)-2F(T)-2F(K).
$$
Here $F=E$, or $F=U$ in an inner quotient with $C\in W_i$, $C\notin K$. In the second case the selected posterior is $Z_v\mid C,Z_W$ and has exactly the conditional state cost already bounded. Averaging the orientations uses the same $M$. Consequently $a x_i+b s_i+p_f-L\ge0$ whenever (3) holds with $a,b$. This justifies each inverse or cyclic row admitted by the comparison. Replacing a cost by an upper bound retains the correct sign.

Take $c=36/5$ and the following five source pairs. The last column is the exact multiplier on $ax+bs$ in the output inequality for that target.

| $a$ | $b$ | Output ratio |
|---:|---:|---:|
| $41/5$ | $28/5$ | $40428/41209$ |
| $7$ | $6$ | $53555040/54422491$ |
| $49/10$ | $73/10$ | $16964925120/17117794433$ |
| $41/10$ | $42/5$ | $1725128064/1726757629$ |
| $33/10$ | $11$ | $279713088/284867483$ |

The outer identity outputs $L\le(1589/221)d$, using just three rows. The five inner identities have respectively 7, 12, 12, 16 and 15 positive multipliers. Each output ratio and $(1589/221)/(36/5)$ is strictly less than one.

Start at a scale $\lambda\ge1$ large enough for $16\le\lambda c$ and $16\le\lambda\min_j(a_j,b_j)$. Section 2 supplies every input at this scale, on every group for every penalty in (1). Equivalently the unscaled hypotheses hold for $\tau/\lambda$ on all chain powers, since chain powers commute with scaling. Applying the six exact identities improves every coefficient by a factor at most their common maximum $\rho<1$. Scaling back proves the hypotheses at $\max(1,\lambda\rho)$. Iterating reaches scale one in finitely many steps. One final application of the outer identity proves (2) with $c=1589/221$. This establishes an inverse theorem for every penalty in (1) independently of the numerical theorems of Song and Yue.

## 5. The six-copy entropy extension

For fixed $X,Y$, use $\tau(P)=(d(X,P)+d(Y,P))/2$. Then $M$ is exactly the minimum of the requested two-law left hand side. For the symmetric case the doubled penalty is $2d(X,P)$. For any reference law $R$ independent of $(P,D)$,
$$
 d(R,P\mid D)-d(R,P)=\tfrac12 I(P:D)-I(R+P:D).
$$
The Markov chain $D\to P\to R+P$ bounds the rightmost mutual information between zero and $I(P:D)$. This proves (1).

Use six independent coordinates, either all $X$ or three $X$ and three $Y$. All entropy coordinates here are ordinary joint entropies. For each state $f$ compute its reference penalty **exactly** as the average of $D(r,f)$ with $r$ a disjoint single copy of each reference type. Reference copies can be reused between different summands of a numerical inequality because the summands depend only on their indicated marginal laws. Each single distance uses disjoint inputs.

For two disjoint states the rows are $\tau(f)+\tau(g)+kD(f,g)-M$. For matching independently sampled posterior ensembles use the diagonal inverse coefficient and (5). For other pairs, apply the general inverse inequality at each pair of labels. A cyclic row is $2\tau(f)+a x_i+b s_i-M$, using Section 4. In all four calculations the verifier enumerates states of support at most four, the available pairs, and the Shannon rows of the binary subspace lattice. The exact identities give the following bounds on $M/d(X,Y)$.

| Numerical inputs | iid diagram | two-type diagram |
|---|---:|---:|
| Sections 3–4, $c=36/5,\ k_{\rm general}=41/5$, five cyclic pairs | $5537/673$ | $7790427/887735$ |
| Song–Yue v2, $c=857363397/200000000,\ k_{\rm general}=4792457/1000000,\ (a,b)=(4,18/5)$ | $456734552347/79060450955$ | $1032616484658480431809631069/168346959031151334879576710$ |

The two stronger identities have 11 and 57 positive multipliers. Their only external mathematical inputs are the three previously identified theorems. All new entropy rows are elementary CMIs or conditional entropies. If $d(X,Y)=0$, the equality case in Section 2 gives the result directly. The normalization $d=1$ in the LP is justified by homogeneity for positive $d$. Dividing the iid column by two gives the one-law coefficients.

### A short hand check of a weaker entropic improvement

One can already improve $7.792457$ without the six-copy LP. This check uses only Song–Yue Lemma A.4 with $a=4792457/10^6$. Write $k=d(X,Y)$ and $q=(d(X,X)+d(Y,Y))/2$ as in Section 2. At the two inputs the common reference penalty sums to $k+q$. The general inverse bound therefore gives
$$
  M\le (1+a)k+q.
$$
At either same-type primary candidate the starting penalty increases by at most $q$. Apply the same inverse bound separately to its sum and fibre candidates and average. Equation (4) gives
$$
 M\le k+2q+a(k-i_2/2)\le(1+2a)k+(2-a)q,
$$
where $i_2=i_1+2(q-k)\ge2(q-k)$. Multiply the first bound by $(a-2)/(a-1)$ and the second by $1/(a-1)$. Both multipliers are positive and sum to one. The $q$ terms cancel, leaving $M\le[1+a+a/(a-1)]k=(26760101096849/3792457000000)k$, approximately $7.05614k$. This provides an analytical cross-check of the direction of the stronger improvement.

## 6. Conversion to a set cover

Write $a=|A|$ and $J(P)=\inf_T D_{\rm KL}(P\|U_A+T)$, with $U_A,T$ independent. Set $\tau^-=J$, $\tau^+=J+h(P)-\log a$, and $\tau_A=(\tau^++\tau^-)/2$. The convex hull of the translates of $U_A$ contains the uniform law of $G$. Joint convexity of KL, which is the log-sum inequality, shows $J$ is convex. The functional $J+h$ is concave as an infimum of affine cross-entropies. For continuity mix every candidate with $\epsilon U_G$. This changes the infimum by at most $-\log(1-\epsilon)$ and yields continuous objectives uniformly on the compact simplices. Jensen's inequality for the two functionals gives $0\le J(P\mid D)-J(P)\le I(P:D)$. Thus $\tau_A$ satisfies (1). Convolution contracts $J$ by KL data processing, and conditioning contracts $J+h$. These are the zero-cost directions in Liao's Lemma 13. Both penalties vanish at $U_A$.

For a subspace $V$, put $v=|V|$, $m=\max_t|A\cap(t+V)|$. Every $Q=U_A+T$ satisfies $Q(V)\le m/a$. Conditioning, or Jensen on $V$, gives $D_{\rm KL}(U_V\|Q)\ge-\log Q(V)$. If $t+V$ is a maximizing coset, choose $T=t+U_V$. Then $Q(z)=m/(av)$ at every $z\in V$, so equality holds. This extra uniform smoothing matters because a deterministic $T=t$ can leave a zero on $V$. Consequently
$$
 \tau^-(U_V)=\log(a/m),\quad \tau^+(U_V)=\log(v/m),\quad
 2\tau_A(U_V)=\log(av/m^2).
$$
Lemma 10 of Liao supplies the two KL operations here. Adding independent noise decreases KL by joint convexity, and the conditional cross-entropy against a fixed law averages back to the original cross-entropy. Lemma 11 identifies the intersection and Claim 12 uses $\max(a,v)/m\le av/m^2$.

Apply (2) to $U_A$. For a minimizing $V$, $\log(av/m^2)\le(1589/221)d(U_A,U_A)\le(1589/221)\log K$ since the sum has support in $A+A$. Let $B=A\cap(t+V)$ be a densest slice. For each $V$-coset meeting $A$, choose one representative $a_i\in A$. The sets $a_i+B$ are disjoint and lie in $A+A$, so the coset count is at most $Ka/m$. When $v>a$, pass to a subspace of $V$ of size $2^{\lfloor\log a\rfloor}$, at a factor at most $2v/a$. Thus $2K\max(a,v)/m\le2K^{1810/221}$ suffices for all $K\ge1$. This identifies exactly where Liao's additional power of $K$ enters. Using 8 in place of $1589/221$ recovers $2K^9$.

### A separate KL estimate for conditioned linear forms

Let $Z_i$ be independent copies of $U_A$, $W\subseteq L$ coefficient spaces and $v\notin L$. Choose $\ell\in L$ and a coordinate $i$ used by $u=v+\ell$. Let $K_0=\{k\in L:k_i=0\}$. Then the exact KL penalty obeys
$$
 \mathbb E J(Z_v\mid Z_W)\le I(Z_u:Z_L\mid Z_{K_0}).
$$
To prove it, fix $Z_W$, sample $Z_L$ from its conditional law, then sample a fresh output from the law of $Z_u\mid Z_{K_0}$ and add the known $Z_\ell$. At each value of $Z_L$ this comparison output contains a fresh independent $U_A$ summand, since $K_0$ omits coordinate $i$. Its mixture given $Z_W$ is therefore an admissible comparison law for $J$. The actual conditional output uses $Z_u\mid Z_L$ with the same shift. Keeping $Z_L$ gives average KL exactly equal to the displayed CMI. Discarding $Z_L$ can only decrease KL. This supplies a direct estimate when the earlier conditioning couples different inputs. The covering result above requires only the independently certified common-penalty bound.

## Exact Bottleneck / Tight Primal Polymatroid Ray for R2

For four iid copies, set $e(W)=H(Z_W)-4\dim W$. The following table specifies the four-copy primary equality example. Basis vectors are binary masks in decimal. Extend by coordinate permutations and additivity on blocks of disjoint coordinates, with $e$ zero on a single input. These rules cover all 67 coefficient subspaces.

| Basis masks | $e(W)$ at Liao's primary endpoint | $e(W)$ at our outer optimum |
|---|---:|---:|
| $3$ | $1$ | $1$ |
| $3,5$ | $23/16$ | $316/221$ |
| $7$ | $23/16$ | $316/221$ |
| $7,11$ | $2$ | $2$ |
| $15$ | $15/8$ | $411/221$ |
| $3,5,9$ | $15/8$ | $411/221$ |

The first column gives $k=1,\ i_1=i_2=1/4,\ t_T=t_W=f_T=f_W=7/8$. It saturates the primary non-descent estimates at $\eta=1/8$. The fibre-first upper bound on the terminal penalty increment is $1+7/8$, giving terminal objective at most $3/4+(1/8)(1+7/8)=63/64<1$ after subtracting the original penalty. Thus this primary equality example has strict descent once the full terminal estimates are used.

The second column together with $L=1589/221$ attains the three-row outer certificate. Its positive weights are $95/221,\ 90/221,\ 36/221$ on the two inverse rows and one cyclic row. For the six-copy comparisons the complete rational primal vectors in the checker have 27 and 104 coordinates including $M$. The checker verifies every generated row on each vector, equality with the dual objective, and full rank of the active equations after normalization. These are extreme rays of the specified relaxations. Realization by concrete distributions is open here. The absolute-entropy-gap potential and all conceivable nonlinear moves are outside this finite optimality statement. An improvement within the respective variables requires a valid constraint violated by that primal vector, a stronger source estimate, or a new candidate. The bounds on all distributions use the dual certificates.

## Reproduction and limits

Run `python3 -B r1_cert.py` for exact arithmetic. Only the standard library is needed. The ordinary verifier never calls an LP solver. Optional discovery with `--search XXXYYY --cap 4` uses SciPy. Exploratory programs covered four, five, six and eight independent copies. The KL-specific candidate family can be explored with `--kl-search 6 --cap 4 --extra 2 --extract`. The asymmetric eight-copy search without cyclic rows had 238,455 different Shannon rows and gave a weaker floating-point bound of about 6.46243. The reported theorems use the embedded exact certificates.

Run `python3 -B r1_stress.py` for the numerical checks with NumPy and SciPy. It evaluates selected certificate rows on independent and conditional-copy diagrams, checks both reference and projected-KL penalties on small alphabets, and tests concrete witnesses and KL identities in dimensions 2 through 8. Product diagrams test the entropy-row implementations at higher dimensions. Separate ambient tests include distributions that do not factor. The tester also enumerates all 65,025 ordered pairs of nonempty subsets of the three-bit cube and every possible subgroup there. The exact verifier checks the primal vectors as abstract rational points. Use `--ray literature-XXXYYY` to print the 104 coordinates of the two-law obstruction. These tests complement the exact identities and supply no assumption in the proof.

The completed verification runs used seeds 1311804 and 402026. They passed 4,200 small conditional-copy trials, their block products, and 7,000 separate ambient trials in total. Both runs also passed the same exhaustive 65,025-pair three-bit test. The standard-library-only run of the exact verifier passed all ten primal–dual identities and their rank checks.
