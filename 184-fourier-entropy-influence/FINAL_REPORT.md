# Track 184 · Fourier entropy and influence on product spaces

## Main results

The Fourier entropy–influence conjecture of [Friedgut and Kalai](https://doi.org/10.1090/S0002-9939-96-03732-X) asks whether a universal multiple of total influence controls the Shannon entropy of the squared Fourier coefficients on the fair cube. [O'Donnell, Wright and Zhou](https://www.cs.cmu.edu/~jswright/papers/fei.pdf) treated symmetric functions and read-once decision trees. Earlier entropy bounds include [Chakraborty, Kulkarni, Lokam and Saurabh](https://doi.org/10.1016/j.tcs.2016.05.006), and [Chakraborty, Karmalkar, Kundu, Lokam and Saurabh](https://arxiv.org/abs/1903.11635) studied random thresholds. For related results on complexity measures and min-entropy see [Arunachalam et al.](https://arxiv.org/abs/1809.09819). Our estimates concern Shannon entropy and its product correction.

A weighted voting rule can use as many inputs as it likes. Some inputs may take their less common value with arbitrarily small probability. **Theorem 1 gives the same constant 8.75 in every case**, for the strengthened product-measure inequality \(\mathcal H^+\le C\Delta\). The same constant works if the votes themselves are computed by voting rules, to arbitrary depth, provided different children use disjoint original inputs. On fair inputs a **single** regular gate has the sharper ordinary-entropy bound \(\log_2(24+2e)\,\mathbf I<4.88\,\mathbf I\) for nonconstants, by §3.5. The normalization and zero cases are in §1.

[Shmalo, October 2026, §9.2](https://arxiv.org/pdf/2610.16069v1#page=36) asks for precisely the weighted-threshold product-measure bound needed for such composition. [His results](https://arxiv.org/abs/2610.16069v1) include Theorem A on fair regular functions, \(H\le8.9364746578\ldots\,D_{\min}\) with \(D_{\min}=\sum_i\min(I_i,1-I_i)\le\mathbf I\), uniform overlap bounds, and a product theorem for symmetric thresholds (Theorem 6.6). An unverified [December note by Mergen](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-03-codex-wave-log-sobolev.md) gives a weighted-threshold product bound depending on separation of biases from the endpoints. The proof here removes the separation condition. It uses Shmalo's pivotal antichains, a fourth-moment estimate with explicit coordinate variances, and a reference measure on the other coordinates of a Fourier set after one coordinate is specified. For one gate, estimating the gaps between consecutive selected coordinates together with the output bias gives a fair FEI+ constant \(7.5\). The comparison in §7 then gives \(8.75\). Even a two-input AND requires at least \(2+4/\ln 2\), between 7.77 and 7.78, on arbitrary product measures. The direct fourth-moment proof gives \(11.5\) on its own and extends to many simultaneous tests. A separate proof by weighted columns gives \(21+4\log_2 m\).

**A second question has a negative answer.** In [Shmalo's paper of 11 November 2026, §4](https://zenodo.org/records/24144341/files/fei-equivalent-forms.pdf?download=1#page=3), start with a random Fourier set and take another conditioned to contain it. Can the expected number \(M\) of added coordinates always be bounded by a constant times influence? Section 7.12 gives \(M/\mathbf I\ge(3/16)\log_2 n\) on monotone read-once AND/OR trees, logarithmic growth even for single weighted thresholds, and polynomial growth on monotone read-two formulas. These examples satisfy FEI. They rule out the endpoint shortcut and leave the integrated equivalence intact.

The following are sufficient constants in bits, with no bias or dimension dependence. All the classes are closed under use as gates in disjoint formulas by §4.4. The maximum node constant suffices.

| Class | Product FEI+ constant | Proof |
|---|---:|---|
| One regular function, including any weighted threshold | \(8.75\) | §§3.5–3.6, 7 |
| Boolean combination of \(m\ge2\) regular tests | \(11.4+2\log_2 m\) | §3 |
| Arbitrary function of the positive count, with possible input negations | \(10.25\) | §3.4 |
| AND/OR formula of **arbitrary depth** with at most \(r\) occurrences of each input, with arbitrary literal signs | \(16.125+4.25\log_2 r\) | §7.9 |
| Same formula with leaves each combining \(m\) regular tests, at most \(r\) leaf scopes per input | \(22.625+6.25\log_2 r+2\log_2 m\) | §7.9 |
| Increasing regular gates at **every** level, each input appearing at most \(r\) times in a consistent orientation | \(28.625+(103/16)\log_2 r\) | §7.10 |
| Threshold decision tree with at most \(r\) nodes per input, repetitions on one path allowed | \(22.625+6.25\log_2(2r)\) | §7.9 |
| Any function of the ordered first \(d\) successes among the preceding general formulas, read \(r\) in total | \(25.625+6.25\log_2 r+2\log_2 m+\log_2((r+d-1)/r)\) | §7.9 |
| XOR of overlapping trees from the signed or increasing rows | add \(1/2+\alpha\log_2 b_\cap\) as in (V7), with \(b_\cap\le 2^{r-1}\) | §7.11 |
| Product of signs of predicates each combining \(m\) regular tests, at most \(r\) predicates per input | \(88+24\log_2 r+6\log_2 m+8\log_2(r2^{r-1})\) | §5 |
| Nested first-\(d\) lists over predicates, with actual repeated inputs | see (N1), depends on depth | §5.5 |
| Adaptive single-bit decision tree, each bit at most \(r\) nodes in the entire tree | \(10+4\log_2(8+\log_2 r)\) | §6 |
| Any combination of \(m\) thresholds of sums of local scores, interaction graph \(q\)-colorable | \(\max(C_m,10.25)+(\log_2 28+1/2)\lceil\log_2 q\rceil\), also (F6) | §7 |
| Weighted threshold of arbitrarily long parity checks, each input in at most two checks | \(33.25\) | §7.5 |
| Width \(w\) layered read-once branching program, including adaptive query orders | \(17w+30\) | §8 |
| Read-once branching program of unrestricted width, at most \(r\) nodes per bit | \(42+5\log_2 r\) | §9 |

For AND/OR trees we allow different signs, different weights in the leaf tests and arbitrary overlap within the read bound. The proof predicts a deleted spectral coordinate from the paths already represented in the tree. The first and second points at which those paths meet the deleted coordinate's path control the number and quality of candidate predictions. It also gives an exponential tail, as do the direct product-space arguments for overlapping lists in §§5–6. For consistent orientations we can also place weighted thresholds at every level. Section 7.10 controls the probability of a tie among correlated child votes and the Fourier mass carried by exactly one child scope, even with arbitrarily many children. The adaptive result extends to whole tests on disjoint scopes along each path by adding their maximum product constant over restrictions. The programs can test whole blocks and change the tests with their states. For unrestricted width, §9 gives \(62+C+5\log_2 r\) when each test has fair FEI+ constant \(C\) under all restrictions. For large \(r\) the coefficient 5 can be reduced to 4 with a doubly logarithmic correction. In these results the program reads each input at most once along a path. Different paths may share inputs and merge.

**The fair-restriction theorem in §7** transfers a fair-input FEI+ bound \(C\ge7.5\) on all restrictions of any given function to a product bound \(C+2.125\). Even ordinary fair FEI on a restriction-closed class suffices for product FEI+ on that class. A separate product-space block theorem allows entirely different weights and orders after the exterior is fixed. For example, one threshold of a quadratic polynomial with only bipartite interactions has a constant below 12.79, regardless of density.

For **all** gates, Theorem 2 gives a conditional pair bound. It implies a bound with constant \(12.5+\log_2(1+4\sum_i p_i)\), where \(p_i\) is the smaller input probability. It can save an unbounded factor over the marginal-influence expression in [Han](https://arxiv.org/abs/2312.08271). Section 2 gives the exact comparison. Sections 7.6–7.8 bound a power sum and the entropy above a degree-dependent cutoff for every Boolean function. Two independent samples implement a fair split of each Fourier mask even on arbitrarily biased inputs. Combining the two estimates reduces the asymptotic coefficient on \(\Delta\log_2(1+\sum_i v_i)\) to \(2/(2+\ln2)<0.743\) on all product spaces, where \(v_i\) is the sign variance.

See [Hod](https://arxiv.org/abs/1711.00762) for the lower-bound method and [Numaro](https://doi.org/10.5281/zenodo.21497769) for the 18-bit seed. For the other direction, the [Tao 71a table](https://teorth.github.io/optimizationproblems/constants/71a.html) lists [Vats's lower bound](https://raw.githubusercontent.com/jagritvats/fei-c71-record/main/paper.tex) \(>6.521851167347822397\). Section 10 reproduces it. **Even offsetting means cannot reach the old ceiling \(6.521855818562\)** in the recursive family specified in Theorem 5. The sharper ceiling is \(6.52185121313\) for one cancelling step with children satisfying that bound, or \(6.521851272\) allowing arbitrary intermediate means. There is still a narrow interval above the Vats value. The finite searches found no record improvement.

**Scope.** The proofs are analytical and use finite certificates where indicated. Priority is provisional. No earlier arbitrary-bias weighted-threshold solution or disproof of the precise endpoint bound was found in the sources checked. At a single regular gate, permitting two opposite-sign occurrences per input already gives all unate functions. Three give every Boolean function by §7.11. The full Friedgut–Kalai conjecture, overlapping threshold formulas with inconsistent signs at unrestricted depth and arity, and the optimal universal constant remain unresolved here. No lower bound is inferred from an upper certificate.

## 1. Normalization and the linear part

Logs are in bits unless written \(\ln\) or explicitly measured in nats. Write \(L=\log_2 e\), \(\log^+ x=\log_2\max(1,x)\). Zero masses contribute zero, including at the empty set. All spaces are finite. On independent signs \(X_i\), first fix any deterministic signs at their almost sure values. Thus \(p_i=\min\{\Pr(X_i=1),\Pr(X_i=-1)\}>0\), \(\mu_i=\mathbb E X_i\), \(v_i=1-\mu_i^2=4p_i(1-p_i)\). Put
\[
 \phi_i=(X_i-\mu_i)/\sqrt{v_i},\quad
 \phi_S=\prod_{i\in S}\phi_i,\quad \nu_S=\prod_{i\in S}v_i,\quad
 \widehat g(S)=\mathbb E[g\phi_S],\quad Ug(S)=\widehat g(S)/\sqrt{\nu_S},\quad
 P_g(S)=\widehat g(S)^2
\]
for real \(g\). Products of the one-bit orthonormal bases are orthonormal by independence and complete by counting dimensions. Define \(d_i g=(g_{i=1}-g_{i=-1})/2\), and \(d_S\) by successive differences, which commute. On the two points \(g=\mathbb E_i g+(X_i-\mu_i)d_i g\), so \(\mathbb E_i(g\phi_i)=\sqrt{v_i}d_i g\). For any \(i\in S\), taking the remaining expectation gives \(\widehat g(S)=\sqrt{v_i}\widehat{d_i g}(S\setminus i)\). The empty set starts the induction giving \(Ug(S)=\mathbb E d_S g\). Consequently
\[
 \sum_{S\supseteq T}P_g(S)=\nu_T\,\mathbb E(d_Tg)^2,\quad
 D_i(g)=v_i\mathbb E(d_i g)^2,\quad D(g)=\sum_iD_i(g)=\sum_S |S|P_g(S).
\]
Here and throughout, \(\mathbb E(d_i g)^2\) means the expectation of the square. In particular \(D_i=p_i(1-p_i)\mathbb E(g_1-g_0)^2\) in rare-indicator coordinates. On fair signs \(D(f)\) is the sum of flip probabilities for sign-valued \(f\).

For such \(f\) write \(P=P_f\), \(V=1-P(\varnothing)\), and
\[
 \mathcal H^+(f)=\sum_{S\ne\varnothing}P(S)\log\frac{\nu_S}{P(S)},\qquad
 \Delta=D(f)-V=\sum_{S\ne\varnothing}(|S|-1)P(S).
\]
These are the [O'Donnell–Tan](https://arxiv.org/abs/1304.1347) corrected quantities. In [Shmalo, §6.1](https://arxiv.org/abs/2610.16069v1), \(q_i=\Pr(X_i=1)\) gives \(\sigma_i^2=4q_i(1-q_i)=v_i\), irrespective of orientation. Thus \(I_\mu=D\), \(V_\mu=V\) and \(\Delta_\mu=\Delta\). His nonempty natural-log functional equals \((\ln2)\mathcal H^+\). There is no conditioning of the squared coefficients on nonemptiness. Put \(\mathcal E(g)=\sum_S P_g(S)\log(\nu_S/P_g(S))\), including the empty support. Mixed differences of a function bounded in absolute value by 1 remain bounded by 1, since each step takes half a difference. Thus every summand for \(f\) is nonnegative. At a uniform root the ordinary entropy \(H(f)\) is \(\mathcal H^+(f)+P(\varnothing)\log(1/P(\varnothing))\le\mathcal H^+(f)+LV\), by \(\ln t\le t-1\). Hence any constant here exceeding \(L\) gives the same constant in ordinary FEI.

Abbreviate \(k=|S|\) inside sums. Define
\[
 \begin{split}
 a_i&=\mathbb E d_i f,\quad u_i=|a_i|,\quad \rho_i=\mathbb E(d_i f)^2,\quad
 J_i=v_i(\rho_i-a_i^2)=\sum_{S\ni i,k\ge2}P(S),\\
 W_i&=\sum_{S\ni i,k\ge2}P(S)/k,\quad \delta_i=J_i-W_i,\qquad
 W=\sum_iW_i=\sum_{k\ge2}P(S),\quad J=\sum_i J_i=\Delta+W.
 \end{split}
\]
Then \(\sum_i\delta_i=\Delta\), \(W_i\le\delta_i\), \(W\le\Delta\), \(J\le2\Delta\). If \(J=0\) the higher levels vanish and every \(d_i f\) is constant, giving zero corrected entropy. Omit indices with \(J_i=0\) in all derivative estimates. Since \(d_i f\in\{0,\pm1\}\), \(\rho_i\ge u_i\), so the singleton cost is at most \(L\,s(u_i)J_i\) with
\[
 s(u)=-2u\ln(u)/(1-u),\qquad s(0)=0,\ s(1)=2 .
\]
This follows by dividing the actual cost \(v_i u_i^2\log(1/u_i^2)\) by \(v_i u_i(1-u_i)\). The function \(s\) increases by \(\ln u\le u-1\).

**Integer rounding.** Choose any nearest integer \(b_i\) to \(a_i\), either choice in a tie. Then
\[
 (a_i-b_i)^2\le\mathbb E(d_i f-a_i)^2,\quad
 v_i\mathbb E(d_i f-b_i)^2\le2J_i .
\]
The first follows pointwise from integrality, the second by expanding about the mean. Choose \(c\in1-\sum b_i+2\mathbb Z\) closest to \(\mathbb E(f-\sum b_i X_i)\). Thus \(h=(f-\sum b_iX_i-c)/2\) is integral by parity, \(|\mathbb E h|\le1/2\), \(D_i(h)\le J_i/2\). For \(N=\mathbb E h^2\) one has \(|\mathbb E h|\le\mathbb E|h|\le N\) pointwise after taking absolute values, so \((\mathbb E h)^2\le N/2\) and \(N\le2\operatorname{Var}h\le2D(h)\). At the empty set \(|Uh|\le1/2\), at singletons \(|Uh|=|a_i-b_i|/2\le1/4\), and at higher levels \(|Uh|=|Uf|/2\le1/2\). Hence all terms of \(\mathcal E(h)\) are nonnegative. Also \(4P_h(S)\le P(S)\) for \(S\ne\varnothing\), since zero is a rounding candidate, with equality above level one. In particular \(\mathcal H^+\le 2LJ+4\mathcal E(h)\). The sharper proof uses a different centering separately on each derivative.

## 2. A fourth-moment estimate and a universal bound

This section needs no gate hypothesis. The fourth-moment argument is related to [global hypercontractivity](https://arxiv.org/abs/1906.05568). We give the needed inequality from scratch.

### 2.1. The derivative estimate

Let \(Z=\sum_T z_T\phi_T\) be any real polynomial in the product basis, \(b=3+\epsilon\), \(K=4+8/\epsilon\) with \(\epsilon>0\). Then
\[
 \mathbb E Z^4\le
 \sum_U\frac{K^{|U|}}{\nu_U}
       \left(\sum_{T\supseteq U} b^{|T|-|U|} z_T^2\right)^2 . \tag{Q}
\]
For one bit, \(\mathbb E\phi^3=-2\mu/\sqrt v\) and \(\mathbb E\phi^4=4/v-3\) by expanding. The cross term \(4xy^3\mathbb E\phi^3\) is at most \(2\epsilon x^2y^2+(2/\epsilon)(\mathbb E\phi^3)^2y^4\), so \(\mathbb E(x+\phi y)^4\le(x^2+b y^2)^2+(K/v)y^4\). To iterate, the same inequality holds for Euclidean vectors with squared norms replacing squares. Indeed the quadratic term is at most \(6\|x\|^2\|y\|^2\) and the cubic cross term is bounded by the same calculation using \(|\langle x,y\rangle|\le\|x\|\|y\|\). For the first term continue on the remaining coordinates with the concatenated vector \((x,\sqrt b\,y)\), for the second continue with \(y\) and the factor \(K/v\). The coordinates using the second choice form \(U\). At the end the squared norm sums \(b^{|T|-|U|}z_T^2\) over \(T\supseteq U\). This proves (Q), also for no variables.

Choose nonnegative reference weights \(q_i(B)\) on nonempty subsets of coordinates other than \(i\), positive wherever \(p_B=P_{d_i f}(B)>0\). They need not sum to one. Define
\[
 Q_i(U)=\sum_{B\supseteq U}q_i(B),\qquad
 R_i(B)=\sum_{U\subseteq B} b^{2(|B|-|U|)}K^{|U|}Q_i(U)/\nu_U .
\]
By Cauchy–Schwarz in (Q), any \(Z\) supported on the positive reference weights satisfies \(\mathbb E Z^4\le\sum_B z_B^4 R_i(B)/q_i(B)\).

For \(u=u_i\) set \(A_i=(u^3+(1-u)^3)^{-1/3}\). There is a constant \(c\) with
\(\mathbb E|d_i f-c|^{4/3}\le A_i J_i/v_i\).
Negate the derivative if needed to make its mean \(u\). For a Bernoulli derivative of mean \(u\) take \(c=u^3/(u^3+(1-u)^3)\). Direct substitution gives \(A_i u(1-u)\). At fixed mean the probabilities of \(+1,-1,0\) are \((\rho_i+u)/2,(\rho_i-u)/2,1-\rho_i\). As \(\rho_i\) rises from \(u\), the slope of the moment is at most
\((1+c^2)^{2/3}-c^{4/3}\le1\le A_i\)
by concavity of \(t^{2/3}\) and its subadditivity. This proves the claim.

On \(p_B>0\), put \(k=|B|+1\) and choose \(z_B=\widehat{d_i f}(B)[q_i(B)/(k p_B R_i(B))]^{1/4}\), zero elsewhere. In particular \(z_\varnothing=0\), since only nonempty derivative masks are used. Thus \(\mathbb E Z=0\) and \(\mathbb E Z^4\le W_i/v_i\). The inner product with \(d_i f-c\) equals
\[
 \sum_B\frac{p_B}{k}\left(\frac{k^3 q_i(B)}{p_B R_i(B)}\right)^{1/4}
 \le (A_i J_i/v_i)^{3/4}(W_i/v_i)^{1/4}
\]
by Hölder. Divide by \(W_i/v_i\), apply log concavity to the weighted average, multiply by \(4W_i\), and add the \(\log\nu_B\) terms. With \(S=B\cup\{i\}\), \(v_i p_B=P(S)\), this gives
\[
 \sum_{S\ni i,k\ge2}\frac{P(S)}{k}\log\frac{\nu_S}{P(S)}
 \le\sum_{S\ni i,k\ge2}\frac{P(S)}{k}
   \left[\log\frac{\nu_B R_i(B)}{q_i(B)}
               +3\log\frac{A_i J_i}{k W_i}\right]. \tag{D}
\]
In all applications, the left sides sum to the entire higher-level entropy.

A useful version has \(Q_i(U)\le M_i a^{|U|}\nu_U\). Then \(R_i(B)\le M_i(b^2+Ka)^{|B|}\). The singleton and final log terms in (D) together cost at most \((87/20)L\Delta\). Indeed for \(w=W_i/\delta_i\in(0,1]\), \(u=u_i\), divide by \(L\delta_i\), use \(k\ge2\) and \(\ln t\le t-1\). This gives at most
\[
 (1+w)s(u)+w\ln A_i^3+\tfrac32(1-w)
 \le\max\{s(u)+3/2,2s(u)-\ln(1-3u(1-u))\}<87/20.
\]
Use \(s\le2\) for the first term. For the second, bisect \([0,1]\) until on every interval \([x,y]\) the sum of \(2s(y)\) and the negative log evaluated at the point nearest \(1/2\) is below \(87/20\). Outward arithmetic verifies all 124 terminal intervals.

### 2.2. A pair profile for all product measures

**Theorem 2.** Set \(t_{ij}=\sum_{S\ni i,j}P(S)/|S|\) for \(i\ne j\). Then
\[
 \mathcal H^+(f)\le
 C_{\rm p}\Delta+\sum_{i\ne j} t_{ij}\log^+(v_j W_i/t_{ij}),\qquad
 C_{\rm p}=(\tfrac{87}{20}+\tfrac23)L+\log36 <\tfrac{25}2 . \tag{P}
\]
The sum omits zero entries. Indeed \(t_{ij}\le W_i\) and \(\sum_{j\ne i}t_{ij}=\delta_i\). In (D) take the independent subset law with inclusion probabilities \(\gamma_j=(2/3)\beta_j,\ \beta_j=t_{ij}/W_i\), omitting its empty outcome. A zero \(\beta_j\) is consistent with every positive derivative mass. With \(b=4,K=12\) one has \(R_i(B)\le\prod_{j\in B}(16+12\gamma_j/v_j)\). After multiplying by \(\nu_B/q_i(B)\), present coordinates thus cost \(\log(12+24 v_j/\beta_j)\le\log 36+\log^+(v_j/\beta_j)\). Absent coordinates cost at most \((2/3)L\delta_i\) in total since \((1-\beta)\log(1/(1-\gamma))\le (1-\gamma)\log(1/(1-\gamma))\le L\gamma\). This proves (P).

On fair inputs one can replace \(C_{\rm p}\) by \((87/20+1)L+\log 9<11\). In fact (Q) holds with \(b=3,\ K=0\) since the odd moments vanish. Take \(\gamma_j=\beta_j\), allowing forced inclusions. The present costs are at most \(\log 9+\log(1/\beta_j)\). The absent costs sum to at most \(L\delta_i\).

Here are precise comparisons. The unverified [December 2 partner bound](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-02-codex-scheduled.md) already uses the ordered pair law \(t_{ij}/\Delta\), with coefficient two on its conditional entropy. In (P) the term is at most **one** times \(\Delta\) times that entropy, since \(v_j W_i\le\delta_i\) and \(t_{ij}\le\delta_i\). It also keeps the variance and degree savings inside the logarithm. Replacing \(\log^+x\) by \(\log(1+x)\) and applying concavity first at each \(j\) and then globally bounds the extra term by
\[
 \sum_j\delta_j\log(1+v_j W/\delta_j)
 \le\Delta\log(1+(W/\Delta)\textstyle\sum_j v_j).
\]
One may omit irrelevant coordinates and \(\sum v_j\le4\sum p_j\). Independent of this relaxation, the pair term always drops to zero when all positive \(t_{ij}\ge v_j W_i\).

On the uniform cube the positive part is unnecessary. The row and column sums of \(t\) are both \(\delta\). Thus the extra term equals
\[
 \sum_j\delta_j\log(W/\delta_j)
 -\Delta\,D_{\rm KL}\left((t_{ij}/\Delta)_{ij}\ \middle\|\ 
                      (W_i/W)_i\otimes(\delta_j/\Delta)_j\right).
\]
Take \(t_{ii}=0\) in this display. This is expansion of the log, and nonnegativity of the divergence follows by log concavity. Since \(W\le1\), \(\delta_i\le I_i=D_i(f)\), and the derivative of \(x\log(1/x)\) is at least \(-L\) for \(0<x\le1\), the term is at most \(\sum I_i\log(1/I_i)+LV\). Restoring the empty mass and using \(2L<11\) gives \(H\le 11\mathbf I+\sum I_i\log(1/I_i)\). This latter scale in [Han, v2, Theorem 1](https://arxiv.org/pdf/2312.08271v2#page=4) also follows directly by summing binary marginal entropies, with a better linear coefficient. Han flags related work by Keller, Mossel and Schlank. The content of (P) is the bias correction, deficit and **conditional pair information**. It need not improve every numerical estimate.

For a strict separation in order of magnitude take a fair \(n\)-bit AND. All nonempty coefficients have magnitude \(2^{1-n}\), \(I_i=2^{1-n}\), and \(\mathbf I=n2^{1-n}\). By symmetry \(W_i=W/n\), \(t_{ij}=\Delta/[n(n-1)]\), and \(W\le4\cdot2^{-n}\), \(\Delta\ge(2n-4)2^{-n}\). For \(n\ge3\), \(W_i/t_{ij}\le4\). The pair bound plus the empty term is \(O(\mathbf I)\), while the marginal expression is \(n\mathbf I\).


### 2.3. Removing a frequently pivotal coordinate

The one-coordinate strategy of [González, MacManus and Pereyra](https://arxiv.org/abs/2606.00246v2) and the [one-coordinate equivalence of Shmalo](https://doi.org/10.5281/zenodo.24126590) are helpful for large influences. Here we charge the corrected product entropy to the exact deficit removed by the restriction. Fix an input \(i\) with \(\rho=\rho_i>0\). Let \(f_\xi\) denote the restriction at \(X_i=\xi\), averaged below with the actual sign probabilities. Write \(F=(\ln 2)\mathcal H^+\). Then
\[
 \Delta(f)-\mathbb E_\xi\Delta(f_\xi)=J_i,\qquad
 F(f)-\mathbb E_\xi F(f_\xi)\le
 J_i\left[s(\rho)+3+2\ln\left(\tfrac23+\sqrt{A(\rho)}\right)\right], \tag{E}
\]
where \(A(\rho)=1/[\rho(1-\rho)]\) up to \(1/2\), and \(A(\rho)=4\) thereafter.

For \(T\) away from \(i\), set \(x=Uf(T),y=Uf(T\cup\{i\}),Z=X_i-\mu_i\). Then \(Uf_\xi(T)=x+(\xi-\mu_i)y\), so the average squared coefficient is \(x^2+v_i y^2\). For nonempty \(T\) the deficit weights differ by 1 on the \(y\)-part. The empty \(T\) contributes no deficit on either side. This proves the first equality. Let \(G(t)=t^2\ln t^2,\ G(0)=0\). The entropy loss on such a nonempty pair is
\(\nu_T[\mathbb E G(x+Zy)-G(x)-v_iG(y)]\).
This vanishes when \(y=0\). Otherwise divide by \(\nu_T y^2\). The \(\ln y^2\) terms cancel by the same second-moment identity, leaving \(\mathbb E G(r+Z)-G(r)\) with \(r=x/y\). Taylor's formula with integral remainder and \(\mathbb E Z=0\) give
\[
 \mathbb E\left[Z^2\int_0^1(1-t)(6+4\ln|r+tZ|)\,dt\right]
 \le v_i[3+2\ln(|r|+2/3)] .
\]
This notation integrates over \(Z\) as well as \(t\). The logarithmic singularity is integrable, since \(G'\) is continuous at zero and the displayed second derivative has an integrable primitive on both sides. For the upper bound use log concavity with weights \(Z^2/v_i\) and density \(2(1-t)\), whose mean is \(1/3\), then \(|Z|\le2\).

If \(J_i=0\), all nonempty pairs have \(y=0\), and the singleton also has zero cost. Otherwise sum with weights \(v_i\nu_T y^2/J_i\) and use log concavity and Cauchy–Schwarz. The mean of \(|r|\) is at most
\[
 \sqrt{\frac{\operatorname{Var}_{-i}(\mathbb E_i f)}{\rho-u_i^2}}
 \le\sqrt{A(\rho)}.
\]
Indeed the numerator is at most 1, and \(u_i\le\rho\). For \(\rho\ge1/2\) and \(u_i\le1/2\) the denominator is at least \(1/4\). For \(u_i>1/2\) the two slice means differ by \(2u_i\), so their absolute values are at least \(2u_i-1\). The variance of their mixture of **functions** is at most the mixture of their variances by convexity of the squared norm after centering. This gives numerator at most \(4u_i(1-u_i)\) and denominator at least \(u_i(1-u_i)\). The case \(u_i=1\) already had \(J_i=0\). Add the singleton charge bounded by \(s(u_i)J_i\le s(\rho)J_i\) to obtain (E).

For a restriction-closed class one can now eliminate all coordinates above a fixed pivot probability. For the constants \(23/2,57/5+2\log m\ (m\ge2),41/4\) in §§3.3–3.4 the respective cutoffs are \(1/104,1/384,1/32\). We also use \(1/128\) at \(59/5\) and \(1/4096\) at 21. From each cutoff to 1, the bracket in (E) is below the corresponding constant times \(\ln2\). Double the lower endpoint until \(1/2\), truncating there, then take \([1/2,1]\). On each interval \([x,y]\) use \(s(y)\) and \(A(x)\). The verifier checks all the resulting intervals with \(m=2\) for the second constant. Whenever some \(\rho_i\) meets the cutoff use (E) and induction on the two restrictions. Constants and zero-dimensional cubes start the induction.

Here is a sharper version of (E) used for the principal constants. Put \(G(t)=t^2\ln t^2\) as above, and
\[
 b_a(x)=\frac{(1+a)G(x+1)+(1-a)G(x-1)-2G(x+a)}{2(1-a^2)}
 \qquad(0\le a<1,\ x\ge0).
\]
At \(a=1\) use the limit
\(b_1(x)=x+1+2\ln(x+1)+\tfrac12(x-1)^2\ln(|x-1|/(x+1))\),
with zero last term at \(x=1\). If \(|\mu_i|\le a\), the bracket in (E) can be replaced by
\[
                 s(\rho)+b_a(1/\sqrt{\rho}). \tag{E'}
\]
Indeed on each nonempty pair with \(y\ne0\) put \(r=x/y-\mu_i\), using the pair coefficients from (E). After dividing by \(\nu_T v_i y^2\) the loss is the formula for \(b_{\mu_i}(r)\) extended to signed arguments. It is
\(3+\mathbb E\ln|r+U|^2\), where \(U\) has triangular density \((1+u)/(1+\mu_i)\) on \([-1,\mu_i]\), \((1-u)/(1-\mu_i)\) on \([\mu_i,1]\). This follows by the two integral remainders in (E). Reflect to make \(r\ge0\). For any interval \([l,h]\) obtained by intersecting \([-1,1]\) with an interval centered at \(-r\), its mass is smallest at mode \(a\) among modes in \([-a,a]\). Indeed at mode \(m\in[l,h]\) it is
\(1-(l+1)^2/[2(1+m)]-(1-h)^2/[2(1-m)]\), concave in \(m\). Outside \([l,h]\) it increases up to \(l\) and decreases beyond \(h\) by integrating one branch of the density. Thus a minimum is at an endpoint, and the density at mode \(a\) exceeds that at \(-a\) on the positive half and is smaller on the negative half, while \(l+h\le0\) for a nonempty interval. This proves the claimed comparison, hence also monotonicity of \(b_a\) in \(a\).

The map \(t\mapsto b_a(\sqrt t)\) is increasing and concave. For \(x>0\), \(b_a'(x)-x b_a''(x)\ge0\), since multiplication by \(1-a^2\) gives
\[
  (1+a)\ln(x+1)^2-(1-a)\ln|x-1|^2-2a\ln(x+a)^2\ge0 .
\]
Use continuous first derivatives across \(x=1\) and pass to limits at \(a=1\). Concavity and divergence to \(+\infty\) imply monotonicity. The mean of \(r^2\) with weights \(\nu_T y^2/(\rho-u_i^2)\) is at most \((1-\rho)/(\rho-u_i^2)\le1/\rho\). Indeed the numerator is at most the second moment of \((f_++f_-)/2\), which is precisely \(1-\rho\). Jensen proves (E'). This derivation does not assume unateness.

## 3. Regular functions and sharp product constants

A sign function is **regular** here if, after orienting inputs by sign changes, it is increasing and admits an order in which moving one positive sign from a later position to an earlier negative position cannot decrease the output. This is the desirability convention in [Shmalo](https://arxiv.org/pdf/2610.16069v1#page=2). A threshold with arbitrary real weights is regular by orienting weights nonnegative and sorting them in decreasing order. Equal weights, zero weights and either consistent boundary convention cause no problem.

**Theorem 1.** At each internal node of a formula allow any Boolean combination of at most \(m\ge1\) regular tests of its children. The tests may overlap and use different orientations and orders. Assume the children have disjoint leaf sets. Arbitrary signed literals, constants, negations and parity gates are also allowed. Under every product law,
\[
 \boxed{\mathcal H^+(f)\le C_m\Delta(f),\qquad C_1=35/4,\qquad
 C_m=57/5+2\log m\quad(m\ge2).}
\]
There is no depth, arity, weight or bias parameter. More generally, if each unate test has a partition into at most \(q\) chains on which the swap condition holds, use \(11.5+\log q\) for \(m=1\) and \(C_m+\log q\) otherwise. For \(m=1,q=1\) the sharpest bound here uses §§3.5–3.6 and §7. The following direct proof gives the other claims. Composition is proved in §4.4.

### 3.1. Antichains and product refresh

Fix \(i\) in one test and fix everything outside \(i\) and its predecessors in its chain. The predecessor configurations where changing \(i\) changes the test are an antichain in the oriented bits. Otherwise take two distinct comparable configurations. At the smaller the positive setting of \(i\) is accepted. Swap that sign with a predecessor newly positive at the larger configuration, then increase the remaining differing bits. Acceptance persists, contradicting rejection with \(i\) negative at the larger configuration. This also covers ties. A change of the combined function requires some changing test. No monotonicity of the combining map is used.

For independent indicators, the probability of an antichain is at most the largest point mass of their sum. Here is a proof, also explaining the weighted-chain step of the [December discrete-cube note](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-03-codex-wave-log-sobolev.md). Fix deterministic bits first. Given size \(j\), a subset has probability proportional to the product of its odds. Couple consecutive size laws by inclusion, by induction on the number of bits. For the last bit with odds \(a\), let \(e_j\) be the elementary symmetric sums of the other odds, zero outside their range. The conditional probability \(a e_{j-1}/(e_j+a e_{j-1})\) increases with \(j\), since \(e_j^2\ge e_{j-1}e_{j+1}\). To verify log concavity, adjoining odds \(b\) replaces \(e_j\) by \(e_j+b e_{j-1}\). The new difference of products has constant and quadratic terms nonnegative by the old inequalities and linear coefficient \(e_j e_{j-1}-e_{j-2} e_{j+1}\ge0\) by decreasing ratios, with no internal zeros. Start at \(e_0=1\). Couple the last indicators by one uniform draw. The remaining sizes are equal or consecutive, so use identical sets or the induction hypothesis. Chaining the resulting transition probabilities gives a random nested chain with the prescribed size marginals. It meets the antichain at most once. The conditional probabilities therefore sum to at most one, proving the assertion.

If \(r\) is the sum of the **sign** variances, every size mass is at most
\[
 H_0(r)=\frac{2}{\pi}\int_0^{\pi/2} e^{-(r/2)\sin^2 t}\,dt .
\]
Indeed integrate the characteristic function against the exponential of the opposite integer frequency over a period. Orthogonality picks out the mass. Each factor has modulus \(\sqrt{1-v_j\sin^2 t}\) at frequency \(2t\), at most \(e^{-v_j\sin^2 t/2}\). For later use,
\[
 H_0(r)\le(1+r/2)^{-1/2},\qquad
 r H_0(r)^2\le32/27. \tag{A}
\]
For these bounds use \(e^{-y}\le(1+y)^{-1}\) and \(e^{-y}\le(1+y/2)^{-2}\). The average of \((1+x\sin^2 t)^{-1}\) is \((1+x)^{-1/2}\) by substituting \(\tan t\). Adding \(x\) times its derivative gives the squared-denominator average \((1+x/2)/(1+x)^{3/2}\). For \(x=r/4\), \(4x(1+x/2)^2/(1+x)^3\) has derivative of the sign of \(2-x\) and maximum \(32/27\).

Refresh a coordinate by replacing it independently from its own law with probability \(\eta\). Given its old sign, the new rare probability is \(\eta p_j\) or \(1-\eta(1-p_j)\), and **both signs** have probability at least \(\eta p_j\). The conditional sign variance is at least \(\eta v_j\) by concavity of variance in the Bernoulli parameter. The new signs are still conditionally independent given the input. For any real \(g\), refreshing a set \(C\) gives
\[
 \mathbb E[g(X)g(Y)] =\sum_B(1-\eta)^{|B\cap C|}P_g(B),
\]
since the conditional expectation of each refreshed basis factor is \(1-\eta\) times the old one. On an antichain fiber, condition also on the new coordinates outside that fiber before applying (A). For \(d_i f\) the absolute value equals its square, so the resulting estimate for the normalized derivative law \(\Pr(B)=P_{d_i f}(B)/\rho_i\), refreshing the full derivative cube, is
\[
       \mathbb E z^{k-1}\le\sum_{\ell=1}^m H_0((1-z) r_{\ell i}),
       \qquad k=|B|+1,\quad 0\le z\le1, \tag{R1}
\]
where \(r_{\ell i}=\sum_{j\text{ before }i}v_j\) in its chain in test \(\ell\). We may pad with constant tests. All ranks are fixed before sampling. The right side at \(z=0\) also bounds \(\rho_i\) by applying the antichain bound directly to the **support**, regardless of derivative signs.

### 3.2. One rank for many orders

Put
\[
 r_i=\left(\sum_{\ell=1}^m r_{\ell i}^{-1/2}\right)^{-2},
\]
taken as zero if any predecessor sum vanishes. This avoids paying separately for the number of orders when merging them. For the derivative at \(i\) let \(w=W_i/\delta_i\in(0,1]\), \(u=u_i\). For every decreasing function of \(k\), its expectation under the weights \(P(S)(1-1/k)/\delta_i\) on \(i\in S,\ k\ge2\) is at most its expectation in (R1). Indeed the weight tilt \(1-1/k\) increases with \(k\), so the covariance is nonpositive by averaging the product of differences on two independent copies. The same holds for conditioning only on \(k\ge2\).


Take \(a=10,\ C=399/250\). For \(s\ge0\) put
\[
  F_*(s)=\frac{2C}{\sqrt a}\int_0^s\frac{1-e^{-x^2}}{x^2}\,dx,\qquad
  H_*(s)=\frac2s\int_0^s\int_0^{x^2}\frac{1-e^{-t}}{t}\,dt\,dx ,
\]
using continuous values at zero. Put \(\alpha=W_i/J_i=w/(1+w)\), \(s=\alpha r_i/(C\sqrt a)\). We will use the following rank bound, in nats:
\[
 \mathbb E_{\rm tilt}\, 2\ln(1+r_i/(a k))
       \le (1+w)F_*(s)-w H_*(s). \tag{R2}
\]
The expectation uses the weights \(P(S)(1-1/k)/\delta_i\) as above. Rank zero is immediate.

Write \(r=r_i>0\). Under the derivative law **conditioned on \(k\ge2\)** the mean of \(1/k\) is \(\alpha\). For \(0\le u\le r\) put \(\Phi(u)=\mathbb E(1-u/r)^{k-1}\) under that conditional law, and extend by zero above \(r\). Then
\[
 \int_0^\infty\Phi=\alpha r,\qquad
 \int_0^R\Phi(u)\,du\le C\sqrt R\quad(R\ge0). \tag{R3}
\]
For the second bound use (R1), which remains valid after conditioning by monotonicity. For \(T>0\), integration by parts against \(-\cot t\) gives
\[
 \int_0^T H_0(y)\,dy=
 \frac4\pi\int_0^{\pi/2}\frac{1-e^{-(T/2)\sin^2 t}}{\sin^2 t}\,dt
 =\frac{4T}{\pi}\int_0^{\pi/2}
                  \cos^2t\,e^{-(T/2)\sin^2t}\,dt
 \le\sqrt{8T/\pi}.
\]
The boundary product vanishes at both ends. Substitute \(x=\sqrt T\sin t\), bound the remaining cosine by one and use \(\int_0^\infty e^{-x^2/2}\,dx=\sqrt{\pi/2}\), obtained by squaring and integrating over the quadrant in polar coordinates. Apply this bound to \(H_0(u r_{\ell i}/r)\) and sum over \(\ell\), using \(\sum_\ell\sqrt{r/r_{\ell i}}=1\) and \(\sqrt{8/\pi}<C\).

Set \(j(u)=2(1-e^{-u/a})/u\), \(J_*(u)=\int_0^u j(t)dt\). For fixed \(k\), integrating \(2z^{k-1+t}\) over \(0\le z\le1,\ 0\le t\le r/a\), using \(z^t\le e^{-t(1-z)}\) and setting \(u=r(1-z)\), gives
\[
 2\ln(1+r/(a k))\le\int_0^r(1-u/r)^{k-1} j(u)\,du .
\]
Multiply by \(1-1/k\). Since \((1-u/r)^{k-1}/k\ge r^{-1}\int_u^r (1-v/r)^{k-1}dv\), averaging and exchanging the integrals bounds the result by \(\int\Phi(u)[j(u)-J_*(u)/r]du\).

This last integrand's bracket decreases with \(u\). By (R3) the integral is at most the integral of the same bracket at \(u=ax^2\) against \(C\sqrt a\,dx\) on \(0\le x\le s\). Indeed the new measure has cumulative mass \(\min(C\sqrt u,\alpha r)\) and the same total mass. Integrating a decreasing function by parts proves the comparison, also when the function changes sign. Substitution gives \(F_*(s)-\alpha H_*(s)\). Divide by \(1-\alpha\) to obtain (R2).


For any \(a>0\) define \(t_j(k)=(1+r_j/(ak))^{-2}\). With at most \(q\) chains per test,
\[
 \sum_j v_j t_j(k)\le q(m+\mathcal V\,m^2 k),
 \quad \mathcal V=\begin{cases}a&m=1,\\5a/4&m\ge2.\end{cases} \tag{R4}
\]
For a single order per chain this is a decreasing left-endpoint sum with widths at most one, exceeding the integral \(ak\) by at most one per chain. For several orders split coordinate \(j\) into an interval of length \(v_j\), writing \(x\in[0,v_j)\) for its local position. Discard points with \(r_{\ell j}+x<1\) in any order. Their total length is at most \(mq\). On the remainder \(r_{\ell j}\ge r_{\ell j}+x-1\ge0\). Let \(F(y)=y^4/(1+y^2)^2\) and use the convex increasing majorant \(G\) equal to \(F\) up to 1 and \(y/2-1/4\) thereafter. Indeed \(F'=4y^3/(1+y^2)^3\) increases up to 1 and decreases thereafter. Except for endpoints of measure zero,
\[
 t_j(k)=F\left(\sum_\ell\sqrt{ak/r_{\ell j}}\right)
 \le \frac1m\sum_\ell G\left(m\sqrt{ak/(r_{\ell j}+x-1)}\right).
\]
Integrating in each order gives at most \(q m^2 ak\int_0^\infty G(y^{-1/2})dy\). The integrals on \((0,1)\) and \((1,\infty)\) are \(3/4\) and \(1/2\). This proves (R4).

### 3.3. Completing the direct single-gate proof

We work in nats. By §2.3 assume all \(\rho_i<u_*\). Put \(M=qm^2\) and use the following parameters. The last row is used in §3.4 with \(m=1\).

| Case | \(\mathcal V\) | \(\kappa\) | \(b\) | \(\tau\) | \(u_*\) | Target in bits before \(\log M\) |
|---|---:|---:|---:|---:|---:|---:|
| One test | \(10\) | \(11/10\) | \(33/10\) | \(7/10\) | \(1/104\) | \(23/2\) |
| Several | \(25/2\) | \(26/25\) | \(63/20\) | \(17/20\) | \(1/384\) | \(57/5\) |
| Counts | \(5/2\) | \(6/5\) | \(7/2\) | \(3/5\) | \(1/32\) | \(41/4\) |

Set \(a=10,\ d=|B|\ge1,\ k=d+1\). In each case we have
\(\sum_j v_j t_j(k)\le M\mathcal V(d+\kappa)\), by (R4) for the first two and the volume calculation below for the third. With \(K=4+8/(b-3)\) put
\[
 B_0=\mathcal V e^\tau/\tau,\quad v_*=b^2+\frac{K\tau}{M\mathcal V},
 \qquad q_i(B)=\frac{\nu_B\prod_{j\in B}t_j(k)}
                   {(M B_0)^d(d+\kappa)^3}.
\]
The cubic factor compensates the \(k^{-3}\) inside the log in (D). Define
\[
 \begin{split}
 F(A,t)&=A^{-3}-t\left(\frac1{A^2(A+1)}+\frac1{A(A+1)^2}\right)
                 +\frac{t^2}{A(A+1)(A+2)},\\
 h&=\max\{e^{\kappa\tau} F(\kappa,\tau)-\kappa^{-3},
                   e^{\kappa\tau}F(1+\kappa,\tau)\}.
 \end{split}
\]
We claim for every \(U\) of size \(l\),
\[
 Q_i(U)\le h\,\nu_U(\tau/(M\mathcal V))^l,\qquad
 R_i(B)\le h\,v_*^d. \tag{R5}
\]
Indeed, for \(d=l+j\) the sum over \(B\supseteq U\) of that size costs at most
\[
  \nu_U(M B_0)^{-l}(\tau e^{-\tau})^j
          \frac{(j+l+\kappa)^{j-3}}{j!}.
\]
The product of \(t\)'s on \(U\) is at most 1. For the other \(j\) factors the \(j\)-th elementary symmetric sum is at most the \(j\)-th power of the sum divided by \(j!\), by expanding the power and counting distinct indices.

Here is the series calculation. For \(0\le t<1,\ A>0\),
\[
 \sum_{j\ge0}\frac{(j+A)^j}{j!}(t e^{-t})^j=e^{At}/(1-t).
\]
With formal variable \(z=t e^{-t}\), compute the coefficient of \(z^j\) in \(e^{At}/(1-t)\) by extracting the coefficient of \(t^{-1}\) after multiplying by \(z^{-j-1}dz/dt\). This substitution rule follows on monomials \(z^s\). For \(s\ne-1\) the substituted differential is a derivative and for \(s=-1\) it gives \(1/t-1\). The result is the coefficient of \(t^j\) in \(e^{(j+A)t}\). The series converges for \(|z|<1/e\) by \((j+A)^j/j!\le e^{j+A}\). Both real analytic sides agree near zero and hence on \([0,1)\) by continuation of Taylor series.

Apply \(g(z)\mapsto z^{-A}\int_0^z s^{A-1}g(s)ds\) three times. Each step divides coefficient \(j\) by \(j+A\). On substituting \(s=y e^{-y}\), the right side after each step is \(e^{At}\) times respectively
\[
 \frac1A,\qquad\frac1A\left(\frac1A-\frac{t}{A+1}\right),\qquad
 \frac1A\int_0^1 x^{A-1}(1-tx)
       \left(\frac1A-\frac{tx}{A+1}\right)dx=F(A,t).
\]
The last expression decreases with \(A\), since each positive factor in the integral is nonincreasing. Take \(A=l+\kappa,\ t=\tau\), dropping the \(j=0\) term \(\kappa^{-3}\) at \(l=0\). The factor \(e^{l\tau}\) cancels that in \(B_0^l\), giving the first inequality of (R5). The second follows by the binomial theorem in the definition of \(R_i\).

In (D), \(\ln(\nu_B/q_i(B))\) contributes \(d\ln(MB_0)+3\ln(d+\kappa)\) and the sum of the rank costs at the other \(d\) bits. Upon summing over \(i\) the rank cost at \(j\in S\) occurs \(k-1\) times with multiplier \(P(S)/k\). Hence its total at \(j\) is bounded by \(\delta_j\) times (R2). The \(d\) terms also sum with weight \(\delta_i\), and the terms independent of \(d\) with weight \(W_i\). Use
\((d+\kappa)/k\le(1+\kappa)/2,\ J_i/W_i=(1+w)/w,\ \ln A_i^3\le H_u=-\ln(1-3u_*(1-u_*))\).
Adding the singleton estimate and setting \(w=W_i/\delta_i\), the coefficient per \(\delta_i\), apart from \(\ln M\), is at most
\[
 \begin{split}
 C(w,s)={}&(1+w)s(u_*)+(1+w)F_*(s)-wH_*(s)
          +\ln(B_0 v_*)\\
        &+w\,[\ln(h(1+\kappa)^3)+H_u]
          +3w\ln((1+w)/(2w)). \tag{R6}
 \end{split}
\]

Here are full details of the univariate interval checks used here and in §4.3. Both \(F_*,H_*\) increase. On \(0\le s\le2\) use the upper and lower bounds, respectively,
\[
 \frac{2C}{\sqrt a}\sum_{j=1}^{17}\frac{(-1)^{j+1}s^{2j-1}}{j!(2j-1)},
 \qquad
 2\sum_{j=1}^{18}\frac{(-1)^{j+1}s^{2j}}{j!\,j(2j+1)}.
\]
These follow by Taylor's remainder for the negative exponential and integration. Denote the endpoint bounds at 2 by \(F_2,H_2\). For \(s\ge2,\ t=2/s\), use
\[
    F_*(s)\le F_2+\frac{C}{\sqrt a}(1-t),\qquad
    H_*(s)\ge H_2-4\ln t-\frac{1773}{1000}(1-t).
\]
Indeed \(F_*'\le2C/(\sqrt a\,s^2)\), and \(H_*'=4s^{-2}\int_0^s(1-e^{-x^2})dx\ge4/s-2\sqrt\pi/s^2\) by integration by parts. The inequalities for \(\pi\) follow from \(3.141<\pi<3.142\), checked by \(\pi/4=\arctan(1/2)+\arctan(1/3)\) and 20 and 21 terms of the series obtained from the finite geometric series for \((1+x^2)^{-1}\).

In \(v_*\) use \(M=1,4,1\) respectively, increasing the bound. On any interval in \(s\) or \(t\), substitute the upper bound for \(F_*\) at the larger \(s\) and the lower bound for \(H_*\) at the smaller \(s\), allowing \(t=0\) for the limit of \(F_*\). Now the only nonlinear dependence on \(w\) in (R6) is concave. The tangent at \(0<z<1\) to \(w\ln((1+w)/(2w))\) is
\[
            w\ln((1+z)/(2z))+(z-w)/(1+z).
\]
Its second-derivative test uses \(-1/[w(1+w)^2]\) for the original function. Check the two endpoints \(w=0,1\) after replacing by the tangent. The verifier chooses \(z\) on a \(1/4096\) grid by derivative bisection and accepts an interval only if **both** endpoint upper bounds are strictly below the target times \(\ln2\). Otherwise bisect the interval. This certifies the entire domain with 20, 21 and 20 terminal intervals, respectively. Summing and restoring \(\Delta\ln M\) proves the single-gate constants. The induction by (E) is valid because restriction preserves the orders and surviving chains.

For parity, \(P(S)=\nu_S\prod_{j\notin S}(1-v_j)\). Its corrected entropy is
\[
 \sum_i(1-v_i)\log\frac1{1-v_i}
                  \left(1-\prod_{j\ne i}(1-v_j)\right)\le L J
\]
by summing over nonempty supports omitting \(i\). Constant and literal cases have zero corrected entropy and deficit.

### 3.4. Arbitrary functions of counts, with sign changes

**Count theorem.** Partition the variables into \(q\ge1\) blocks. Suppose every slice obtained by fixing all but one block is an arbitrary function of the number of positive signs in that block, after sign changes that may depend on the fixed exterior. Then a product FEI+ constant is
\[
                                41/4+\log q . \tag{R7}
\]
This covers arbitrary symmetric functions with unequal input biases, even if the answer changes at every consecutive count. It also covers functions of the count of positive products of disjoint equal-length groups, by taking one position from every group as a block.

Take \(m=1\) and \(r_i=\sum_{j\ne i\text{ in its block}}v_j\). After fixing the outside, the derivative at \(i\) is, up to a common sign, \((F(l+1)-F(l))/2\) at count \(l\) of the other positive oriented signs. Here \(F\) takes values \(\pm1\). If the count law has masses \(b_l\), then
\[
 \left|\sum_l b_l(F(l+1)-F(l))/2\right|
 \le\tfrac12\sum_l|b_{l-1}-b_l|=\max_l b_l,
\]
extending masses by zero and summing over the full boundary. The last equality holds because the count law is unimodal by log concavity as proved in §3.1. Thus under refresh, even after fixing the exterior of the new sample, the absolute **conditional mean** of the signed derivative is at most \(H_0((1-z)r_i)\). Multiplying by the old derivative and using \(\mathbb E|d_i f|=\rho_i\) gives (R1). This is sufficient for (R2)–(R3). The stronger support estimate \(\rho_i\le H_0(r_i)\) would be false here, as parity illustrates.

For (R4), one block of total variance \(R\) contributes at most \(R/(1+(R-1)/x)^2\) with \(x=10k\ge20\) for the nonempty derivative masks in §3.3. The maximum over \(R\ge0\) is \(x^2/[4(x-1)]\) at \(R=x-1\). This is at most \(x/4+1/2\). Thus each block contributes at most \((5/2)(d+6/5)\), exactly the required volume in the counts row. This proves (R7). Restricting signs preserves the hypothesis. For the exponential moment in §6.3 the weaker original volume bound follows from (R4) using any order inside each block, since the full predecessor mass is at least that in the chosen order.

### 3.5. A sharper ordinary FEI bound on fair signs

**Fair regular-gate theorem.** On fair inputs, a single regular sign satisfies
\[
             H(f)\le\log_2(24+2e)\,\mathbf I(f)<4.88\,\mathbf I(f) \tag{R8}
\]
when \(\mathbf I(f)>0\), with equality of the zero quantities in the constant case. This improves the ordinary \(H/\mathbf I\) corollaries of the bounds \(8.937\) of [Shmalo](https://arxiv.org/abs/2610.16069) and \(8.5\) reported in the unverified [Mergen's December 3 note](https://github.com/gokhanmergen/agentic-information-theory/blob/4f0028d078198abaa88040d2b66380b149bb6e20/attempts/log-sobolev-hypercube-sharp/2026-12-03-codex-wave-log-sobolev.md). Both comparisons use \(D_{\min}\le\mathbf I\). Equation (R8) gives no improved constant for \(D_{\min}\) or for arbitrary character multiples. It does not substitute for the product FEI+ bound at internal nodes.

Orient the signs and put them in the regular order. We may assume the probability \(p\) of acceptance is at most \(1/2\), by replacing \(f(x)\) with \(-f(-x)\) if needed. This preserves order, monotonicity and spectrum. Write \(I=\mathbf I(f)>0,\ V=4p(1-p)\) and let \(h\) denote binary entropy in bits.

For a nonempty spectral mask in increasing order, record the number of skipped indices before each selected \(i\), starting from position 1. Call this gap \(g_i\). For any positive probability distribution \(q\) on the nonnegative integers,
\[
 H(f)\le h(V)+I h(V/I)+\sum_S P(S)\sum_{i\in S}\log(1/q_{g_i}). \tag{R9}
\]
Indeed conditional on being nonempty, use the geometric distribution on positive lengths with stop probability \(V/I\), then independent gaps of law \(q\). These data determine the mask. Overlong strings are allowed in the reference, which therefore induces a subprobability on the valid masks. The expected length is \(I/V\) under the true conditional law. The cross-entropy bound by log concavity gives (R9), including the point-mass length law at \(V/I=1\).

Two elementary inequalities give
\[
 h(V)+I h(V/I)\le
  4p\log(1/p)+\beta V+\log(1+e/12) I,\qquad \beta=\log 3 .
\]
First \(h(V)\le V[\log(1/V)+L]\le4p\log(1/p)+(L-2)V\). For the second step use \(p\log(1/p)\ge (1-p)\log(1/(1-p))\) on \([0,1/2]\), since the difference is concave there and zero at the ends. Next compare the Bernoulli law of probability \(V/I\) to one with odds \(e/12\), obtaining \(h(V/I)\le\log(1+e/12)-(V/I)(L-2-\beta)\).

Now reveal the input **from last to first**. At \(i\) fix the revealed suffix and let \(m=i-1\). On the \(m\) predecessors put
\[
 C=\{f_{i=1}=1,\ f_{i=-1}=-1\},\quad B=\{f_{i=-1}=1\},
 \qquad c=\Pr(C),\quad b=\Pr(B),\quad x=b/c
\]
when \(c>0\). We have \(d_i f=1_C\). The conditional acceptance probabilities before and after the reveal are \(b+c/2\) and \(b,b+c\), respectively. Thus the increase of four times the average of \(z\log z\) on these probabilities is \(c E(x)\), where
\[
 E(x)=2\left[(x+1)\log\frac{x+1}{x+1/2}
                      +x\log\frac{x}{x+1/2}\right],\qquad E(0)=2 .
\]
The increase is zero at \(c=0\). These increments telescope to \(4p\log(1/p)\), since the fully revealed probability is zero or one.

For \(0\le d\le m\), let \(c_d\) be the conditional probability of \(C\) after also fixing all predecessors except the last \(d\). Write \(u_d=\mathbb E c_d^2/c\) at this suffix. Then \(u_0=1,\ u_m=c\), and \(u_d\) decreases weakly by Jensen. In fact
\[
       \Pr(i\in S,\ g_i\ge d)=\mathbb E_{\rm suffix} c u_d .
\]
Integrating the last \(d\) predecessors out of the derivative deletes exactly their incident Fourier masks. Parseval on the other coordinates proves the formula. Thus the sums over \(i\) of the averaged \(c\)'s and of the averaged \(c u_m\)'s are \(I\) and \(V\), respectively. The second counts just the first selected bit. Ignore zero \(c\)'s in all these identities.

For \(d\ge1\) set \(b_j=2^{-d}\binom dj,\ T_j=\sum_{l>j}b_l\), and
\[
 M_d=\max_j b_j,\qquad
 A_d=\max_{0\le j<d}\frac{b_j(b_j-2^{-d})}{T_j},
 \qquad U_d(x)=\min(M_d,2^{-d}+A_d x).
\]
We have \(u_d\le U_d(x)\). Indeed in each \(d\)-bit slice the pivotal points form an antichain, and **every strict superset of one lies in \(B\)** by the swap proof of §3.1. On a uniformly random chain let \(\lambda_j\) be the probability of hitting a pivotal point at size \(j\). Then \(\sum\lambda_j\le1,\ c_d=\sum\lambda_j b_j\), and the conditional mass \(b_d'\) of \(B\) is at least \(\sum\lambda_j T_j\), by counting all later points on that chain. Thus
\[
 c_d^2\le M_d c_d,\qquad
 c_d^2\le\sum_j\lambda_j b_j^2
             \le 2^{-d}c_d+A_d b_d' .
\]
The \(j=d\) term needs no denominator. Average and divide by \(c\), proving the claim.

Use the decreasing gap probabilities
\[
 q_0=1/2,\quad q_1=1/6,\quad q_2=1/12,\qquad
 q_{2j-1}=q_{2j}=\frac{m_j}{6(j+1)}\quad(j\ge2),\qquad
 m_j=4^{-j}\binom{2j}{j}.
\]
Indeed \(m_{j+1}/m_j=(2j+1)/(2j+2)\), so the paired tail sums to \((2/3)m_2=1/4\). Here \(m_j\to0\) by the central mass bound in §11. Write \(l_d=\log(q_{d-1}/q_d)\) for \(d\ge1\). Summing by parts in (R9), the required local inequality becomes
\[
        E(x)+\beta u_m+1+\sum_{d=1}^m l_d u_d\le3+\log3. \tag{R10}
\]
Indeed after multiplying by \(c\) and averaging, the 1 and the sum give the gap cost. Adding \(\log(1+e/12)\) to the right side yields exactly (R8).

Here is the complete finite certificate for (R10). The function \(E\) decreases from 2 and is convex, since \(E'(x)=2\log[x(x+1)/(x+1/2)^2]\) is negative and increasing. For \(m=0\) use \(u_0=1\). At \(m=1\) use \(u_1\le1/2,\ l_1=\beta\). Set \(N=1024\). For \(2\le m\le N\) use \(U_d(x)\) at \(d=1,2\) and odd \(d\ge3\), replacing \(u_m\) at even \(m>2\) by \(u_{m-1}\), since \(l_m=0\) there. For \(m>N\) retain the sum through \(N\) and bound the whole remainder including \(\beta u_m\) by \(3L M_N\). Indeed for odd \(d>N\),
\[
 M_d l_d=M_d\log(1+3/d)
       \le 3L(M_{d-1}-M_d),
\]
and \(M_d=M_{d-1}\) at even \(d\). Use \(\beta<3L\) at the end. Every resulting function of \(x\) is convex between consecutive breakpoints and decreasing after the last. It suffices to check 0 and the \((M_d-2^{-d})/A_d\) for the indicated \(d\)'s with \(A_d>0\). The 513 rational arguments all give a strict upper bound below \(3+\log3\) for these cases, by outward arithmetic in §12. This proves (R10) for every dimension.

### 3.6. From ordinary gaps to the fair corrected bound

On fair inputs a single regular sign satisfies
\[
                       \mathcal H^+(f)\le (15/2)\Delta(f). \tag{R11}
\]
Restrictions preserve regularity. Use (R11) and the two-term bound immediately below in the regular row of §7.2. At \(x=1\) this gives \(15/2+11/10+3/20=35/4\). The general transfer (F1) alone gives \(77/8\).

Set \(q=3/10\). Drop the empty term from (R9), subtracting \((1-V)\log(1/(1-V))\) from \(h(V)\). As in §3.5,
\(V\log(1/V)\le4p\log(1/p)-2V\). Combine this with (R10) before bounding the length entropy. For \(u=V/I\),
\[
 \mathcal H^+/I\le 3+\log3+h(u)-(2+\log3)u .
\]
If all \(\rho_i\le qV\), sum \(c^2\le M_{i-1} c\) over the suffixes and \(i\), with \(M_0=1\). Since \(\mathbb E c=\rho_i\) and \(M_j\) is nonincreasing by the binomial recurrence,
\[
 V\le M_6 I+qV\sum_{j=0}^5(M_j-M_6),\qquad u\le 50/103 .
\]
Use \(h(u)\le1\). Dividing by \(1-u\) gives \(2+\log3+2/(1-u)<15/2\), as certified in §12.

Otherwise choose \(i\) with \(\rho=\rho_i>qV\), and use induction on the two restrictions as in (E). Constants and \(J_i=0\) need no estimate. On fair signs the mean of the squared ratio in (E') is at most \((V-\rho)/[\rho(1-\rho)]\) by Parseval and unateness. This is at most \(1/a,\ a=\max(q,\rho)\), using \(V\le1\) if \(\rho\ge q\), and \(V<\rho/q\) otherwise. By the concavity in (E') the loss coefficient in nats is at most
\[
  s(a)+b_0(1/\sqrt a)
       =s(a)+3+\int_0^1 2(1-z)\ln(1/a-z^2)\,dz
       \le s(a)+3+\ln(1/a-1/6).
\]
The integral averages the two Taylor remainders. The bound is decreasing in \(a\), since \(s(a)-\ln a\) equals \(2\operatorname{artanh}(z)/z\) for \(z=(1-a)/(1+a)\), increasing in \(z\) by its power series, and \(\ln(1-a/6)\) decreases. At \(q\) it is below \((15/2)\ln2\). The identity for the deficit in (E) completes the induction.

## 4. Independent weighted-column proof and exact composition

An independent proof yields \(21+4\log m\) for the ordinary one-chain-per-test case, still with arbitrary product biases. It audits and sharpens the original interpolation argument. Here take logs in nats in the analytic estimates.

### 4.1. Maximal inequality

In any fixed order let \(Z_i\) indicate the rare sign, choosing either at a tie. Put \(l_i=1-2p_i,\ s_j=\sum_{i\le j}l_i(Z_i-3p_i)\), \(s_0=0\), \(T=\max_j s_j\). For any real \(g\) put \(N=\mathbb E g^2,\ D=D(g)\). Then
\[
                       \mathbb E g^2 T\le6N+\tfrac{17}2D. \tag{C1}
\]
Use \(\psi(s)=e^{\min(s,0)/4}\), \(W_0(s)=\int_{-\infty}^s\psi(t)\,dt\). For every real \(s\) and \(u\ge0\), \(\psi(s+u)\le e^{u/4}\psi(s)\), \(\psi(s-u)\ge e^{-u/4}\psi(s)\). These follow since \(s\mapsto\min(s,0)\) is increasing and 1-Lipschitz, including crossings of zero. Moving up by \(l_i Z_i\) costs at most \(A\psi_i l_i Z_i\), \(A=4(e^{1/4}-1)\), \(\psi_i=\psi(s_{i-1})\), by the exponential chord on \([0,1]\). Moving back by \(3l_i p_i\) saves at least \(4(1-e^{-3l_i p_i/4})\psi_i\ge B l_i p_i\psi_i\), \(B=32(1-e^{-3/32})\), by monotonicity and the chord on \(0\le l_i p_i\le1/8\). Both movements vanish at \(p_i=1/2\). Telescope to a maximizing prefix, using \(W_0(T)-W_0(0)=T\), and separately to the end using \(W_0\ge0,\ W_0(0)=4\). For \(P_*=\mathbb E g^2\sum\psi_i l_i Z_i,\ Q_*=\mathbb E g^2\sum\psi_i l_i p_i\), this gives
\[
           \mathbb E g^2 T\le A P_*,\qquad B Q_*\le4N+A P_*.
\]
At fixed other bits, \(g_1=\mathbb E_i g+(1-p_i)(g_1-g_0)\), subscripts referring to \(Z_i\). For \(y=3/2\), square with multipliers \(y,y/(y-1)\) by Young's inequality, multiply by \(p_i\) and use \((1-p_i)^2\le1-p_i\). The multiplier \(l_i\psi_i\in[0,1]\) depends only on earlier bits. Hence \(P_*\le y Q_*+yD/(y-1)\). Now \(B>Ay\) and \(A(4yN+ByD/(y-1))/(B-Ay)\le6N+(17/2)D\), proving (C1). The same calculation works for drift \(\beta l_i p_i\) and slope \(c\), where \(c>0,\ \beta>0\), provided \(B>Ay\) for the chosen \(y>1\) in the final rearrangement, with \(A=(e^c-1)/c,\ B=8(1-e^{-c\beta/8})/c\) and initial value \(1/c\). Without that condition the two telescoping inequalities alone do not imply a dimension-free estimate.

### 4.2. Columns and interpolation

On the derivative cube excluding \(i\), order remaining bits by increasing \(r_j\) from §3.2, keeping those original ranks. Put
\[
 V_0=\begin{cases}10&m=1,\\ (25/2)m^2&m\ge2,\end{cases}
 \quad\gamma=54m^2,\quad b_0=1/1024.
\]
For \(0<y<1\), set \(b'_\varnothing=b_0\) and for \(d=|B|\ge1\) set
\[
  t_j=(1+r_j/[10(d+1)])^{-2},\qquad
  b'_B=(1-b_0)y(1-y)^{d-1}
            (\gamma e^{2V_0/\gamma})^{-d}\prod_{j\in B}t_j.
\]
With \(c_j=2t_j|Z_j-p_j|=t_j\sqrt{v_j}|\phi_j|\), summation by parts gives \(\sum t_j l_j(Z_j-3p_j)\le T\), since successive drops to zero are nonnegative and total at most 1. Because \(|Z_j-p_j|=l_j(Z_j-3p_j)+(4-6p_j)p_j\le l_j(Z_j-3p_j)+v_j\), (R4) gives
\[
               \sum c_j\le2T+2\sum v_j t_j
                   \le 2T+2m+2V_0(d+1).
\]
Use \(e_d(c)\le\gamma^d\prod_j(1+c_j/\gamma)\le\gamma^d\exp(\sum c_j/\gamma)\) from the generating polynomial, then sum the geometric weights. The empty weight also fits since the right side is at least one. Thus
\[
       \sum_B b'_B\sqrt{\nu_B}|\phi_B(x)|
            \le w_0(x)=\exp(2(T(x)+m+V_0)/\gamma). \tag{C2}
\]

Here is the analytic implication with no integrality assumption. Suppose the sum in (C2) is over a set of masks containing the support of \(u=Ug\), with arbitrary positive weights \(b'\) and \(w\). For \(N>0\) put \(M=\mathbb E|g|>0\). Then
\[
 (\ln2)\mathcal E(g)\le
  2\sum_B P_g(B)\ln(1/b'_B)+2\mathbb E g^2\ln w+2N\ln(M/N). \tag{C3}
\]
Indeed \(U\) is an isometry from weights \(\Pr(X=x)\) to weights \(\nu_B\) by Parseval. The triangle inequality and (C2) give \(\sum_B\nu_B b'_B|Uv(B)|\le\mathbb E w|v|\) on the indicated masks. Consider
\[
 (N/M)^z\sum_{u(B)\ne0}\nu_B u(B)
 (b'_B/|u(B)|)^z U(w^{-z}g)(B).
\]
Its modulus is at most \(N\) on the vertical lines of real part 0 and 1, respectively by isometry and Cauchy–Schwarz, and by the column inequality. The sum is finite and all exponential bases are strictly positive. Its modulus is bounded on the closed strip, regardless of which bases exceed one. Multiply by \(e^{\epsilon(z^2-1)}\) and apply the maximum principle on growing rectangles, then send \(\epsilon\downarrow0\). The multiplier has modulus at most one on the vertical sides and decays uniformly on the horizontal sides. For completeness, a nonconstant analytic function cannot have an interior modulus maximum, since its first nonconstant Taylor term can be directed along its value to increase the modulus, and a zero maximum forces the zero function. This proves the strip bound. At zero the expression equals \(N\). Its real derivative there is
\[
 N\ln(N/M)+\sum_B P_g(B)\ln(b'_B/|u(B)|)-\mathbb E[g^2\ln w]\le0 .
\]
In the last term the omitted masks have zero first factor in the isometric inner product. Rearrangement gives (C3). A zero norm means \(g=0\) everywhere on the reduced cube. For integer \(g\), \(M\le N\) by the pointwise inequality \(|t|\le t^2\) on integers.

### 4.3. Using the correct degree

Let \(g_i\) have orthonormal coefficients \(\widehat{d_i f}(B)/\sqrt{|B|+1}\) for **all** \(B\). Then \(v_iN_i=W_i+P_i,\ v_iD(g_i)=\delta_i\), with \(P_i=P(\{i\})\), and \(\mathbb E|g_i|\le\rho_i\). For the latter, average the conditional expectation of \(d_i f\) after refresh with retained fraction \(e^{-s^2}\), over \(s\ge0\) with density proportional to \(e^{-s^2}\). The multiplier is \(1/\sqrt{|B|+1}\) by a change of scale. Conditional averaging contracts the first absolute moment. Another inequality used later is \(\mathbb E|d_i f-a_i|\le2J_i/v_i\). Indeed for the integer derivative \(d\) and an independent copy \(d'\), \(\mathbb E|d-\mathbb E d|\le\mathbb E|d-d'|\le\mathbb E(d-d')^2=2\operatorname{Var}d\).

Use (E) with cutoff \(1/4096\) and target 21, checking the same endpoint inequalities as in §2.3. We may assume all \(\rho_i<1/4096\). Then \(P_i\le J_i/4095\) since \(u_i^2\le\rho_i^2\), so \(z=P_i/\delta_i\le2/4095<b_0\). Put \(w=W_i/\delta_i,\ x=w+z\). In (C3) the last term after multiplying by \(v_i/\delta_i\) is at most \(2x\ln(1+1/x)\). The geometric price is minimized at \(y=w\), with the limit from below at \(w=1\). Indeed the degree price is \(-2w\ln y-2(1-w)\ln(1-y)\). At \(w=1\) only degree one and possibly zero occur.

The identity for the full entropy is
\[
 (\ln2)\mathcal H^+(f)=\sum_i v_i(\ln2)\mathcal E(g_i)
                               -\sum_{S\ne\varnothing}P(S)\ln k.
\]
Apply (C1)–(C3), using \(\ln k\ge\ln2\) above level one. The rank sum after adding the bounds over \(i\) uses the same double counting as (R6), now with twice (R2). The remaining degree terms have coefficient \(2\ln\gamma+4V_0/\gamma\) on \(\delta_i\). Let \(A=17/2+V_0,\ B=6+m+V_0\). Bounding \(z\) above by \(b_0\) in the increasing terms, the resulting coefficient per \(\delta_i\) is at most
\[
 \begin{split}
 &2\ln\gamma+4[A+(w+b_0)B]/\gamma
       +2[(1+w)F_*(s)-wH_*(s)] \\
 &\quad +2[-w\ln w-(1-w)\ln(1-w)]-2w\ln(1-b_0)-2b_0\ln b_0\\
 &\quad +2(w+b_0)\ln(1+1/(w+b_0))-w\ln2 .
 \end{split}
\]
The scale-dependent part alone is minimized at \(2[A+(w+b_0)B]\), motivating the fixed scale above. For each fixed \(s\) this expression is concave in \(w\in[0,1]\). The binary entropy is concave and \(x\ln(1+1/x)\) has second derivative \(-1/[x(1+x)^2]\). Subtract \(4\ln m\) and use \(m=1\) or \(m=2\) as upper bounds within their cases since \(A/m^2,B/m^2\) do not increase there. Use the same rank intervals and tangent procedure as in §3.3. At \(z\) the tangent to the binary entropy in nats is \(-w\ln z-(1-w)\ln(1-z)\). For \(x\ln(1+1/x)\) with \(x=w+b_0\) use \((w+b_0)\ln(1+1/(z+b_0))+(z-w)/(1+z+b_0)\). Both endpoints are strictly below \(21\ln2\) on all 29 and 10 accepted intervals of the respective cases. This proves the independent bound.

### 4.4. Exact substitution with arbitrary child biases

For the composition identity see [O'Donnell and Tan, Conjecture 1 and Theorem 1](https://arxiv.org/abs/1304.1347) and [Shmalo, Proposition 7.1 and Corollary 7.2](https://arxiv.org/abs/2610.16069v1). Let \(F=g(f_1,\ldots,f_d)\) on disjoint blocks. Fix children of variance zero in the outer function. On \(g\) use the independent **actual output laws** of the remaining children and \(V_i=\operatorname{Var} f_i>0\). In the outer expansion replace each normalized factor by \((f_i-\mathbb E f_i)/\sqrt{V_i}\). It has no constant coefficient. Thus the supports \(S_i\) in the blocks uniquely determine \(A=\{i:S_i\ne\varnothing\}\), and
\[
 P_F(S)=P_g(A)\prod_{i\in A} P_{f_i}(S_i)/V_i .
\]
This also holds for empty masks and zero probabilities. For positive probability and nonempty \(S\) the log ratio splits into \(\log(\prod_{i\in A}V_i/P_g(A))+\sum_{i\in A}\log(\nu_{S_i}/P_{f_i}(S_i))\). Each child law conditional on a nonempty support sums to one. Averaging this identity and the sum of the sizes, with \(w_i=D_i(g)/V_i\ge0\), yields
\[
 \mathcal H^+(F)=\mathcal H^+(g)+\sum_i w_i\mathcal H^+(f_i),\quad
 D(F)=\sum_i w_iD(f_i),\quad
 \Delta(F)=\Delta(g)+\sum_i w_i\Delta(f_i).
\]
The last formula uses \(\operatorname{Var}F=\operatorname{Var}g\) and \(\sum w_iV_i=D(g)\). No logarithm is taken at a zero mass. If all children are constant these are zero identities. Restricting bits preserves unateness, surviving swap comparisons, chain partitions, the read bound and the stated program model. One may retain a constant test. Thus induction from literal leaves proves the formula assertions; the constant is the maximum of the applicable node constants.

## 5. Bounded overlap under arbitrary product measures

Let \(f=F(h_1,\ldots,h_N)\). Each \(h_l\) is a Boolean combination of at most \(m\) regular tests on a scope \(R_l\). Each coordinate belongs to at most \(r\) scopes. Take \(r,m\ge1\). We may use relevant scopes by fixing irrelevant arguments in the tests. Directions and orders may differ even within one scope.

**Theorem 3.** Sections 7.9 and 7.11 give stronger constants for unions, lists and XOR. The direct proof here also handles XOR, activation-dependent bounds and the moments in §6.3. For a union or intersection the following is a product FEI+ constant, independent of \(N\):
\[
                  88+24\log r+6\log m.
\]
For a product of signs (XOR, up to convention or negation) one may add \(8\log(r2^{r-1})\). For any outer \(F\) one may instead add
\[
 2\log\lambda,\qquad
 \lambda=\max\{1,W\textstyle\sum_l\Pr(h_l=1)/(rJ)\}.
\]
In this last assertion complementing individual tests and changing \(F\) allows choosing the rarer output. Take \(\lambda=1\) if \(J=0\). This allows, for example, arbitrary outer logic on a bounded expected number of active predicates. The disjoint composition identities propagate these bounds. They do not assert bounded constants for all circuits of bounded read.

The proof adapts the forest idea in [Shmalo, §5](https://arxiv.org/pdf/2610.16069v1#page=11). A rare gate on a highly biased product space need not have many coordinates in the Fourier set. We pay for it by **emitting an actual Fourier subset of a local function**, then generate the remaining coordinates by rank. Counting a rare coordinate twice would lose an unbounded factor. We arrange to emit it just once.

### 5.1. Local witnesses for pivotal points

Assume \(J>0\). Use local functions \(0\le e_l\le1\) on \(R_l\), with \(\pi_l=\mathbb E e_l\), and define
\[
 b_l(A)=\max_{T\subseteq A}|Ue_l(T)|,\quad A\subseteq R_l.
\]
For bit \(i\) in scope \(l\), write \(R_{li}^*\) for the smallest **predecessor variance sum** over the component orders of \(h_l\) (use the full scope in every order). Split \(d_i f=\sum_{l:i\in R_l}g_l\) into signed pieces with disjoint supports. These pieces and all derivative laws below are for this fixed \(i\). Use \(h=1\) for the general-outer and union cases and \(h=r2^{r-1}\) for the special XOR construction. We need two properties.

1. After refreshing the other bits of \(R_l\) with rate \(\eta\in(0,1]\), leaving everything else fixed, the conditional probability of landing on the support of \(g_l\) from any starting point is at most \(hm\sqrt{2/(\eta R_{li}^*)}\). A zero rank means no restriction.
2. With the bits outside \(R_l\) fixed arbitrarily and any \(U_0\subseteq R_l\setminus\{i\}\), the local Fourier masses of this slice satisfy
\[
     \sum_{B\supseteq U_0} P_{g_l}(B)
        \le \nu_{U_0}\,4h\,2^{|U_0|} b_l(U_0\cup\{i\}). \tag{O1}
\]

For arbitrary outer logic use \(e_l=1_{\{h_l=1\}}\), assigning each pivot of \(f\) to the first changing \(h_l\). Property 1 follows from the antichain estimate and a union over the \(m\) tests. For property 2 the left side divided by \(\nu_{U_0}\) is \(\mathbb E(d_{U_0}g_l)^2\). The square of a signed fair average is at most the fair average of the squares. On the support, the sum of \(e_l\) at the two values of \(i\) is one. Thus the bound needed is twice the mean of \(e_l\) after making \(U_0\cup\{i\}\) fair. For any \(D\subseteq R_l\), this mean with \(D\) fair is
\[
 \sum_{T\subseteq D} Ue_l(T)\prod_{j\in T}(-\mathbb EX_j)
 \le 2^{|D|}b_l(D),
\]
by expanding in the centered, unnormalized products. This proves (O1).

For a union we have \(\lambda=1\). Indeed, resampling \(R_l\) one coordinate at a time gives a path from false to true with probability at least \(p_0\pi_l\), \(p_0=\Pr(f=-1)\), by independence of the final \(h_l\) from the starting point. Each step has its product law, and the probability of a false-to-true change at \(j\) is \(D_j(f)/4\). Hence \(p_0\sum\pi_l\le rD(f)/4\). Since \(W D(f)=W(V-W+J)\le VJ\) and \(V=4p_0(1-p_0)\), the assertion follows, with constants immediate. Intersections follow by complementation.

**Cancellations for XOR.** Here take \(e_l(x_{R_l})\) to be the probability over independent fresh bits that \(f(x_{R_l},Y_{\bar R_l})\ne f(Y'_{R_l},Y_{\bar R_l})\). Resampling as above but counting both directions gives \(\sum\pi_l\le rD(f)/2\), whence \(W\sum\pi_l\le rJ\). Thus \(\lambda=1\) here too.

For this \(i\), let \(I\) be its incident labels, \(z_l\) the indicator that \(h_l\) changes, and \(z=\bigoplus_{l\in I}z_l\) the actual pivotal indicator. For an actual pivotal setting \(x\) on the derivative cube and any fresh setting \(y\), let \(x^A\) retain \(x\) on \((\bigcap_{l\in A}R_l)\setminus\{i\}\) and use \(y\) elsewhere, with \(x^\varnothing=x\). There is an \(l\in I\) and there are two possibly different subsets \(A,B\subseteq I\) containing \(l\) such that
\[
                      z(x^A)=1,\qquad z_l(x^B)=1. \tag{O2}
\]
To see this, let \(L\) be the union of all nonempty \(A\) with \(z(x^A)=1\). If the assertion fails, \(z_l(x^B)=0\) for every \(l\in L\) and every \(B\), because \(z_l(x^B)=z_l(x^{B\cup\{l\}})\). Now XOR \(z(x^B)\) over all \(B\subseteq I\setminus L\). Each term for \(l\notin L\) cancels in pairs toggling \(l\), and the others vanish. But the only nonzero summand is \(z(x^\varnothing)=1\). This contradiction proves (O2).

Average over \(y\). Some \(l\) has probability at least \(1/r\) of witnessing both events for some \(A,B\). Assign \(x\) to the first such \(l\). Its support indicator is bounded separately by
\[
 r\sum_{B\ni l}\mathbb E_y z_l(x^B),\qquad
 r\sum_{A\ni l}\mathbb E_y z(x^A).
\]
In the first expression, after refresh the bits in \(R_l\setminus\{i\}\) are independently refreshed or entirely fresh. The same antichain estimate applies, giving property 1 since at most \(2^{r-1}\) summands occur. In the second expression, for each fixed retained pattern, the expectation of \(z\) is at most the sum of the two conditional means of \(e_l\) with \(i\) fixed to the two signs. Indeed the two different values of \(f\) cannot both agree with the same resampled value. All bits outside \(R_l\) are fresh. Making \(U_0\) fair now makes only its intersection with the retained pattern fair inside these averages. The preceding fair-average calculation bounds each summed pair by \(4\cdot2^{|U_0|}b_l(U_0\cup\{i\})\), after integrating all retained coordinates. This proves (O1). The argument allows cancellation among changing gates.

### 5.2. Two costs with a common choice of label

For \(i\in S\cap R_l\) set \(\kappa_l=|S\cap R_l|\) and
\[
 F_l=\log^+\frac{R_{li}^*}{240\,r^2 m^2 h^2\kappa_l},
 \quad E_l=\log^+\frac{1}{h r^3\,40^{\kappa_l} b_l(S\cap R_l)},
 \quad G_i(S)=\min_{l:i\in R_l}\max(F_l/2,E_l/3).
\]
A zero \(b_l\) gives infinite cost. The statistics decrease weakly as \(S\) grows.

For one nonzero piece use its squared Fourier law normalized by its norm, adding \(i\) to its sample. Property 1 and the refresh estimate give
\[
       \Pr(F_l>2x)\le \sqrt{4e/240}\,2^{-x}/r,\quad x\ge0. \tag{O3}
\]
Indeed the event requires \(\kappa_l<K=R_{li}^*/(240r^2m^2h^2\,2^{2x})\), empty for \(K\le1\). Otherwise refresh just the local derivative coordinates at rate \(1/(2K)\). The multiplier is at least \(e^{-1/2}\), since \((K-1)\ln(1-1/(2K))\ge-(K-1)/(2K-1)\) by \(\ln t\le t-1\) at the reciprocal.

For the second cost, first fix all outside bits and write \(g\) for the slice, \(p_B=P_g(B)\). On nonzero masses take
\(t_B=[4h\,40^{|B|} b_l(B\cup\{i\})]^{-1/3}\), finite by (O1). Form \(Z\) by multiplying the orthonormal coefficients of \(g\) by \(t_B\), leaving zeros zero. Use the fourth-moment inequality (Q) of §2.1 with parameters \(4,12\). In its squared inner sum apply Cauchy–Schwarz, splitting off \(\sum_{B\supseteq U_0}p_B\), and then (O1). This gives
\[
 \begin{split}
 \mathbb E Z^4
 &\le \sum_B p_B t_B^4
     \sum_{U_0\subseteq B} 24^{|U_0|}16^{|B|-|U_0|}\,4h\, b_l(U_0\cup\{i\})\\
 &\le\sum_B p_B t_B = \mathbb E[gZ].
 \end{split}
\]
Since \(g\in\{0,\pm1\}\), Hölder now gives \(\sum p_B t_B\le\mathbb E g^2\), including the zero case. Averaging over the outside bits gives the marginal law of the local Fourier set by Parseval on those outside bits. The event \(E_l>3x\) requires \(t_B>10^{1/3}r2^x\). Thus
\(\Pr(E_l>3x)\le10^{-1/3}2^{-x}/r\).

For each global Fourier coefficient of the derivative use Cauchy–Schwarz with weights \(\mathbb E g_l^2/\rho_i\). Its normalized square is at most the sum over nonzero pieces of their normalized squares. Since \(G_i>x\) forces one of the two bad events for **each** available label, summing the last two estimates gives probability at most \((17/25)2^{-x}\) under the normalized derivative law. Conditioning on a nonempty derivative set can only lower this bound since the empty one maximizes the cost. Integration gives
\[
             \sum_{|S|\ge2}P(S)\sum_{i\in S}G_i(S)\le (17/25)(\log e)J . \tag{O4}
\]

### 5.3. A reference with controlled inclusion probabilities

For each label independently draw a root tag with an attached subset \(U_l\subseteq R_l\), assigning probability \(P_{e_l}(U_l)/(r\lambda+\pi_l)\) to each tagged outcome, even the empty one. The remaining probability means no tag and empty \(U_l\). It is at least \(r\lambda/(r\lambda+\pi_l)\) since \(0\le e_l\le1\). Independently draw \(B_l\subseteq R_l\) with probabilities for nonempty \(B\), \(s=|B|\),
\[
 \Pr(B_l=B)=
 \frac{\nu_B}{(4096 r^2m^3 h^2)^s}
 \prod_{i\in B}\min\{1,(240 r^2 m^2 h^2 s/R_{li}^*)^2\}. \tag{O5}
\]
A zero rank gives factor one. Put the remaining mass on the empty set.

For a fixed \(s\) the sum of the factors in the product, each multiplied by \(v_i\), is at most \(481r^2m^3h^2 s\). In each of the \(m\) orders a decreasing left-endpoint sum exceeds its integral by at most one since each width \(v_i\le1\). The integral of \(\min(1,(a/x)^2)\) is \(2a\). Sum over the orders to cover their maximum. Write \(A=481 r^2m^3 h^2\) and \(D_*=4096 r^2m^3 h^2\). For any specified \(u\)-set \(T\), the mass of size \(s\ge\max(1,u)\) containing it is at most
\[
 \nu_T\,D_*^{-s}(As)^{s-u}/(s-u)!
 \le \nu_T (e/D_*)^u(e A/D_*)^{s-u},
\]
using \(s^j/j!\le e^s\). Since \(3eA<D_*\), the empty mass is at least \(1/2\), and the chance to contain any nonempty \(T\) is at most \(\nu_T\). For tagged subsets this inclusion bound follows directly from \(\sum_{U_l\supseteq T}P_{e_l}(U_l)=\nu_T\mathbb E(d_T e_l)^2\le\nu_T\).

Start at the tagged labels. Each reached label emits \(U_l\cup B_l\) once. For each emitted \(i\), independently mark each incident label with probability \(1/(r+1)\), reaching all marked labels. Use fresh marks for each emitting label and coordinate. Stop when no unprocessed label is reached and output the union of emissions. This is a finite process. Denote the output law by \(Q\). For any \(T\),
\[
                     \sum_{S\supseteq T}Q(S)\le (2r)^{|T|}\nu_T . \tag{O6}
\]
Indeed, even ignoring reachability, assign each required coordinate to one of at most \(2r\) pre-drawn subsets. Multiply the inclusion bounds for the disjoint groups of required coordinates by independence, and sum over all assignments.

Here is a particular run producing a prescribed higher-level set \(S\) of positive spectral mass. Assign each \(i\) to a minimizing label in \(G_i(S)\), breaking ties deterministically. Let \(A_l\) be the assigned sets and use only labels with \(A_l\ne\varnothing\). Draw a directed edge from \(l\) to every other used label containing an element of \(A_l\). Take one root per source strongly connected component. Contracting mutually reachable vertices gives an acyclic directed graph, so all used labels are reachable from these roots. For distinct roots \(a,b\), the sets \(S\cap R_a\) and \(S\cap R_b\) are disjoint. Otherwise the owner of a common coordinate would reach both roots, hence belong to both source components.

Tag exactly these roots. At each root choose \(U_l\subseteq S\cap R_l\) attaining \(b_l(S\cap R_l)\). Let \(B_l\) consist of its assigned coordinates left after deleting **all** the chosen \(U\)'s, for every used label. The emissions now partition \(S\). Reachability persists since an edge formerly using a deleted coordinate is available directly from the root that now emits it. In this new graph choose a forest from the same roots, for instance by shortest distances. For each nonroot mark exactly one parent-to-child incidence along this forest, and no other marks at used labels. This realizes \(S\), even if some reached labels are now empty. Unused labels require only absence of a tag.

Write \(\Lambda=\sum_l\log(1+\pi_l/(r\lambda))\), \(k=|S|\). The negative log of the specified tag probability is at most
\(\Lambda+\sum_{\rm roots}[\log(r\lambda)+2\log(1/b_l)-\log\nu_{U_l}]\).
The marks cost at most \(k\log e+\#\{\text{nonroots}\}\log r\), because each coordinate supplies at most \(r\) trials. For each root choose a distinct originally assigned bit \(i\). Its rarity cost obeys
\[
       2\log(1/b_l)\le 2\log h+6\log r+2\kappa_l\log40+6G_i(S).
\]
The root \(\kappa_l\)'s sum to at most \(k\). Empty \(B_l\)'s cost at most one bit each. For nonempty \(B_l\) the rank cost in (O5) is at most \(4\sum_{i\in B_l}G_i(S)+2|B_l|\log(\kappa_l/|B_l|)\). With \(b=\sum|B_l|\le k\), log concavity bounds the sum of the latter size terms without the 2 by \(b\log(rk/b)\le k(\log r+(\log e)/e)\), since \(\sum\kappa_l\le rk\). Zero \(b\) costs zero.

Thus all factors of \(\nu\) cancel exactly once, giving
\[
 \log\frac{\nu_S}{Q(S)}
 \le\Lambda+k\left(13+\log e+2(\log e)/e+2\log40
     +11\log r+3\log m+4\log h+\log\lambda\right)+10\sum_{i\in S}G_i(S).
 \tag{O7}
\]
In particular \(Q(S)>0\). Apply the derivative entropy inequality with \(q_i(B)=Q(B\cup\{i\})/v_i\). By (O6) its fourth-moment factor is at most \(2r(16+24r)^{|B|}\). Using \(W\Lambda\le(\log e)J\), (O4), \(W\le\Delta\) and \(J\le2\Delta\), the constant term is at most
\[
 \tfrac{87}{20}\log e+1+\log40+
 2\big[13+2\log e+2(\log e)/e+2\log40+\tfrac{34}5\log e\big]<88 .
\]
The remaining terms are \(24\log r+6\log m+8\log h+2\log\lambda\), as claimed.

### 5.4. Ordered lists with overlapping tests

**First-success extension.** Under the same read-\(r\) assumption, suppose the output is any function of the ordered indices of the first \(d\ge1\) true predicates, or all true indices if fewer occur. A product FEI+ constant is
\[
             109+24\log r+6\log m+2\log(r+d-1). \tag{L1}
\]
This covers arbitrary-length threshold decision lists with bounded overlap, including overlap **along** the execution path. It also covers counting up to a fixed cutoff. No bound on \(\sum\pi_l\) is needed.

Use the general-outer pivotal pieces of §5.1, with \(\pi_l=\Pr(h_l=1)\), \(h=1\) in the cost definitions. Let \(P_l=\sum_{j<l}\pi_j\), \(A_0=32r(r+d-1)\) and \(K_l=P_l/A_0\). Whenever \(g_l\ne0\), fewer than \(d\) preceding predicates are true at either setting of \(i\). Indeed all earlier results agree and otherwise already determine the output.

We need a spectral estimate for this survival condition. Regard the derivative piece as a function on the full cube constant in bit \(i\), with normalized Fourier sample \(B\). For any set \(D\) of preceding labels, put \(U=\bigcup_{j\in D}R_j\). By projection onto the coordinates outside \(U\) and Cauchy–Schwarz on the support in \(U\),
\[
 \Pr(B\cap U=\varnothing)\le
 \Pr\big(\textstyle\sum_{j\in D} 1_{\{h_j=1\}}<d\big)
 \le 2^{(d-1)/r}\exp\left(-\sum_{j\in D}\pi_j/(2r)\right).
\]
For the last bound apply Markov to \(2^{-\sum 1_{\{h_j=1\}}/r}\). For nonnegative \(a_j\) on the scopes, \(\mathbb E\prod a_j\le\prod(\mathbb E a_j^r)^{1/r}\). This follows by successively integrating a single input, applying Hölder with exponent \(r\) to its at most \(r\) factors, padding with ones. The factors become their conditional \(r\)-norms and the iteration gives the claim. Use \(1-\pi_j/2\le e^{-\pi_j/2}\).

Now choose \(D\) by including each earlier label independently with probability \(1/2\). Given \(B\), the left side averaged over \(D\) is at least \(2^{-r|B|}\) since at most \(r|B|\) scopes hit \(B\). The right side averages to at most \(2^{(d-1)/r}\exp(-P_l/(6r))\), since \(1-e^{-1/(2r)}\ge1/(2r+1)\ge1/(3r)\). For \(K_l>1\), Markov therefore gives
\[
 \Pr(|B|+1<K_l)\le 2^{r(K_l-1)+(d-1)/r}\exp(-P_l/(6r))
 \le 2^{-6(r+d-1)K_l}.
\]
The last step uses \((16/3)L>7\). The event is empty for \(K_l\le1\).

Add \(K_l\,1_{\{k<K_l\}}\) as a third entry in the maximum defining \(G_i\). Its tail at \(x\ge0\) under piece \(l\) is at most \(2^{-6r\max(1,x)}\le2^{-x}/(32r)\). The modified \(G_i\) still decreases with inclusion, and its derivative tail, including after conditioning off the empty set, is at most \((18/25)2^{-x}\) by §5.2.

Modify the reference by drawing a positive integer \(t\) with probabilities \(2^{-t}\), retaining exactly the labels with \(K_l\le t\), and replacing \(r\lambda\) in the tag law by \(A_0\). The inclusion bound (O6) persists under this mixture. For each witness use \(t=\max(1,\lceil\max_{\rm used} K_l\rceil)\). Each used label has an owner, so \(t\le1+k+\sum_{i\in S}G_i\). The retained prefix has total probability sum at most \(A_0 t+1\), and its log normalizer is at most \(L(t+1/A_0)\). For \(k\ge2\) the resulting replacement for (O7) is
\[
 \log\frac{\nu_S}{Q(S)}
 \le k C_{\rm list}+(11+L)\sum_{i\in S}G_i(S),\qquad
 C_{\rm list}=13+L+2L/e+2\log40+5+\tfrac32+
   (\tfrac32+\tfrac1{64})L+11\log r+3\log m+\log(r+d-1).
 \tag{L2}
\]
In fact the additional tag cost per root is \(\log(A_0/r)\), and \(1+k\le3k/2,\ 1/A_0\le k/64\). Applying (D) as before gives constant at most
\(\tfrac{87}{20} L+1+\log40+2\log r+2[C_{\rm list}+(11+L)(18/25)L]\), which implies (L1).

### 5.5. Nested lists and read-\(r\) formulas with actual repetitions

**Nested-list theorem.** Take a tree of depth \(d\ge1\) whose internal gates each return any function of the ordered first \(s\ge1\) successes among their children. The success sign of each child can be chosen independently. The leaves here are predicates, each a Boolean combination of at most \(m\) regular tests. An input may occur in up to \(r\) leaf scopes, with **no** disjointness between subtrees. Then a product FEI+ constant is
\[
 43+10\log r+6\log m+2\log(d+1)
           +d[53+18\log r+2\log(r+s-1)] . \tag{N1}
\]
In particular this proves a constant for all fixed-depth read-\(r\) AND/OR formulas of unbounded fan-in, with arbitrary literal signs. The depth here counts the list layers, and single-child identity gates can pad shorter paths. Repeated inputs are counted globally, including across nested predicates.

Write \(R_v\) for the union of leaf scopes below \(v\), and \(\kappa_v=|S\cap R_v|\) at a spectral set \(S\). At each depth an input lies in at most \(r\) scopes. For every edge \(u\to v\), write \(e_v\) for the success indicator of that child, \(\pi_v=\mathbb E e_v,\ P_v^*=\sum_{v'\text{ preceding }v}\pi_{v'}\) among its siblings. Set
\[
 A_*=32r^2(r+s-1),\quad K_v=P_v^*/A_*,\quad
 L_{uv}=K_v\,1_{\{\kappa_u<rK_v\}} .
\]
Use the rarity cost \(E_v\) of §5.2 with \(h=1,\ b_v(D)=\max_{T\subseteq D}|Ue_v(T)|\). Use \(F_l\) from that section with \(h=1\) only for the bottom predicates \(l\), at the current bit \(i\). Define a new price
\[
  G_i(S)=\min_{l:i\in R_l}
       \left[2F_l+\sum_{u\to v\text{ on path to }l}
                 (2E_v+(1+L)L_{uv})\right].
\]
This is decreasing in \(S\) among sets containing \(i\).

At each pivot of \(f\) for \(i\), follow the first changing child at every step down to a leaf. This partitions \(d_i f\) into at most \(r\) disjoint signed pieces \(g_l\). On a piece every traversed child changes, and fewer than \(s\) earlier siblings succeed at both values of \(i\). Thus (O1) and the rarity tail in §5.2 apply to **every** traversed child. They use only the change of its sign, with the other restrictions on a piece arbitrary. The rank tail (O3) uses the leaf predicate. The proof of §5.4 applies with cutoff \(rK_v\) and size \(\kappa_u\). Indeed one can fix the exterior of \(R_u\) and then average the resulting local Fourier masses by Parseval. The sibling scopes still have read at most \(r\). Therefore under the normalized squared Fourier law of a nonzero piece, adjoining \(i\) to its sample,
\[
 \mathbb E F_l\le 2\sqrt{4e/240}\,L/r,\qquad
 \mathbb E E_v\le 3\cdot10^{-1/3}L/r,\qquad
 \mathbb E L_{uv}\le L/(32r^2).
\]
The last variable is \(1/r\) times the one in §5.4. Use the disjoint-piece Cauchy–Schwarz bound of §5.2 and then the path of that piece in the minimum. Removing the empty derivative mask can only reduce the average. Since \(4\sqrt{4e/240}<1\) and \(6\cdot10^{-1/3}+(1+L)/32<3\),
\[
                 \sum_{k\ge2}P(S)\sum_{i\in S}G_i(S)
                        \le (1+3d)LJ . \tag{N2}
\]
In particular the minimizing paths have finite cost at positive masses.

Construct a distribution \(Q\) as follows. Begin with the root reached. Each reached node is processed once. At an internal node \(u\), draw a positive integer \(t_u\) with probabilities \(2^{-t_u}\). Retain the children with \(K_v\le t_u\). For each retained child independently give tag and subset \(U_v\) probability \(P_{e_v}(U_v)/(A_*+\pi_v)\), including a possible tag with empty subset. Otherwise leave it untagged. A tag emits \(U_v\) and reaches the child. At a reached leaf emit a subset \(B_l\) with law (O5) at \(h=1\). Whenever a bit is first emitted, independently mark each nonroot node whose scope contains it with probability \(1/(r+1)\), reaching any marked node and its ancestors. Continue to exhaustion and take the union of emissions. All potential prefix draws, tag draws, leaf emissions and marks can be sampled independently beforehand, ignoring tag draws on unretained children. Dropping retention and reach requirements shows as in (O6) that
\[
                   Q_{\supseteq T}\le ((d+1)r)^{|T|}\nu_T . \tag{N3}
\]

Here it is important to pay for shared rare bits only once. At a prescribed positive higher mask \(S\), assign each bit a minimizing path. Let \(A_v\) be the bits assigned through \(v\), and call nodes with \(A_v\ne\varnothing\) used. Choose
\[
 t_u=\max(1,\lceil\max_{v\ {\rm used\ child}} K_v\rceil)
\]
at used internal nodes. Then
\[
 \sum_u t_u\le 2dk+\sum_{i\in S}\sum_{u\to v\ {\rm assigned\ to}\ i}L_{uv}.
\]
Indeed each maximum is at most \(\kappa_u/r\) plus the sum of the exceptional prices over its assigned bits. There are at most \(dk\) used internal nodes, and \(\sum_u\kappa_u\le drk\) over internal nodes.

Plan the tags and emissions using a permutation of the \(k\) bits. At each bit visit its assigned path from the root, acting only on first visits. If a nonroot node \(v\) has already been hit in its scope by a planned emission, arrange a mark to \(v\) from one such earlier bit and skip its tag. Otherwise tag \(v\) with a subset attaining \(b_v(S\cap R_v)\) and record that emission immediately. On first visiting a leaf, also emit all of \(A_l\) still unrecorded as \(B_l\). Thus the emissions are disjoint, and every bit is recorded by its turn at the latest. Require no other marks or tags at processed nodes. These instructions are consistent with the random process regardless of processing order. By induction on the planning order every first visit has either an already reachable parent producing its tag or a mark from an already guaranteed emission. Therefore every used node is reached. All marks and tags lead only to used nodes, which are closed under taking ancestors. The output is exactly \(S\).

For a uniform random planning order, a tag at \(v\) requires that the earliest bit of \(S\cap R_v\) belong to \(A_v\), since every earlier bit has been emitted. Its probability is at most \(|A_v|/\kappa_v\). Thus some permutation satisfies
\[
                         \sum_{\rm tagged}\kappa_v\le dk. \tag{N4}
\]
Use that permutation merely to exhibit an event. No probability of the permutation enters \(Q\).

For clarity the cost accounting in bits is as follows.

* Prefixes and the normalizers of all retained tags cost at most \((1+L)\sum t_u+Ldk/32\) as in §5.4, since \(\sum_{\rm retained}\pi_v\le A_*t_u+1\).
* Apart from the subset variance factors, tags cost at most \(dk[\log A_*+6\log r+2\log40]+2\sum_{\rm tagged}E_v\), by (N4). Choose one assigned bit per such node for its \(E_v\). The marks cost at most \(dk(L+\log r)\) by the odds \(1/r\), at most \(drk\) trials and at most \(dk\) successes.
* Leaf draws have the same accounting as in (O7). Apart from the variance factors they cost at most \(k(13+4\log r+3\log m+2L/e)+2\sum_{i\in S} F_{l(i)}\), where \(l(i)\) is the assigned leaf. Here \(\sum_l\kappa_l\le rk\), and empty leaf draws cost at most one bit each.

The disjoint variance factors multiply to \(\nu_S\). Combining the estimates gives \(\log(\nu_S/Q(S))\le k B+\sum_i G_i(S)\), the sum over \(i\in S\), where
\[
 B=13+4\log r+3\log m+2L/e
       +d[2(1+L)+L/32+5+9\log r+\log(r+s-1)+2\log40+L].
\]
Use \(q_i(B')=Q(B'\cup\{i\})/v_i\) in (D). By (N3) the diagonal factor costs at most \(\log28+2\log((d+1)r)\) per deficit since \(16+12x\le28x\) for \(x\ge1\). Now (N2) and \(J\le2\Delta\) give the constant
\((87/20)L+\log28+2\log((d+1)r)+2[B+(1+3d)L]\), bounded by (N1).

## 6. Adaptive decision trees

At each internal node \(v\) query a sign \(T_v\) of inputs in a scope \(R_v\). Its answer chooses the subtree. Require disjoint test scopes **on each root-to-leaf path**, and at most \(r\ge1\) test nodes containing any one coordinate **in the entire tree**. Scopes in different branches may overlap. Single-bit repetitions on one path may first be eliminated using the known answers.

**Adaptive-tree theorem.** Suppose each test and all its restrictions satisfy product FEI+ with constant \(C\ge0\). Then a constant for the tree is
\[
                        C+10+4\log(8+\log r). \tag{T1}
\]
For bit queries take \(C=0\). For linear-threshold queries take \(C=35/4\). Tests can also be arbitrary-depth formulas from Theorem 1 or any of the restriction-stable classes in this report. For comparison, for ordinary entropy of bit-query trees on fair inputs [Wan, Wright and Wu](https://arxiv.org/abs/1312.3003) give \(9r\), and [Shalev, Theorem 9](https://arxiv.org/pdf/1806.03646#page=6) gives \(O(\sqrt r)\). The dependence in (T1) is doubly logarithmic. No bound on depth or arity is used.

### 6.1. Expansion and interpolation for tests

We give details common to trees and the acyclic programs in §§8–9. A program may merge different histories at a node. Assume the disjoint-scope condition along every path. At a node write \(f_+,f_-\) for the functions below its two answers, and put
\[
 \pi_v=\Pr(\mathrm{reach}\ v),\quad V_v=\operatorname{Var}T_v,\quad
 d_v=\mathbb E[(f_+-f_-)/2],\quad \sigma_v=\mathbb E[(f_+-f_-)^2/4].
\]
The entire suffix from the node ignores every bit used on any prefix reaching it. Thus the original product law holds on these inputs conditional on any reaching history. With \(a_v=\mathbb E f_v\) for the function starting at \(v\), \(d_v=(a_+-a_-)/2\) and \(|d_v|\le\sigma_v\le1\). Whenever a test covers \(i\), its reach event is independent of \(i\), and these events are disjoint over its occurrences. On that event \(d_i f=(d_i T_v)(f_+-f_-)/2\) with independent factors. Off the events it vanishes. Conditioning gives
\[
 \sum_{v:i\in R_v}\pi_v\sigma_v D_i(T_v)=D_i(f),\qquad
 \sum_{v:i\in R_v}\pi_v\sigma_v J_i(T_v)\le J_i(f).
 \tag{T2}
\]
The second statement uses total variance and \(\operatorname{Var}(XY)\ge\operatorname{Var}(X)\mathbb E Y^2\) for independent variables. Since the conditional means along a run form a martingale with increments \(d_v(\mathrm{answer}-\mathbb E T_v)\), orthogonality of increments gives \(\sum_v\pi_v V_v d_v^2=V\). In particular
\[
 \sum_v\pi_v\sigma_v\Delta(T_v)
 =D-\sum_v\pi_v\sigma_v V_v\le\Delta .
\]

Take \(1<p<2,\ \beta=1/p-1/2\). Keep each test mean unchanged. Multiply its nonzero nonempty coefficients, or any specified subfamily of them, by \((P_{T_v}(B)/\nu_B)^{\beta z}\). Call the new test \(T_v^z\). Write \(f^z\) for evaluation by the multilinear rule
\[
 f_v^z=(f_+^z+f_-^z)/2+T_v^z(f_+^z-f_-^z)/2 .
\]
Equivalently sum the leaf labels times the products of the transformed answer factors \((1\pm T_v^z)/2\) on their paths. Means are unchanged by disjointness. Telescoping the original means from the root to the terminal label on each path gives
\[
 f^z=a_{\rm root}+\sum_v d_v R_v^z(T_v^z-\mathbb E T_v), \tag{T3}
\]
where \(R_v^z\) here denotes the sum of transformed prefix products reaching \(v\). Future answer factors sum out to 1. In a tree the prefix is unique.

Let \(A_S(z)=U f^z(S)\), and let \(H_v\) be the portion of the corrected test entropy in **nats** on the coefficients being modified. At \(\Re z=0\) the total squared norm is one. Indeed, condition on future inputs. The two answer factors are orthogonal with their original squared norms since the test has unchanged mean and norm one. The conditional squared norm therefore averages the two child squared norms with their original probabilities. Induct from terminal labels. Differentiating the squared norm along real \(z\) at zero gives
\[
 \sum_S \nu_S Uf(S)A'_S(0)=-\beta\sum_v \pi_v\sigma_v H_v .
\]
The local derivative from the test is \(-2\beta\sigma_v H_v\) since the mean stays fixed and the test multiplies the half-difference. The two child derivatives average with the usual probabilities. Summing and dividing by two proves the formula.

If on \(\Re z=1\) we have
\(\sum_{S\ne\varnothing}\nu_S\lambda^{k-1}|A_S(z)|^p\le M\) with \(\lambda>0,\ M>0\), then for \(V>0\)
\[
 \mathcal H^+(f)\le
   \sum_v\pi_v\sigma_v H_v L
   +\frac{2}{2-p}\big[\Delta\log(1/\lambda)+V\log(M/V)\big]. \tag{T4}
\]
Indeed use the analytic sum
\[
 (V/M)^{z/p}\!
  \sum_{S\ne\varnothing,\,P(S)>0}
   \nu_S Uf(S)|Uf(S)|^{-2\beta z}\lambda^{(k-1)z/p} A_S(z).
\]
Its value at zero is \(V\). The two boundary moduli are at most \(V\) by Cauchy–Schwarz and Hölder respectively, since \((1-2\beta)p/(p-1)=2\). Apply §4.2 and differentiate on the real axis at zero. The derivative is nonpositive. Its four terms are \(V\ln(V/M)/p,\ \beta(\ln2)\mathcal H^+(f),\ \Delta\ln\lambda/p\), and the previous derivative identity. This proves (T4).

### 6.2. The tree estimate and choice of exponent

Modify every nonempty coefficient. Write \(p=1+\epsilon,\ 0<\epsilon<1\). On \(\Re z=1\) we have
\(\nu_B|UT_v^z(B)|^p=P_{T_v}(B)\) for \(B\ne\varnothing\).
Use \(t=\epsilon 2^{p-3}<1,\ \lambda=\epsilon/4\). First treat the summands in (T3) **separately**. A fixed terminal summand \(v\) selects a nonempty mask in its own scope and one possibly empty mask at each ancestor. These masks are uniquely determined by the global mask because the scopes are disjoint. With weight \(t^{k-1}\nu_S\), the absolute \(p\)-powers summed over the terminal mask give at most \(|d_v|^p V_v\) times the prefix factors, since \(t^{|B|-1}\le1\). At an ancestor with prescribed answer probability \(q\), summing over its mask gives
\[
   \omega(q)=q^p+2^{-p}\!\sum_{B\ne\varnothing}t^{|B|}P_T(B)
      \le q-\epsilon\operatorname{Var}(T)/8 .
\]
Indeed \(1-q^\epsilon\ge\epsilon(1-q)\) and \(2^{-p}t=\epsilon/8\).

Let \(h_v\) be the probability from \(v\) of the rarer **root output**. Denote the two child probabilities by \(h_\pm\). Then \(|d_v|=|h_+-h_-|\) and
\[
 h_v-\sum_{\xi=\pm}\omega(q_\xi)h_\xi
 \ge \epsilon V_v(h_++h_-)/8\ge\epsilon V_v|d_v|^p/8 .
\]
Multiply by the product of \(\omega\)'s on the prefix and telescope. The terminal probabilities are nonnegative and \(h_{\rm root}\le V/2\). This bounds the entire separate sum by \(4V/\epsilon\).

At a common nonempty mask \(S\) there are at most \(rk\) possible terminal summands, since each terminal meets \(S\) and has a unique path. Hölder costs \((rk)^{p-1}\) when they are added. Since \(k\le2^{k-1}\) and \(\lambda 2^{p-1}=t\), (T4) holds with \(M=4r^\epsilon V/\epsilon\). In particular **before** any restrictions
\[
 \mathcal H^+(f)\le C\Delta+
 \frac{2}{1-\epsilon}\left[\Delta\log(4/\epsilon)+
                           V\log(4r^\epsilon/\epsilon)\right].
\]

Put \(x=8+\log r,\ \epsilon=2/x\). Use induction by (E) whenever some \(\rho_i\ge1/(2x^2)\). The bracket there in bits is at most \(5L+2\log(2x)<10+4\log x\), since \(\sqrt{A(\rho_i)}\le(3/2)x\). Restrictions preserve the hypotheses. Otherwise the singleton mass is at most \(D/(2x^2)\). As \(W\le\Delta\), we have \(V\le(1+2/(2x^2-1))\Delta\le(1+2/x^2)\Delta\). The preceding bound with \(V\) replaced first by \(\Delta\) adds
\[
 \left[4\log x+8+\frac{8\log x-16}{x-2}\right]\Delta.
\]
The fraction is at most \(3/2\) by the tangent of \(8\log x\) at 8, whose slope is \(L<3/2\). The extra \(2\Delta/x^2\) costs at most \(4(3+\log x)\Delta/[x(x-2)]\le\Delta/2\), since \((3+\log x)/x\) decreases there. This proves (T1), including zero deficit by §1.

### 6.3. An exponential tail for gates, overlapping lists and formulas

This is a further strengthening, independent of the tree proof. For positive masses put \(\ell_g(S)=\log(\nu_S/P_g(S))\). Define
\[
 \mathcal M_\lambda(g)=
 \sum_{S\ne\varnothing}|S|P_g(S)\left(2^{\lambda\ell_g(S)/|S|}-1\right).
\]
For gates from Theorem 1 and §3.4 we have \(\mathcal M_{1/16}\le14(qm^2)^{1/16}\Delta\). The list gates and formulas have the versions below. Such a bound controls the upper tail of the corrected log cost per selected input under size-weighted sampling.

For any sign \(f\), its singleton part in \(\mathcal M_\lambda\) costs at most \(2\lambda J\) for \(0<\lambda\le1/2\), since \(u^{2-2\lambda}\le(1-2\lambda)u^2+2\lambda u\le(1-2\lambda)u^2+2\lambda\rho\).

Let \(Y\) be \(f\) projected onto levels at least two. Then \(\mathbb E Y^2=W\), \(\mathbb E|Y|\le2J\). For the latter, compare with an independent copy by Jensen, and resample one coordinate at a time. The expected absolute difference at \(i\) is \(v_i\mathbb E|d_i f-a_i|\le2J_i\) as in §4.3. If a reference \(Q\) on higher levels has inclusion bounds \(a^{|U|}\nu_U\), including \(U=\varnothing\), put \(G=16+12a\). Multiply \(\widehat Y(S)\) by \((Q(S)/(G^k P(S)))^{1/4}\) on positive masses to get a polynomial of fourth moment at most \(W\) by (Q) and its diagonal bound. Its inner product with \(Y\) is at most \((2J)^{1/2}W^{1/2}\le J\) by Hölder and \(\|Y\|_{4/3}\le\|Y\|_1^{1/2}\|Y\|_2^{1/2}\). Using \(x^{1/k}\le1+x/k\) gives
\[
              \sum_{k\ge2}kP(S)(Q(S)/P(S))^{1/(4k)}\le2G^{1/4}J. \tag{T5}
\]
For smaller nonnegative exponents in place of \(1/4\) this bound persists by concavity.

For one gate in Theorem 1 use
\(Q(S)=\nu_S(64qm^2)^{-k}\prod_{i\in S}(1+r_i/((5/2)k))^{-2}\) on higher levels. By (R4), the volume before taking the elementary symmetric sum is at most \(5qm^2 k\). The sum estimate used for (O5) gives the inclusion bounds with \(a=1\). Under the derivative law at \(i\) conditioned off the empty set, \(F_i=\log(1+r_i/((5/2)k))\) has tail at most \(3\cdot2^{-x/2}\). For \(x\ge1\) use the rate \(1/(2K')\) in (R1), with \(K'=r_i/[(5/2)(2^x-1)]\). The event is empty for \(K'\le1\); otherwise (A) gives \(\sqrt{4eK'/r_i}\le3\cdot2^{-x/2}\). Smaller \(x\) is immediate. Consequently \(\mathbb E2^{F_i/4}\le4\) by integrating the tail. Convexity, averaging over \(i\in S\), gives
\[
      \sum_{k\ge2} kP(S)(\nu_S/Q(S))^{1/(8k)}
         \le 4(64qm^2)^{1/8}J .
\]
Combining with (T5) by Cauchy–Schwarz and adding singleton costs proves \(\mathcal M_{1/16}\le14(qm^2)^{1/16}\Delta\).

Likewise for (L2), \(\mathbb E2^{(11+L)G_i/32}\le2\) by the stated tail. Thus the analogous sum with exponent \(1/(32k)\) is at most \(2\cdot 2^{C_{\rm list}/32}J\). Use (O6) in (T5) with \(G\le40r\). Cauchy–Schwarz gives \(\mathcal M_{1/64}\le10\cdot2^{(C_{\rm list}+8\log r)/64}\Delta\) including singletons. This includes unions and intersections by complementing tests.

Finally, if every gate of a disjoint formula satisfies \(\mathcal M_\lambda\le K\Delta\), \(0<\lambda\le1/4\), the whole formula satisfies \(\mathcal M_{\lambda/4}\le K\Delta\). Use the exact spectral sampling in §4.4. Conditional on a nonempty root sample, each reached node draws a nonempty local mask with conditional probabilities \(P_g(A)/V_g\) and activates its indicated children. Denote by \(p_v\) the unconditional probability of reaching node \(v\), so \(p_{\rm root}=V_f\) and \(\sum_v(p_v/V_v)\Delta_v=\Delta(f)\) by §4.4. Literal leaves carry no charge. The total log is the sum of the local logs. With \(k\) selected leaves, the sum of the local sizes at branching nodes (at least two children) is at most \(2(k-1)\) since their excess sizes sum to \(k-1\). Maximal consecutive chains of one-child nodes number at most \(1+2(k-1)\). Allocate one slot per local child at branching nodes, one per such chain, and pad to \(4k\) with zeros. Spread each branching log equally over its slots and give each chain its summed log. Convexity bounds the global moment by one quarter of the expected sum of \(2^{\lambda x}-1\) over slots with charges \(x\).

For chains expand a product minus one by summing each factor minus one times its preceding product. The tilted reach probability \(p'_v\) weights the current chain by this preceding product only, resetting on branching. From node \(v\) to child \(i\) it propagates as
\[
 p'_i=(V_i/V_v)[p'_v |a_i|^{2-2\lambda}+p_v(\rho_i-a_i^2)],
 \qquad p_i=(V_i/V_v)p_v\rho_i .
\]
Here \(a_i,\rho_i\) belong to the parent gate under the child laws. The singleton inequality above proves \(p'_v\le p_v/(1-2\lambda)\) by induction from the root. Together with the ordinary branching charges this bounds the slot expectation by \(K\Delta(f)/(1-2\lambda)\), proving the claim. The check applies even to formulas consisting only of one-child chains.

## 7. Transfer from fair restrictions to arbitrary products

**Fair-restriction theorem.** Suppose every restriction of a sign \(f\), including itself, has FEI+ constant \(C\) on the fair cube of its free inputs. Then for every product law
\[
  \boxed{\mathcal H^+(f)\le[\max(C,15/2)+17/8]\Delta(f).} \tag{F1}
\]
For a single regular sign we obtain the stronger **\(35/4\)** by using both fair estimates of §3.6. For comparison, already the two-input AND requires at least \(2+4L\) on products, the sharp AND/OR constant of [Shmalo, Lemma 7.5](https://arxiv.org/abs/2610.16069v1). Indeed let the two positive probabilities be \(p,q\). Its singletons have masses \(v_1 q^2,v_2 p^2\), and its only higher mass is \(\Delta=v_1v_2/4\). Thus its ratio is
\[
 2+2\left(\frac{p\log(1/p)}{1-p}+\frac{q\log(1/q)}{1-q}\right)
              \longrightarrow 2+4L\qquad (p,q\uparrow1).
\]
This is a product FEI+ lower bound. It gives no new fair FEI record.

If each fair restriction has ordinary FEI constant \(C_0\), we may take
\(C=\max\{59/5,(256/127)C_0\}\).
In fact on a fair restriction with all \(\rho_i<1/128\) we have \(D\le128J/127\le256\Delta/127\) by \(u_i^2\le\rho_i/128\). For all other restrictions use (E) and induction. Thus existence of a constant for ordinary FEI and existence of one for product FEI+ are equivalent even **within any restriction-closed class**. The implication back is §1. The [Keller–Mossel–Schlank biased reduction](https://arxiv.org/abs/1105.2651) concerns a different biased inequality. Here both the variance subtraction and the use of restrictions of the given function matter.

### 7.1. Moving all the biases together
The fair two-point inequality used here is the logarithmic Sobolev inequality of [Gross](https://doi.org/10.2307/2373688).
Use nats, \(F=(\ln2)\mathcal H^+\). Write \(R=\sum_iP_i,\ P_i=P(\{i\})\), so \(R+W=V\). For nonempty \(S\) of size at least two, \(i\in S\), write \(w=P(S),\ p=P(S\setminus i)\). Define
\[
 T=\sum_iP_i\ln(v_i/P_i)+\sum_{S,i}
       \left[w\ln\frac{v_i(w+p)}w+p\ln\frac{w+p}p\right].
\]
For every \(A>0\),
\[
 \begin{split}
 T&\le F+\kappa(A)R+d(A)W,\\
 \kappa(A)&=(1+A)\ln(1+1/A)-1,\qquad d(A)=1+\ln A+\kappa(A).
 \end{split} \tag{F2}
\]
To see this give the empty mask mass \(A\) and retain all other masses. For the normalized law, joint entropy dominates the sum of membership-bit entropies each conditioned on every other bit. The chain rule conditions on fewer bits, and entropy is concave. Multiply back by the total mass and add \(\sum P(S)\ln\nu_S\) on both sides. With \(g(x)=x\ln x\), the left side becomes \(F+g(A+V)-g(A)\), the right \(T+\sum_i[g(A+P_i)-g(A)]\). The extra term on the left is at most \(V[g(A+1)-g(A)]=V d(A)\) by convexity, while the extra terms on the right sum to at least \(R g'(A)\). This proves (F2), including zero masses by continuity.

Orient the inputs so their means \(m\) are nonnegative. At remaining time \(t\in(0,\ln2]\) allow \(m\le e^t-1\). As the remaining time decreases by \(ds\), change the mean at speed \(-\beta\), with
\[
 \beta=2m\ \text{in the interior},\qquad
 \beta=1+m\ \text{at }m=e^t-1 .
\]
Thus a bit first follows \(m(s)=m(0)e^{-2s}\), then stays on the moving boundary once it reaches it. The difference of the boundary and the bit decreases until contact since \(2m<e^t\) for admissible nondeterministic means. A fair bit stays fair. All bits are fair by time zero.

Along this motion allow also a one-bit restriction at rates \(\lambda_\xi\) for \(\xi=\pm1\), defined separately for each input by
\[
 v=1-m^2,\quad Z_\xi=(\xi-m)/\sqrt v,\qquad
 \omega_+=(1-m+\beta)/2,\quad\omega_-=1-\omega_+,\qquad
 \lambda_\xi=\omega_\xi/Z_\xi^2 .
\]
Thus \(\sum\lambda_\xi(\xi-m)=\beta,\ \sum\lambda_\xi(\xi-m)^2=v,\ \sum\lambda_\xi=1+2m\beta/v\). These identities follow by substitution. For any functional write \(\mathcal L\) for its first-order **loss**, the negative derivative along the motion plus the sum of its current value minus each restricted value times that restriction's rate. Rates are finite, and fixed inputs have already been removed. We claim
\[
 \mathcal L D=D,\qquad\mathcal L V=R,\qquad\mathcal L\Delta=J,\qquad
 \mathcal L F\le T+B(t)J,\qquad B(t)=2+\tfrac29(2e^{-t}-1). \tag{F3}
\]

Here is the calculation for one bit \(i\), with \(v=v_i\). For \(M\) omitting \(i\) let \(x,y\) be the orthonormal coefficients on \(M,M\cup\{i\}\). The restricted coefficient is \(x+Z_\xi y\). Along the motion of this bit, \(y/\sqrt v\) is fixed, \(x'=-\beta y/\sqrt v,\ v'=2m\beta\), since \(x\) is the slice mean and \(y/\sqrt v\) the half-difference. Thus the loss of \(y^2\) is exactly \(y^2\) and that of \(x^2\) is \(-y^2\), using the three rate identities. This proves the first three formulas on summing pairs and bits.

At \(M=\varnothing\) the singleton contributes exactly \(y^2\ln(v/y^2)\). Otherwise the factors \(\ln\nu_M\) cancel. When \(y\ne0\) the loss divided by \(y^2\) is
\[
      \ln v+3+\mathbb E\ln|x/y+sZ_\xi|^2
\]
where \(\xi\) has weights \(\omega_\xi\) and \(s\) independently has density \(2(1-s)\) on \([0,1]\). Indeed the first coefficient contributes the sum with weights \(\lambda_\xi\) of \(G(x+Z_\xi y)-G(x)-Z_\xi yG'(x)\) with \(G\) from (E). Use the integral remainder, then add \(y^2\ln(v/y^2)\). A zero \(y\) gives zero loss. The corresponding terms of \(T\), divided by \(y^2\), are \(\ln v+D_0(u)\) with \(u=|x/y|\) and
\[
 D_0(u)=(1+u^2)\ln(1+u^2)-u^2\ln u^2
       =1+\int_0^1\ln(u^2+s)\,ds .
\]
In the interior the weights give \(Z_\xi\) mean zero and variance one, so log concavity bounds the extra loss by \(3+\ln(u^2+1/6)-D_0(u)\le2\). Indeed \(\exp\int_0^1\ln(z+s)ds\) is \(1/e\) at zero and has derivative at least 1 for \(z>0\), by Jensen on \(1/(z+s)\).

At the boundary \(\omega_+=1,\ Z_+=\sqrt{2e^{-t}-1}\). Put \(b=Z_+/3\). Jensen bounds the extra loss by \(3+2\ln(u+b)-D_0(u)\le2+2b^2\). For the last inequality, put \(y=1/u\) and show
\[
       2\ln(1+by)-(1+y^{-2})\ln(1+y^2)+1-2b^2\le0
                  \qquad(0\le b\le1/3).
\]
At \(y=0\) or \(b=0\) this follows by limits or \(\ln(1+x)\ge x/(1+x)\). As \(y\to\infty\) the limsup uniformly in \(b\) is at most \(1-2\ln3<0\). A positive maximum must be stationary in \(y>0\), giving \(1+by=y^2/\ln(1+y^2)\). Then \(y^2<2by(1+by)\) since \(2(e^a-1-a)>a^2\) at \(a=\ln(1+y^2)>0\). Thus the derivative in \(b\) is negative, impossible even at \(b=1/3\). This proves (F3).

We will also use \(\operatorname{Ent}(g^2)\le2D(g)\) on fair signs, with \(\operatorname{Ent}(h)=\mathbb E[h\ln(h/\mathbb E h)]\), zero for \(h=0\). For values \(x\pm y\) take absolute values, which only decrease the variance. Scale and swap to take \(x=1,\ 0\le y\le1\), excluding the zero case. Subtract the entropy from \(2y^2\). The difference and its derivative vanish at zero and its second derivative is
\[
                   2\ln\frac{1+y^2}{1-y^2}+\frac{4y^2}{1+y^2}\ge0 .
\]
Pass to the endpoint by continuity. On a product divide \(g^2\) by its mean to make a density. The relative entropy chain rule factors it into successive conditional likelihood ratios. In the resulting sum, conditioning each bit on all the others instead of only preceding bits can only increase conditional relative entropy by convexity of \(x\ln x\). Multiplying back gives the sum of the averaged one-coordinate entropies as an upper bound. Zero slices cost zero. Apply the one-bit bound and sum.


### 7.2. Two comparison bounds

Use \(x=t/\ln2\). All derivatives denoted by primes in this section are with respect to \(t\), **not** to \(x\). We prove \(F\le k(t)\Delta\) in each of the following rows. The first assumes fair constant \(15/2\), the second assumes a regular sign.
\[
\begin{array}{c|c|c|c}
 & k(t)/\ln2 & u(x) & A(x)\\ \hline
 \text{general}&15/2+17x/8+x(1-x)(3/20-x/25)
             &46/25+5x/2&5\\
 \text{regular}&15/2+11x/10+(3/20)(1-(1-x)^5)
             &46/25+2x-x^2+x^3/2&1/(2+6x)
\end{array}
\]
For \(C>15/2\) add \((C-15/2)\ln2\) to \(k\) in the first row. This only relaxes the inequalities used below. In the regular case first prove \(F\le a(t)\Delta+b(t)V\) where
\[
 a=\ln(480/11)+(\ln2)(2x+(2x-x^2)/9),\quad
 b=\ln(40/9)+(\ln2)(4x/5-9x^2/40),\quad A_s=2/5+(x+x^2)/2 .
\]
This holds at \(t=0\) by the fair bound in §3.6 with \(h(V/D)\) replaced by its tangent at \(9/20\). In fact the tangent at \(v\) gives coefficients \(\ln(24/(1-v))\) and \(\ln(2/v)\) on \(\Delta,V\), respectively.

Here are all scalar conditions for the comparison. In either row use \(\gamma=1/(u^2-1)\) and \(P_0=B+\kappa(A)\gamma\). Use \(w_0=0\) in the general row and \(w_0=((k-a)/b-\gamma)/(1+\gamma)\) in the regular row.
\[
 \begin{split}
 a'&\ge B,\qquad
 b'\ge\kappa(A_s)+[B+1+\ln A_s+b-a]_+,\\
 k&\ge s(1/y^2)+b_{e^t-1}(y)\qquad(1\le y\le u),\\
 0&\le w_0\le1,\qquad
 k'\ge P_0+\max\{w_0(P_0+d(A)-k),\,P_0+d(A)-k\}.
 \end{split} \tag{F4}
\]
Here \(b_{e^t-1}\) is the function of (E'), and \(s\) is the singleton bound of §1. The first line is needed only for regular signs.

For either comparison let \(Y\) denote the left side minus the proposed right side. Proceed by induction on the number of free inputs. The claim holds for constants. Any positive \(Y\) would persist along the deterministic motion in §7.1 if \(\mathcal L Y\le Y\) whenever \(Y>0\). Indeed all restricted \(Y\)'s are nonpositive by induction, so the negative derivative along the motion is at most \(\mathcal L Y\) there. Hence the motion derivative of \(e^s Y\) at elapsed time \(s\) is nonnegative until a first zero. The quantities are continuous and piecewise continuously differentiable, including at vanishing coefficients by \(G'(0)=0\). This contradicts the fair bound at the end of the motion.

For the comparison with \(a,b\), (F2)–(F3), \(V=R+W,\ J=\Delta+W\) give
\[
  \mathcal L Y-Y\le
  (B-a')\Delta+(\kappa(A_s)-b')V+
                 [B+1+\ln A_s+b-a]W\le0
\]
by \(W\le V\) and (F4). The signs of the derivative terms use the decrease of remaining time.

For \(Y=F-k\Delta>0\), necessarily \(\Delta>0\). Any bit with \(\rho_i\ge1/u^2\) would give \(Y\le0\) by (E'), (F4) and the restriction hypothesis at this same \(t\). Hence \(R\le\gamma J\), because \(P_i=v_i u_i^2\le D_i/u^2\). In the regular case \(Y>0\) also implies \(V/\Delta>(k-a)/b\), so \(w=W/\Delta\ge w_0\) since \(V\le\gamma\Delta+(1+\gamma)W\). In either case
\[
   \mathcal L Y-Y\le
   \Delta [P_0-k'+(P_0+d(A)-k)w]\le0
\]
by (F2)–(F4) and \(w\le1\). This proves both comparisons, starting with the fair hypotheses at \(t=0\). Taking \(x=1\) proves (F1) and the single-gate assertion of Theorem 1.

**Finite certificate for (F4).** The bound on \(a'\) follows from \(2^{1-x}\le2-x\) by convexity. For the other conditions split the unit \(x\)-interval dyadically. On an interval use endpoints for increasing \(a,b,k,u,A_s\), decreasing \(b',k',A,B,\gamma\), increasing \(d\) and decreasing \(\kappa\), with constant cases allowed. These directions follow by differentiation. Use interval operations on the displayed expressions, taking both endpoints of products if a sign is uncertain. Enclose \(2^x\) by integer roots or the convergent exponential bounds of §12. In the pivotal condition use the smallest \(k\), the largest mode \(e^t-1\) and largest \(u\). Bisect \([1,u]\) as needed, bounding \(s(1/y^2)\) at the left endpoint and \(b_{e^t-1}(y)\) at the right by (E'). If a test is inconclusive, subdivide the \(x\)-interval and repeat. The exact accepted interval counts are in §12. All these checks use the smaller general endpoint \(C=15/2\).

### 7.3. A conditional block theorem directly on product spaces

**Block theorem.** Partition the inputs into \(q\) blocks. Fixing the exterior of **any one** block in any way must give a function with FEI+ constant \(C\ge41/4\) on its actual remaining product law. No common order, weights or signs are required across slices. Arrange the blocks as leaves of any binary tree and write \(d_i\) for the depth of the block of \(i\). Then
\[
  \mathcal H^+(f)\le C\Delta+
             (\log 28+1/2)\sum_i\delta_i d_i . \tag{F5}
\]
On a fair cube the depth coefficient can be replaced by \(2L\) and the minimum allowed \(C\) by \(2+4L\). One may always use \(d_i\le\lceil\log q\rceil\).

First we record the interpolation estimate that avoids any dependence on the smallest bias. Suppose \(Q\) on masks, including the empty one, has
\(\sum_{B\supseteq T}Q(B)\le\nu_T\) for all \(T\). For every real \(g\) and \(0<\theta\le1/3\),
\[
 \sum_B P_g(B)^{1-\theta}
             \left(\frac{Q(B)}{28^{|B|}}\right)^\theta
       \le \mathbb E |g|^{2-2\theta}. \tag{B1}
\]
Indeed the synthesis map \(Z=\sum z_B\phi_B\) satisfies \(\mathbb E|Z|^4\le\sum_B28^{|B|}|z_B|^4/Q(B)\) on the support of \(Q\) by (Q) and its diagonal bound with \(b=4,\ K=12\). Complex coefficients are pairs of real coordinates. For the interpolation put \(p=2-2\theta,\ p'=p/(p-1),\ R_B=Q(B)/28^{|B|}\). Normalize \(\mathbb E |g|^p=1\). For any coefficients \(c_B\) on that support with \(\sum|c_B|^{p'}=1\) consider the analytic pairing of
\[
 \operatorname{sign}(g)|g|^{p(1/2+z/4)}
 \quad\text{with}\quad
 \sum_B \operatorname{sign}(c_B)|c_B|^{p'(1/2-z/4)} R_B^{z/4}\phi_B ,
\]
using real \(c_B\) and omitting zeros. On \(\Re z=0\) the two \(L^2\) norms are one. On \(\Re z=1\) the \(L^{4/3}\) and \(L^4\) norms are at most one by the displayed fourth moment. The strip argument in §4.2 applies. At \(z=4/p-2\in[0,1]\) this bounds the pairing with \(\widehat g(B)R_B^{\theta/p}\) by one. Taking \(c_B\) proportional to its signed \((p-1)\)-st power gives (B1). A zero norm or empty support is immediate. Differentiating at zero for \(Q\) positive on the spectrum and normalizing \(g\) in \(L^2\) gives
\[
 \operatorname{Ent}(g^2)
 \le \sum_B P_g(B)\ln\frac{P_g(B)}
              {Q(B)\mathbb E g^2}+(\ln28)D(g), \tag{B2}
\]
where \(\operatorname{Ent}(h)=\mathbb E[h\ln(h/\mathbb E h)]\), zero for \(h=0\). Both sides of (B1) agree at zero. The derivative of the right side is \(-\mathbb E |g|^2\ln |g|^2\), giving the stated sign.

For a split into two blocks \(X,Y\), write \(A,B\) for the parts of the Fourier mask, \(w_{AB}=P(A\cup B)\), \(p_A=\Pr(A), q_B=\Pr(B)\), and \(k=|A|+|B|\). A mixed mask has both parts nonempty. Put \(z=\Pr(\mathrm{mixed}),\ a=\Pr(A\ne\varnothing),\ b=\Pr(B\ne\varnothing)\). We need \(ab\le4z\). Write \(h=(1+f)/2,\ r_x=\mathbb E_Y h(x,Y),\ V_x=r_x(1-r_x)\). For independent rows \(x,x'\), write \(D_{xx'}=\Pr_Y(h(x,Y)\ne h(x',Y))\). Parseval or conditional variance gives
\[
 a/4=\tfrac12\mathbb E D_{xx'},\quad b/4=\mathbb E V_x,\quad
 z/4=\tfrac12\mathbb E[D_{xx'}-(r_x-r_{x'})^2].
\]
The last formula subtracts the variance of the row means from the first one. Now \(|r_x-r_{x'}|\le D_{xx'}\) and \(1-|r_x-r_{x'}|\ge V_x+V_{x'}\), by ordering the two means and bounding each variance by the nearer relevant endpoint distance. Thus \(z/4\ge\mathbb E D_{xx'}V_x\). For each \(x\), \(\mathbb E_{x'}D_{xx'}\ge\tfrac12\mathbb E_{u,v}D_{uv}=a/4\) by the triangle inequality through \(x\), proving the claim.

The difference between the nonempty joint entropy in nats and the sum of the two nonempty marginal entropies is at most
\[
      2z+\sum_{\rm mixed}w_{AB}\ln(p_A q_B/w_{AB}).
\]
The variance factors cancel. For \(A\ne\varnothing,B=\varnothing\) the contribution is \(w_{A0}\ln(p_A/w_{A0})\le p_A-w_{A0}\), summing to at most \(z\), and similarly on the other side. The nonempty marginal entropy on \(X\) exceeds the average slice entropy by \(\sum_{A\ne\varnothing}\operatorname{Ent}(c_A^2)\), where \(c_A(Y)\) is the slice's orthonormal coefficient at \(A\). Indeed \(\mathbb E c_A^2=p_A,\ P_{c_A}(B)=w_{AB}\). The same holds for \(Y\).

For every nonempty \(A\) of positive probability take a probability vector \(\pi_A\) on subsets of \(Y\) maximizing
\[
 \sum_B \frac{w_{AB}}{p_A}\ln L_A(B),
 \qquad L_A(B)=\sum_{T\subseteq B}\pi_A(T)/\nu_T .
\]
A maximum exists by compactness, with \(\ln0=-\infty\) on positive masses. All mass at \(\varnothing\) is a finite competitor. The directional derivative towards point mass at \(T\) is nonpositive, so, writing \(Q_A(B)=w_{AB}/(p_A L_A(B))\) on positive entries and zero otherwise, one has
\[
  \sum_{B\supseteq T} Q_A(B)\le\nu_T,\qquad
  p_A\pi_A(T)\le\sum_{B\supseteq T}w_{AB}. \tag{B3}
\]
For the second inequality, the first is equality when \(\pi_A(T)>0\) since the derivatives have weighted mean zero. Multiply by \(\pi_A(T)/\nu_T\) and use its contribution to \(L_A(B)\). Also \(\pi_A(\varnothing)\ge w_{A0}/p_A\) by the first inequality at \(T=\varnothing\). Define the reflected objects \(\sigma_B(U), M_B(A)\) by exchanging sides. By (B2) the two marginal excesses together are at most
\[
 (\ln28)\sum_{\rm mixed} k w_{AB}
   +\sum_{\rm mixed} w_{AB}\ln(L_A(B) M_B(A)).
\]
The omitted logs on unmixed masks are nonpositive.

We show
\[
 \sum_{\rm mixed}\frac{p_A q_B L_A(B)M_B(A)}{2^{k/2}}\le4z . \tag{B4}
\]
Write \(L^+,M^+\) for the sums with the empty subset deleted. Bound the empty contributions by 1. Before division the constant term sums to at most \(ab\le4z\). Each one-sided term sums to at most \(z\). Indeed \(\sum_{B\supseteq T}q_B\le\nu_T\) by §1, and \(\sum_A p_A\sum_{T\ne0}\pi_A(T)\le z\) by (B3) and its empty-set consequence. Division saves a factor at least two on those three terms. For the two-sided term, at each fixed \(A\),
\[
 \sum_{B\ne0}q_B L_A^+(B) M_B^+(A)
 \le\sum_{T\ne0}\sum_{\varnothing\ne U\subseteq A}
       \frac{\pi_A(T)}{\nu_T\nu_U}
            \sum_{B\supseteq T,\,A'\supseteq U}w_{A'B}
 \le (2^{|A|}-1)\sum_{T\ne0}\pi_A(T).
\]
The first step uses the second inequality of (B3) on the other side. The last uses the joint mixed-difference bound. Thus dividing by \(2^{|A|}\) and summing with \(p_A\) costs at most \(z\), as does using \(2^{|B|}\) by symmetry. Cauchy–Schwarz gives the geometric-mean denominator of (B4).

Apply log concavity with weights \(w_{AB}/z\) to (B4), omitting the step at \(z=0\). In bits the excess above **both average slice entropies combined** is at most
\[
 (2L+2)z+(\log28+1/2)\sum_{\rm mixed}k w_{AB}.
 \tag{B5}
\]
On fair inputs a simpler estimate suffices. Use \(\operatorname{Ent}(c_A^2)\le2D(c_A)\) by the fair case of the two-point estimate in §7.1 on each side. Using \(ab\le4z\) in the joint log by Jensen proves (B5) with \(2L\) in place of \(\log28+1/2\).

The two slice deficits average in sum to \(\Delta-z\), since each marginal mask counts one less per occupied block. In (B5) separate \(k=1+(k-1)\). The coefficient of \(z\) is below \(41/4\) on products and equals \(2+4L\) on fair signs, so the terms in \(z\) telescope against the missing deficits at coefficient \(C\). At every further split the exterior average again gives the corresponding marginal spectral law by Parseval. In a node containing \(k'\ge2\) bits of a full mask of size \(k\), its remaining charge uses \(k'-1\le k'(1-1/k)\). Each bit appears at most \(d_i\) times. This proves (F5).

**Fractional covers.** When admissible blocks are closed under taking subsets, one can replace \(\lceil\log q\rceil\) in the uniform depth choice by \(\log q+1+L\) if there is just a distribution on admissible blocks covering each coordinate with probability at least \(1/q\). For \(q>1\), draw blocks independently and assign each coordinate to its first covering index. Its mean index is at most \(q\) by the geometric tail, and all are assigned almost surely. Give index \(j\) a binary prefix code of length \(\lceil-\log[q^{-1}(1-1/q)^{j-1}]\rceil\). The lengths are nondecreasing and their negative powers of two sum to at most one. Consecutive dyadic intervals of these lengths in measure, starting at zero, fit inside \([0,1)\) and their left endpoints are multiples of their lengths, giving the code by binary prefixes. Keep only the finitely many assigned leaves and suppress single-child nodes. Expected depth is at most \(1+\log q+(q-1)\log(q/(q-1))\le1+\log q+L\). Average (F5). For \(q=1\) a single block suffices.

**Application.** Let \(G_1,\ldots,G_m\) be sums of arbitrary real functions of input subsets. In the interaction graph join distinct bits occurring in a common summand in any score. If the graph is \(q\)-colorable, any Boolean combination of the \(m\) signs satisfies product FEI+ with constant
\[
                   \max(C_m,41/4)+(\log28+1/2)\lceil\log q\rceil . \tag{F6}
\]
On every color, fixing the exterior makes each score affine, so use Theorem 1 on each restricted color. Alternatively write \(C_m^{\rm fair}=C_m\) for \(m\ge2\) and \(C_1^{\rm fair}=15/2\). The fair block theorem on every restriction followed by (F1) also gives
\[
            \max(C_m^{\rm fair},2+4L)+2L\lceil\log q\rceil+17/8 .
\]
For \(m=1,\ q=2\) this is below \(12.79\). A fractional coloring gives the preceding depth variant in either estimate. This includes arbitrarily dense bipartite quadratic thresholds, and for interaction degree \(D\) one may take \(q=D+1\) by greedy coloring. A threshold of arbitrarily many overlapping predicates of at most \(b\) bits each, with at most \(r\) predicates per bit, has \(D\le r(b-1)\). Algebraic degree alone does not bound the chromatic number.

### 7.4. The exponential moment also passes through conditional blocks

For \(0<\lambda\le1/8\), if all the single-block slices satisfy \(\mathcal M_\lambda\le K\Delta\), the whole function satisfies this with
\[
                         K'=(K+21)\,2^{\lceil\log q\rceil}-21. \tag{B6}
\]
In particular (F6) has the exponential version with the one-gate moment from §6.3, even for arbitrarily dense interactions. This argument uses a pair of explicit reference measures and never conditions on an unlikely sign without paying for its variance.

At a two-block split use the preceding notation and set
\[
 \Gamma_B(A)=\sum_{U\subseteq A}
       \frac{\sum_{A'\supseteq U} w_{A'B}}{q_B\nu_U}
 \quad(q_B>0).
\]
It is at least one. For each nonempty row \(A\) and nonempty column \(B\) take respective reference weights on the opposite block
\[
 R_A(B)=\frac{q_B\Gamma_B(A)}{2^{|A|+1}},\qquad
 R'_B(A)=\frac{w_{AB}}{2q_B\Gamma_B(A)} .
\]
Set both empty-outcome weights to \(1/2\), put \(R_A(B)=0\) at \(q_B=0\) for nonempty \(B\), and omit zero-mass rows and columns. They satisfy the inclusion hypothesis of (B1). Indeed for any \(T\),
\(\sum_{B\supseteq T,\,q_B>0}q_B\Gamma_B(A)\le 2^{|A|}\nu_T\) by the joint mixed-difference bound as in (B4). In the second reference, for \(A\supseteq U\) retain only term \(U\) of \(\Gamma_B(A)\), giving inclusion mass at most \(\nu_U/2\) on nonempty outcomes, also when the numerator sum at \(U\) is zero.

Write \(Z_A(B)=\log(\nu_A R_A(B)/(28^{|B|}w_{AB}))\) at a positive mass with \(A\ne\varnothing\), and \(Z'_B(A)\) analogously. For \(k\ge2\),
\[
 \ell_f(A\cup B)\le k\log112+\sum_{\rm nonempty\ parts} Z .
\]
Indeed on mixed masks the two references multiply to \(w_{AB}/2^{|A|+2}\), and \(|A|+2\le2k\). For one occupied block the discrepancy is exactly one bit. Convexity now bounds \(k2^{\lambda\ell_f/k}\) by \(112^\lambda\) times the sum over occupied parts of \(|A|2^{\lambda Z_A/|A|}\) or its reflected term.

Sum under \(w\). For \(|A|\ge2\), (B1) at \(\theta=\lambda/|A|\) bounds this row's contribution inside the common factor by
\(|A|\nu_A^\theta\mathbb E|c_A|^{2-2\theta}\). These terms on both sides sum to at most the two averaged slice moments plus \(J\), since the size coefficients on these marginal levels sum to at most \(k\) on each higher mask. For \(A=\{i\}\) only \(B\ne\varnothing\) is needed. In (B1) use \(c_A-\sqrt{v_i}\,b_i\) with the nearest integer from §1, which changes only the missing constant coefficient. Write \(t(Y)=\mathbb E_X d_i f\). The resulting bound is \(v_i\mathbb E|t-b_i|^{2-2\lambda}\le4J_i\). For \(b_i=0\) use \(\mathbb E|t|\le\rho_i\) and \(\rho_i\le2(\rho_i-u_i^2)\). For \(b_i=\pm1\), use \(|t-b_i|\le2,\ \mathbb E|t-b_i|=1-u_i\le2(\rho_i-u_i^2)\).

The two averaged slice deficits sum to at most \(\Delta\). The original singleton moment is at most \(2\lambda J\) by §6.3. Thus joining two sides of constant \(K\) costs at most
\([112^\lambda(K+10)+4\lambda]\Delta\le(2K+21)\Delta\).
A balanced binary tree gives (B6).

### 7.5. Weighted thresholds of overlapping parities

**Read-two parity theorem.** Make arbitrarily many signs \(Y_v\) by multiplying input literals in arbitrary groups and allowing an overall sign per group. Suppose each input occurs in at most **two groups**. Take any Boolean combination of \(m\) weighted thresholds in the \(Y_v\). No group size, order, disjointness between groups, or independence of the \(Y_v\)'s is required. A product FEI+ constant is
\[
             (3+2/127)(\max(C_m^{\rm fair},2+4L)+2L)+17/8 . \tag{B7}
\]
For one weighted threshold this is below \(35\), and using ordinary entropy first gives **33.25**. The interaction graph of the expanded multilinear polynomial can have arbitrarily large cliques.

Here is the fair-input reduction. Absorb group signs into coefficients and cancel even multiplicities. Introduce a dummy group. Each bit in two groups is an edge between their vertices. A bit in just one gives an edge to the dummy. Ignore unused bits. Parallel edges are allowed. A fair bit negation contributes only a fixed sign, already absorbed. The vector of group products on each component, including the dummy if present, is uniform on the sign assignments of product one. Indeed each edge flip toggles its endpoints, and products of flips along paths toggle any desired pair in the component. Thus the image is exactly that group, with equal fiber sizes by multiplication. Distinct components are independent.

Choose a spanning tree per component, and list vertices in order of first visit on a depth-first traversal starting at a root and returning to it. Replace the component by a path through these vertices in that order, using independent fair signs on the new edges. This gives exactly the same group law. A product of vertex signs indexed by \(U\) pulls back to the character on the cut separating \(U\) from its complement. Two vertex sets give the same cut precisely when their difference is a union of components, on either graph. Thus the spectral probabilities, including the empty one, correspond bijectively on the nonzero spectrum. To see the coefficient claim directly, expand the outer function on all vertex signs and collect equal characters. The same sums occur on both graphs. Every crossing on the new path needs at least one original tree crossing between successive first visits. Those traversal segments are disjoint in time, and each tree edge is traversed twice. Hence the new size is at most twice the old one, simultaneously for every cut.

Alternately color the path edges. Fixing either color leaves every vertex product affine in the other, so the fair form of (F5) gives \(\max(C_m^{\rm fair},2+4L)+2L\) on the new system. For the original fair function use §2.3. All restrictions keep the group condition. After dealing by induction with any \(\rho_i\ge1/128\), the singleton mass is at most \(D/128\), so \(D\le128J/127\le256\Delta/127\). The new deficit is at most \(2D-V=\Delta+D\le(3+2/127)\Delta\). The entropy did not change, which proves the fair bound on every restriction. Apply (F1) for (B7).

For a single threshold one can instead bound ordinary entropy on the path by
\[
             [\log(24+2e)+2L]D_{\rm path}.
\]
Indeed the entropy of the joint mask is at most the sum of its two marginal entropies by the chain rule. Sum the marginal excess calculation in §7.3 including empty row and column indices. The two excesses together cost at most \(2L D_{\rm path}\) by the fair two-point inequality. The two mean slice energies in the input colors sum to \(D_{\rm path}\), so (R8) proves the claim. On each original fair restriction this yields \(H\le 2[\log(24+2e)+2L]D\) by the cut bound. Use (E) at \(1/4096\) for the corrected entropy, and when all pivots are below this use \(D\le(8192/4095)\Delta\). The resulting fair coefficient exceeds 21 and adding \(17/8\) leaves it below \(33.25\), as certified in §12.

More generally the same proof permits arbitrary sums of local scores on the vertex signs if a vertex is used in at most \(s\) summands across all scores and each summand uses at most \(b\) vertices. Replace the final \(2L\) inside the large parentheses of (B7) by \(2L\lceil\log(1+2s(2b-1))\rceil\). A new path bit affects at most two vertices, hence is used in at most \(2s\) summands, each involving at most \(2b\) path bits. Use the fair interaction coloring from §7.3. Edgeless components give fixed signs.

### 7.6. A universal exponential bound with a degree correction

There is a further consequence for **all** Boolean functions. Put \(a=3\) and \(C_*=5600\) on product spaces, or \(C_*=4096\) on a fair cube. Then
\[
  \boxed{\displaystyle
   \sum_{k\ge2}P(S)\,2^{\ell_f(S)/(a k)}\le C_*\,\Delta .} \tag{U1}
\]
In particular, on levels \(k\ge2\) the total \(kP(S)\) mass where \(\ell_f(S)/k>a\log k+t\) is at most \(C_*\Delta\,2^{-t/a}\) by Markov's inequality. This controls any selection of levels. The [Kelman–Kindler–Lifshitz–Minzer–Safra low-degree entropy theorem](https://arxiv.org/pdf/1911.10579v2#page=31) has the fair \(k\log(k+1)\) scale with an additive influence term. Here we give a moment bound, with explicit constants, the deficit and the product correction. The factor involving \(\log k\) is still present in the entropy consequence. Theorem 1.3 there uses indicator outputs. For plateaued and partially bent functions and related biased estimates see [Potapov](https://arxiv.org/abs/2609.21563v1). His plateaued constant 4 concerns a different hypothesis from the symmetry search in §10.3.

**Preparations.** We use the hypercontractive inequality of [Bonami](https://doi.org/10.5802/aif.357) and [Beckner](https://doi.org/10.2307/1970980). Put \(\lambda=1/a\). In (B1) on the fair cube one can replace 28 by
\[
             G_\theta=(1-2\theta)^{-(1-\theta)/\theta}.
\]
Indeed, for \(p=2-2\theta\in[4/3,2)\) and fair inputs,
\(\sum_B (p-1)^{|B|}P_g(B)\le(\mathbb E |g|^p)^{2/p}\).
On one bit the function \((\mathbb E|x+yX|^p)^{2/p}\) of \(y\) has second derivative at least \(2(p-1)\). Differentiate twice away from its zeros and those of the affine factors, discard the nonnegative square term, and use
\(\mathbb E|x+yX|^{p-2}\ge(\mathbb E|x+yX|^p)^{(p-2)/p}\) by Jensen. The first derivative is continuous, and \(x=0\) is immediate. Integrate from 0, where the derivative vanishes. To iterate, write \(g=g_0+Xg_1\) and apply induction to the two coefficient functions. Combine their \(L^p\) norms by
\[
 \left(\|g_0\|_p^2+(p-1)\|g_1\|_p^2\right)^{p/2}
 \le\mathbb E\left(|g_0|^2+(p-1)|g_1|^2\right)^{p/2},
\]
the triangle inequality for the \(2/p\)-norm of the vector \((|g_0|^p,(p-1)^{p/2}|g_1|^p)\). The one-bit inequality completes the induction. Now use Hölder with \(\sum Q\le1\) to obtain (B1) with \(G_\theta\). It increases with \(\theta\), as \(\ln G_\theta=2\operatorname{artanh}(u)/u\) at \(u=\theta/(1-\theta)\), increasing by integrating \((1-u^2t^2)^{-1}\) on \(0\le t\le1\). Thus \(G_{1/3}=9\) and \(G_{1/6}=243/32\).


**Two independent inputs give a symmetric split of every spectral mask.** Draw \(X,X'\) independently from the original law, fix the coordinates on which they agree at their common values, and leave all others free and fair. Let \(\mathcal R\) be this random restriction. Coordinates are kept independently with probabilities \(\pi_i=v_i/2\), and \(\pi_A=\prod_{i\in A}\pi_i\). For any \(A\), conditional on its coordinates being kept, let \(c_A\) be the fair Fourier coefficient of the restricted function at \(A\), using the original orientation. It depends only on the sampled pairs outside \(A\).

Put \(\psi_i=(\phi_i(X)+\phi_i(X'))/\sqrt 2\). The \(\psi_B\)'s are orthonormal. The polynomial \(g_A=\sqrt{\pi_A}\,c_A\) has coefficient
\[
  \widehat g_A(B)=2^{-(|A|+|B|)/2}\widehat f(A\cup B)\quad (A\cap B=\varnothing).
\]
Indeed \(c_A\) averages \(d_A f\) over the remaining free signs. Averaging a remaining basis factor replaces it by \(\psi_i/\sqrt2\), and taking the derivatives divides the coefficient by \(\sqrt{\nu_A}\). Thus the array
\[
       w_{AB}=2^{-k}P(A\cup B),\qquad k=|A|+|B|
\]
on disjoint pairs, zero elsewhere, is a probability law. Both its rows and columns are obtained by this construction. It splits each spectral mask by independent fair labels. In particular with \(\chi=\Pr(A\ne0,B\ne0)\),
\[
  2\mathbb E\Delta(f_{\mathcal R})=\Delta-\chi,\qquad
  \chi=\sum_{S\ne0}(1-2^{1-k})P(S).
\]
The two mean energies agree as well, each being \(D(f)/2\). These identities follow by summing the row masses \(p_A=\mathbb E g_A^2\) and their transposes.

The synthesis bound (Q) for this orthonormal system uses \(b=7/2,\ K=5\), with \(\pi_U\) in place of \(\nu_U\). In fact \((\mathbb E\psi_i^3)^2=\mu_i^2/\pi_i\le1/\pi_i,\ \mathbb E\psi_i^4=1/\pi_i\) by independence and the moments in §2.1. Use \(\epsilon=1/2\) in that proof. Therefore (B1) applies to \(g_A\) with base \(G=69/4=(7/2)^2+5\) for references \(Q_A(B)\) with inclusion bounds \(\pi_T\). Completeness of this system is unnecessary. The synthesis and pairing proof uses only orthonormality and the fourth moment.

For disjoint \(U,T\) the joint inclusion probability \(\Pr(A\supseteq U,B\supseteq T)\) is at most \(\pi_U\pi_T\) by §1 and fair labels, and is zero if they intersect. Hence the construction of §7.4 applies with these new variances. More explicitly, on mixed masks double the nonempty references of §7.4, delete the empty weights and take geometric means with the corresponding references constructed in the opposite order. If an outcome overlaps the fixed row or column, delete it. The inclusion bounds persist by Cauchy–Schwarz. On positive mixed entries the result is
\[
                Q_A(B) Q'_B(A)= w_{AB}2^{-k/2}. \tag{S1}
\]
On a fair cube we also use an **ordinary** split into two blocks as in §7.3, where \(g_A=c_A\) is the slice coefficient on the other block, \(\pi_A=1\), and \(w_{AB}=P(A\cup B)\) for the corresponding fixed split. In that case on mixed entries use \(Q_A(B)=w_{AB}/p_A,\ Q'_B(A)=p_A\). The product is \(w_{AB}\), and each reference has total at most one. We can omit unoccupied rows throughout.


We record a decreasing sequence \(h(k)>0\) on positive integers. Write \(j\sim\operatorname{Bin}(k,1/2),\ m=\max(j,k-j)\). Put \(b(j,k)=15/16\) if the smaller part is 1 and 1 otherwise. We require
\[
 h(1)=1,\quad kh(k)\ge1/20,\quad
  \mathbb E[1_{0<j<k}\, b(j,k)h(m)]\ge2h(k)\quad(k\ge2). \tag{U2}
\]
For \(2\le k<64\) take the smaller of \(h(k-1)\) and half the expectation rounded **down** on the \(2^{-144}\) mesh. For \(k\ge64\) take \(1/[20g(k)]\) where \(g(x)=x-3\sqrt{x}\). The finite calculation checks the lower bound for \(k<64\), monotonicity at 64 and \(h(k)\ge1/[20g(k)]\) for \(32\le k<64\). For \(k\ge64\) keep only splits with both parts at least 2, of probability \(p_*=1-2(k+1)2^{-k}\). Their conditional mean of \(m\) is at most \((k+\sqrt k)/2\) since the discarded values are largest and \(\mathbb E|j-k/2|\le\sqrt k/2\). The function \(1/g\) is decreasing and convex on \([32,\infty)\), since \(g'>1/2,\ gg''\le3/(4\sqrt{x})<1/2\). By Jensen it suffices to check
\[
 2g((k+\sqrt k)/2)\le g(k)-(3\sqrt2-4)\sqrt k
       \le p_*g(k).
\]
The first follows by dropping the positive \(\sqrt k\) under the inner square root. For the second, \(3\sqrt2-4>1/5\) and \(2(k+1)\sqrt{k}\,2^{-k}\le1/5\) at 64 and decreasing thereafter by ratios. This proves (U2).


**Induction on fair cubes and one application of the two-input construction.** Set \(\lambda=1/3\), and
\[
 \alpha_f=(243/32)^{1/3},\qquad \alpha_p=((69/4)\sqrt2)^{1/3}.
\]
In each mixed row use
\[
 Z_A(B)=\log\frac{\pi_A Q_A(B)}{G^{|B|}w_{AB}},
\]
with \(G=G_{\lambda/|A|}\) on the fair ordinary split or \(69/4\) for the two-input construction. Define \(Z'_B(A)\) by the reflected rule. With \(j=|A|\) and \(\alpha\) equal to the corresponding \(\alpha_f\) or \(\alpha_p\), we have
\[
 \frac {b(j,k)}\alpha\,k\,2^{\lambda\ell_f(S)/k}
  \le j2^{\lambda Z_A(B)/j}
          +(k-j)2^{\lambda Z'_B(A)/(k-j)} .
\]
Indeed in the two-input case \(\pi_A\pi_B/w_{AB}=\nu_S/P(S)\), and by (S1) the discrepancy \(\ell_f-Z_A-Z'_B\) is \(k\log((69/4)\sqrt2)\). On the fair ordinary split it is at most \(k\log(243/32)\) if both sizes exceed one and at most \(k\log9\) otherwise. Use \((15/16)9^{1/3}\le\alpha_f\) and convexity with the two size proportions.

Multiply by \(w_{AB}h(\max(j,k-j))\) and sum over mixed masks. On the right enlarge \(h\) to the weight of the row or column size respectively. For row sizes \(j\ge2\) use (B1) at \(\theta=\lambda/j\), giving the bound
\(j h(j)\pi_A^\theta\mathbb E |g_A|^{2-2\theta}
=jh(j)\pi_A\mathbb E|c_A|^{2-2\theta}\).
Thus these rows and the corresponding columns cost at most the two averaged fair slice values of
\[
                 \Psi(f)=\sum_{k\ge2} k h(k)P(S)2^{\lambda\ell_f(S)/k}.
\]
For \(A=\{i\}\), use \(g_A-\mathbb E g_A\) since column zero is absent. In both constructions \(c_A\) averages \(d_i f\) over random inputs with their original unconditional distribution off \(i\). Hence its centered first absolute moment is at most \(2J_i/v_i\) by §4.3, and its variance is at most \(J_i/v_i\) by conditional Jensen. By (B1) and Hölder the row costs at most
\[
    \pi_i(2J_i/v_i)^{2\lambda}(J_i/v_i)^{1-2\lambda}
          =4^\lambda (\pi_i/v_i)J_i .
\]
On a fair ordinary split each bit occurs on just one side with \(\pi_i=v_i=1\). On the two-input split each occurs twice with \(\pi_i=v_i/2\). Thus the total singleton cost is at most \(4^\lambda J\) in both cases.

On fair cubes choose the ordinary split by independent fair labels for all inputs, conditioning on both blocks nonempty. For \(n\ge2\) this only increases the expectation on the left since trivial splits contribute zero. By (U2) it is at least \(2\Psi(f)/\alpha_f\). If the two smaller cubes satisfy \(\Psi\le K_f\Delta\), the right side is at most \(K_f\Delta+4^\lambda J\) by the slice deficit identity. Therefore \(K_f=2\cdot4^\lambda\alpha_f/(2-\alpha_f)\) suffices by induction, with zero base cases. On products, use the two-input construction just once. The left side is at least \(2\Psi(f)/\alpha_p\) by the same binomial calculation. The right side is bounded by the fair result on the two averaged restrictions. Hence \(K_p=(\alpha_p/\alpha_f)K_f\) works. As \(20K_f<4096,\ 20K_p<5600\), (U2) proves (U1).


### 7.7. A localized entropy estimate with a smaller degree coefficient

The following controls an **arbitrary subfamily** of masks with the same additive error, even if the subfamily is chosen after seeing all the coefficients. Here \(x_+=\max(x,0)\), and \(k\log k=0\) at zero. In nats put
\[
  \varphi(k)=2k\log_2 k,\qquad
  \mathcal L(f)=\sum_{S\ne0}P(S)[\ln(\nu_S/P(S))-\varphi(k)]_+ .
\]
Then
\[
     \mathcal L(f)\le
     \begin{cases}
       \sum_{S\ne0}P(S) H(k)\le19\Delta &\text{fair},\\
       25\Delta &\text{all products},
     \end{cases}
 \quad H(0)=0,\quad H(k)=7(k-1)+12(k-k^{1/3})\quad(k\ge1).
 \tag{S2}
\]
The name \(H(k)\) here is a degree weight. The coefficient \(2\) in \(\varphi\) is in nats per bit of \(\log_2 k\).

**Transport at an arbitrary cutoff.** Write \(g\) for a row function as in §7.6, \(w_B=\widehat g(B)^2,\ m=\mathbb E g^2\), and take any admissible reference \(Q\), allowing zeros. Fix \(\pi>0\). In the fair ordinary case let \(0<\gamma\le1/2\), \(q=2/(1-\gamma),\ p=2/(1+\gamma)\) and
\[
   \ln G=\frac1\gamma\ln\frac{1+\gamma}{1-\gamma}
      \le 2+\frac89\gamma^2 .
\]
The bound follows by the power series. In the two-input case use \(\gamma=1/2,\ G=69/4\). Put \(X_B=\ln(\pi Q(B)/w_B)-|B|\ln G\), taking \(-\infty\) for a zero reference, and \(Y=\ln(\pi/g^2)\). Zero energy locations are ignored. For any real \(t\),
\[
 \sum_B w_B[X_B-t]_+
 \le \mathbb E g^2[Y-t]_++\frac{7m}{3\gamma}. \tag{S3}
\]

To prove it, let \(g_s\) denote synthesis on the coefficients with \(X_B\ge s\). Parseval and Cauchy–Schwarz give
\[
 \|g_s\|_2^2-\|g1_{\{Y\ge s\}}\|_2^2
       \le 2\langle g_s,g1_{\{Y<s\}}\rangle
       \le 2\|g_s\|_q\|g1_{\{Y<s\}}\|_p .
\]
Indeed \(\langle g_s,g\rangle=\|g_s\|_2^2\). Set
\[
 A(s)=\sum_{X_B\ge s} w_B e^{-\gamma(X_B-s)/(1-\gamma)},\qquad
 B(s)=\mathbb E g^2 1_{\{Y<s\}} e^{-\gamma(s-Y)/(1+\gamma)}.
\]
Then
\[
 \|g_s\|_q\le (\pi e^{-s})^{\gamma/2} A(s)^{1/q},\qquad
 \|g1_{\{Y<s\}}\|_p=(\pi e^{-s})^{-\gamma/2} B(s)^{1/p}.
\]
The second is substitution. On fair signs, by duality in §7.6 the first squared norm is bounded by \(\sum_{X_B\ge s} w_B(q-1)^{|B|}\). Indeed pair the synthesis with any unit \(L^p\) function and apply Cauchy–Schwarz with the reciprocal weights \((p-1)^{|B|}\). Since \(q-1=G^\gamma\), the sum is
\(\sum_{X_B\ge s} w_B^{1-\gamma}(\pi Q(B)e^{-X_B})^\gamma\),
and Hölder with \(\sum Q\le1\) gives the claim. In the two-input case the fourth power is at most \(\sum_{X_B\ge s} G^{|B|}w_B^2/Q(B)=\pi e^{-s} A(s)\) by the diagonal version of (Q).
Integrate over \(s\ge t\). If \(Q(B)=0\), its mass never enters \(A(s)\) for finite \(s\). Integrating the exponentials on the whole line gives
\[
 \int_{\mathbb R} A(s)\,ds=\frac{1-\gamma}{\gamma}\sum_{B:Q(B)>0} w_B
 \le\frac{1-\gamma}{\gamma}m,\qquad
 \int_{\mathbb R}B(s)\,ds=\frac{1+\gamma}{\gamma}m .
\]
Hölder needs only this upper bound and therefore bounds the excess by
\[
  \frac{2m}{\gamma}
 (1-\gamma)^{(1-\gamma)/2}(1+\gamma)^{(1+\gamma)/2}
 \le\frac{7m}{3\gamma}.
\]
The product increases with \(\gamma\) by logarithmic differentiation and is less than \(7/6\) at \(1/2\). This proves (S3).

**Fair induction.** Split the coordinates into two blocks. Use the ordinary references from §7.6, adding empty weight 1 on each side. In the two \(X\)'s use \(\pi=1\) and for a nonempty part of size \(j\) use \(\gamma_j=\min(1/2,j^{-1/3})\), except at singletons where we use the elementary estimate below with \(\ln G=2\). At each occupied part subtract \(t=\varphi(j)\). For unmixed masks the resulting argument of the positive part is exact. On a mixed mask of sizes \(j,b=k-j\), the sum of both arguments differs from the target by a shortfall at most
\[
   T(k,j)+\tfrac89(\gamma_j^2 b\,1_{j\ge2}+\gamma_b^2 j\,1_{b\ge2}),\qquad
   T(k,j)=2k[1-h_2(j/k)]
\]
where \(h_2\) is binary entropy in bits. This is obtained by adding the logs, since the references multiply to \(w_{AB}\), and \(\varphi(k)-\varphi(j)-\varphi(b)=2k h_2(j/k)\). Set \(T(k,j)=0\) at trivial splits. Use subadditivity of positive parts.

For \(j\ge2\) halve the reference to apply (S3). This adds at most \(p_A\ln2\), as positive parts are 1-Lipschitz. Thus this row is bounded by its average slice contribution to \(\mathcal L\) plus \(p_A[\ln2+7/(3\gamma_j)]\). The same calculation applies to columns.

For a singleton row with \(p_A>0\), bound its contribution by
\[
 p_A\ln(1/p_A)+\sum_B w_{AB}[\ln(p_A Q_A(B)/w_{AB})]_+ .
\]
Here the negative degree correction has been dropped. The first term is at most the average slice singleton entropy plus \(2\sum_B |B|w_{AB}\) by the fair two-point inequality. In the second term column zero costs at most \(p_A-w_{A0}\), and the other terms vanish under the conditional reference. On the reflected singleton columns the empty terms have the same bound, and the remaining terms together cost at most \(ab'/e\le4\chi/e\), using \(x\ln^+(y/x)\le y/e\). Here \(a,b'\) are the two nonempty marginal masses from §7.3. Hence these second terms on both sides cost at most \((2+4/e)\chi\).

Average over independent fair labels, so \(j\sim\operatorname{Bin}(k,1/2)\). Define
\[
 E(0,b)=0,\quad E(1,b)=2b,\quad
 E(j,b)=\ln2+7/(3\gamma_j)+(8/9)\gamma_j^2 b\quad(j\ge2).
\]
The extra cost after the two mean slice terms is bounded on each \(k\ge2\) by
\[
 (2+4/e)(1-2^{1-k})+\mathbb E[T(k,j)+E(j,b)+E(b,j)]
                  \le H(k)-\mathbb E[H(j)+H(b)]. \tag{S4}
\]
At \(k=1\) both sides are zero. The verifier checks \(2\le k<64\) by exact binomial weights. Here are bounds for every \(k\ge64\).

* \(\mathbb E T\le 2L\), since \(1-h_2(t)\le L(2t-1)^2\) by \(\ln x\le x-1\). The singleton energy terms total \(4k(k-1)2^{-k}\le1/16\) by ratios. The log normalizers cost at most \(2\ln2\).
* The \(7/3\) terms cost at most
\((7/3)[2^{2/3}k^{1/3}+2(2-2^{1/3})]\)
by concavity. The terms in \(\gamma^2\) cost at most \(2k^{1/3}\). Indeed for \(j\ge2\) use \(\gamma_j^2\le (3/2)^{2/3}(j+1)^{-2/3}\), then Hölder with \(\mathbb E b=k/2\) and \(\mathbb E[b/(j+1)]=1-2^{-k}\), the latter by the binomial recurrence.
* For \(x\ge0\), \(x^{1/3}\ge1+(x-1)/3-2(x-1)^2/3\). On writing \(y=x^{1/3}\) the difference is \(y(2y^5-5y^2+3)/3\ge0\) by differentiation. Use \(x=2j/k\) of variance \(1/k\). The right side in (S4) is at least
\[
  7(1-2^{-63})+12[2^{2/3}(1-2/(3\cdot64))-1]k^{1/3}.
\]
This exceeds the preceding upper bounds including \(2+4/e\) at \(k^{1/3}=4\) and has larger slope. Section 12 checks both strict inequalities.

For each fixed split the two mean slice degree weights are exactly the marginal weights by Parseval. The trivial splits retain the original value and weight. Cancel their common probability from the averaged inequality, and apply induction to the strictly smaller cubes of the remaining splits. This proves (S2) on fair signs, starting at dimension zero or one.


**Arbitrary products.** Use the two-input construction with the mixed references (S1). For parts of size at least two add empty weight 1. For singletons we use just the mixed entries, accounting for the original singleton terms separately by \(2J\) in nats. Halve every reference, which costs at most \(\ln2\) per occupied part of every higher mask. Use (S3) with \(\pi=\pi_A\), \(g=g_A\), \(\gamma=1/2\) and \(t=\varphi(j)\). This adds \(14/3\) per occupied part on these masks. The spatial terms from parts of size at least two are the two averaged fair slice contributions. At singletons apply (S3) to \(g_A-\mathbb E g_A\), since the empty entry has been discarded. The spatial cost per such row is at most
\[
  \pi_i\mathbb E |c_A-a_i|^2[\ln(1/|c_A-a_i|^2)]_+
   \le (2/e)\pi_i\mathbb E|c_A-a_i|
   \le (2/e)J_i .
\]
This uses \(s\ln^+(1/s^2)\le2/e\) on \(s>0\) and the centered first moment in §7.6. Both sides together cost at most \(4J/e\).

Put \(K=\ln((69/4)\sqrt2)\), \(D_0=14/3+\ln2\), and \(o=1_{j>0}+1_{b>0}\). Before halving, the shortfall on mixed masks is \(k[K-2h_2(j/k)]\), by (S1). Unmixed masks of size at least two have no shortfall. Consequently the cost per higher mask of size \(k\) is at most
\[
 (2+4/e)k+\mathbb E[H(j)+H(b)+D_0 o+
             1_{jb>0} k(K-2h_2(j/k))]\le25(k-1). \tag{S5}
\]
The verifier checks \(k=2,3\) directly. For \(k\ge4\), \(H(s)\le19(s-1)\) on \(s\ge1\). Thus the first two expected terms cost at most \(19(k-1-7/8)\). Bound \(o\le2\) and use \(\mathbb E T\le2L\) as in (S4). The result is at most
\(19(k-1-7/8)+(K+4/e)k+2D_0+2L\),
which suffices at 4 and has slope less than 25. This proves (S2).

### 7.8. Combining the degree and pair profiles

At each \(i\), choose **any** family \(\mathcal A_i\) of masks containing it with \(k\ge2\). Let \(W'_i,t'_{ij}\) be \(W_i,t_{ij}\) restricted to this family. Then
\[
 \begin{split}
 \mathcal H^+(f)\le{}&
 B\Delta+\sum_{i\ne j} t'_{ij}\log^+(v_j W'_i/t'_{ij})\\
 &+2L\sum_i\sum_{S\ni i,k\ge2,\, S\notin\mathcal A_i}
       (1-1/k)P(S)\log k ,
 \qquad B=\begin{cases}55&\text{product},\\47&\text{fair}.\end{cases}
 \tag{U3}
 \end{split}
\]
For the chosen families repeat (D) on just those masks by setting the other \(z_B\)'s to zero and replacing \(W_i\) by \(W'_i\), retaining \(J_i\) in the centering estimate. Use the proof of (P) with the restricted pair law. The singleton cost is at most \(4L\Delta\). The final log in (D) costs at most \(L(\ln4+3/e)\Delta\), using \(A_i^3\le4\), \(J_i\le2\delta_i,\ k\ge2\) and \(W'_i\ln(\delta_i/W'_i)\le\delta_i/e\). The total constant before the pair term is at most \((4+\ln4+3/e+2/3)L+\log36<16\).

For each remaining incidence of \(S\) the cost is \(P(S)\ell_f(S)/k\). Use (S2) to pay once for the positive excess over \(2L\log k\) per incidence, since there are at most \(k\) such incidences. Replacing the coefficient of \(\log k\) by \(2L(1-1/k)\) now costs at most \(2L\sum_{k\ge2}P(S)\log k\le2L\Delta\). This proves (U3), since \(16+27L<55,\ 16+21L<47\).

Write \(R=\sum_i v_i,\ x=(1+R)^{1/(1+2L)}\). Choose \(k>x\) at every coordinate. The pair relaxation of §2.2 now costs at most \(\log(1+2R/x)\) per unit of chosen deficit since \(k-1\ge x/2\). This is at most \(\log3+[2/(2+\ln2)]\log(1+R)\). For the other masks \(2L\log k\le[2/(2+\ln2)]\log(1+R)\). Therefore
\[
 \boxed{\mathcal H^+(f)\le
   [B+2+\tfrac{2}{2+\ln2}\log(1+\textstyle\sum_i v_i)]\,\Delta.}
\]
The coefficient is below \(0.743\). At moderate sizes (P) often gives a smaller number.

### 7.9. Signed read-\(r\) formulas of arbitrary depth

**Depth-free formula theorem.** Consider any AND/OR formula in which each variable occurs in at most \(r\ge1\) leaves. Negations may occur anywhere. A leaf is a literal, or more generally a Boolean combination of at most \(m\ge1\) regular tests on its own scope. Count each scope just once. There is no depth or fan-in restriction, and occurrences of the same input can have opposite signs. With \(s=\log_2 r\), product FEI+ constants are
\[
 \boxed{
 \begin{array}{ll}
    129/8+(17/4)s &\text{literal leaves},\\
    181/8+(25/4)s+2\log m &\text{general leaves}.
 \end{array}} \tag{U4}
\]
This covers unions, intersections and first-success decision lists. For a list, a test with a prescribed answer on success combines with the rest by OR with that test, or AND with its negation. A **decision tree** with at most \(r\) query nodes per input, even with repeated inputs on a path, has (U4) with \(2r\) in place of \(r\). Expand a node into \((T\wedge f_+)\vee(\neg T\wedge f_-)\), duplicating its test but neither subtree. The theorem does not impose semantic monotonicity on the output. We first prove it on fair signs, saving \(17/8\) in the two constants, and apply (F1).

**Deletion inequality.** Use nats for this proof. The prediction approach is related to [Shmalo, §5](https://zenodo.org/records/24144341/files/fei-equivalent-forms.pdf?download=1#page=3). See also [González, MacManus and Pereyra](https://arxiv.org/abs/2606.00246v2) and [Shmalo on the one-coordinate step](https://doi.org/10.5281/zenodo.24126590). Write \(P=P_f\). For \(i\notin T,\ T\ne\varnothing\) let \(p=P(T),\ q=P(T\cup\{i\})\), so \(\sum_{i,T} q=J\). We construct scores \(b_i(T)\in[0,1]\), positive wherever \(q>0\). By log concavity,
\[
 \sum_{i,T:q>0}q\ln\frac{p+q/6}{q}
 \le J\ln\left(\frac{\sum_{i,T}(p+q/6)b_i(T)}J\right)
     +\sum_{i,T:q>0}q\ln\frac1{b_i(T)}. \tag{U5}
\]
We may assume \(J>0\). In (E) the nonempty pair loss in nats is at most \(q[3+\ln(p/q+1/6)]\) by the Taylor integral in §3.6 and Jensen with \(|p/q-t^2|\le p/q+t^2\). It vanishes when \(q=0\). If any \(\rho_i\ge1/128\), use (E) and induction at once. Otherwise \(D\le128J/127\) and the singleton losses sum to at most \(s(1/128)J\), where \(s(u)\) is from §1. It is enough to bound the sum of all entropy losses by the desired fair constant in nats times \(J\). Indeed the sum of all deficit losses is \(J\) by (E), so some coordinate of positive \(J_i\) has at most the desired cost per unit. Coordinates of zero \(J_i\) have zero loss. Use induction on that coordinate. All restrictions keep the hypotheses.

**Counting pivotal routes.** Push signs to the leaves by De Morgan's laws, use a binary tree, and simplify constants. Each node \(v\) has a function \(f_v\) and a scope \(R_v\), the union of the scopes below it. Given an input where \(i\) is pivotal, follow the first changing child until a leaf \(l\) is reached. For any subtree at \(v\) containing \(l\), let \(a_{vli}\) be the fair probability that \(i\) is pivotal for \(f_v\) and this descent starting at \(v\) ends at \(l\). These events are independent of the value of \(i\). For fixed \(l,i\) they are nested, decreasing as \(v\) moves up the path. Write \(d=2\) for literals, \(d=4\) for general leaves. For a nonroot \(v\), put \(p_v=\Pr(f_v\text{ blocks its parent})\), true at OR and false at AND. Then
\[
       \sum_{l\text{ below }v}\sum_{i\in R_l} a_{vli}^{\,d}
                 \le 4m^2 p_v(1-p_v), \tag{U6}
\]
using \(m=1\) for literals.

Here is the rectangle argument proving (U6). Start with an ordered pair of inputs with respective subtree answers true and false. At OR follow the first true child on the first input. At AND follow the first false child on the second. The invariant of opposite answers persists. Each step restricts just one member, so the pairs reaching \(l\) form a rectangle \(A_l\times B_l\) in the two input spaces. They partition the starting pairs. On an edge differing just at \(i\), this is exactly the first changing descent. Hence both marginal probabilities of this rectangle are at least \(a_{vli}/2\), from the two endpoints of the contributing \(i\)-edges. For literals, sum \(a_{vli}^2\le4\Pr(A_l)\Pr(B_l)\) over the leaves. For a general leaf \(a_{vli}\le\rho_i(f_l)\) and \(\sum_i\rho_i(f_l)^2\le m^2\). Indeed the pivot probability is at most the sum of those of the tests, each test has singleton magnitudes equal to its pivot probabilities by unateness, and Parseval followed by the Euclidean triangle inequality gives the bound. Multiply by the preceding rectangle inequality and sum. There is no independence hypothesis on the children.

**Constructing the scores from \(T\).** Mark every leaf whose scope intersects \(T\), and all its ancestors. At most \(r|T|\) leaves are marked. We need only \(T\)'s with at least one mark, since a coordinate absent from all scopes occurs in no positive spectral set. Use zero scores when there is no mark. Put \(\delta=1/(6r)\).

Each unmarked child \(v\) of a marked node is a boundary subtree. Its parent has one marked child. Along each maximal chain of nodes having one marked child, list the respective boundary subtrees from root towards leaf. For \(v\) let \(L_v\) be the sum of the \(p_w\)'s of its strict predecessors **on this chain**. For each \(i\notin T\), take \(b_i(T)\) to be the maximum of the following proposals over leaves \(l\) incident to \(i\), or zero if none.
* For an unmarked leaf in boundary subtree \(v\) propose \(a_{vli}^{d}\exp(-\delta L_v)\).
* For a marked leaf put \(k_l=1+|T\cap R_l|\) and use the rank \(r_{li}\) in §3.2 inside that leaf on fair inputs. Propose \((1+r_{li}/(24k_l))^{-2}\). Marked literal leaves cannot propose since \(i\notin T\).

There are at most \(2r|T|\) chains. Contract the one-child stretches of the marked tree. A binary tree with \(j\) leaves has \(2j-2\) edges, each allowing one such stretch, with one more above the root. Per chain the sum of the first proposals is at most \(4m^2/\delta\) by (U6) and
\[
   \delta p_v(1-p_v)\le1-e^{-\delta p_v}.
\]
This follows from \(1-e^{-x}\ge x-x^2/2\) and \(\delta\le1\). The discounted differences telescope. For the second proposals (R4) at scale 24 bounds their sum at a leaf by \(m+30m^2 k_l\le61m^2|T\cap R_l|\). Therefore
\[
  \sum_{i\notin T} b_i(T)\le B r^2 m^2 |T|,\qquad
             B=48\ \text{for literals},\quad B=109\ \text{otherwise}. \tag{U7}
\]
In particular the numerator inside the log in (U5) is at most \(Br^2m^2D+J/6\).


**Why a pivotal route has a good proposal.** Fix \(i\) with \(\rho_i>0\). Partition \(d_i f\) into signed pieces \(g_l\) using the descent, at most \(r\) nonzero pieces. The next estimates use the Fourier probability law \(P_{g_l}(T)/\mathbb E g_l^2\) of one such piece, including the empty mask on the derivative cube. The following projection fact will be used repeatedly. If \(g_l\) is supported on an event on coordinates \(U\) of probability at most \(a\), then the probability of \(T\cap U=\varnothing\) is at most \(a\). Indeed averaging out \(U\) retains exactly these masks, and Cauchy–Schwarz bounds the squared conditional mean by \(a\) times the conditional second moment.

For \(T\) missing the leaf scope, let \(v\) be the highest ancestor of \(l\), allowing \(l\) itself, with \(R_v\cap T=\varnothing\). This allows the root when \(T\) is empty. Set \(A_l(T)=\ln(1/a_{vli})\), with infinite value at zero probability, and set it to zero if \(T\) meets the leaf. Then
\[
                        \Pr(A_l>x)\le e^{-x}\quad(x\ge0).
\]
Indeed take the first subtree from the leaf upwards with \(a_{vli}<e^{-x}\), a deterministic choice. The event requires \(T\) to avoid this entire subtree. The input support implies the local pivotal route there, so use the projection fact on \(R_v\setminus\{i\}\). If no such subtree exists the event is empty.

For general leaves include
\[
    X_l(T)=\tfrac12\ln(1+r_{li}/(24k_l)),\qquad
    Y_l=\max(A_l,X_l).
\]
For literals use \(Y_l=A_l\). Then
\[
 \Pr(Y_l>x)\le C e^{-x},\qquad C=1\ \text{for literals},\quad C=3/2\ \text{otherwise}. \tag{U8}
\]
To prove this for \(X_l\), refresh the leaf's other bits with retention \(z=e^{-1/(2K)}\). For fair bits the conditional sign variance is exactly \(1-z^2\). The support requires a changing regular test. Thus (R1), applied to this piece with refresh only inside the leaf, and (A) give
\[
 \Pr(k_l<K)\le e^{(K-1)/(2K)}
      \sqrt{\frac{32}{27(1-e^{-1/K})r_{li}}}
           \le\sqrt{\frac{32 eK}{27r_{li}}}.
\]
Here \(K>1,\ r_{li}>0\), and the last inequality uses \(e^{1/K}-1\ge1/K\). At \(K\le1\) the event is empty, and zero rank contributes zero price. Put \(K=r_{li}/[24(e^{2x}-1)]\). For \(x\ge\ln(3/2)\) the last bound is at most \(e^{-x}/2\) since \(32e/[27\cdot24(1-4/9)]<1/4\). Add the bound on \(A_l\). For smaller \(x\) the right side of (U8) is at least one.

On the path from \(l\) upwards, inspect the successive siblings. Stop **before the second sibling** whose scope meets \(T\), or use the entire path if there are fewer than two. Let \(Z_l\) be the sum of the \(p_w\)'s up to this stopping point, multiplied by \(2/(3r)\). Then
\[
                    \Pr(Z_l>x)\le 3e^{2/3}e^{-x}. \tag{U9}
\]
Take the shortest deterministic prefix with sum \(>3rx/2\), if any. At most one of its siblings meets \(T\) on this event. Drop from the prefix all siblings containing \(i\), of which there are at most \(r-1\). On the input support every remaining sibling must be neutral, since its value is unchanged by \(i\) and its parent changes. Choose each remaining sibling independently with probability \(2/3\). On the indicated event the union of the chosen scopes avoids \(T\) with probability at least \(1/3\). For a given choice the projection fact and the read-\(r\) Hölder inequality of §5.4 bound this avoidance probability by \(\prod_{\rm chosen}(1-p_w)^{1/r}\). Averaging gives at most
\(\prod_{\rm remaining}(1-2p_w/(3r))\le e^{2/3-x}\),
using concavity of the \(1/r\) power. This proves (U9).

If \(T\) misses the leaf and the marked tree is nonempty, its first sibling hit is at the parent of the boundary subtree \(v\). Every predecessor charged in \(L_v\) is then strictly before the second hit. Thus \(\delta L_v\le Z_l/4\). The marked-leaf proposal has log cost \(4X_l\). It follows that
\[
           \ln(1/b_i(T))\le G_i(T):=\min_l\{dY_l(T)+Z_l(T)/4\}. \tag{U10}
\]
One may minimize only over the nonzero pieces. The right side has its maximum at \(T=\varnothing\), since each \(Y_l,Z_l\) is nonincreasing under inclusion. In particular removing the empty derivative mask can only reduce its mean and its increasing moments.

For precision about cancellations, use the probability law
\[
  \Pr(T,l)=\frac{P_{d_i f}(T)}{\rho_i}
              \frac{P_{g_l}(T)}{\sum_j P_{g_j}(T)}
\]
on masks with positive first factor. Pointwise it is at most \(rP_{g_l}(T)/\rho_i\) by Cauchy–Schwarz. Also \(\sum_l\mathbb E g_l^2=\rho_i\). Consequently under this law \(Y_l,Z_l\) have the preceding tail bounds multiplied by \(r\). Equation (U10) holds with this chosen \(l\) in place of its minimum. Integrating each bound capped by 1, then using monotonicity of the **minimum** to discard the empty mask, proves
\[
 \sum_{i,T:q>0}q\ln(1/b_i(T))\le
 J\left[d(1+\ln(Cr))+\tfrac14(1+\ln(3e^{2/3}r))\right]. \tag{U11}
\]
This also proves the claimed positivity on every required pair.

Combining (U5), (U7) and (U11), the fair coefficient in nats, apart from \((2+d+1/4)\ln r+2\ln m\), is at most
\[
  3+s(1/128)+\ln(128 B/127+1/6)+d(1+\ln C)
                  +\tfrac14(1+\ln3+2/3).
\]
This is below \(14\ln2\) for literals and \((41/2)\ln2\) for general leaves. These targets exceed the cutoff cost in (E). The induction and (F1) prove (U4).


**Several formulas.** Suppose a family of these signed formulas has read at most \(r\) across the entire family. For arbitrary outer logic on \(N\ge1\) components one may add \(1+\log^+(N/r^2)\) to (U4). For any function of their ordered first \(h\ge1\) successes, add \(4+\log((r+h-1)/r)\) for literals, or \(3+\log((r+h-1)/r)\) for general leaves. These bounds allow repeated inputs across and within components.

Indeed first take the first changing component, then descend within it. In the proposal construction each component with a mark uses its own tree. The bound (U7) for all these components together is unchanged, since the total number of marked leaves is still at most \(r|T|\). In an entirely unmarked component \(c\) use the root itself for \(v\), and propose \(a_{vli}^d\) times a multiplier \(w_c\). Its sum is at most \(4m^2\pi_c w_c\) by the root version of (U6), where \(\pi_c\) is the success probability. For arbitrary logic use \(w_c=\min(1,r^2/N)\). This adds \(4m^2r^2\) to (U7), costing less than one bit in (U5), and at most \(\ln^+(N/r^2)\) per pair in (U11).

For ordered successes take \(K_c\) of §5.4 with \(d\) there equal to \(h\), set \(A_0=32r(r+h-1)\) and use \(w_c=\exp[-(K_c-|T|-1)_+]\). The sum \(\sum_c\pi_c w_c\) is at most \(1+A_0(|T|+2)\). Indeed the intervals starting at \(K_c\) have width \(\pi_c/A_0\le1/A_0\), so the decreasing left sum exceeds the integral by at most \(1/A_0\) before scaling. Thus (U7) holds with \((B+388)r(r+h-1)\) in place of \(Br^2\). For the selected route add \((K_c-|T|-1)_+\) before minimizing in (U10). It is nonincreasing under inclusion. By §5.4 it has tail at most \(2^{-x}/(32r)\) under its piece law. The extra cost per unit in (U11) is therefore at most \(L/32\) nats. The stated constants follow by substitution. A restricted constant component can be left in the list or its effect incorporated in the first-\(h\) rule.

**An exponential version of (U4).** The same estimates yield a dimension-free bound on the moment in §6.3, which gives more information than the mean. For (U4) put
\[
 b=Br^2m^2,\quad
 K_f=1+2\left[6+(2b+1)^{1/8}
      \left(\frac{28}{11}\,(3e^{2/3}r)^{17/28}\right)^{7/8}\right].
\]
Then \(\mathcal M_{1/8}(f)\le K_f\Delta\) on fair signs, and on every product the constant \(4(K_f+5)+1\) works.

Here is the deletion calculation, which does not use a high-pivot cutoff. Write \(\lambda=1/8\) and \(P_\lambda(f)=D+\mathcal M_\lambda=\sum_{S\ne0}kP(S)^{1-\lambda/k}\) on fair signs. For nonempty \(T\) in (U5) use \(p=x^2,\ q=y^2\) for the corresponding pair of coefficients, \(k=|T|+1,\ t=\lambda/(k-1)\). We claim
\[
  \mathbb E_\pm |x\pm y|^{2-2t}
          \ge p^{1-t}+q(p+q)^{-t} e^{-4t} . \tag{U12}
\]
Terms with zero total mass are omitted. Normalize \(p+q=1\) by homogeneity. Jensen under the probabilities \(|x\pm y|^2/2\) bounds the left side below by \(e^{-2tq}\), since the two-point entropy is at most \(2q\) by §7.1. As \(p^{1-t}\le 1-(1-t)q\) by concavity, the difference is at least \(q(1-3t)\ge q e^{-4t}\) by concavity of \(\ln(1-3t)+4t\) on \([0,1/8]\) and its nonnegative endpoint values.

By convexity of the exponential,
\[
 kq^{1-\lambda/k}\le
 (k-1)q(p+q)^{-t}e^{-4t}
          +q e^{4\lambda}((p+q)/q)^\lambda .
\]
This follows by splitting \(\ln(1/q)\) into \(-\ln(p+q)-4\) and \(\ln((p+q)/q)+4\) with slot counts \(k-1,1\). Together with (U12) this bounds the drop in \(P_\lambda\) on this pair by the last term. Subtract the drop in \(D\) to return to \(\mathcal M_\lambda\), discarding the saving on these pairs. The remaining drops, at empty \(T\), sum to at most \(2\lambda J\) by §6.3.

Exclude predecessors \(T=\{j\}\) with \(u_j>1/2\). There are at most three such \(j\) by Parseval. Since \(|\widehat f(\{i,j\})|\le\mathbb E|d_i f-a_i|\le2J_i\), their total contribution to \(\sum q((p+q)/q)^\lambda\) is at most \(6J\) using \(q^{1-\lambda}\le\sqrt q\). On the remaining pairs \(\sum(p+q)b_i(T)\le(2b+1)J\), since the retained singleton probabilities satisfy \(P_j\le J_j\) and the higher incidences sum to \(J\). By Hölder the remaining sum is at most
\[
 ((2b+1)J)^\lambda
       \left(\sum q\,b_i(T)^{-1/7}\right)^{1-\lambda}.
\]
In the law used for (U11) both \(Y_l,Z_l\) have tails bounded by \(\min(1,3e^{2/3}r\, e^{-x})\). For \(0<a<1\) the resulting bound on the mean of \(e^{aY_l}\) or \(e^{aZ_l}\) is \((3e^{2/3}r)^a/(1-a)\) by integration. Apply convexity to \(\exp((dY_l+Z_l/4)/7)\) with total weight exponent at most \(17/28\), using (U10) and conditioning the minimum off the empty mask as before. Hence the second sum inside parentheses is at most \((28/11)(3e^{2/3}r)^{17/28}J\).

Since \(e^{1/2}<2\), summing the drops gives at most \(K_f J\), so induction as after (U5) proves the fair bound with \(K_f\).

Finally apply the two-input construction of §7.6, on mixed masks only, now without \(h\) or \(b(j,k)\), and with \(\alpha=((69/4)\sqrt2)^\lambda<2\). The left side after the convexity step is at least \(\sum_{k\ge2} kP(S)2^{\lambda\ell_f(S)/k}/(2\alpha)\) since at least half the splits of each such mask are mixed. The right side at parts of size at least two costs at most \(K_f\Delta+J\), by the two mean restriction bounds and the sum of their higher incidences. Singleton parts cost at most \(4^\lambda J\) as in §7.6. Adding the original singleton moment \(2\lambda J\) proves the stated product bound. This last transfer works for **any** function with the indicated fair moment bound on all restrictions.

### 7.10. Overlap and unbounded weighted gates at every level

**Monotone formula theorem.** Orient each original input once. Use an arbitrary-depth tree of increasing regular gates in those orientations, with at most \(r\) occurrences of each original input. Thus we may take arbitrary nonnegative weighted thresholds at **every** level, with no bound on fan-in. More generally, each gate may be any increasing function of its children given by Boolean logic on at most \(m\) increasing tests, each with at most \(q\) swap chains as in §3. Every test uses the increasing orientations of the child values. On arbitrary products a sufficient FEI+ constant is
\[
           \boxed{229/8+(103/16)\log r+2\log m+\log q.} \tag{V1}
\]
In particular this also gives a bound for increasing gates of arity at most \(q\), by taking singleton chains. These classes are preserved under restriction. Constant subtrees may be fixed. The proof uses the fair deletion inequality (U5) and (F1). We give the additional estimates in detail, since correlated child outputs cannot be treated as independent coins.

**A concentration bound for overlapping tests.** Let \(Z_j\) be increasing indicators on independent inputs, each input occurring in at most \(r\) scopes. Suppose \(E\) is a set of inputs such that for any \(x\le y\) both in \(E\), no \(Z_j\) changes. Write \(R=4\sum_j\operatorname{Var}Z_j\). Then
\[
                           \Pr(E)\le 2\sqrt{r/R} \quad(R>0). \tag{V2}
\]
Let \(U,D\) be the upward and downward closures of \(E\), and \(H=1_U-1_D\). For any nonconstant \(Z_j\) couple the two laws given \(Z_j=0,1\) by ordered inputs \(X^-\le X^+\). Indeed sample bits successively by the same uniform numbers. At any positive-probability prefix the next positive probability under the decreasing event is at most the original probability and under the increasing event at least that probability, by independence and the ordering of the two remaining slice probabilities. This applies even to different prefixes. If \(X^-\in E\), then \(X^+\notin D\), since a point of \(E\) above it would violate the hypothesis. If \(X^+\in E\), then \(X^-\notin U\). These cases are disjoint, and otherwise \(H\) is increasing. Consequently
\[
 \operatorname{Cov}(H,Z_j)=\operatorname{Var}(Z_j)\mathbb E[H(X^+)-H(X^-)]
                       \ge\operatorname{Var}(Z_j)\Pr(E).
\]
In fact the two conditional probabilities of \(E\) sum to at least its unconditional probability. In the expansion of \(\sum Z_j\) each nonempty Fourier mask can occur in at most \(r\) terms, by considering just one of its bits. Thus \(\operatorname{Var}(\sum Z_j)\le r R/4\). Sum the covariances, use \(|H|\le1\) and Cauchy–Schwarz to obtain (V2).

**A projection bound when there is just one hit.** Take any real \(g\) supported on an event \(E\). Split the inputs into exterior variables, disjoint blocks \(Y_j\), and possibly unused variables. At each exterior setting suppose that \(\Pr(E)\) and each \(\Pr(E\mid Y_j)\) are at most \(\epsilon\), where the exterior is still fixed. Then
\[
 \sum_{\substack{T\ \text{contained in the exterior}\\
                  \text{or in the exterior plus one block}}} P_g(T)
                  \le\sqrt{3\epsilon}\,\mathbb E g^2. \tag{V3}
\]
Project onto these masks, obtaining \(h=h_0+\sum_j h_j(Y_j)\) at each exterior value, with constant \(h_0\) and each \(h_j\) centered. In \(h^2\) the diagonal terms on \(E\) have expectation at most \(\epsilon\mathbb E h^2\). The sum of cross terms has mean zero and variance
\(4\sum_{j<k}\mathbb E h_j^2\mathbb E h_k^2\le2(\mathbb E h^2)^2\),
including the index 0, by independence and centering. If the event has probability \(a\), Cauchy–Schwarz bounds the cross contribution by \(\sqrt{2a(1-a)}\mathbb E h^2\). Use \(a\le\epsilon\) and \(a(1-a)\le\epsilon(1-\epsilon)\) when \(\epsilon\le1/3\), then \(\epsilon+\sqrt{2\epsilon(1-\epsilon)}\le\sqrt{3\epsilon}\). Larger \(\epsilon\) is trivial. Average over the exterior and use \(\mathbb E h^2=\mathbb E gh\le\sqrt{\mathbb E g^2\,\mathbb E[1_Eh^2]}\). This proves (V3) without a factor for the number of blocks.

**Scores.** Use the marked tree and notation \(R_v,a_{vli},g_l\) from §7.9, with literal leaves. The local routing rule is now as follows. On an increasing pivotal edge switch the child values one at a time in a fixed order from the lower to the upper endpoint. Follow the unique switch changing the gate, then recurse. This depends only on the edge. For a subtree \(v\) with sign variance \(V_v\),
\[
                  \sum_{l,i}a_{vli}^2\le\sum_i\rho_i(f_v)^2\le V_v .
\]
The first inequality uses the partition of the pivotal edges and the second uses monotonicity and Parseval. We give proposals for each leaf \(l\) with label \(i\notin T\), and take the maximum for that \(i\). For nonempty relevant \(T\), let \(t\) be the first marked ancestor of \(l\) going upwards, and \(v\) its unmarked child on this path. Let \(h\) be the number of marked children of \(t\).

* If \(h=1\), let \(y\) be the marked child. Define \(p_t(y)\) to be the probability that with the other child outputs fixed at their actual values, the gate as a function of \(y\) is constant. Otherwise it is the identity. Let \(A_{tyli}\) be the sum of the two routing probabilities at \(t\) to \(l\) for label \(i\) when the child \(y\) is replaced by constants \(-1,+1\), respectively. Then \(A_{tyli}\ge a_{tli}\). Indeed at the changing switch of \(v\), freeze \(y\) at its value at that step. The modified edge still changes at that switch, by monotonicity. Use the proposal
\[
          \min(1,A_{tyli})^2 e^{-L_t/(8r)},
\]
where \(L_t\) sums \(p_s(y_s)\) over the strict predecessors from the top of the same chain of one-marked-child nodes. For fixed \(t,y\) the sum of \(A_{tyli}^2\) is at most \(8p_t(y)(1-p_t(y)/2)\). Indeed the probabilities with which each frozen gate disagrees with its frozen sign sum to \(p_t(y)\). Apply the variance bound above to both gates and use \((a+b)^2\le2(a^2+b^2)\), both to sum the two routing probabilities and to bound the sum of the two squared disagreement probabilities from below. The chain telescoping in §7.9 with \(\delta=1/(8r)\) therefore gives \(64r\) per chain.
* If \(h\ge2\), let \(R_{\ell v}^*\) sum \(V_j\) over earlier siblings \(j\) in the chain of \(v\) in test \(\ell\) at \(t\). Put \(R_v^*=(\sum_\ell (R_{\ell v}^*)^{-1/2})^{-2}\) with the zero convention. Use
\[
                 a_{vli}^2(1+R_v^*/(7rh))^{-d},\qquad d=9/8.
\]
At this node their sum is at most \(q(m+(17/2)m^2\,7rh)\). To check this repeat (R4) with widths \(V_v\), scale \(7rh\), \(F(z)=(z^2/(1+z^2))^d\), continued linearly along its tangent from \(z=\sqrt s,\ s=(2d-1)/3\). The second derivative of \(F\) has the sign of \(2d-1-3z^2\), so this is a convex majorant. The integral of the majorant at \(z=x^{-1/2}\) over \(0<x<\infty\), splitting at \(1/s\), is
\[
        \frac{F(\sqrt s)}s\left(1+\frac{2d}{1+s}\right)
                 +\frac{(1+1/s)^{1-d}}{d-1}<17/2 .
\]

With \(j\le r|T|\) marked leaves, there are at most \(2j-1\) chains and the sum of the branching \(h\)'s is at most \(2j-2\). Contract the unary stretches and count the remaining edges. Hence
\[
                        \sum_{i\notin T}b_i(T)\le248 r^2qm^2|T| . \tag{V4}
\]
Use zero scores when there is no mark.

**Prices.** Fix a nonzero piece \(g_l\) of \(d_i f\). Use its spectral probability including the empty mask as in §7.9. The base price \(A=\ln(1/a_{vli})\) has \(\Pr(A>x)\le e^{-x}\) by the same nesting argument, taking \(v\) to be the root at the empty mask. At a unary attachment let \(B=\ln^+(1/A_{tyli})\), and set \(B=0\) elsewhere. Then
\[
                            \Pr(B>x)\le\sqrt3\,e^{-x/2}. \tag{V5}
\]
Indeed take the first ancestor \(t_0\) with \(a_{t_0li}<\epsilon=e^{-x}\). If absent the event is empty. The attachment must be at or above \(t_0\). Above it the mask misses all of \(R_{t_0}\). At \(t_0\) the mask can touch just one child \(y\) with \(A_{t_0yli}<\epsilon\) and must miss every other child. Thus inside \(R_{t_0}\) it can use only the variables exclusive to such a \(y\). These exclusive blocks are disjoint. Use (V3) with exterior outside \(R_{t_0}\), omitting \(i\) throughout. The local routed event at \(t_0\) has probability less than \(\epsilon\). Conditional on each such exclusive block it still has probability at most \(A_{t_0yli}\), since it implies one of the two frozen routes, which use none of that block. This proves (V5).

At a branching attachment put \(X=\tfrac12\ln(1+R_v^*/(7rh))\), otherwise zero. We claim
\[
                          \Pr(X>x)\le(5/2)e^{-x}. \tag{V6}
\]
First fix **any** parent on the path from \(l\) with path child \(v\). For any integer \(H\ge1\) the probability of hitting at most \(H\) of its siblings is at most \(6\sqrt{rH/R_v^*}\), interpreted trivially at zero. To prove this, choose each sibling whose scope omits \(i\) independently with probability \(1/(3H)\). On the event in question the chosen scopes miss \(T\) with probability at least \(2/3\). For a fixed choice, project away the union of those scopes, conditioning on its exterior in the input cube. Each chosen child retains its full variance. On the input support the gate changes at the switch of \(v\), so some test changes there. For one test, at two comparable points where it changes, none of the chosen earlier siblings in its chain can change. Indeed all other child values at the switch are increasing in the remaining input, being taken from a fixed endpoint of the \(i\)-edge. Swap the positive sign of \(v\) at the smaller point to a newly positive earlier sibling, then use monotonicity as in §3.1. This contradicts rejection at the larger point before switching \(v\).

If \(W\) is the sum of the chosen predecessor variances for this test, (V2) bounds the conditional probability of its event by \(\min(1,2\sqrt{r/W})\). By conditional Cauchy–Schwarz as after (U7), the avoidance probability is at most the sum of these bounds over the tests. For rank \(R=R_{\ell v}^*\) at most \(r-1\) units of variance were ineligible, since those siblings also contain \(i\). For \(R>36rH\),
\[
 \mathbb E\min(1,2\sqrt{r/W})
       \le\sqrt{(4r+1)\mathbb E(1+W)^{-1}}
       \le\sqrt{(4r+1)\,3H/(R-r)} .
\]
Indeed \(\mathbb E(1+W)^{-1}=\int_0^1\mathbb E z^W dz\) and \(1-z^u\ge u(1-z)\) for \(0\le u\le1\), giving the exponential majorant \(e^{-(R-r)(1-z)/(3H)}\). Multiplying by \(3/2\) now gives at most \(6\sqrt{rH/R}\). If some \(R\le36rH\) the merged bound is already trivial. Summing proves the fixed-parent estimate.

For (V6) with \(x>0\), take the first parent going up the path with \(R_v^*>7r(e^{2x}-1)\), or the event is empty. A qualifying attachment there has at most \(H=\lfloor R_v^*/[7r(e^{2x}-1)]\rfloor\) hits, and attachment higher means no hits there. Thus the tail is at most \(\min(1,6/\sqrt{7(e^{2x}-1)})\le(5/2)e^{-x}\).

For the damping cost use (U9) with each sibling **group** at one parent treated as a single scope and \(p_t(v)\) the probability the gate is constant in the path child \(v\). This estimate uses \(Z\) equal to \(2/(3r)\) times the prefix sum before the second hit group. At most \(r-1\) groups contain \(i\), and for all remaining groups the route forces the identity in \(v\), on an event measurable on that group alone. The read bound on groups is still \(r\). Thus \(\Pr(Z>x)\le3e^{2/3}e^{-x}\), and the damping cost is at most \(3Z/16\).

The price before damping is \(U=2A+2dX\) at branching attachments and \(U=2B\) at unary ones. At the empty mask use \(U=2\ln(1/a_{\rm root,li})+2dX_0\), with \(X_0=\max_v\tfrac12\ln(1+R_v^*/(7r))\) along the path, zero for an empty path. Take \(X=X_0\) there. This preserves (V6) by the same first-parent test, and \(U+3Z/16\) is now maximal at the empty mask, since \(A_{tyli}\ge a_{tli}\ge a_{\rm root,li}\). The minimum over pieces is also maximal there. This suffices for dropping the empty mask as in (U11).

Use the joint law of (U11), which multiplies each tail upper bound by at most \(r\). With \(a=\ln(2r),\ b=\ln(5r),\ t=2a+2db\),
\[
 U\le t+2(A-a)_++2d(X-b)_++(2B-t)_+,\qquad
                  \mathbb E U\le t+1+d+4\sqrt3\,r e^{-t/4}\le t+3+d .
\]
The last step uses \(d=9/8\) and evaluates the decreasing final term at \(r=1\). Damping adds at most \((3/16)(1+\ln(3r)+2/3)\). Thus (U5) and (V4) give the fair coefficient in nats, apart from \((103/16)\ln r+\ln(qm^2)\), at most
\[
 3+s(1/128)+\ln(248\cdot128/127+1/6)
 +2\ln2+2d\ln5+3+d+(3/16)(1+\ln3+2/3)
                         <(53/2)\ln2 .
\]
The cutoff and induction after (U5), then (F1), prove (V1).

The exponential estimate of §7.9 also applies. In its formula for \(K_f\) take \(b=248r^2qm^2\) and replace \(17/28\) by \(71/112=(2+2d+3/16)/7\), \(28/11\) by \(112/41\). Indeed \(U\le 2\max(A,B/2)+2d\max(X,B/2)\) because \(d\ge1\), and the two maxima and \(Z\) each have tail at most \(3 e^{2/3}r e^{-x}\) by (V5)–(V6) and the union bound. The same convexity calculation and maximality at the empty mask suffice.

### 7.11. XOR of overlapping trees and a sharp representational obstruction

Take a product of signs computed by any number of trees from **one** row of (U4) or from (V1), with the read bound \(r\) on the entire collection. For (V1) each tree may orient the inputs independently. Let \(R_c\) denote component \(c\)'s scope, \(I_i=\{c:i\in R_c\}\), and put
\[
 b_\cap=\max\left(1,\max_{i,c\in I_i}
 \left|\left\{\bigcap_{j\in A}R_j:c\in A\subseteq I_i\right\}\right|\right).
\]
Here the inner maximum ranges over input-component incidences. Always \(b_\cap\le2^{r-1}\), and for laminar scopes \(b_\cap\le r\). The product FEI+ constants in the respective rows need increase by only
\[
              \boxed{\tfrac12+\alpha\log b_\cap,\qquad
                   \alpha=9/4,\ 17/4,\ 71/16,} \tag{V7}
\]
in the order literals, general leaves, increasing trees. The number of components is unrestricted. A fixed input can be deleted from each scope, which cannot increase the number of distinct intersections.

Use the fair proof, including (U5). For marked components take exactly the earlier proposals. Add one proposal \(\min(1,4\rho_i(f))\) for **every** \(i\notin T\), even in components missing \(T\). This increases the numerator in (U5) by at most \(4D\), since the \(p\)'s over all \(T\) sum to at most one for each \(i\), and the \(q/6\) contribution is still at most \(J/6\). Thus the increase of its log bound is at most \(\ln(1+4/48)\).

We justify the prices, including cancellations. Beside the original derivative input \(x\) take an independent fresh copy \(y\). Use (O2) with whole components, choosing deterministically a witness \(c,A,B\) on every pivotal pair of settings. Route the changing local edge in component \(c\) at \(x^B\) down to a leaf \(l\). Put \(g_l(x,y)\) equal to the original signed derivative at \(x\) on its assigned pairs and zero elsewhere. These disjoint pieces still number at most \(r\), and their sum is independent of \(y\). The law of (U11) now uses \(P_{g_l}(T,\varnothing)\) in its second fraction. It is bounded by \(rP_{g_l}(T,\varnothing)/\rho_i\). Only masks empty on **all** fresh inputs are charged.

All the piece tail bounds (U8)–(U9) and (V5)–(V6), including the base price at an empty component mask, hold for these charged masks with an extra factor \(b_\cap\). Here and below a piece bound refers to its mass divided by \(\mathbb E g_l^2\), without renormalizing after discarding fresh masks. Indeed whenever the proof projects away a set of original inputs, project away all fresh inputs too. The supporting local route is in the union of at most \(b_\cap\) events using a **fixed** retained intersection in \(x^B\). For any one of them the local variables being integrated out have their full product law, since each is taken from its original or its fresh copy. The support bound on a missing subtree, the identity or neutrality conditions on chosen sibling groups, and the conditional concentration bound on chosen predecessors thus apply unchanged to each event. In (V3) one may still fix an exclusive original block, since the two frozen routes use no variable of that block. The conditional probability bound is now \(b_\cap\epsilon\), costing at most the stated factor after the square root. For the marked-leaf refresh in (U8), refresh all fresh inputs completely as well. This keeps only their empty masks in the correlation. Each predecessor is then refreshed at the original rate or completely, so the fair conditional variance bound still holds. These arguments use a union bound, without assuming that witness choices are independent of any inputs.

When \(T\) misses the whole chosen component, the **other** event \(z(x^A)=1\) in (O2) gives
\[
 \sum_{T\cap R_c=\varnothing}P_{g_l}(T,\varnothing)
                \le b_\cap \rho_i(f)\,\mathbb E g_l^2 .
\]
Indeed average over \(x_{R_c\setminus i}\) and all of \(y\). For each possible intersection in \(A\) the resulting hybrid has the full original law even given the remaining \(x\)'s. Use conditional Cauchy–Schwarz. This is why a local change alone would not suffice.

Put \(n_*=rb_\cap\) and \(H=\ln^+(1/(4\rho_i(f)))\) on the event of missing the component, zero otherwise. In the joint law its tail is at most \(n_*e^{-z}/4\) for \(z\ge0\). In (U10) replace \(Y_l\) by \(\max(Y_l,H/d)\), with \(d=2,4\) as in §7.9. Its tail is at most \(n_*[C e^{-z}+e^{-dz}/4]\). Split the integral at \(\ln(Cn_*)\). Its mean times \(d\) costs at most \(d(1+\ln(Cn_*))+1/4\). Damping uses \(n_*\) in place of \(r\) only in the tail bound. In §7.10 replace \(U\) at a missing component by \(\max(U,H)\), and take \(a=\ln(2n_*), b=\ln(5n_*)\) in the integration. The extra term is at most \(n_*e^{-(2a+2db)}/4\le1/4\). The costs still have their maximum at the empty mask for each piece, so conditioning as in (U11) is valid. Since \(\ln(1+4/48)+1/4<(\ln2)/2\), summing proves (V7) by (F1). The exponential versions hold as well with the volume constant \(b\) in \(K_f\) increased by 4 and \(r\) in the tail factor replaced by \(n_*\). For the increasing case also include \(H/2\) in the first maximum in the last paragraph of §7.10. The extra tail coefficient \(1/4\) fits there since \(1+\sqrt3+1/4<3e^{2/3}\).

For clarity, the additional volume in the moment argument must be charged to \(J\). Let \(R_h\) be the total spectral mass of singletons with \(u_j>1/2\), and \(R_{\rm low}\) the remaining singleton mass. The retained predecessor mass is \(P_*=V-R_h=W+R_{\rm low}\le 2J\), since \(W\le J\) and \(R_{\rm low}\le J\). Also \(P_*\le1\) and \(\Delta+P_*=J+R_{\rm low}\le2J\), so \(D=V+\Delta\le1-P_*+2J\). Hence
\[
 DP_*\le(1-P_*+2J)P_*\le2J,
\]
where the second inequality follows from \((2J-P_*)(1-P_*)\ge0\). The extra \(p\)-charge is at most \(4DP_*\le8J\), and the \(q\)-charge remains at most \(J\). This replaces \(2b+1\) by \(2(b+4)+1\), including missing components with large global pivot probability.

**Why arbitrary signs on repeated regular-gate inputs are a different problem.** A single increasing regular gate on signed literals, allowing at most **two** copies of each original bit, represents exactly the unate functions. Necessity follows by orienting each bit according to its first occurrence. If the second occurrence is opposite, the increase is a favorable swap. Conversely encode each oriented bit by \(10\) for true and \(01\) for false, concatenating blocks in the gate order. Define a regular gate by accepting a word if every prefix count of ones dominates the corresponding prefix count of some fixed accepted codeword, with that same witness throughout. Increasing a sign or moving a one earlier preserves acceptance. Between codewords the resulting order is exactly the coordinatewise order on the original bits, since complete blocks have equal counts. Taking all positive inputs of a monotone function as the witnesses proves sufficiency.

With **three** copies this construction represents every Boolean function. Use \(100\) for true and \(011\) for false. In the first differing block each word has a prefix count strictly larger than the other's at some position. Thus the codewords are pairwise incomparable, and the same upward closure realizes any prescribed signs. A dimension-free bound on this class alone would settle general FEI. For weighted thresholds a repeated literal at a single gate can instead be merged by summing signed weights. This obstruction uses the full regular class.

### 7.12. A negative answer to the endpoint question for spectral supersets

This section is on fair inputs. [Shmalo, *Four equivalent forms of the Fourier entropy-influence conjecture*, §4, p. 3](https://zenodo.org/records/24144341/files/fei-equivalent-forms.pdf?download=1#page=3) explicitly asks whether \(M(f)\le C\mathbf I(f)\) for all signs. The answer is **no**, even on monotone read-once AND/OR trees and, separately, on monotone linear thresholds.

Draw \(S\) from \(P_f\). Given \(S\), draw \(T\supseteq S\) with probabilities proportional to \(P_f(T)s^{|T|-|S|}\), \(0<s\le1\). Put \(M_s(f)=\mathbb E(|T|-|S|)\), \(M=M_1\) and \(\gamma_f(S)=\sum_{T\supseteq S}P_f(T)\). The question concerns the endpoint. The **integrated** criterion in the paper remains valid. Indeed integrating the logarithmic derivative of \(\sum_{T\supseteq S}P_f(T)s^{|T|-|S|}\) gives
\[
  \int_0^1 M_s(f)\,\frac{ds}{s}
    =\sum_{S:P_f(S)>0}P_f(S)\ln(\gamma_f(S)/P_f(S))
    \le(\ln2)H(f).
\]
The conditional mean increases with \(s\), as its derivative with respect to \(\ln s\) is the corresponding conditional variance. Thus a bound on \(H/\mathbf I\) gives a bound of order \(1/(1-s)\) on \(M_s/\mathbf I\). We also show that this rate is sharp on a class already covered by product FEI+.

**Read-once formulas.** Prune constant subtrees, evaluate absorbing gates and suppress neutral children before forming any ratio. For a constant output \(M=D=0\). Otherwise sum only over relevant leaves, so \(D_i>0\) and \(V,D>0\). Write \(D=\mathbf I\), and let \(M^+=M-(1-V)D\), the part from nonempty \(S\). Combine disjoint nonconstant children \(u,v\) by AND or OR, calling the result \(F\). Let \(p,q\) be the respective probabilities of the neutral value, true at AND and false at OR. Then
\[
 \begin{split}
 D_F&=qD_u+pD_v,\\
 M_F^+&=qM_u^++pM_v^+
                 +pq[(1-q)D_u+(1-p)D_v]. \tag{S6}
 \end{split}
\]
To see this use §4.4. The outer probabilities for the masks \(u,v,uv\) are respectively \(q^2 V_u,p^2 V_v,V_u V_v/4\). Given that a child is active in \(S\), its nonempty law is its own spectrum conditioned off zero. In \(T\) that child must stay active, and its conditional law is its own spectrum conditioned on containing the indicated subset. This follows by cancellation of the other factors in §4.4. Averaging the added bits inside already active children thus gives \(qV_u M_u^+/V_u+pV_v M_v^+/V_v\). When only \(v\) is active, \(u\) is added with probability \((V_u V_v/4)/(pV_v)\), and then has mean size \(D_u/V_u\). Multiply by \(p^2V_v\) to obtain the third term \(pq(1-q)D_u\). The other term follows by interchanging the children.

Start with a fair literal. At each level combine two independent copies using AND if the current true probability is at least \(1/2\), otherwise OR. If \(p\) denotes the more probable outcome's probability, the new true probability is \(p^2\) or \(1-p^2\). Thus it stays in \([1/4,3/4]\) by induction. Equation (S6) shows that \(M^+/D\) increases by exactly \(p(1-p)\ge3/16\) at each level. Hence on \(n=2^h\) inputs
\[
                            M/D\ge (3/16)\log n.
\]
The logarithmic order is sharp for read-once AND/OR formulas. By (S6), \(M^+/D\) averages the sum of \(p(1-q)\) on leaf-to-root paths with leaf weights \(D_i/D\), using \(p\) for the path child and \(q\) for its sibling. Now
\(p(1-q)\le\ln((1-pq)/(1-p))=\ln(V_F/(qV_u))\)
by \(\ln x\ge1-1/x\). These logs telescope to \(\ln(V/D_i)\) since \(D_i\) is the product of path sibling probabilities. The average is at most \(\ln(nV/D)\le\ln n\) by Jensen. Thus \(M/D\le1-V+\ln n\).

**Weighted thresholds.** Start with majority on \(N=2^{2d+3}+1\) fair bits. Its influence is \(D_0=N4^{-j}\binom{2j}{j}>2^{d+1}\) for \(j=(N-1)/2\). The central mass is at least \(1/(2\sqrt j)\) by induction from 1, using \((2j+1)/(2j+2)\ge\sqrt{j/(j+1)}\). At each of \(d\) steps attach one fresh literal by AND or OR as above, choosing the old child's more probable answer to be neutral. These are positive thresholds. In zero-one score notation, give the new bit weight \(W\) greater than the full old score range, raising the cutoff by \(W\) for AND and leaving it unchanged for OR. For an old cutoff strictly above the minimum score and at most the maximum, this implements the gate and preserves that convention. In (S6) take \(p\ge1/2,\ q=1/2\), so
\[
  2^{-l}D_0\le D_l\le 2^{-l}D_0+2,\qquad
  M_l^+\ge M_{l-1}^+/2+D_{l-1}/8 .
\]
Iteration yields \(M_d^+\ge d\,2^{-d}D_0/4\), hence \(M_d/D_d\ge d/8\).

**Polynomial growth with just two occurrences.** Take \(m\ge2\) disjoint pairs of fair data bits, \(g\) the AND of the \(m\) pairwise ORs, and \(h\) the AND of all \(2m\) bits. Put \(\tau=4^{-m}\). With an independent fair bit \(z\) and a disjoint monotone read-once formula \(B\) of influence \(D_B\ge8/\tau\), use the monotone read-two formula
\[
                 f=(z\wedge g)\vee(h\wedge B).
\]
It is \(g\) at \(z=1\) and \(h\wedge B\) at the other value since \(h\) implies \(g\). With \(b=\Pr(B=1)\),
\[
 D(f)\le 1+\tfrac12[m(3/4)^{m-1}+4m\tau b+\tau D_B]\le \tau D_B .
\]
Here the first bracket term is at most 2 by consecutive ratios, the second at most 1.

Consider nonempty data masks \(S\) of size \(k\) touching \(l\) pairs, with an even number of doubly selected pairs. Put \(c=3^{m-l}\). Then
\[
 P_f(S)=\tau^2(c+b)^2,\quad
 \gamma_f(S)=2\tau 2^{-k}(c+b),\qquad
 \sum_{T\supseteq S}|T\cap R_B|P_f(T)=\tfrac12\tau 2^{-k} D_B .
\]
Indeed the OR **indicator** of a pair has coefficients \((3,1,1,-1)/4\), its AND indicator \((1,1,1,1)/4\). The even sign gives coefficients \(\tau c,\tau\) for the two data indicators. Average the two sign slices to get the first identity. In the sums of squares requiring a singleton or both bits of a pair, both indicator laws give \(1/8,1/16\) respectively. With no requirement they give \(3/4,1/4\). Multiply over the pairs, and average squared spectra over \(z\) by Parseval. The nonempty sign coefficients of the gated indicator are twice its indicator coefficients. This gives the other two identities, with \(R_B\) the input set of \(B\).

Thus these \(S\)'s alone contribute at least \(\tau^2 D_B\sum_S c/4\) to \(M\). The sum is \((6^m+4^m)/2-3^m\ge6^m/4\), by the two choices of sign on a double selection. Hence \(M/D\ge(3/2)^m/16\). For \(B\) take the complete tree above with \(8m+12\) levels. Its influence multiplies by at least \(\sqrt2\) every two levels, since \(4p\max(p^2,1-p^2)\ge\sqrt2\) for \(1/2\le p\le3/4\), by separating at \(1/\sqrt2\) and using concavity of \(p-p^3\) on the first piece. This meets the requirement with \(2^{8m+12}\) leaves. Thus the growth is polynomial in the total input count, within (U4).

**Concentration of the integral near 1.** Take \(w\ge8,\ b=2^w,\ n=bw\), and let \(g\) be the OR of \(b\) disjoint width-\(w\) ANDs. Use a further disjoint width-\(w\) AND to select parity on the \(n\) data bits with probability \(1/b\), otherwise \(g\). Call the result \(f\). The two-block theorem (F5) applies with the data and selector blocks. Fixing either block produces a constant, an AND up to sign, \(g\), or parity. Thus these functions have a common product FEI+ constant. Also \(D(f)\le2w+n/b+2w/b\le4w\) by the edge probabilities.

Consider masks \(S\) wholly in one group of \(g\) with \(k=|S|\ge w/2\). Write \(a=(1-1/b)^{b-1}\). The product expansion of the ANDs' failure indicators gives
\[
 P_g(S)=4a^2/b^2,\qquad \gamma_g(S)=4a\,2^{-k}/b .
\]
Indeed an unrestricted failure indicator contributes \(1-1/b\) to the summed squares and a constrained one contributes \(2^{-k}/b\). These masks have \(P_f(S)=(1-1/b)^2P_g(S)\), since they are proper data subsets. Their total mass is at least \(2(1-1/b)^{2b}\ge1/8\), by symmetry of binomial sizes and monotonicity of \((1-1/b)^b\) for \(b\ge2\), obtained by differentiating its log.

After summing over selector masks the data spectrum is the mixture of the two spectra, by Parseval. All masks containing **every** data bit therefore contribute at least \(s^{n+w}/b\) to the tilted denominator at \(S\). The others contribute at most \(\gamma_g(S)\le4b^{-3/2}\). For \(s\ge1-1/(16b)\), \((n+w)\ln s\ge-(n+w)/(16b-1)\ge-w/8\), so \(s^{n+w}\ge b^{-1/4}\ge4b^{-1/2}\). Thus the first group has conditional probability at least \(1/2\), and adds at least \(n-w\ge n/2\) bits. Consequently
\[
     M_s(f)/D(f)\ge b/128 \qquad(1-1/(16b)\le s\le1).
\]
In particular the normalized integrals on these shrinking intervals are at least \(1/2048\). The functions \(M_s/D\) need not be uniformly integrable, even inside a class satisfying FEI. No \(L^p([1/2,1])\) bound with \(p>1\) holds there, since the \(p\)-th integral is at least \((b/128)^p/(16b)\).

## 8. Bounded memory and state-dependent block tests

A layered branching program starts in one state. At each layer it has at most \(w\) states. Each nonterminal state tests a sign of some input coordinates and chooses its next state according to the answer. Each terminal state returns a sign. Require disjoint test scopes on every syntactic path. **The order of queries, the choice of blocks and the tests may all depend on the state. Paths may merge.** Width bounds the live states at each layer. No restriction is needed on the number of different outputs of stopped paths.

**Theorem 4.** If every test satisfies product FEI+ with constant \(C\) bits, then the program satisfies product FEI+ with constant
\[
                 \max\{C,17w+13\}+17 .
\]
In particular a width-\(w\) layered read-once branching program with single-bit queries has constant \(17w+30\), including the ordered model. The program itself may be a gate in §4.4. In this section entropy is measured in **nats** and \(L(x)=x^2\ln(1/x^2)\), \(L(0)=0\).

### 8.1. A finite-width martingale lemma

All probability trees here are finite. A real martingale \(M_t\) starts deterministically and runs until a stopping time \(\tau\), staying fixed afterwards. The conditional mean of its next increment given the history is zero. Its *live width* is the maximum number of distinct values at time \(t\) among paths with \(t<\tau\). It places no restriction on values after stopping. Write \(\delta_t=M_{t+1}-M_t\) and \(E=\mathbb E\sum_t\delta_t^2=\mathbb E(M_\tau-M_0)^2\). The equality follows by expanding the square and conditioning on the history before the later increment. The same argument applies to sums between stopping times, using the indicators that a step is in the interval, which are known before that step. Put \(\ln^+ x=\ln\max(1,x)\). Terms of zero energy are always zero.

**Lemma.** For live width at most \(w\),
\[
 \mathbb E\sum_t\delta_t^2\ln^+(E/\delta_t^2)\le K w E,\qquad
 K=2\ln36+2+\ln9 .
 \tag{M1}
\]
Also, with \(N=\mathbb E M_\tau^2\),
\[
 \mathbb E\sum_t\delta_t^2\ln^+(M_t^2/\delta_t^2)
 \le (Kw+\ln4+2/e)E+(2/e)N . \tag{M2}
\]

*Proof of (M1).* Induct on \(w\), the zero-width or zero-energy case being immediate. Translate so \(M_0=0\) and put \(l=\sqrt E\). At each live time let \(b_t=\Pr(t<\tau)\), \(c_t=\mathbb E[M_t\mid t<\tau]\) when \(b_t>0\). Start the center at zero. Use \(c_t\) on live paths, and freeze the center at its last live value at death. Denote the resulting process by \(C_t\), with \(Z_t=M_t-C_t\). Conditional Jensen and martingale orthogonality give \(|c_t|\le l/\sqrt{b_t}\). The expected total movement of the center is bounded by
\[
 \sum_t b_{t+1}|c_{t+1}-c_t|
 \le\sum_t\mathbb E[1_{\{\tau=t+1\}}|M_{t+1}-c_t|]
 \le l+l\sum_t(b_t-b_{t+1})/\sqrt{b_t}\le3l.
\]
Only positive denominators are used. The first inequality follows by splitting the zero expectation of \(1_{\{t<\tau\}}(M_{t+1}-c_t)\) between survivors and deaths. The last sum is bounded by \(\int_0^1 x^{-1/2}\,dx=2\). The same death estimate gives \(\mathbb E|Z_\tau|\le3l\). Paths stopped from the outset contribute zero.

For every \(s>0\) we have
\[
 \mathbb E\sum_t \delta_t^2\,1_{\{|Z_t|\le2s,\ |\delta_t|\le s\}}\le36sl. \tag{M3}
\]
Indeed use the convex function equal to \(z^2\) on \([-3s,3s]\) and its tangent lines outside. It is \(6s\)-Lipschitz. Moving first from \(Z_t\) to \(Z_t+\delta_t\) earns at least the tangent increment, of expectation zero, plus the indicated square on the specified event. Moving the center costs at most \(6s|C_{t+1}-C_t|\). Telescope, use the upper bound \(6s|Z_\tau|\) at termination and the two estimates above.

Partition the live steps into consecutive segments. At \(Z_t=0\) take just that step with radius zero. Otherwise start a segment with radius \(r=|Z_t|\). Continue as long as the path is live, \(Z\) has its initial strict sign and \(0<|Z|\le2r\). The step reaching the first violation belongs to the segment. On each positive-radius segment, conditioned on its starting history, the stopped martingale has live width at most \(w-1\). At every live time in the original tree at least one live value is on the other weak side of \(c_t\), by the definition of the mean. This remains an exclusion from the original support even after conditioning. Segment endpoints are stopping times.

Write \(r_t\) for the segment radius and \(a_t^2=\min(E,r_t^2)\). Split each positive log in (M1) into
\[
 \ln^+\frac{E}{\max(a_t^2,\delta_t^2)}
       + \ln^+\frac{a_t^2}{\delta_t^2}.
\]
For the first part integrate the event that the log exceeds \(u>0\). It requires \(r_t,|\delta_t|<l e^{-u/2}\). Since \(|Z_t|\le2r_t\), (M3) bounds the integrated energy by
\(E\int_0^\infty\min(1,36 e^{-u/2})\,du=(2\ln36+2)E\).

For each possible positive-radius start history let \(P\) denote its probability, \(A\) the conditional expected segment energy, \(a^2=\min(E,r^2)\). These histories need not be mutually exclusive across time. We have \(\sum PA\le E\). By induction the second part costs at most
\[
 K(w-1)E+\sum P A\ln^+(a^2/A).
\]
Here and below histories with \(A=0\) contribute zero. For a segment ending while live, the change in \(Z\) is at least \(r\) in absolute value. If \(d\) is the absolute martingale displacement and \(b\) the total center movement during the segment, then \(a\le d+b\) and \(a^2\le d^2+2lb\), by factoring when \(a>d\). A segment ending at death costs at most \(E\) in this count, once per path. Thus \(\sum P a^2\le E+2l(3l)+E=8E\) by stopped orthogonality. Using \(\ln^+ x\le\ln(1+x)\), concavity with weights \(PA/E\) and any missing mass placed at argument 1 gives \(\sum P A\ln^+(a^2/A)\le E\ln9\). This proves (M1).

*Proof of (M2).* Repeat the segment partition using \(M_t\) itself in place of \(Z_t\), without translating. Zero-radius steps need no estimate. On each other segment \(|M_t|\le2r\). With the same notation the cost is at most \((Kw+\ln4)E+\sum P A\ln^+(r^2/A)\) by (M1) on the segments, this time retaining width \(w\). The last sum is at most \(\sum P r^2/e\) by maximizing \(x\ln(1/x)\). Each segment ending live has \(r\le d\), and each ending at death has \(r\le d+|M_\tau|\). Therefore \(\sum P r^2\le2E+2N\). This proves (M2). \(\square\)

### 8.2. Stopping at the first queried part of a mask

Allow real labels \(g\) on the terminal states. At a node \(v\) with test \(T_v\) on \(R_v\), let \(g_+,g_-\) be the two answer functions on future inputs, extended to the full cube by ignoring unused coordinates. Put
\[
 a=(g_++g_-)/2,\quad d=(g_+-g_-)/2,\quad
 g_v=a+dT_v,\quad \sigma_v=\mathbb E d^2,\quad
 \pi_v=\Pr(\text{reach }v),\quad V_v=\operatorname{Var}T_v.
\]
Use \(g_v\) for the function starting at \(v\), in particular \(g_{\rm root}=g\). Future functions ignore all current and previous scopes by the path condition. This holds for **every** history reaching the state, including histories that used different inputs. Hence, at any fixed history, the current and future query inputs have their original product law. Terminating early is allowed.

Write \(D_b=\sum_v\pi_v \sigma_v V_v\), summing over nonterminal states with their layer indices. Then
\[
                  D(g)=\sum_v\pi_v \sigma_v D(T_v),
    \qquad D(g)-D_b=\sum_v\pi_v\sigma_v\Delta(T_v).
\]
Indeed for bit \(i\) the events of reaching nodes that query \(i\) are disjoint and independent of \(i\). There \(d_i g=d\,d_i T_v\) with independent factors, and outside these events \(d_i g=0\). This proves the identities by conditioning and summing. The final state is unique on any path even when a test is constant.

For a fixed mask \(S\) track \(Ug_v(S)\) along the random computation. Stop **at entry** to the first node with \(S\cap R_v\ne\varnothing\), or at a terminal state if it comes first. The stopped sequence is a martingale of live width at most \(w\). Indeed, before stopping put \(Y=Ug_{\rm child}(S)=a_S+d_S' T_v\), where \(a_S=Ua(S),\ d_S'=Ud(S)\) are normalized coefficients on the other inputs. Then
\[
 x=Ug_v(S)=\mathbb E Y,\qquad
 Ug_v(S\cup A)=d_S' UT_v(A)
       \quad(\varnothing\ne A\subseteq R_v).
\]
If an earlier query touched \(S\), the state function ignores at least one bit of \(S\), so its coefficient and the later coefficients extending this \(S\) are zero. In particular any **nonzero** coefficient stopped at \(v\) has avoided all earlier scopes. A stopped coefficient on a nonempty mask at a leaf is zero.

Let \(c=C\ln2\). The one-step entropy inequality with \(\delta=Y-x\) is
\[
 L(x)+V_v L(d_S')+(d_S')^2\mathcal H^+_{\rm nat}(T_v)-\mathbb E L(Y)
 \le c(d_S')^2\Delta(T_v)+(3+\ln16)\mathbb E\delta^2+
 \mathbb E[\delta^2\ln^+(x^2/\delta^2)]. \tag{M5}
\]
Indeed \(L(ab)=a^2 L(b)+b^2 L(a)\) by expansion, including zeros. The second and third terms on the left sum \(\nu_A L(Ug_v(S\cup A))\) over nonempty \(A\). For the other terms use the tangent error calculation of §7.1, now at \(x+\delta\). It gives \(L(x)-\mathbb E L(Y)\le\mathbb E\delta^2[3+\ln(|x|+|\delta|)^2]\), with the bracket inside the expectation. Since \(\mathbb E\delta^2=V_v(d_S')^2\), adding \(V_vL(d_S')\) subtracts \(\ln(d_S')^2\) inside the bracket. Use \(|\delta|\le2|d_S'|\) to bound the remaining squared ratio by \(16\max(1,x^2/\delta^2)\). A constant test or zero slope gives zero increase. The inequality is unchanged by subtracting a fixed scalar from both \(x\) and \(Y\) and using the shifted \(x\) on its right.

Sum (M5) over live steps for each \(S\), with weight \(\nu_S\), averaging over histories. Each stopped nonempty coefficient \(Ug_v(H)\) contributes once with a minus sign at stopping and once with a plus sign from the expansion at \(S=H\setminus R_v,\ A=H\cap R_v\). The empty mask ends at \(g\). By Parseval the total terminal squared norms are \(N(g)+D_b\), \(N(g)=\mathbb E g^2\). In fact at \(v\) the nonempty stopped masks have total squared mass \(\pi_v V_v\sum_S \nu_S(d_S')^2=\pi_v V_v\sigma_v\), with zero terms allowed for earlier hits. The starting norms sum to \(N(g)\), so the total energy is \(D_b\). The tester deficit terms sum to \(c[D(g)-D_b]\) by the same Parseval identity. Applying (M2) gives, with \(B_w=Kw+3+\ln64+4/e\),
\[
 \sum_S\nu_S L(Ug(S))\le\mathbb E L(g)
        +c[D(g)-D_b]+B_wD_b+(2/e)N(g). \tag{M4}
\]

### 8.3. Removing the cost of the linear part

Return to sign output \(f\). Use just the **nonempty** mask martingales, shifting the one for \(\{i\}\) by subtracting \(b_i\), the nearest integer to \(a_i\) from §1. The energy does not change under a shift. The sum of the energies now equals
\[
 E_*=D_b-V\ge0,
\]
because the empty martingale had energy \(V=\operatorname{Var}f\). The starting squared norms sum to \(W+\sum_i v_i(a_i-b_i)^2\le W+J\). The terminal norms therefore sum to at most \(E_*+W+J\). The initial entropies include all higher-level costs and only nonnegative extra singletons \(v_i L(a_i-b_i)\). The actual singleton cost is at most \(2J\) nats.

In the cancellation above, exactly the terms with \(H\subseteq R_v\) no longer have an emitting smaller mask. All stopped singleton values, including those at leaves, also carry their shifts. We bound these remaining terminal costs explicitly.

* A singleton's unshifted final value is the conditional mean of \(d_i f\) at its stopping history. This holds also on reaching a leaf before a query of \(i\), where the derivative vanishes. Since \(L(t)\le (2/e)|t|\) by maximizing \(2s\ln(1/s)\), and \(d_i f-b_i\) is integral, these terms cost at most \((2/e)\sum_i v_i\mathbb E(d_i f-b_i)^2\le(4/e)J\).
* At a node \(v\), for \(|A|\ge2,\ A\subseteq R_v\), the terminal value is \(\bar d UT_v(A)\), \(\bar d=\mathbb E d\). The weighted sum of its costs is at most
\[
 c\,\bar d^2\Delta(T_v)+L(\bar d)\sum_{|A|\ge2}P_{T_v}(A)
 \le c\,\bar d^2\Delta(T_v)+\operatorname{Var}(d)D(T_v).
\]
Indeed \(d\in\{0,\pm1\}\), so \(L(\bar d)\le2(|\bar d|-\bar d^2)\le2\operatorname{Var}(d)\) and the displayed mass is at most \(D(T_v)/2\). The first term restores exactly the missing empty-mask tester charge in the **upper bound** (M5). For each \(i\in R_v\) the conditional variance of \(d_i f=d\,d_i T_v\) is at least \(\operatorname{Var}(d)\mathbb E(d_i T_v)^2\) by independence. Total variance applied to the disjoint reach events for \(i\), then summation, gives \(\sum_v\pi_v\operatorname{Var}(d)D(T_v)\le J\).

Combining with (M2) gives
\[
 (\ln2)\mathcal H^+(f)\le c(\Delta-E_*)+B_w E_*+
     (3+4/e)J+(2/e)(W+J).
\]
Now \(0\le E_*\le\Delta\), \(W\le\Delta,\ J\le2\Delta\), and \(K/\ln2<17,\ (3+\ln64+4/e)/\ln2<13,\ (6+14/e)/\ln2<17\). This proves Theorem 4.

## 9. A logarithmic bound for programs of unrestricted width

Use the path condition of Theorem 4, now with at most \(r\) test nodes containing any one coordinate in the whole directed acyclic graph. A node reached by several paths counts once. No bound on width, depth or number of paths is imposed. A topological order puts predecessors before successors. Empty tests and early exits are harmless.

**Read-\(r\) program theorem.** Write \(s=\log r\). With single-bit tests a product FEI+ constant is
\[
           \min\{42+5s,\ 36+4s+4\log(8+s)\}. \tag{G1}
\]
For arbitrary block tests each satisfying fair FEI+ with constant \(C\) under all restrictions, a product FEI+ constant is
\[
           C+\min\{62+5s,\ 55+4s+4\log(8+s)\}. \tag{G2}
\]
For example, a test may be an arbitrary-depth formula of Theorem 1 or a bounded-overlap list from §5.4. The maximum test constant suffices even for different classes at different states. The proof counts occurrences on the graph itself.

### 9.1. A weighted martingale estimate

Work first on fair input bits. Put
\[
  0<x\le1/5,\quad p=(3+x)/2,\quad \alpha=3-p,\quad
  K=\frac{4^{2-p}6^{p-1}+6\cdot2^{2\alpha-p}}{1-2^{-x}},
  \qquad K_{\rm bit}=\frac4{1-2^{-x}}.
\]
For any program with **indicator** output of mean \(\epsilon\), write \(a_v\) for the conditional mean of the answer at a reached node \(v\), \(d_v=(a_+-a_-)/2\) for the difference of the two child means divided by two, \(\pi_v\) for the reach probability, and \(V_v\) for the test variance. These scalars depend only on the node by the path condition. We claim
\[
         \sum_v\pi_v^\alpha V_v^\alpha |d_v|^p
             \le K\epsilon^\alpha \tag{G3}
\]
with \(K_{\rm bit}\) in place of \(K\) for bit tests.

The conditional means form a martingale \(M\in[0,1]\). Process nodes in topological order, with paths waiting at their next node until it is processed. Take two independent copies \(M,M'\). The function
\(\min(a,b,ab/c)\) is concave in each argument separately for \(c>0\), as a minimum of affine functions. Its expected value can only decrease by conditional Jensen using independent transitions. At an update with both copies at the same \(v,\ a_v\ge c\), the current value is \(a_v\). Afterwards its expectation is at most that of the minimum of the two new values, \(a_v-V_v|d_v|/2\), by the two-point distribution. Nonnegativity and the initial value at most \(\epsilon^2/c\) give
\[
           \sum_{a_v\ge c}\pi_v^2 V_v|d_v|\le2\epsilon^2/c.
\]
Also \(\sum_{\max(a_v,|d_v|)\le t}\pi_v V_v d_v^2\le6t\epsilon\). Apply Jensen to the convex function equal to \(a^2\) up to \(3t\) and its tangent thereafter. All moves counted here stay in that interval, so earn their exact conditional variance. Its final expectation is at most \(6t\epsilon\).

Split into bins \(t/2<\max(a_v,|d_v|)\le t,\ t=2^{-j},\ j\ge0\). On the part \(a_v\ge |d_v|\), Hölder bounds (G3) in the bin by
\[
 (4\epsilon^2/t)^{2-p}(6t\epsilon)^{p-1}
       =4^{2-p}6^{p-1}\epsilon^\alpha t^x ,
\]
using \(V_v^\alpha\le V_v\). On the other part \(\pi_v V_v|d_v|\le2\pi_v a_v\le2\epsilon\), since for a test with positive probability \(q\), \(V_v|d_v|=2q(1-q)|a_+-a_-|\le2a_v\). Divide each summand by \(\pi_v V_v d_v^2\) when nonzero. The ratio is
\((\pi_v V_v|d_v|)^{\alpha-1}|d_v|^{x-1}\le(2\epsilon)^{\alpha-1}(t/2)^{x-1}\).
Multiplying by the energy bound gives \(6\cdot2^{2\alpha-p}\epsilon^\alpha t^x\). For bit tests \(|d_v|\le a_v\), and the children have means at most \(2t\). Only the first estimate is needed and the 6 becomes 4. Summing \(t^x\) proves (G3). Zero moves contribute zero.

### 9.2. Expansion in selected nodes

Use (T3) on fair signs with the indicated \(p\), modifying all nonempty coefficients. Zero coefficients stay zero. The same identity applies to any scalar terminal labels. In particular the transformed reach event \(R_v^z\) is computed by returning 1 at \(v\) and 0 if it is missed.

Iterate (T3) on the reach event in each summand, always moving to strictly earlier nodes. A term with mask \(S\ne\varnothing\) now consists of an ordered sequence of selected nodes with nonempty masks \(B\) from them, the product of their modified coefficients and the successive scalar differences, and a final constant reach probability. Along such a sequence the chosen nodes occur on one path. Their scopes are disjoint, and the masks partition \(S\). There are at most \(r^{|S|}\) terms at \(S\). Assign each bit to one of its possible nodes. This determines all selected nodes, their order by the fixed topological order, their masks and all the intervening factors. The intervening path sums have already been taken in the scalar conditional means of the successive reach events. Thus merging costs no factor for the number of unselected paths.

On \(\Re z=1\), the \(p\)-powers of the absolute modified coefficients of each test are exactly its original masses \(P_{T_v}(B)\). For \(j\ge1\),
\[
             \sum_{|B|=j}P_{T_v}(B)\le\sqrt2\,3^j V_v^\alpha . \tag{G4}
\]
Indeed for an event of fair probability \(t\), its indicator \(e\) satisfies \(\sum_B3^{-|B|}P_e(B)\le t^{3/2}\) by §7.6 at exponent \(4/3\). Take the rarer answer, \(t\le1/2\). Nonempty test masses are four times the indicator masses and \(V_v\ge2t\), so \(4t^{3/2}\le\sqrt2 V_v^\alpha\). For a single-bit test only \(j=1\) occurs with mass one.

For an indicator output, before adding terms at identical masks, the sum of the absolute \(p\)-powers of all size-\(k\) terms is bounded by
\[
       G^k\epsilon^\alpha,\qquad
       G\ge3+3\sqrt2 K,\qquad G\ge K_{\rm bit}\ \text{instead for bits}. \tag{G5}
\]
At \(k=0\) use \(\epsilon^p\le\epsilon^\alpha\). For \(k>0\) apply induction to the earlier reach events, of means \(\pi_v\). Equations (G3)–(G4) give the multiplier \(K\sqrt2\sum_{j\ge1}(3/G)^j\le1\) after extracting \(G^k\epsilon^\alpha\). For bit tests use \(K_{\rm bit}/G\). This proves (G5).

### 9.3. Returning to the sign output

For \(f\) and \(k\ge1\), use (G5) on the reach events in the outermost expansion. The pre-addition sum is at most \(DG^{k-1}\). Indeed each last-node mask has size at least 1, and
\[
 \sum_v \pi_v^\alpha |d_v|^p V_v\le
 \sum_v\pi_v\sigma_v V_v\le D
\]
by (T2) and \(|d_v|\le\sigma_v\le1\) for the sign output. Adding terms by Hölder costs \(r^{(p-1)k}\), at most \(r^{2(p-1)(k-1)}\) if \(k\ge2\). At singletons the total after addition is at most \(D\) directly. Indeed the only terms are \(\pi_v d_v\widehat T_v^z(i)\), whose absolute values sum over occurrences of \(i\) to at most \(D_i(f)\le1\), using \(|\widehat T_v(i)|\le D_i(T_v)\) on fair signs and (T2). Raise this sum to power \(p\) and sum over \(i\). Thus with \(\lambda=1/(2G r^{2(p-1)})\), the geometric series gives
\[
      \sum_{S\ne0}\lambda^{k-1}|A_S(z)|^p\le 2D
                                      \qquad(\Re z=1). \tag{G6}
\]

Assume \(\Delta>0\). Use (E) and induction on restrictions for any \(\rho_i\ge1/4096\), since §4 verifies that threshold at constant 21 and all target constants exceed 21. Otherwise \(V\le(4097/4095)\Delta\) since \(D\le4096J/4095\). The increasing function \(v\log(2+2/v)\) on \(v>0\) gives \(V\log(2D/V)\le2(4097/4095)\Delta\). Apply (T4) with \(M=2D\). The tester cost is at most \(C\Delta\) by §6.1 and the remaining fair coefficient is at most
\[
        \frac4{1-x}\left[\log(2G)+2(4097/4095)+(1+x)s\right].
\]
The bound holds on all restrictions by induction since fixing inputs preserves the program conditions. Transfer by (F1) costs an additional \(17/8\).

For \(x=1/9\), \(G=54\) for bits and \(G=1170\) in general suffice by §12. These give the first bounds. Alternatively take \(y=8+s,\ x=1/y\). The chord of \(1-2^{-x}\) gives \(1-2^{-x}\ge x/2\). Since \(4^{2-p}6^{p-1}\le6,\ 6\cdot2^{2\alpha-p}\le6\cdot 2^{3/2}\), we may take \(G=gy,\ g=8\) or \(200\), respectively. With \(B=\log(2g)+2(4097/4095)\) the fair coefficient becomes
\[
   4s+4\log y+4B+
        \frac{4\log y+4B+8s}{y-1}.
\]
The fraction is at most 9 since \(4\log y\le y+4\) by the tangent at 8 and \(4B\le51\). Adding \(17/8\) proves the second bounds.

### 9.4. Repeated inputs on one path

There is a direct extension to actual repeated queries. At the entrance to a test node take the intersection of the variables in any strict ancestor's scope (union over ancestors) with all variables in the current or any descendant scope. Let \(b\) bound the size of this intersection at every node. The same definition at a terminal node gives the empty set. Drop the path-disjointness assumption but keep the bound \(r\) on the number of nodes whose scopes contain any variable. Then (G2) applies with \(r\) replaced by \(r\,12^b\). In the single-bit model (G1) applies with \(r\,3^b\).

Indeed index copies of a node by the partial assignment of previously read values in that intersection, with three possibilities per bit including unknown. This requires at most \(3^b\) copies. For a bit query, follow its known answer if available and otherwise query it. For a block, first query any as yet unknown coordinates of this scope which occur again below it. These lie in the union of the two successor intersections, of size at most \(2b\). Use a binary tree for these preliminary queries and then the original test with all known values fixed. For each bit there are at most \(2^{2b}\) query nodes per entrance copy, counting only nodes containing that bit. A preliminary query is a literal and costs zero corrected entropy. Pass the known values needed by the successor to its entrance copy. All omitted values are either unqueried or have no further use. This invariant holds on every syntactic path from the start. In particular no transformed path can query a bit twice. The construction preserves the output and proves the asserted multiplicities.

For a formula whose short-circuit evaluation has at most \(b\) names on both sides of any cut of the leaf order, one has the same entrance bound. In the signed AND/OR case §7.9 already handles arbitrary such cuts. The program construction here also permits unrelated tests and merging histories.

## 10. Ceilings for the affine plane AG(2,3) with offsetting edge means

Here the original signs are fair. The symbol \(H_0\) in this section denotes the seed entropy. For a balanced sign \(G\) with \(I=\mathbf I(G)>1\), disjoint balanced iteration has influence \(I^t\) and entropy \(H(G)(1+I+\cdots+I^{t-1})\) by §4.4. Thus \(H(G)/(I-1)\) is a lower bound for the universal ordinary FEI constant. Balance forces \(I\ge1\). Equality forces a linear function and then a signed dictator, since in its square every pairwise product of distinct coefficients must vanish.

**Theorem 5.** The following bounds hold for the affine-plane operation defined below, including heterogeneous gadgets and arbitrary sharing of their auxiliary inputs across edges. For each row, if every input gadget satisfies \(\mathcal H^+(G_i)\le C\Delta(G_i)\) on fair signs, so does the result, strictly at the operation.

| Condition at this operation | \(C\) in bits |
|---|---:|
| Each gadget balanced | \(6.521851213013\) |
| The nine means sum to zero | \(6.52185121313\) |
| No condition on the means | \(6.521851272\) |

In the last row this propagates through **arbitrary sequences of unbalanced operations**, including later cancellations. In any row one can start with constants and signed dictators, or any fair-input gadgets on at most four variables, the latter verified exhaustively with constant \(6.3\). One may include negations, input sign changes and permutations, and disjoint substitution into previously certified outer functions when the substituted children are balanced, by §4.4. For a balanced result the conclusion is \(H\le C(I-1)\). The first row sharpens the Phase 1 ceiling \(6.521855818562\). The sufficient child bound matters. A ceiling covering arbitrary outside children without any assumption would itself imply a universal FEI upper bound. Indeed \(z f(x)\) for a fresh fair sign shifts every support by \(z\), preserves entropy and adds one to influence. A violating ordinary ratio would give a balanced violating ratio, whose positive surplus \(H-C(I-1)\) grows without bound on iteration and can be put on an edge independent of its designated input.

### 10.1. Exact local identities

The seed is due to [Numaro](https://doi.org/10.5281/zenodo.21497769). Use the [Vats affine-plane core](https://raw.githubusercontent.com/jagritvats/fei-c71-record/main/paper.tex). Index the nine signs by \(i=(a,b)\in\mathbb F_3^2\) in order \(3a+b\). The ternary label \(L_0\) is \(+1\) if a row or column is all positive, \(-1\) if a line of slope \(1\) or \(-1\) is all negative, and zero otherwise. Opposite certificates intersect. For \(i=(a,b)\), let \(u_i\) have positive set \(\{(c,d):c\ne a,\ d\ne b\}\), let \(v'_i\) add \(i\), and set \(E_i=1_{\{u_i,v'_i\}}\). Enumerating the 512 assignments gives 247 of each sign and exactly these 18 zero points. The eight neighbors of each endpoint other than its mate have four fixed signs of each kind. Write
\[
 A_S=256\widehat L_0(S),\quad B_{Si}=256\widehat{X_i E_i}(S),\quad C_{Si}=256\widehat E_i(S).
\]
Here \(C\) with subscripts or in a matrix product denotes the matrix. Each entry is half an integer Walsh sum. In each row and column position exactly one of \(B_{Si},C_{Si}\) is nonzero and is a sign, according as \(i\in S\) or \(i\notin S\).

The base \(F_0=L_0+\sum E_iY_i\) uses fresh independent signs. Its coefficients are \(A_S/256\) and \(C_{Si}/256\) with auxiliary mask \(\{Y_i\}\), all others zero. A full 18-bit transform and an edge count give 2770 nonzeros, \(I_0=261/128\), and \(6.776605309005978082519790221891<H_0<6.776605309005978082519790221892\) for the base entropy.

Now use \(F=L_0+\sum_i E_iG_i(X_i,z)\), where the auxiliary pool \(z\) is independent of the core. Within a gadget the auxiliary variables are distinct. Set \(\mu_i'=\mathbb E G_i,\ \theta_i=\widehat G_i(\{X_i\})\), and in this section denote the vector of gadget means by \(\mu\). The two conditional means \(\mu_i'\pm\theta_i\) lie in \([-1,1]\), so \(|\mu_i'|+|\theta_i|\le1\). Write \(T=\sum\mu_i'\), \(Y=A+B\theta+C\mu\). Then
\[
 \mathbb EF=T/256,\quad
 I(F)=I_0+\tfrac1{256}\sum_i(I(G_i)-1).
\]
Indeed the edge event leaves its designated sign fair. At each endpoint the total number of outward disagreements is four for either output. Internal flips and auxiliary flips on each edge contribute \(I(G_i)/256\). This argument counts outward edges in both directions in the full influence and is unaffected by sharing.

Sharing can only lower entropy here. For a fixed nonempty auxiliary support, the coefficient as a function of the core is a linear combination of the 18 orthogonal functions \(E_i,X_i E_i\), of equal squared norm \(1/256\). Each has a flat spectrum on a half of the 512 masks. Split the auxiliary pool into private copies, one per gadget. In the disjoint version the terms from different gadgets have distinct auxiliary labels, and the two terms from one gadget have disjoint core spectra. Group these labels by the original shared support. There is no collision within one gadget. In a group of positive total mass let \(p\) be the vector of normalized squared amplitudes. Orthogonality preserves the group mass. The disjoint conditional entropy is \(8+H(p)\). If \(\max p\le1/2\), this is at least 9, the maximal shared entropy. Otherwise the shared mass fraction outside the dominant half is at most \(1-\max p\), by projecting the remaining orthogonal terms there. Splitting into halves bounds conditional entropy by \(8+h_2(1-\max p)\le8+H(p)\), where \(h_2\) is binary entropy, increasing up to \(1/2\) by differentiation. Grouping adds the conditional entropies with their mass weights by expansion of the log, and the bound \(\log d\) on \(d\) outcomes follows by concavity. The auxiliary-empty sector does not change.

Let \(P_*(x)=x^2\log(1/x^2)\), \(P_*(0)=0\), and denote a proposed scalar constant by \(c\). Each private nonempty-data coefficient \(a\) produces 256 coefficients of magnitude \(|a|/256\). The core-only coefficients are \(Y_S/256\). The part of entropy proportional to 16 is \(16(1-T^2/65536)\) after omitting the global constant term. Subtracting the base, using the influence identity and grouping the child surpluses gives
\[
 \begin{split}
 \mathcal H^+(F)-c\Delta(F)
 &\le H_0-c(I_0-1)
   +\frac1{256}\sum_i[\mathcal H^+(G_i)-c\Delta(G_i)]
   +\frac{M_c}{65536},\\
 M_c&=\sum_{S\ne\varnothing}[P_*(Y_S)-P_*(A_S)]
       -256\sum_iP_*(\theta_i)+256c\|\mu\|^2-(16+c)T^2 .
 \end{split} \tag{AG1}
\]
Equality holds with private data. In particular no \(P_*(\mu_i')\) is lost or charged twice.

### 10.2. Continuous certificate for the bonus

[Vats](https://raw.githubusercontent.com/jagritvats/fei-c71-record/main/paper.tex) already reports the common-parameter optimum near \(0.002713295442244\) with ceiling \(6.5218512130128777\ldots\). Here we allow heterogeneous parameters, shared data and nonzero means. The following finite matrix calculation is given with its verification algorithm to specify all rounding and exhaustiveness. It bounds the full continuous region of allowable parameters. Set \(s=\|\theta\|^2+\|\mu\|^2\) and \(t_0=0.002713295442244\) exactly. Write \(X=A+tB\mathbf1\), \(x=B(\theta-t\mathbf1)+C\mu\). Use \(t=t_0\) for \(s\le1/225\) and \(t=0\) otherwise. Assume \(|x_S|\le R\) as in the table below. This follows from \(|(B\theta+C\mu)_S|\le\min(9,3\sqrt{s})\) by the row pattern and the gadget constraint, and \(1/5+9t_0<9/40\).

For \(a=X_S\ne0\),
\[
 P_*(a+x)-P_*(a)\le P_*'(a)x-D_a x^2,\quad
 D_a=\log a^2+g(\max(-2,-R/|a|)),\quad
 g(z)=\frac{(1+z)^2\log(1+z)^2-2Lz}{z^2}.
\]
The continuous value at zero is \(3L\). The identity with \(g(x/a)\) is obtained by expansion. The global minimum is \(g(-2)=L\), by the tangent to the concave function \(u\log(1/u)\) at 1. On \([-2,\infty)\) the function increases. Its derivative has the sign of \((y^2-1-y\ln y^2)/z^3\), \(y=1+z\). The numerator is nonpositive on \([-1,0]\) and increasing on \(y>0\) by \(y-1-\ln y\ge0\), vanishing at 1. Use continuous limits. At a nonempty zero row, take the tangent in \(x^2\) at \(2^{-j}\), giving \(P_*(x)\le(j-L)x^2+L2^{-j}\). There are 45 such rows for either center.

Here are the exact tests used. Form a diagonal matrix with weights \(D_a\) as above, \(L-j\) on the nonempty zero rows, and zero at the empty row. Call it \(D_0\). Round each nonzero-row lower bound down before summation. Form the block matrix
\[
 \begin{pmatrix}
 B^\top D_0 B+\lambda I & B^\top D_0 C\\
 C^\top D_0 B & C^\top D_0 C-256cI+(16+c)\mathbf1\mathbf1^\top
 \end{pmatrix},
 \qquad
 \lambda=\begin{cases}256(\log225-3L)&t=t_0,\\0&t=0.\end{cases}
\]
For \(t=t_0\), the added curvature is valid for \(-256P_*(\theta_i)\) on \([-1/15,1/15]\) by its second derivative, using continuity of the first derivative at zero. Use the largest of the three constants for \(c\) in this matrix since decreasing \(c\) can only increase the form by Cauchy–Schwarz.

| Allowed means | Range of \(s\) | \(R\) | \(j\) | \(\alpha\) | \(b\) |
|---|---|---:|---:|---:|---:|
| zero | \([0,1/225]\) | \(9/40\) | 50 | 0 | 0 |
| sum zero | \([0,1/225]\) | \(9/40\) | 23 | 0 | 0 |
| all | \([0,1/225]\) | \(9/40\) | 14 | 0 | 0 |
| all | \((1/225,1/9]\) | 1 | 11 | 45 | 1000 |
| all | \((1/9,1]\) | 3 | 3 | 150 | 1000 |
| all | \((1,9]\) | 9 | 1 | 50 | 1000 |

For each row the form at \((z,\mu)\) is at least \((b+\alpha)\|z\|^2+\alpha\|\mu\|^2\) on the indicated subspace. To verify, loop over the 512 Walsh masks to form the three blocks. Each diagonal block has constant diagonal \(a\) and constant off-diagonal \(d\), hence eigenvalues \(a+8d,a-d\) on the constant and perpendicular subspaces respectively. The mixed block is \(yD\) with \(D\) zero on the diagonal, \(+1\) for distinct cells sharing a row or column and \(-1\) otherwise. Direct multiplication gives \(D\mathbf1=0,\ D^2=9I-\mathbf1\mathbf1^\top\). Subtract \(b+\alpha,\alpha\) in the two diagonal blocks. The verifier checks the remaining eigenvalues on the allowed directions are nonnegative, and when the perpendicular mean part is allowed, that the two perpendicular eigenvalues have product at least \(9y^2\). Completing the square proves the comparison.

In the small range the value at \((t_0\mathbf1,0)\) lies strictly between \(0.37467030\) and \(0.37467032\). Each linear coefficient in the Taylor bound has magnitude below \(10^{-11}\), by the same 512-row summation, using \(P_*'(x)=-2x(\log x^2+L)\) at nonzero \(x\). The sum of the 18 absolute displacements is below 18. Hence
\[
 M_c\le M_c(t_0\mathbf1,0)+10^{-9}+45L2^{-j}.
\]
In each larger range the linear coefficient of every \(\theta_i\) is between 32 and 33 and each mean coefficient is zero (the signed sums cancel within each absolute \(A\)-level). Thus
\[
 M_c\le 45L2^{-j}-\alpha s+9\max_{0\le x\le1}
 [33x-1000x^2-256P_*(x)] < 45L2^{-j}-\alpha s+1/2.
\]
For \(x\ge1/8\) the bracket is nonpositive. Otherwise the negative entropy term is concave since \(\log(1/x^2)\ge6>3L\). At \(x_0=1/300\) the bracket \(b_0(x)\) is bounded everywhere on this smaller interval by its tangent minus \(1000(x-x_0)^2\). The maximum is at most \(b_0(x_0)+b_0'(x_0)^2/4000<1/18\).

In each row, substitution of the outward upper bound gives \(H_0+M_c/65536<c(I_0-1)\) at the corresponding claimed constant. For the last three rows even the smallest constant works. This proves Theorem 5 from (AG1). The small-range center is just an expansion point. No existence of a gadget with that correlation is presumed.

### 10.3. Benchmark replay and alternative cores

The verifier reproduces the [Vats](https://raw.githubusercontent.com/jagritvats/fei-c71-record/main/paper.tex) finite construction from the seed. For a balanced monotone gate the singleton coefficient equals the influence because its derivative is zero or one. Replacing just that input by another balanced gate multiplies the designated coefficients and adds the inner entropy and deficit weighted by that influence. Thus a four-copy chain with designated influence \(p\) multiplies entropy and deficit by \(S(p)=1+p+p^2+p^3\) and gives bottom coefficient \(p^4\). The core is monotone including its free edges by direct neighbor verification, so monotone injections preserve this property. Start with the four-copy seed chain \(Q_0\), \(p=57/256\). Given bottom coefficient \(t\), inject private copies on all edges and take a four-copy chain of the result. The new core coefficient is \(p=(57+t)/256\) from \(A,B\). For \(D=I(Q)-1\), \(H=H(Q)\) the updates are
\[
 D'=S(p)(I_0-1+9D/256),\quad
 H'=S(p)(H_0+M_c(t\mathbf1,0)/65536+9H/256),\quad t'=p^4.
\]
There are \(36n-3\) new inputs from \(n\), starting with 69. The rounded-out recurrence verifies the stated \(Q_{20}\) lower benchmark, independently of any limiting calculation.

Two other searches were exhaustive in their specified families.

* For balanced symmetric signs on at most 20 bits, fix the value at weight 0 up to negation. Enumerate sets of positive levels whose binomial sizes sum to half the cube. For each, the signed multiplicity of inputs of weight \(j\) at Fourier level \(k\) is \([z^j](1-z)^k(1+z)^{n-k}\), by choosing negative bits inside and outside the support. All 1051 candidates give \(H\le4(I-1)\), with equality for majority on three bits.
* On the nine-bit grid take **all** ternary cores invariant under row and column permutations and transposition. Require equal numbers of positive and negative fixed points. Require the holes to induce isolated vertices and isolated edges, each component receiving a private fresh fair sign, with at most eleven components, giving at most 20 total inputs. No monotonicity or certificate assumption is imposed. There are 26 input orbits. Enumerate zero orbits of total size at most 22, check the induced degrees, and match the two halves of the remaining orbit list by total positive size, fixing one sign up to negation. This gives 1,544,688 candidates. By transitivity, one core direction suffices for influence. Count both directed fixed disagreements, half of directed fixed-to-hole or hole-to-fixed edges, and add hole mass for auxiliary influence. A singleton hole contributes \(18/512\) entropy, an edge \(32/512\), by their flat spectra. The core-only sector contributes at most \(9+L/e<10\) by normalizing its mass. This prunes candidates whose resulting upper bound is below \(6(I-1)\). For the remaining 658, transform the orbit indicators on representative masks and sum using orbit multiplicities. Exactly two have the same multiset of absolute coefficients and the same influence as the seed. All others have ratio below \(6.403\).

Neither search establishes anything about arbitrary 20-bit functions.

## 11. Adversarial referee audit log

### 11.1. Reconstructing the Phase 1 implication

I found no fatal gap in the original product argument. The checks below use the original **inclusive rare-probability** ranks \(r_i^{\rm old}\), distinct from the **exclusive sign-variance** ranks of §3. They record where normalization, strict cutoffs and quantifiers enter.

* **Differences and integer remainder.** The one-bit calculation in §1 is conditional on every other bit. Iterating proves the exact identity, including \(S=\varnothing\). Each half-difference preserves the absolute bound 1 even for nonmonotone signs. Ties at \(a_i=\pm1/2\) permit either nearest integer, and a tie in the parity lattice permits either neighbor. Section 1 bounds the normalized coefficients of the remainder separately at levels zero, one and higher. Hence dropping a summand is legitimate. Zero-variance signs are removed before any division, including at a gate with no remaining arguments. If \(N=0\) the function vanishes on the reduced cube. A biased literal has zero corrected entropy and zero deficit.
* **Maximal bound, original Lemma 2.** Use the argument of §4.1 with every \(l_i\) replaced by 1, slope \((\ln2)/16\), drift \(16p_i\). For any starting value \(s\) the up part of the integral is zero at \(Z_i=0\), at most \(2\psi(s)\) at \(Z_i=1\). At every point of the down part the argument is at least \(s-8\), so the integrand is at least \(2^{-1/2}\psi(s)\ge\psi(s)/2\). This handles starting or ending below, at or above zero, both types of crossing and \(p_i=1/2\). The net increment is at most \((2Z_i-8p_i)\psi_i\). The initial primitive is \(16L<32\). Its difference to a maximizing prefix is exactly the maximum, including an empty prefix. With the notation of §4.1 the two telescopes give \(\mathbb E h^2 T\le2P_*\), \(8Q_*\le32N+2P_*\). Conditional on all other bits, \(\psi_i\) is fixed. With \(y=2\), the variance term is exactly bounded by \(2D_i(h)\), using the rare-indicator formula of §1. Thus \(P_*\le2Q_*+2D\), so \(Q_*\le8N+D\), \(\mathbb E h^2T\le32N+8D\).
* **Original Lemma 3.** After restrictions the inclusive ranks are positive. For \(t_i=\min(1,(k/r_i^{\rm old})^2)\), a right-endpoint integral gives \(\sum p_i t_i\le2k\). Summation by parts gives \(\sum 2t_i|Z_i-p_i|\le2T+68k\), since \(2(16+1)\cdot2=68\). At \(\gamma=256\) the elementary symmetric sum has binary log at most \(8k+2(2T+68k)/256\le9k+T/64\). The multiplier \(2^{-10k}\) leaves a geometric sum at most \(2^{T/64}\). The empty mask costs 1. Thus \(w=2^{1+T/64}\) suffices and every reference weight in this argument is strictly positive.
* **Original Lemma 4.** Formula (C3) handles \(w>1\), finite positive bases both above and below one, the strip limit, and the zero-coefficient restriction. The isometric inner product with \(U(h\log_2 w)\) is unchanged by that restriction because the other vector vanishes on omitted entries. In the original unnormalized analytic function the derivative divided by \(\ln2\) is \(\sum P_h\log_2(b'_S/|Uh|)-\mathbb E h^2\log_2 w\). Omitting the factor \((N/M)^z\) is valid there because \(\mathbb E|h|\le N\) includes all integers \(0,\pm1\). Thus with \(R(h)=\sum_{S\ne\varnothing}P_h(S)\sum_{i\in S}\log^+(r_i^{\rm old}/|S|)\), the bound in bits is \(20D+4R(h)+2N+\mathbb E h^2 T/32\le(81/4)D+3N+4R(h)\le27D+4R(h)\). Section 1 then gives \(58J+16R(h)\).
* **Old orders, fibers and ties.** Let \(s_{\ell i}\) include \(p_i\) in order \(\ell\). Merge by increasing \(\min_\ell s_{\ell i}\). Each merged prefix lies in the union of the original prefixes with cumulative mass at most its final minimum. Thus \(r_i^{\rm old}\le m\min_\ell s_{\ell i}\), including arbitrary tie breaking. When \(r_i^{\rm old}\ge4m^3\), each predecessor sum is \(s_{\ell i}-p_i\ge r_i^{\rm old}/m-1/2\ge r_i^{\rm old}/(2m)\). Sign changes preserve rare masses. The argument in §3.1 applies separately in each orientation and to any subset of its pivot set, even when the signed derivative changes sign.
* **Old antichain constant.** For independent indicators with rarer probabilities \(q_j\), reveal bit \(j\) as a fair coin with probability \(2q_j\), fixing it to its common value otherwise. On the \(b\) free bits the chain proof gives the central probability at most \(1/\sqrt{b+1}\). For \(b=2a\) square \(\prod_{j=1}^a(2j-1)/(2j)\) and bound each squared factor by \((2j-1)/(2j+1)\). For odd \(b\) the probability equals that at \(b+1\). The expectation of \(1/(1+b)\) is \(\int_0^1\prod_j(1-2q_j(1-t))dt\le1/(2\sum q_j)\) when the sum is positive, by integrating the exponential majorant. Cauchy–Schwarz finishes. Consequently at high old ranks \(\rho_i\le m\sqrt{m/r_i^{\rm old}}\le1/2\), and \(v_i\rho_i\le2J_i\).
* **Old refresh tail.** Both conditional signs have probability at least \(\eta p_j\) by §3.1, and fixing later refreshed coordinates leaves the other conditional probabilities unchanged. For the disjoint signed pieces \(g_\ell\) assigned to the first changing test this gives refresh correlation at most \(\mathbb E g_\ell^2\sqrt{m/(\eta r_i^{\rm old})}\). For \(S=B\cup\{i\}\), the exact event is \(|B|+1<K\), equivalently \(|B|<K-1\). It is empty for \(K\le1\). With \(\eta=1/(2K)\) the multiplier is at least \(1-|B|\eta\ge1/2\). Squaring the sum of coefficients costs \(m\) by Cauchy–Schwarz, while the piece norms sum to \(\rho_i\). This gives \(2\sqrt2\,v_i\rho_i m^{3/2}\sqrt{K/r_i^{\rm old}}\) for the corresponding \(P\)-mass. Take \(K=r_i^{\rm old}2^{-u}\), \(u\ge0\), and use \(4P_h\le P,\ D_i(h)\le J_i/2\). The \(P_h\)-mass is bounded by \((J_i/2)\min(1,3m^{3/2}2^{-u/2})\). The integral of the minimum is \(\log(9m^3)+2L\le8+3\log m\), splitting at \(u=\log(9m^3)\). This integration equals the cost by \(\log^+(r/k)=\int_0^\infty1_{\{k<r2^{-u}\}}du\). At lower ranks use \(\log^+ r_i^{\rm old}\le2+3\log m\). Hence the old constant is \(2[58+8(8+3\log m)]=244+48\log m\).
* **Composition.** All variance denominators refer to nonconstant children on their actual laws. In §4.4 the support factorization holds also for zero probabilities. Logarithms are used only on positive atoms. Constants are fixed first, the restricted comparisons still hold, and all weights are nonnegative. Independence is needed for children of a formula. It is not assumed of the overlapping tests in §§5–7.

### 11.2. Additional checks and genuine obstructions

* The fourth moment in (Q) pays for every skewed coordinate actually used by the comparison, via \(1/\nu_U\). Dropping this factor fails already at \(Z=\phi_i\), for which \(\mathbb E Z^4=4/v_i-3\) is unbounded. The inclusion estimates in §§3, 5, 6.3 and 7 supply the compensating factors. No skew-independent ordinary fourth-moment estimate is used.
* Spectral supports of disjoint **events** can overlap. The signed pieces in §5 are compared by a weighted square inequality. Assigned coordinates moved into a tagged root are removed from every local emission. The parity witness uses both a local change and a change of the final output under possibly different hybrids. In §6 the power estimate counts possible last selected nodes before summing at a common mask. In the program proof one must instead count whole sequences of selected nodes. A read bound only along paths is insufficient as a structural restriction on bit trees, since any truth table can be queried once along every path. Likewise arbitrary outer logic on disjoint dictators includes every Boolean function.
* One fixed global rank order cannot prove the desired general result by bounding \(R(h)=O(J)\). On fair inputs take a **parity of \(b=2^w\) disjoint \(w\)-bit ANDs**, \(w\ge3\). A product of signs is meant here. An AND of ANDs would be a single AND. Each factor has all nonempty coefficients of magnitude \(2/b\). By tensor multiplication the blocks are independently active with probability \(v=4(1-1/b)/b\), with uniform nonempty masks when active. The singleton magnitudes are below \(1/2\), so \(P_h=P_f/4\) on nonempty masks. Exactly one block is active with probability \(bv(1-v)^{b-1}\to4e^{-4}>0\), by taking logs. Given this event any bit is selected with probability \(b^{-1}(b/2)/(b-1)\). At least \(w/4\) bits are therefore selected in expectation in the later half of any order. Each has \(r_i^{\rm old}/|S|\ge b/4\). This gives \(R(h)=\Omega(w^2)\), while \(J\le D(f)=2w\) by the pivot probabilities. Theorem 1 applies to the actual functions.
* In the transfer argument \(T\) includes the absence terms. A fair bit has speed zero and nonzero restriction rates at both signs. Its mean stays fixed. Omitting these restrictions would change \(\mathcal L D\) in (F3). At a contact with the moving boundary use the new speed on the next open interval. Positive violations persist by the deterministic derivative inequality even if the restriction rates become large. All rates at any given nondeterministic starting law are finite. The upper envelope in (E') uses the variance of the midpoint function of the two slices, rather than the variance of their biased average.
* In §7.6 the two sets of variables giving the row and column descriptions come from the same pair experiment. Their joint weights are constructed by splitting the original spectral set, with overlapping labels forbidden. Orthogonality suffices. Independence of the resulting row and column masks would be false. The clipped estimate in §7.7 uses an \(L^q\) norm only on a projected sum with a positive reference at each included index. The two complementary energy tails are compared by a cross inner product before integration.
* A variance argument for §7.9 would fail under inconsistent signs. For a fair literal \(x\) and an independent AND \(B\) of success probability \(\epsilon\), take \(x\wedge(\neg x\vee B)\). The variance of the first **indicator** times the probability that the other child is neutral is \((1+\epsilon)/8\), while the parent variance is \((\epsilon/2)(1-\epsilon/2)\). The former exceeds the latter for \(0<\epsilon<1/2\). The rectangle bound in (U6) uses actual changed edges, so it survives this cancellation. In (U9) the hit count is by sibling scopes, including when a single bit hits several siblings. The mask in (U5) omits the coordinate to be predicted. The empty derivative mask is removed only after passing to a monotone upper bound.
* The correlated votes in §7.10 retain their actual joint distribution. In (V2) the two samples are ordered coordinate by coordinate even when their prefixes differ. In (V3) only variables exclusive to one sibling may appear in its block. An input shared by two children marks both and hence cannot be in such a block. At a branching attachment (V6) discards every sibling involving the deleted variable before conditioning. Consistent orientation is used at the hybrid switch. Without it, pairs of children \(x_j,-x_j\) can make a sum of arbitrarily many high-variance votes constant, invalidating a predecessor bound based on the separate variances.
* In §7.11 the fresh copy is part of the domain of every signed derivative piece. Only its zero Fourier mask contributes to the sum of those pieces. The two retained intersections in (O2) may differ. The unmarked proposal uses the actual global pivot probability, so equal cancelling components do not increase its cost.
* For §7.12 one must remove the contribution \(P(\varnothing)D\) before iterating the composition recurrence. Newly occupied children contribute their mean conditional size \(D_i/V_i\), even if the original sample omitted the entire child. Ignoring this term misses the logarithmic growth.
* The numerical inequalities in (E), (R6) and §10.2 cover continuous domains. They use monotone endpoint bounds, the tangent to the full concave function, or lower bounds on quadratic forms. In (R6) the tangent majorizes the concave term \(3w\ln((1+w)/(2w))\). Testing truth tables alone would establish neither result. The finite core searches exclude only the families in §10.3.

## 12. Reproduction and scope of the checks

Run `python3 -B verify_final.py` with Python 3.10 or later. The program uses only the standard library, a fixed pseudorandom seed, and no data files. It refuses to run with assertions disabled.

* Every numerical bound uses integers or exact fractions with directed enclosures. Normalize a positive rational into \([1,2)\). Squaring and dividing by 2 exactly when the square reaches 2 extracts the next binary logarithm digit. Lower and upper dyadic endpoints are rounded outward at every operation. An undecided digit triggers a restart at higher precision. A rational with a terminating binary logarithm is a power of two by prime factorization and is handled initially. At least 144 fractional digits in base two are obtained, with additional digits near 1 or in cancellation tests. Negative multipliers swap endpoints. The exact equality routine for sums of rational multiples of logarithms cancels common integer factors by greatest common divisors. Only positive arguments are used.
* For \(0\le x<72\), sum \(e^x\) through degree 70 and bound the remaining positive terms by the term of degree 71 divided by \(1-x/72\). Negative arguments use reciprocals. The enclosure at 1 supplies \(L,\ln 2\). For derivatives with extreme cancellation the same factorial sum through 250, with tail at most \(2/251!\), supplies \(L\) with 1,024 extra binary digits. For roots of positive rationals, use integer powers on a dyadic mesh with at least 144 bits. The interval routines in §2 and the tangent rules in §3.3 certify the constants. The binomial bounds in §§7.6–7.7 and the matrix comparisons in §10 use the same arithmetic on all masks.
* A Walsh butterfly replaces a pair by its sum and difference, giving the integer Walsh transform by induction. A product-law butterfly replaces it by the weighted mean and half-difference, hence computes \(U\) exactly. Direct alternating sums, edge counts and Parseval identities are separate checks. Symmetric tests use multiplicities \(\binom nk\) and repeated differences, or the signed coefficient formula in §10.3. Pair-product tests replace each selected pair by both of its bits. The 83-input case transforms the 80 interchangeable fair bits by orbits before three unequal biases. A counting recursion over rare counts and running maxima checks exceptional prefixes.
* The finite tests exercise sign changes, nonthreshold regular comparisons, rounding ties, deterministic inputs, rare events, conditional antichains, refresh identities, product substitution, both column estimates, the fourth moment, the derivative bound, overlapping gates including cancellations, ordered lists, signed formulas with independently constructed rectangles, pivotal assignments, second-hit costs and deletion inequalities, correlated monotone votes, frozen-child routes, one-block projections, XOR hybrid routes, prefix-order embeddings, adaptive paths, joint reference weights, parity cuts, stopped martingales, and merging programs with different query orders. An independent forward recursion groups coefficients by sequences of selected nodes. It checks the unit-modulus boundary and the entropy derivative of §9. The two-input check enumerates the disagreeing and both fixed states of each input and separately synthesizes every row. Upper-set sums of the integer squared Walsh coefficients check (S6), including the correction at the empty set, and the tilted-selector calculation. A dual-number butterfly verifies the simultaneous bias derivative of §7 against the separate two-endpoint formula, down to a sign probability of \(2^{-326}\). For small overlap examples the verifier computes the entire forest output law by enumerating the reached labels, emitted masks and pending marks. These checks are independent of the analytic proofs. Only the continuous arithmetic certificates, finite core calculations and explicitly finite search statements depend on exhaustive computations.

The tightened run exited 0. See the accompanying VERIFICATION.txt for the exact standard output.
