# Fewer than three standard deviations for square real matrices

## Result

For every positive integer \(n\) and every \(A\in[-1,1]^{n\times n}\), there is a signing \(x\in\{-1,1\}^n\) with
\[
 \|Ax\|_\infty\le
 \min\left\{K_{\rm all}\sqrt n,\quad K_\infty\sqrt n+1.681\right\},
 \qquad K_{\rm all}<2.934247,
\]
where \(K_{\rm all}\) has the exact expression (11) below and
\[
 K_\infty=
 \frac{307692369127199173967898584691743888199671}
 {108152979074422470221958411739350014361600}
 \in (2.844973,2.844974).
\]
The exact-arithmetic enclosures are \(2.934246962544<K_{\rm all}<2.934246962545\) and \(2.844973589821<K_\infty<2.844973589822\). These are upper-bound coefficients. The known \(8\times8\) example still gives \(C_{10c}\ge5/\sqrt 8\). The theorem is an existence result. Pesenti and Vladu's corrected algorithmic Theorem 4.5 gives \(4.1\sqrt n+O(1)\). Belshaw reports an unpublished \(3.65\) computation by Schmidt. Both new coefficients are below both benchmarks. This is a local computer-assisted proof, pending independent review. [Problem definition and historical bounds](https://github.com/teorth/optimizationproblems/blob/main/constants/10c.md) · [Pesenti–Vladu v2](https://arxiv.org/abs/2211.05509v2)

The proof uses a smoothed maximum whose shape changes as the coloring approaches a vertex. The derivative with respect to the remaining squared distance pays for curvature separately for each row. Capping the row weights at a common threshold gives a direction in each cube face where the total curvature fits this budget. Only the construction of a scalar function and finitely many integer or rational comparisons require computation.

## 1. A scalar inequality for choosing a direction

Let \(f:[0,\infty)\to\mathbb R\) be continuous, strictly increasing, strictly concave, and continuously differentiable on \((0,\infty)\), with \(f(0)=0\), \(f'(0+)=+\infty\). It will have finitely many joins on the positive half-line, be twice differentiable between joins, and have finite strictly negative one-sided second derivatives at every positive point. Put
\[
 b(z)=2z f'(z)-f(z),\qquad
 w(z)=\max_{\text{two sides}}\frac{1}{-f''(z)} .
\]
The two one-sided values agree off the joins. Our certificate supplies \(V=27/10\), \(b(z)>0\), and for each \(\rho>0\) a number \(\theta(\rho)\in[0,1]\) satisfying
\[
 \min\{w(z),\rho\}\le(1-\theta(\rho))b(z)+\theta(\rho)\rho z
 \quad(z>0), \qquad \theta(\rho)=1\quad(\rho\ge V).                 \tag{1}
\]
Section 4 constructs \(f\) and verifies (1) on its entire domain.

**Spectral lemma.** Let \(m>\ell=k-1\ge1\). Suppose \(z_i>0\), \(\sum_i z_i=d\le\ell\), and \(r_i\) are vectors of norm at most \(\sqrt k\) in a Euclidean space of dimension \(\ell\). There is a unit vector \(v\) with
\[
 \sum_i w(z_i)\langle r_i,v\rangle^2\le\sum_i b(z_i)+V.             \tag{2}
\]

To prove this, write \(S_b=\sum_i b(z_i)\). Both \(\rho_1=S_b/\ell\) and \(\rho_2=V\) satisfy \(\sum_i\min(w(z_i),\rho)\le\ell\rho\). For the former, sum (1). For the latter, use \(\theta(V)=1\). For either threshold, let \(h\) count the weights strictly above it. Then \(h<\ell\). Indeed, \(h>\ell\) contradicts the cap sum, and \(h=\ell\) leaves at least one further strictly positive weight. On the orthogonal complement of those \(h\) rows the trace of the quadratic form is at most \(k\sum_{\rm light}w(z_i)\le k(\ell-h)\rho\). The complement has dimension at least \(\ell-h\), so the least eigenvalue \(\lambda\) on the original space is at most \(k\rho\). Using both thresholds gives \((k-1)\lambda/k\le S_b\) and \(\lambda/k\le V\). Add them to get (2). The same least eigenvalue appears in both inequalities.

## 2. The potential on a cube face

Write \(M=(A;-A)\), the matrix with the rows of \(A\) followed by their negatives, and \(m=2n\). For \(d>0\) and \(y\in\mathbb R^m\) define
\[
 P(y,d)=\max_{p_i\ge0,\ \sum_i p_i=1}
 \left\{\langle p,y\rangle+d^{-1/2}\sum_i f(dp_i)\right\}.          \tag{3}
\]
Strict concavity gives a unique maximizer \(p\). Its coordinates are positive because moving mass from a positive coordinate to a zero one gives unbounded positive initial derivative. Compactness and uniqueness imply continuous dependence on \((y,d)\). Write \(z_i=dp_i\). Differentiating the objective with the optimizer held fixed gives
\[
 \nabla_y P=p,\qquad P_d=(2d^{3/2})^{-1}\sum_i b(z_i).             \tag{4}
\]
For completeness, evaluating the change of the maximum at its old and new optimizers sandwiches each difference quotient between two partial difference quotients. Continuous dependence gives (4), including at joins.

At fixed \(d\), for each fixed vector \(u\),
\[
 P(y+hu,d)\le P(y,d)+h\langle p,u\rangle+
 \frac{h^2}{2d^{3/2}}\sum_i w(z_i)u_i^2+o(h^2).                   \tag{5}
\]
Here is the detail at curvature jumps. Fix any \(\eta>0\). In a sufficiently small neighborhood of \(p_i\), the penalty \(d^{-1/2}f(d\,\cdot)\) has second derivative at most \(-d^{3/2}/(w(z_i)+\eta)\) on either smooth side. Integrating across a join gives the same quadratic upper support there since the first derivatives match. The optimizer for \(y+hu\) lies in these neighborhoods for small \(h\). Its displacement \(e\) has \(\sum_i e_i=0\). The unperturbed objective's linear terms in \(e\) cancel since \(y_i+\sqrt d\,f'(z_i)\) is constant across \(i\). Completing the square in each \(hu_i e_i-d^{3/2}e_i^2/[2(w(z_i)+\eta)]\) gives the upper second-order limit in (5) after \(\eta\downarrow0\).

Take \(d_0=7/4\). For \(n\ge3\), work on the compact part of the cube with
\[
 E(x)=\|x\|_2^2,\qquad d(x)=n-1-E(x)\ge d_0 .
\]
For arbitrary \(\epsilon>0\) minimize
\[
 H(x)=P(Mx,d(x))-V/\sqrt{d(x)}-\epsilon E(x).
\]
Every minimizer has \(d(x)=d_0\). Otherwise let \(k\) be the number of coordinates strictly between the two cube faces. The identity \(n-E(x)=\sum_j(1-x_j^2)\le k\) gives \(d(x)\le k-1\). Choose a subspace of dimension \(k-1\) supported on the free coordinates and perpendicular to \(x\). This works also when the free part of \(x\) vanishes. The projections of the rows of \(M\) into this subspace have norm at most \(\sqrt k\), by the entrywise hypothesis. Apply (2) to obtain its unit direction \(v\).

Both \(x+hv\) and \(x-hv\) are feasible for small \(h\), with energy \(E(x)+h^2\) and parameter \(d-h^2\). Apply (5) with \(u=Mv\). The additional change from \(d\) to \(d-h^2\) is \(-h^2P_d(Mx,d)+o(h^2)\) by continuity in (4), even though \(y\) has moved by \(O(h)\). Averaging the two signs cancels the linear term. By (2) the increase of the averaged \(P\) is at most \(Vh^2/(2d^{3/2})+o(h^2)\). The change in \(-V/\sqrt d\) cancels that term, and \(-\epsilon E\) contributes \(-\epsilon h^2\). This contradicts minimality.

At the origin Jensen's inequality gives \(P(0,n-1)=2n f((n-1)/(2n))/\sqrt{n-1}\). At any point, testing a single coordinate of the simplex gives \(P(Mx,d)\ge\|Ax\|_\infty+f(d)/\sqrt d\), since \(f(0)=0\). Comparing the minimizer to the origin and letting \(\epsilon\downarrow0\) therefore bounds the discrepancy after rounding. To compute the rounding cost, set \(t_j=1-x_j^2\). The convex function \(1-\sqrt{1-t}\) on \([0,1]\) has the largest sum at fixed \(\sum_jt_j\) when all but at most one \(t_j\) are endpoints. This follows by moving mass between any two interior entries until one reaches an endpoint. Here \(\sum_jt_j=1+d_0=11/4\). Rounding to nearest signs therefore changes the row sums by at most
\[
 \sum_j(1-|x_j|)\le 2+(1-\sqrt{1-3/4})=5/2.
\]
For each \(\epsilon\) this gives a signing with excess at most \(\epsilon n\). Taking the minimum over the finite set of signings permits the limit.

Define the absolute rounding correction
\[
 D=\tfrac52+\frac{V-f(d_0)}{\sqrt{d_0}} .
\]
The preceding argument proves for every \(n\ge3\)
\[
 \frac{\operatorname{disc}(A)}{\sqrt n}\le F_n,\qquad
 F_n=\frac{2n f((n-1)/(2n))-V}{\sqrt{n(n-1)}}+\frac D{\sqrt n}.   \tag{6}
\]
Also \(P(0,n-1)\le P(0,n)=2f(1/2)\sqrt n\) by (4). Thus \(\operatorname{disc}(A)\le2f(1/2)\sqrt n+D\). For \(n=1,2\) the elementary bound \(\operatorname{disc}(A)\le n\) suffices.

## 3. Exact small-dimension counting

For a row \(a\in[-1,1]^n\), any two sign vectors with \(\langle a,x\rangle,\langle a,y\rangle>T\) have Hamming distance strictly less than \(n-T\), since \(2T<\langle a,x+y\rangle\le2(n-\operatorname{dist}(x,y))\). Put \(d=n-\lfloor T\rfloor-1\). Each one-sided bad set has at most
\[
 J(n,d)=
 \begin{cases}
 0&d<0,\\
 2^e\displaystyle\sum_{j=0}^{(d-e)/2}\binom{n-e}{j},
   \quad e=d\bmod 2 &0\le d<n,\\
 2^n&d\ge n .
 \end{cases}                                                       \tag{7}
\]

Here is a proof of the required halfspace case of Kleitman's diameter bound. Orient coordinates so all coefficients are nonnegative and sort them in increasing order. Encode a sign vector by its set of negative coordinates. The bad family is closed under subsets and under replacing an index by a smaller absent index. Any two sets in it have union size at most \(d\), because one may remove their intersection from one set and then apply the distance bound. Slice on the last index. The slice omitting \(n\) retains the union bound \(d\). In the slice containing \(n\), erase \(n\). Any two resulting sets \(S,T'\) have union size at most \(d-1\). If the union had size \(d-1\) with \(d<n\), choose a missing index below \(n\) and replace \(n\) by that index in \(S\cup\{n\}\). Its union with \(T'\cup\{n\}\) would have size \(d+1\), impossible. So the second slice has union bound \(d-2\). Both slices retain the closure properties. For \(d=n-1\), antipodal pairs allow at most \(2^{n-1}=J(n,n-1)\) sets. For \(0\le d<n-1\), induction and Pascal's identity give \(J(n-1,d)+J(n-1,d-2)=J(n,d)\). The empty and unrestricted cases start the induction. [Kleitman's original theorem](https://doi.org/10.1016/S0021-9800(66)80027-3)

Consequently
\[
 2nJ(n,n-\lfloor T\rfloor-1)<2^n
 \quad\Longrightarrow\quad \operatorname{disc}(A)\le T.            \tag{8}
\]
This counts the full cube and includes arbitrary real coefficients and equality at the threshold.

## 4. Reproducible construction of the scalar function

Set \(B=3/2,\ V=27/10,\ Z=13/10\). Partition \([B,V]\) into 64 equal rational intervals \([l,h]\). Take \(\theta=0\) below \(B\), \(\theta=1\) at and above \(V\), and on each intervening band take
\[
 t_{l,h}=\frac{h-B}{Zh-B}.
\]
At shared endpoints either adjacent choice works. Define \(T=\max_{[l,h]}(V-t_{l,h}l)/(1-t_{l,h})\). In particular \(T\ge V\). All parameters in the following recurrence are rational. The local verification of each cell, rather than its manner of selection, establishes the desired inequalities.

1. Begin in a variable \(v\) with \(v=1,\ G=T+2/V,\ p=T+1/V\). Here \(p=G'(v)\). Put \(b_*=2vp-G\).
2. Set \(\Delta=2^{\lfloor\log_2 v\rfloor}/200\). Take
   \[
   c=\min\{Vv,b_*,\min_{[l,h]}[(1-t_{l,h})b_*+t_{l,h}l v]\},
   \qquad g=2^{-32}\left\lceil2^{32}/c\right\rceil .
   \]
   The prospective next triple is \((v+\Delta,G+p\Delta-g\Delta^2/2,p-g\Delta)\). If its value of \(2vp-G\) is strictly smaller than the current one, stop at the current triple. Otherwise retain this quadratic cell, take the next triple, and repeat.
3. There are 1,119 retained cells. At the final triple put \(a=B/(2vp-G)\), \(U=av\), and \(s=p\). On the retained cells set \(f(z)=aG(z/a)\), using quadratic interpolation as just specified. Extend the function by
   \[
   f(z)=
   \begin{cases}
   z[T+2/V+\log(a/z)/V] &0<z\le a,\\
   2s\sqrt{Uz}-B &z\ge U .
   \end{cases}                                                     \tag{9}
   \]
   Set \(f(0)=0\). Values and first derivatives agree at both endpoints by construction. The certificate checks \(s>0\), \(Z\le U<7/4\), and positive slopes and curvatures \(g\) on the cells. This gives all the regularity used above.

For the logarithmic part \(w=Vz\) and \(b=z[T+\log(a/z)/V]\). One has \(Va\le B\), \(w\le b\), and \(w\le(1-t)b+tlz\) for each band by the definition of \(T\). On every quadratic cell the checker verifies exactly the following endpoint inequalities with \(w=a/g\) on that cell:
\[
 0<w\le B,\qquad w\le b,\qquad w\le Vz,\qquad
 w\le (1-t)b+tlz \quad\text{for every band}.                      \tag{10}
\]
They hold throughout the cell because \(b=2zf'-f\) is concave quadratic there, and every right side is concave or affine. These inequalities imply (1) below \(B\), on each band, and above \(V\), respectively. On the tail, \(b=B\) and \(z\ge Z>1\). For a band, the affine expression \((1-t)B+t\rho Z-\rho\) is nonnegative for \(l\le\rho\le h\), as it vanishes at \(h\) and its slope is negative. Thus the right side of (1) is at least \(\rho\) on that band. The low and high regimes follow from \(b=B\) and \(z\ge1\). Both proofs apply at joins to their respective one-sided curvatures, so taking the larger reciprocal curvature there preserves (1).

The exact finite coefficient promised above is
\[
 \boxed{K_{\rm all}=F_{266}
 =\frac{532 f(265/532)-V}{\sqrt{266\cdot265}}
  +\frac{\frac52+(V+B)/\sqrt{7/4}-2s\sqrt U}{\sqrt{266}}.}        \tag{11}
\]
Both \(f(265/532)\) and \(f(1/2)\) lie on rational quadratic cells. The checker verifies \(K_\infty=2f(1/2)\) as the fraction in the theorem, \(0<D<1.681\), and \(2.9342<F_{266}<2.934247\). For \(n\ge400\), \(K_\infty+D/20<2.9342\). Among dimensions 1 through 399, (8) certifies 280 sizes at \(T=2.9342\sqrt n\). Formula (6) certifies the remaining 119, with only \(n=266\) exceeding that comparison value. Hence (11) is an all-dimension bound. The square-root enclosures use integer square roots of scaled rationals; the floor in (8) uses an integer square root directly. No transcendental function is evaluated to get either theorem coefficient.

## 5. Comparison of the three approaches

**A. Regularization.** Keeping the two signs makes (3) smooth even when a row sum crosses zero. A pair's two gradients can cancel at the origin, while its two curvature terms add there. Removing the factor two from the initial value would therefore need a different argument. The new gain comes from allowing \(d\) to change, keeping the complete rowwise budget \(b\) in (4), and proving the cap comparison (1) at the unknown spectral scale.

There is a specific reason to replace the averaging argument in Pesenti–Vladu's Lemma 4.6. For their displayed equation (10), take \(q=1/2\) and simplex weights uniform on \(2k\) entries. With \(\alpha\) uniform on \((1/2,1)\), the left side is
\[
 k^{-1/2}\frac{2-3/4}{2^{3/2}}+O(k^{-3/2}).
\]
Its leading coefficient exceeds \(1/4\). The extreme points with support larger than \(k\) matter, and the displayed powers of \(\gamma\) on the support-\(\le k\) branch specialize to \(q=1/2\). This affects that intermediate calculation. The intended spectral conclusion for \(k\ge2\) does have a direct repair. For \(w_i=p_i^{\,2-q}\) and \(\rho=(k-1)^{q-2}\), one has \(\min(w_i/\rho,1)\le(k-1)p_i\). Discard weights strictly above a threshold slightly larger than \(\rho\). The remaining trace divided by the remaining dimension gives a bound for the second-smallest eigenvalue, since one can apply the cap argument on **every** hyperplane of dimension \(k-1\) and then use the min–max principle. More explicitly, on a hyperplane the remaining trace is bounded by the sum of the light weights for unit input rows. The strict enlargement of the threshold ensures fewer than \(k-1\) heavy weights, including for probability vectors with zeros. Let the enlargement tend to zero. This argument recovers the leading factor 1 in their spectral lemma, for every \(0<q<1\). Our proof of (2) uses its own cap inequality throughout. [Pesenti–Vladu, sections 3 and 4.2](https://arxiv.org/html/2211.05509v2)

**B. Gaussian slabs and partial coloring.** On a Hadamard matrix of order \(n\), the coordinates of \(Ag/\sqrt n\) for standard Gaussian \(g\) are independent standard normals. Thus the product slab estimate is already exact on infinitely many square matrices. At width 3 the one-coordinate Gaussian probability is strictly below \(e^{-1/500}\). In fact, with \(\varphi\) the standard normal density, integration by parts gives \(\Pr(|g_1|>x)\ge2\varphi(x)x/(1+x^2)\). To see this, integrate \(\varphi(t)=-\varphi'(t)/t\) from \(x\) to infinity and bound the remainder by the same tail divided by \(x^2\). At \(x=3\) the lower bound is greater than \(1/500\). The checker uses \(2/\sqrt{2\pi}>79/100\) and \(e^{9/2}<91\). Rothvoss's published \(e^{-n/500}\) sufficient condition therefore fails at width 3 even for the first stage on those matrices. Intersecting with an extra cube can only decrease this measure. Likewise the standard Lovett–Meka hypothesis \(\sum_i e^{-c_i^2/16}\le n/16\) fails at common first-stage width 3 in the square case. Normalizing columns for a direct Gaussian vector-balancing theorem leaves a cube of mass \(\Pr(|g_1|\le c)^n\), which tends to zero at every fixed \(c\). These calculations concern those precise sufficient conditions. A sharper measure-to-coloring implication or a varying barrier could behave differently. [Rothvoss](https://arxiv.org/abs/1404.0339) · [Lovett–Meka](https://arxiv.org/abs/1203.5747)

**C. Entropy, variable stage widths, and the cube.** The cube count (7) is the ingredient from this approach used by the winning proof. One can also quantify a limitation of a particular multistage scheme, even with Gaussian-quality marginals and independently optimized stages. Suppose its certificate charges the sum of the separate row-label Shannon entropies, finds a single large fiber, applies the cube diameter theorem, and adds stage discrepancy bounds. At a stage with \(k\) active signs, suppose every row label has fibers in the normalized row sum of diameter at most \(2\lambda\). Two signings with the same labels give a partial signing at cost \(\lambda\sqrt k\) by halving their difference. Write \(\delta\) for the fraction that this size-only certificate guarantees to color. The entropy allowance per row in the square problem is at most \((k/n)[1-h_2(\delta/2)]\), to leading order, with \(h_2\) the binary entropy in bits. Indeed the largest fiber size guaranteed by an entropy budget \(H_{\rm total}\) is \(2^{k-H_{\rm total}}\), and the diameter threshold has exponential rate \(h_2(\delta/2)\). This is a restriction on the certificate's guaranteed progress.

In the Gaussian marginal model, even arbitrary placements or variable widths of scalar bins within that diameter imply a lower bound of **\(21/5\)** on the resulting sum-of-stages coefficient. Here are the details. For \(G\) standard normal and \(q=\Pr(|G|>\lambda)\), no label has mass exceeding \(1-q\). The centered interval maximizes Gaussian mass among intervals of the given length by symmetry and monotonicity of the density. If \(q\ge q_0\) with \(0<q_0\le1/2\), the label entropy \(H\) is at least \(h_2(q_0)\), since the vector \((1-q_0,q_0,0,\ldots)\) majorizes its masses. Equivalently, merging or transferring mass toward larger atoms up to the cap decreases entropy. For \(\lambda\le3/5\) each bin has mass less than \(1/2\) by the density bound \(1/\sqrt{2\pi}<5/12\) (use \(\pi>3\)), so \(H\ge1\).

For \(3/5\le\lambda\le21/5\), cover the interval by steps \([u,v]\) of width \(1/10\). The checker uses
\[
 q_0=\frac{(79/100)v}{(1+v^2)\,\overline{\exp}(v^2/2)},\qquad
 4q_0(1-q_0)\ge(1-u/(21/5))^4 .
\]
Here \(\overline{\exp}(x)\) is the Taylor sum through degree 32 plus \((x^{33}/33!)/(1-x/34)\). The Mills bound above gives \(q\ge q_0\). The elementary inequality \(h_2(t)\ge4t(1-t)\) follows by expanding \(1-h_2((1-y)/2)\) as \(\sum_{j\ge1}y^{2j}/[(\ln 2)2j(2j-1)]\). The positive coefficients sum to 1 at \(y=1\). Combining the inequalities, when \(\lambda<21/5\) one has
\[
 (1-\lambda/(21/5))^4\le H\le 1-h_2(\delta/2)\le(1-\delta)^2 .
\]
Thus \(\lambda\ge(21/5)(1-\sqrt{1-\delta})\), also trivially true for larger \(\lambda\). Multiplying by \(\sqrt k\) and summing telescopes to \((21/5)\sqrt n\) for complete coloring, or \((21/5)\sqrt n-o(\sqrt n)\) when \(o(n)\) coordinates remain. Dense equal-magnitude Rademacher rows tend to the Gaussian marginal by the central limit theorem. The Gaussian comparison here pertains to the marginal-entropy certificate. It imposes no limitation on using joint labels, information about individual fibers, correlated stage errors, or another partial-coloring construction. Schmidt's unpublished computations have not been independently reconstructed here.

## Exact Bottleneck / Tight Ray for R2

**Finite dimensions.** The maximum of the better of the two bounds (6) and (8) occurs at **\(n=266\)** for this profile and stopping rule. Equation (11) gives its exact value. At that dimension the count fails even at the slightly larger \(2.934247\sqrt{266}\). Every other dimension has a bound below \(2.9342\sqrt n\). Improving the conversion from a fractional point with squared deficit \(11/4\) into a signing, or strengthening the covering count specifically around dimension 266, would lower the universal coefficient without changing the asymptotic proof.

**Curvature.** For unit orthogonal rows \(u_i=e_i\) and uniform mass \(p_i=1/k\) on those \(k\) rows, \(\sum_i p_i^{2-q}u_iu_i^\top=k^{q-2}I\). The leading constant 1 in a dimension-only fixed-power spectral lemma cannot decrease. A Hadamard frame realizes the same normalized directions with entry-bounded unnormalized rows. For the new cap lemma the trace step likewise has equality for a tight frame of equally weighted light rows orthogonal to the heavy rows. The substantive scalar loss is visible in (1). The certificate requires it for every \(z\) and test threshold \(\rho\), whereas an actual potential optimizer has a shared multiplier with
\[
 (Mx)_i+\sqrt d\,f'(z_i)=\lambda,\qquad
 f'(z_{i,+})+f'(z_{i,-})=2\lambda/\sqrt d .
\]
The two reciprocally signed rows therefore cannot choose their masses independently. They also cost only one direction when both are discarded. Using that constraint in (2) is a precise route past the present profile. No global optimum over potentials, or extremal matrix at dimension 266, is inferred here.

## Replaying the verification

Run **python3 r1_cert.py** and **python3 r1_stress.py** in this directory. Both use the Python standard library. The certificate checks every quadratic cell, both sides at joins through neighboring cell checks, all 64 threshold bands, the algebraic endpoint bounds and every finite dimension needed for (11). The logarithmic and square-root tails are handled symbolically in (9)–(10).

The separate falsification script tests restricted eigenvalues by rational matrix elimination, re-solves perturbed potential optimizers on their quadratic pieces, checks the moving-\(d\) drift, exercises the small-cube counting and rounding steps, and enumerates signings of adversarial matrices. Test cases include repeated rows, sparse/dense mixtures, nonintegral entries, Hadamard frames, near-Dirac weights, and the \(8\times8\) Hamming matrix. The latter attains row maximum 5 on 224 signings and 7 on the other 32. The proof of the universal quantifier is given in sections 1–4.
