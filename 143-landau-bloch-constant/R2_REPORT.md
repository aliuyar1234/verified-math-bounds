# A lower bound above 0.515 for the locally univalent Bloch and Landau constants

## Theorem and comparison

\[
 \boxed{\displaystyle L\ \ge\ B_\infty\ \ge\
 \frac{67536072992928323810021}{131072000000000000000000}
 =0.51525934595434817359940338134765625\ >\ 0.51525}.
\]

The gain over Round 1 is **0.00475804298407229469315338134765625**. The gain over the upper endpoint of Wikström’s September enclosure exceeds **0.00522881305**. The certificate clears the Round 1 witness ceiling by more than **0.00289547**. An explicit admissible map below also shows why the original-ray projection argument cannot reach 0.520.

Here \(B_\infty\) is the infimum, over locally univalent holomorphic maps of the unit disk with derivative 1 at the origin, of the supremal radius of a disk admitting a holomorphic right inverse. Landau’s constant \(L\) uses arbitrary holomorphic maps with the same normalization and disks contained in the image. Disk centers may vary with the map.

| Certificate | Lower bound, displayed to eight decimal places (rounded down) |
|---|---:|
| Wikström, September 2026 | 0.51003053 |
| Round 1 | 0.51050130 |
| Round 2 | 0.51525934 |

Wikström gives the enclosure \(0.5100305329006052049176652\pm4.18\cdot10^{-26}\). The exact Round 1 fraction is \(1672810669573/3276800000000\). The upper limit \(0.51236387\) in the Round 1 report applies to its finite witness library. The Round 2 proof uses 33 radial bands, cubic interpolation of the logarithm, tests sensitive to complex coefficients, and an estimate for the length a lifted ray spends changing direction. The disk center is still determined by the low coefficients \((a,p,v)\). The higher coefficients enter through the moment inequalities. A single bound on the extra path length now connects the radial bands. [Wikström’s paper](https://arxiv.org/abs/2609.23236) · [Round 1 report](R1_REPORT.md)

## Normalization and basic distortion

Let \(D=\{|z|<1\}\). It suffices to consider locally univalent maps satisfying
\[
 f(0)=0,\qquad f'(0)=1,\qquad (1-|z|^2)|f'(z)|\le1.
\]
Indeed, for \(f_s(z)=f(sz)\), \(0<s<1\), the continuous function \((1-|z|^2)|f_s'(z)|\) attains its maximum \(M\ge s\) inside \(D\). Move its maximizer to zero by precomposition with a disk automorphism and normalize the value and derivative by an affine map. The automorphism identity \((1-|z|^2)|T'(z)|=1-|T(z)|^2\) gives the displayed inequality. Undoing the transformations gives an inverse disk scaled by \(M\) for \(f_s\), hence for \(f\). Let \(s\uparrow1\). For an arbitrary holomorphic map, an image omitting at least two points has a universal cover \(P:D\to f(D)\) by uniformization and little Picard. Choose \(P(0)=f(0)\). The lift fixing zero and Schwarz’s lemma give \(|P'(0)|\ge1\). An inverse disk for the normalized cover gives an image disk for \(f\). An image omitting at most one point contains arbitrarily large disks. This proves \(L\ge B_\infty\).

Write \(g=\log f'\) with \(g(0)=0\), and \(q(s)=-\log(1-s^2)\). Then \(\Re g(z)\le q(|z|)\). Comparison as \(z\to0\) gives \(c_1=0\), \(|c_2|\le1\) for \(g(z)=\sum c_kz^k\). Rotation, reflection and rotation by \(\pi\) allow \(c_2=a,\ c_3=p+iv\) with \(a,p,v\ge0\). Positivity of \(q(s)-\Re g(se^{it})\) gives \(|c_k|\le2q(s)/s^k\) by its Fourier coefficient at \(k\).

The elementary Liu–Minda inequality used below is
\[
 \ell(r)=\frac{e^{-2r/(1-r)}}{(1-r)^2}\le |f'(r\xi)|,\qquad
 E(r)=\int_0^r\ell(s)\,ds=\frac{1-e^{-2r/(1-r)}}2.
\]
For \(|\xi|=1\) and \(\Re t>0\), the function \(H(t)=2\log(1+t)-g(\xi t/(1+t))\) has \(\Re H\ge\log(1+2\Re t)>0\) and \(H(t)=2t+O(t^2)\). Half-plane Schwarz–Pick at \(t>0\) and \(x>0\), followed by division by \(x\) and \(x\downarrow0\), gives \(\Re(1/H(t))\ge1/(2t)\). Hence \(\Re H(t)\le2t\). Substitute \(t=r/(1-r)\) and integrate. In particular \(E(1-)=1/2\), and \(\ell\) decreases. [Liu and Minda](https://doi.org/10.1090/S0002-9947-1992-1055809-0)

## 1. Logarithmic witnesses on a full radial band

Fix a source direction \(\xi=e^{i\phi}\) and write \(d_k=c_k\xi^k\). Use degree \(N=100\) or \(80\). At \(s_*=0.995\), the Fourier bound gives \(|d_k|<16\) for \(2\le k\le N\). For \(r<s_*\), the tail after degree \(N\) has modulus at most
\[
 T_N(r)=2q(s_*)\frac{(r/s_*)^{N+1}}{1-r/s_*}.
\]
A point evaluation at \(s e^{i\alpha}\) gives a row with entries \(s^k\cos k\alpha,-s^k\sin k\alpha\) acting on \((\Re d_k,\Im d_k)\), with right side \(q(s)+T_N(s)\). Integrating the nonnegative defect against
\[
 \frac{|\sum_{j=0}^N w_j e^{ij(t-\alpha)}|^2}{\sum_{j=0}^N w_j^2},\qquad w_j=(j+1)(N+1-j),
\]
with normalized circle measure instead multiplies both entries by \(h_k=\sum_{j=0}^{N-k}w_jw_{j+k}/\sum_jw_j^2\), and gives right side \(q(s)\). This follows by expanding the square and integrating each Fourier coefficient. These are quadratic-form tests of a positive Hermitian Toeplitz moment matrix. The degree-80 bank keeps both entries. The degree-100 bank averages the tests at opposite angle offsets \(\alpha\) and \(-\alpha\), leaving the cosine entries. Conjugation gives a second valid copy of each nonsymmetric witness with its two low imaginary slopes reversed. The certificate uses 1,620 distinct degree-100 rows and 1,528 distinct degree-80 rows. Each band has 19 symmetric profiles, eight nonsymmetric profiles, and their eight conjugates.

For any real objective vector \(u\) and verified rows \(Ax\le b\), a stored nonnegative multiplier vector \(y\) gives \(u^Tx\ge -y^Tb+(u+A^Ty)^Tx\). Keep the four coordinates of degrees two and three and bound each remaining coordinate by 16 in absolute value. This gives affine lower estimates in \(\Re d_2,\Re d_3,\Im d_2,\Im d_3\). The code first encloses every matrix entry, rounds it down, and increases the right side by 16 times the sum of entry widths. It also charges the errors of the rounded objective and low slopes using the verified coefficient bounds. The choice or optimality of the multipliers plays no role in validity.

For \([l,h]\), put \(\Delta=h-l\) and \(u=(r-l)/\Delta\). Cubic Hermite interpolation of \(r^k\) has the following four Bernstein control values, in order,
\[
 l^k,\quad l^k+\Delta k l^{k-1}/3,\quad h^k-\Delta k h^{k-1}/3,\quad h^k.
\]
Indeed the cubic with these controls has the prescribed values and first derivatives at both endpoints. Its four basis functions \({3\choose j}u^j(1-u)^{3-j}\) are nonnegative, sum to one, and have integral \(\Delta/4\) in \(r\). The scalar interpolation error is at most \(\binom{k}{4} h^{k-4}\Delta^4/16\) for \(k\ge4\), and zero for smaller degrees, by the repeated-node interpolation remainder and \((r-l)^2(r-h)^2\le\Delta^4/16\). Thus an error sufficient for the **whole logarithm** is
\[
 \varepsilon_N(l,h)=\frac{\Delta^4}{(1-h)^5}+T_N(h),
\]
using \(\sum_{k\ge4}\binom{k}{4}h^{k-4}=(1-h)^{-5}\). Applying the dual to each of the four objective vectors and subtracting this common error from each control proves a pointwise lower bound for \(\Re g(r\xi)\) on the entire band. It uses no sampled derivative or unverified fourth derivative.

For each source sector the certificate chooses one four-control profile. At that sector the projected slopes of \(a,p,v\) follow by multiplying \(a\) by \(e^{2i\phi}\) and \(p+iv\) by \(e^{3i\phi}\). Enclose sine and cosine on its closed angular interval, choosing the lower endpoint after each signed multiplication. All three coordinates are nonnegative. For an image bin, each control may then take its minimum over the admitted source sectors. This remains a lower bound when the source angle changes inside the band.

Let \(H_0,\ldots,H_3\) denote these control lower bounds. For any positive rational \(m\), the supporting line of the exponential gives the band contribution
\[
 \Delta m\left(1-\log m+\tfrac14\sum_{j=0}^3 H_j\right).
\]
This follows by integrating the pointwise tangent times the Bernstein basis. The checker either uses this contribution or the classical contribution \(E(h)-E(l)\). Its choices are common throughout a coefficient box for the given angular bin and stage. The bands cover \([0.050,0.860]\). Outside this interval the classical estimate supplies the full baseline.

## 2. Turning a lifted ray costs extra length

Continue the inverse germ at zero along \(te^{i\theta}\), and let \(R_\theta\) be its maximal length. For finite \(R_\theta\) the lift \(z(t)\) tends to the boundary in modulus. Otherwise an interior accumulation point above the endpoint has a local inverse which agrees with the continued germ on a final segment, giving an extension. Write \(s\) for source arclength, \(r=|z|\), and \(m(t)=\max_{b\le t}|z(b)|\) for the running maximum from time zero. On each compact subpath these functions are absolutely continuous, \(0\le dm\le ds\), and \(dm\) is supported where \(r=m\). Indeed the running maximum is locally constant off the contact set, and its increase on any interval is bounded by the source arclength there. Call the latter contact points record points.

Suppose a radial calculation at the record points yields a bound \(\rho\) by starting at \(1/2\) and adding selected band improvements. Then
\[
 R_\theta\ \ge\ \rho+J,\qquad J=\int \ell(r)\,(ds-dr)\ \ge0.                         \tag{1}
\]
To prove this, integrate \(|f'(z)|ds\). It dominates \(\int\ell(r)ds+\int(|f'(z)|-\ell(r))dm\) because the excess above \(\ell\) is nonnegative. The first term equals \(1/2+J\) by the primitive \(E\) and the limiting radii. For the second, integrate the record-point lower functions from Section 1 with respect to \(dm\), using \(r=m\) there. The change of variable for a continuous nondecreasing running maximum integrates each radial band once. This proves (1), including for backtracking lifts. The argument follows on compact subpaths first and then by passage to the endpoint.

Consider a record point of radius \(r\in[l,h]\), and an earlier anchor radius \(u\le l\). Use the last crossing of \(u\) before the record point. On this subpath \(u\le |z|\le r\). Suppose \(J\le b\). Write \(d\) for the principal angular distance of the endpoints, and put \(e=b/\ell(h)\). Since \(\ell\ge\ell(h)\), the source length of the subpath is at most \(r-u+e\). Its chord has squared length \((r-u)^2+2ru(1-\cos d)\). Comparing the two gives
\[
 1-\cos d\ \le\frac{2(h-u)e+e^2}{2lu}.                                       \tag{2}
\]

A second bound uses the radial variation of \(\ell\). In source arclength parameters, \(r^2\phi'^2=1-r'^2\) almost everywhere on this subpath. Apply Cauchy–Schwarz to the total angular variation using factors \(\sqrt{\ell(r)(1-r')}\) and \(\sqrt{(1+r')/(\ell(r)r^2)}\). In the second squared integral use \(1+r'=(1-r')+2r'\). The integral with \(r'\) is a difference of a radial primitive, even on a backtracking path. Hence
\[
 d^2\ \le\ b\left[2\int_u^h\frac{dx}{\ell(x)x^2}
               +b\max_{u\le x\le h}\frac{1}{\ell(x)^2x^2}\right].                  \tag{3}
\]
The maximum is attained at one of the endpoints because \((\log(x\ell(x)))'=1/x-2x/(1-x)^2\) changes sign only from positive to negative. For the integral the verifier partitions at intervals of length 0.005, taking \(1/\ell\) at the right and \(1/x^2\) at the left. Both are upper bounds for their respective factors. Equations (2) and (3) allow either test to certify an angular offset. If neither improves the half-turn bound, all directions remain available.

The unconditional source windows enclose \(\arg z\) from the image bin for \(\arg f(z)\). The checker reconstructs the Round 1 windows by its disk Schwarz–Pick and Taylor estimates, with the same rounding to eighths for bounding the low coefficients. At \(r<s<1\) put \(K=\operatorname{artanh}(s)/s\). The upper Bloch bound makes \(H=f(s\zeta)/(s\zeta K)\) a disk map. Its value at zero is \(1/K\) and its linear term vanishes. For the disk automorphism \(\mu_b(w)=(w-b)/(1-\bar b w)\), \(\mu_{1/K}(H)/\zeta^2\) is a disk map with value \(c_2s^2/[3(K-1/K)]\) and derivative \(c_3s^3/[4(K-1/K)]\) at zero. One more Schwarz step and the disk-image formula give the argument enclosure in Round 1, Section 5. The directional refinement encloses \(f(z)/z-1-az^2/3\) by \(|c_3|r^3/4\) plus the Cauchy–Schwarz tail of \(f'\), using \(\sum|[z^j]f'|^2s^{2j}\le(1-s^2)^{-2}\). Both enclosures apply to every occurrence of a point on the lifted ray, including the last crossing used above. [Detailed unconditional window proof](R1_REPORT.md)

Under a budget \(J\le b\), enlarge each earlier anchor’s unconditional window by the bin offset certified in (2) or (3), and intersect the current window with these enclosures on the circle. An anchor radius is the upper endpoint of its earlier closed band. The verifier retains a conservative interval if a wrapped copy can reach the opposite end of the current interval. Less than a full turn of angular displacement is never assumed for an unrestricted path.

## 3. From boxes and conditional estimates to one inverse disk

The cover starts from \([0,1]\times[0,3]^2\). The coefficient cap follows from the same positivity rows applied to \(-\Re d_3\), retaining the slope of \(\Re d_2\). Rotation gives \(|c_3|<3\). Additional verified cuts use \(|c_4|\le4.04\) and the real-radius Taylor expansion. The contraction \(p^2\le32(1-a)\) follows by bounding \(|c_k|\le 5(5/4)^{k-4}\) for \(k\ge4\) on the radius \(4/5\), giving \(p\le(1-a)/t+8t\) for \(0<t\le1/4\). For \(a\ge1/2\) minimize in \(t\), taking a limit at \(a=1\) and for \(a<1/2\) use \(|c_3|<4\). All linear cuts act on real intervals with division rounded outward. Children cover their parent and share the splitting face. The verifier constructs this cover from the root, checks every viable child, and rejects unused records. [Coefficient cuts and contraction](R1_REPORT.md)

Write \(x=(a,p,v)=\sum_e\lambda_e e\) as the trilinear convex combination of the eight corners of a box. A collapsed coordinate can use either identical endpoint. The control lower bounds are affine for each fixed source sector. For affine functions \(F_j\),
\[
 \min_j F_j(x)\ge\sum_e\lambda_e\min_j F_j(e).
\]
All Bernstein weights and tangent slopes are nonnegative. With common selectors and band choices, the corner values \(\rho_{s,e}(I)\) therefore provide \(\sum_e\lambda_e\rho_{s,e}(I)\) as a radial bound at stage \(s\), subject to its angular hypotheses. The corners need not represent realizable holomorphic maps.

The checker verifies \(|w_e|<1/2\) for the eight supplied centers, then uses \(w(x)=\sum_e\lambda_e w_e\). For each image bin \(I\), let
\[
 C_s(I)=\min_e\left(\rho_{s,e}(I)-\sup_{\theta\in I}\Re(w_e e^{-i\theta})\right),
\]
with the supremum bounded above by a trigonometric rectangle. Stage zero uses unconditional windows. The subsequent budgets, in units of \(10^{-5}\), are 500, 300, 200, 140, 100, 70, 50, 35, 25, 17, 11, 7, 4 and 2. If the procedure stops at stage \(k\), the guarantee for this bin is
\[
 \min\{C_0+b_1,\ldots,C_{k-1}+b_k,C_k\},
\]
where \(b_i\) is the budget for stage \(i\). For \(k=0\) this is simply \(C_0\). To prove the formula, suppose that \(R_\theta-\Re(w(x)e^{-i\theta})\) were smaller. Inequality (1) at stage zero forces \(J<b_1\). Repeating (1) with the resulting valid windows forces each later budget until the last bound \(C_k\) contradicts the supposition. This argument uses a single path and a single center throughout. The numerical stopping threshold only selects which valid finite minimum to use.

The union \(S\) of all open radial continuations from zero carries one holomorphic inverse. A compact lifted segment can be covered by finitely many local inverse neighborhoods with agreeing branches near successive subdivision points. Small perturbations of its endpoint preserve this chain, proving openness and local agreement of the resulting branches. For \(te^{i\theta}\notin S\), one has \(t\ge R_\theta\) and \(|te^{i\theta}-w|\ge t-\Re(we^{-i\theta})\). Consequently the open disk of the certified radius centered at \(w(x)\) lies in \(S\) and admits its holomorphic inverse. This proves the theorem, including for the infima specified above.

## 4. Two limits on the argument

The point \((a,p,v)=(1,0,0)\) is attained by \(f'(z)=\exp(z^2)\). Its imaginary source rays map into the corresponding imaginary image rays without turning. Their indices must be admitted by the original windows. They also survive every conditional intersection, since the identical source angle occurs at every anchor. At these angles the four projected low coordinates are \((-1,0,0,0)\). For a plane with intercept \(A\) and first slope \(B\), its value is therefore \(A-B\). For each band \(k\), let \(M_k\) be the mean of the largest such value available at each of its four controls, allowing a different witness at every control. Even the best exponential tangent is bounded by the exponential of its argument. Thus this more generous procedure has the upper bound
\[
 H=\tfrac12+\sum_k\max\{0,\Delta_k\exp(M_k)-[E(h_k)-E(l_k)]\}.
\]
Here the planes use the verifier’s rounded coefficients and radial remainder. Convex interpolation of corner minima cannot exceed the corresponding estimate at the actual triple. At opposite imaginary rays, the center’s projected corrections cancel. The final zero-budget term in the finite minimum therefore bounds the guaranteed radius by \(H\), including in a bin that stops early. Exact interval evaluation gives
\[
 0.51594082069606431550\ \le H\le\ 0.51594082069606431983.
\]
This is an upper bound on this fixed witness library. For this example, \( |f'(z)|\ge e^{-|z|^2}\) in every direction, and equality holds on the imaginary rays. Its actual origin-centered inverse radius is therefore \(\int_0^1 e^{-r^2}\,dr\), approximately 0.746824.

There is also a library-independent obstruction for the projected-center argument. Define
\[
 P(w)=\frac{997}{10^{10}}\sum_{k=1}^{36} n_k w^k,\qquad
 F(z)=\int_0^z \exp(P(\zeta^2))\,d\zeta .
\]
The integers \(n_1,\ldots,n_{36}\) in order are

```text
-9999000 -38472857 -15099104 -54535768 -8970302 -53185818
-16769972 -50582305 -5188857 -57279651 -14110438 -36870960
-9612579 -55483740 -1932055 -32392162 -14379714 -38105410
-690939 -30984336 -6879692 -28954216 -304156 -21370827
-6398785 -17779931 -3428717 -17038830 7681832 -12806281
-9003189 -10133797 969798 2194953 2393729 -14514467
```

This entire locally univalent map is normalized in the Bloch class on \(D\). For \(u=|z|^2\), divide the required inequality \(\Re P(u e^{i\alpha})\le-\log(1-u)\) by \(u\) and take the continuous limit at zero. The left side becomes \(A(u,\alpha)=\sum_k a_k u^{k-1}\cos(k\alpha)\), with \(a_k=997 n_k/10^{10}\). The right side \(Q(u)=-\log(1-u)/u\) is convex by its positive power series and has \(Q(0)=1, Q'(0)=1/2\). For positive \(u\), \(Q'(u)=(1/(1-u)-Q(u))/u\).

At each radial node the code checks angular nodes spaced by \(\pi/2048\) on \([0,\pi]\). Reflection covers the full circle. Linear interpolation adds at most \((\pi/2048)^2\sum k^2|a_k|u^{k-1}/8\) to the largest angular sample. On each radial interval \([l,h]\) add a further \((h-l)^2\sum_{k\ge3}(k-1)(k-2)|a_k|h^{k-3}/8\) at both endpoints. These two error bounds follow from the scalar chord remainder. The resulting endpoint upper values lie below the tangent \(Q(l)+Q'(l)(u-l)\) at both ends, hence throughout the interval. The radial grid has steps 0.005 through 0.8, 0.001 through 0.98, and 0.0002 through 1. This proves admissibility throughout the disk.

The derivative of \(F\) on each real radius is positive, and the map is odd. Its inverse germ therefore escapes at the two image points \(\pm D\), where
\[
 D=\int_0^1\exp(P(r^2))\,dr,\qquad
 0.51776027150914938498\le D\le0.51791652150914938513.
\]
The lift along the positive ray tends to the source point 1 and cannot extend inside the open unit disk across this value. The negative ray is its reflection. To certify the integral, the checker verifies \(\sum_{k=1}^j k n_k<0\) for every \(j\). Abel summation gives \(P'(u)<0\) on \([0,1]\). Left and right endpoint sums on 6,400 equal intervals now bound the integral, with outward-rounded exponential evaluations.

For *any* choice of center \(w=w(F)\), the two true projected clearances are \(D-\Re w\) and \(D+\Re w\). Their minimum is at most \(D<0.517917\). Thus even exact knowledge of **all** coefficients, all source windows and the true radial escape lengths cannot prove 0.520 by requiring \(R_\theta-\Re(we^{-i\theta})\ge R\) on every original ray. This limits the specified proof inequality. The optimum inverse disk of \(F\) and the true constants are different quantities.

## 5. Arithmetic and reproduction

Run the verifier in isolation with a standard Python 3 interpreter.

```sh
python3 -I -B verify_r2.py
python3 -I -B verify_r2.py --scalar
```

All three data streams are embedded. They store the cut banks, the binary coefficient tree with corner centers, and one profile index per leaf, band, and source sector, in that order of indexing. The executable proof uses the Python standard library and integer arithmetic. The optimization that suggested the witnesses is absent from the trusted computation. The analytic interval scale is \(10^{-20}\), the log-plane scale is \(10^{-8}\), and coefficient-box coordinates are in units of \(1/65536\). Angles use 65,536 ticks per turn, with 512 source and image bins. Disk centers use units of \(10^{-7}\).

For \(\log\), powers of two and reciprocation reduce the calculation to \([1,2]\). The atanh series through power 47 and its geometric tail enclose the result. For \(\exp\), halve to \([0,1/2]\), sum through degree 20 with twice the next term as upper tail, square back, and use reciprocation for negative arguments. Machin’s formula and the alternating arctangent series enclose \(\pi\). The alternating sine series through degree 23 with the next term encloses sine on a quadrant, and exact symmetries extend it around the circle. Integer square root with outward rounding handles square roots. The row multipliers are nonnegative integers divided by \(10^{14}\). Each annular exponential tangent has a positive rational slope with denominator \(10^7\). Its intercept derives from a freshly enclosed logarithm. All final clearance integers have the common denominator \(4000\cdot10^7\cdot10^8\cdot65536\). The factor 4000 combines the four Bernstein controls and radii measured in thousandths.

The default arithmetic packs four controls at eight corners into 32 integer digits of 64 bits. Source digits have a common positive bias of \(2^{56}\). Upper bounds on their absolute unshifted values, on all signed accumulated distances, and on final offsets are checked before digit extraction. A guard bit makes subtraction compare all digits independently. Componentwise minima use partial blocks and dyadic ranges of complete blocks. Reduction modulo \(2^{64}-1\) gives the sum of the 32 biased digits because the verified sum is smaller than the modulus. That sum selects a tangent and whether to use the band. The eight corner sums then occupy 128-bit digits for distance accumulation. The widening operation preserves bitwise unions, and the verifier checks its action on every individual input bit. The alternative implementation uses ordinary signed integers for each control and each corner. Both modes reconstruct the analytic inequalities and the complete box cover. On systems with `fork`, up to eight workers check disjoint leaves and the parent consumes every result.

The cover has **887 nodes and 444 certified leaves**. The standalone file occupies 2,524,258 bytes. On CPython 3.14.9, the packed run exited 0 in 173.76 seconds elapsed (105.10 seconds of user CPU time). The scalar run exited 0 in 340.48 seconds elapsed (360.22 seconds of user CPU time). Both printed the exact fraction in the theorem and the same two obstruction intervals. The SHA-256 digest of `verify_r2.py` is `85efdfb995aa74acb793cf9fece1ee810b6e8664bf1cf0daa140dbdb6b6b905f`.

The proof and certificate are ready to start a Lean 4 formalization. The analytic bridge to the finite calculation consists of the record-radius inequality (1), the angular bounds (2) and (3), and the box interpolation argument. The two Python replays exercise different arithmetic implementations of the corner calculation. Independent mathematical review and a Lean proof are still outstanding.
