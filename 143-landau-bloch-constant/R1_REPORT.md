# A uniform lower bound for the locally univalent Bloch and Landau constants

## Theorem

For the locally univalent Bloch constant and Landau's constant,
\[
 \boxed{\displaystyle
 L\ \ge\ B_\infty\ \ge\
 \frac{1672810669573}{3276800000000}
 =0.51050130297027587890625\ >\ 0.5105 .}
\]
Every locally univalent holomorphic map of the unit disk with derivative 1 at the origin has this lower bound on its supremal inverse-disk radius. For an arbitrary holomorphic map with that normalization, its image has this lower bound on its supremal disk radius. The gain over the upper endpoint of Wikström's full lower-bound enclosure exceeds \(0.00047077006\). Rademacher's conjectured value remains about \(0.03275766237\) higher.

Wikström's September 2026 certificate has minimum \(0.5100305329006052049176652\pm4.18\cdot10^{-26}\). We compare with this full enclosure. That proof uses degree 24, 776 sources and seven real coefficient coordinates. Its \(0.5165\) diagnostic suppresses an interpolation loss on an earlier cover. The November preprint uses omitted-value constraints for globally injective maps and proves a bound for a different constant. Here the center varies with the three real coordinates of the coefficients of degrees two and three in the logarithm, and the proof constructs an inverse throughout the resulting disk. [Wikström, September](https://arxiv.org/abs/2609.23236) · [Wikström, November](https://arxiv.org/abs/2610.34580)

## 1. Normalization and transfer

Write \(r(f)\) for the supremum of the radii of open Euclidean disks on which \(f\) has a holomorphic right inverse into the unit disk \(D\). The center may be any image point on the chosen sheet. Write \(\lambda(f)\) for the supremum of the radii of disks in \(f(D)\). The infima of these quantities over, respectively, locally univalent and arbitrary holomorphic maps with \(f'(0)=1\) are \(B_\infty\) and \(L\).

For locally univalent \(f\), put \(f_s(z)=f(sz)\), \(0<s<1\). The continuous quantity \((1-|z|^2)|f_s'(z)|\) vanishes on the boundary and attains a maximum \(M\ge s\) at \(b\in D\). Let \(T\) be a disk automorphism with \(T(0)=b\). Subtract \(f_s(b)\) from \(f_s\circ T\) and divide by \((f_s\circ T)'(0)\), of modulus \(M\). The resulting \(F\) satisfies
\[
 F(0)=0,\qquad F'(0)=1,\qquad (1-|z|^2)|F'(z)|\le1 .
\]
Indeed \((1-|z|^2)|T'(z)|=1-|T(z)|^2\) by the automorphism formula. An inverse disk for \(F\) gives one scaled by \(M\) for \(f_s\) by undoing the affine map and composing the inverse with \(T\). Multiplying this inverse by \(s\) gives one for \(f\). Thus a uniform bound \(R\) on this normalized class gives \(r(f)\ge sR\) for all \(s<1\), hence \(r(f)\ge R\).

For arbitrary \(f'(0)=1\), the region \(\Omega=f(D)\) is open and connected. If its complement has at most one point, it contains arbitrarily large disks. Otherwise the universal covering surface of \(\Omega\) is conformally \(D\). Indeed uniformization gives the sphere, plane or disk, the compact case is impossible by the maximum principle, and the plane is impossible by little Picard applied to the covering map. Choose the universal cover \(P:D\to\Omega\) over \(f(0)\) at 0. Simple connectedness gives a lift \(h:D\to D\) fixing 0 with \(f=P\circ h\). It is holomorphic by local inversion of the covering. Schwarz's lemma gives \(|P'(0)|=1/|h'(0)|\ge1\). Affine normalization of the locally univalent \(P\) gives \(r(P)\ge |P'(0)|B_\infty\). All its inverse disks lie in \(\Omega\), proving \(\lambda(f)\ge B_\infty\) and \(L\ge B_\infty\).

## 2. Positive trigonometric tests and coefficient bounds

For a normalized locally univalent \(f\), integrating \(f''/f'\) gives the unique logarithm \(g=\log f'\) with \(g(0)=0\). Put \(q(s)=-\log(1-s^2)\). Then \(\Re g(z)\le q(|z|)\). Along each radius \(q(s)=s^2+O(s^4)\). Choosing the argument to maximize the first coefficient forces \(g'(0)=0\), then the same comparison yields \(|c_2|\le1\) in \(g(z)=\sum_{k\ge2} c_kz^k\). The normalization \(f(z)\mapsto e^{-i\theta}f(e^{i\theta}z)\) rotates \(c_k\) by \(e^{ik\theta}\). After making \(c_2=a\ge0\), rotation by \(\pi\) changes the sign of \(c_3\) and complex conjugation reflects it. Thus we may write \(c_3=p+iv\) with \(a,p,v\ge0\). These operations preserve all disk radii.

On the circle of radius \(s\), the nonnegative function \(q(s)-\Re g(se^{it})\) has mean \(q(s)\) and Fourier coefficient at \(k\ge2\) equal to \(-c_ks^k/2\). The modulus of a Fourier coefficient of a nonnegative function is at most its mean, giving
\[
 |c_k|\le 2q(s)s^{-k}.
\]
In particular \(|c_k|\le16\) through \(N=36\), using \(s=0.99\), and for \(r<0.97\) the omitted terms have total modulus at most
\[
 T(r)=2q(0.97)(r/0.97)^{37}/(1-r/0.97).
\]

For real weights \(w_0,\ldots,w_N\) of positive squared norm, put \(h_k=\sum_{j=0}^{N-k}w_jw_{j+k}/\sum_{j=0}^N w_j^2\). Integrate the same nonnegative function against \(|\sum w_j e^{ij(t-\alpha)}|^2/\sum w_j^2\), with measure \(dt/(2\pi)\). Expansion and orthogonality give
\[
 \Re\sum_{k=2}^N c_k s^k h_k e^{ik\alpha}\le q(s).
\]
This proves positivity for every test vector actually used, regardless of how its integer entries were discovered. Averaging the tests at \(\pm\alpha\) replaces \(e^{ik\alpha}\) by \(\cos(k\alpha)\). A second type of row evaluates the original inequality at \(se^{i\alpha}\), truncates it and adds \(T(s)\) on the right. Symmetric averages are available for both types. The taper used in a subset of the moment rows is \(w_j=(j+1)(37-j)\).

For rows \(Ax\le b\), objective \(d\) and any nonnegative vector \(y\),
\[
 d^Tx\ge -b^Ty+(d+A^Ty)^Tx .
\]
This follows from \(y^T(b-Ax)\ge0\). The verifier retains the low-coordinate terms of the residual explicitly and subtracts \(16\) times the sum of absolute values of its other coordinates.

### Reducing the coefficient box

At any rotation let \(x=\Re(c_2e^{2i\phi})\), \(y=\Re(c_3e^{3i\phi})\). Applying the preceding identity with objective \(-y\) gives certified inequalities \(y\le A+Bx\), shown by the checker to imply \(|c_3|<3\) by choosing the phase of \(c_3\). Rotation by \(\pi\) gives the same cap on \(-y\). A dual for \(\Re c_4\) gives \(\Re c_4\ge-4.04\) in every rotation. Evaluating at real \(t>0\) then yields additional caps
\[
 y\le q(t)/t^3-x/t+4.04t+
 \frac{2q(0.85)}{0.85^5}\frac{t^2}{1-t/0.85}.
\]
The last term follows by summing the coefficient bounds from degree five. Each rotation gives linear cuts on \(a,p,v\), since \(x=a\cos2\phi\) and \(y=p\cos3\phi-v\sin3\phi\).

We also use \(p^2\le32(1-a)\). At \(s=4/5\) the Fourier bound gives \(|c_3|<4\) and \(|c_k|<5(5/4)^{k-4}\) for \(k\ge4\), rechecked with outward rounding. At real \(0<t\le1/4\), bound the tail from below, use \(q(t)\le t^2+t^4/(2(1-t^2))\), and divide by \(t^3\). This gives \(p\le (1-a)/t +t[1/(2(1-t^2))+5/(1-5t/4)]\le(1-a)/t+8t\), since the bracket at \(1/4\) is \(1288/165<8\). For \(1/2\le a<1\) take \(t=\sqrt{(1-a)/8}\), and for \(a=1\) take the limit at zero. For \(a<1/2\) use \(p<4\).

## 3. Inverse rays and the baseline

Here is a short proof of the required Liu–Minda inequality. For \(|\xi|=1\) and \(\Re t>0\), set \(z=\xi t/(1+t)\) and \(H(t)=2\log(1+t)-g(z)\). Direct substitution gives \(\Re H(t)\ge\log(1+2\Re t)>0\). Moreover \(H(t)=2t+O(t^2)\) near 0. Schwarz–Pick in the right half-plane, applied at \(t\) and positive \(x\), gives
\[
 \frac{\Re H(t)\Re H(x)}{|H(t)+\overline{H(x)}|^2}
 \ge \frac{x\Re t}{|t+x|^2}.
\]
This is the disk Schwarz lemma after conjugating source and target by their half-plane automorphisms. Divide by \(x\) and let \(x\downarrow0\). For positive \(t\) it gives \(\Re(1/H(t))\ge1/(2t)\), hence \(\Re H(t)\le2t\). Put \(t=r/(1-r)\). We obtain
\[
 |f'(r\xi)|\ge \ell(r)=\frac{\exp(-2r/(1-r))}{(1-r)^2},\qquad
 E(r)=\int_0^r\ell(s)\,ds=\frac{1-\exp(-2r/(1-r))}{2}.
\]
In particular \(E(1-)=1/2\). [Liu and Minda](https://doi.org/10.1090/S0002-9947-1992-1055809-0)

Continue the inverse germ at zero along \(te^{i\theta}\). Write \(\gamma(t)\in D\) for its lift and \(R_\theta\) for the maximal length. If \(R_\theta<\infty\), the lift leaves every compact subset. Otherwise a subsequence tends to \(z_*\in D\) over the endpoint. The inverse on a neighborhood of \(z_*\) agrees with the continued branch at one of these subsequence points by local uniqueness and extends it along the remaining segment past the endpoint. Therefore \(|\gamma(t)|\to1\).

Any piecewise continuous nonnegative lower bound \(\omega(|z|)\) for \(|f'|\) along the lift gives \(R_\theta\ge\int_0^1\omega\). Indeed on a compact initial segment of the lift its image length dominates \(\int\omega(|z|)|d|z||\), which dominates the difference of the primitive of \(\omega\) between the endpoint radii. One can first apply this to continuous minorants increasing to \(\omega\) at its continuity points, for example \(\inf_s(\omega(s)+n|r-s|)\), and use monotone convergence. This also covers a lift repeatedly crossing the same annulus. Consequently the baseline contribution on any annulus \([u,v]\) can be replaced by any certified integral there, using the pointwise maximum of \(\ell\) and the proposed lower function.

The union \(S_0\) of the radial segments \(0\le t<R_\theta\) is open and carries one holomorphic inverse. To see this, cover a given compact segment by a finite chain of inverse neighborhoods, subdividing the parameter so that each closed subsegment is inside its neighborhood and the branches agree near successive joints. All sufficiently small perturbations of the endpoint keep these subsegments in the same neighborhoods and joints in the overlap neighborhoods. Uniqueness gives the same final inverse near the endpoint, which extends a little farther. This proves both assertions and justifies moving the disk center anywhere inside \(S_0\).

## 4. A radius-dependent dual bound without sampling paths

Fix a reference radius \(V\) and \(t\le V\). At source angle \(\phi\) apply the rows of Section 2 to \(g((t/V)e^{i\phi}\zeta)\). Its \(k\)-th coefficient is \((t/V)^kc_ke^{ik\phi}\), and the row at radius \(s\) now has right side \(q(st/V)\), plus the original conservative \(T(s)\) for point rows. For the objective \(\sum_{k=2}^{36}V^k\Re((t/V)^k c_ke^{ik\phi})\), use one stored dual. The omitted target tail is bounded by \(T(V)\). The result is a lower bound for \(\Re g(te^{i\phi})\) of the form
\[
  -C-\sum_j y_jq(s_j t/V)
   +(t/V)^2 U_2(\phi)+(t/V)^3 U_3(\phi).
\]
Here \(C\) includes all absolute residuals, row tails and the target tail. Each \(U_k\) is a real linear functional of \(c_ke^{ik\phi}\). All weights \(y_j\) are nonnegative.

On a subannulus \([l,h]\) the negative sum is concave in \(t\), because \(q''(s)=2(1+s^2)/(1-s^2)^2>0\). In the variable \(t/V\) the second derivative of the last two terms is bounded above by \(K=2\|U_2\|_1+18\|U_3\|_1\), where the norms sum the absolute values of the real linear coefficients, before insertion of \(c_k\). This uses \(|c_2|\le1,\ |c_3|\le3\). A function with second derivative at most \(K\) lies above the chord of its endpoint values minus \(K((h-l)/V)^2/8\). Indeed the chord-subtracted function plus \(K(x-l/V)(h/V-x)/2\) is concave with zero endpoints in the scaled variable \(x=t/V\).

The checker retains some curvature from the negative row sum. In the scaled variable its second derivative is at most \(-\sum_j y_js_j^2 q''(s_j l/V)\), since \(q''\) is increasing. Subtract this sum from \(K\) and round upward to obtain \(M\). If \(M\ge0\), use the chord penalty above with \(M\). If \(M<0\), the lower function is above its chord by at least \((-M)(t-l)(h-t)/(2V^2)\). After the exponential tangent below, integration adds at least \(e^b(-M)(h-l)^3/(12V^2)\). On each subannulus the verifier credits only the smallest such nonnegative bonus among its witnesses (zero from any witness with nonnegative \(M\)). Equivalently, every witness supplies the same lower quadratic term after multiplying by its tangent slope and taking the smallest coefficient. This common term remains valid as the source cell changes.

Finally \(e^z\ge e^b(1+z-b)\) for real \(z,b\). Each witness stores a rational tangent point \(b\). The last two inequalities give an affine lower bound in \(t\) for \(|f'|\), determined by two endpoint values. The code stores each endpoint with the factor \((h-l)/2\) already applied. On one source angle cell the trigonometric coefficients are bounded below after multiplication by their signed slopes. The remaining variables \(a,p,v\) are nonnegative, so the resulting lower endpoints are affine in those three variables.

For a fixed image bin and subannulus, take the minimum over all allowed source cells **separately at each radial endpoint**. The resulting chord is a lower bound at every intervening radius, even if the lift changes source cells inside the annulus. Integrating adds its two stored endpoints and the common curvature bonus. The verifier chooses one common witness for the two endpoints of each source cell.

## 5. Which source directions can meet an image ray?

Let \(0<r<s<1\), \(K=\operatorname{artanh}(s)/s\), \(\gamma=1/K\), \(D_s=K-\gamma\) and \(\tau=r/s\). Integration of the Bloch upper bound along a radius gives \(|f(w)|\le\operatorname{artanh}|w|\). Since \(\operatorname{artanh}(x)/x\) increases by its positive power series, \(H(\zeta)=f(s\zeta)/(s\zeta K)\) maps the disk into the closed unit disk, with \(H(0)=\gamma<1\). Its expansion starts with \(\gamma+(c_2s^2/(3K))\zeta^2+(c_3s^3/(4K))\zeta^3\), by \(f'=\exp g\).

For \(\mu_b(w)=(w-b)/(1-\bar b w)\), Schwarz's lemma twice gives \(\chi=\mu_\gamma(H)=\zeta^2\psi\) with \(|\psi|\le1\). Expansion gives \(\psi(0)=c_2s^2/(3D_s)\), \(\psi'(0)=c_3s^3/(4D_s)\). If \(A,C\) are upper bounds for \(|c_2|,|c_3|\), put
\[
 b=A s^2/(3D_s),\quad
 \kappa=\min(1,C s^3/[4D_s(1-b^2)]),\quad
 \eta=(\kappa+\tau)/(1+\kappa\tau).
\]
Use these expressions only for \(b<1\). Then \(\mu_{\psi(0)}(\psi)/\zeta\) is a disk map with value of modulus at most \(\kappa\) at zero. Schwarz–Pick gives modulus at most \(\eta\) for \(|\zeta|\le\tau\). Applying the inverse automorphism yields
\[
 |\chi|\le\delta=\tau^2(b+\tau\eta)/(1+b\tau\eta).
\]
Here the disk-map estimate follows from \(|\mu_d^{-1}(z)|\le(|d|+|z|)/(1+|d||z|)\), obtained by maximizing over the angle, and the same expression is increasing in both moduli. Finally \(H=(\gamma+\chi)/(1+\gamma\chi)\). The image of \(|\chi|\le\delta<1\) has center \(\gamma(1-\delta^2)/(1-\gamma^2\delta^2)\) and radius \(\delta(1-\gamma^2)/(1-\gamma^2\delta^2)\), as follows by squaring \(|H-\gamma|\le\delta|1-\gamma H|\). When their ratio is strictly below 1 its extreme argument is the arcsine of the ratio. Thus
\[
 |\arg(f(z)/z)|\le \arcsin\!\big(\delta D_s/(1-\delta^2)\big),\qquad |z|\le r .
\]
The verifier minimizes valid upper bounds over the supplied rational scales and otherwise allows a full circle.

A further directional refinement retains the known quadratic coefficient. Write \(f'(z)=\sum d_kz^k\). Then \(d_0=1,\ d_1=0,\ d_2=a,\ d_3=c_3\). On \(|z|=s\), orthogonality and Bloch normalization give \(\sum |d_k|^2s^{2k}\le(1-s^2)^{-2}\). For \(r<s\), Cauchy–Schwarz therefore bounds
\[
 \left| f(z)/z-1-az^2/3 \right|
 \le |c_3|r^3/4+
 \sqrt{\big((1-s^2)^{-2}-1\big)
       \sum_{k\ge4}\frac{(r/s)^{2k}}{(k+1)^2}},\qquad |z|\le r .
\]
The checker sums through \(k=10\) and bounds the rest by \((r/s)^{22}/[144(1-(r/s)^2)]\). All square roots have integer-square-root upper bounds.

On one of 64 source sectors and a radial subannulus \([l,h]\), enclose the real and imaginary parts of \(1+az^2/3\) in a rectangle, using the coefficient box. Denote the last error bound by \(e\). If the upper bound for \(\Im(e^{-i\alpha}(1+az^2/3))\) is at most \(-e\), then \(\arg(f(z)/z)\le\alpha\). The lower test reverses the inequality with \(e\). These tests are used only when the preceding Schwarz–Pick bound is strictly below \(\pi/2\), and \(-\pi/2<\alpha<\pi/2\), so the sign determines the order of the angles. The checker uses only offsets that pass the test or were already authorized by Schwarz–Pick. Each fine source cell is enlarged by both signed offsets. Inverting this finite incidence relation gives an enclosing interval of source cells for each image bin. Bins can be taken left-closed, right-open modulo a full turn. All bounds on them use their closures.

## 6. Why checking eight corners suffices

The root is \([0,1]\times[0,3]\times[0,3]\). At a node each linear inequality \(d\cdot x\le b\) permits contraction of a coordinate by bounding all other terms below on the current box and dividing by its signed coefficient. Rounding each endpoint outward preserves all feasible real triples. The quadratic contraction from Section 2 is applied similarly. A certified empty interval may be discarded. Each binary split shares its splitting face between its children. The checker constructs child boxes itself.

On a leaf, choose one dual for each fine source cell and subannulus, and choose a set of subannuli for each image bin. These choices remain fixed throughout the leaf. At either radial endpoint the estimate for a single source cell is affine in the triple \(x=(a,p,v)\). Write \(x=\sum_e\lambda_e e\) as the trilinear convex combination of the eight corner triples \(e\), with nonnegative weights summing to one. A collapsed coordinate may use either one of its identical endpoints. For the affine functions \(F_j\) on the allowed source cells,
\[
 \min_j F_j(x)\ge\sum_e\lambda_e\min_j F_j(e).
\]
Thus for each image bin the baseline \(1/2\) plus the sum of its **selected** annular contributions minus their baseline integrals is at least the weighted sum of the same expression at its corners. This remains true if one of the selected differences is negative at a corner. The corners themselves need not correspond to functions.

Write \(\rho_e(I)\) for these arithmetic corner values and choose a complex center \(w_e\), \(|w_e|<1/2\), at each corner. The checker proves for every corner and every \(\theta\) in the image bin \(I\) that
\[
 \rho_e(I)-\Re(w_e e^{-i\theta})\ge R.
\]
Then \(w(x)=\sum_e\lambda_e w_e\) has modulus below \(1/2\), and \(R_\theta-\Re(w(x)e^{-i\theta})\ge R\) for the actual function. A point \(te^{i\theta}\) outside \(S_0\) has \(t\ge R_\theta\); its distance from \(w(x)\) is at least \(t-\Re(w(x)e^{-i\theta})\ge R\). Hence the open disk of radius \(R\) centered at \(w(x)\) is contained in \(S_0\). Section 3 supplies its holomorphic inverse. Taking infima and using Section 1 proves the result for both constants.

## 7. Numerical trust and scope of the calculation

All accepted numerical inputs are integers. The analytic part uses integer interval endpoints in units of \(10^{-20}\), with floor and ceiling on division. The lower affine endpoint coefficients are quantized to \(10^{-8}\), charging the full slope error to the intercept using the absolute coefficient bounds. The coefficient box grid is \(1/65536\), the center grid is \(10^{-7}\), and angles are enclosed on a circle with 65536 integer ticks. The boxes represent **all real points** between their endpoints.

For \(\log x\), reciprocal reduction and powers of two reduce to \([1,2]\). With \(w=(x-1)/(x+1)\), use \(2\sum_{j=0}^{23} w^{2j+1}/(2j+1)\) with upper tail \(2w^{49}/[49(1-w^2)]\). For \(\exp x\) reduce nonnegative \(x\) by halving to at most \(1/2\), sum through degree 20 and use twice the next term for the upper tail, then square back. Negative arguments use a reciprocal. Machin's identity \(\pi=16\arctan(1/5)-4\arctan(1/239)\) follows from the tangent addition law with both resulting angles in the first quadrant. The alternating arctangent series uses 20 terms and the next term as error. The sine series on \([0,\pi/2]\) uses terms through degree 23 and the degree-25 term as error. Exact symmetries and checks for contained extrema enclose sine on intervals. Integer square root plus an upward unit suffices for the square roots. No linear-program solution or reported eigenvalue is a premise.

The eight corner values are evaluated in parallel by packing them in base \(2^{54}\). The code checks bounds before using packed operations. Each nonnegative input digit of a packed minimum is below \(2^{53}\). Adding a guard bit to every digit before subtraction gives one comparison bit per digit with no borrow across digits. Extending those bits to masks selects the smaller components. A sliding interval minimum is the componentwise minimum of two possibly overlapping blocks of length the largest power of two no greater than the interval length. Baseline sums can be signed; linearity of the packed sum and the separately verified absolute bound allow a single final bias before reading its digits.

### Rademacher's comparison value

Rademacher's upper bound is \(G=\Gamma(1/3)\Gamma(5/6)/\Gamma(1/6)\). The gamma recurrence and Euler product for \(\Gamma(1+x)\), with \(x=1/3,-1/6,1/6\), cancel the exponential factors and give
\[
 G=\frac12\prod_{k=1}^{\infty}
       \left(1+\frac1{18k^2+3k-1}\right).
\]
For \(k\ge2\) the logarithm of the factor lies between \(1/[18k(k+1)]\) and \(1/[18(k-1)k]\), using \(x/(1+x)\le\log(1+x)\le x\). After \(n\) factors the log tail lies between \(1/[18(n+1)]\) and \(1/(18n)\) by telescoping. An integer interval product with \(n=100000\) verifies \(0.5432589653<G<0.5432589654\). The upper bound \(L\le G\) is Rademacher's theorem. [Rademacher, 1943](https://doi.org/10.2307/2371689)

### Two limitations with explicit witnesses

The classical distortion extremal \(f(z)=(1-\exp(-2z/(1-z)))/2\) is normalized and locally univalent. With \(t=z/(1-z)\) its Bloch derivative norm equals \((1+2\Re t)e^{-2\Re t}\le1\), since \(\Re t>-1/2\). The map omits \(1/2\), although the origin-centered inverse extends over the open disk of radius \(1/2\) by Section 3. This proves an exact \(1/2\) ceiling for guarantees that insist on the original center.

There is also a finite-library obstruction specific to the proof above. The triple \(a=1,p=v=0\) occurs for \(f'(z)=\exp(z^2)\), since \(\Re z^2\le |z|^2\le q(|z|)\). The positive and negative imaginary source rays map into the corresponding imaginary image rays, so both source angles must be admitted by any valid localization of those rays. The log projections there have \(x=-1,y=0\). For each radial endpoint the largest weighted affine estimate available from the entire stored library is therefore at most \(\max_w(A_w-B_w)\) when the endpoint triple is \((A_w,B_w,C_w)\). Enlarge the procedure in its favor by optimizing the two endpoints independently and choosing every positive net annular gain. This gives
\[
 H=\tfrac12+\sum_{\text{bands}}\max\!\left(0,\,
  \max_w(A_{w,0}-B_{w,0})+\max_w(A_{w,1}-B_{w,1})-b_{\rm band}\right),
\]
where \(b_{\rm band}\) is the checker’s baseline cost after its common curvature credit. At either imaginary angle the computed radial lower estimate is at most \(H\). In the projected-distance shift of Section 6 the two center corrections have opposite signs. Their smaller resulting guarantee is at most \(H\), even with unrestricted box subdivision and free centers. This bounds what these fixed affine witnesses and this particular shift inequality can prove. A stronger disk theorem remains compatible with the example.

The integer evaluation gives **H = 0.51236387**. Its distance above the new bound is less than 0.001863. Thus reaching 0.515 requires changing a witness or a proof inequality. The current computation minimizes over different high coefficients in different directions and annuli. Joint control of these coefficients, especially the higher odd coefficients on opposite rays, is a concrete route for Round 2.

## Reproduction

Run the single file with a standard Python 3 interpreter. The certificate is embedded. The default and scalar modes read the same coefficient constraints, construct the complete box cover, and check its 370 leaves. Scalar mode computes every corner separately with ordinary signed integers.

```sh
python3 -I verify_r1.py
python3 -I verify_r1.py --scalar
```

The certificate has 876 cut rows, 23 reference annuli split into 46 subannuli covering source radii from 0.08 to 0.77, and 512 source and image bins. The classical baseline covers the rest of the disk. Its 739 tree nodes include 369 binary splits. All tail coefficients are accounted for. The Python entry point `certificate()` returns the decoded cut and dual data, tree, and witness selectors so each can be inspected separately. The verifier and embedded data together occupy under 1 MB.

The optional search helper fits a candidate dual on an existing annulus. For example, `python3 search_projection.py 50 -1 0` searches the annulus ending at 0.50 with real projected coefficients −1 and 0. It uses NumPy and SciPy. Its output enters a proof only after exact reconstruction in the verifier.

Both modes of the delivered file exited 0 on an Apple M5 Max with CPython 3.14.9 and printed the exact fraction in the theorem. During concurrent verification, the default run used 55.13 seconds of user CPU time and 187.96 seconds elapsed. The scalar replay used 95.71 seconds of user CPU time and 356.22 seconds elapsed. A preceding end-to-end replay of the same numerical witnesses took 97.42 seconds elapsed. The final verifier's SHA-256 digest is `2d42091231c57dbe51020b099d7e6f155f2a55cd973fc630305667adf0d565c5`.

The two replays share the analytic reductions and interval routines. They evaluate the corner arithmetic by different algorithms. This is a local computer-assisted proof without external peer review.
