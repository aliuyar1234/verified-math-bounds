# How to pass a forbidden chord to weak limits

This note supplies the trace arguments used in the proposed lower bound of ten in [TEN_PROOF.md](TEN_PROOF.md). They follow the approach of [Pelleriti, Sections 2, 5 and 6](https://lemmata.iol.berlin/three-space-nine). In particular the compatibility argument is due to Pelleriti. The point of giving details here is that the local calculations are used with different numbers of labels, with closed supports obtained by minimizing a list of allowed labels, and sometimes with several kinds of limiting samples at once.

Use normalized area on the unit sphere, normalized length on its circles and Haar probability on the rotation group. All sets to be sampled are Borel. An independence assumption on two sets, which may coincide, means no unit chord has one end in each. We may discard null sets first. If independence is only for almost all chords, retain the density-one points of the respective sets. This suffices for exact independence. Indeed the endpoint of a common small random rotation of a fixed chord on the sphere has density $O(r^{-2})$ in a radius-$r$ patch, as calculated in [the five-color proof](FIVE_PROOF.md). The group distribution is absolutely continuous, so at two density-one points the rotated chord would violate the almost-everywhere condition with probability tending to one. In space use a small random translation as well, as in [the component proof](COMPONENTS.md). No independence of the two random endpoint positions is needed.

## 1. Sampling and support

In three-space take spheres $p_n+u$ with $p_n\to p$ and $u\in S^2$. In the spherical problem take circles
\[
 R_n(\sqrt{1-h_n^2}\cos t,\sqrt{1-h_n^2}\sin t,h_n)
\]
where $R_n$ tends to a fixed rotation and $h_n\to1/2$. We use samples on which the assignment covers almost every parameter. For example, almost every center in a spatial ball is suitable, and on the two-sphere almost every height in a fixed frame is suitable. The latter follows since longitude and height give product area measure. We can approach the desired samples from either specified open side.

Take weak subsequential limits of all label indicators simultaneously in $L^2$ of the parameter space. This uses boundedness and weak sequential compactness. Every coordinate is nonnegative, the sum is one almost everywhere, and a coordinate is zero almost everywhere on any open parameter region sent into the complement of the closed support of its label. For the last point remove the part of the original set outside its essential support before sampling. Work on countably many smaller compact patches inside the open region. The same proof applies if the sampled region is eventually in an open absence patch on one side of the limiting sample, with this condition uniform on each smaller patch.

A weak limit of such traces at approaching frames or centers is itself a trace, provided the limiting frames converge in the chosen coordinates. Choose a countable dense list of $L^2$ tests. At index $n$ realize the first $n$ tests within $1/n$ for every coordinate by a sample at distance below $1/n$ from the parameters defining the trace there. Uniform boundedness extends convergence from this list to all tests. These arguments apply separately to a finite or countable family. We use simultaneous conclusions up to a union of countably many exceptional null sets.

## 2. Two traces

Suppose two label classes are independent across one another. On a given limiting sphere or circle take any two traces. For almost every unit chord on that sample, the product of the first label's trace at its first end and the second label's trace at its second end is zero. This applies also to two independently indexed copies of one sequence.

Here is a local proof treating both dimensions. On the limiting parameter manifolds write the chord equation as $\Psi(a,b)=0$. Both partial differentials are nonzero. On the sphere it is $a\cdot b-1/2=0$, with nonzero tangential gradients. On the circle the corresponding expression is $(1+3\cos(a-b))/4-1/2$, with step $\pm\theta$ where $\cos\theta=1/3$. For nearby sample pairs the actual equation in local smooth coordinates is a $C^1$ perturbation. Solve for one target coordinate $b_1$ as a function of $a_1$, the remaining coordinates $a',b'$, and the sample parameters. Use coordinates with both selected derivatives nonzero. On smaller rectangles the derivative in $a_1$ of this solution is bounded above and bounded away from zero in absolute value, uniformly in the parameters. This holds by the implicit function theorem. It also gives a reverse parametrization. The other coordinates are absent in the circle case.

If the first sample is held fixed and the second tends to its limiting position, a fixed bounded function on the first sample, pulled back to the reverse parametrization, converges strongly in $L^2$ on the rectangle. For continuous functions this is uniform convergence on compact subsets. For general $L^2$ functions approximate by continuous ones and use the uniform change-of-variables bound, integrating also over the bounded auxiliary coordinates. Use a compactly supported test, shrinking rectangles if needed. The second sample indicators in these coordinates only depend on $b$ and converge weakly, since the extra coordinate $a'$ is simply integrated out. Thus the product with the fixed first label, zero before the limit, is zero almost everywhere after the limit. Change back to the forward parametrization, a nonsingular operation. Now the second label is a fixed $L^2$ trace, so the same reasoning with roles exchanged takes the limit on the first sample. One uses the same smaller rectangles for all sufficiently late indices. A countable cover proves the assertion. Smooth surface volume on the limiting incidence manifold is equivalent to the uniform-chord law, since this latter law is the invariant probability on a transitive compact rotation orbit. For a circle take the two step signs separately.

This argument does not pass to a limit of products of two merely weakly convergent functions along a single joint subsequence.

## 3. A trace against the ambient coloring

A label with positive trace at a parameter is absent from almost every unit neighbor of the corresponding limiting point, for almost every such parameter. The ambient assignment covers almost every such neighbor as well.

For spatial sampling the second endpoint is $p_n+u+v$ with $u,v$ uniform independent unit vectors. Their sum has a density in space. Indeed its length has density $s/2$ on $0<s<2$ and the law is rotation invariant. Consequently the indicator at this endpoint converges strongly in $L^2(du\,dv)$ to the indicator at $p+u+v$. To see this approximate a bounded compact-domain indicator by continuous functions in ordinary volume with values in $[0,1]$. The translated densities have uniformly absolutely continuous integrals, by translation of the exceptional sets and absolute continuity of the integral of a fixed integrable density. The approximation error is therefore uniformly small. Equivalently first truncate the density. Now test the chord exclusion against the weakly converging first endpoint and integrate the nonnegative product. This proves the claim and the coverage assertion follows from the same density.

On the unit two-sphere let $p_n$ be the north axis of the frame, $y$ the sampled latitude point and $w$ a uniform unit neighbor of $y$. Its height about $p_n$ has the form
\[
 s=h_n/2+(\sqrt3/2)\sqrt{1-h_n^2}\cos v,
\]
with $v$ uniform in a period, independent of the longitude $t$ of $y$. At fixed $v$ its longitude is $t$ plus an offset depending only on $h_n,v$ in that frame. One can simply take $w=y/2+(\sqrt3/2)(e\cos v+f\sin v)$ using the unit tangent $e$ toward the pole and the other unit tangent $f=y\times e$. Thus the maps to $w$ converge uniformly. The endpoint densities relative to uniform area are rotations of rescaled one-dimensional arcsine densities in height. They have uniformly bounded $L^{3/2}$ norm for all sufficiently large $n$, since the amplitude tends to $3/4$ and the inverse square-root endpoint singularities have integrable $3/2$ power. Hölder's inequality and continuous approximation again give strong convergence in $L^2(dt\,dv)$ of the second indicator. This also proves coverage at the limiting second endpoint. The weak first limit therefore gives the assertion.

These proofs apply with any finite alphabet. For the almost-everywhere statements one only needs the second endpoints to have the appropriate measure class. In particular there is no assumption of coverage on every exceptional circle of a merely measurable assignment.

## 4. Finding a trace for each persistent spherical pair

Here is the analytic proof for use with the original definition of persistence in the five-color proof. [The alternative component proof](COMPONENTS.md) does not require this step. Let $M$ average on the circle of unit neighbors. For every $g\in L^2(S^2)$,
\[
 \int_{|x-y|<r}|Mg(x)-Mg(y)|^2\,dx\,dy=o(r^3).
\]
In fact the mean square increment at chord length $s$ is
\[
 2\sum_{l\ge0}|P_l(1/2)|^2[1-P_l(1-s^2/2)]\,\|\Pi_l g\|_2^2.
\]
This follows from the spherical addition theorem and the eigenvalues of circular averaging. The integral formula
\[
 P_l(\cos b)=\frac{1}{\pi}\int_0^\pi(\cos b+\mathrm i\sin b\cos t)^l\,dt
\]
gives $|P_l(1/2)|=O((1+l)^{-1/2})$ by bounding the absolute integrand by $\exp(-3l\sin^2 t/8)$ and using the chord bound for sine on each half. Differentiating twice in $b$ bounds the second derivative by $l^2$ for $l\ge1$ since the base and its first two derivatives have modulus at most one. The first derivative vanishes at zero. Thus $1-P_l(1-s^2/2)=O(\min(1,l^2s^2))$ for small $s$, uniformly. The product in the sum is $O(s)$ uniformly and $o(s)$ for each fixed $l$. Dominated convergence gives $o(s)$ for the mean square. Integrate with density $s/2$ up to $r$.

For a persistent pair $i,j$ and every neighborhood of $p$ there are pairs of actual $i,j$ points there, at distance $<r$, of product measure at least $c r^3$ for some $c>0$ along a sequence tending to zero. On $j$ the circular average of the $j$ indicator vanishes. The estimate just proved implies that on the first endpoints of some such pairs this average is arbitrarily small. We can choose the first endpoints among centers where coverage holds on their circles, by Fubini and the positive measure of the pairs. The $i$ average at those points is zero by independence. Shrinking the neighborhoods to $p$ and taking a weak subsequence gives a trace missing both labels. The spatial analogue is proved in Section 1 of [the spatial link proof](SPATIAL_LINKS.md).

## Scope

All uses of weak limits in the five-color and nine-color proofs have the forms above, or the same local change of variables with two different limiting circles. In the latter application the nonzero derivative conditions have to be checked on the branch in use. The argument does not turn weak limits into pointwise convergence, or compactness of the averaging operator into a uniform bound on all circle restrictions.
