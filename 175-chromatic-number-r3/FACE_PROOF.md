# A face circle and the last eight-vertex link

This note gives a short exact-distance obstruction for the nonsuspension in the [spatial link reduction](SPATIAL_LINKS.md). It also supplies a shortcut for the pentagonal suspension. The elementary finite tests are in [face_check.py](face_check.py).

## Ordered chords in three colors

Let $U$ be open on the unit sphere, colored up to area zero with three measurable independent sets named $0,1,2$. Assume the closed essential supports of $0$ and $2$ meet at only finitely many points of $U$. Discard the portions off the supports. On the space of ordered unit chords in $U$ whose endpoints avoid these finitely many points, the sign of the label change is almost everywhere a **locally constant sign**. Here and below “almost everywhere” for chords refers to a common uniform rotation of one ordered unit chord.

To prove this fix such a chord $(a,b)$. In small neighborhoods each end has a palette contained in either $\{0,1\}$ or $\{1,2\}$, by removing the absent extreme. If the palettes differ then among distinct labels the sign is determined. If the same two labels suffice in both neighborhoods, their assignments to the first and second endpoints are locally constant almost everywhere in the space of ordered chords.

Here are details of the latter assertion. Identify the ordered chords near $(a,b)$ with rotations $R$ near the identity using $(Ra,Rb)$. Write $f(R)$ for the first label, defined almost everywhere. It agrees almost everywhere with the other label of the two-element palette from the one at $Rb$. Consequently $f$ is invariant almost everywhere under each fixed small right rotation about $a$ or $b$ as long as it is evaluated in the indicated neighborhoods. For the first axis just use the first endpoint. For the second use the second endpoint and right invariance of Haar measure. This applies to any fixed finite product if all intermediate evaluations are in the neighborhoods.

Write $X,Y$ for rotations through the specified angles about $a,b$. The products
\[
 X(s)Y(t)X(d)Y(u)X(-d)
\]
include an open neighborhood of the identity for arbitrarily small fixed nonzero $d$, with $s,t,u$ small. The derivative at the origin has axes $a,b,X(d)b$, which are independent since $a\cdot b=1/2$ and $\sin d\ne0$. Take $d$ and then the parameter neighborhood sufficiently small that all intermediate rotations are allowed on a common smaller neighborhood. Thus for each right multiplier $Q$ in some identity neighborhood, $f(R)=f(RQ)$ for almost every $R$ sufficiently close to the identity, in a fixed neighborhood. By Fubini and the substitution $S=RQ$, $f(R)=f(S)$ for almost all pairs in a smaller neighborhood squared. This proves constancy. Local signs agree on overlaps since every nonempty open set of ordered chords has positive measure. A countable subcover gives the assertion.

Consider now an open neighborhood $U$ of an arc on a small circle, parametrized by longitude $t$. Write $\lambda$ for its signed height and
\[
 \delta(\lambda)=\arccos\!\left(\frac{1/2-\lambda^2}{1-\lambda^2}\right)
\]
for the longitude step corresponding to a unit chord, assuming $|\lambda|<1/2$. Such an arc cannot have longitude length **greater than $3\delta(\lambda)$** if the preceding support hypothesis holds.

Indeed choose a compact subarc containing four points at three successive such steps. Continuous sliding of the ordered chord through this arc connects all three consecutive chords. A sufficiently small common rotation preserves containment in $U$, and almost every such rotation makes the whole compact arc miss the finitely many exceptional points. This follows by applying the inverse rotation to each point, since a rectifiable arc has zero area. Also almost every rotation makes the three actual chord signs agree with the locally constant signs above, simultaneously, and the endpoints are colored. Along the resulting path of chords the local sign is constant. Four strictly increasing or four strictly decreasing labels are impossible.

## Obtaining a long arc from one face

Use a face $F$ of the spatial link. As in the link reduction discard null sets to have exact independence of each label, including across angular states sharing it. Take
\[
 D=\{2w/|w|^2:0\ne w\in K_F-p\}.
\]
It contains two distinct vectors $v_1,v_2$ and has unbounded norm, by connectedness of the continuation. Choose $v_j'\in D$ with norms tending to infinity and $L_j=(v_1+v_2+v_j')/3$. Pass to a subsequence so that $L_j/|L_j|\to h$, a unit vector.

An angular state touching $F$ uses a vertex of $F$ either on the inside or on the outside. Its closed essential support therefore satisfies all inequalities $u\cdot v\ge1$ for $v\in D$, or all reverse inequalities, respectively. Split by orientation before taking these supports. On the circle $u\cdot L_j=1$ the only possible points of such support satisfy
\[
 u\cdot v_1=u\cdot v_2=1 .
\]
This fixed exceptional set has at most two points and no antipodal pair. A closed arc of longitude length strictly greater than $\pi$ on the limiting great circle $u\cdot h=0$ avoids the set. Indeed two nonantipodal points leave a gap greater than $\pi$, and the conclusion also holds for fewer points. Use a converging choice of frames to transfer that compact longitude interval to the circles $u\cdot L_j=1$. They have heights $\lambda_j=1/|L_j|\to0$ and still avoid the fixed set for large $j$. Their transferred arc length **in longitude** exceeds $3\delta(\lambda_j)$ eventually since $\delta(0)=\pi/3$. The entire arc then has an open neighborhood avoiding the closed supports of all states touching $F$.

Thus it is impossible that the remaining states on this neighborhood give three measurable independent classes with any two of their essential supports meeting at only finitely many points. Use these two classes as the two extremes in the first part.

## Application

For the order-eight link with triangles
\[
 014,015,046,056,147,157,236,237,246,247,356,357
\]
take $F=014$. The only remaining states are the exterior singleton and the two pairs $25,67$. The supports of the two pair classes can meet in only finitely many points. In any chosen orientations, the vertex 2 is on a common face with the member of $67$ on the opposite side. Indeed the faces $236,237$ are available. At a meeting of the oriented supports the two opposite inequalities for this common face imply equality against any two of its distinct inverted vectors, giving at most two points. Take the union over the four orientation choices. This contradicts the arc result.

For the pentagonal suspension take $F$ consisting of base edge $01$ and the top pole. The only remaining states are the exterior labels $E_1,E_2$ and pair $24$. The **finiteness** of the intersection of the supports of $E_1,E_2$, proved in the [pentagonal argument](PYRAMID_PROOF.md), is sufficient for the very same contradiction. No assertion about a positive tolerance in the forbidden length is involved.
