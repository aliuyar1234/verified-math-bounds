# Excluding the octahedral link

This note rules out the six-vertex case of the [nine-color link reduction](SPATIAL_LINKS.md). It uses the [three-label arc argument](ANCHOR_PROOF.md). The argument is for the exact distance. The [finite check](octa_check.py) covers the sign tables, the label arithmetic and the last numerical comparisons. In particular it does not certify the topology by itself.

## 1. Four separating planes

Use a pair of opposite spatial labels on each of three axes, so a face of the octahedron is a choice of one sign on each axis. Take one face from each complementary pair using the rows of
\[
 V=\begin{pmatrix}
 1&1&1\\
 1&-1&-1\\
 -1&1&-1\\
 -1&-1&1
 \end{pmatrix}.
\]
The three exterior singletons give the three ordinary labels called $B$ in the arc argument. The three pairs of opposite vertices give three further independent classes on the direction sphere. Call them special. They may be split into their two orientations, according to which endpoint is the inside choice. These classes are proper up to the null-set discard in Section 1 of the link reduction. Split the measurable classes before taking closed essential supports. Every special class has positive area. Write $a=\pi/3$ for the forbidden angular distance.

For row $v$ and its opposite take the two translated continua $K_v-p, K_{-v}-p$ of the link result. On each choose finitely many nonzero points $x$ so the corresponding vectors $2x/|x|^2$ affinely span the set of all such vectors on that continuum. Include at least two distinct vectors. Inversion is injective and a nontrivial continuum has infinitely many points. For each of the two faces average its chosen vectors with strictly positive weights summing to one, obtaining $L_v,L_{-v}$. Set $n_v=L_v-L_{-v}$.

On an oriented special class of axis $j$ and sign $s$, the sign of $u\cdot n_v$ is $s V_{vj}$ a.e. Indeed the constituent affine forms for one face have value at least one against $u$, and those for the other at most one, in the order dictated by (1) of the link result. Equality for any fixed chosen vector is a null condition. This also proves $n_v\ne0$. At an equality point in the closed support all the constituent dot products must be one. Such points lie on the intersection on $S^2$ of two distinct affine planes with right side one, and so number at most two. If there are two, they are not antipodal. This applies to the **union** of all special supports at that plane.

The four normals are pairwise nonparallel and span three-space. In fact choose one strict test direction for each column, negating the direction if necessary to realize the given column. The four normals and their negatives realize all eight strict sign triples against the three test directions. In a plane three central lines cut at most six sectors. Parallel normals would also contradict the table. The six oriented special classes occupy the six different words with two signs of each kind. Opposite orientations of the same axis have disjoint closed supports, since a common point would annihilate all four normals.

Call a meeting of the closed supports of two different special labels a contact. Their oriented words differ in two positions, so a contact lies on at least two of the four great circles $\Gamma_v$ perpendicular to the normals. Each circle has at most two points of special support and the total number of contacts is at most four. The points on one circle lie in an open semicircle, since if there are two they are not antipodal.


## 2. A forced four-cycle of contacts

For each original circle let $b_v$ be its number of points of special support, including points of just one special class. Let $c_v$ be the number of contacts on it. If $b_v\le1$, Section 5 of the arc argument requires four contacts **off** the circle, two on each side. These would give at least eight incidences with the other three circles, impossible. If $b_v=2$ and $c_v=0$, a small tilt puts the two zero points strictly on their prescribed sides and leaves no zeros, again impossible. In detail the perturbing linear form can have either prescribed sequence of strict signs on the two nonantipodal vectors. It retains these signs on small neighborhoods, and away from them use compactness and strict separation on each oriented support.

A circle with just one contact $q$ and another one-class zero $w$ is impossible as well. A long open arc between them has length $>\pi$. It has a three-label neighborhood, meaning an open neighborhood covered a.e. by $B$. Thus each open hemisphere already contains a contact strictly below absolute latitude $a$, by the first counting assertion for arcs. If each contained at least two contacts, that would give at least five in all. On the side having just one, call it $c$. Tilt the normal by a small amount keeping $q$ fixed and putting $w$ strictly on the prescribed side, possible since $q,w$ are independent. Work away from an arbitrarily small neighborhood of $q$. On this compact part the same argument as above leaves no zeros. There is no need to assume anything about new intersections very close to $q$.

The open hemispheres retain their lists of contacts for sufficiently small tilts, since $q$ stays on the circle. The latitude of $c$ on its side remains strictly between zero and $a$. The last argument of [Section 5](ANCHOR_PROOF.md) now gives the same contradiction on a sufficiently long compact arc of the tilted circle. Explicitly, first choose the compact path on the original hemisphere from the equator to latitude $a$ avoiding the closed caps about $q,c$. Use longitude zero at $q$. The path has positive clearance from both caps and from both longitude endpoints of the comparison domain for the circle minus $q$. Choose a closed interval of length $>5\pi/3$ with just a small neighborhood of longitude zero removed, still leaving positive clearance. Rotate the path and the interval together by a sufficiently small tilt fixing $q$, so the rotated interval has a three-label neighborhood and the path still avoids the cap about the fixed $c$. Choose the rectangle top after this tilt. The crossing must be inside that cap, yet must meet the path. This proves impossibility.

Consequently $b_v=c_v=2$ for all four circles. As a priori each contact has at least two incidences, there is a small counting point to check here. On each side of a fixed circle the long-arc argument requires at least one contact off the circle. Thus there are at least four distinct contacts in total. So there are exactly four, each on precisely two circles. Two circles cannot have two contacts together, since the two intersections of distinct great circles are antipodal. Join the indices of the two circles at each contact. This gives a simple two-regular graph on four indices, hence a four-cycle.

Use cyclic indices on that cycle. Contact $p_i$ is on planes $i,i+1$. Its other two signs are opposite, since the two different compatible sign words agree there, differ in the two zero slots, and have weight two. For every plane the two contacts off it have opposite signs by the preceding count. It follows that one special label $Y$ occurs at all four contacts, with alternating orientations. At each contact one further special label occurs. The two at a contact are the only ones there. For example, with the displayed order of rows one possible sequence of pairs of oriented classes is
\[
 (Y^-,Z^+),\quad (X^+,Y^+),\quad (Y^-,Z^-),\quad(X^-,Y^+).
\]
The finite checker verifies this statement for all permutations of the rows and all allowed sign choices. At any contact $P$, call the neighboring contacts in cyclic order $q,s$ and the opposite contact $R$. At $P$ the two zero planes bound a wedge in the tangent plane for $Y$ in its orientation at $P$, with boundary rays pointing toward $-q,-s$. The tangent direction toward $R$ is in its interior. The other special label at $P$ is confined locally to the opposite wedge. More precisely projections of all points of the corresponding oriented supports onto $P^\perp$ obey those same inequalities. This follows by the sign words, also checked in the script.

## 3. What an arc forces at a contact

We need compatibility also when limiting endpoints lie exactly on unit circles. For a special label with closed essential support $S$ and contact $P\in S$, let $W(P)$ be the set of points of $S$ on the same weak side as $P$ of every unit circle centered at a point of $S$ not at distance one from $P$. Use the connected component $D(P)$ of $P$ in this closed set. We use a subscript on $D$ to specify the label. These are compact connected sets.

Any two points of $W(P)$ are on a common weak side of every witness circle centered in $S$. Indeed the allowed witnesses off $C_P$ are dense in $S$ by essential support and zero area of $C_P$. A strict straddling would be detected by such a witness. In particular $W(P)$ has diameter at most one by taking a witness equal to one of the tested points. The component $D(P)$ stays in the corresponding orientation since the opposite orientations have disjoint closed supports.

For one fixed label, if $|P-R|>1$ then **every cross-distance between $D(P)$ and $D(R)$ is at least one**. If one set is a singleton this follows immediately by compatibility. Otherwise, suppose one cross-distance is below one and another above one. Take small relatively open product neighborhoods keeping these strict inequalities. Between the first set of first coordinates and the second set of second coordinates all distances must be exactly one, by compatibility in each factor separately. Each nonempty relatively open subset of a nonsingleton continuum is infinite. Two distinct unit-neighbor circles on the unit sphere have at most two common points, which rules this out.

Fix the separating circle through $q,R$, the unique one of the original four great circles containing those two adjacent contacts. Use the hemisphere containing $P$, whose only contact in its interior is $P$. On the circle put longitude zero at $q$ and take the **long** arc to $R$ in the positive direction, of length $L>\pi$. In fact $L<2\pi$. For every open longitude subinterval of length greater than $\pi$ in this arc, $P$ must be in the comparison domain of Section 5 of the arc argument. Its latitude $b$ is strictly between zero and $a$. Its longitude $t$ therefore satisfies
\[
 L-\pi+\beta(b)\ \le\ t\ \le\ \pi-\beta(b),
 \qquad\cos\beta(b)=1/(2\cos b).                             \tag{2}
\]
This follows by taking intervals approaching $(L-\pi,L)$ and $(0,\pi)$. In particular the direction at $q$ toward $P$ makes an obtuse angle with that toward $R$, since $\sin t>0$ and the short direction to $R$ is negative. The same holds at $R$ exchanging $q,R$. The strict longitude inequalities in the full long arc give both $|P-q|>1$ and $|P-R|>1$. Applying this at all contacts gives strict separation above one for every two contacts. Also, by using the circle through $P,q$ with the contact $R$ off it, and then the one through $P,s$, we obtain
\[
 \angle(-q,P,R)<\pi/2,\qquad \angle(-s,P,R)<\pi/2.         \tag{3}
\]
Thus every nonzero tangent vector in the $Y$ wedge at $P$ has positive dot product with $R$.

Here is a precise consequence of sliding the comparison rectangle. Let the two labels meeting at $P$ be $Y,Z_P$ (the notation $Z_P$ can stand for either of the other labels). For every equatorial direction $e$ at longitude $0<l<L-\pi$ exactly one of the two compact sets $D_Y(P),D_{Z_P}(P)$ has a point with $e\cdot y>1/2$, and the other has a point with $e\cdot y<-1/2$. Which set takes which role is constant in $l$.

To prove this choose a reference interval slightly larger than $[l,l+\pi]$ in the arc, and a top $b_0<a$ giving the zero neighborhood for $N$ on the top edge across that interval. Take endpoints $l-\epsilon,l+\pi+\epsilon$ with $0<\epsilon<\beta(b_0)$ sufficiently small. In the rectangle of the arc proof the left side has dot product $\cos b'\cos(\beta(b')-\epsilon)>1/2$ against $e$ for each of its latitudes $b'$. On the right it is strictly below $-1/2$. Thus the crossing cannot use just one label. It has to change labels near $P$. In the compactness argument of Section 5 there, the limiting one-label portions at the two ends are connected sets containing $P$ and their respective endpoints. They lie in the two respective $D(P)$, since the common-side conditions for the dense witnesses imply the conditions defining $W(P)$. Explicitly take the subpaths up to the first label change and from the last label change, including the intervening vanishing disks at those changes. The two limits cannot use the same label by the diameter bound on $W(P)$. This proves existence and uniqueness of the roles. They are open conditions on $l$ by the strict dot products, proving constancy.

As $l$ increases to $L-\pi$, $e$ tends to $-R$. Thus one of these two sets contains a point $w$ with $R\cdot w\ge1/2$. This cannot be the $Z_P$ set. Its tangent projections are in the opposite wedge and by (3) have nonpositive dot product with $R$, while $(w\cdot P)(P\cdot R)<1/2$ because $w\cdot P\in[1/2,1]$ and $P\cdot R<1/2$. Consequently it is the $Y$ set. Sending $l$ instead to zero, the same $Y$ set reaches dot product at least $1/2$ against $-q$. Repeating with $s$ gives
\[
  \max_{w\in D_Y(P)} w\cdot v\ \ge\ 1/2
       \quad\text{for each }v=R,-q,-s.                       \tag{4}
\]
The $Z_P$ set similarly reaches dot product at least $1/2$ against $q$ and $s$.

Distances between adjacent contacts are strictly below $2a$ in angular units. For $P,q$ use the point of $D_{Z_P}(P)$ within angular distance $a$ of both, just proved. In case of equality the point would have to be the midpoint of the unique shortest arc from $P$ to $q$. That point is on their common great circle and is in special support, impossible since the only special points on that circle are its two contacts. In particular both $-q$ and $-s$ are at angular distance strictly **greater** than $a$ from $P$.

## 4. The angle contradiction

Take $u\in D_Y(R)$ with $P\cdot u\ge1/2$ by (4) at $R$. Equality holds by the cross-distance property. Its tangent direction at $P$ belongs to the $Y$ wedge there since $P,R$ have the same $Y$ orientation.

Take $v\in D_Y(P)$ with $v\cdot(-q)\ge1/2$. Its angular distance $\rho$ to $P$ belongs to $(0,a]$, since $P$ is farther than $a$ from $-q$. The cross-distance property gives $v\cdot u\le1/2$. Therefore, putting $\theta=\arccos(1/3)$,
\[
 \cos\angle(v,P,u)\le\frac{\tan(\rho/2)}{\sqrt3}\le 1/3.
\]
On the other hand $\angle(v,P,-q)$ is strictly smaller than $\angle(v,P,u)$. Indeed the cosine rule gives the lower bound $(1/2-\cos\rho\cos d)/(\sin\rho\sin d)$ on its cosine, where $d$ is the angular distance from $P$ to $-q$. This expression at $d=a$ equals $\tan(\rho/2)/\sqrt3$ and increases strictly on $[a,\pi)$ since $\cos\rho\ge1/2$.

All three directions lie in the same closed wedge of angle less than $\pi$, with $-q$ on its boundary. Hence the angular distance of $u$ from that boundary ray is at least $\theta$. In a coordinate starting at that ray, $|v-u|>v$ for the direction coordinates forces $u>v$. The other ray, toward $-s$, gives the same conclusion. So the wedge angle is at least $2\theta$.

The two boundary points $-q,-s$ have angular distances from $P$ strictly between $a$ and $2a$. Applying the cosine rule between them gives
\[
 q\cdot s < \frac14+\frac34\cos(2\theta)
            =\frac14-\frac34\frac79=-\frac13 .
\]
But $q,s$ are opposite contacts. Equation (4) applied at both gives a point from each of $D_Y(q)$ and $D_Y(s)$ having dot product at least $1/2$ with both $q,s$. Each then has dot product at least $1/|q+s|>\sqrt3/2$ with their normalized sum. They are at angular distance strictly below $a$ from each other. This contradicts the cross-distance property. The octahedral link is excluded.
