# A universal triangle-cover bound below 27/10

For a finite simple graph let $n=\nu(G)$ be the maximum number of edge-disjoint triangles and let $t=\tau(G)$ be the minimum number of edges meeting every triangle. Then

$$
\boxed{4\,047\,556\,046\,005\,029\,645\,126\,619\,t
 \ \le\ 10\,928\,244\,366\,737\,908\,115\,816\,011\,n.}
$$

The ratio is $2.69996122166712753877\ldots$. Its distance below $27/10$ is exactly $1569574756719260258603/40475560460050296451266190$. The improvement over the Round 4 coefficient is $0.00875219236538108\ldots$. Hughes's November 2026 preprint gives $81/29$. [Hughes, *An 81/29 upper bound for Tuza's conjecture*](https://mathdiscoveries.org/results/tuza-triangle-cover)

The proof uses two freedoms in choosing the packing. First, the three tips of a three-page book have a pair that is not red. Choosing the order of its pages makes an opposite-edge fee disappear in the next residual graph. Second, maximizing the number of books with two pages restricts where a single's only alternative triangle can meet a book. On a red representative these contacts fit in one matching. A separate finite exchange handles all-blue triangles when both blue legs of a single have become candidates for deletion. The exact certificate uses the resulting covers together.

## 1. Common setup

A page is a triangle. A two- or three-page book has a common edge called its spine. In a double with spine $uv$ and tips $s,t$, the four spokes are $us,ut,vs,vt$, and $st$ is the opposite. A mark is a full $K_4$. Different books in a system have disjoint edge supports. The appendices below give the first-stage selection, exchange and covering proofs used here. Throughout, deleting or avoiding triangles means deleting or avoiding their **edges**.

The first system maximizes $4N+a+(F+z)/2$, breaking ties by $N,a,F$. These variables count books, nonsingles, marks and ordinary triples. The second maximizes $4M+o+2L$, breaking ties by $M,L$. Its variables count books, ordinary doubles and marks. Let $H$ be the minimum mark count at the same primary score and $M$. The inherited first-stage inequalities include $N,M\le n$, $5t\le15N-6a+F-4z$, $t\le3M-2o-L$, and $8M+2o+4L-H\le8N+2a+F+z$.

There are two signed graphs. B deletes one back page of each ordinary double in the second system. C deletes one back from each nonsingle of the first system, choosing a face in each mark. The prefix sizes are respectively $P=o,a$. The surviving ordinary fronts, original singles and surviving marked edges are blue. Other remaining edges are red. Every surviving triangle has at most one red edge. All subsequent local variables have independent B and C copies.

Choose $P'$ lexicographically maximizing its number $b$ of one-red pages and its size $m$. In B next maximize its number of internal marked faces, and in C maximize jointly over the allowed deleted faces. Delete the blue edges of $P'$, obtaining a graph with triangle family $S_0$. Every triangle of $S_0$ has exactly one red edge, belonging to $P'$. Otherwise it could be appended to $P'$. Take a maximum packing $Q$ in $S_0$, delete its blues to obtain $S_1$, take a maximum packing $Q_1$ there, delete its blues to obtain $S_2$, and take a maximum packing $Q_2$ there. Their sizes are $c,d,f$. At each step the red edge of every surviving triangle belongs to the previous packing, by maximality. **Among all preceding ties maximize $(c,d,f)$ lexicographically**, including the ties in $P'$ and C's faces. This convention permits the page exchanges below. In particular $P+m\le n$.

The $c$ pages of $Q$ pair with distinct $P'$ pages on their reds. A paired book is private when its $Q$ page is its only page in $S_0$ on that red. A root has a present red opposite outside the reds of $P'$. Let $\rho$ count roots, $r$ count distinct root opposites, $h_0+\rho$ count private books, and $u$ count books with opposite equal to a root spine. Buy the red spines of paired books and all edges of every unpaired $P'$ page. Let $v$ be the number of distinct present blue opposites still unpaid. Choose one representative for each of the $r+v$ distinct unpaid opposites, including one root per distinct outside red. Put $p=c-r-v$. Write $e$ for the number of books with absent opposite in the signed graph. The original default cover has allowance

$$D_0=3(P+m)-2c+r+v.$$

A missed exterior triangle could be appended after choosing one avoiding page per book. A triangle avoiding a book's spine that meets both its pages is an internal cross on its opposite. This also proves the one-red version by using only one-red pages and the maximality of $b$. Roots, helpers of root spines and sources of chargeable blue opposites are private by the exchanges in the appendices.

Write $W$ for the blue legs of the $b-c$ unpaired **one-red** singles. A spare is another page on a single's red avoiding $W$. A usable spare has an avoiding page in every paired book. The other spares are internal crosses in helping books whose opposite is the single's red. A usable spare avoids all spokes of its own helpers. A clean spare is usable and also avoids the unpaired all-blue $P'$ singles. A usable spare meeting an all-blue single is already paid in every rotated default cover below.

Use the Round 4 classes $X,A,T,J$ according to usable tips. $X$ has at most one, $J$ at least three. In the two-tip class an endpoint is captured when its two edges to the tips belong to one book. $T$ has two captured endpoints, necessarily in distinct books, and $A$ has at most one. Let $U\le A$ count the uncaptured singles. Let $Z$ count singly captured members whose capture book has the tip pair as spine and has absent opposite. Thus $Z+U\le A$. For $V=X,A,T,J$, write $h_V$ for the sum of the numbers $h(i)$ of helpers over its members and $j_V$ for the number with a helper. All $r+v$ representatives, the $e$ absent books and all these helpers are disjoint categories. In particular $e+\sum h_V\le p$. For $X,A,T$ use the exact variables

$$s_V=\sum_{i\in V} b_V4^{-h(i)},\qquad b_X=1/4,\quad b_A=b_T=1/8.$$

The secant line on integers $k,k+1$ minorizes $4^{-h}$ for all nonnegative integer $h$. Keeping the $h=0$ summands separately gives $s_V\ge b_V(V-j_V)+b_V4^{-k}[(1+3k/4)j_V-3h_V/4]$. The suffixes of the integer rows specify $k$.

## 2. Ordering the residual pages

For each of the $d$ three-page books made by $P',Q,Q_1$, the three unordered pairs among its tips cannot all be red. A red triangle would violate the signed-graph hypothesis. Leave a nonred pair as the tips of the $Q,Q_1$ pages and use the third tip in $P'$. Do this simultaneously. All blue supports across these books were disjoint, and the same one-red spines remain in each packing. The all-blue $P'$ pages, including the internal-face tie, are unchanged. The displayed packings still attain $b,m,c,d,f$. In particular the fourth pages of $Q_2$ remain feasible because the union of the blues in the first three levels is unchanged. An improved optimum after a permutation would improve the original joint lexicographic optimum.

In $S_0$ **all $d$ opposites of the $Q,Q_1$ books are absent**. Such an opposite is nonred by construction. If it were present and blue, its cross faces would be all-blue triangles in $S_0$, which has none. This removes every internal-cross charge and every helper in the following inner application. Write $I_X,I_A,I_T,I_J,I_U$ for the same classifications of the $c-d$ unpaired $Q$ singles within $S_0$. There are at least $h=\rho+h_0$ members of $I_X$ whose unique red page in $S_0$ is their own front. Use $E_0=3(P+m)-b$ for the prefix and all $P'$ blues.

The following are upper bounds for the cost of covering $S_0$.

1. Buy all unpaired $Q$ pages and the $d$ paired spines. Delete the $h$ private single reds. Delete both legs of $I_J$ and the uncaptured two-spare singles. On a singly captured single delete its remote leg except for one leg per conflict of absent-opposite groups. The two-spare obstruction lemma and matching proof in Appendix C apply without a vertex cut: an outside red avoiding the retained legs is impossible except at such a conflicting pair, since here no paired opposite exists. Conflicts in each such group form a matching on the legs. A single with a deleted private red keeps its two front legs. Thus a price is

   $$3c-2d-h-2I_J-I_A/2-3I_U/2.$$

2. Keep the unpaired legs and the $d$ spines. Independently buy all four spokes of each paired book with probability $q$, or none otherwise. Every spare meets a book spoke. Otherwise it avoids all $Q$ blues and all of $Q_1$ and augments $Q_1$ in $S_1$. The unconditional probabilities of paying all usable spares are at least $q$ for $I_X$, $q^2$ for uncaptured $I_A$, $q$ for singly captured $I_A$, and $q(2-q)$ for $I_T$. In the uncaptured case identical book choices can only improve the product, and the two capture books of $I_T$ are distinct. All $h$ private reds are deleted with certainty. Every triangle on an outside red already meets an unpaired leg, since every paired opposite is absent. This gives

   $$3c-2d+4qd-q I_X-(1-q)h-q I_A+(q-q^2)I_U-q(2-q)I_T.$$

3. Buy all $2c$ blues of $Q$ and apply the two elementary residual covers to $Q_1,Q_2$. With $h_2$ the number of $Q_2$ reds private in $S_2$, the two bounds are $2c+3d-2f+h_2-h_1$ and $2c+2d+3f-h_2$, where $h_1$ counts private $Q_1$ reds in $S_1$. The elementary proof is reproduced in Appendix A. Dropping nonnegative savings gives the retained `tail3` rows.

For B add $E_0$ to any such price. For C use $E_0-F+5(n-a-m)$ in the retained lifted rows. In that packing-slack repair every paid $P'$ blue is retained, and the only operation on the signed part is covering $S_0$. Thus the repair applies to every residual cover above and to the one in Section 3, not just to the two original prices. Its proof appears in Appendix B.

## 3. Spokes forced by an alternative page

Each clean spare meets at least one book spoke: otherwise it avoids all the blues of $P'$ and all edges of $Q$, contradicting maximality of $Q$. If its two blue edges meet the same book, it is an internal page or an internal cross. Its red is an unpaired spine and the spare is usable, excluding both possibilities. Thus two contacts mean contacts in **two distinct books**.

A preferred spoke is the only book contact of the clean spare of an $X$-single. An $X$-single has at most one such spare. At most one spoke in either page of a paired book is preferred. Indeed suppose the two blue spokes $as,bs$ in a page on red $ab$ are preferred. Their witnessing spares belong to distinct single reds: one spare with only one contact cannot witness both, and an $X$-single has at most one spare. The witnesses have the form $asx,bsy$. Neither is the book's own page. They can intersect only if $x=y$, in which case $sx$ is blue because the reds are distinct. Then $ax,bx,ab$ form an all-red triangle. Thus the witnesses are disjoint. Use the other book page as its $P'$ front, discard the contacted page from $Q$, and add both witnesses to $Q$. Cleanliness and their unique book contacts give disjointness from every unchanged support except their own $P'$ red. This increases $c$.

No book with a $Q_1$ third page can carry a preferred spoke. Let its three tips be $s,t,z$. If a witnessing spare meeting just one of the first two pages avoids the third, choose two of the three pages avoiding it and add the spare to $Q$. Thus the spare must also meet the third page. Two spokes in this triple with a common vertex form a spare on an unpaired red only if its red joins two tips. One tip is $z$ and the other is a designated tip. Its two cross triangles, one at each spine endpoint, both avoid $W$ and are usable. Each hits only one of the first two pages and no other book. This contradicts the $X$ classification.

In a selected red representative the preferred spokes fit a matching. Such a four-vertex block has both diagonally opposite pairs red. Either of its two red axes can be chosen as the book spine while keeping $b,m,c$ and the internal-face tie attained. The new red is outside the previous packed reds. All blue spokes, the single fronts, the spares and the individual one-contact witnesses used in the two-witness augmentation are unchanged. Consequently the preceding two-witness argument applies also to the other two adjacent pairs of spokes, since these can be made the spokes of a page. An augmentation contradicting $c$ suffices regardless of the later levels. Every two preferred spokes are therefore vertex-disjoint. This argument uses a separate swap for each representative.

Partition $X=X_r+X_s+X_d$. The first two cases have one clean spare with a sole contact, respectively in a selected red representative or elsewhere. All remaining cases form $X_d$, including zero clean spares and two distinct book contacts. At most $2(c-r-d)$ distinct preferred spokes serve $X_s$. The same one-contact and third-page proofs apply inside $S_0$ with $(Q,Q_1,Q_2)$ replacing $(P',Q,Q_1)$, by the joint maximality of $d$.

For the remaining inner cover keep the unpaired legs and the $d$ spines. Buy spokes independently with probability $H_q=q(2-q)$ on the preferred spokes, and $q$ on all others. At most $2(d-f)$ positions use the higher rate. A one-spare single is covered with probability at least $H_q$ by the one-contact/two-contact distinction. Two distinct spares of the same single use disjoint blue edges. Hence the success probability is at least $q^2$ in $I_A$ and $H_q^2$ in $I_T$. Including the private reds, the residual price is

$$3c-2d+2(q+H_q)d-2(H_q-q)f-H_q I_X-(1-H_q)h-q^2 I_A-H_q^2 I_T.$$

The certificate uses $q=7/12$ here and $q=1/3$ in the all-four-or-none inner cover.

## 4. A witness that needs an all-blue augmentation

Call a $J$-single good if it has at least three **clean** spares, and low otherwise. Write their counts as $J_g,J_l$. In the deterministic default cover we may omit crossing legs on good singles at mean saving at least $11J_g/16$, subject to restoring previously paid blue opposites as described below. The bits used here merely choose edges to omit from the default cover.

Here is the finite lemma for an exterior all-blue danger. If precisely one of its edges is a good leg and the other edges avoid the other single purchases, a packing augmentation exists. For two affected good singles, the only surviving pattern has their common front tip at the common vertex of the affected legs. Each of the two three-element spare lists contains both spine endpoints of the other single. An internal cross of a book on a blue opposite is handled by purchasing that opposite. In using the lemma we assume the danger misses all retained single purchases, including the unpaired all-blue singles.

The following specifies an exhaustive finite proof. [Executable obstruction proof](r5_obstructions.py)

* Label the all-blue danger $012$. Name the front on $02$ as $023$ and, if there is another, the front on $12$ as $124$. Its fourth vertex cannot be 3 because the fronts would share an edge. Try both possible red spines of each front. For each spine choose three distinct tips among the existing labels and the necessary number of consecutive new labels. For the second list include all labels created by the first. This enumerates every identification up to names of fresh vertices. Prescribe spare legs blue. Reject inconsistencies, hits on named front blue legs, and any triangle with two or more red edges.
* The pool consists of the danger and all the spare blue edges outside the named fronts. A book without a pool edge on each page can always be given a page disjoint from the pool. For every other candidate orient two distinct pool edges as spine-end to tip, on different pages. Different spine ends determine the book. With one common spine end, enumerate every available label for the other end and one fresh private label. Enforce distinct spine ends and tips, colored support disjointness from the fronts, the joint color condition, and individual usability of each spare. Exclude a book blocking the danger on both pages, since that danger is already a purchased internal cross. A fresh vertex for this last book parameter can be private to the candidate.
* For any selected set of compatible, support-disjoint books, pack one triangle on **every** named red and **one additional all-blue triangle**. The allowed blue edges are exactly the known ones in the shape and the selected supports. Enumerate the tips per red and all triples spanning an all-blue triangle. Backtrack while forbidding repeated blue edges. If no such augmentation exists, this branch survives. Otherwise an actual unselected book preventing extension must meet the chosen augmentation on both pages. Branch on every such candidate disjoint from the already selected supports, rechecking joint color validity. The recursion adds a book at each step.
* For completeness follow the books in a hypothetical counterexample. An unlisted book avoids the pool on one page. Any additional known blue used in a search augmentation lies in a named front or selected book, which other books avoid. Unchanged singles avoid the danger and the clean spares, and they avoid the selected book supports. Upon identifying fresh vertices with their actual labels no used edges merge: fresh edges lie on a particular actual support, different supports are edge-disjoint, and the fresh vertex is outside the initial pool. Thus an unblocked augmentation preserves the one-red count and adds an all-blue page, contradicting $m$. Choosing an arbitrary first augmentation is sufficient because every actual obstacle to that particular augmentation is branched on.

There are four one-list shapes and no survivor. Among 116 two-list shapes there are two survivors. Both have spines $03,14$ and lists $\{1,4,5\}$ and $\{0,3,z\}$ where $z=5$ or $6$. The checker tests the implication on each survivor. The graph gadgets realize both common-front patterns with actual books.

Apply the fair cut to the good front legs only. A triangle cannot meet three omitted legs, since three edges of a triangle cannot all cross. The older one-red three-spare lemma excludes a missed outside red with one or two such contacts. All packed reds and charged red opposites remain bought. For the all-blue exception, if either list is longer than three, choose a three-sublist missing one required endpoint. Otherwise both lists have exactly three tips. At a fixed front tip the red endpoint pairs of different front singles are disjoint, since their front legs are disjoint. A three-element list can contain both endpoints of at most one other such pair. The possible exceptional pairs form a matching on the good singles. In each pair restore the crossing legs on the side having fewer of them. Conditional on the common front-tip bit, the two crossing-leg counts are independent $\operatorname{Bin}(2,1/2)$ variables. Their expected minimum is $(3/4)^2+(1/4)^2=5/8$. Thus the remaining mean saving is at least $1-5/16=11/16$ per good single.

If an omitted leg was a previously bought blue opposite, restore it. Each such source is outside the $\rho$ roots, the $v$ blue charge representatives, the $u$ root helpers, the $e$ absent books and the $\sum h_V$ single helpers. These categories are disjoint. Only crossing edges are omitted. Hence the final price is

$$t\le D_0-11J_g/16+(c-\rho-v-u-e-\textstyle\sum h_V)/2.$$

## 5. Representative captures and the price of an empty book

In a representative one may replace its spine and opposite purchases by a matching of its blue spokes. Nonrepresentatives retain their spines and restore any opposite needed by an unhit internal cross. These choices give a cover with the unpaired singles bought. For an exterior missed triangle, at most one red spine is forced. If forced, choose a cross of that book and an avoiding page at the receiver of its chargeable opposite, if any. The receiver shares exactly the two tip vertices with the forced book and shares no edge with the missed exterior triangle containing the forced spine. All other doubles can choose avoiding pages. A blue cross loses one red temporarily, but the missed triangle containing the forced red restores it and improves size. With a red cross, or with no forced spine, ordinary augmentation improves $b$ or $m$. Internal crosses are covered explicitly. Additional blue purchases and subsequent deletions of a single red whose pages all retain a blue purchase preserve coverage.

We need the following extension of privacy. **A book whose opposite is the spine of a blue representative is private.** Let the blue representative $K$ have red spine $st$, tips $x,y$ and chargeable blue opposite $xy$. Let its helper have spine $ab$ and tips $s,t$. If $xy$ is on a packed book, its receiver $D$ contains it as a spoke. Two distinct five-edge supports have at most two common vertices: on three common vertices each would contain at least two of the three pairs. Thus $D\cap K$ in vertices consists of $x,y$. Neither $a$ nor $b$ can be in $D$. For example, if $a\in D$, at least one of $ax,ay$, say $av$, is a blue spoke of $D$ because $xy$ is itself a spoke. Now $as,sv,av$ form an all-blue triangle using one spoke of each of the helper, $K$ and $D$. Choose an avoiding page in each and add this triangle, improving $m$.

If the helper had a third residual page, take it, a red cross $ast$ of the helper, and a blue cross $sxy$ of $K$. These three are edge-disjoint. The third page avoids the two helper tips and the original $P'$ blues. If $xy$ lies on another packed front switch its receiver to the other page. The third page cannot meet that receiver since both $a,b$ lie outside it, and the other new edges cause no conflict. This replaces two one-red pages by two one-red pages and one all-blue page, a contradiction. This includes the case of a free $xy$ with no receiver.

For a $T$-single with spare pair $st$, at most one capture book can be a representative. If $st$ is a packed spine, books with opposite $st$ cannot be charge representatives. Otherwise only the representative for the opposed pair $st$ can qualify. Write $T_r,T_R$ for the numbers having a chosen red representative, or any representative, as a capture book. To charge such a single assign it to the other capture book, which has $st$ as its tips. For a fixed representative, choice of axis, and other book, at most two different singles can be assigned. The two endpoints supplied by the other book are its red spine endpoints. Neither of the two candidate endpoints supplied by the representative can have red edges to both, since there is no red triangle. Each other book is assigned to only one representative and axis, since its opposite specifies that axis. For a red representative the other book is either a duplicate red source or a root helper. For all representatives the added possibilities are duplicate chargeable blue sources and helpers to blue representatives. These last two kinds and root helpers are distinct private nonroots outside the $v$ blue representatives. Consequently

$$ T_r\le 2(\rho-r+u),\qquad T_R\le 2(\rho-r+h_0-v),\qquad T_R\le T.$$

For independent full-or-empty decisions with full probability $q$, the same disjoint source accounting bounds the expected **extra opposite restorations** by $(1-q)\delta$. Here $\delta=\rho-r+u$ when rotating just the chosen red representatives, and $\delta=\rho-r+h_0-v$ when rotating all representatives. Indeed the only previously paid edges lost in such rotations are the spines and chargeable opposites of the rotated representatives. Every additional source requesting one of these has just been counted. A nonempty full book covers its own crosses. Opposites equal to an unpaired single red are handled separately when that red is deleted. This avoids charging them twice.

For the probability estimates an exceptional blue representative matters. Let a single with exactly two usable spares be singly captured in a representative $K$, let $u$ be its captured endpoint, $w$ the other, and $s,t$ its spare tips. If $K$ is a red representative then $w$ must also be captured. When $st$ is its outside red, $stw$ avoids $W$ and so is a root cross, giving the two spokes at $w$. When $st$ is its spine swap the two red axes of $K$, making $st$ outside with the same $W$ and same one-red maximum. The same argument applies.

For a blue representative choose its matching uniformly. If either spare is automatically paid by an all-blue single, both succeed with probability at least $1/2$. Suppose neither is automatic. We claim that either **each** of $ws,wt$ has a contact in a book other than $K$, or there is at most one exceptional such single for this blue representative, with at least one remote contact. The vertex $w$ is outside $K$: the other candidate inside would make the single red the book's spine or the two spares its internal crosses.

* If $st$ is the blue chargeable opposite, $stw$ is all-blue. If $st$ has no receiver containing $w$, a page avoiding $st$ can be kept at its receiver, if any. Neither $ws$ nor $wt$ is on that receiver when $w$ is outside it. All other books can avoid the triangle, unless both remote spokes in one book make $w$ captured. This contradiction leaves a receiver $D$ containing $w$. Because $st$ is one of its spokes and $ws,wt$ are both blue, $w$ must be its other tip, not its other spine endpoint. This determines $w$ and gives a remote spoke of $D$. At most one of $K$'s two spine endpoints can be red-adjacent to this $w$. Also $D$ has a **blue** opposite, the edge joining $w$ to its other tip. Thus $D$ is never a biased red representative.
* If $st$ is the red spine, let $xy$ be the blue opposite. Use $stw$ as a red page and a blue cross $sxy$ as an extra page. A receiver $D$ of $xy$ cannot contain $w$. Otherwise there is a blue spoke $wv$ of $D$ for $v\in\{x,y\}$ and the all-blue triangle $ws,sv,vw$ augments $m$. Its first edge is outside $D,K$, avoids $W$, and by hypothesis is not on an all-blue single. Its other edges are single spokes in $K,D$. With $w$ outside the receiver, switch the receiver if necessary and choose avoiding pages everywhere else. A book blocking both remote edges would capture $w$. Otherwise the proposed augmentation works, a contradiction.

In particular, when all representatives rotate and $q\le1/2$, the two-spare success allowance $q$ for singly captured members of $A$ loses at most $qv/2$ in total. For two remote contacts the uniform matching guarantees one local spare and each possible other spare has an independent opportunity of probability at least $q$ in the unbiased scheme. In the biased scheme a remote **red** representative could have smaller marginal. In this specific argument that cannot invalidate the conclusion: the proof above excludes a singly captured blue representative with neither automatic spare except the receiver case at its opposite. In that case the guaranteed remote spoke is in $D$, which is a blue representative or a full-or-empty book, and the local matching of $K$ is uniform. Thus even that exception succeeds with probability at least $q/2$. The gadget suite includes the actual exceptional geometry.

## 6. Rotated covers with specified probabilities

Throughout this section retain the blue legs of all singles. For a single whose nonclean usable spares are already paid, success means that every remaining usable spare is paid. Its red can then be removed if the unused crosses of its helpers are covered. All such red deletions can be made together, since no triangle contains two reds.

**Full-or-empty experiment.** Rotate either the selected red representatives alone or all representatives. In each selected red representative choose a matching containing its preferred spokes with probability $p_0\ge1/2$, and the complementary spoke matching otherwise. Break a tie arbitrarily if both contain the empty preference. Other rotating representatives choose their matching uniformly. Each nonrotating book, including a nonrotating blue representative, keeps its old purchases and independently buys all four spokes with probability $q$. All book choices are independent. In the retained probabilistic uses $0<q\le1/2$. Let $l=\min(q,1-p_0)$ and $d_l=l(2-l)$. The expected initial price including repairs is

$$D_0+4qD+(1-q)\delta,$$

where $(D,\delta)=(c-r,\rho-r+u)$ in the red-only case and $(p,\rho-r+h_0-v)$ in the all-representative case. The following lower allowances for successful usable spares are before helper deductions.

| Class | Lower allowance |
|---|---|
| $X$ | $qX_s+p_0X_r+d_l X_d$ |
| $A$ | $qA-(q-l^2)U$, less $qv/2$ when all representatives rotate |
| $T$ | $q(2-q)T-[q(2-q)-q]T_*$, with $T_*=T_r$ or $T_R$ as appropriate |
| $J_l$ | $l^2J_l$ |

For $X$ the only-spoke cases have their stated marginals, and two distinct book contacts give independent chances at least $l$. A zero-spare or already-paid case succeeds with certainty. For a singly captured member the full choice of its nonrotated capture book suffices; rotating representatives were treated in Section 5. For a doubly captured member either of two distinct full choices suffices, or at least the one nonrotating choice suffices when a representative captures it.

For any two clean usable spares the lower probability $l^2$ also holds without a capture assumption. One automatic payment is enough to reduce the claim to a single marginal. Otherwise choose a contact from each spare. Opportunities in different books are independent. A common full-or-empty book succeeds with probability $q$. A common representative with incompatible matching choices can be a problem only if **all** opportunities of both spares lie in it; any other opportunity pairs with a contact in the representative independently. In that case the two adjacent contacts meet at a spine endpoint of the single and its remote edges meet no book or all-blue single. For a representative on a present chargeable opposite or its own spine, the avoiding-page arguments of Section 5 (or the rotation lemma in Appendix C) rule this out. This proof works for a selected pair of clean spares when other nonclean spares exist. It gives the $J_l$ line for zero, one or two clean spares.

Every helper of a single is a nonrotating book. Its choice is independent of the usable-spare events, since usable spares avoid its spokes. All helpers of a single are full with probability $q^{h(i)}$. For a class whose individual lower allowances are at most $L$, subtract at most

$$L\big[(1-q)^2j_V+q(1-q)h_V\big].$$

Indeed, for each positive integer $k$ the line through $(1,q)$ and $(2,q^2)$ gives $q^k\ge2q-q^2-kq(1-q)$. Use $L=\max(q,p_0,d_l)$ for the split $X$ line, $q$ for $A$, and $q(2-q)$ for $T$. For $J_l$ use the simpler loss $l^2(1-q)h_J$ by a union bound. Subtract the net savings from the expected initial price. In `helpconv` the unbiased experiment uses the weaker unsplit allowance $qX$ and $L=q$. The retained ordered pairs $(q,p_0)$ are $(1/6,5/6)$ and $(1/12,1/2)$ for red-only rotations, and $(5/12,7/12)$ for all representatives. The unsplit row uses $(1/2,1/2)$.

There is a deterministic endpoint of the red-only experiment. Choose the preferred matching in each selected root, keep all other books in their default state, and pay the at most $\rho-r+u$ newly exposed old purchases. Add every preferred spoke outside these roots for at most $2(c-r-d)$. All clean spares of $X_r,X_s$ are now paid. Retain the red of each helped member if necessary. This gives `freepreferredY` with price $D_0+\rho-r+u+2(c-r-d)-X_r-X_s+j_X$.

**Buying a page in every helping book.** Rotate all representatives with independent uniform spoke matchings. In each single helper choose one of its two pages uniformly and buy its two blue spokes. In each other nonrepresentative independently include each of its two disjoint spoke matchings with probability $1/2$. Keep all nonrepresentative spines. Every helper cross is paid with certainty: a complete page has a spoke at each spine endpoint. The mean spoke premium over the rotated base is $2p$, and the remaining empty-book fees cost at most $(p-e-\sum h_V)/4$. The proof of covering exterior triangles is the same avoiding-page proof as before.

The usable-spare allowances now sum to

$$S=X/2+X_d/4+A/4+J_l/4+T/2.$$

Every individual opportunity has marginal $1/2$. Two in different books are independent, giving the $3/4$ bound on $X_d$. The two-spare $1/4$ argument above applies with one extra case. If both conflicting contacts occur only in a single helper, its two page choices must put them on different tips of the helper. The spare pair is therefore the helper's opposite $st$, the red spine of another **unpaired single**. At the remote endpoint $w$, $stw$ avoids $W$. If neither remote edge has a book contact or an automatic all-blue payment, this page avoids all $P'$ blues and all of $Q$, contradicting maximality of $Q$. Thus there is an independent opportunity for at least one of the two spares. For $T$, a capture book buying a whole page at the captured tip hits both with probability $1/2$. If the captured vertex is a spine endpoint of such a book, it hits exactly one of the two, and the other independent book supplies the other with marginal $1/2$. If neither is a page-buying helper the rotation argument of Appendix C gives at least $1/2$. This proves `pagesxrich` after subtracting $S$. We can additionally buy any absent preferred spokes outside red representatives at mean cost at most $c-r-d$, since every such spoke has marginal $1/2$. This raises $X_s$ success from $1/2$ to one and gives `pagespatchrich`.

In `hybridN` use full-or-empty fair decisions in the nonhelpers that are not representatives, keeping the page decisions in all single helpers. Every cross on a helped single is still hit. The mean fee is now at most $(\rho-r+h_0-v)/2$ by Section 5. The same lower allowance $S$ holds: a full-or-empty book has no conflicting matching choices and every $T$ with such a capturing book succeeds at least half the time. A $Z$-single's capture book is an absent-opposite nonrepresentative and cannot be a helper. Its full choice hits both spares, improving the $A/4$ allowance by $Z/4$. The retained row uses the weaker price $D_0+2p+(\rho-r+h_0-v)/2-S-Z/4+T_R/4$.

## 7. Cut rows

The inherited cut buys all noncrossing blues and uses the ordinary-back witness deletions. Before discounts its price is

$$B_0=K+(b-c)+b/2+\rho/4+u/8,$$
$$K_B=3M/2+2o+3L/2,\qquad K_C=3N/2+2a-F/2+z/2.$$

In the leg-deletion cut each uncaptured two-spare single permits both crossing legs to disappear. This gives an extra $U/2$ beyond the uniform $A/2$ discount: the resulting price is $B_0-J-A/2-U/2+Z/8$. The old total $3\rho/8$ for outside-red opposites can be lowered to $(2r+\rho)/8$. A single root on an opposite costs $3/8$. With $k\ge2$ copies the price is at most $1/2\le(2+k)/8$, including the shared-opposite exception for omitted legs. The original-root-spine saving in $B_0$ is unchanged. The suffix `repeat0` uses the further discount $(\rho-r)/4$.

For completeness the shared-spoke cut in Appendix C groups $T$-singles at secondary capture endpoints in at most $2(p-j_X-j_A-j_T)$ groups. When $Z$ is also grouped there are at most $2e$ further groups. At size $k$ the expected usable-page price of a group is $g(k)=1-(1+k/4)2^{-k}$. Its increments decrease, so write $\lambda_i=(i+3)/2^{i+3}$ and $\gamma_i=g(i)-i\lambda_i$ and charge at most $\lambda_i k+\gamma_i$. The retained variants use $i=1,2,3$.

For $V=A,T$ the extra unusable-page price may be bounded by $j_V/2$, $3h_V/8$, or exactly by the upper allowance $V/2-4s_V$. For a helped spine to require such a payment its endpoints must agree, and at least one of the other vertices of a helping book must differ. All $2h(i)$ of those vertices are distinct: two helpers with the same opposite sharing a spine endpoint would reuse spokes. Consequently this event has probability $(1-4^{-h(i)})/2$, including zero helpers. Summing proves the last allowance. Adding it to the usable demand estimate is safe even if some of those reds have already been bought. In `expanded(i,Y,Y,Y)` the two last flags specify the $3h_V/8$ prices; the first flag groups $Z$. Suffix `exactt` replaces the $T$ price by the exact allowance. Standard `adapt` groups only $T$ and `both` also groups $Z$. Thus, with the chosen upper prices $U_A,U_T$, the two full formulas are

$$B_0-s_X-s_A-T/2+\lambda_i T+2\gamma_i(p-j_X-j_A-j_T)+U_T,$$
$$B_0-s_X-(A-Z)/8-(T+Z)/2+\lambda_i(T+Z)+2\gamma_i(p-j_X-j_A-j_T+e)+U_A+U_T.$$

## 8. Exact certificate and interpretation

Every variable is nonnegative. Every retained row has the convention left side $\le0$. A nonnegative term may be dropped from the left before taking the integer primitive scaling. This projection accounts, for example, for the unused C split of $X$ and the private-red discount omitted from `tail3a`. The independent formula builder reconstructs each retained row from the cover expressions and checks that every projected coefficient has the correct sign. The pure integer certificate verifies strictly positive integer multipliers, a nonnegative primitive ray, every row at equality, the signs of **all** coefficients after addition, and equality of the rational primal and dual objectives. No solver or floating-point tolerance is part of that proof. [Formula reconstruction](r5_lp_explore.py) · [Integer rows, multipliers and ray](r5_certificates.py)

The resulting coefficient is the exact optimum of the retained relaxation. Its ray is a numerical obstruction to this list of inequalities; realizing it by an actual graph is not required. The dominant contributions to the coefficient of $t$ are B's default and first-stage covers, followed by the first-stage rotation. The B one-spare class is much larger than its two-capture class on the final ray. The improvement stops short of $2.695$. Independent referee review of the graph arguments remains open.

The integer sum has coefficient $4700086841517776504395352008704$ on $t$ and $-12690052210565926710615405029376$ on $n$. Every other coefficient is nonnegative. For $n=0$, the same argument gives $t=0$. The normalized ray has $B_X\simeq0.362$, $B_A\simeq0.137$, and $B_T\simeq0.021$. `B.default` and `B.top` supply about 15.1% and 14.9% of the final $t$ coefficient.

### Primitive primal ray

Each row gives coordinates in exactly the displayed order. The certificate checks their common divisor is one.

| Variables | Integer coordinates |
|---|---|
| n, t, BA, BJ | 4796353914515960129475043515, 12949969574584421117241973035, 658651947096884152267633248, 111441614012621336161377768 |
| BT, BX, BZ, Bb | 102007772674889774640670464, 1735885455975278345849927376, 61933290552611648888978496, 3506240458134030151561356582 |
| Bc, Bd, Bf, Bh0 | 898253668374356542641747726, 104092674008406844267193700, 20818534801681368853438740, 214671259932169186602505224 |
| Bh2, Bha, Bhj, Bht | 0, 0, 0, 0 |
| Bhx, Bia, Bij, Bit | 512148814524289979423721216, 22016627625972715183967064, 0, 95480545844003179336266816 |
| Biunc, Bix, Bja, Bjgood | 0, 676663820895973803854320146, 0, 0 |
| Bjlow, Bjt, Bjx, Bm | 111441614012621336161377768, 0, 512148814524289979423721216, 4416636322748918038508957958 |
| Bmissing, Br, Brall, Brho | 28689686064812749117688568, 193747794190529514818167950, 102007772674889774640670464, 193747794190529514818167950 |
| Brt, Bsa, Bst, Bsx | 0, 82331493387110519033454156, 12750971584361221830083808, 337943461270515215320534116 |
| Bu, Bunc, Bv, Bxd | 0, 0, 163667373594724299282169992, 22910241100147999313434008 |
| Bxr, Bxs, CA, CJ | 583189941922873929619902432, 1129785272952256416916590936, 0, 287879897750343978159997452 |
| CT, CX, CZ, Cb | 1142499855301626231862130880, 661447284648309923709654720, 0, 3018090143930569261494203658 |
| Cc, Cd, Cf, Ch0 | 926263106230289127762420606, 54601044239983541941678416, 8399571663337813141217392, 207383893037536431702580560 |
| Cha, Chj, Cht, Chx | 0, 0, 0, 279611806692240104113626768 |
| Cia, Cij, Cit, Ciunc | 0, 0, 44103493874955153777039360, 0 |
| Cix, Cja, Cjt, Cjx | 827558568115350432043702830, 0, 0, 51111835631914857741200592 |
| Cm, Cmissing, Cr, Crho | 3501636810109975447834371354, 171374978295243934779319632, 475276321242805088869474206, 475276321242805088869474206 |
| Crt, Csa, Cst, Csx | 0, 0, 142812481912703278982766360, 145067415837640699177231092 |
| Cu, Cunc, Cv, F | 0, 0, 0, 449157226127239524872664408 |
| H, L, M, N | 480699875476166387133968304, 679656985429375089250986396, 4796353914515960129475043515, 4796353914515960129475043515 |
| a, k0, k1, k2 | 1274103011824089313464741993, 207383893037536431702580560, 0, 241773333089703093170083848 |
| k3, o, y, z | 0, 379717591767042090966085557, 483546666179406186340167696, 0 |

### Positive dual multipliers

| Row | Integer weight | Row | Integer weight |
|---|---:|---|---:|
| `A.N` | 3054941503309898148770195226624 | `C.repT` | 2570115005596172103406977024 |
| `A.rotation` | 93338314317578102037589868544 | `B.inner.classes` | 294483429426170226460505075712 |
| `E.comparison` | 165043180455260588557740195840 | `C.inner.classes` | 35132688022168708163516104704 |
| `B.N` | 2145561345918387651250622545920 | `B.inner.q1/3` | 20281227921912550031715225600 |
| `B.classes` | 423155928766178536338768519168 | `B.inner.cleanleg` | 137435144506136809626681999360 |
| `B.cut1new` | 46482722658881743291520246784 | `C.inner.q1/3lift` | 2419606613097018468561715200 |
| `B.default` | 709844963372028714270125223936 | `C.inner.cleanleglift` | 17175263153349013133930201088 |
| `B.matchdefault` | 82521590227630294278870097920 | `B.allrepT` | 86990596848583504621665039360 |
| `B.packing` | 7012938496251135344746602719232 | `B.xsplit` | 130155805403743470213646909440 |
| `B.saveT1` | 7907811054124465339657768512 | `B.richsplit` | 99763959609105127929724723200 |
| `B.top` | 701433516934857501370395832320 | `B.pagespatchrich` | 21752595900158445301950738432 |
| `C.blocks-` | 121332111664772375801952731136 | `C.pagesxrich` | 1239258482507093598513266688 |
| `C.classes` | 26286050867657296038881918976 | `C.allabsent` | 4024851791521771578741424128 |
| `C.cut1new` | 5885751437042324130347581440 | `B.legstrongrepeat0` | 40423996144634176051130474496 |
| `C.default` | 7099806336985033965566558208 | `B.cleanRichrepeat` | 10741985616232314525232198656 |
| `C.edges+` | 51150614258211355861290713088 | `B.tail3a` | 41995163265617877745251999744 |
| `C.hits` | 51150614258211355861290713088 | `B.tail3b` | 73808490345790855039061999616 |
| `C.matchdefault` | 54724020645548551524153163776 | `B.innerbias7/12` | 13634438939100873970900992 |
| `C.saveT1` | 1601875140986267578414979072 | `C.tail3blift` | 5465464349583853481927639040 |
| `C.score-repair` | 9515441574174832039685652480 | `C.innerbias7/12lift` | 1626626294519004012478464 |
| `B.helpx` | 28945260542096517571869966336 | `B.hybridN` | 2733027854128239524797559808 |
| `B.savex1` | 9130398802294684822789488768 | `B.helpconv(1/2,1,1)` | 12242811877143342413374149120 |
| `B.helpa` | 11404574657969790757437328176 | `B.preferred(1/6,5/6,N,1,1)` | 22003263633200255705537280 |
| `B.savea4` | 50298334230814537384330317 | `C.preferred(1/12,1/2,N,1,1)` | 1010350590004144279554048 |
| `B.expanded(2,Y,Y,Y)` | 1637476051924577438761162752 | `C.adapt2exactt` | 846490094316199425488191488 |
| `B.repT` | 3960587453976046026996710400 | `C.both1exactt` | 2632055137014432588627345408 |
| `C.savex1` | 1487970868915194302615961600 | `B.expanded(3,N,N,N)exactt` | 1255692898368085747508499456 |
| `C.savea4` | 7987819547092470638148288 | `B.both2repeat0exactt` | 3746947989576270636429253632 |
| `C.savet2` | 67622050599671313094193152 | `B.freepreferredY` | 20661978605575650191556212736 |
| `C.legstrong` | 3285756358457162004860239872 | `B.preferred(5/12,7/12,N,1,1)allreps` | 7087491904291628956689024 |
| `C.unc` | 653701221442729416232894464 | `B.subT` | 434637711747914498341797888 |

### Reproduction

Run in the project directory using standard Python. The empty graph on zero vertices satisfies the inequality immediately. The graph census enumerates orders 1 through 6 by vertex-permutation orbits and checks the orbit totals against the full labeled input counts. The signed census also forgets edges in no triangle after counting their labeled inputs.

| Command | Exit | Checks |
|---|---:|---|
| `python3 -B r5_certificates.py` | 0 | 62 positive integer multipliers, 88 primitive-ray coordinates, 62 rational dot products at equality and the exact dual objective |
| `python3 -B r5_lp_explore.py` | 0 | 62 primitive rows rebuilt independently from the cover formulas and inherited rows |
| `python3 -B r5_obstructions.py` | 0 | 120 shapes, 49,727 exact search states, two surviving three-by-three shapes |
| `python3 -B r5_gadgets.py` | 0 | 15 hand-specified signed frames plus 40 selected layered systems, 9,728 clean-rich cuts, 994 rotated covers, 618 weighted rotation configurations and 544 biased residual configurations |
| `python3 -B r5_stress.py` | 0 | 1,975,492 admissible labeled signed inputs, 9,728 jointly selected systems, 16,566 rotated covers and 38,466 weighted configurations |
| `python3 -B r5_systems.py` | 0 | 33,867 labeled graphs represented by 208 isomorphism classes, 1,401 B and 1,415 C systems, 94,287 row evaluations. An additional 120 seeded graphs of orders 7–10 give 240 systems and 8,040 row evaluations |

The signed census contains 496 third-page and 24 fourth-page occurrences. Its three-or-more-spare singles have fewer than three clean spares. The targeted constructions exercise the two genuine clean-rich conflict shapes, compulsory spokes in ordinary and red-representative books, a sharp repeated-root capture, the absent-opposite captured tip, root-free fourth pages, the blue helper with a receiver, the exceptional remote tip of a second blue representative, capture at a representative spine endpoint, and a clean-rich front whose deletion exposes a previously paid blue opposite. Exact graph packing and transversal sizes and the actual purchased edge sets are computed separately from the Farkas verifier.

## Proof appendices

For reuse independently of the earlier reports, the following sections reproduce their underlying exchange proofs. Their equation numbers and local notation belong to the respective source sections. In particular a generic packing size denoted by $P$ or $H$ in an appendix does not change the main text's variables. The finite proofs are supplemented by the indicated integer backtracking programs.

## Appendix A. First score, simultaneous rotation and the two elementary residual covers

### 1. Choosing the first books

All intersections and avoidance statements concerning triangles or books refer to edges. A single is a triangle. An ordinary double has two pages $uvx,uvy$ and contains their five edges. Its spine is $uv$, its opposite pair is $xy$, and its four spokes join a spine endpoint to a tip. An ordinary triple has three pages sharing a spine and contains their seven edges. A marked book is an entire $K_4$ with its six edges. Its two designated pages may be any two different faces.

Among systems of books with pairwise disjoint edge sets maximize
$$
                        4N+a+(F+z)/2 ,
$$
where $N$ counts all books, $a$ counts all nonsingles, $F$ counts marks, and $z$ counts triples. Break score ties by successively maximizing $N,a,F$. A page from each book gives $N\le n$. In each ordinary multiple book designate a front and a back, leaving the third page in reserve if present. In a marked book we will be free to change the two designations. Let $A$ contain the back pages of all $a$ nonsingle books. Color the edges of the front pages outside the marked books and the edges of the singles **blue**. All other edges, including every marked edge, are **red**. There are $3(N-F)$ blue edges before removing $A$.

An external triangle means one outside the four vertices of every marked book. It meets any marked book in at most one edge. Two distinct faces of a $K_4$ avoid any specified edge, so a marked book touched once can be kept as an ordinary double while avoiding that edge, losing just $1/2$ in the score. Similarly, a triple touched on just one nonspine edge can keep two unaffected pages. If it has two or more contacts and an avoiding page, keeping only that page loses $3/2$, at most one per contact.

* Every external triangle $Z$ has a blue edge. Otherwise keep an avoiding front in each ordinary book it touches, retaining two pages of a triple in the single-contact case, and use two avoiding faces in each marked book it touches. Adding $Z$ as a single gains 4 at a loss of at most 3.
* An external $Z$ avoiding the ordinary backs has at least two blue edges. If its unique blue edge is in a single, make $Z$ its second page. Its other edges miss every ordinary front and back. Each can cost at most half a point for demoting a mark or dropping a reserve third page. The score does not decrease and $a$ increases. If the edge is in an ordinary front, replace that double by two singles, its back and $Z$, demoting the touched marked books and dropping any obstructing third pages. The original book loses at most $3/2$ in bonuses, and the two other edges cost at most one in total. The book count gain is worth 4.
* Away from all marked edges, fix the back $uvy$ of an ordinary **two-page** book, where $uv$ is its spine. Call a triangle a witness on a leg if it has exactly one blue edge and its intersection with all backs is just that leg. If both legs have witnesses, there is exactly one on each. Indeed, two disjoint witnesses on different legs could replace that back by two back pages. The new list has $a+1$ one-old-edge pages relative to the old front selection (including a front in each marked book). If the partners are distinct, the two witnesses have just one other new edge each besides their legs on $uvy$. Drop any reserve third pages these two edges touch. The score does not decrease and $a$ increases. In the collision case, if an unchanged back and a witness have the same front partner, replace that partner by those two single pages. The cost in bonuses is at most $3/2$ at the partner, one at the book of $uvy$, and half for the other new edge of the witness. If the two witnesses themselves share a partner and there is no unchanged back there, replace the partner by those two singles: only the book of $uvy$ and at most two reserve pages can interfere. If the partner is the book of $uvy$ itself its bonus is counted just once. The gain of 4 suffices. No mark is touched. Thus witnesses $uyz$ and $vyz'$ intersect, which is possible only for $z=z'$. Applying this to every pair gives uniqueness.

The small weight on a mark is important. Rewarding a mark by a whole point would not justify the second assertion when the triangle touches two marked blocks.

### 2. A simultaneous rotation bound

Temporarily use the two designated pages of each nonsingle. In particular reserve third pages are omitted from the five-edge supports in the next counts. Buy every single in full and all double spines. Of the distinct present opposites still unpaid choose one representative book for each. Let $p$ be the number of nonrepresentative nonsingles, including any triples. Each representative owns two distinct purchases, its spine and its opposite. All these pairs are disjoint as sets of purchases. The default cost is $3N-a-p$.

A triple cannot itself have a chargeable opposite. If it did, keep its third page and a cross on that opposite as two singles. They are disjoint. The only possible interference outside their original book comes from the opposite. If it is on another ordinary spoke, choose an avoiding page there; if on a reserve page, drop that page; if in a mark, use avoiding faces. The cost in bonuses is at most $3/2$ at each of two books, less than the gain of 4. In particular every triple is a nonrepresentative.

No representative opposite can be a spoke of a triple, including a reserve-page spoke. Otherwise drop the page it hits, leaving two pages, and promote the source to a mark. This keeps the score, $N$ and $a$, and increases $F$, a contradiction. Thus triples receive no arcs below.

The distinct chargeable opposites outside the five-edge supports and singles are exactly the $F$ omitted edges of marked books. Each such omitted edge is chargeable. Any other outside opposite could upgrade its book to a new marked book without interfering with any marked or ordinary support, increasing the score. Choose the marked book itself as representative of its omitted edge. Every other representative opposite is a spoke of a unique different double. Draw an arc from its owner to that double. There are
$$
                              I=a-p-F
$$
arcs, at most one outgoing arc per representative and at most four incoming per book.

A representative may rotate by replacing its spine and opposite with either pair of vertex-disjoint spokes. A nonrepresentative keeps its spine. A triple needs no opposite purchase or keep-back: a triangle avoiding its spine can meet at most two of its three pages. For a nonrepresentative two-page book with present opposite, keep that edge whenever a cross face (one of the two nondefault faces) still needs it. In particular no keep-back is necessary if an incoming unrotated representative already pays for a spoke at **each** spine endpoint. An absent opposite never needs payment.

**Any set of these rotations gives a cover.** The purchases cover each internal triangle of a two-page or marked book. A missed triangle $Z$ is external to every such double and avoids all singles. Call a book forced when its spine is in $Z$; it must have rotated. In a forced book use a cross face, avoiding the spine. If its opposite is in a successor book, that successor can choose a default page avoiding it. Two different four-vertex sets underlying doubles share at most two vertices, since each five-edge support on three common vertices would contain at least two of their three pairs. Hence the two spine endpoints of a forced child lie outside the successor. The successor shares no edge with $Z$ and cannot itself be forced.

Two forced children cannot point to the same successor. Their spines share a vertex $w$ of $Z$, outside the successor. If the incoming spokes share a vertex $v$, then $wv$ belongs to both child supports. If the incoming spokes are disjoint, write them $ux,vy$ in a successor with spine $uv$. The triangle $wuy$ uses one spoke of each child and the spoke $uy$ of the successor. Each of the three books has a page avoiding its respective spoke. Demote an ordinary book to that page, or keep two avoiding faces if it is marked. All other supports miss this triangle. Adding it as a new single gains 4 at a loss of at most 3, a contradiction.

Choose default pages avoiding $Z$ in the other touched books, using the reserve page of a triple if necessary. An external triangle avoiding a spine cannot hit both designated pages of an ordinary double, since to do so it must be an internal cross. Keep **both** cross faces of a forced ordinary representative as a new double on its opposite. This loses no book bonus. Its only possible new conflict is with its successor; that book can avoid the forced opposite and shares no edge with $Z$. There is at most one forced child there. A forced mark can retain its two cross faces at a cost of half a point and has no successor. Elsewhere an ordinary book can avoid a single spoke at a loss of at most one, a mark at a loss of half a point, and a triple at a loss of at most one per contact as in Section 1. Triples receive no forced opposites. The cost of the successor of a forced ordinary book can therefore be charged to that book's spine edge in $Z$. The total loss is at most three, one per edge of $Z$. Adding $Z$ gains 4. The same proof with no forced book covers the default purchases.

Here is a counting proof that some rotation saves $g\ge0$ with
$$
                             3g\ge I-4(p-z).                         \tag{R}
$$
Call an unrotated representative free for this paragraph; its opposite stays paid. At a representative $j$ let $l_j$ be the number of free incoming spokes and $w_j$ the larger count in its two opposite spoke pairs, so $2w_j\ge l_j$. Triples send no requests. If another nonrepresentative's opposite equals a removable purchase of representative $j$, draw an auxiliary arrow from the nonrepresentative to $j$. There is at most one such arrow per nonrepresentative. It sends a bad request if incoming free spokes fail to cover both its cross faces, and a good request otherwise. A vertex without such an arrow sends no bill. Write $c_j$ for the number of bad requests to $j$. Rotating $j$ along its better pair has net savings at least $w_j-c_j$. An unrotated $j$ has net savings zero. Counting separate bills for repeated demands only lowers this estimate.

Each vertex of the enlarged directed graph has at most one outgoing arrow. Compute statuses up the trees toward their sinks or cycles. Rotate a representative exactly when $w_j>c_j$. A nonrepresentative computes its request from its incoming representatives. Let $G_j$ denote the stated net saving for the assigned state at representative $j$. The local accounting is
$$
        {\bf1}_{j\text{ rotated}}+l_j\le3G_j+2c_j .
$$
For an unrotated vertex this follows from $l_j\le2w_j\le2c_j$. For a rotated vertex its slack is $(w_j-c_j-1)+(2w_j-l_j)$. A triple contributes zero incoming spokes and zero bills. At any other nonrepresentative $k$ one has $l_k+2{\bf1}_{k\text{ sends bad}}\le4$. Indeed a bad request has free spokes at only one spine endpoint, at most two.

For completeness, cycles can be assigned with the same **summed** local bound. After the attached trees have been assigned, each cycle vertex has one binary input. A constant transition anywhere resolves the whole cycle by propagation. Otherwise all transitions toggle between their two possible outputs. Along a segment from one representative to the next, possibly through a nonrepresentative, a free predecessor requires a rotated successor and a rotated predecessor requires a free successor. For an intervening nonrepresentative a free predecessor sends the request to good, which lowers the successor's bill. Thus even cycles counted in representative vertices are consistent. An inconsistent cycle has at least three representatives. A representative cannot point to itself. A cycle with just one representative $i$ and one nonrepresentative $k$ would require $f_i$ to be a spoke of $k$ and $f_k$ to equal $f_i$ or the spine of $i$. The former is impossible inside $k$, and the latter is impossible because the spoke $f_i$ meets the tip-pair $f_k$ of $k$, whereas $f_i$ is disjoint from its own spine.

On such an odd cycle rotate one representative even though the rule would leave it free, propagating the alternating states elsewhere. Its gain is zero: a nonconstant transition changes $w_j-c_j$ by exactly one, between zero and one. Its local inequality loses at most one unit. There is another, correctly rotated representative on the cycle. If its predecessor is a representative, the arrival of that free spoke raised $w_j$, so its winning pair has strictly more free spokes than its other pair; $2w_j-l_j\ge1$. If its predecessor is a nonrepresentative, the request has just turned good, so that vertex has at most three free spokes (before the last arrived it sent bad and had at most two). Either case supplies the missing unit of slack.

Each original arc starts at a rotated representative or contributes to some $l_j$ or $l_k$. The rotated representatives have at most one outgoing arc each. Summing the local bounds and cancelling each bad request proves $I\le3\sum_j G_j+4(p-z)$. This proves (R), including defects with absent opposites, opposites in singles or spines, and repeated opposites. We have established
$$
  t\le3n-a-p-g,\qquad a-F-5p-3g+4z\le0.                            \tag{1}
$$

### 3. The second packing and its two residual covers

Remove the edges of $A$ to obtain $G'$. Each triangle in $G'$ has two or three blue edges by Section 1. In a marked block only a three-edge star remains. Allow the deleted face of each marked book to vary, keeping the ordinary books and their designations fixed. Over **all** these face choices and packings of $G'$, first maximize the number $b$ of one-red members and then the total size $m$. Fix an attaining choice and denote its packing by $P'$, its one-red members by $B^*$, and their red edges by $N_R$. Thus $a+m\le n$. There remain $3N-a-2F$ blue edges in $G'$.

Delete the $3m-b$ blue edges used by $P'$. Every remaining triangle has its unique red edge in $N_R$, by the two lexicographic objectives. Denote this family by $S$ and its maximum packing by $Q$, of size $c$. Each member of $Q$ pairs with a different front of $B^*$ on its red edge, forming a double with two blue spokes per page. Write $e_i$ for its spine, $f_i$ for its opposite if present. Let $W$ be the blue legs of the $b-c$ remaining one-red singles. Every choice of a page from each of these doubles, together with the one-red singles, attains $b$. Including the all-blue singles of $P'$ also attains $m$.

A root has red opposite outside $N_R$. Count roots with multiplicity by $\rho$ and their distinct opposites by $r$. Its spine is private, meaning that its $Q$ page is the only member of $S$ on that spine. Otherwise a third page and a cross of the root avoid each other and the rest of $B^*$, replacing one front by two one-red pages. Write $\rho+h_0$ for the number of private $Q$ spines. After deleting the blue edges of $Q$ from $S$, let $Q_1$ be a maximum packing of size $d$ and let $h_1$ of its spines be private in this smaller family. Its spines belong to $Q$ by maximality, and $h_1\le d$.

A helper is a double whose opposite is a root spine. Write $u$ for the number of helpers. A helper is private. Otherwise take a third residual page on its spine and a cross in both it and the helped root. The three red edges are the helper spine, root spine and outside root opposite, all distinct. The third page is disjoint from its own cross; its spine endpoints are outside the root's four vertices, so it avoids the root cross. The two crosses use distinct blue book spokes. This replaces two one-red fronts by three.

Buy all $P'$ singles and the double spines for the moment. Let $v$ be the number of distinct present blue opposites not yet bought. Every double with such an opposite is private. If it has a third residual page, take that page and an all-blue cross using the opposite. If the opposite is outside all front blue edges, these replace its front at the same red count and increase $m$. Otherwise it is a spoke of another front double (a single would already have paid for it). Switch that front to its back. The two four-vertex sets meet precisely in the endpoints of the opposite, and the third page's spine endpoints are outside the other book. The third page and the cross avoid the switched back. This gives the same contradiction. Blue-opposite representatives and helpers are distinct private nonroots, so $v+u\le h_0$.

Let $E_0=3(a+m)-b$, the cost of buying $A$ and the blue edges of $P'$. For any one-red family, pair a maximum packing $D$ of size $P$ with a maximum packing of size $J$ after deleting its blue edges. All residual red edges belong to $D$. Suppose $H$ red spines of $D$ are private before deletion and $H'$ of the second packing's spines are private afterwards. Buying the full unpaired pages and the double spines leaves only possible cross triangles: an escaping triangle otherwise avoids a page per book and augments $D$. An escaping cross has outside red opposite, whose spine is private after deletion, by the third-page exchange just proved for a root. At most $H'$ opposite purchases are needed. Each of the $H$ initially private spines is on an unpaired page and can be dropped, since its unique triangle retains its blue legs. This costs $3P-2J+H'-H$. Alternatively buy the blue edges of $D$ and the full second packing except its $H'$ private reds. This covers the remaining family by maximality and costs $2P+3J-H'$.

## Appendix B. Second score, signed graphs, prefix costs and C repairs

### 1. Three choices of books

Intersections of supports and packings below are edge intersections. A single is a triangle. An ordinary double is the five-edge union of two triangles with common edge \(uv\), its spine. Its other two vertices \(x,y\) are the tips and \(xy\) is the opposite. Its four remaining edges are its spokes. A triple has three pages sharing a spine. A mark is a full six-edge \(K_4\). Different books in a system have disjoint supports. Choosing one page per book produces a packing. A matching in a mark means a pair of vertex-disjoint edges, which meets all four of its triangles.

**First score.** Select the Round 2 optimum
\[
 S_A=4N+a+(F+z)/2
\]
with its original tie rules, maximizing \(N,a,F\) successively. These variables count books, nonsingles, marks and ordinary triples respectively. Let \(p,g\) be the defect count and certified rotation saving from Round 2, Section 2. Its proof gives
\[
 N\le n,\qquad t\le3N-a-p-g,\qquad a-F-5p-3g+4z\le0.                 \tag{1}
\]
We use the original \(N\) in the cover count. Round 2 designates a front and back in each ordinary multiple book and calls the ordinary fronts and the singles blue. Write **original blue** for these edges. Outside the marks every triangle has an original blue edge, and every external triangle avoiding the ordinary backs has at least two original blue edges. Here external means a triangle that is not a face of a mark. We use both assertions with all six edges of every mark still present when testing external triangles. Their exchange proofs and the functional-graph proof of (1) are in [Round 2, Sections 1–2](REPORT_R2.md).

**Second score.** Allow singles, ordinary doubles and marks. Maximize \(4M+o+2L\), where \(M,o,L\) count books, ordinary doubles and marks. Break ties first by maximizing \(M\), then by maximizing \(L\). Call this choice B. Make another choice E with the same primary score and \(M\), this time minimizing the number of marks. Write \(O,H\) for its ordinary doubles and marks. Thus
\[
 M\le n,\qquad o+2L=O+2H,\qquad 8M+2O+3H\le 2S_A.                \tag{2}
\]
The last comparison uses the E system itself as a competitor for the first score. The two tie rules are used on independently selected systems.

**Matching inside marks.** In B buy the three edges of each single and each ordinary spine. Every present ordinary opposite still unpaid must lie in a mark. An edge outside all supports would mark its source at a one-point gain. If it were a spoke of another ordinary double, keep the page there avoiding the spoke and mark the source. The score and book count stay fixed and the number of marks increases. Inside one mark two distinct demanded edges cannot meet at a vertex. Otherwise keep the face opposite that vertex and mark the two distinct sources. The lost mark becomes a single at a cost of two points, the two upgrades recover both points, and the number of marks increases by one. Consequently a perfect matching of each mark pays for all its demands, including repeated ones.

These purchases cover \(G\). A missed triangle avoids all singles, ordinary spines and internal faces of marks or complete ordinary doubles. Inside an ordinary double with absent opposite there are only its two pages. An external missed triangle meets at most one support edge per touched book and can only hit an ordinary spoke. In each touched ordinary book keep an avoiding page, losing one point. In each touched mark keep the two faces avoiding its contact as an ordinary double, also losing one point. Adding the missed triangle gains four while the losses total at most three. The resulting row is
\[
                        t\le3M-2o-L.                               \tag{3}
\]

### 2. Which graph goes into the second packing

We use three signed graphs, with separate second-stage variables. In each, the edges of ordinary front pages and of top singles are blue, and **every edge of every top mark is blue**. Other edges are red. For C use the first-score system, for B and E the corresponding second-score systems. Remove the ordinary backs. In C and E also remove one face per mark. In B leave the entire blue marks in the graph. The prefix sizes, meaning the numbers of packed deleted triangles, are
\[
                  A_B=o,\qquad A_C=a,\qquad A_E=O+H.
\]
Write \(H_P\) for the resulting graph in construction \(P\).

Every triangle in each \(H_P\) has at least two blue edges. For C this follows from the original blue property, and the surviving part of a mark is a star. For B and E an external triangle with no original blue edge would cost at most one point per contacted book to avoid, keeping an ordinary front or the two avoiding faces of a mark. Adding it gains four. If a triangle avoiding ordinary backs and marks has just one blue edge in a single, promote that single to a double. If the unique blue edge is in an ordinary front, keep its back and add the triangle as a second single. The other edges are outside the supports. These exchanges also show the assertion with marks colored blue, since a triangle with a mark edge already has an original blue edge unless internal. Internal triangles surviving in B are all blue.

A stronger property holds in E. If an external triangle avoiding ordinary backs uses one mark edge, one original blue edge and one outside red edge, it is impossible. If the original blue is in a single, promote that single and demote the mark to the two faces avoiding its contact. The primary score and \(M\) stay fixed, with one fewer mark. If the original blue is in a front, use its back and the new triangle as two singles and demote the mark. The score strictly increases. Thus in E every triangle using a mark and avoiding ordinary backs is all-blue, even before deleting marked faces. The same holds in C, where every such external triangle uses exactly one marked edge and two original blues. In E an external all-blue triangle may use two different marks. These distinctions will determine the hit counts in Section 5.

In C and E jointly choose the deleted marked faces and a packing \(P'\) to maximize its one-red count \(b\), then its total size \(m\). Make the same packing choice in the fixed B graph. Then \(b\le m\) and \(A_P+m\le n\). Buy the blue edges of \(P'\) temporarily. Every remaining triangle has a unique red edge, and that edge belongs to a one-red front of \(P'\). Otherwise add the triangle, improving \(b\) or \(m\). Denote the residual family by \(S\). A maximum packing \(Q\) of \(S\), of size \(c\), pairs with different one-red fronts on their red edges. This makes \(c\) red-spine doubles. Delete the blue edges of \(Q\) and let the next maximum packing \(Q_1\) have size \(d\). Its red spines occur in \(Q\); its pages supply \(d\) disjoint third pages.

Here and below the same letters \(b,m,c,\ldots\) in different constructions denote separate counts. Write \(N_R\) for the red edges used by \(P'\). A root is a double with a red opposite outside \(N_R\); \(\rho\) counts roots and \(r\) distinct such opposites. Count by \(v\) the distinct blue opposites not paid by the full unpaired \(P'\) singles or by the spines. Let \(\rho+h_0\) count \(Q\) spines private in \(S\), meaning that only their own \(Q\) page occurs on that red edge. Let \(h_1\) count \(Q_1\) spines private after deleting the blue edges of \(Q\). We have
\[
 r\le\rho,\quad v\le h_0,\quad h_1\le d,\quad \rho+h_0+d\le c.
\]
For privacy of a root, a third residual page and a cross on the outside red opposite would replace its front by two one-red pages. For a chargeable blue opposite use the third page and an all-blue cross. If its opposite is on another double's front spokes switch that double to its back. This increases \(m\) at fixed \(b\). The two underlying four-vertex sets share only the two endpoints of the opposite, so the third page avoids the switched back. Distinct blue representatives are private nonroots. The later \(d\) spines were not private initially. These arguments are the signed exchanges of [Round 2, Section 3](REPORT_R2.md).

Put \(E_0=3(A_P+m)-b\). The two ordinary residual cover allowances are
\[
 R_1=3c-2d+h_1-\rho-h_0,\qquad R_2=2c+3d-h_1.                    \tag{4}
\]
Indeed, pair \(Q,Q_1\) on their reds. Buy their unpaired singles and double spines. Only internal crosses on outside red opposites can escape, by switching to avoiding pages and augmenting \(Q\). Such spines are private in the second residual by the third-page exchange, so at most \(h_1\) extra purchases suffice. Originally private \(Q\) reds are unpaired and can be dropped. Alternatively buy all \(Q\) blue edges and all \(Q_1\) edges except its private reds. Maximality covers the remaining family. This second cover contains **every blue edge of \(Q,Q_1\)**. Hence \(t\le E_0+R_i\) in all three constructions. Buying all \(P'\) singles, the \(c\) spines and their distinct unpaid opposites gives
\[
                       t\le 3(A_P+m)-2c+r+v.                       \tag{5}
\]
A missed triangle could be added after choosing an avoiding page per double, at fixed or improved red count. All three of these covers include the prefix in full before the discounts below.

In both cuts buy all noncrossing edges of the top marks, counting the surviving blue edges only once. An external triangle on a deleted marked face and avoiding ordinary backs is all-blue by Section 2. In an ordinary two-page book drop a crossing back leg if all one-original-blue witnesses on that leg have noncrossing original blue edge. A witness avoids marks and meets the backs only on that leg. If both legs have witnesses there is exactly one on each. In C this is the original witness exchange. In B and E two disjoint witnesses on different legs either promote two different single partners at the cost of demoting the owner of the back, or increase the book count in the partner collision case, as in Round 2, Section 1. There are no reserve-page costs in B or E and these witnesses avoid the marks. Equivalently a witness using another book's front spoke would allow its back and the witness as two singles while demoting the owner; an internal cross with the owner's front can only be a witness when its opposite is a free edge, which would mark the owner. For E and B an opposite on another back, another front, or a mark cannot be such a witness. Thus the distinct-single and same-single exchanges suffice. Two intersecting witnesses on different legs must have the same outside tip, giving uniqueness. If one leg has no witness it saves \(1/2\); when both have witnesses each saves \(1/4\). Keep triple backs in full. An external triangle on a dropped crossing leg and a mark has an original blue edge by the zero-original-blue exclusion, so it has a bought noncrossing edge. Away from the marks, a triangle on a dropped crossing back leg with at least two original blue edges has a noncrossing blue edge. If its only original blue edge crosses, precisely one of its two other edges crosses. When both these other edges occur in backs, the noncrossing one remains. A blue back spine also remains. The only other possible failure is a witness on that leg, whose blue edge the rule requires to be noncrossing. This proves that the deletions can be made simultaneously.

Including half the relevant blue edges, the mean ordinary-back cost and the marked purchases gives the baseline, before the \(W\) and red terms,
\[
 T_B=3M/2+2o+3L/2,\quad T_C=3N/2+2a-F/2+z/2,\quad
 T_E=3M/2+2O+3H/2 .
\]

### 5. Lifting covers through the marked blocks

For C let \(k_j\) be the number of original marked blocks on which \(P'\) uses \(j\) surviving spokes, \(0\le j\le3\). All hits are blue and occur on all-blue singles, since the one-red triangles avoid marks. In E define \(h\) as the total number of such hits, and in C write \(y=\sum j k_j\). Therefore
\[
 \sum k_j=F,\qquad y\le m_C-b_C,\qquad h\le2(m_E-b_E).
\]
In both constructions every hit spoke was **actually bought** in each residual cover.

Compare first scores by keeping every ordinary back and the marked deleted faces as singles, together with all second-stage books, the \(d\) third pages and one marked root per distinct outside red opposite. These roots and third pages do not meet the old marked blocks, including the roots' newly bought red opposites. A zero-hit old block can be restored to a full mark. At one hit retain the two faces avoiding that edge, including the deleted face. At more hits keep its deleted face. The half-unit bonuses over the prefix singles are thus \(3,2,0,0\). For E their sum is at least \(3H-3h/2\), from the four individual cases. Consequently
\[
\begin{aligned}
8(a+m_C)+2c_C+r_C+d_C+3k_0+2k_1&\le2S_A,\\
16(O+H+m_E)+4c_E+2r_E+2d_E+6H-3h&\le4S_A.                       \tag{7}
\end{aligned}
\]

**Zero or one hit.** In a zero-hit block replace the three deleted face edges by a matching. In a one-hit block the hit is already bought; add its opposite. This meets every internal triangle. A newly missed external triangle is all-blue and avoids all purchased \(P'\) blue edges. In each changed block where it needs a previously deleted edge, choose a deleted face avoiding that edge and the hit, if any. This is possible because an opposite pair would have been bought. In E it may be necessary to switch two different blocks; their choices are independent and an external triangle uses at most one edge in either. Now \(P'\) survives and the new all-blue triangle augments \(m\). This contradicts the joint optimum. In E leaving all higher-hit blocks alone gives
\[
 t\le E_0+R_i-H+h/2\quad(i=1,2),                                  \tag{8}
\]
since at most \(h/2\) blocks have at least two hits.

**Two hits in C.** Label the marked star center 0 and the hit spokes 01 and 02. Every triangle of the mark except the deleted face 123 is already hit by these spokes. Consider external triangles on a face edge which avoid ordinary backs and all blue purchases of \(P'\). Each is all-blue, touches no other mark, and its other two edges avoid all of \(P'\). If one face edge has no such witness, buying the other two covers the face and its witnesses. If all three have witnesses, those on 12 and 13 must intersect. Otherwise switch the surviving star center to 1, keep the single on 01, discard the all-blue single on 02 and add the two disjoint witnesses. This increases \(m\) with \(b\) fixed. The same reasoning at center 2 applies to 12 and 23. Intersection of external witnesses on different face edges is possible only at a common outside tip; applying this to every pair forces a unique common tip \(w\) on all three edges. Buy 12 and \(3w\). Thus the extra costs by hit count are at most \(2,1,2,3\), giving
\[
                    t\le E_0+R_i-F-k_1+k_3.                         \tag{9}
\]

**A repair paid for by packing slack.** In C write \(s_0=n-a-m\). At blocks with two or three hits choose greedily disjoint pairs of external witnesses on different deleted edges, at most one pair per block, with all selected triangles edge-disjoint across blocks. The witnesses avoid the rest of the prefix and \(P'\); each pair replaces its own packed deleted face by two triangles. At most \(s_0\) pairs can be chosen. Buy the four outside blue edges of each chosen pair, and keep the three face edges in those blocks. At an unchosen heavy block the remaining witnesses contain no disjoint pair on different edges. As above, an empty witness class or the common-tip argument now uses at most two purchases. The zero- and one-hit blocks cost at most two. Against a two-purchase allowance per mark each pair cost at most five extra edges. This proves
\[
                         t\le E_0+R_i-F+5s_0.                         \tag{10}
\]

**A repair paid for by the first score.** Use the second residual cover \(R_2\). Its purchases include all blue edges of \(P',Q,Q_1\). On heavy blocks choose a maximal edge-disjoint family of remaining external witnesses with at most one per block; let its size be \(u\). Each is all-blue, uses precisely its own marked face edge, and avoids the rest of the book system in the first line of (7). In particular all newly marked root opposites are red. Promote the \(u\) distinct heavy prefix singles to doubles using these witnesses. This improves that competitor by \(u\) whole points. Define
\[
 \Delta=2S_A-[8(a+m_C)+2c_C+r_C+d_C+3k_0+2k_1].
\]
Then \(2u\le\Delta\). Buy the two outside blue edges of each chosen witness. At every unchosen heavy block no witness remains, so one edge suffices for its deleted face. Use at most three at each chosen heavy block, two more than the one-edge allowance. This proves the final row
\[
 t\le E_0+R_2-(k_0+2k_1+2k_2+2k_3)+2\Delta.                       \tag{11}
\]
The use of the second residual cover here matters. The first can leave blue spokes of a triple unpurchased.

## Appendix C. Two-spare obstructions, spoke groups, rotations and marked default lifts

### 2. The finite two-spare lemma

The following argument takes place in either signed graph. Put $W$ equal to both blue legs of every unpaired **one-red** single. On its red spine a *spare* is another one-red page avoiding all of $W$. A spare is *usable* when each default double has at least one of its two pages disjoint from it. The red spines of the singles and doubles are distinct. An unusable spare must be an internal cross of a double with opposite equal to the single spine. A usable spare misses the entire support of any such double. Indeed a blue-spoke contact there forces its tip to be a spine endpoint of that double and makes it an internal cross.

For a single with exactly two usable tips $s,t$, call its spine endpoint $x$ *captured* if $xs,xt$ are spokes of a single default book. Necessarily $st$ is the spine or the tip pair of this book. This definition also applies when the tip pair is a nonedge. The two endpoints of a single cannot be captured by the same book: its own red would be the book's spine, or its two alternative pages would be unusable crosses.

An outside-red triangle is one whose red lies outside $N_R$. The assertions below are about a triangle meeting $W$ in one or two edges. In the two-edge case the edges come from different singles, since the two legs of a single determine its triangle.

* With one affected single, three usable spares exclude the triangle. With two usable spares the spine endpoint on its affected leg must be captured.
* With two affected singles, lists of sizes $2,3$ or $3,3$ exclude it. With sizes $2,2$, their two unordered tip pairs must be equal. These statements also hold with longer lists when the displayed sublists can be chosen.
* For equal two-element lists, suppose both spine endpoints on the affected legs are uncaptured. If either single has no captured endpoint, the triangle is impossible. Otherwise the two *other* spine endpoints must be captured by the same book. That book must have spine $st$. If its opposite is present, the only possible pattern has the common vertex of the affected legs as the **front tip of both singles**.

Here is the finite proof, with its full decision procedure in [r4_obstructions.py](r4_obstructions.py). It strengthens the necessary-condition screen of Round 3 by explicitly searching for a larger one-red packing before accepting a blocker configuration.

1. Label the triangle $012$, with outside red $01$. The front on $02$ is $023$, and if $12$ is also affected its front is $124$. The extra labels must differ since otherwise the fronts share an edge. On each front both choices of red other than its affected leg are tried. Choose each unordered spare-tip set among previously named vertices and consecutive fresh labels, excluding the spine endpoints. Prescribe its two blue legs; reject any hit on front blue legs, color inconsistency, or triangle with two red edges. The enumeration of these labeled shapes is the one in [Round 2, §5](REPORT_R2.md); the one-front generator is included in the new checker.
2. Let the pool consist of the blue edges of the spares and the danger triangle outside the named fronts. Only a default book with a pool edge on **each** of its pages can block the use of this pool. Enumerate *all* such books. Orient each of two chosen pool edges from spine endpoint to tip, with different tips. If the spine endpoints differ all four vertices must be distinct. If they agree, choose the other endpoint anywhere among the named vertices or use a fresh label. Reject color conflicts, intersections with named fronts, a spine already named red (including the outside red), and a book blocking an individual usable spare. Tests of uncaptured endpoints discard books that would capture the specified endpoint. To test the same-book conclusion discard books capturing both other endpoints. To test the type of that book force the proposed book at the start of the recursion.
3. For selected support-disjoint books take their red spines, the one or two front spines, and the outside red. Try to pack **one triangle on every one of these reds**, using the known blue edges. This is exhaustive backtracking over the possible tips on each red, forbidding reuse of a blue edge. If it succeeds, any further actual book that prevents extension must hit this particular packing on both pages. Branch on every allowed such book disjoint from the selected supports, enforcing joint color validity. Failure to find a packing is a surviving obstruction. Each branch adds a distinct book from a finite list.
4. To see completeness, follow the books of a hypothetical counterexample. An unlisted actual double has a page avoiding the whole pool, or occurs in the enumeration. Other unchanged singles avoid all new edges because the spares avoid $W$, and the danger's contacts with $W$ were named. Blue edges outside the pool used by the search lie in named fronts or selected book supports, disjoint from all other default books. Thus a packing which no further actual book blocks extends to $b+1$ one-red triangles. A fourth vertex outside the initial labels can be split into private labels across distinct books: when these labels are identified again, distinct used **edges** remain distinct by support disjointness and by freshness relative to the pool. Actual triangles constructed in the split graph map to triangles. This proves the claimed implication from the finite test, including when a single blocker obstructs several choices.

The counts of (initial shapes, surviving shapes) are $(3,1),(3,0),(21,4),(22,0),(43,0)$ for lists $(2,-),(3,-),(2,2),(2,3),(3,3)$, respectively. The four surviving two-by-two shapes have spare tips 5 and 6 on both sides, one shape per front-spine orientation. For the last refinement the other endpoints are labels 3 and 4. Forcing the book with spine 34 and tips 5,6 leaves no shape with both affected endpoints uncaptured. Forcing the book with spine 56 and tips 3,4 with blue 34 leaves only the double-front-tip orientation. In the other three orientations red 34 itself gives a forbidden two-red triangle. All these are assertions in the executable proof.

### 3. Which crossing legs to omit

Partition the $b-c$ singles into four classes. $X$ has at most one usable spare, $J$ at least three. Among the exactly-two class let $T$ have both endpoints captured and $A$ have zero or one captured endpoint. Here $A$ is a local count, written $\texttt{BA}$ or $\texttt{CA}$ in the certificate. In the singly captured case the *remote leg* joins the front tip to the uncaptured spine endpoint. Let $Z\le A$ count singly captured singles whose capturing book has the tip pair of their spares **as its spine** and has absent opposite. The counts in this paragraph are independent of vertex coloring.

Assign independent fair bits to vertices. Always buy the noncrossing blues. Use the same top extension as in Round 3: buy noncrossing marked edges and the ordinary backs with the witness-free leg deletions, keeping triple backs intact. These purchases cover triangles on the prefix as in [Round 3, §3](REPORT_R3.md). Their combined expected cost including the initial blues is
$$
  K_B=3M/2+2o+3L/2,\qquad K_C=3N/2+2a-F/2+z/2 .
$$
All extra purchases and omissions below affect the signed part only.

In the leg-deletion cut omit both crossing legs of $J$ and of uncaptured two-spare singles. Omit the crossing remote leg of the singly captured singles outside $Z$. In $Z$ group remote legs by their capturing book. Its two tips label two groups; within each group the red spines share that tip. Their other endpoints are distinct red neighbors of the tip, their front tips are distinct blue neighbors, and the two sets are disjoint. Thus the remote legs in each group form a matching. A conflict is a pair of adjacent remote legs from opposite groups whose two other endpoints form an outside red. No remote leg can have two conflicts: along three successive legs $x_0x_1,x_1x_2,x_2x_3$ the first and third belong to the same group, with tag $a$. Each has one red neighbor and one blue neighbor of $a$ as endpoints. A red $x_0x_2$ requires both its ends to be blue neighbors of $a$, since they are both neighbors and two reds on a triangle are forbidden. Then $x_1,x_3$ are red neighbors of $a$, so $x_1x_3$ cannot be red. The three legs are on four distinct vertices by disjointness in the same group. The conflicts therefore form a matching **on legs**. Omit crossing legs except for one restored leg in each conflict with both legs crossing. Two distinct adjacent legs cross together with probability $1/4$. The mean number omitted in $Z$ is at least $Z/2-Z/8=3Z/8$.

The finite lemma excludes an outside red whose only $W$ contacts are omitted, with one exception. In the double-front-tip pattern in a present-opposite spine-book group, write $x,y$ for the other two vertices of the danger triangle. Both are remote spine endpoints, and $xs,xt,ys,yt$ avoid *all* $W$. The two one-red pages on $xy$ at $s,t$ both avoid $W$. Any outside-red triangle avoiding $W$ must block both pages in some double, since otherwise it augments the maximum one-red packing. Thus it is a root cross. The two pages must belong to distinct roots: a single root having both as crosses would have red spine $st$, already occupied by the capturing book with different tips. In particular this exceptional outside red is an opposite of at least two roots. The same-book assertion of §2 excludes conflicts between remote groups of different books, even if they have the same spare-tip pair. Inside a group, two singles with the same tagged endpoint cannot have an outside-red triangle on their remote legs, since these legs are disjoint.

Charge outside reds as follows. An opposite of one root costs at most $3/8$, the probability its two tips agree and at least one spine endpoint differs. An opposite shared by $k\ge2$ roots may be bought whenever noncrossing, at cost $1/2\le3k/8$, including the exception just proved. The total is at most $3\rho/8$.

There is also a saving on the *original* root spines in this cut. Swap a root's red spine and its outside-red opposite: its cross faces are now its two pages. This still gives a maximum-size one-red packing, with the same $W$ and the same blue spokes. Every spare on an unrelated single spine meets at most one of these four spokes, since two contacts would make it an internal face with one of the two root reds. Thus usability and capture are unchanged. The selected-leg rule remains valid: the unordered two pairs of the book are unchanged, its opposite and spine are both present, and no absent-opposite group changes. An original root spine with no helper is now an outside red with only one root. It needs payment only for one of its own two original pages and thus costs at most $3/8$. The other spines cost at most $1/2$. There are at least $\rho-u$ unhelped roots. The cut that retains all of $W$ has the same upper allowance by the identical swap without omissions. Consequently put
$$
 B_0=K+(b-c)+b/2+\rho/4+u/8.
$$
The term $b-c$ buys the crossing $W$ legs before savings. The estimate just proved is
$$
                    t\le B_0-J-A/2+Z/8.                 \tag{1}
$$
This is $\texttt{cut2new}$, also allowing the smaller uniform $A/2$ credit for the uncaptured members of $A$.

### 4. Paying one blue edge for several spines

For a single $j$ let $h(j)$ count default books whose opposite is its red spine. At most $2h(j)$ unusable spares exist. For $V=X,A,T$ write $h_V=\sum_{j\in V}h(j)$, and let $j_V$ count the members with $h(j)>0$. Define
$$
 b_X=1/4,\qquad b_A=b_T=1/8,\qquad
 s_V=\sum_{j\in V}b_V4^{-h(j)} .
$$
These are the suffixes $h\mathrm{x},j\mathrm{x},s\mathrm{x}$, etc., in the checker. With all of $W$ bought, a noncrossing single red need not be bought when its endpoints and **all** its spare tips agree. For $k$ distinct tips the unconditional probability is $2^{-1-k}$. Bounding $k$ by the usable count plus $2h(j)$ proves
$$
                         t\le B_0-s_X-s_A-s_T.                 \tag{2}
$$
For an integer $i\ge0$, the line through consecutive values $4^{-i},4^{-i-1}$ minorizes $4^{-h}$ on nonnegative integers. Separating the zero-help singles yields
$$
 s_V\ge b_V(V-j_V)+b_V4^{-i}\big[(1+3i/4)j_V-3h_V/4\big].     \tag{3}
$$
This proves every $\texttt{save}$ row, with the integer $i$ given by its suffix.

Write $p_*=c-r-v$ for the number of books left after assigning one representative to each distinct chargeable red or blue opposite. For each unordered pair of vertices select one book with that pair as its spine, if it exists. Otherwise select one book with that pair as its tips, if any. Choose the tip-book representative consistently with the charge representatives when the pair is chargeable. Call a book *secondary for its tip pair* if it was not the selected book for that pair. The number $w$ of such books satisfies
$$
                    w\le p_*-j_X-j_A-j_T.                     \tag{4}
$$
Indeed each of the $r+v$ charged pairs has no book on it as spine and has a selected tip book. Each helped single spine is a different pair with its own selected tip book. All these books are different. Let $e$ count books with absent opposite in the signed graph. They are nonrepresentatives and disjoint from all books counted by the $h_V$, so
$$
                         e+h_X+h_A+h_T\le p_* .                \tag{5}
$$
This is $\texttt{absent}$. The code uses the name $\mathrm{missing}$ for $e$.

For every $T$-single with tips $s,t$, its two capture books are distinct. At least one is secondary for the tip pair $st$: at most one book is selected for the pair, and every capture other than that selected book has $st$ as its tips. Assign the single to a captured endpoint in such a secondary book. Group by assigned book and assigned endpoint. There are at most $2w$ groups. A group consists of $d'$ distinct red spines $uv_i$ sharing $u$ and having the same two usable tips $s,t$. The partners $v_i$ are distinct and outside $u,s,t$.

Keep all of $W$ in the cut. For this group let $D$ count the $v_i$ agreeing with $u$, and $B$ count the vertices among $s,t$ opposite $u$. If $B=0$ the two usable pages create no demand. Otherwise buy either those $D$ reds or the $B$ crossing spokes from $u$, whichever costs less. This covers all dangerous usable pages on the group's spines. Conditional on the bit of $u$, the variables are independent $\mathrm{Bin}(d',1/2)$ and $\mathrm{Bin}(2,1/2)$. The mean cost is
$$
 f(d')=\mathbb E\min(D,B)=1-(1+d'/4)2^{-d'} .                 \tag{6}
$$
For example, the two tails in the expectation are $(3/4)\Pr(D\ge1)+(1/4)\Pr(D\ge2)$. The increments $f(i+1)-f(i)=(i+3)/2^{i+3}$ decrease. Put $\lambda_i=f(i+1)-f(i)$, $\gamma_i=f(i)-i\lambda_i$. Then $f(d')\le\lambda_i d'+\gamma_i$ on the nonnegative integers. Costs from different groups may overlap, which can only help.

Any unusable pages on a helped $T$-spine can be paid by buying its red when dangerous. Their total expected extra cost is at most $j_T/2$, and also at most $3h_T/8$: the two crosses of each helping book can be dangerous only when the tips agree and at least one of its spine endpoints differs. For either permitted upper bound write $U_T$. Define $U_A$ the same way. The other red allowances in $B_0$ still suffice because $W$ was kept. This gives
$$
 t\le B_0-s_X-s_A-T/2+
       \lambda_iT+2\gamma_i(p_*-j_X-j_A-j_T)+U_T.              \tag{7}
$$
It proves the $\texttt{adapt}$ rows.

We can group the $Z$-singles too, by their unique capturing book and captured endpoint. Here $s,t$ are the book's spine, and each of its two tips supplies at most one group. There are at most $2e$ additional groups. Outside $Z$, a member of $A$ earns at least $1/8$ discount if only its usable spares are considered. For a helped member, its unusable pages add at most the corresponding $U_A$ allowance, whether it was grouped or left alone. Consequently
$$
\begin{split}
t\le B_0-s_X-(A-Z)/8-(T+Z)/2
   +\lambda_i(T+Z)+2\gamma_i(p_*-j_X-j_A-j_T+e)+U_A+U_T .
\end{split}                                                     \tag{8}
$$
Rows $\texttt{both1}$ and $\texttt{both2}$ use $U_V=j_V/2$. The two digits after $\texttt{h}$, when present, specify replacing that price by $3h_V/8$ for $A,T$, respectively. Thus every cut row is an actual expected-cover upper bound. Only $i=1,2$ are needed in (7)–(8).

### 5. Dropping single reds from the rotated default cover

This cover is used in B. Start with the unrotated default allowance $D_0$. In each of the $r+v$ representative books replace its spine and opposite purchases by a uniformly random one of the two opposite blue spoke pairs. In each nonrepresentative keep the spine. Independently include each of its two blue spoke pairs with probability $1/2$. Thus a nonrepresentative buys zero, two or four blue spokes, with mean two. All book choices are independent.

When no pair is included, restore the opposite if a cross still needs it. A nonempty choice hits both crosses. With all unpaired singles still bought, these purchases cover by the signed rotation lemma. Briefly, a missed external triangle can force at most one rotated red spine. Use a cross avoiding that spine and, if its blue opposite is in another book's spokes, choose an avoiding page there. That book shares just the forced tips with the forced book and no edge with the missed triangle. Elsewhere choose avoiding pages. If the forced cross is all-blue, the missed one-red triangle restores the red count and increases the size. In all other cases one of the two packing objectives improves. The internal crosses and pages have already been covered. [Round 3, §4](REPORT_R3.md)

The blue legs of **every** spare have at least one opportunity to be bought. Either a leg is on a bought all-blue single, or a leg is a spoke of a default book. Otherwise the spare misses both the blues of $P'$ and all of $Q$, including its reds since its spine is unpaired. This contradicts maximality of $Q$. A leg on a book is bought with marginal probability $1/2$.

Two usable spares are both hit with probability at least $1/4$. An automatically hit spare poses no problem. Contacts in different books give independent chances. In the same nonrepresentative the two pair indicators are independent unless identical, which only helps. In a representative the only obstruction would be if every possible contact is in that same book, and the two spares require opposite choices there. Pick one spoke from each. They must be adjacent, hence meet at a spine endpoint of the **single**, because the two spare tips are different. This endpoint is captured. Each spare has just one contact in that representative: two would form one of its internal crosses and be unusable. Write $w$ for the remote spine endpoint, and $s,t$ for the spare tips. The blue edges $ws,wt$ meet no default book and no unpaired single. The pair $st$ is either the representative's spine or its chargeable opposite, hence is present.

* If $st$ is its spine, $stw$ is a new residual page contradicting its privacy.
* If $st$ is its outside-red opposite, $stw$ augments the one-red packing.
* If $st$ is its blue opposite, keep an avoiding page wherever $st$ is a spoke. It is not on an unpaired single. Adding $stw$ now increases $m$ at fixed $b$.

Thus the putative obstruction cannot occur. For a $T$-single the better probability $1/2$ holds. Its capture books are distinct, and at least one is a nonrepresentative: only the selected book for this pair can be a representative. If the other book is a representative it guarantees one spare, and the nonrepresentative independently covers the other with probability $1/2$. If both are nonrepresentatives, the two adjacent contacts in each book lie on different pair choices. Both spares are hit with probability $(3/4)^2=9/16$. The probability lower bounds for $X,A,T$ are therefore $l_X=1/2,l_A=1/4,l_T=1/2$.

Temporarily reserve the single red when a helping book for it includes no blue pair. Otherwise all unusable spares are hit, because each such book has bought a matching. If all usable spares are hit too, drop the single red. Its own front still has its two bought blue legs, and every other page not avoiding $W$ is also covered. These red deletions are simultaneous since a triangle has at most one red. The usable-spare event can be witnessed without inspecting any of its helping books: usable spares miss those books entirely. Thus it is independent of their random choices. The saving on a class-$V$ single is at least $l_V(1-h(j)/4)$, by the union bound on empty helping books; a negative lower bound is harmless.

The mean extra cost of blue spokes is $2p_*$. For the empty nonrepresentatives reserve at most $(p_*-e-h_X-h_A-h_T)/4$ additional opposite purchases. The absent opposites need none, and the removed helper costs have just been charged to the associated single reds. This proves $\texttt{B.rand2.25}$:
$$
 t\le D_0+\tfrac94p_*-\tfrac14e
       -\tfrac12X-\tfrac14A-\tfrac12T
       -\tfrac18h_X-\tfrac{3}{16}h_A-\tfrac18h_T.                \tag{9}
$$

### 6. Matching lifts in the default covers

**Intact B marks.** Every external one-red page meeting a top mark uses exactly one marked edge, one edge of a top *single*, and an outside red. Indeed an original blue is necessary by §1. If it were an ordinary front edge, its back and this page could be used as two singles while demoting the touched mark to a double; the primary score increases. Two edge-disjoint such pages on different marks cannot have the same single partner. Replacing that single by both pages and demoting the two marks costs two bonuses and gains a book worth four.

Make a bipartite graph between the top marks and the second-stage red spines. An incidence means a one-red front or $Q$ page on that spine touches that mark. A matching of size $j$ selects edge-disjoint pages: different spines belong to disjoint one-red books. The top single partners are distinct by the preceding exchange. Demote each of the $j$ marks to the two faces avoiding its contact and promote each partner to a double. The net primary score and $M$ stay fixed, so $j\le L-H$. There is a vertex cover of this incidence graph with $x$ marked vertices and $y'$ spine vertices satisfying $x+y'\le L-H$. For completeness, from unmatched left vertices of a maximum matching follow unmatched edges left-to-right and matched edges right-to-left. The unreached left vertices and reached right vertices cover every edge. No unmatched right vertex is reached, and exactly one endpoint of each matched edge belongs to the cover.

Ignore the $x$ marked vertices. Put $\ell=m-b$. A remaining block is *internal* if it contains a face $T_0$ of $P'$. In an external block each of its four faces must either meet a one-red front or be hit by **at least two** external all-blue singles. A face with no hit would increase $m$; a face with only one all-blue hit could replace that single, winning the internal-face tie. An external single uses at most one edge in this block. Counting face-edge incidences shows that an external block requires four units when a front one-red hit counts twice and an external all-blue edge hit counts once.

In an internal block count by $j$ all other edge hits from $P',Q$ on its three complementary spokes. If $j\le1$, replace its three face purchases by a matching containing the hit if any. This saves at least one, even when the hit is on an unpurchased $Q$ spoke. Let $s$ count these replacements in the remaining blocks. An internal block gets two counting units from its face, $j$ from other contacts, and two units for an eligible replacement. This gives at least four, since $j+2{\bf1}_{j\le1}\ge2$. Across blocks the all-blue singles provide at most $2\ell$ units: an internal face provides two only in its own block, any other all-blue triangle has at most two marked contacts by the original-blue requirement. A selected spine provides at most three units, two for its one-red front and one for its back. All one-red hits outside the ignored marks have selected spines. Therefore
$$
            4(L-x)\le 2\ell+3y'+2s,\qquad s\ge2H-\ell.          \tag{10}
$$

**The price of an exposed opposite.** For each replacement, additionally buy any distinct default opposite formerly paid by its face that the matching fails to buy. Such a source is private in the original residual. To prove this let its opposite be $f$ and suppose there were a third residual page. The two spine endpoints of the source lie outside the changed block: a spine endpoint inside would put two source spokes in the block, disjoint from its packed face, although at most one such hit is allowed. Hence the third page cannot use a marked edge there. Switch the internal packed face to one avoiding $f$ and the one hit, if any. This is possible: opposite edges would have been bought together, while adjacent edges have an avoiding face. The switch preserves all other packed pages, including the source back. Replace the source front by the third page and an all-blue cross on $f$. The two new pages are disjoint, the cross uses only the source spokes and $f$, and $f$ was previously occupied only by the internal face. This increases $m$ at fixed $b$.

Such a private source is neither a root, a blue charge representative, nor a root helper, since its original opposite was blue and already paid. Distinct new charges have distinct sources, so they cost at most $h_0-v-u$. To check the resulting cover, a newly missed triangle must use a removed edge. All internal top-mark faces and default crosses are covered. In every changed block it touches, choose an internal face avoiding its contact and the one packed hit if any. All other second-stage supports are undisturbed. The missed triangle avoids all red spines and the unaltered single purchases. Unless it is a paid internal cross, it can evade a page of each default double. It can therefore augment the packing after these simultaneous face switches. This contradiction proves
$$
                       t\le D_0-2H+\ell+h_0-v-u.                 \tag{11}
$$

**Deleted C faces.** Perform the same replacement on the prefix faces with zero or one hit. A one-hit edge is already bought on an all-blue single, so the savings are $k_0+2k_1$. Any newly chargeable opposite was absent from the old signed graph because it lay on the deleted face. If its source had a third residual page, change the deleted face to avoid the new opposite and the one hit. All one-red pages avoid marks in C. The third page and all-blue cross increase $m$ at fixed $b$, contradicting the *joint* maximization over deleted faces. The source is again a private nonroot distinct from the old charge representatives and root helpers. A newly missed external triangle touching a replaced face is all-blue; switch the deleted face to avoid its contact and the existing hit, and apply the same avoiding-page argument. Higher-hit blocks keep their original face purchases. This gives
$$
                        t\le D_0-k_0-2k_1+h_0-v-u.                \tag{12}
$$
Equations (11) and (12) are the two $\texttt{matchdefault}$ rows.
