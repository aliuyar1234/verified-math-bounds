# A universal triangle-cover bound of 1707/623

For every finite simple graph, if $n$ is the largest number of edge-disjoint triangles and $t$ is the smallest number of edges meeting every triangle, then
$$
                         623t\le1707n .
$$
The ratio is $2.739967897271268\ldots$. It is below $11/4$ by $25/2492$ and below the Round 1 constant $16105/5831$ by $11414/518959$. The argument uses a finite local classification of 43 cases. Section 5 gives the enumeration and its completeness proof. The final linear inequality uses exact integers. This is a research proof. Independent mathematical review and formal verification remain open.

Three changes matter. Books at the first and second stages compete under the same numerical score. At the first stage the decision to rotate a book can account for the needs of its neighbors. At the second stage a single page with three usable spare pages on its red edge can release **both** crossing blue legs. Singles with few spare pages instead reduce the cost of buying red edges.

The old-edge decomposition and colored book covers build on Haxell and Wang. The root and helper distinction follows Hughes. All ingredients used for the stated bound are proved below. [Wang's paper](https://arxiv.org/abs/2609.13831) · [Hughes's paper and formalization](https://mathdiscoveries.org/results/tuza-triangle-cover)

## 1. Choosing the first books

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

## 2. A simultaneous rotation bound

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

## 3. The second packing and its two residual covers

Remove the edges of $A$ to obtain $G'$. Each triangle in $G'$ has two or three blue edges by Section 1. In a marked block only a three-edge star remains. Allow the deleted face of each marked book to vary, keeping the ordinary books and their designations fixed. Over **all** these face choices and packings of $G'$, first maximize the number $b$ of one-red members and then the total size $m$. Fix an attaining choice and denote its packing by $P'$, its one-red members by $B^*$, and their red edges by $N_R$. Thus $a+m\le n$. There remain $3N-a-2F$ blue edges in $G'$.

Delete the $3m-b$ blue edges used by $P'$. Every remaining triangle has its unique red edge in $N_R$, by the two lexicographic objectives. Denote this family by $S$ and its maximum packing by $Q$, of size $c$. Each member of $Q$ pairs with a different front of $B^*$ on its red edge, forming a double with two blue spokes per page. Write $e_i$ for its spine, $f_i$ for its opposite if present. Let $W$ be the blue legs of the $b-c$ remaining one-red singles. Every choice of a page from each of these doubles, together with the one-red singles, attains $b$. Including the all-blue singles of $P'$ also attains $m$.

A root has red opposite outside $N_R$. Count roots with multiplicity by $\rho$ and their distinct opposites by $r$. Its spine is private, meaning that its $Q$ page is the only member of $S$ on that spine. Otherwise a third page and a cross of the root avoid each other and the rest of $B^*$, replacing one front by two one-red pages. Write $\rho+h_0$ for the number of private $Q$ spines. After deleting the blue edges of $Q$ from $S$, let $Q_1$ be a maximum packing of size $d$ and let $h_1$ of its spines be private in this smaller family. Its spines belong to $Q$ by maximality, and $h_1\le d$.

A helper is a double whose opposite is a root spine. Write $u$ for the number of helpers. A helper is private. Otherwise take a third residual page on its spine and a cross in both it and the helped root. The three red edges are the helper spine, root spine and outside root opposite, all distinct. The third page is disjoint from its own cross; its spine endpoints are outside the root's four vertices, so it avoids the root cross. The two crosses use distinct blue book spokes. This replaces two one-red fronts by three.

Buy all $P'$ singles and the double spines for the moment. Let $v$ be the number of distinct present blue opposites not yet bought. Every double with such an opposite is private. If it has a third residual page, take that page and an all-blue cross using the opposite. If the opposite is outside all front blue edges, these replace its front at the same red count and increase $m$. Otherwise it is a spoke of another front double (a single would already have paid for it). Switch that front to its back. The two four-vertex sets meet precisely in the endpoints of the opposite, and the third page's spine endpoints are outside the other book. The third page and the cross avoid the switched back. This gives the same contradiction. Blue-opposite representatives and helpers are distinct private nonroots, so $v+u\le h_0$.

Let $E_0=3(a+m)-b$, the cost of buying $A$ and the blue edges of $P'$. For any one-red family, pair a maximum packing $D$ of size $P$ with a maximum packing of size $J$ after deleting its blue edges. All residual red edges belong to $D$. Suppose $H$ red spines of $D$ are private before deletion and $H'$ of the second packing's spines are private afterwards. Buying the full unpaired pages and the double spines leaves only possible cross triangles: an escaping triangle otherwise avoids a page per book and augments $D$. An escaping cross has outside red opposite, whose spine is private after deletion, by the third-page exchange just proved for a root. At most $H'$ opposite purchases are needed. Each of the $H$ initially private spines is on an unpaired page and can be dropped, since its unique triangle retains its blue legs. This costs $3P-2J+H'-H$. Alternatively buy the blue edges of $D$ and the full second packing except its $H'$ private reds. This covers the remaining family by maximality and costs $2P+3J-H'$.

Apply these constructions to $S$ and add $E_0$. The ordinary default book cover of $G'$ also works: buy all singles, the spines and all distinct unpaid opposites. A missed triangle can evade one default page in every double, contradicting the lexicographic optimum. The resulting inequalities are
$$
\begin{aligned}
 t&\le E_0+3c-2d+h_1-\rho-h_0,\qquad t\le E_0+2c+3d-h_1,\\
 t&\le3(a+m)-2c+r+v.                                            \tag{2}
\end{aligned}
$$

There is a second version of the first residual cover. Let $x$ count the edges of $N_R$ in the marked blocks. For each marked block hit by zero or one of these edges replace its three deleted-face purchases by a perfect matching of two edges. In the one-hit case use that edge and its opposite. This still covers all internal triangles. Any remaining missed triangle using an originally deleted face edge in such a block is external and has two blue edges, since it avoids the ordinary backs. These blue edges avoid all the blue edges of $P'$, which were bought. Its red edge is outside $N_R$. A new deleted face can avoid both its red edge and the one $N_R$ edge there, if any: two distinct nonopposite edges in a $K_4$ have an avoiding face, and the opposite case was purchased. No blue edge of $P'$ is in a marked block. Thus $P'$ survives the face switch and the missed triangle augments its one-red count, contrary to the **joint** choice. Triangles already in the original $G'$ remain covered by its blue purchases and residual cover. At most $x/2$ marked blocks have two or more hits. Hence
$$
             t\le E_0+3c-2d+h_1-\rho-h_0-F+x/2.                    \tag{3}
$$

There is also a comparison between the two book systems. Keep the $A$ pages as singles, keep the full $P',Q$ book system, include the $d$ third pages from $Q_1$, and mark one second-stage root per distinct outside red opposite. A root is private and consequently has no third page. All third pages avoid the other book supports except at their own spines, by the two successive blue-edge deletions and packing disjointness. The extra opposite edges used to mark the roots are distinct, outside $N_R$, outside all blue supports and still in $G'$. This gives $a+m$ disjoint books, $c$ nonsingles including $d$ triples and $r$ marks. Maximality of the first score gives
$$
       4(a+m)+c+(r+d)/2\le4N+a+(F+z)/2\le4n+a+(F+z)/2.                        \tag{4}
$$
This comparison continues to hold if $a+m<n$. Maximizing just the number of books at the first stage would not give (4).

## 4. Two cuts on the same vertex bits

Independently give each vertex a fair bit. Always buy noncrossing blue edges. An all-blue triangle has such an edge. A remaining one-red triangle is dangerous only when both blue legs cross and its red edge does not.

First buy all of $W$, then buy unpaid red edges of remaining dangerous triangles. An outside red purchase, meaning one outside $N_R$, must be the opposite of a root cross. Indeed a triangle avoiding $W$ and $N_R$ would otherwise evade a page of every one-red double and augment the one-red packing. A root cross is dangerous only when its two tips have the same bit and a spine endpoint has the other bit, probability $3/8$. Each edge of $N_R$ costs at most $1/2$. For a root without a helper the only one-red pages on its spine avoiding $W$ are its own two pages. A third such page and one root cross would augment the packing unless that page meets both pages of another double; since its red edge is the root spine, the latter double would be a helper. Hence at least $\rho-u$ root spines cost at most $3/8$ each. The total red allowance is at most $b/2+\rho/4+u/8$.

Both cut constructions below extend to $G$ identically. Buy the nonfree (ordinary) backs, plus every noncrossing edge of each marked block. Internal marked triangles are covered. An external triangle avoiding ordinary backs but missing from $G'$ has a marked edge and at least two blue edges. It therefore has a purchased noncrossing edge. Keep backs of triples intact. Delete a crossing new leg of a remaining ordinary back whenever every Section 1 witness on it has a noncrossing blue edge. For a triangle on a dropped leg and a marked edge, its third edge must be blue by the zero-blue exclusion. One of the latter two edges is noncrossing. Away from the marks a triangle with at least two blue edges on a dropped leg has a noncrossing blue edge. In a one-blue triangle whose blue edge crosses, precisely one of the two new edges crosses. If both new edges are in backs, the noncrossing one remains; if the blue edge is itself a back spine, it remains. The other possible failure is exactly a witness protected by the rule. These deletions are simultaneous. On a witness-free leg the saving probability is $1/2$; when both legs have witnesses, each has just one and saves with probability $1/4$, by pairwise independence of distinct edge cut indicators. Thus the mean ordinary-back cost is at most $5(a-F)/2+z/2$. The marked purchases cost $3F$ in expectation.

Define a spare on a single spine to be a one-red page in $G'$ on that spine avoiding **all** $W$. Call it usable if each default double has a page avoiding it. An unusable spare must be a cross on a double whose opposite is this single spine. If there are $h_j$ such doubles for single $j$, at most $2h_j$ spares are unusable. The $h_j$ doubles are nonrepresentatives and distinct from root helpers, so $\sum_jh_j\le c-r-v-u$. Call a single rich if it has at least three usable spares; write $J$ for their number and $P=b-c-J$ for the others.

A poor single has at most $2+2h_j$ spares in total. Conditional on a noncrossing spine, all $k$ distinct spare tips agree with its endpoints with probability $2^{-k}$. In the first cut its allocated saving over $1/2$ is thus at least $2^{-3-2h_j}\ge1/8-3h_j/32$ (equality for $h_j=0,1$). The total saving is at least $P/8-3(c-r-v-u)/32$. The allocated discount per spine may be capped at $1/8$ throughout.

For the second cut omit **all crossing $W$ legs of rich singles**, buy every noncrossing $N_R$ edge, and buy red edges of remaining dangerous triangles. Section 5 proves that an outside-red triangle encountering a deleted rich leg must also encounter a retained $W$ leg; in fact the assertion there is independent of the vertex bits. The only other outside-red purchases are the original root crosses. The red allowance is now at most $b/2+3\rho/8$. The crossing-leg saving is $J$ in expectation, since each rich single has two distinct blue legs.

In both estimates subtract $3x/8$ for double counting marked noncrossing edges. A spine counted in $x$ consumes no additional purchase. Its allocated allowance is at least $3/8$, including a poor single after its at-most-$1/8$ allocated discount, or an unhelped root after its $1/8$ discount. For a spine with no actual demand one subtracts from its allocated upper bound, not from its realized cost.

The base blue charge in $G'$ is $(3N-a-2F)/2+(b-c)$ including the crossing edges of $W$ before savings. Adding the ordinary backs and marked blocks described above, the two bounds for $4t$ are
$$
\begin{aligned}
4t&\le6N+8a+6b-4c+\rho+u/2-2F-3x/2+2z-P/2+3(c-r-v-u)/8,\\
4t&\le6N+8a+6b-4c+3\rho/2-2F-3x/2+2z-4J .
\end{aligned}
$$
Take eight copies of the first estimate and one of the second. Use $P+J=b-c$, $u\le h_0-v$ and $N\le n$. This gives
$$
            72t\le108n+144a+100b-58c+19\rho+2h_0-6r-8v-36F-27x+36z.         \tag{5}
$$

## 5. Why both crossing legs of a rich single can be removed

Consider a one-red triangle $Z$ whose red edge is outside $N_R$ and whose intersection with $W$ is nonempty and lies entirely on rich singles. We show that its existence would enlarge the maximum one-red packing. Every spare avoids all one-red singles except its own spine. A usable spare avoids both pages of a double whose opposite is its own spine: meeting even one blue spoke of such a double would make its tip a spine endpoint of that double and make the spare one of its two crosses.

**One $W$ edge.** Write the affected single as $uvy$ with red spine $uv$, and suppose $Z$ uses $uy$. The other blue edge $e$ of $Z$ is the only edge of $Z$ that can hit a double support. If it hits a double, prescribe its other page to avoid $e$. A spare on $uv$ must avoid $Z$ and that prescribed page. At most two spare tips are thereby forbidden. If $e$ is not incident to $u$ or $v$, it cannot be in a spare, and the prescribed page has just two blue edges, each forbidding at most one tip. Otherwise $e=uz$ (the new vertex of $Z$ is outside $uvy$). Direct conflict forbids $z$. A double hit by $uz$ contains $u$. If it also contains $v$, the red pair $uv$ must be its opposite (it is a single spine, distinct from every double spine). Then all usable spares miss the double entirely. Otherwise $v$ is outside it. If $u$ is a spine endpoint of that double, the other page has just one blue edge at $u$; if $u$ is its tip on the hit page, it has none. This excludes at most one more tip. Choose one of three usable spares, and in every unprescribed double take a page avoiding it. The spare and $Z$ now replace one single by two.

**Two $W$ edges.** They are on different singles, since the two blue edges of one single determine its triangle and its red edge is in $N_R$. Choose three usable spare tips on each of the two spines. We need one spare from each list which are edge-disjoint and do not jointly prevent a default page choice at any double. Then replacing the two singles by the two spares and $Z$ increases the packing. The spares already avoid both blue edges of $Z$, and $Z$ misses all doubles.

Here are full details of the finite lemma used for this choice. They are also an algorithm for independently reproducing the local proof. Call the five initial vertices $0,1,2,3,4$. Give $Z=012$ red edge $01$; the two front singles are $023,124$. Their additional vertices cannot coincide since the singles would share an edge. Designate either of the two edges other than $02$, respectively $12$, as each single's red spine. Denote these red pairs by $e,f$. Prescribe each other front edge as blue and let $W_0$ be their union.

1. For the three tips on $e$, choose any subset of at most three available initial vertices outside $e$; fill the remaining places with consecutive new labels. For the three tips on $f$, repeat using all labels introduced so far. Relabeling unused vertices proves completeness. Prescribe both legs of every spare as blue. Reject a spare hitting $W_0$, any red/blue inconsistency, or any triangle of the prescribed graph containing two or more red edges. All such rejections are necessary for $G'$. This gives 43 labeled patterns after the indicated relabeling.
2. Form the at most nine cells $(P,Q)$ of pairs of spares. Ignore pairs sharing an edge. To prevent the desired augmentation, **every other cell** must have a blocking double. One blue edge from each of its two spares must lie on different pages of that double. A spare cannot on its own block a default double, by usability. A double with opposite $e$ or $f$ cannot block a pair because the corresponding usable spare misses its entire support.
3. Enumerate potential blocking doubles as follows. Orient a chosen blue edge of $P$ as $(u,x)$ and one of $Q$ as $(v,y)$, with the first entry a spine endpoint and the second a tip. Require $x\ne y$. If $u\ne v$, the four labels must be distinct and the blocker is the book with spine $uv$ and tips $x,y$. If $u=v$, choose the other spine endpoint from every existing label outside $u,x,y$, or use one fresh private label for this candidate. An unlisted fourth vertex can always be separated into distinct private labels for distinct candidate books; this only relaxes conflicts. The exception of a single actual book used for several cells is covered by listing the book once and computing **all** its cells.
4. Discard a candidate whose five-edge support hits either front single, whose tip pair is $e$ or $f$, or whose spine or spokes conflict with the already prescribed edge colors. Record its support and every cell for which the two blue sides hit its two different pages. Further interactions between different candidates' edge colors can be ignored: proving impossibility in this larger class suffices.
5. The remaining test is a finite recursion on the set $M$ of uncovered cells and set $D$ of occupied edges. Its base value for empty $M$ is true. Otherwise take a cell with the fewest candidate supports disjoint from $D$. For each such candidate $B$ recurse on $(M\setminus\mathrm{cells}(B),D\cup\mathrm{support}(B))$. Return true if any branch returns true. If there are no candidates for the selected cell, return false. Each step removes at least one cell. Induction on $|M|$ proves that the return value is exactly existence of a support-disjoint covering set of blockers.

The exact output below uses the deliberately relaxed blockers of step 4. A true entry for a smaller list means only that this local obstruction test allows it.

| Spare tips on the two spines | Patterns | Patterns admitting blockers for every cell |
|---|---:|---:|
| 2, 2 | 21 | 19 |
| 2, 3 | 22 | 2 |
| 3, 3 | 43 | **0** |

For extra detail, among the 43 final patterns the numbers of cells that have to be blocked are 6, 7, 8 and 9 with frequencies 1, 3, 3 and 36. A second verifier solves the corresponding binary feasibility problem with one variable per candidate, load at most one per support edge, and coverage at least one per cell. It independently returns infeasible in all 43 cases. The depth-bounded recursion uses only finite sets and integer bit operations and is the proof checker. Its full implementation is in [r2_obstructions.py](/Users/user/Developer/math/122-tuza-universal/r2_obstructions.py). This completes the proof of (5).

The simpler private-witness rule proposed for $W$ fails on five vertices. Use a center joined in blue to $0,1,2,3$ and red edges $01,02,23$. Use the triangles on $01,23$ as singles. The third triangle hits a blue leg of each, so neither of those legs has a witness that hits it alone. Coloring the center opposite all four leaves and dropping both legs misses the triangle on $02$, even when the two single spines are bought.

## 6. Exact addition and the limit of these inequalities

Use variable order
$$
             (n,t,a,m,b,c,d,\rho,h_0,h_1,r,v,F,p,g,x,z).
$$
Move right sides to the left; every row is at most zero. Use these twelve rows in order:

| Row | Left side |
|---:|---|
| 1 | $t-3n+a+p+g$ |
| 2 | $a-F-5p-3g+4z$ |
| 3 | $72t-108n-144a-100b+58c-19\rho-2h_0+6r+8v+36F+27x-36z$ |
| 4 | $t-E_0-3c+2d-h_1+\rho+h_0$ |
| 5 | $t-E_0-2c-3d+h_1$ |
| 6 | twice row 4, plus $2F-x$ |
| 7 | $t-3(a+m)+2c-r-v$ |
| 8 | $r-\rho$ |
| 9 | $v-h_0$ |
| 10 | $a+m-n$ |
| 11 | $h_1-d$ |
| 12 | $-8n+6a+8m+2c+r+d-F-z$ |

Multiply by the nonnegative integers
$$
       (550,110,3,0,138,81,180,105,156,528,24,114).
$$
The sum is
$$
                  1246t+57r+46F+220g+218z\le3414n .
$$
Division by two after dropping the four nonnegative terms proves the theorem. No division by the packing number was used, so the triangle-free case is included.

All twelve rows are tight at
$$
        (3115,8535,675,2440,2214,648,54,0,486,54,0,486,0,135,0,0,0).
$$
This is a numerical witness for the relaxation. There is no graph construction here realizing that vector. In the first rotation argument its $540$ arcs can all enter $135$ defects with four incoming spokes. At twice this scale the cut budgets can tie with 321 rich singles, 2,487 unhelped poor singles with two spares, and 324 poor singles with one helping double and four spares. There are no roots or marked top blocks. The second stage has many blue-opposite books. Adding the conjectural residual inequality $t\le E_0+2c$ gives $5667/2069\approx2.73900$, still above $2.72$.

## 7. Other mechanisms and checks

**Conflicts in Round 1's candidate set.** The factor 9 can be replaced by 8 without assuming that candidates are evenly distributed among the three kinds of singles. Here are the details for using this observation with the old candidate construction. Give each candidate a single label (capacity at most 1, 2 or 3 for the respective kinds) and up to two block labels (capacity 4 each). Candidates conflict when any label is shared. The maximum conflict degree is 8. Also, if candidate $i$ has a single of capacity $s_i$ and touches $k_i$ blocks, selecting strict local minima of independent random priorities gives an independent set of expected size at least $\sum_i 1/(s_i+3k_i)$. Using the actual degree gives the sharper $\sum_i 1/(1+\deg i)$.

There is no clique of eight. Enlarge short block lists by private dummy labels to length two. If all the two-sets in a clique pairwise meet, they have a common label or are edges of one triangle of labels (allowing repetitions). Capacity gives at most four or six candidates. Otherwise two disjoint two-sets $A,B$ must have the same single label. Every candidate of a different single label joins one endpoint of $A$ to one of $B$. Two opposite types of these four possible cross pairs, if both present, must together fit in one single of capacity three. If just two candidates have the original single label, six cross pairs would require a 3-regular bipartite multigraph on the four endpoints. Its multiplicities are $j,3-j,3-j,j$; some opposite pair totals at least four. If three candidates have the original label, the third set must meet the other five cross pairs. Any vertex outside $A\cup B$ would force all five through one endpoint. A repeat of $A$ or $B$ leaves capacity four on that side. For the remaining case call the third set $00$; then $11$ is forbidden. If $i,j,k$ are the counts of $00,01,10$, the capacities give $i+j,i+k\le2$, so even their total is at most four. These cases exhaust eight candidates.

Take a maximum independent set $Y$. The neighbors adjacent only to a given member of $Y$ form a clique together with that member, since otherwise two could replace it. There are at most six such private neighbors. Every other outsider has at least two neighbors in $Y$. Counting incidences yields $|X|\le(1+(8+6)/2)|Y|=8|Y|$. At the winning ray the old candidate lower bound is nonpositive, so this improvement does not lower the final constant. An internal blue opposite can lie on the page of another book; reserving its entire $K_4$ unconditionally would then produce overlapping supports. The weighted comparison (4) uses only blocks actually disjoint in the constructed system.

**Biased vertex cuts.** For independent bits of bias $q$, put $s=q(1-q)\le1/4$. The noncrossing probability is $1-2s$ and the two-tip red charge is $2s-2s^2$. The top-leg saving per ordinary two-page book is at least $2s$ since the relevant witness and leg edges share an endpoint. On the displayed tight vector the sparse cut budget is $B(s)-(2487/2)(1-4s+2s^2)-162(1-6s+9s^2-2s^3)$ and the leg-removal budget is $B(s)-642s$, where $B(s)=(3-2s)675+(3\cdot3115-675)(1-2s)+4s(2214-648)+2214(1-2s)$. The two discount polynomials are $q^4+(1-q)^4$ and $q^6+(1-q)^6$. Both budgets decrease throughout $[0,1/4]$ and equal 8535 at the fair cut. This rules out a gain from merely varying the independent bias in these estimates. Graph-dependent color correlations remain open.

**Sensitivity.** The original thirteen Round 1 rows give $16105/5831$, or $787/285$ after adding a hypothetical factor two on their residual. In the final twelve-row system, reinstating the old top rotation estimate and retaining the elementary constraint that every triple is a defect gives $4773/1735$. Removing the flexible marked-block residual cover gives $399/145$, above $11/4$. The integer primal and dual checks certify each reported optimum; a sampled graph ratio is not used as a universal bound.

**Reproduction.** Run the following in this directory with Python, NumPy and SciPy installed. The combinatorial obstruction recursion itself does not use NumPy or SciPy. Round 1's files are imported for basic geometric enumeration and were left intact.

~~~sh
python3 -B r2_certificates.py
python3 -B r2_stress.py
python3 -B r2_gadgets.py
python3 -B r2_signed.py
~~~

The structural checker exhausts every uncolored graph through six vertices by vertex-permutation orbits. It enumerates the maximum-score book systems, ordinary page orientations, choices of deleted marked faces, all jointly optimal $P'$ and all maximum $Q,Q_1$ for those choices. Equivalent choices of a marked front are represented by one face distinct from its back; they have identical external colors and support. Every complementary pair of vertex cuts is represented once. The checker constructs both cut covers and the flexible residual cover as actual edge sets. It also checks every subset of representative rotations with both spoke-pair choices on the visited systems.

| Check | Output |
|---|---|
| Orders 1 through 6, labeled inputs represented | $1,2,8,64,1024,32768$ |
| Uncolored graph orbits | 208 |
| Jointly selected book systems and flexible residual covers checked | 1,415 each, with 452 top-triple occurrences |
| Candidate subfamilies checked by exact independent-set search | 1,415 instances, 761 candidate triangles |
| Pairs of actual cut covers checked | 41,821 |
| Actual rotation covers checked | 1,591 |
| Rich-single occurrences in that run | 64 |
| Additional random graphs, orders 7 through 10, fixed seed 261204 | 140 systems, 6,930 cut pairs |
| Separate 8-vertex root example | 6 systems, 4 root occurrences, 768 cut pairs |
| Abstract rotation dependency systems, seed 76381 | 1,200, minimum integer slack zero |
| Signed-graph census through six vertices | 1,955,943 admissible labeled inputs at order six alone; 19,308 book choices tested across all orders |
| Additional helped-rich-single gadget | 64 book choices, 8 helped-rich occurrences |
| Two-single local lemma | 43 of 43 infeasible by both exact recursion and a separate binary feasibility encoding |

Twelve additional receiver examples vary indegree over 2, 3, 4 and the receiver's opposite over absent, in a single, a purchased spine, or shared with a representative. Each graph has a packing of the stated book size and verifies its actual rotation covers. At indegree four, savings can be zero in this rotation operation. A root-helper example changes its maximum one-red packing from 2 to 3 when a third helper page is inserted. A blue-opposite overlap example saves one edge out of four by rotation, and a third page increases the total packing from 2 to 3 while leaving its one-red maximum equal to 2. These checks complement the small uncolored census, where roots did not occur. No claim of reaching $2.72$, $2.70$, or the conjectured factor two follows from this report.
