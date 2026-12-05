# A universal triangle-cover bound below 2.71

For every finite simple graph, let $n=\nu(G)$ be the largest number of edge-disjoint triangles and $t=\tau(G)$ the fewest edges meeting all triangles. Then
$$
\boxed{10\,729\,884\,608\,867\,t\ \le\ 29\,064\,182\,371\,059\,n.}
$$
The ratio is approximately **2.708713414033**, down from 2.723209402549 in Round 3. The proof uses an exact finite local lemma and an integer linear certificate. No rounding enters either proof.

The principal gain comes from singles with exactly two alternative pages. If choices on two such singles really obstruct an augmentation, their two lists of alternative tips must coincide. This lets us delete crossing legs on some singles and pay for a shared blue edge on others. In a separate cover, random matchings in two different books can pay for *both* alternatives of a single. Intact blue $K_4$'s also reduce the ordinary default cover: an extra opposite exposed when a marked face is replaced has to come from a private book.

## 1. Inputs from the preceding proofs

Here are the hypotheses, formulas and proof dependencies for the inherited rows. The complete exchange proofs in the indicated sections of Rounds 2 and 3 are used as lemmas. All changes of hypotheses and all additional rows are proved below.

A book is a single triangle, two or three pages on a common spine, or a full six-edge $K_4$ (a *mark*). Supports of different books in a system are edge-disjoint. In a two-page book the tips are the vertices off the common spine, their edge is the *opposite*, and the four other edges are the spokes.

Use the first optimum $S=4N+a+(F+z)/2$ with the Round 2 tie rules. Here $N,a,F,z$ count books, nonsingles, marks and ordinary triples. One page per book proves $N\le n$. Round 2 gives $t\le3N-a-p-g$ and $a-F-5p-3g+4z\le0$, including the correction for inconsistent odd cycles. Taking five copies of the former bound and one of the latter, and dropping $2g\ge0$, gives $\texttt{A.rotation}$. [Round 2, §§1–2](REPORT_R2.md)

Use the second optimum $4M+o+2L$, maximizing $M$, then the number $L$ of marks. There are $o$ ordinary doubles. Among choices with the same primary score and $M$, let $H$ be the least possible number of marks. In such a choice the number of ordinary doubles is $o+2L-2H$. Evaluating its first score gives
$$
8M+2o+4L-H\le 2S.
$$
Also $M\le n$ and $t\le3M-2o-L$. For the latter cover buy the singles, ordinary spines, and a matching in each mark. Every unpaid ordinary opposite must lie in a mark, by upgrading its source and, if necessary, demoting its receiver. Adjacent demands in one mark allow that mark to keep the opposite face and two sources to become marks, improving the marked tie. The demands therefore fit in a matching. A missed external triangle could be added by keeping avoiding pages, at a loss of at most three points for a gain of four. These are $\texttt{E.comparison}$, $\texttt{B.N}$ and $\texttt{B.top}$. [Round 3, §1](REPORT_R3.md)

The certificate uses **two signed graphs**, B and C. Their local variables are separate. The prefix contains B's $o$ ordinary backs or C's $a$ ordinary and marked backs. Write $P=o$ or $P=a$ for its size. Remove the edges of these triangles. The surviving ordinary front edges, top singles and all surviving marked edges are blue. All other edges are red. B keeps its marks intact. Every triangle has at most one red edge. In C an external triangle touching a mark and avoiding the ordinary backs has two original blue edges and touches exactly one mark, even before deleting the marked faces. In B an external triangle avoiding the ordinary backs has an original blue edge, one belonging to a single or ordinary front. These properties use the original top optimality, independently of any later tie choice. [Round 3, §2](REPORT_R3.md)

Choose a packing $P'$ maximizing its one-red count $b$, then its size $m$. In C maximize jointly over the choice of deleted faces. **In B break remaining ties by maximizing the number of internal marked faces in $P'$.** Let $N_R$ be the set of its red edges. Delete its blue edges. Every remaining triangle has its red edge in $N_R$. Let $Q$ be a maximum packing of this family $S_0$, of size $c$. Each $Q$ page pairs with a different front of $P'$ on its red spine. Delete also the blue edges of $Q$, take a maximum packing $Q_1$ of size $d$, and let $h_1$ of its spines have just one page in this last family.

A *root* has red opposite outside $N_R$. There are $\rho$ roots and $r$ distinct such opposites. Buy the full unpaired $P'$ singles and all $c$ spines. There are $v$ distinct additional blue opposites to buy. A private book has just its own $Q$ page on its red spine in $S_0$. There are $\rho+h_0$ private books. A *root helper* has opposite equal to a root spine. Let $u$ count these helpers. Roots are private, every book with a chargeable blue opposite is private, and root helpers are private nonroots distinct from the chosen blue representatives. In each privacy exchange a third residual page frees a cross on the opposite. For a blue opposite on another double's front, switch that other double to its back. One obtains a larger one-red count or a larger total size at fixed one-red count. The helper uses the crosses of both its own book and its root. In particular
$$
 P+m\le n,\qquad r\le\rho,\qquad v+u\le h_0,\qquad h_1\le d.
$$
The default cover costs $D_0=3(P+m)-2c+r+v$. Its proof selects an avoiding page per double if an external triangle misses the purchases. The two residual allowances are
$$
 R_1=3c-2d+h_1-\rho-h_0,\qquad R_2=2c+3d-h_1,\qquad E_0=3(P+m)-b .
$$
Pair $Q,Q_1$ on their reds. In the first residual cover buy unpaired pages and paired spines, charge outside opposites to later private spines, and drop initially private unpaired reds. In the second buy all $Q$ blues and all $Q_1$ edges except its private reds. This proves $t\le E_0+R_i$. [Round 2, §3](REPORT_R2.md) and [Round 3, §2](REPORT_R3.md)

For C let $k_i$ count marks on which $P'$ uses $i$ surviving spokes. Only all-blue singles can use these spokes, at most one per single. Hence $F=\sum k_i, y=k_1+2k_2+3k_3\le m-b$. The other inherited C rows are
$$
\begin{split}
t&\le E_0+R_i-F+5(n-a-m),\\
t&\le E_0+R_2-k_0-2k_1-2k_2-2k_3+2\Delta,\\
\Delta&=2S-[8(a+m)+2c+r+d+3k_0+2k_1].
\end{split}
$$
For the first inequality select disjoint pairs of external witnesses on different face edges, at most one pair per heavy block. Each pair can replace its packed deleted face, so at most $n-a-m$ pairs survive. Each costs at most five over a two-purchase allowance. At an unchosen heavy block an empty witness class or the common outside tip of intersecting witnesses gives a two-purchase cover. For the second, $R_2$ pays all blue contacts of $P',Q,Q_1$. Choose disjoint remaining witnesses at distinct heavy blocks. Each promotes a prefix single in the displayed first-score competitor, so their number is at most $\Delta/2$. The extra cover costs at most four per selected witness. These are exactly the packing-slack and score-repair lemmas, including their light-block face switches, of [Round 3, §5](REPORT_R3.md).

## 2. The finite two-spare lemma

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

## 3. Which crossing legs to omit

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

## 4. Paying one blue edge for several spines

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

## 5. Dropping single reds from the rotated default cover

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

## 6. Matching lifts in the default covers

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

## 7. A universal count for the first-stage receivers

The original star observation also gives an unconditional structural inequality. It is separate from the numerical certificate. Use the Round 2 representative choices, let $I=a-F-p$, and orient each ordinary nonrepresentative two-page receiver so that its back contains as many incoming representative spokes as possible. Interchanging its pages leaves its spine, opposite, purchases and arc graph unchanged. Let $C_1$ count these receivers with **exactly one** back leg made clean by its sibling carrying an incoming opposite. Let $S_*$ count representative children supported on a paired page of these receivers, counting children once. The receiver of a child is unique. Then
$$
                S_*+2C_1+3g\ \ge\ I-2(p-z).                    \tag{13}
$$

In the Round 2 rotation sum an ordinary nonrepresentative contributes $\ell+2{\bf1}_{\rm bad}\le4$, where $\ell$ counts its free incoming spokes. With no incoming spokes its contribution is at most two. If there are incoming spokes and just one on its chosen back, charge two extra units to $C_1$. If its chosen back has two, the two distinct children there pay those two units in $S_*$. Thus its local allowance of four can be replaced by two plus these charges. Triples contribute zero. The representative inequalities and the cancellation of requests are unchanged. On an inconsistent odd cycle the exceptional representative can still lose one unit: at a correctly rotated representative reached directly the strict winning-pair inequality supplies the unit, or the preceding nonrepresentative that switched its request to good has at most three free arrivals. That receiver has an incoming arc, hence still has allowance at least four under the new charge. This supplies the unit in the second case as well. This proves (13) for the rotation saving constructed in Round 2, including both branches of the odd-cycle argument.

The Section 7 back releases of Round 3 are compatible with ordinary witness-rule deletions on the other backs. For a missed triangle using a specially released edge and a single, both these contacts must cross, so the third edge is noncrossing. Every noncrossing designated edge remains bought. The single-promotion and sibling-mark exchanges of Round 3 therefore have exactly the same contacts, including the possible reserve spoke. For a missed triangle avoiding singles, a forced spine can still only be a specially released representative spine, since the ordinary witness rule releases legs only. The same forced-child construction applies. A triangle using no specially released edge is covered by the original witness rule. This proves simultaneity. A supported child therefore earns its full additional unit against the ordinary $5/2$ back allowance. For a receiver counted in $C_1$, the certified leg can already be the leg supplying the original $1/2$ deletion. Formula (13) alone does not turn its raw clean-leg count into an *extra* discount of that size. The certificate uses the two-spare cuts instead.

## 8. Exact certificate and reproduction

The complete integer rows and their 46 positive integer multipliers are in [r4_certificates.py](r4_certificates.py). The names $\mathtt{classes}$, $\mathtt{helpers}$, and $\mathtt{absent}$ respectively denote the four-class count, $u+v\le h_0$, and (5). Every other new row is a positive integer scaling of (1)–(3) or (7)–(12), with the indicated construction and price choice. The $\mathtt{both}$ rows use (8). All variables are nonnegative. The weighted sum has coefficient $-8370484522864992$ on $n$, coefficient $3090206767353696$ on $t$, and nonnegative coefficients on every other variable. The checker prints every nonzero coefficient. Dropping the surplus gives the theorem, including $n=0$.

One primitive integer primal ray is given below. The checker evaluates **every retained row at equality**, takes the dot products with the integer dual, and equates the two objectives with standard-library rational arithmetic. The ray certifies the optimum of the stated relaxation. Its coordinates are not asserted to come from a graph.

| Variable order | Integer coordinates |
|---|---|
| n, t, N, a, F, z | 10729884608867, 29064182371059, 10729884608867, 2742451303897, 827350545672, 0 |
| M, o, L, H, y, k0, k1, k2, k3 | 10729884608867, 863352598737, 1398766258068, 1009517076280, 1103737842048, 275481624648, 0, 551868921024, 0 |
| Bm, Bb, Bc, Bd, Brho, Bh0, Bh1, Br, Bv | 9866532010130, 7847497857570, 1978784073750, 382229127264, 832096691958, 0, 382229127264, 832096691958, 0 |
| BX, BA, BT, BJ, BZ, Bu, Bmissing | 1338377591700, 1711972024824, 2818364167296, 0, 0, 0, 0 |
| Bhx, Bha, Bht, Bjx, Bja, Bjt, Bsx, Bsa, Bst | 0, 0, 589461786624, 0, 0, 442096339968, 334594397925, 213996503103, 307395111384 |
| Cm, Cb, Cc, Cd, Crho, Ch0, Ch1, Cr, Cv | 7987433304970, 6883695462922, 2014185999342, 278601277184, 902900543142, 275481624648, 278601277184, 902900543142, 0 |
| CX, CA, CT, CJ, CZ, Cu, Cmissing | 590237717028, 1547919540952, 2731352205600, 0, 1080044499600, 0, 540022249800 |
| Chx, Cha, Cht, Cjx, Cja, Cjt, Csx, Csa, Cst | 0, 0, 571263206400, 0, 0, 428447404800, 147559429257, 193489942619, 297904836150 |

Run the following five commands from this directory. The certificate and local obstruction proof use exact integer or rational arithmetic. The tests reuse the Round 1–3 enumeration utilities.

~~~sh
python3 -B r4_obstructions.py
python3 -B r4_gadgets.py
python3 -B r4_stress.py
python3 -B r4_systems.py
python3 -B r4_certificates.py
~~~

| Check | Result |
|---|---|
| Local obstruction proof | 92 initial shapes across five list sizes, 7,146 exact blocker-search states including conditional tests |
| Signed graphs through six vertices | 1,955,943 admissible labeled inputs at order six; 10,507 packing/book systems across orders 1–6, 323,663 cut tests, 18,673 rotated covers |
| Captures in the signed census | 780 uncaptured, 404 singly captured and 24 doubly captured two-spare occurrences |
| Shared-tip gadgets | 11,392 cuts on five systems, including 14 singly captured and two doubly captured singles |
| First-stage functional count and joint back deletion | 341 systems, 457 rotation covers and 11,773 cuts, including four supported children and two one-clean receivers |
| Additional obstruction and lifting gadgets | 64 cuts and four rotated covers on a genuine conflicting pair; a private exposed mark opposite requires a purchase; adding a third page increases the packing size |
| Full uncolored inputs through six vertices | 208 isomorphism classes representing all 33,867 labeled graphs across orders 1–6; 1,401 B systems, 1,415 C systems, 71,829 row evaluations |
| Additional seeded graphs of orders 7–10 | 120 graphs, 240 systems, 6,120 row evaluations |

The original rounds remain the source of the inherited lemmas. The new ratio reaches the 2.71 target. The exact ray gives the remaining gap to 2.70. Independent referee review of Round 4 is still open.
