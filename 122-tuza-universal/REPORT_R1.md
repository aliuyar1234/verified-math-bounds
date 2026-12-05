# A universal bound of 16105/5831 for packing and covering triangles

For every finite simple graph $G$,
$$
                       5831\,\tau(G)\le16105\,\nu(G).
$$
Here $\nu$ is the maximum size of a set of edge-disjoint triangles, and $\tau$ is the minimum number of edges meeting every triangle. The constant is $2.7619619276\ldots$. It improves $81/29$ by exactly $5266/169099=0.03114152\ldots$. The first requested milestone, $11/4$, is still $279/23324\approx0.01196$ lower. This is a research proof with exact computational checks. Independent review is outstanding.

The cut saves edges by deciding which ones to restore *after* the vertex coloring is known. When two four-vertex books overlap, their covers can also share an edge. A further improvement uses the freedom to choose two faces inside a complete four-vertex block. This lets some original triangles become new pages.

The starting decomposition, book argument, and elementary colored covers are due to Haxell and Wang. The distinction between outside red opposites and the other private spines, and the idea of coupling the costs of a spine and its opposite, come from Hughes. All bounds used below are derived here. [Wang](https://arxiv.org/abs/2609.13831) · [Hughes, sixth edition](https://mathdiscoveries.org/results/tuza-triangle-cover)

## 1. Packings and books

All intersections of triangles in this proof mean shared **edges**. Write $E(P)$ for the union of the edges of a packing $P$.

A book consists of up to three distinct triangles, called pages, sharing an edge called the spine. A single page has no distinguished spine. The two pages $uvx,uvy$ have opposite pair $xy$, called their opposite edge when present. Its four-vertex set has six possible edges, of which five belong to the book.

Suppose books have pairwise disjoint edge supports. Buy all three edges of each single, the spine of each double or triple, and each present opposite edge of a double. Any triangle missed by these purchases has a page disjoint from it in every book. Indeed, a triangle avoiding a spine can meet a page only on an edge from a spine endpoint to its tip. To meet two different pages it must join their two tips to the same spine endpoint, and therefore uses their opposite edge. Such a triangle cannot meet a third page. Singles were bought in full. Consequently, if every choice of pages is a maximal packing in a family, these purchases cover the family. For $j=1,2,3$ the respective costs are at most $4-j$.

We also need the following version for a packing short of maximum by $s$. If the books number $n-s$ and $n=\nu(G)$, the same purchases can be extended to a cover at additional cost at most $9s$. While a missed triangle $U$ exists, buy its three edges. For each previously unfixed book whose support $U$ touches, fix a page disjoint from $U$ and buy its edges. There are at most three such books. Each already has its spine bought, or was a single bought in full. The added cost per iteration is at most $3+3\cdot2=9$. The chosen triangles are pairwise disjoint. A later one avoids all fixed pages. A book newly fixed was untouched by all earlier chosen triangles. Thus all chosen triangles can be packed simultaneously with one page per book, completing any unfixed choices arbitrarily. There are at most $s$ iterations.

Two books with disjoint supports, each containing at least two pages, have the following property for any choice of two of their pages. Their four-vertex sets share at most two vertices. If they shared three, each five-edge support would contain at least two of the three pairs on those vertices. They would share an edge.


### Sharing edges between four-vertex books

The following counting argument is used at two stages. Start with singles and doubles having disjoint supports. Ignore any third pages for this paragraph. Buy the full singles and all double spines, and then each **distinct** present opposite which has not yet been bought. Call these latter edges chargeable. Choose one representative book for each chargeable edge. Write $q$ for the number of doubles minus the number of representatives. This is the number of nonrepresentative books. A representative's four vertices span a complete $K_4$.

Draw an arc from a representative $i$ to $j$ if $f_i$ lies in the five-edge support of $j$. It must be one of the four nonspine edges of a different double. Each vertex has at most one outgoing arc. At most four arcs enter a vertex because the representative opposites are distinct. Write $I$ for the number of arcs. Assign the vertices three colors so that adjacent vertices differ, and also so that two children pointing to opposite spokes of the same parent differ. Such a coloring exists. Each weak component of a finite directed graph of outdegree at most one consists of trees directed towards a sink or towards a directed cycle. Color the sink, or properly color the cycle with three colors. At each parent color its remaining children with the two colors different from its own. The extra requirements among siblings form a matching because the spokes are distinct and each has a unique opposite. At most one child was previously colored, namely the predecessor on a cycle. The assignment extends over all levels.

For a representative $j$, let $w_j$ be the larger number of incoming chargeable edges on either of the two opposite pairs of its spokes. Thus $2w_j$ is at least its indegree. A fixed color class of representatives can replace their spine-and-opposite purchases by the spoke pair attaining $w_j$. Each of its $w_j$ incoming edges stays bought by the representative that supplied it, which has a different color. Some spine or opposite scheduled for removal may also be needed as the opposite of a nonrepresentative. Keep it in that event. Summed over the three choices of color, this extra cost is at most $q$: each nonrepresentative has at most one opposite and can refer to at most one representative's spine or chargeable opposite. All representatives' spines and chargeable opposites are distinct from each other. At most $4q$ arcs enter nonrepresentatives. Therefore, whenever these replacements yield covers, the best of them and the default purchases gives an integer saving $g\ge0$ over the default, with
$$
                        6g\ge I-6q.                                   \tag{R}
$$
Indeed, the sum of the three savings is at least $(I-4q)/2-q$.

Here is why the replacements yield covers when every default choice of one page per book has **maximum size among all triangle packings**. Every triangle inside any book's four vertices is covered by the purchases on that book. Consider an external triangle $Z$ missed by the purchases. It avoids all singles. Call a changed book forced if its original spine is in $Z$. In each forced book choose a cross face. The only edge of $Z$ in that $K_4$ is its spine, so the cross avoids $Z$. If its opposite is in a successor book, that successor can choose a default page avoiding it. Moreover $Z$ shares no edge with the successor: the two endpoints of the forced spine are outside the successor's four vertices, which already share the two tips of the forced book.

No successor is forced, by the coloring, and two forced books cannot require a switch at the same successor. If their incoming spokes there are opposite, the coloring separates them. Otherwise the spokes share a vertex $v$. The two forced spines are edges of $Z$, so they share a vertex $w$, outside the successor's four vertices. Then $vw$ is a spoke of both child books, contradicting disjoint supports. In every remaining book choose a default page avoiding $Z$. This is possible since its spine is outside $Z$ and $Z$ is external. All chosen pages are edge-disjoint: a forced cross uses its own spokes and one chargeable opposite, whose only possible conflict with another support was handled at its successor. We could add $Z$ to this maximum-size page selection, a contradiction. At the second stage we will give the separate argument needed for lexicographic maximality.

## 2. Decomposition

1. Given a maximum packing $P$ of size $n$, temporarily call its edges old. A triangle's original type is its number of old edges. Every triangle has at least one. Choose a maximum packing $A$ of original type-1 triangles. Among all maximum $P$, choose one for which $a=|A|$ is largest.
2. Each member of $A$ meets a member of $P$ in its unique old edge. These partners are distinct, since two disjoint replacements for one member would enlarge $P$. Pairing the partners gives $a$ doubles and $n-a$ singles with disjoint supports. Every page selection has size $n$. Apply (R) to these books. Write $p_A$ for the number of nonrepresentatives, $\ell_A$ for the number of distinct chargeable opposites outside all default supports, and $g_A$ for the saving. Every such outside opposite is originally new, since all originally old edges belong to the supports. The number of arcs is $a-p_A-\ell_A$. Hence, with $t=\tau(G)$,
   $$
              t\le3n-a-p_A-g_A,\qquad
              6g_A\ge a-\ell_A-7p_A.                                  \tag{1a,b}
   $$
3. Reserve the complete $K_4$ on each of these $\ell_A$ free representatives. Their six-edge sets are disjoint from one another and from the other default supports: the additional opposite in each was free and these opposites are distinct. Call all originally old edges *outside* these complete blocks **blue**, and all other edges **red**. Effective type means number of blue edges.
4. Any triangle external to the free blocks has at least one blue edge. If it avoids the $A$-pages of the nonfree books it has at least two. To see both statements, the triangle meets any free block in at most one edge. In every free block take two distinct faces avoiding that edge, assigning one to a replacement for $P$ and the other to a replacement for $A$. Elsewhere keep the original choices. The modified $P$ still has size $n$, and the modified $A$ consists of $a$ disjoint triangles with one edge in the modified $P$. The number of edges of the external triangle in the modified $P$ is precisely its blue count. Zero contradicts maximality of $P$. If the triangle avoids the nonfree $A$-pages and its blue count is one, it could be added to the modified $A$, contradicting the choice maximizing $a$ over all maximum $P$.
5. Put $G'=G-E(A)$. No face remains inside a free block, and all triangles in $G'$ have effective type 2 or 3. There are $3n-a-2\ell_A$ remaining blue edges. Take a packing $P'$ that first maximizes its number $b$ of one-red members, then its total size $m$. Let $B^*$ be those $b$ members and $N$ their red edges. The family $B^*$ is a maximum one-red packing. Put
   $$
                   s=n-a-m\ge0,\qquad L=3(a+m)-b .
   $$
   The first inequality follows by adjoining $A$ to $P'$.
6. Remove all $3m-b$ blue edges of $P'$ from $G'$. The resulting triangle family $S$ has exactly one red edge per triangle, and that edge belongs to $N$. Otherwise one could increase $m$ at fixed $b$, or increase $b$. Let $Q$ be a maximum packing in $S$, of size $c$. Each $Q$-page pairs with the unique $B^*$-page on its red spine. Denote the pages of the resulting double $i$ by $T_i=u_iv_ix_i$ and $V_i=u_iv_iy_i$, the spine by $e_i=u_iv_i$, the opposite pair by $f_i=x_iy_i$, and its four-vertex set by $K_i$. All book supports are edge-disjoint. The $b-c$ remaining members of $B^*$ are single pages.
7. The red spine of $V_i$ is **private** if $V_i$ is its only page in $S$. Let $h$ count private spines. A **root** is a double whose opposite is a red edge outside $N$. Let $\rho$ count roots and $r$ count their **distinct** opposite edges. Every root is private. Otherwise take a third $S$-page on its spine and a cross triangle $u_ix_iy_i$. They are disjoint, avoid the rest of $B^*$, and both have one red edge. They replace $T_i$ by two members. Write $h_0=h-\rho$.
8. Delete the two blue edges of every member of $Q$ from $S$. Let $Q_1$ be a maximum packing of the remainder, write $d=|Q_1|$, and let $h_1$ count its red spines private in that remainder. By maximality of $Q$, each member of $Q_1$ uses a red spine of $Q$. It supplies a third page, necessarily on a nonprivate spine. These pages are disjoint from every other book support except at their own spine. In particular $h_1\le d\le c-h$.

For clarity about the original packing deficit, the $n-a$ *unpaired* members of $P$ survive in $G'$. Conversely any packing of $G'$ can be adjoined to $A$. Thus $\nu(G')=n-a$ exactly. If $j$ of those unpaired triangles meet $B^*$, the other $n-a-j$ can be adjoined to $B^*$ at fixed $b$. Therefore $j\ge b+s$.

## 3. A helper and the random cut

Call $j$ a helper if $f_j=e_i$ for a root $i$, and write $u$ for the number of such books. Each helps at most one root. It is a nonroot. It is also private. To see this, suppose $Z_j$ is a third $S$-page on $e_j$. The two tips of $j$ are the endpoints of $e_i$, hence exhaust $K_j\cap K_i$. Both endpoints of $e_j$ are outside $K_i$, so every edge of $Z_j$ avoids the edges on $K_i$. Replace $T_i,T_j$ in $B^*$ by $Z_j$ and one cross triangle from each book. Each cross uses two of its own blue spokes. The three red edges are $e_j,e_i,f_i$, all distinct, with $f_i\notin N$. The third page is disjoint from its own cross because its tip differs from both tips of the double. These are three disjoint one-red triangles avoiding the rest of $B^*$, a contradiction.

Let $W$ be the $2(b-c)$ blue edges of the single pages in $B^*$. Independently give each vertex a fair bit. An edge is crossing if its ends have different bits. In $G'$ buy $W$ and every noncrossing blue edge. Then buy the red edge of every still-missed type-2 triangle. All type-3 triangles already have a noncrossing old edge.

A red edge purchased outside $N$ belongs to a triangle avoiding $W\cup N$. Every selection from the $B^*$-books maximizes the one-red packing size $b$. By the book argument this triangle is a cross of some double, whose opposite is its red edge. The double is a root. Its opposite is needed only if its tips have the same bit and some spine endpoint has the other bit. The probability is $3/8$. The expected outside cost is at most $3\rho/8$.

Each spine in $N$ can be purchased only if noncrossing, of probability $1/2$. A root $i$ with no helper has only two possible tips in a one-red triangle on $e_i$ avoiding $W$. Indeed, take any third such page $Z$. It is disjoint from the cross $u_ix_iy_i$. If it can avoid a page of every other double, those pages, the singles, $Z$, and this cross give $b+1$ disjoint one-red triangles. The cross has no blue edge in another book, and its red edge is outside $N$. Thus $Z$ meets both pages of another double. Its red edge is then the opposite of that double, giving a helper to $i$. For a root without a helper the purchase probability of $e_i$ is consequently at most $3/8$. There are at least $\rho-u$ such roots. Combining with the preceding paragraph bounds the total expected red cost by $b/2+\rho/4+u/8$.

Buy the complete nonfree $A$-pages, all noncrossing edges of the $\ell_A$ free complete blocks, and the cut cover of $G'$ just constructed. This covers $G$. A triangle inside a free block has a noncrossing edge. An external triangle avoiding the nonfree $A$-pages but missing from $G'$ uses an edge of a free $A$-page. It has at least two blue edges by Section 2. If its free edge crosses, one of the blue edges is noncrossing. If that free edge does not cross, it was itself bought.

We may now drop certain crossing new legs of nonfree $A$-pages. A triangle containing both a dropped leg and a free-block edge remains covered: it is external, has at least one blue edge, and its third edge must therefore be blue. If the free-block edge crosses, the blue edge is noncrossing. If the free edge is noncrossing, it is bought. It remains to check triangles completely avoiding the free blocks. There original and effective colors coincide.

Fix a nonfree $T=uvy\in A$ with originally old edge $uv$. A witness for a new leg $e\in\{uy,vy\}$ is an original type-1 triangle avoiding free blocks whose intersection with $E(A)$ is exactly $e$. If both legs have witnesses, each has exactly one. Indeed witnesses on different legs must intersect since otherwise they could replace $T$ in $A$. Their forms are $uyz,vyz'$ with both extra vertices outside $\{u,v,y\}$. They can share an edge only when $z=z'$. Applying this to every pair proves the assertion.

Drop a crossing new leg if every witness on it has a noncrossing old edge, including the case of no witnesses. A type-2 triangle on a dropped new edge has a noncrossing old edge. In a type-1 triangle with a crossing old edge exactly one new edge crosses. If both new edges belonged to $A$, the noncrossing one remains. If the old edge belongs to $A$, it remains, since the free blocks were already dealt with. Thus the only possible failure would be a witness for its one dropped new leg, which the rule protected. All drops are simultaneous.

If one leg has no witness, it drops with probability $1/2$. If both have witnesses, each drops with probability $1/4$, since cut indicators of distinct edges are pairwise independent, including when they share an endpoint. This saves at least $(a-\ell_A)/2$ in expectation. The nonfree pages initially cost $3(a-\ell_A)$, and the six edges in each free block contribute at most three in expectation. In $G'$ the expected blue cost is $(3n-a-2\ell_A)/2+b-c$. Add the red cost calculated above. Some realization costs at most this mean, so
$$
                  4t\le6n+8a+6b-4c+\rho+u/2-2\ell_A.                 \tag{2}
$$

## 4. Opposite edges and the second rotation cover

Keep $A$ bought in full. Apply the default rule of Section 1 to $P'$ using the $Q$-pages as double partners, temporarily ignoring the third pages. The singles within $G'$ include all all-blue members of $P'$. Every default page selection is maximal in $G'$ because it has the lexicographic counts $(b,m)$. There are $r$ distinct chargeable red opposites, those of roots. Write $v$ for the number of distinct chargeable **blue** opposites. There are $p=c-r-v$ nonrepresentatives.

Every book with a chargeable blue opposite has a private spine. If not, let $Z_i$ be a third $S$-page, and let $D_i$ be a cross on the blue $f_i$. These two triangles are disjoint. If $f_i$ avoids the blue edges of $P'$, they replace $T_i$ to increase $m$ at fixed $b$. If $f_i$ belongs to a single, it is not chargeable. In the remaining case $f_i$ is a blue spoke of another front page $T_j$. Then $K_i\cap K_j=\{x_i,y_i\}$. Every edge of $Z_i$ contains a spine endpoint of $i$, outside $K_j$, so $Z_i$ is disjoint from $V_j$. The cross is also disjoint from $V_j$: its two spokes belong to book $i$ and $f_i$ is a blue edge of $T_j$. Replace $T_i,T_j$ by $D_i,Z_i,V_j$. These three triangles avoid the untouched pages of $P'$, preserve $b$, and increase $m$. This proves privacy. Helpers are private nonroots with a red opposite which is already a purchased spine. Thus
$$
                               v+u\le h_0.                             \tag{3}
$$

The replacements counted in (R) give covers of $G'$ also at this lexicographic stage. To verify this, a missed triangle $Z$ would be external to all books, by the purchases inside each book. It avoids full singles. If it contains no changed spine, one may select ordinary default pages disjoint from $Z$, as in Section 1, contradicting maximality. Otherwise it contains exactly one changed spine $e_i$, since all spines are red and $Z$ has at most one red edge. Choose a cross in book $i$ and choose default pages elsewhere avoiding $Z$. If $f_i$ lies in another book's support, that book can also avoid $f_i$, since $Z$ contains $e_i$ and hence shares no edge with that book. These choices give a packing to which $Z$ can be added. If $f_i$ is red, the cross replaced a one-red triangle by another and $Z$ increases $b$. If $f_i$ is blue, the cross replaced a one-red triangle by an all-blue one, and adding the one-red $Z$ restores $b$ while increasing $m$. Both contradict lexicographic optimality.

Let $\ell$ count the distinct chargeable blue opposites outside all default supports **and** outside the blue edges of $Q_1$. At most $2d$ additional blue opposites can be outside the default supports but on those third pages. Thus the number of arcs is at least $v-\ell-2d$. The default cover costs $3(a+m)-2c+r+v$, including $A$. With $g$ the saving from the best of the three replacements and the default, (R) gives
$$
                 t\le3(a+m)-2c+r+v-g,\qquad
                 6g\ge v-\ell-2d-6(c-r-v).                            \tag{4a,b}
$$

## 5. The residual colored covers

In any graph with red and blue edges consider all one-red triangles. Let $D$ be a maximum packing of size $p$, and $J$ a maximum packing after removing its blue edges, of size $q$. Every remaining one-red triangle has its red edge on a member of $D$. Let $v$ and $w$ count, respectively, the spines of $D$ private before removal and the spines of $J$ private after removal.

Pair $D,J$ on their red edges. The book supports are disjoint, and every selection is a maximum one-red packing. Buy the full single pages and the double spines. An uncovered triangle must be a cross of a double, on an outside red opposite. In that case the spine is private after removing the blue edges of $D$: a third surviving page and the cross would replace the front page by two disjoint one-red triangles. Hence at most $w$ extra opposite edges suffice. Each of the $v$ originally private red edges belongs to a single and can be dropped because its unique triangle is hit by its blue edges. This gives a cover of size at most $3p-2q+w-v$.

A second cover buys the blue edges of $D$ and all edges of $J$ except its $w$ residual-private red edges. Each omitted red edge occurs in only its own page after the first deletion, and that page retains its blue edges. The cost is at most $2p+3q-w$.

Adding $E(A)$ and the blue edges of $P'$ costs exactly $L$ and leaves $S$. Use the two estimates with $D=Q$, $J=Q_1$. They give
$$
 t\le L+3c-2d+h_1-\rho-h_0,\qquad
 t\le L+2c+3d-h_1.                                                   \tag{5,6}
$$

## 6. Changing two faces in disjoint complete blocks

Use the second-stage representatives in Section 4. Reserve the $r$ representatives with distinct outside red opposites. Also reserve the $\ell$ representatives whose chargeable blue opposite is outside all default supports **and** outside the third pages of $Q_1$. These $r+\ell$ complete copies of $K_4$ are pairwise edge-disjoint and disjoint from all other book supports, including $A$ and the third pages. Their four blue spokes and red spines were already disjoint. Their extra edges are distinct, avoid every support, and belong to $G'$.

Include every $A$-page and every $P'$-page without a $Q$ partner as a single. Let $U$ be the union of these singles. Keep the remaining $c-r-\ell$ multiple-page books fixed, with their $d$ third pages. Their blue edges number $4(c-r-\ell)+2d$. The number of blue edges in $U$ is
$$
                        I=a-\ell_A+3m-b-2c .
$$
Each nonfree $A$-page has one blue edge, each free one has none, and each partnered $P'$-front page has two.

Use the $n-\ell_A$ original $P$-triangles outside the first-stage free blocks. They partition the blue edges and are all blue. Put $z(T)=|T\cap U|$, and let $n_0$ count those with $z=0$. Since $\sum z(T)=I$, at least $2(n-\ell_A-n_0)-I$ have $z=1$.

A triangle with $z=0$ avoids $A$. Every selection of the default front, back or third pages from the $P'$-books is maximal in $G'$. Thus it must meet all pages of some book. It misses every single and every red spine. It cannot meet three pages. It cannot meet both default pages of a reserved red-opposite block, because that would require the red opposite in an all-blue triangle. In a reserved blue-opposite block it could be one of the two all-blue crosses, but those share the opposite edge. At most one original packed triangle per such block is a cross. Thus at least $n_0-\ell$ of the zero-hit triangles use at least two blue edges of the fixed books. This lower bound remains valid when $n_0<\ell$.

Discard from the $z=1$ candidates those meeting the fixed books. At most $4(c-r-\ell)+2d-2(n_0-\ell)$ are discarded because the original triangles are edge-disjoint. Discard also those using the extra blue opposite of any reserved block, at most $\ell$ more. Write $X$ for what remains. Substitution gives
$$
                |X|\ge 2n-a-3m+b-2c+4r+\ell-2d-\ell_A.
$$

Each candidate hits exactly one single in one edge. Apart from this edge it can touch at most two reserved blocks. It hits such a block in at most one edge: otherwise the triangle is contained in the block, whose edges are disjoint from $U$, contrary to $z=1$. At most four candidates can hit a given block. They are all blue, and the extra blue opposites were discarded. At most three candidates can hit a given single. Select a maximal subfamily $Y\subseteq X$ such that no two use the same single or touch the same reserved block. Each selected member excludes at most $2+2\cdot3=8$ other candidates. With $y=|Y|$ this gives
$$
                2n-a-3m+b-2c+4r+\ell-2d-\ell_A\le9y.                 \tag{7}
$$

Add each chosen original triangle as a second page to its single. At every reserved block touched by a chosen triangle use the two faces of its $K_4$ avoiding the touched edge. Exactly two faces avoid a specified edge. At an untouched reserved block use the default two faces. This gives books with disjoint supports: the newly added triangles are originally packed together, avoid all fixed multiple-page books and all other singles, and their intersections with the reserved blocks have been excluded. The common edge of two newly chosen faces may be blue. Only ordinary triangle packing is used from here. There are $a+m=n-s$ books, $c+y$ with at least two pages and $d$ with three. Section 1 gives
$$
                      t\le3(a+m)-c-d-y+9s.                            \tag{8}
$$

## 7. Exact certificate and barrier

Write every inequality as left side minus right side at most zero. Use the rows in the following order:

1. (1a), bounding $t$.
2. (2), bounding $4t$ with all denominators as printed.
3. The first and then the second residual cover in (5,6).
4. (8), then (7), then $r-\rho\le0$.
5. The second-stage cover (4a), then its saving (4b), then $v+u-h_0\le0$.
6. $-s\le0$, then $h_1-d\le0$.
7. (1b), written $a-\ell_A-7p_A-6g_A\le0$.

Multiply the thirteen rows in that order by
$$
 (1575,\ 244,\ 788,\ 600,\ 684,\ 76,\ 544,\ 1208,\ 60,\ 788,\ 3912,\ 188,\ 225).
$$
Adding and using $s=n-a-m$ gives
$$
        5831t+666u+16\ell+848g+187\ell_A+225g_A\le16105n .
$$
All five surplus terms are nonnegative. This proves the claimed universal constant, including the triangle-free case.

The linear relaxation used in this argument has exact optimum $16105/5831$. In the order
$$
       (n,t,a,m,b,c,d,\rho,h_0,h_1,r,y,u,v,\ell,g,p_A,\ell_A,g_A)
$$
a point attaining it is
$$
 (11662,32210,2429,9233,8096,2602,58,1268,1160,58,1268,116,0,1160,0,0,347,0,0).
$$
All thirteen rows are tight. The variables are nonnegative and satisfy the packing-size constraints in Section 2. In particular $s=0$, $h=2428$, $c-h=174$, and $h_1=d=58$. This point certifies the limit of the numerical argument. Its realization by a graph is open in this report.

For comparison, Hughes's published numerical extremum is $(n,t,a,m,b,c)=(29,81,6,23,18,6)$. There $s=0$ and $L+2c=69+12=81$. Simply adding a hypothetical factor-two theorem for $S$ to that earlier system leaves its optimum unchanged. This explains why the cut and book changes were necessary. [Hughes, Theorem 5](https://mathdiscoveries.org/static/papers/tuza-triangle-cover/2026-11-30-v6/tuza-triangle-cover-2026-11-30-v6-paper.pdf)

## 8. Computational checks

Both scripts use only Python's standard library. The proofs above are independent of exhaustive graph enumeration. The exact coefficient check applies each row to every coordinate basis vector, so it checks the identity for all parameter values.

Run from this directory:

~~~sh
python3 -B r1_stress.py --seven-all
python3 -B r1_certificates.py --six-all
~~~

### Colored packing and cover numbers

Every pair is absent, blue, or red. The family contains **all** triangles with exactly one red edge. Counts refer to labeled inputs. For order seven the script enumerates orbits of the blue graph under all vertex permutations, enumerates red choices, and weights results by the exact blue orbit size. It also accounts for arbitrary colors on inactive missing-blue pairs. At each order the script checks that the counts sum to $3^{\binom{k}{2}}$.

| Vertices | All three-state inputs | Largest $\tau/\nu$ for $\nu>0$ | Inputs attaining it | Complete two-color inputs | Complete inputs attaining the same maximum |
|---:|---:|---:|---:|---:|---:|
| 3 | 27 | 1 | 3 | 8 | 3 |
| 4 | 729 | 2 | 7 | 64 | 7 |
| 5 | 59,049 | 2 | 1,070 | 1,024 | 45 |
| 6 | 14,348,907 | 2 | 251,526 | 32,768 | 276 |
| 7 | 10,460,353,203 | 2 | 112,677,110 | 2,097,152 | 1,687 |

The red perfect matching in $K_4$ is a witness: its four triangles pairwise meet, no one edge covers them, and its two red edges do. The true worst-case ratio over *all* one-red-edge families remains undetermined here.

| Adversarial colored family | Triangles | $\nu$ | $\tau$ |
|---|---:|---:|---:|
| $K_4$, red matching | 4 | 1 | 2 |
| $K_5$, red matching | 6 | 2 | 2 |
| $K_6$, red matching | 12 | 3 | 3 |
| 10-page book, red spine | 10 | 1 | 1 |
| Wheels, red rim of length 5 / 10 / 11 | 5 / 10 / 11 | 2 / 5 / 5 | 3 / 5 / 6 |
| Triangulated $K_{4,6}$ / $K_{6,6}$, red cycle in first part | 24 / 36 | 4 / 6 | 4 / 6 |
| Red-matching $K_4$ blowups, parts (2,2,2,2) / (1,2,3,3) / (1,1,5,5) | 32 / 39 / 60 | 8 / 9 / 10 | 8 / 9 / 10 |

With seed 20261204, 128 random inputs per order from 6 through 12 had respective maxima $3/2,2,2,4/3,3/2,2,5/4$. The respective numbers attaining those maxima were $1,1,2,1,1,1,1$. Evolution on twelve vertices evaluated 720 proposals and attained 2 on 91 evaluations. Orders 8–12 were sampled, not exhaustively enumerated.

### Checks of the construction

The structural checker independently chooses packings by exhaustive inclusion/exclusion with exact integer lexicographic weights. It checks actual edge sets for the rotation covers, the cut before and after dropping legs, the disjoint supports of the new books, and every new purchase in the near-maximum repair. The small uncolored run uses all graphs on 4, 5 and 6 vertices, retains all choices maximizing the first two packing objectives, then visits all lex-optimal $P'$ and all maximum $Q$; for $Q_1$ it takes the first maximum. Complementary vertex colorings give identical cuts, so only one of each complementary pair is needed.


The exhaustive uncolored run checked 83,753 book systems and 2,649,304 cut covers. In the mixed structured/random run it recomputed six sampled initial choices to satisfy the recoloring premise, then checked all 709 inputs. Separate signed gadgets exercise exchanges absent from the random sample. One has a root with a helper, and introducing a third helper page raises the one-red packing number from two to three. In the other, two books share a blue opposite; their default cover has four edges and rotating it gives three. Adding a third page increases the total packing size from two to three while the maximum one-red count stays at two.

The complete certificate-script output for the run above follows. The residual-support counts collapse graph edges occurring in no triangle; those counts are separate from the labeled three-state census.

~~~text
integer dual multipliers: (1575, 244, 788, 600, 684, 76, 544, 1208, 60, 788, 3912, 188, 225)
combined coefficients: (-16105, 5831, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 666, 0, 16, 848, 0, 187, 225)
tight ray: (11662, 32210, 2429, 9233, 8096, 2602, 58, 1268, 1160, 58, 1268, 116, 0, 1160, 0, 0, 347, 0, 0)
C = 16105/5831; improvement over 81/29 = 5266/169099
helper gadget: (b,m)=(2,2); with a third helper page: (3,3)
overlapping blue-opposite books: 4 default edges, 3 after rotation; third page raises m=2 to m=3 at b=2
residual supports n=4: {'families': 46, 'nonempty_choices': 72, 'packings': 85, 'side_choices': 97}
residual supports n=5: {'families': 1186, 'nonempty_choices': 3360, 'nonempty_conflict_graphs': 300, 'packings': 1966, 'side_choices': 3811}
residual supports n=6: {'families': 55873, 'nonempty_choices': 204840, 'nonempty_conflict_graphs': 15840, 'packings': 147331, 'side_choices': 233071}
all decompositions through n=6: {'book_systems': 83753, 'cut_covers': 2649304, 'decompositions': 83753, 'extra_books': 57852, 'free_blue': 720, 'free_top': 11292, 'helpers': 0, 'middle_rotations_saved': 0, 'nonempty_choices': 1440, 'packings': 83753, 'positive_deficit': 6180, 'repair_triangles': 5460, 'roots': 0, 'side_choices': 84473, 'top_rotations_saved': 1440}
root gadget: {'book_systems': 6, 'cut_covers': 768, 'decompositions': 6, 'extra_books': 4, 'free_blue': 0, 'free_top': 0, 'helpers': 0, 'middle_rotations_saved': 0, 'nonempty_choices': 8, 'packings': 6, 'positive_deficit': 4, 'repair_triangles': 4, 'roots': 4, 'side_choices': 10, 'top_rotations_saved': 0}
structured and random decompositions: {'book_systems': 709, 'cut_covers': 11708, 'decompositions': 709, 'extra_books': 666, 'free_blue': 7, 'free_top': 9, 'helpers': 0, 'middle_rotations_saved': 0, 'nonempty_choices': 18, 'packings': 709, 'positive_deficit': 178, 'repair_triangles': 124, 'roots': 0, 'sampled_initial_choices_recomputed': 6, 'side_choices': 709, 'top_rotations_saved': 1}
~~~
