# A universal triangle-cover bound below 2.724

For every finite simple graph, let \(n\) be its maximum number of edge-disjoint triangles and \(t\) the minimum number of edges meeting all its triangles. The bound proved here is
\[
  \boxed{13\,644\,906\,853\,t\ \le\ 37\,157\,938\,639\,n.}
\]
The ratio is approximately \(2.723209402549375\), an improvement of about \(0.01675849\) over Round 2. The exact optimizing ray below is a barrier for this system of inequalities. It need not be realized by a graph. The requested \(2.72\) and \(2.70\) thresholds remain open in this work.

Two observations drive the improvement. First, rewarding a complete four-vertex block by an additional full point produces a packing in which one edge per ordinary double and two per complete block suffice outside the singles. Second, one can recolor whole complete blocks blue. This changes which triangles the second packing tries to maximize. In particular, some of the edges needed inside a complete block are now already paid for by a residual cover. The second observation becomes stronger when a missed triangle could also be used to increase the first packing's score.

## 1. Three choices of books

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

## 2. Which graph goes into the second packing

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

## 3. The cut inequalities

In the integer row for each construction, move all terms left. In B the row is
\[
 72t-108M-144o-108L-100b+58c-13\rho-2h_0+8v\le0.
\]
In C replace the three top terms by \(-108N-144a+36F-36z\). In E replace them by \(-108M-144O-108H\).

Here are the counts underlying the rows. Give vertices independent fair bits and buy all noncrossing blues. An unhit one-red triangle then has two crossing blue legs and a noncrossing red. Let \(W\) be the blue legs of the \(b-c\) unpaired one-red singles. In cut one buy their crossing legs as well. Except for \(N_R\), red payments then arise only on root crosses, by the avoiding-page exchange. Their expected cost is at most \(3\rho/8\). A helper has opposite equal to a root spine. If there are \(u\) helpers, at least \(\rho-u\) root spines cost only \(3/8\) in place of \(1/2\): apart from the two default pages a page avoiding \(W\) there would augment with a root cross unless obstructed by a helper. Helpers are private nonroots, distinct from the \(v\) representatives, so \(u\le h_0-v\).

A spare is a one-red page on an unpaired single's red edge avoiding \(W\); it is usable if each default double has a page avoiding it. For single \(j\) let \(h_j\) count doubles whose opposite equals its red edge. Only their two crosses can be unusable. If \(j\) has fewer than three usable spares its discount from the red allowance \(1/2\) is at least \(2^{-3-2h_j}\ge1/8-3h_j/32\), by conditioning on the endpoint bits of its spine. The stronger count \(\sum h_j\le c-\rho-v-u\) subtracts **all** root books, which cannot have a single spine as opposite. The helper and representative classes being subtracted are disjoint.

Cut two buys every noncrossing \(N_R\) edge and omits the crossing \(W\) legs of all singles with at least three usable spares. Their mean saving is one each. The two-single local lemma in [Round 2, Section 5](REPORT_R2.md) applies because \(b\) is a maximum one-red packing and every triangle has at most one red. It rules out an outside-red triangle encountering only deleted \(W\) legs. Remaining red charges are at most \(b/2+3\rho/8\). That lemma uses the finite 43-pattern obstruction proof; no two-spare analogue is assumed here.

In both cuts buy all noncrossing edges of the top marks, counting the surviving blue edges only once. An external triangle on a deleted marked face and avoiding ordinary backs is all-blue by Section 2. In an ordinary two-page book drop a crossing back leg if all one-original-blue witnesses on that leg have noncrossing original blue edge. A witness avoids marks and meets the backs only on that leg. If both legs have witnesses there is exactly one on each. In C this is the original witness exchange. In B and E two disjoint witnesses on different legs either promote two different single partners at the cost of demoting the owner of the back, or increase the book count in the partner collision case, as in Round 2, Section 1. There are no reserve-page costs in B or E and these witnesses avoid the marks. Equivalently a witness using another book's front spoke would allow its back and the witness as two singles while demoting the owner; an internal cross with the owner's front can only be a witness when its opposite is a free edge, which would mark the owner. For E and B an opposite on another back, another front, or a mark cannot be such a witness. Thus the distinct-single and same-single exchanges suffice. Two intersecting witnesses on different legs must have the same outside tip, giving uniqueness. If one leg has no witness it saves \(1/2\); when both have witnesses each saves \(1/4\). Keep triple backs in full. An external triangle on a dropped crossing leg and a mark has an original blue edge by the zero-original-blue exclusion, so it has a bought noncrossing edge. Away from the marks, the original one-blue witness rule and the fact that exactly two triangle edges cross justify simultaneous deletion, as in [Round 2, Section 4](REPORT_R2.md).

Including half the relevant blue edges, the mean ordinary-back cost and the marked purchases gives the baseline, before the \(W\) and red terms,
\[
 T_B=3M/2+2o+3L/2,\quad T_C=3N/2+2a-F/2+z/2,\quad
 T_E=3M/2+2O+3H/2 .
\]
For example in B there are \(3M-o+3L\) blues after deleting ordinary backs, and their mean purchase is supplemented by \(5o/2\). In C and E the three surviving marked star edges are already included in the purchase of all noncrossing marked edges. Writing \(P_0,J\) for poor and rich single counts, the two cost bounds are
\[
 T+(b-c)+b/2+\rho/4+u/8-P_0/8+3(c-\rho-v-u)/32,\qquad
 T+(b-c)+b/2+3\rho/8-J .
\]
Take eight copies of the first and one of the second, use \(P_0+J=b-c\) and \(u\le h_0-v\), and clear denominators. This gives exactly the three stated rows.

## 4. What a third page does to stage-two rotations

This refinement is needed in B. Choose one representative per distinct chargeable opposite. All \(r\) red representatives have free outside red edges. Let \(U\) count the chargeable blue edges outside **all** default supports, including the third pages. In the \(d\) triples let \(s\) be the number of occupied spokes, meaning spokes equal to chargeable blue opposites. Let \(D\) count triples with any such spoke. In each triple omit its most occupied page from the default two, and let \(K\) be the total number of occupied spokes on the omitted pages. Thus \(D\le d,\ D\le K,\ s\le3K\). Ties can be resolved either way.

Redesignating a triple cannot make it a red or blue representative. For any two of its three pages, a chargeable red opposite would permit keeping the third and a one-red cross; a chargeable blue one would permit keeping the third and an all-blue cross. An opposite on another front can be avoided by switching that book, exactly as in the privacy proof. These operations respectively increase \(b\), or \(m\) at fixed \(b\). The spine, singles and other sources are unchanged. There are now \(v-U-K\) arcs from distinct chargeable blue opposites on other books' default spokes. A triple may receive arcs; the number entering triples is at most \(s-K\).

Use the simultaneous-rotation accounting of Round 2, Section 2 with these red-spine books. Inside a representative one may buy the spine and opposite, or either of the two opposite spoke pairs. A nonrepresentative keeps its spine and pays a still-needed opposite. A triple needs no opposite since an external triangle avoiding its spine can evade at least one of its three pages. For coverage in the signed graph a missed external triangle \(Z\) can force at most one rotated spine because all spines are red. In that book keep a cross avoiding the spine. Its opposite, if in another default support, can be avoided there; that support shares only the tips of the forced book and has no edge of \(Z\). Elsewhere take avoiding pages. If the forced cross is all-blue, adding the one-red \(Z\) restores \(b\) and increases \(m\). A red cross preserves \(b\) before adding \(Z\). With no forced spine, ordinary augmentation suffices.

For clarity, the combinatorial bound counts the free incoming spokes \(\ell\) and bad requests \(e\) for a representative that would have to restore others' purchases. With \(w\) the larger free count on its two spoke pairs, rotate when \(w>e\). Net gain \(G\) satisfies \(1_{\rm rotate}+\ell\le3G+2e\), summed over the cycles with the one-unit odd-cycle correction in Round 2, Section 2. Its hypotheses are unchanged: one outgoing dependency per vertex, four spoke positions, no one-representative alternating cycle (the opposite of a book on an incoming spoke cannot simultaneously be the owner's spine or opposite). A nonrepresentative contributes at most four units including twice a bad request. A triple sends no request and contributes just its actual free incoming spokes. Summing and canceling requests gives a saving \(q\ge0\) in (5) with
\[
 3q\ge (v-U-K)-4(c-r-v-d)-(s-K).
\]
In the global first-score comparison keep B's ordinary backs as singles and all its second-stage books. Mark the \(r\) distinct red representatives and all \(U+K\) free blue representatives. Keep the \(d-D\) triples with no occupied spokes. Their supports are disjoint: the new marks only use distinct outside edges or spokes on discarded pages. Thus
\[
               8(o+m)+2c+r+U+K+d-D\le 2S_A.                       \tag{6}
\]
A blue opposite on a third-page spoke really occurs in the signed nine-vertex test. Treating every triple as an arc-free defect would skip this case.

## 5. Lifting covers through the marked blocks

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


## 6. Exact addition and numerical obstruction

All variables are nonnegative. The Python names use A for rows attached to the original first score. In particular \(\texttt{A.N}=N-n\). The A variables have no second-stage prefix. The B, C and E columns with lowercase suffixes are independent copies of the signed counts defined above. \(\texttt{B.private}\), and its C/E counterparts, denote \(v-h_0\). \(\texttt{C.count}\) denotes (9) and \(\texttt{C.repair}\) denotes (10). The two suffixes 1 and 2 distinguish the allowances (4). The row \(\texttt{C.score-repair}\) is (11) after substitution of \(\Delta\). The score, cardinality, cut and cover rows are precisely (1)–(11) and the elementary counts preceding them. Equalities used with both signs are represented by two rows. The executable definitions in [r3_certificates.py](r3_certificates.py) specify each row even when its multiplier is zero.

The integer multipliers below are in the order printed. Rows not listed have multiplier zero.

~~~text
A.N                40452373229
B.N                8762311008
A.top              6224329175
A.arcs             1244865835
B.top              3059692680
E.equal            1223877072
E.competes         800569440
B.packing          18796248441
B.roots            2266954122
B.private          2827897780
B.tail             760287272
B.cut              50994878
B.default          4336882579
B.res1             2929887536
B.res2             2169600264
C.packing          803226784
C.roots            683828208
C.private          922625360
C.tail             276787608
C.cut              21708832
C.default          1096296016
C.count1           515584760
C.repair1          450458264
C.repair2          483021512
E.packing          834318936
E.roots            54156168
E.private          45784200
E.tail             42383088
E.cut              4447608
E.default          81365064
E.flex1            55987536
E.flex2            34795992
B.rotation         220205155
B.triplets         660615465
B.threepages       220205155
B.release          528492372
B.score            1189107837
C.hits             515584760
E.hits             131596872
E.retain           13604448
C.score-repair     206233904
C.edges+           515584760
C.blocks-          1443637328
~~~

Their exact sum is
$$
27\,289\,813\,706t+1\,768\,591\,407z+2\,489\,731\,670g
+824\,935\,616k_1+968\,902\,682U_B+3\,676\,267\,114q_B
+57\,295\,656h_{0,E}\ \le\ 74\,315\,877\,278n.
$$
Dropping the nonnegative surplus and dividing by two proves the theorem, including \(n=0\).

The following is one exact primal ray. Each row lists values in the displayed order.

| Variable order | Integer coordinates |
|---|---|
| n, t, N, a, F, z, p, g | 40934720559, 111473815917, 40934720559, 9842015829, 2400366174, 0, 1488329931, 0 |
| M, o, L, O, H, y, k0, k1, k2, k3 | 40934720559, 3195963913, 4938417934, 4950396321, 4061201730, 2861973696, 969379326, 0, 1430986848, 0 |
| Bm, Bb, Bc, Bd, Brho, Bh0, Bh1, Br, Bv, BU, BK, BD, Bs, Bq | 37738756646, 31826193744, 9706713108, 541210884, 2129760732, 5953319724, 541210884, 2129760732, 5953319724, 0, 541210884, 541210884, 1623632652, 0 |
| Cm, Cb, Cc, Cd, Crho, Ch0, Ch1, Cr, Cv | 31092704730, 28230731034, 8810390706, 839985018, 0, 6290435652, 839985018, 0, 6290435652 |
| Em, Eb, Ec, Ed, Erho, Eh0, Eh1, Er, Ev, h | 31923122508, 28444089123, 7606760901, 1241194953, 3883176042, 0, 1241194953, 3883176042, 0, 6958066770 |

The checker verifies every primal inequality at this vector and verifies the entire weighted sum by integer arithmetic. The objective agrees exactly by rational cross-multiplication. Thus reweighting these rows alone cannot reach \(2.72\). On this ray C has no roots, has many blue opposites, and the old blocks with positive hits have exactly two each. Both global first-stage book counts attain \(n\). The original Round 2 extremal ray is not the final obstruction.

## 7. A conditional result for the four-incoming star

There is also a local cut improvement on the specific star in the question. It is not needed for the numerical certificate. Use the Round 2 first system. Suppose two distinct ordinary representative children have opposites on the two spokes of one page of an ordinary two-page receiver. A child in such a pair can release **all crossing edges of its back, including its spine**, in the top part of the cut. In a receiver's back a crossing leg can be released if its *other* leg carries a representative opposite. These rules can be used simultaneously, keeping the other backs and all noncrossing marked and original blue edges. They concern triangles on the backs; the second-stage cut still deals with triangles avoiding them.

Here is the exchange. A missed triangle \(Z\) on a released back edge has a noncrossing edge outside all designated supports, except possibly a reserve spoke. Indeed every noncrossing designated edge has been bought. Internal triangles on a two-page support are safe: its present opposite belongs to a bought-when-noncrossing support. An outside or reserve-only opposite would allow a new mark, with the reserve demotion at worst a tie increasing the mark count. For a triple, a chargeable opposite is impossible by the third-page exchange of Round 2.

If \(Z\) touches a single, exactly one crossing edge of \(Z\) is in a single; the other is its released back contact. On a receiver leg keep the receiver's other page, mark the child on the *other* freed spoke, and promote the touched single with \(Z\). On a child back contact keep the two faces of its \(K_4\) avoiding that contact. The only new edge is its opposite. Free it by keeping the other page of the receiver and mark the sibling on the second freed spoke. In either case the receiver loses one point, the promoted single gains one, and the mark gains half. If the third edge of \(Z\) hits a reserve, dropping that page costs at most half. At equality the book and nonsingle counts stay fixed and the mark count increases.

If \(Z\) avoids all singles, any spine in \(Z\) that needs an avoiding cross is a released representative spine. Use the forced-child construction of Round 2, Section 2. Each such child keeps its two cross faces, and its successor avoids the required spoke. A successor shares no edge with \(Z\) and two forced children cannot require the same successor, as proved there. The loss is at most one per edge of \(Z\); adding it gains four. This proves the claimed back deletion. A four-incoming receiver has both pages paired and its own two back legs clean. The hypotheses do not justify identifying an arbitrary LP ray with a collection of these stars. The numerical certificate makes no assumption about how many such stars a graph contains.

## 8. Reproduction and scope of the checks

Run in this directory with Python 3 and the existing Round 2 dependencies.

~~~sh
python3 -B r3_certificates.py
python3 -B r3_gadgets.py
python3 -B r3_signed.py
python3 -B r3_obstructions.py
python3 -B r3_stress.py
python3 -B r3_systems.py
~~~

The published coefficient and primal checks in the first command use only the standard library. The optional argument \(\texttt{--discover}\) asks SciPy to propose a basis, then solves its active linear equations by rational Gaussian elimination and checks the result exactly. The structural censuses import the original graph and packing enumerators. They do not use floating-point feasibility to certify any mathematical inequality.

| Check | Result |
|---|---|
| Exhaustive uncolored inputs through six vertices | 208 isomorphism classes, representing all 33,867 labeled graphs across orders 1–6 |
| B, C, E second-stage choices in that census | 1,401, 1,415 and 1,403 |
| Actual cut pairs, flexible covers, score-repair systems and matching covers | 124,631; 5,636; 1,415; 421 |
| Seeded additional uncolored graphs for the three systems | 120, orders 7–10 |
| Signed inputs, through six vertices | 1,955,943 admissible labeled inputs at order six; 10,519 systems and 12,483 rotation covers across all orders |
| Two-spare obstruction screen | 11 of 21 two-by-two patterns and 1 of 22 two-by-three patterns admit jointly color-consistent blockers; none of 43 three-by-three patterns do |
| Signed hub gadgets | Orders corresponding to 2 through 6 singles, each with verified packing number one more than the number of singles |
| Signed triple receiver with a charged spoke | 12 systems, 12 charged-spoke occurrences, 36 rotation covers |
| Mark-demand masks and triple-spoke masks | 64 of each; 10 mark masks fit a matching and the other 54 admit the improving demotion |
| Original-score back-leg/spine tests | 19,333 cut tests on the 208 exhaustive graphs and 33,600 on 140 additional seeded graphs |
| Structured receiver tests | 294,912 cut tests on nine stars, 24 supported child occurrences, two failures as expected without score optimality |
| Marked lift gadgets | Two hits can need two extra purchases at zero packing slack; three hits can need three at positive slack |

The small uncolored census has no supported sibling pair and no two-hit residual witness system. The dedicated stars and marked lift gadgets supply those cases. Likewise the signed census has triples but no charged triple spokes until the separate receiver is used. The tests complement the exchanges and the exact certificate. Independent referee review of this round remains outstanding.

**The two-spare obstruction.** The extra local screen uses the labeled spare-tip patterns of Round 2, Section 5. It rejects a proposed blocker if its spine is the outside red edge of the danger triangle, and at every recursion step checks the joint red/blue coloring and excludes triangles with two red edges. The counts in the table are admissibility counts for this screen. A surviving formal pattern is not automatically an extremal packing.

There is also a signed graph realizing arbitrarily many simultaneous pair obstructions. At a hub \(u\) take single spines \(uv_i\), front tips \(x_i\) and common spare tips \(s,t\). Add the double with red spine \(ud\) and tips \(s,t\). Split the \(x_i\) into two nearly equal classes and put all cross-class red edges between them. The other edges are exactly the indicated blue page legs. Every triangle contains \(u\) and has one red edge. The link of \(u\) has \(2k+3\) vertices for \(k\) singles, so a packing has at most \(k+1\) triangles; the fronts and a blocker page attain it. If two spares use the same tip they share a hub edge, and if they use different tips they block the default double. There are \(\lfloor k^2/4\rfloor\) simultaneous outside-red triangles, all on the hub-facing single legs. The away-facing legs miss every one of them. This distinguishes a dense actual signed gadget from the pairwise formal obstruction count.
