# Track 183. Convex heptagons, Stage 2

**Result. Every set of 72 points in the real plane with no three collinear has seven in convex position.** The proof below gives
\[
33\le ES(7)\le 72,\qquad C_7\le46,\qquad D_7\le28,\quad |R|\le24,\qquad B'_7=B_7=25,\quad T=23,\quad Z=19.
\]
The lower end is classical. The upper end improves the 81 in [Michael Schroeder's 19 September 2026 preprint](https://michaelschroeder.ai/research/ErdosSzekeres/erdos_szekeres_upper_bounds_v1.pdf). This is a research proof with executable finite certificates, without a priority, peer review or Lean claim.

One new idea is to keep a particular five-cup at the **last point** of a restricted set. A general restricted set can have 25 points. This extra requirement reduces its maximum to exactly 23, even for real points. Applying the same statement in reverse lets us count a balanced set from both sides. Overlap of the two relevant ranges helps with the upper bound. When neither pair of ranges overlaps, a smaller bound applies. On the other side, four ordered six-cups give a new obstruction. It cuts the number of deletions from five to three in the actual partition. Truncating a retained six-cup lets us reuse the same terminal bound after those deletions. A final case split counts how many earlier points end five-cups. This excludes 25 rejections.

## 1. Definitions, signs and attribution

Work with distinct abscissae and sort by increasing abscissa. A shear \((x,y)\mapsto(x+ty,y)\) with real \(t\) outside a finite set achieves this in an unstructured input. No shear is applied to a set carrying prescribed chain restrictions. Write \(m(u,v)\) for slope. A cup has strictly increasing successive slopes, a cap strictly decreasing ones. Length includes both ends. Two points count as a chain of either color. For ordered points \(i<j<k\), the determinant of their rows \((x,y,1)\) is positive for a cup, negative for a cap. Horizontal reflection exchanges colors. Reflecting left to right and reading in the new order preserves each color and exchanges starts with ends. The signs in a reflected set are always read in its new order.

Any chord slope is a positive weighted mean of consecutive slopes, using horizontal widths. Thus subsequences preserve chain color. A cup and cap with the same two endpoints have their interiors strictly below and above the endpoint chord respectively. Each successive cup edge supports its whole chain from below by the slope inequalities. Its line is below or on the common chord throughout the horizontal span, as can be checked at the two endpoints. It supports the other chain too. Similarly the cap edges support from above. Their union is in convex position, of size the sum of the lengths minus two. This includes a single chain with the opposite two-point chain. Conversely, in a convex polygon the vertical slices are intervals. Its lower and upper boundaries read left to right are therefore a cup and a cap with the same endpoints. In general position all inequalities for distinct turns are strict. Any subset of a set in convex position is in convex position by the persistence of exposing lines.

The four-point rule used below is that the signs on \(ijk,ij\ell,ik\ell,jk\ell\) for \(i<j<k<\ell\) have at most one change. If the first and last signs agree all four agree by the preceding chain observation. For successive slopes \(u<v>w\), the only violation would require both \(u>\operatorname{avg}(v,w)\) and \(w>\operatorname{avg}(u,v)\), with the corresponding positive weights. These imply \(u>w\) and \(w>u\). Negation covers the reverse turn. Equivalently no three entries of this packet alternate in sign.

All of the following classes exclude a convex seven-set. We use Schroeder's notation.

* A **balanced** set, counted by \(C_7\), has neither a six-cap nor a six-cup.
* A **restricted** set, counted by \(B_7\), has no five-cap and no six-cup.
* The **residual** maximum \(D_7\) excludes five-caps and any point ending a five-cup and starting a four-cap in the set. It permits six-cups.
* \(B'_7\) adds that junction restriction to \(B_7\). It adds nothing. Join the two chains at their common vertex. One sign appends the second cap point to the five-cup, the opposite sign prepends the penultimate cup point to the four-cap. Both longer chains are forbidden. This argument also works for abstract signs.
* Let \(T\) be the largest size of a subset of a balanced set that has no five-cap and whose last point starts a five-cup in the ambient set. Of that five-cup, exactly the start belongs to the subset. No other point needs to start anything. Write \(Z\) for the corresponding maximum if the subset also avoids five-cups.

The projective reduction, the bridge, the five-point deletion lemma and the incoming rank encoding below follow the ideas of Schroeder, Sections 2–5 and Appendices A–B. The greedy partition is the version used in Stage 1. All necessary arguments are included here. The terminal exclusion strengthens the type of terminal test in his Lemma 5.4(ii) by allowing five-cups throughout the core. The finite proof of the known restricted bound is new computation. No result or certificate from the companion archive, the Stage 1 files, or a Lean build is required as a black box.

## 2. Two finite lemmas and the two-direction argument

The following two exclusions are proved by the encodings and reverse unit propagation (RUP) certificates in Sections 5–6.

1. **B26.** There do not exist 26 restricted points.
2. **T24.** There do not exist 24 restricted points followed by four further points, all 28 forming a balanced set, with the last restricted point and the four later points a cup.

For T24 take 24 members of a hypothetical larger core including its last point, then the actual four later points. For B26 restrict to any 26. The avoidances pass to subsets. Thus \(B_7\le25\) and \(T\le23\).

Here is the counting argument. In a balanced set let \(A\) be all starts of five-cups and \(B\) all ends of five-caps. The sets are disjoint, since at a common vertex the joining turn would give a six-chain. If either is empty then B26 and color exchange give 25. For the main bound even the elementary 35 from the four by three down-set count suffices.

Suppose \(b=\min B<a=\max A\). Consider
\[
 L=\{v:v\le a,\ v\notin B\},\qquad
 R=\{v:v\ge b,\ v\notin A\}.
\]
The last point of \(L\) is \(a\) and no five-cap ends in \(L\). Thus \(|L|\le T\). Reverse order and exchange colors to obtain \(|R|\le T\), using the five-cap ending at \(b\). Their union covers the set. In the middle interval disjointness of \(A,B\) guarantees membership on at least one side. Hence the size is at most \(2T\). The same holds if this crossing occurs after exchanging the two colors.

Otherwise, for each color every five-chain start precedes every opposite-color five-chain end. Take the earlier of the first five-chain ends, choosing either color if tied. The points strictly before it contain no five-chain of either color. There are at most \(\binom{6}{3}=20\) of them by the down-set count in Section 5 with both maximum lengths four. The suffix including that end has no five-chain of the opposite color, because every such start had to be strictly earlier. Its first point ends the chosen five-chain. Reversing order and, if necessary, exchanging colors makes this a terminal set, so the suffix has size at most 23. This gives
\[
 C_7\le\max(35,2T,20+T)\le46.
\]
There is no assumption of equality in a 25+25 partition, or of any special orientation at the beginning of the set.

**A smaller sharp terminal lemma, with three final positions.** Here is an extension of the exclusion in Schroeder's Lemma 5.4(ii). If a 20-point prefix of a balanced set avoids both five-chains, **none of its last three points starts a five-chain of either color in the set**. In particular \(Z\le19\), by restricting to a putative core of 20 including its last point and the subsequent four points of its terminal cup.

All 20 shapes in the three by three incoming-rank rectangle of the prefix are occupied, by Section 5.1. Name eight of their owners by column heights
\[
 A=220,\ B=221,\ C=222,\ H=320,\ D=330,\ E=331,\ F=332,\ V=333.
\]
Containment forces the orders within \(ABCV,AHD,DEFV\), and \(V\) is the last point. The owner \(C\) has at least three successors, namely \(322,332,333\). Thus every one of the last three owners \(w\) is later than \(C\).

Suppose \(w,t_1,t_2,t_3,t_4\) is a five-cup. At most two of the \(t_i\) can be in the prefix, so \(V<t_3\). The labels of \(AB,BC\) are \((3,1),(3,2)\), since each difference adds just one cell. Each of these edges ends a four-cup, which cannot extend in the prefix. Thus \(ABCw\) is a cap. Likewise \(DE,EF,FV\) have labels \((3,1),(3,2),(3,3)\), so \(DEFV\) is a cap. The edges \(AH,HD\) have labels \((1,3),(2,3)\), so \(AHD\) is a cup.

Now \(Cwt_1\) is negative, since \(C\) cannot prepend to the five-cup. Also \(FVt_3\) is negative, since appending \(t_3,t_4\) to a four-cup ending with \(FV\) would make a six-cup. The five-caps \(ABCwt_1,DEFVt_3\) exclude opposite four-cups \(AHDt_1,Dt_1t_2t_3\). Here \(D<w\) because \(D\) has at least the three successors \(E,F,V\). Hence \(HDt_1,Dt_1t_2\) are both negative. Appending \(t_1,t_2\) to a four-cap ending in \(HD\) gives a six-cap, impossible. Exchanging colors treats five-caps. The integer example in Section 6 attains \(Z=19\). In particular any 20 starts of five-cups in a balanced set contain a five-cup among themselves. They cannot contain a five-cap by disjointness of starts and opposite ends.

This also lowers the noncrossing estimate above to **42**. If the prefix before the first five-chain end has size at most 19, add 23. If it has size 20, then every start of an opposite-color five-chain belongs to its first 17 positions, by the noncrossing assumption and the preceding lemma. The remaining suffix has no such five-chain, so B26 bounds it by 25.

### 2.1. A terminal point of either kind

We can strengthen the terminal statement. In a balanced set, a subset with no five-cap whose last point starts **either** kind of five-chain has at most 23 points. The constant 23 for this union of conditions is sharp by Section 6. The new case is a five-cap at the last point. For this case only we prove an upper bound and make no sharpness claim.

Suppose there are 24 points of the subset, keeping its last point \(w\) if necessary when trimming. Include four later points completing the five-cap at \(w\). Call a core vertex high if it ends a five-cup in the chosen core. The last point is not high, by the forbidden junction in a balanced set. The non-high vertices avoid both five-chains. Their last point starts a five-cap, so there are at most 19 by \(Z\) and color exchange. Thus at least five vertices are high.

If at least 12 are high, select the first 12 high points, four earlier witnesses of a five-cup to the first high point, and the five-cap starting at \(w\). The high points together with \(w\) avoid four-caps. A four-cap among them would start at a high point. The penultimate vertex of its incoming five-cup prepends to the cap, since otherwise the five-cup extends. This gives a five-cap in the core. Proof Y12 excludes this fixed order configuration. The cases of 5 through 11 high points are excluded by S5 through S11. This proves the terminal statement.

We will also bound the number of points that both start and end a five-cup in a balanced set. Call them through points of the cup color. At least 14 of them would give a selection of 14 such points, four earlier witnesses of a five-cup to the first and four later witnesses from the last. A four-cap among the 14 both prepends and appends a vertex using the incoming and outgoing cups. Both steps are available simultaneously, since the four-cap has distinct first and last edges. That would give a six-cap. The fixed-order proof I14 excludes this configuration, so there are at most 13 through points of either given color.

### 2.2. Four equalities forced by 46 points

Suppose \(K\) has size 46. Let \(U\) consist of the vertices that end neither five-chain and \(V\) of those that start neither. Write \(W=U\cap V\). Write \(P_c\) for the through points of color \(c\), where \(c\) is cup or cap. A point cannot end a five-chain of one color and start one of the opposite color. Thus \(P_+,P_-,U\setminus W,V\setminus W,W\) are disjoint and cover \(K\). Put \(e=|U|,\ s=|V|,\ w=|W|\), and \(p_c=|P_c|\). In particular
\[
 e+s+p_++p_-=46+w.
\]
There are at least 21 starts of each color by B26 applied to their complement. The points in \(U\) avoid both five-chains, so \(e\le20\) by the down-set count. Any start of color \(c\) outside \(U\) must lie in \(P_c\), hence \(p_c\ge1\) for each color.

The set \(U\cup P_c\) contains no five-chain of color \(-c\), because no vertex ends one. Remove the terminal run consisting only of elements of \(W\). The remaining set is nonempty since \(P_c\) is nonempty, and its last vertex starts some five-chain in \(K\). Thus its size is at most 23 by Section 2.1. In \(V\cup P_c\) no vertex starts a five-chain of color \(-c\). Apply the reversed statement after removing the initial run of elements of \(W\). If the two run lengths are \(a_c,b_c\), we have
\[
 e+p_c-a_c\le23,\qquad s+p_c-b_c\le23,\qquad a_c+b_c\le w .
\]
The two runs do not intersect, since every member of \(P_c\) is later than the initial run and earlier than the terminal one. Summing the first two inequalities over both colors, the left side is at least \(2(46+w)-2w=92\). Hence **all six inequalities are equalities**. In particular \(p_+=p_-=:x\), and each of the two terminal runs consists of the same last \(e+x-23\) elements of \(W\). The two initial runs likewise agree.

Let \(U_0\) be \(U\) minus the common terminal run, and \(V_0\) be \(V\) minus the common initial run. We have a disjoint partition
\[
 K=U_0\sqcup V_0\sqcup P_+\sqcup P_-,\qquad
 |U_0|=|V_0|=23-x,\qquad |P_+|=|P_-|=x,\qquad 3\le x\le13 .
\]
The lower bound uses \(|U_0|\le e\le20\) and the upper bound uses I14. Every point of \(W\) in \(U_0\) precedes all through points, and every point of \(W\) in \(V_0\) follows all through points.

For any \(p\in P_c\), the 24 vertices \(U_0\cup P_{-c}\cup\{p\}\) have a last point that starts some five-chain in \(K\). Indeed their only possible nonstarters are early members of \(W\). This forces a five-chain of color \(c\) inside the 24 vertices by Section 2.1. It must end at \(p\). Reversal supplies a five-chain of color \(c\) from \(p\) with all four other vertices in \(V_0\cup P_{-c}\). In particular no other through point of \(p\)'s own color is needed for either witness.

### 2.3. An opposite chain before the terminal point

For a hypothetical balanced set of 46 we now prove
\[
    7\le x\le13,\qquad
    |U|,|V|\le25-x\le18.
\]
The bounds \(e,s\le25-x\) follow directly from B26 on \(U\cup P_c\) and on \(V\cup P_c\). We prove the lower bound on \(x\) in two steps.

Choose the **last start of any five-chain** in \(K\) and name it \(a\). Exchange colors if necessary to make it a cup start. Set
\[
        L=U_0\cup P_+ .
\]
Then \(|L|=23\) and \(a\in L\), since all vertices starting a five-cup are in \(U_0\) or \(P_+\). Among points of \(L\) only early members of \(W\) start no five-chain, so \(a\) really is last in \(L\). No vertex of \(L\) ends a five-cap in \(K\). Every vertex outside \(L\) before \(a\) must end a five-cap with all four preceding witnesses in \(L\). Indeed, adding just that vertex to \(L\) violates T24 unless there is such a cap. Let \(d\) count these earlier vertices outside \(L\).

* If \(d\ge11\), these \(d\) vertices contain a four-cap. None starts a five-cup, since each ends a five-cap. A set avoiding five-cups and four-caps has at most \(\binom{5}{2}=10\) points by the down-set count. Choose four of the earlier vertices forming a cap, called the markers. Keep \(L\), the markers and four points completing a five-cup from \(a\). This is family M. The markers may be interleaved with \(L\).
* If \(d\le10\), the number of points strictly after \(a\) is \(46-23-d\ge13\). Keep \(L\) and 12 later points, including four completing a five-cup from \(a\). No five-cup starts among these 12 points. This is the late family, denoted L in the certificate names.

Let \(h\) denote the number of vertices of \(L\) ending a five-cup **within the selected set**, including any markers. Every such vertex belongs to \(P_+\), because no member of \(U_0\) ends a five-cup in all of \(K\). The other \(23-h\) vertices in \(L\) avoid both five-chains. Hence \(3\le h\le x\). Cases M3 through M6 and L3 through L6 in Section 5 exclude both families for \(3\le h\le6\). This proves \(x\ge7\).

Now all \(x\) members of \(P_-\) precede \(a\), since all start a five-cap and none can start a five-cup. They avoid four-cups by the same two extensions used for I14. Any seven of them must contain a four-cap, since a set with neither four-chain has at most \(\binom{4}{2}=6\) points. We can therefore **always** use M with markers that are through points, even when \(d\le10\). For any such four markers, \(7\le h\le x\).

More generally, in \(U_0\cup P_+\cup P_-\) every 24 vertices contain both kinds of five-chain, and every 20 vertices contain at least one kind. Since the low part now has size at most 16, either size forces inclusion of some through point, so the last point of the selection cannot belong to \(W\). Apply Section 2.1 and \(Z\), respectively. The analogous assertions hold replacing \(U_0\) by \(V_0\), by reversal. These are simultaneous consequences of a single hypothetical balanced set, with no assumption that the through points occupy an interval.

This argument also gives a two-sided ordering restriction. For either sign \(c\), if any opposite through point precedes the last point \(b\) of \(U_0\cup P_c\), then \(b\) starts a five-chain of color \(c\). Only the case \(b\in U_0\) needs proof. The first point of the 24 vertices \(V_0\cup P_{-c}\cup\{b\}\) ends a five-chain, since \(b\) is not first and all possible members of \(W\) among \(V_0\) are late. Apply the reversed terminal bound of Section 2.1 to force a five-chain of color \(c\) in this set. Only \(b\) can start it. Consequently one can choose as markers a four-cap in the first seven through points of whichever color reaches seven first, calling that color negative. The last marker then precedes the seventh positive through point, and the terminal core \(U_0\cup P_+\) still ends at a five-cup start.

The initial-interval assumption in the three-position result of Section 2 is essential. For example, take the 23 initial points of the common-tail example in Section 6 and the first four points of that tail. In this balanced example the points ending neither five-chain are exactly \(0,\ldots,16,18,20,25\) in zero-based order. Both 18 and 20 start a five-cup. The argument here does not apply the three-position result to such an interleaved subset.

## 3. From arbitrary points to two classes

Let \(S\) avoid a convex seven-set. For \(|S|\ge3\) translate and rotate a hull vertex \(o\) to the origin with the other points in \(y>0\). A strict support exists by taking a normal between the two adjacent outward normals. Map the other points to \((x/y,-1/y)\). Their abscissae are distinct by noncollinearity with the root. The homogeneous linear map \((x,y,1)\mapsto (x,-1,y)\) has determinant one and the row divisions are positive. Thus signs of ordered triples of nonroots are preserved. Convex position is determined by these signs, since the cyclic edges of a strictly convex polygon are exactly supporting edges around its vertices. In the converse direction a cycle of supporting edges forces each vertex to be extreme.

The undivided root becomes \((0,-1,0)\). Its determinant with two normalized nonroots of abscissae \(X_i<X_j\) is \(X_i-X_j<0\). A six-cap in the image would therefore make all triples of the seven **original** points, in the order root first and then cap order, negative. In that order every directed cycle edge has all other points on the same side, including the closing edge by cyclic permutation. This is impossible. The image \(Q\) avoids both six-caps and convex seven-sets. The cases \(|S|<3\) are automatic.

Process \(Q\) from right to left, keeping a point in \(K\) exactly when its addition to \(K\) preserves six-cup avoidance. Put the remaining points in \(R\). The set \(K\) is balanced. Each \(x\in R\) begins a six-cup whose other five points all belong to \(K\), since the new point is leftmost at its insertion. A cap ending at \(x\) extends one step to the right using the second vertex of that cup. The other sign would prepend its penultimate point to the six-cup. Thus \(R\) has no five-cap.

We give the precise bridge needed to verify the remaining junction condition. Suppose a five-cup \(F\) ends at \(s\), a six-cup \(P\) starts there with final three points \(v,u,t\), and a five-cap \(J\) starts with \(s,q\), where \(q\ne t\), all in \(Q\). Let \(f\) be the penultimate point of \(F\), and write \(J'=J\setminus\{s\}\) in order.

* If \((f,s,q)\) is a cap, prepend \(f\) to \(J\). Otherwise \(m(f,s)<m(s,q)\).
* If \(q<t\), a cup \((s,q,t)\) appends \(q,t\) to \(F\), and a cap \((s,q,t)\) makes a heptagon with \(P\).
* Now \(q>t\). If \(q\) is above line \(ut\), append it to \(P\). Otherwise \((u,t,q)\) is a cap. If \(t\) is below line \(sq\), then \(m(t,q)>m(s,q)>m(q,J_3)\), where \(J_3\) is the third point. Thus \(u,t,J'\) is a six-cap.
* It remains that \(t\) is above \(sq\). If \(u\) is above it too, then \(m(f,s)<m(s,q)<m(s,u)<m(u,t)\), so append \(u,t\) to \(F\). If \(u\) is below it and \(q\) is above \(vu\), replace \(t\) by \(q\) in \(P\), obtaining a six-cup opposite the cap \((s,t,q)\). In the remaining case \((v,u,q)\) is a cap and \(m(u,q)>m(s,q)>m(q,J_3)\), so \(v,u,J'\) is a six-cap.

All alternatives contradict the defining avoidances of \(Q\). When \(q<t\) and \((s,q,t)\) is a cap the point \(q\) cannot lie on the interior of \(P\) by the chord test. When \(q>t\) the whole of \(J'\) is later than \(P\). All points of \(F\) before the junction precede the new suffixes. Thus no hidden disjointness assumption is used.

If a point of \(R\) ends a five-cup and starts a four-cap there, extend the cap at its last point to a five-cap of \(Q\). Its second point still lies in \(R\), distinct from the endpoint in \(K\) of the six-cup retained at the junction. The bridge gives a contradiction. This proves \(|R|\le D_7\).

## 4. A stronger deletion bound in the actual partition

In any residual set let \(E\) consist of all six-cup ends. Every \(e\in E\) starts no three-cap there. Otherwise write the end of a six-cup as \(p,e\) and such a cap as \(e,u,v\). The triple \(p,e,u\) must be a cap to prevent a seven-cup. Hence \(p\) ends a five-cup and starts a four-cap. This is forbidden. We call such \(e\) a **right root**, so every triple starting there in the residual is a cup.

It follows that \(E\) is a cup when it has at least three points, so \(|E|\le6\). For a standalone residual, remove \(E\) if its size is at most five. In the remaining case write it as \(e_1<\cdots<e_6\). Any six-cup ending at \(e_2\) must start at \(e_1\). A later start allows prepending \(e_1\). With an earlier start \(x\), the triple \((x,e_1,e_2)\) must be a cup since a cap would give a heptagon with the six-cup from \(x\). This prepends \(x\) to the entire endpoint cup, impossible. Deleting \(E\setminus\{e_2\}\) therefore works. The remaining set is restricted since deletion cannot create any new chains. This recovers \(D_7\le B_7+5\le30\).

For the rest of this section work in the **actual greedy partition** of Section 3, with \(E\) computed in \(R\). There is much more information.

**Ambient exclusion.** Any \(e\in E\) starts no four-cap even in \(Q\). Otherwise the penultimate point \(p\) of its six-cup in \(R\) prepends to the cap, since the opposite turn makes a seven-cup. The point \(p\) ends a five-cup, starts this five-cap with second point \(e\in R\), and has its retained six-cup ending in \(K\). The bridge applies. Consequently the third-last point \(v\) of any six-cup of \(R\) cannot belong to \(E\). Indeed, write its final three points as \(v,u,t\), the first point as \(x\) and the retained six-cup at \(t\) as \(t,q,r,\ldots,w\). The turn \((v,u,q)\) must be negative. Otherwise replace \(t\) by \(q\) and use the opposite cap \((x,t,q)\), negative since \(x\) cannot prepend to the retained cup. Also \((u,q,r)\) must be negative. Otherwise replace \(t\) by \(u\) in the retained cup and use the opposite cap \((u,t,w)\), negative since \(w\) cannot append to the original cup. This gives a four-cap \(v,u,q,r\).

**The four-cup obstruction.** In a set without six-caps or convex heptagons, the following ordered configuration is impossible. The four displayed chains are six-cups, the sole extra turn \((y,u,z)\) is a cap, and all 24 vertices are distinct in the stated horizontal order
\[
 a<b<c<d<p<p_1<\cdots<p_5<e<y<y_1<\cdots<y_5<u<z<z_1<\cdots<z_5.
\]
\[
 (a,b,c,d,p,e),\quad(p,p_1,p_2,p_3,p_4,p_5),\quad
 (y,y_1,y_2,y_3,y_4,y_5),\quad(z,z_1,z_2,z_3,z_4,z_5).
\]

Here is a short derivation. Write a string of letters for the corresponding ordered chain or triple.

1. The turns \(bpp_2\) and \(dpp_4\) are negative, or one obtains seven-cups \(abpp_2p_3p_4p_5\) and \(abcdpp_4p_5\), respectively. Since \(bpe,dpe\) are positive, both \(pp_i e\), \(i=2,4\), are positive by the packet rule. The turns \(pe y\), \(pe y_5\) and \(p_4p_5 e\) are negative since the first or second cup cannot be extended. Thus \(p_i e y_5\) are negative for \(i=2,4\).
2. The cap \(pe y y_1\) exists since \(e\) cannot prepend to the third cup. For \(i=3,4\) this forces \(p_2 p_i y_1\) negative, or \(pp_1p_2p_i y_1\) is an opposite five-cup. Also \(p_2 y_1 y_2\) is negative, or \(p_2 y_1\ldots y_5\) is a six-cup opposite \(p_2 e y_5\). Hence \(p_2p_i y_2\) are negative for \(i=3,4\).
3. The cap \(yuz z_1\) exists since \(u\) cannot prepend to the fourth cup. Thus \(y_2y_3z_1\) is negative, or \(yy_1y_2y_3z_1\) is an opposite five-cup. The turn \(y_3y_4 z\) is negative by the opposite cap \(yuz\) and the potential six-cup \(yy_1y_2y_3y_4z\). Also \(y_3zz_1\) is negative by nonextension. Thus \(y_3y_4z_1\) is negative. The turn \(y_4 z_1 z_2\) is negative, or \(y_4z_1\ldots z_5\) is a six-cup opposite \(y_4y_5z_5\), the latter a cap by nonextension. It follows that \(y_3z_1z_2\) is negative.
4. For \(i=3,4\), the triple \(p_i y_2y_3\) must be positive, or \(p_2p_i y_2y_3z_1z_2\) is a six-cap. Hence both \(p_i y_2y_3y_4y_5\) are cups. Opposite four-caps \(p_3p_4e y_5\) and \(p_4p_5e y_5\) are excluded. Using steps 1–2, we obtain \(p_3p_4e\) and \(p_5 e y_5\) positive. As \(pe y_5\) is negative, \(pp_5e\) is negative by the packet rule. This is opposite the six-cup \(pp_1p_2p_3p_4e\), the final contradiction.

The short finite implication is rechecked separately in `r2_four.py`. Each deduction uses either the packet rule on three signs or a forbidden chain or polygon with only one turn still to determine.

**Application to final pairs.** If \(p,e\) are the last two points of a six-cup in \(R\), the entire retained six-cup from \(p\) ends **before** \(e\). Its end \(h\) lies in \(K\), hence differs from \(e\). If \(h>e\), then \(p,e,h\) is negative by nonextension but positive by the chord of the retained six-cup. Now suppose \(p,e\) and \(y,u\) are final pairs in \(R\), with \(e<y<u\) and some \(z\in R\) later than \(u\). The six-cup ending in \(p,e\), the retained cups at \(p,y,z\), and the negative turn \(y,u,z\) from nonextension give precisely the forbidden configuration. In particular with \(E=(e_1,\ldots,e_m)\), every six-cup to any \(e_j\), \(2\le j<m\), has penultimate point strictly before \(e_1\). Equality at \(e_1\) is impossible by its right-root property and nonextension to \(e_m\).

**The position immediately before an endpoint.** This gives a stronger spacing rule. If \(e\in E\) has immediate predecessor \(w\) in \(R\) and \(w\notin E\), then at least five members of \(K\) lie strictly between \(w\) and \(e\). Take a six-cup to \(e\) with penultimate vertex \(p\). If \(p<w\), then \((p,w,e)\) is positive. Otherwise \(m(p,w)>m(p,e)\), so replacing \(e\) by \(w\) gives a six-cup to \(w\). It follows that \(m(w,e)>m(p,e)\) in this case, and there is equality if \(p=w\). For any \(z>e\) in \(Q\), nonextension of the original cup gives \(m(p,e)>m(e,z)\). Hence \((w,e,z)\) is negative. The retained six-cup at \(w\) must end before \(e\), by the same chord test as above.

In fact the nonfinal endpoints form one consecutive block in the order of \(R\). For a nonfinal \(e\ne e_1\) whose predecessor \(w\) were ordinary, apply the four-cup obstruction with the first final pair ending at \(e_1\), then \(y=w,\ u=e,\ z=e_m\). The preceding paragraph supplies the spacing and the required negative turn. This also applies to the final endpoint if some member of \(R\) follows it.

**Three deletions suffice.** If \(m\le3\) delete \(E\). Suppose \(m\ge4\) and put \(a=e_1,b=e_2,c=e_3,d=e_4\). Any six-cup ending at \(e_j\), \(2\le j<m\), has start \(x\) and penultimate point \(y<a\). It also gives a six-cup to \(a\) by replacing its last point. Indeed \(y,e_j,e_m\) is negative, \(a,e_j,e_m\) positive, so \(y,a,e_j\) is negative by the packet rule. The slope \(m(y,a)\) exceeds \(m(y,e_j)\), and the preceding turn stays positive. The same replacement gives a six-cup to \(b\) when \(j>2\).

The chord of the cup to \(b\) makes \(x,a,b\) positive. Hence \(x,a,b,c,d\) is a five-cup. If any six-cup to \(a\) starts at \(x'<x\), its chord gives \(x',x,a\) positive. But \(x',x,a,b,c,d\) is then a six-cup with third-last point \(b\in E\), excluded above. Thus \(x\) is the minimum start of a six-cup to \(a\), the same point for every middle endpoint. Removing \(a,x,e_m\) works. In fact \(m\le4\), since otherwise \(x,a,b,c,d,e_5\) also violates the third-last exclusion. The case \(m=4\) does not assume any uniqueness for the end \(e_m\).

**The final endpoint when all three deletions are necessary.** In that case the last endpoint must be the last point of \(R\). Otherwise take \(z\in R\) after all the endpoints. There are at least three endpoints. For four endpoints the preceding cup \(x,a,b,c,d\) extends to \(z\) since \(c\) is a right root, a contradiction. For three, the four-cup obstruction now applies to both \(b\) and \(c\), using \(z\) instead of the last endpoint. For either target, the same replacements give cups to \(a,b\). Each such start \(x\) gives \(x,a,b,c,z\) a cup. As before any smaller start to \(a\) would extend it to a six-cup, impossible. Hence these cups to \(b,c\) have a common start. Removing it and \(a\) suffices, contrary to the hypothesis.

**Location of the remaining points.** With at least three endpoints, take a six-cup to \(b=e_2\). Its start \(x\) gives a cup \(x,a,b\), by the transfer just proved. The same holds for two endpoints when two deletions are necessary. Indeed then a cup to \(b\) avoids \(a\), and its start must be before \(a\) to avoid prepending the right root \(a\). The chord to \(b\) gives the desired turn. In either case all non-endpoints after \(b\) form a cap. A positive triple \(u,v,w\) among them would give a six-cup \(x,a,b,u,v,w\) by the right roots \(a,b\), making \(w\) an endpoint. There are therefore at most four such points. With three endpoints \(a,b,c\), two points \(u<v\) after \(c\) would give \(x,a,b,c,u,v\) a cup, impossible. With four endpoints \(a,b,c,d\) the last two are consecutive, since for \(c<u<d\) the cup \(x,a,b,c,u,d\) has a forbidden third-last point \(c\).

**There is no gap between three or more endpoints.** The previous arguments leave a possible gap between \(b\) and \(c\) when there are exactly three endpoints \(a,b,c\). Suppose there is one. Let \(y\) be the last rejected vertex before \(c\). Choose a six-cup to \(b\), with first vertex \(x\) and penultimate vertex \(p<a\). Its last point can be replaced by \(a\) as above. The retained cup at \(p\) finishes before \(a\) and the one at \(y\) finishes before \(c\). In addition \(x,a,b,y,c\) is a cup by the chord test and the right-root properties at \(a,b\).

Number the following 24 **selected** points from 0 to 23 in chronological order. Name \(x\) by 0, the next four points of the chosen cup by \(1,2,3,4=p\), the retained successors of \(p\) by \(5,\ldots,9\), and \(a,b,y\) by \(10,11,12\). Use \(13,\ldots,17\) for the retained successors of \(y\), \(18\) for \(c\), and \(19,\ldots,23\) for its retained successors. The spacing inequalities make these points distinct. In particular we have the following cups and the indicated negative turn
\[
  (0,1,2,3,4,j)\ (j=10,11),\quad (4,\ldots,9),\quad
  (12,\ldots,17),\quad (18,\ldots,23),\quad (0,10,11,12,18),
  \qquad -(12,18,19).
\]
The negative turn is the conclusion of the immediate-predecessor argument at \(c\).

Here are the forced turns, with signs in chronological order. The function `last_gap` in `r2_four.py` checks this derivation. When a cap excludes a cup with the same endpoints it forces the only undetermined turn of that candidate cup to be negative. The same test with the colors reversed forces a positive turn.

1. Nonextension gives negative turns \((0,18,19),(3,4,8),(3,11,12),(4,10,11),(4,10,12),(4,11,12),(4,11,17),(10,12,14),(11,12,15),(12,18,20),(16,17,18),(16,17,23),(17,18,19)\). For instance \((3,11,12)\) positive gives the seven-cup \((0,1,2,3,11,12,18)\). For \(j=19,20\), the three-cap \((12,18,j)\) excludes the six-cup \((12,13,14,15,16,j)\), forcing \((15,16,j)\) negative.
2. The packet on \((3,4,8,11)\) gives \((3,8,11),(4,8,11)\) positive. The packets on \((3,8,11,12),(4,8,11,17)\) then give \((8,11,12),(8,11,17)\) negative. The caps \((4,10,12,14),(4,11,12,15),(4,10,11),(16,17,23)\) force respectively \((6,7,14),(6,7,15),(7,8,11),(16,19,20)\) negative, using the candidate cups \((4,5,6,7,14),(4,5,6,7,15),(4,5,6,7,8,11),(16,19,20,21,22,23)\). Thus \((15,19,20)\) is negative by the packet rule.
3. The cap \((7,8,11,17)\) excludes the cup \((7,14,15,16,17)\), forcing \((7,14,15)\) negative. Excluding the six-caps \((6,7,15,16,19,20),(6,7,14,15,19,20)\) forces \((7,15,16),(14,15,19)\) positive. The cup \((7,15,16,17)\) now excludes the cap \((7,8,11,12,17)\), giving \((11,12,17)\) positive.
4. The cap \((0,18,19)\) excludes the cup \((0,10,11,12,17,19)\), so \((12,17,19)\) is negative. The cup \((12,13,14,15,19)\) excludes the cap \((12,17,18,19)\), so \((12,17,18)\) is positive. Nonextension of \((0,10,11,12,17,18)\) gives \((17,18,23)\) negative. The caps \((16,17,18,23),(17,18,23)\) exclude the cups \((16,20,21,22,23),(17,19,20,21,22,23)\), forcing \((16,20,21),(17,19,20)\) negative. Hence \((15,20,21)\) is negative by the packet on \((15,16,20,21)\).
5. Finally the cap \((12,17,19,20)\) excludes the five-cup \((12,13,14,15,20)\), giving \((14,15,20)\) negative. Now \((6,7,14,15,20,21)\) is a six-cap, impossible.

Thus if there are at least three endpoints they form a single consecutive block in \(R\). In particular when three deletions are necessary all the ordinary points come first. The last three rejected points are then all six-cup endpoints.

**At most two later ordinary points.** Suppose there are two endpoints \(A<B\), two deletions are necessary, and at least three ordinary rejected points \(R,S,T\) follow \(B\), in that order. Here the italic letters \(R,S,T\) temporarily name points. The final-pair argument applies to \(B\) since there is a later rejected point. Thus some six-cup \(X,P_1,P_2,P_3,P_4,B\) in the rejected set transfers to \(A\). Write \(Q_1,\ldots,Q_5\) for the retained successors of \(P_4\), all before \(A\). Write \(C_1,\ldots,C_5\) and \(D_1,\ldots,D_5\) for the retained successors of \(R\) and \(T\). The right-root properties give the cups \(XABRS,XABRT,XABST\), using the positive chord turn \(XAB\). Also \(RST\) is a cap, as shown above. We prove that these data are impossible.

Throughout, \(BRC_3\) is negative by the potential seven-cup \(XABRC_3C_4C_5\). The points \(T,C_3\) are different since they are rejected and retained respectively.

* If \(T<C_3\), then \(STC_4\) is positive. Otherwise \(RSTC_4\) is a cap opposite the five-cup \(RC_1C_2C_3C_4\). On \(BRT C_3\), the packet rule gives \(BTC_3\) negative. On \(BST C_4\) it gives \(BTC_4\) positive. Hence \(TC_3C_4\) is positive and \(XABSTC_4C_5\) is a seven-cup.
* Suppose \(C_3<T\). The turns \(P_3P_4Q_4,P_3BR,P_4AB,P_4AR,P_4BC_5,ARC_2,STD_1,STD_4\) are all negative by nonextension. For the second one use \(XP_1P_2P_3BRT\), for the sixth \(XARC_2C_3C_4C_5\) and for the last \(XABSTD_4D_5\). The packet on \(P_3P_4Q_4B\) forces \(P_3Q_4B,P_4Q_4B\) positive. Thus \(Q_4BR,Q_4BC_5\) are negative.

  The cap \(P_4ARC_2\) excludes the five-cup \(P_4Q_1Q_2Q_3C_2\), forcing \(Q_2Q_3C_2\) negative. The cap \(P_4AB\) likewise forces \(Q_3Q_4B\) negative, using the candidate six-cup \(P_4Q_1Q_2Q_3Q_4B\). The resulting cap \(Q_3Q_4BC_5\) precludes the cup \(Q_3C_2C_3C_4C_5\). Hence \(Q_3C_2C_3\) is negative. The two caps \(RSTD_1,RSTD_4\) preclude the cups \(RC_1C_2C_3D_1,RD_1D_2D_3D_4\), forcing \(C_2C_3D_1,RD_1D_2\) negative.

  Now \(RC_3D_1\) is positive, since otherwise \(Q_3Q_4BRC_3D_1\) is a six-cap. The packet on \(RC_3D_1D_2\) gives \(C_3D_1D_2\) negative. This produces the six-cap \(Q_2Q_3C_2C_3D_1D_2\).

No relative position of \(S\) among the \(C_i\) is assumed. The two retained tails may overlap. Only comparisons entailed by the given orders and the split at \(C_3,T\) are used. The routine `three_trailing` checks these comparisons and deductions directly. Thus in the two-endpoint, two-deletion case at most two points of the rejected set follow its final endpoint.

**A hull refinement.** Suppose some \(v\in Q\) ends a three-cap, starts a three-cap and lies on the upper hull of \(Q\). Any six-cup wholly in \(R\) must then contain \(v\). In fact, for the cap ending at \(v\), write \(i,j,v\), and for the one starting there write \(v,k,l\). Every triple of \(Q\) with \(v\) in the middle is negative by the upper hull property. A start \(x>v\) would end the four-cap \(i,j,v,x\). This cannot happen. Joining that cap to the six-cup in \(R\) would give a seven-cup or a five-cap in \(Q\) ending at a member of \(R\), and any such five-cap extends using that member's retained six-cup. An end \(e<v\) would start the four-cap \(e,v,k,l\), excluded above. A six-cup spanning \(v\) strictly is ruled out by the chord test. These conclusions require no assumption that \(v\) itself is in \(R\).

In particular, when \(S\) has six hull vertices the five other hull vertices in \(Q\) are a five-cap along its upper boundary. To see this, list the hull clockwise starting at the root. The remaining hull vertices occur in increasing projected order by the determinant formula in Section 3, and each edge between consecutive ones supports the remaining set from above. The middle of the five has the required two caps. Thus in this case a single deletion suffices, improving the contribution of \(R\) to at most \(T+1=24\) by the next lemma.

**The core after deletion and a truncation lemma.** Write \(W\) for what remains. It has no five-cap and no six-cup. When nonempty let \(x=\max W\), and take its retained six-cup \(x,q_1,q_2,q_3,q_4,q_5\). We show that
\[
 W\cup\{q_1,q_2,q_3,q_4\}
\]
is balanced. It is contained in \(Q\), hence avoids six-caps and convex heptagons. Any six-cup must end at some \(q_j\) with \(1\le j\le4\). Let \(p\) be its penultimate point. Since \(q_5\) cannot append to form a seven-cup, \(m(p,q_j)>m(q_j,q_5)\). In particular \(p\) is neither \(x\) nor one of the \(q_i\), by the retained cup. Thus \(p<x\). Now
\[
 m(p,q_j)>m(q_j,q_5)>m(x,q_j)
\]
implies \(m(p,x)>m(p,q_j)\) by the weighted mean identity. Replacing \(q_j\) by \(x\) gives a six-cup in \(W\), impossible. Its first five points all belong to \(W\) since they lie at or before \(p\).

The five-cup \(x,q_1,q_2,q_3,q_4\) therefore witnesses the terminal condition, giving \(|W|\le T\le23\), also true when empty. This argument uses no further junction assumption. Consequently \(|R|\le26\) and
\[
 |S|=1+|K|+|R|\le1+46+26=73.
\]
At this stage the forcing threshold is 74. Section 4.1 eliminates the remaining two sizes.

**The last two points suffice, even for an ambient cup.** There is a strengthening useful for testing the remaining equality cases. Let \(E^*\) consist of points of \(R\) that end a six-cup of \(Q\) whose penultimate point belongs to \(R\). Its earlier four points may be anywhere in \(Q\). A set \(D\subset Q\) of size at most three meets every such cup.

Indeed each \(e\in E^*\) still starts no four-cap in \(Q\). Its penultimate point belongs to \(R\) and ends a five-cup in \(Q\), which is all the bridge required. In particular \(e\) is a right root on \(R\), since a three-cap on \(R\) would extend to a four-cap in \(Q\). The third-last exclusion holds even for any six-cup of \(Q\) ending in \(R\), with the conclusion that its third-last point starts a four-cap in \(Q\). The replacement proof only used a retained cup at its end. Also the spacing for a final pair and the four-cup obstruction use membership in \(R\) only for the two final pairs and the later vertex. Consequently if \(|E^*|\ge4\), the same transfer proof, with \(a,b,c,d\) now its first four points, gives a common start \(x\) of every such cup to any middle endpoint. The replacements keep the penultimate point in \(R\). The chord argument comparing two starts does not require either start to belong to \(R\). The same proof gives \(|E^*|\le4\). Take \(D\) to be \(a,x\) and the last endpoint, or all of \(E^*\) when it has at most three elements.

If the internal cups require three deletions then \(E^*=E\). Otherwise \(E\) has size three and \(E^*\) size four. The three internal endpoints are consecutive and final in \(R\), so the additional endpoint is first. Both of the first two internal endpoints would have all their cups starting at that same \(x\). It belongs to \(R\) because these cups include internal ones. Removing \(x\) and the final endpoint suffices internally, a contradiction.

Let \(L_0\) consist of the points of \(Q\) ending neither a five-cup nor a five-cap in \(Q\). Then
\[
 |R\cup L_0|\le28,\qquad
 |R\cup P_0|\le26
\]
for **every initial interval** \(P_0\) containing no five-chain of either color. In fact \((R\cup L_0)\setminus D\) contains no five-cap, since no point of \(R\) ends one in \(Q\). The last two points of any six-cup there would both have to be in \(R\), since each ends a five-cup. This would contradict the choice of \(D\). B26 gives the first inequality. Write \(w=\max(R\setminus D)\) when defined. The subset consisting of \(R\setminus D\) and all of \(L_0\setminus D\) before \(w\) has size at most 23 by the truncation lemma. It uses only the actual retained cup at \(w\). Now \(P_0\subseteq L_0\). If \(w\) is later than \(P_0\), add back at most three deletions to obtain the second bound. Otherwise \(R\setminus D\subseteq P_0\), and \(|P_0|\le20\) suffices, including when \(w\) is undefined.

All statements also hold in the reversed order for the partition recomputed in that order. Reversing a greedy run need not produce the same two classes.

### 4.1. Ruling out 25 rejections

Assume 25 rejected points exist and use exactly 25 of them as \(X\). We keep \(K\) and their retained cups unchanged. All assertions in Section 4 through the truncation lemma apply with \(X\) in place of \(R\). They only use rejection, actual retained cups to the right, and the forbidden configurations in \(Q\). In particular any one deletion still leaves some six-cup, by the truncation lemma and T24. There are two, three or four different ends of six-cups of \(X\). We reduce to two cases.

* **F.** There are exactly two endpoints \(a<b\), with \(b\) final in \(X\). Remove \(a\), leaving 24 points. There is still a six-cup, and it can only end at \(b\). Call its endpoint \(e\), and let \(W\) be the preceding 23 points of this selection.
* **J.** In all other cases there are at least 21 points of \(X\) strictly before its first endpoint \(a\). Indeed, for two endpoints with a later point they are consecutive and there are at most two later points. For three they are consecutive with at most one later point, and for four they are the final four points. In this case let \(b\) be the second endpoint. There is a rejected point \(z\) later than \(b\), possibly another endpoint. Choose any such \(z\). A six-cup to \(b\) has all five predecessors before \(a\) by the final-pair argument, and transfers to \(a\). Choose 21 points \(W\) before \(a\), including those five and the last point of \(X\) before \(a\).

In either case \(W\) contains no six-cup. Call a point of \(W\) **high** if it ends a five-cup in \(W\), and let \(h\) be the number of these points. The other points contain no five-chain of either color. There are at most 20 of them. Thus \(h\ge3\) for F and \(h\ge1\) for J.

We have obtained one of the following selections in the displayed order, where \(w=\max W\).
\[
\begin{array}{ll}
\mathrm{F}& W,\ q_1,\ldots,q_5,\ e,\ t_1,\ldots,t_5,\\
\mathrm{J}& W,\ q_1,\ldots,q_5,\ a,b,z,\ t_1,\ldots,t_5.
\end{array}
\]
The two five-element blocks are from the actual retained cups of \(w\) and of \(e\) or \(z\), respectively. The first block finishes strictly before \(e\) or \(a\) by the spacing lemma, applied to the selection in F. The special endpoints are \(e\) in F and \(a,b\) in J. No endpoint status is assumed for \(z\).

**An upper bound on the number of high points.** In F suppose \(h\ge12\), and in J suppose \(h\ge10\). Choose 12 or 10 high points respectively, including the last high point \(v\), and include four earlier witnesses in \(W\) of a five-cup to the first of the chosen high points. Denote the first special endpoint by \(f\). The penultimate vertex \(p\) of the chosen cup to \(f\), using the transfer for J, is high, so \(p\le v\). If \(p<v\) then \(p,v,f\) is positive, since otherwise replacing \(f\) by \(v\) gives a six-cup in \(W\). Thus \(m(v,f)\ge m(p,f)>m(f,u)\) for every \(u>f\) in \(Q\), by nonextension. The retained cup at \(v\) finishes before \(f\) by the chord test. Retain its five successors instead of the block at \(w\), and keep the special endpoints, \(z\) if present, and the block \(t_1,\ldots,t_5\). Both cases now use 27 points. The fixed-order proofs H12 and K10 in Section 5 exclude these configurations. The other chosen high points need not keep their own earlier witnesses.

**The remaining cases.** For F the certificates F3 through F11 cover \(3\le h\le11\). For J the certificates J1 through J9 cover \(1\le h\le9\). They use the full selections in the display and do not assume any order among the points of \(W\) beyond the necessary conditions proved in Section 5. This exhausts the possibilities. Consequently
\[
 |R|\le24,\qquad |S|=1+|K|+|R|\le1+46+24=71,\qquad ES(7)\le72 .
\]

### 4.2. A restriction across arbitrary cuts

We can also count across the two classes without requiring a particular greedy order. In \(Q\), let \(A\) be **all** six-cup starts. Let \(J\) consist of all five-cup starts that do not start a six-cup. In particular \(R\subseteq A\) and \(J\subseteq K\). It would be unjustified to assume \(A=R\).

In \(A\cup J\) every five-cap has penultimate point in \(A\) and last point in \(J\). In fact if the last point is \(j\) and the preceding point is \(p\), take a five-cup starting at \(j\) in \(Q\). A negative joining turn gives a six-cap, so \(p\) prepends to make a six-cup. Also \(j\) cannot start a six-cup since it ends a five-cap.

Take any cut in the horizontal order, including either extreme. Let \(J_{\mathrm{left}}\) be all members of \(J\) on the left. Let \(N\) be **any** subset of \(A\) on the right with no six-cup. Then
\[
        |J_{\mathrm{left}}|+|N|\le23 .
\]
The union has no five-cap by the order of the required final pair. Any six-cup would have to start in \(N\), so would lie wholly there. If \(N\) is nonempty the union's last point starts a six-cup wholly to its right except for the start. Apply the truncation lemma. If \(N\) is empty and \(J_{\mathrm{left}}\) is nonempty, use a five-cup at its last point. Adding the four successors keeps the set balanced because none of the original points starts a six-cup in \(Q\), and four new points alone cannot make one. T24 applies. In particular \(|J|\le23\), and
\[
  |J_{\mathrm{left}}|+|A_{\mathrm{right}}\cap K|\le23
\]
for the actual greedy partition. The reflected inequalities hold as well, with the roles recomputed in that order. This is a joint restriction and is not added as a separate saving in the numerical bound.

### 4.3. A bound on five-cup ends in the full projection

Here the earlier witnesses of a five-cup need not be rejected. Write \(F\) for the vertices ending a five-cup in **all of \(Q\)**, and \(H=F\cap R\). We have
\[
             |H|\le13 .
\]
This finite lemma is Q14. Its proof is given in Section 5. All subsequent counting in this section is independent of the standalone residual bound.

There is a sharper version when \(E^*\ne\varnothing\):
\[
                    |H|\le12 .
\]
Suppose instead that \(|H|=13\). Let \(a\) be the first member of \(E^*\), and take a six-cup to \(a\) in \(Q\) with final three points \(u,p,a\), where \(p\) is rejected. Then \(p\in H\), and also \(a\in H\). Write \(j\) for the number of members of \(H\) before \(a\), so \(1\le j\le12\), and let \(v\) be the last such member. If \(p<v\) then \(p,v,a\) is positive or \(v\) can replace \(a\) and belongs to \(E^*\), a contradiction. Thus
\[
 m(v,a)\ge m(p,a)>m(a,z)\qquad(z>a,\ z\in Q).
\]
The right inequality follows from nonextension. Therefore the retained cup at \(v\) finishes before \(a\). A later end would require a positive turn through \(v,a\) to that end by the chord test. The end cannot equal \(a\), since it is retained.

Select all of \(H\) and four earlier witnesses in \(Q\) of a five-cup to its first member. Insert the five retained successors of \(v\) just before \(a\) in this selection. Also keep five retained successors of the last member of \(H\), at the end. This gives 27 points in a specified order. For \(j\ne6\) use certificate N\(j\) in Section 5.8. For \(j=6\) we also remember the predecessor \(u\). If it is among the ten selected points at or before \(v\), use N6. Otherwise insert it in its actual place. It is before \(p\le v\), so the number \(s\) of those ten points strictly before it ranges from zero to nine. Use N\(13+s\). The extra point and the initial four witnesses have no prescribed rejection status. This covers all orders, including an extra point preceding the four witnesses.

In particular \(E^*\) must be nonempty if \(|R|\ge24\), since otherwise truncation and T24 give \(|R|\le23\). When \(E^*=\varnothing\) the argument of Section 4 with \(D=\varnothing\) gives \(|R\cup L_0|\le25\) and \(|R\cup P_0|\le23\). For example, if \(|R|=23\) in this case, the first four points of \(Q\) must all be rejected.

This has a consequence for the interaction of \(K\) and \(R\). Put \(n=|Q|\) and \(Y=F\cap K\). The complement of \(F\) avoids five-cups and six-caps, so B26 after color exchange gives
\[
              |Y|\ge n-25-13=n-38 .
\]
There are at most 23 points ending a five-cup of \(K\). Indeed, no such point starts a five-cap in \(K\), and the first one ends a five-cup there. Use the reversed terminal bound. It follows that **at least \(n-61\) retained vertices end a five-cup in \(Q\) but not in \(K\)**. Every such cup must contain a rejected point.

There are also at least \(n-63\) pairwise disjoint ordered pairs \(i,j\) of points of \(Y\) with the following simultaneous properties.

1. They are the first two points of a five-cap in \(Y\).
2. They are the last two points of a six-cup in \(Q\). At least one of the first four points of that cup belongs to \(R\).
3. Every earlier point makes a positive turn into \(i,j\). Every later point makes a negative turn out of \(i,j\).

In fact take the graph of all first pairs in item 1. The positive turns in item 3 are forced by the ban on six-caps. In particular a five-cup to \(i\) in \(Q\) extends to \(j\). It cannot be entirely retained, and the extension cannot continue to any later point, proving the remaining properties.

The first endpoints in this graph start five-caps and the second endpoints end six-cups, so they are disjoint classes. Removing any vertex cover leaves a subset of \(K\) without five-caps, of size at most 25 by B26. Therefore a maximum matching has size at least \(|Y|-25\). For completeness, from unmatched first endpoints in a maximum matching follow unmatched edges to the second side and matched edges back. Every reached second endpoint is matched, or reversing a path increases the matching. The unreached first endpoints and reached second endpoints cover every edge. Each matched pair contributes exactly once and no unmatched vertex contributes. This proves the claimed matching estimate without invoking an optimization oracle.

These are restrictions on simultaneous near-maxima. For example, 69 points in the projection would require at least eight retained vertices of the first kind and at least six disjoint pairs of the second kind. The two counts may overlap. If \(E^*\ne\varnothing\), the respective lower bounds improve to \(n-60\) and \(n-62\), since then \(|Y|\ge n-37\).

## 5. Why a counterexample satisfies every generated clause

The proof is one-way. We describe one simultaneous truth assignment for **any** hypothetical selection. The finite contradiction rules out even these necessary conditions. It would be harmless for the formula to admit some additional abstract models. We never need to realize a model as coordinates or assume that a fixed list of abscissae covers all order types.

### 5.1. Ranks and states

Use \(+\) for cups and \(-\) for caps. Work on the entire selected set (core and any tail). For \(i<j\), let \(I_c(i,j)\) be the longest length minus one of a chain of color \(c\) ending at that **exact pair** and \(O_c(i,j)\) the analogous length minus one starting with it. Both are at least one. On a triple \(i<j<k\) of color \(c\),
\[
 I_c(i,j)< I_c(j,k),\qquad O_c(i,j)>O_c(j,k).
\]
Indeed one can append or prepend at the specified turn. If maximum allowed length is \(M_c\), both ranks are at most \(M_c-1\). Gluing actual maximizing chains at the shared pair gives \(I_c(i,j)+O_c(i,j)\le M_c\), because witnessing vertex counts add with two overlaps. The pairs \((M_+,M_-)\) are \((5,4),(5,5)\) for B and T respectively. Incoming ranks at core points use only core points, since the tail is later. Their maxima are bounded by 4 and 3.

Define \(D(i,j)=(I_+(i,j),I_-(i,j))\) and the set of cells
\[
 F(j)=\{(a,b)\in\mathbb Z_{>0}^2 : (a,b)\le D(i,j)\text{ coordinatewise for some }i<j\}.
\]
This is a down-set. A cell of it forces all coordinatewise smaller positive cells. For \(i<j\) the label \(D(i,j)\) is in \(F(j)\setminus F(i)\). Otherwise some \(h<i\) has \(D(h,i)\ge D(i,j)\) and the color of \(h,i,j\) contradicts strict growth. This proves injectivity and forces inclusion order among comparable occupied states. If both allowed lengths are four the states lie in a 3 by 3 rectangle. In general a down-set in an \(r\) by \(s\) rectangle is a nonincreasing list of \(r\) column heights in \(0,\ldots,s\), so there are \(\binom{r+s}{r}\) by counting multisets. In particular there are 20 in the former case and 35 for the 4 by 3 core.

The checker generates all 35 core shapes sorted by area and then tuple. Each is a **name** for its one possible owner. Names of the extra four tail points follow in actual order. The catalogue index does not order incomparable owners. A named edge is live exactly when both points occur and the first precedes the second. Every nonconstant Boolean is assigned a fresh positive integer for its semantic key by `Formula.var`. Negative integers are negated literals. A dedicated true variable has a unit clause. Tautologies involving it are omitted, and its negation can be dropped.

### 5.2. Source families in generator order

* **Activation.** Make exactly the occupied shapes active. All tail points are active. The first core point has empty shape, the second the single cell. At the third, one color reaches rank two and the other only one, giving one of the two area-two shapes. These are precisely indices 0, 1 and one of 2, 3. No assumption is made on the sign of that first triple. The cardinality flags count active names in catalogue prefixes. Flag \((i,k)\) means the first \(i+1\) names have at least \(k\) active. With preceding flags \(b_k\), activation \(x\), the defining equation is \(y_k=b_k\lor(b_{k-1}\land x)\). Its four implications are the two sufficient conditions and the two necessary clauses \(\neg y_k\lor b_k\lor b_{k-1}\), \(\neg y_k\lor b_k\lor x\). The zeroth threshold is true, unattainable thresholds are false. The last row enforces the lower and upper bounds. The index used in the name of the counter only distinguishes counters.
* **Order and labels.** Comparable shapes and tail order force the indicated order, since area sorting puts a strict subset first. For incomparable shapes choose the actual order if active and any value otherwise. The live flag is equivalent to the two activations and their order. Live edges satisfy transitivity. On a live edge the allowed cells are the destination shape minus the source shape. For a tail destination the full rectangle \([M_+-1]\times[M_--1]\) is used instead, with no subtraction if the source also belongs to the tail. This only relaxes the label restriction. An empty difference precludes the edge.
* **Signs and last point.** One variable for each unordered triple records a positive turn in actual chronological order. It may be arbitrary on absent triples. A last-owner flag identifies the true last core point, which is active with no outgoing live edge to the core. At least one such flag is required. All triples within the tail and those with this last point followed by two tail points are positive. They belong to the same actual cup.
* **Incoming thresholds and corners.** A threshold for color \(c\) and level \(r\) asserts a live edge with \(I_c\ge r\). Thresholds outside the possible values are false or equal to the live flag, and crossing a missing value leaves the next higher threshold unchanged. Nesting clauses are immediate. For each live edge choose the one true label \(D\), setting all others false. Its two coordinates meet the indicated thresholds and fail both successor thresholds. Every live edge must choose a label. Every maximal cell of an occupied core shape has an attaining incoming edge, since a generator dominating the cell would otherwise be strictly larger in the shape. These cells are exactly the positive columns where the height drops at the next column, with an implicit final zero. No attainment is required at an unknown tail shape.
* **Outgoing thresholds.** Interpret these as live edges with \(O_c\ge r\), false at \(r=M_c\) and equal to the live flag at 1. Nesting and the clauses forbidding an incoming threshold at \(M_c+1-r\) follow from gluing.
* **Growth and slope comparison.** On each active chronological triple of color \(c\) the two growth inequalities give the threshold clauses. Also \(I_c(i,k)\ge I_c(i,j)\) and \(I_{-c}(i,k)\le I_{-c}(i,j)\). For a positive triple \(m(i,j)<m(i,k)\), so every positive predecessor turn into \((i,j)\) works into \((i,k)\), and every negative predecessor turn into \((i,k)\) works into \((i,j)\). Negation covers the other color. Rank one needs no predecessor. The packet rule also gives these comparisons.
* **Actual witnesses.** For an incoming core threshold at \(r+1\ge2\), use a predecessor \(i\) of the pair \(j,k\) with \(I_c(i,j)\ge r\) and turn of color \(c\). It exists by dropping the last vertex of a witnessing path, and the witness flag implies the edge, turn and preceding threshold together. The reverse-attainment clause says at least one such flag holds. No witness is omitted by discarding impossible edges, false thresholds or unrealizable levels. All predecessors of a core vertex in the selection are in the core. Outgoing successor attainment is used only in B, where there is no tail. In T, an outgoing core witness might use the tail.
* **Paths and polygons.** \(P_c(i,j,k)\) means there is a four-chain with first vertex \(i\) and final pair \(j,k\). It implies the first edge \(i<j\) is live, the incoming rank at \(j,k\) is at least three, and \(i,j,k\) has color \(c\) by heredity. It implies a four-chain summary with endpoints \(i,k\). Any two consecutive turns of that color on \(i,j,k,l\) give \(P_c(i,k,l)\). Extending \(P_c(i,j,k)\) by \(l\) excludes an opposite four-chain from \(i\) to \(l\). This is the five-plus-four contradiction. The guards checking possible ranks before generating some implications only omit clauses.
* **Packets.** For every four-name group the recursive enumeration tries each possible first element that has no forced predecessor left in the group. Recurse on the remainder. Thus every actual order is included. Each clause is guarded by the three live consecutive edges. For every three packet positions in order it forbids the two alternating sign patterns as proved in Section 1. The path implications use these same live edges, or a path flag already implying its three active owners and their order.

Unused Boolean flags can be interpreted by their full stated meanings, even if a particular implication in the reverse direction has been omitted. This assignment works for the entire source, so it also works for any retained subformula.

### 5.3. A separate direct bound for standalone residuals

**D29.** No residual of size 29 exists. This part reuses B26 but neither T24 nor the greedy hypotheses. It is an independent improvement to \(D_7\le28\). The main heptagon bound uses a stronger argument for the particular greedy partition.

Suppose a residual has 29 vertices. No three points hit all six-cups, since deleting them would leave 26 restricted vertices. Consequently there are at least four distinct actual starts of six-cups, at least four distinct second vertices and at least four distinct endpoints. Each of these three sets separately meets every six-cup. They need not be disjoint.

**Mixed ranks.** Here \(M_+=6,M_-=4\). Use
\[
 X(i,j)=I_+(i,j),\qquad Y(i,j)=4-O_-(i,j).
\]
On a positive turn \(X\) grows, on a negative turn \(Y\) grows. Section 5.1 therefore works with these two coordinates on a five by three rectangle. If \(X(i,j)=5\) then \(i\) ends a five-cup. By the residual assumption it starts no four-cap, so \(Y(i,j)\ge2\). The pair label \((5,1)\) never occurs. The *down-set* may contain that cell, but its last column cannot have height exactly one. This leaves 41 shapes. Precisely six have width five. They are the sequences with any number from zero to five initial threes and all other entries two. They are totally ordered by inclusion. Their active owners are exactly \(E\) in order.

**Start and penultimate constraints.** If \(i\) starts a six-cup and its second vertex is \(j\), every earlier \(h\) makes \(h,i,j\) a cap, since the other turn would prepend \(h\) to the cup. Then \(O_-(h,i)\ge2\) and \(Y(h,i)\le2\). Thus the first column of \(F(i)\) has height at most two, also true when \(i\) is the very first vertex.

Suppose that \(p,e\) is a final pair of a six-cup and there is any later vertex \(z\). Nonextension gives \(p,e,z\) a cap. In particular \(p\notin E\) by the right-root property. It ends a five-cup, so it has width exactly four, and \(O_-(p,e)\ge2\). This forces \(Y(p,e)\le2\), in fact equality by the junction condition. At least three distinct such \(p\) must exist. Otherwise deleting those at most two vertices and the last vertex of the whole set would suffice. This argument also covers the case when the last six-cup endpoint is earlier than the last point.

**Additional clauses.** As in Section 5.2 all active names use their actual order. Only the empty shape is forced initially, and any edge from it has \(X=1\). The symbol called incoming for the negative color now denotes the threshold on \(Y\). The extra implication on each live edge at outgoing cap level \(r\) enforces \(O_-\ge r\) or \(Y\ge5-r\). Together with incompatibility this is exact. Width at least four forbids outgoing cap rank three, and width five forbids rank two by the right-root property. Predecessor attainment is used for \(X\), successor attainment for \(O_-\). Slope comparison at the left endpoint gives \(X(i,j)\le X(i,k)\) on a positive \(i,j,k\), with the inequality reversed on a negative triple. At the right endpoint, a negative turn gives \(m(i,k)>m(j,k)\), so any cap continuation of \(j,k\) works after \(i,k\). Thus \(Y(i,k)\le Y(j,k)\), with reversal on a positive triple. A four-cap ending on \(j,k\) forces \(Y(j,k)=3\), since no further cap step is possible. This justifies the use of the mixed threshold even for the four-cap path flag.

The flag for a five-cup with first vertex \(i\) and last pair \(j,k\) is used only when \(k\) has width at least four. It follows by extending a four-cup. Its extension to a six-cup with endpoints \(i,l\) is used only when \(l\) has width five. All intermediate vertices give positive turns with \(i,l\), since an opposite three-cap yields seven convex points. The rank guards again only discard implications.

Assign the start flag for \(i\) by taking the disjunction of \(O_+(i,j)\ge5\) over all later \(j\). Exchange the two positions of the edge to obtain the second-vertex flag. The penultimate flag for a width-four owner \(p\) is the disjunction over endpoint owners \(e\) of
\[
 (X(p,e)\ge5)\ \land\ (O_-(p,e)\ge2).
\]
Here and throughout the formula a threshold on an absent or reversed edge is false. Auxiliary conjunction variables use the three clauses expressing equivalence to the two inputs, with direct simplification for constants. These three flag families have the lower bounds just proved. Although some outgoing cup thresholds are only constrained in one direction, the exact ranks simultaneously realize all flags and inequalities. No assertion about a minimum matching is required. This completes the assignment for D29. Its RUP proof rules out that assignment, hence any 29-point residual. A larger residual restricts to 29 and inherits the avoidances.

### 5.4. The fixed-order proofs H12 and K10

The order in Section 4.1 starts with four witnesses and 12 or 10 high points, then five retained points, then the block consisting of \(e\) or of \(a,b,z\), then five more retained points. Use their actual signs. The first five, the last high point with the next five, and the last rejected point with the last five are cups. In J the triple \(a,b,z\) is positive by the right-root property.

Use \(I_+\) computed in this selection. Use \(I_-,O_+,O_-\) in the ambient \(Q\). Restricting an incoming rank can only decrease it, so the shared-pair bounds with maximum lengths six and five remain true. Each same-direction comparison or extension uses a common set of vertices. For a turn of color \(c\), the rank of the pair from the first to the last vertex is at least the incoming \(c\)-rank of the first edge, and its outgoing \(c\)-rank is at least that of the last edge. Both comparisons reverse on a turn of the other color. These are slope comparisons at a fixed left or right endpoint, as in Section 5.3.

* No six-cup ends within the initial 16 or 14 points of the selection. No rejected point ends a five-cap even in \(Q\). Any edge into a rejected point starts a cap of at least three points, using its retained cup.
* From a six-cup endpoint no four-cap can start, and every outgoing edge ends a three-cap by nonextension of the incoming six-cup.
* An edge from a high point to a later ordinary point ends a three-cap. Otherwise a five-cup in \(W\) to the high point would extend to a six-cup in \(W\). An edge from a high point to a later rejected point cannot start a five-cap in \(Q\) by the bridge. Its second point is rejected and the retained six-cup at the high point ends at a retained point.

Every threshold used in these rules therefore has the stated truth value even if its witness is omitted. There are no reverse attainment requirements. Four-chain flags have the stated start and last pair, and an endpoint-pair flag also records their existence without specifying the penultimate point. Use five-cup and six-cup flags with the last pair or just the endpoints respectively. Set them by existence in the selection. The packet, opposite-chain and six-cup chord tests are exactly those already justified. Each fixed-order proof checks a contradiction using only these necessary conditions.

### 5.5. The ordered cases F3 through F11 and J1 through J9

The value after F or J is \(h\), fixed for the whole formula. Index the ordinary points of \(W\) that are not high by the 20 possible incoming shapes in the three by three rectangle. Use both incoming ranks on the full selection. All predecessors of an ordinary vertex are still ordinary. Name the \(h\) high points separately in order, then the five retained \(q_i\), the block \(e\) or \(a,b,z\), and the five retained \(t_i\), in order. There are exactly \(|W|-h\) occupied low names. The first three points are low. As before the empty and single-cell shapes occur and at least one of the two size-two shapes occurs. A high point cannot precede a low point of height at most one since every edge from a high point to another ordinary vertex has incoming cap rank at least two. Together with containment for the low shapes these are all fixed orders except the named chronological blocks. The free comparisons are decided by the actual order.

The final ordinary owner \(w\) is named by a last-point flag. The clauses for \(w\) impose the turn signs of its retained cup and the negative turns \(w,f,u\) for all selected points \(u>f\) after the first special endpoint \(f\), proved by spacing. In J the right root gives the cup \(a,b,z\). The last rejected point and its five retained successors form a cup. No six of the ten retained points form a cup since all belong to \(K\). When \(|W|-h=20\), the last ordinary point cannot be low. Otherwise truncation with the first four \(q_i\) would make these 20 low points an instance excluded by \(Z\le19\).

**Incoming ranks.** An edge enters the prescribed shape at a low point. At a high point the domain is the whole four by three rectangle, and a cup rank of four is required on some incoming edge. At a special endpoint the domain is five by three since it is rejected. A cup rank of five is required there from a rejected penultimate point. The witnesses to all special endpoints were preserved. Other destinations, including \(z\) in J, use the larger domain five by four. Ranks of a pair starting at a low owner are outside its shape, and each coordinate is at most one more than that owner's maximum in the corresponding color. This follows by removing the last point of a realizing chain. Edges starting at a special endpoint have cap rank at least two, as do edges from high points to ordinary points. For \(i<j\) in the first retained block the cup rank of \(q_i,q_j\) is at least \(i+1\) from \(w,q_1,\ldots,q_i,q_j\) and at most \(j\) by appending \(q_{j+1},\ldots,q_5\). Similarly for \(t_i,t_j\) using \(e\) or \(z\). The pairs \(w,q_j\) and \(e,t_j\) or \(z,t_j\) have rank at most \(j\) by the same continuation.

Thresholds constant on a domain use the true edge flag or false, and a missing rank can use the next threshold. With the cup coordinate fixed, only the minimum and maximum compatible cap coordinates are enforced. Each corner of a low shape is witnessed by an edge reaching both thresholds, which must attain the corner since its label lies in the shape. A conjunction flag is equivalent to its two inputs.

**Outgoing cap rank with a final extension.** For an edge in the selection take the maximum number of edges in a selected cap starting there, counting one extra step if the final vertex is rejected. Write this rank as \(O^*\). The extra step exists in \(Q\) by the retained cup at that vertex. Thus \(O^*\le O_-^Q\). It decreases strictly on cap turns and \(I_-+O^*\le5\). It is at least two if the second vertex is rejected. It is at most two out of a special endpoint and at most three out of a high point when the next vertex is rejected, by the bridge. A bound by the remaining number of positions is used only when it matters in the last five positions, where the order is fixed and no further rejected vertex is available.

**Shared witnesses.** To attest the incoming threshold \(r+1\) on any edges \(j,k\), choose one edge \(i,j\) attaining at least \(r\) with minimum slope for cups or maximum slope for caps. Every extension to \(k\) that works from any qualifying predecessor works from this one. An incoming flag for this witness therefore implies its edge threshold and the appropriate turn for every such \(k\). For a low shape the existence of the incoming witnesses up to the encoded coordinate maxima follows from the shape. For a high point or a special endpoint the analogous cup witnesses exist by the preserved cups. Otherwise existence is demanded only when a continuation requires it.

For an outgoing threshold \(r+1\) of \(O^*\) on \(i,j\), some successor \(k\) has \(O^*(j,k)\ge r\) and negative turn \(i,j,k\), except possibly when \(r=1\) and \(j\) is rejected. That exception is explicitly omitted, since the extra step can be outside the selection. For the other cases use a common qualifying successor of minimum slope from \(j\). This handles every earlier \(i\) simultaneously.

**Endpoint conditions for J.** A six-cup to \(b\) from an ordinary penultimate point transfers to \(a\). All its earlier vertices belong to \(W\). In particular there is such an edge to \(b\). If a high \(i\) precedes an ordinary penultimate \(j\) to \(a\) or \(b\), the turn through \(i,j\) to that endpoint is positive. Otherwise nonextension of the cup to the next endpoint gives a four-cap in \(R\) starting at \(i\), forbidden. A five-cup with last pair \(a,b\) cannot extend to \(z\) by the third-last exclusion, which holds for any ambient six-cup ending in a rejected point. All nonextension clauses at an attained incoming cup rank of five follow from the absence of a seven-cup.

Let \(x\) be the actual start of the chosen cup to \(b\). The chord to \(b\) forces positive turns at every intervening vertex, including all \(q_i\) and \(a\). There cannot be a four-cup with last pair \(x,a\), since appending \(b,z\) makes a six-cup with third-last point \(a\). This also rules out extending a three-cup ending in \(j,x\) to \(a\). A four-cap cannot end at \(x\) even in \(Q\). The turn to the next rejected vertex of the cup either prepends a vertex to make a seven-cup or gives a five-cap ending at a rejected vertex, which extends. These are the conditions of the start flag called `span`.

Finally, as before, assign all packet, four-chain, five-cup and six-cup variables by their actual meanings on the selection. Guards using ranks or maximum lengths only omit implications. In particular four-chains with the given last pair force incoming rank at least three and require rank at least two achievable at the penultimate vertex. Every one of these assignments is excluded by the corresponding checked RUP stream.


### 5.6. Equality cases M and L

The core of size 23 is \(L\) of Section 2.3. In M the four markers occur in their increasing order before its last point, followed by the four later vertices. In family L there are no markers and there are 12 later vertices. Work in the entire selection. The two maximum chain lengths are five. No five-cap ends at a core vertex. Let \(h\) be as in Section 2.3. Name the \(h\) high core vertices in order, and name the others by their shapes in the three by three rectangle. Their shapes use **all** earlier selected points, including any earlier markers. The first four vertices cannot be markers, since each marker needs four earlier witnesses in the core. Thus as in Section 5.2 the empty and single-cell ideals are present and so is one of the two ideals with two cells. There are exactly \(23-h\) occupied low names.

The live edges, order, thresholds, last vertex, shape corners, common extreme incoming predecessors, triple signs, packets and four-chain flags are assigned as above. Every edge leaving a high point has incoming cap rank at least two by nonextension of its incoming five-cup. Similarly every edge leaving a marker has incoming cup rank at least two. This explains the forced order of low names of insufficient height or width relative to the high points and markers. When \(h=3\) the last core point cannot be low, by \(Z\le19\) applied to just those 20 low points and the four later points of its five-cup. For a high core vertex the existence of an edge of incoming cup rank four is required, with its predecessor in the core or among the markers. In M the markers form the specified cap, hence the edge from the \(i\)-th marker to a later marker has incoming cap rank at least \(i\). For each marker require an incoming edge of cap rank four from a core vertex, as proved in Section 2.3. The last owner of \(L\) with its four later points forms a cup.

In L the actual outgoing cup ranks for an edge entering the later block are computed there, including its initial vertex. The threshold one equals the edge-live flag. Thresholds exceeding four, or exceeding the remaining number of available steps, are false. A five-cup cannot start inside the later block. A threshold of at least two has a realizing successor of the required lower rank making a cup turn, and the forward extension and shared-pair bounds hold. The last core point has an outgoing cup rank of four somewhere into the block.

The flag `direct` at a later point means that an incoming edge from the core has cap rank four. The flag `ends cap` has the same meaning without the predecessor restriction. At least ten later vertices have this second flag by B26. For every three later vertices, some one of them must have a direct edge, or some ordered pair among them must reach incoming cap rank four. Indeed \(L\) together with these three has size 26, so it has a five-cap, necessarily ending in the triple. Its last pair proves the disjunction even if other points can also attain that rank in the selection. Each flagged five-cap end forces incoming cup rank at least two on every edge leaving it.

### 5.7. The extra terminal and through-point tests

For S5 through S11 the encoding is the same as for the core and tail in family M, except that no markers are present, there are 24 core vertices, and the fixed tail and the last core point form a cap. The high count is fixed. The same domain restrictions on edges leaving high points follow from nonextension of five-cups. All incoming ranks are computed in the core together with the four later points.

In the two fixed-order tests Y12 and I14, use the points of Section 2.1. In Y12 compute both incoming and outgoing ranks on the full 24-point core with its four later points, including the unselected core vertices. All incoming cap ranks on the selected part of the core are at most three. In I14 use the entire ambient balanced set. In both tests use actual signs and shared-pair bounds with maximum chain lengths five. In both, each edge leaving a chosen high or through point has incoming cap rank at least two by nonextension of its incoming five-cup. In I14 similarly each edge entering a through point has outgoing cap rank at least two. In Y12 every edge entering \(w\) has outgoing cup rank at least two because the five-cap at \(w\) cannot be extended backwards. The four-cap exclusions were proved in Section 2.1. Assign the four-chain flags and corresponding endpoint flags by existence on the selected points as in Section 5.4. The extra ranks obtained from omitted points are not required to have witnesses in the selection.

### 5.8. The ambient tests Q14 and N1 through N22

Suppose \(H\) of Section 4.3 has at least 14 points. Choose its first 14 points, four earlier witnesses in \(Q\) for a five-cup to the first of them, and five retained successors forming a six-cup with the fourteenth. The order of these 23 points is fixed. The four witnesses need not be rejected. All ranks are evaluated in \(Q\), with six and five as the maximum cup and cap lengths. Use actual signs, ranks and the same packet, comparison and chain flags as in Section 5.4. No rank attainment within the chosen 23 is required.

Mark the 14 high points by their membership in \(E^*\) of Section 4. Each marked point admits an incoming edge of cup rank five from an earlier chosen high point. Indeed its penultimate point belongs to \(R\) and ends a five-cup in \(Q\), and we kept **all** earlier elements of \(H\). Conversely, a pair of the high points with incoming cup rank five ends at a marked point. Thus the first high point is unmarked and at most four are marked. There is deliberately no such condition on an incoming edge from the first four witnesses.

Here are all additional restrictions on high points. Each is rejected. It cannot end a five-cap, and every edge entering it begins a three-cap using its retained cup. Any edge from a high point to a later rejected point cannot begin a five-cap, by the bridge. Such an edge ends a three-cap unless its destination belongs to \(E^*\), since the opposite sign would give a six-cup with both final points rejected.

A marked point starts no four-cap in \(Q\), and all its outgoing edges end three-caps by nonextension. It is a right root on \(R\). It cannot begin the last edge of a five-cup to another high point that is followed by a further selected high point. The right-root property would append the latter to form a six-cup with a forbidden third-last point.

If a selected marked point \(k\) has a later selected high point, no final pair of the specified kind to \(k\) has its penultimate point at or after an earlier marked point. Equality is excluded by the right-root property, and a strictly later point by the four-cup obstruction. Every such pair transfers to any earlier marked point, by the slope proof of Section 4. For a final pair \(i,k\), each intervening unmarked high point \(j\) gives \(i,j,k\) positive or \(j\) replaces \(k\) and becomes marked. In addition, there is no unmarked high point between two marked ones if the second marked one has a later selected high point. Otherwise take the **last** unmarked rejected point in that interval. Its immediate successor is marked. The spacing proof applies because replacing that successor as the endpoint leaves the penultimate point rejected. The four-cup obstruction, using the earlier marked point and then this last unmarked point, is a contradiction. This justifies every use of a nonfinal endpoint in Q14, even if some rejected vertices were omitted from the selection.

**The split at the first marked point, N1 through N22.** Use the selection of Section 4.3. Apply the same restrictions as for Q14 to the 13 high points, marking \(a\) first. Use the actual signs in the selection and all four ranks on \(Q\). Require a cup on the initial four witnesses and first high point, skipping the inserted point if present. Require the two specified six-cups involving the retained blocks and the negative turns \(v,a,z\) for every selected \(z>a\). On pairs of the ten retained points also use the incoming cup rank in those ten points alone. It is at most four edges by the construction of \(K\), is bounded by the ambient rank and satisfies the cup extension inequalities.

In N6 and N13 through N22 a predecessor flag can be set for the actual pair \(u,p\). The edge \(u,p\) has incoming cup rank at least four in \(Q\), the turn through \(a\) is positive, and \(p,a\) has rank five. These conditions do not require the first three vertices of the witnessing six-cup to be selected. All endpoint implications that test a later high point are applied only in its presence. In particular a test using the next index in the high block is never justified by treating a retained successor as high. All the preceding comparison, extension, packet and polygon verifications apply unchanged.

## 6. Proof replay, inventory and examples

The files needed include `verify_r2.py`, `r2_sources.py`, `r2_balance.py`, `r2_armpair.py`, `r2_cross.py`, `r2_crossmid.py`, `r2_rejected.py`, `r2_four.py`, `r2_trailing.py`, `r2_positive.py`, `r2_crosspos.py`, `r2_armspos.py`, `r2_balancepos.py`, `r2_rejpos.py` for the extra audit, `r2_models.txt`, `r2_rup.cpp`, `r2_bitverify.cpp` for the extra audit, and the proof streams below. Run either command from the extracted directory. The driver uses Python 3.10 or later, the standard library and a local C++17 compiler named `c++`. Its temporary build directory is created under this track and removed on exit.

~~~sh
python3 verify_r2.py
python3 -O verify_r2.py --audit
~~~

| Stream | Variables | Generated clauses | Retained source | RUP clauses | RUP literals | Imported rows |
|---|---:|---:|---:|---:|---:|---:|
| `r2_B26.rup.z` | 133,211 | 1,973,213 | 31,125 | 158,391 | 1,518,346 | 1,912,667 |
| `r2_D29.rup.z` | 152,174 | 3,507,064 | 123,914 | 2,342,580 | 30,711,844 | 33,111,984 |
| `r2_T24.rup.z` | 89,233 | 2,491,155 | 93,153 | 1,070,996 | 12,448,922 | 15,915,985 |
| `r2_H12.rup.z` | 17,465 | 342,949 | 6,251 | 3,487 | 16,853 | 45,407 |
| `r2_K10.rup.z` | 17,465 | 424,833 | 11,351 | 5,063 | 26,850 | 84,122 |
| `r2_F3.rup.z` | 34,756 | 974,322 | 197 | 1 | 0 | 197 |
| `r2_F4.rup.z` | 38,984 | 1,157,145 | 1,811 | 457 | 1,439 | 3,846 |
| `r2_F5.rup.z` | 43,207 | 1,355,288 | 14,081 | 6,962 | 43,863 | 89,032 |
| `r2_F6.rup.z` | 47,639 | 1,570,143 | 43,340 | 47,681 | 405,215 | 800,890 |
| `r2_F7.rup.z` | 52,284 | 1,802,349 | 87,084 | 199,497 | 2,141,205 | 3,905,920 |
| `r2_F8.rup.z` | 57,146 | 2,052,553 | 136,938 | 496,735 | 5,821,308 | 10,276,516 |
| `r2_F9.rup.z` | 62,229 | 2,321,410 | 167,656 | 668,487 | 7,728,843 | 14,128,620 |
| `r2_F10.rup.z` | 67,537 | 2,609,583 | 160,447 | 530,306 | 5,924,731 | 11,482,797 |
| `r2_F11.rup.z` | 73,074 | 2,917,743 | 96,030 | 169,031 | 1,536,166 | 3,288,644 |
| `r2_J1.rup.z` | 32,708 | 817,657 | 187 | 1 | 0 | 187 |
| `r2_J2.rup.z` | 36,916 | 993,145 | 1,082 | 189 | 517 | 1,417 |
| `r2_J3.rup.z` | 41,119 | 1,183,918 | 3,645 | 1,176 | 4,995 | 10,814 |
| `r2_J4.rup.z` | 45,531 | 1,391,371 | 13,604 | 8,062 | 55,827 | 106,259 |
| `r2_J5.rup.z` | 50,156 | 1,616,146 | 42,956 | 43,133 | 340,543 | 695,927 |
| `r2_J6.rup.z` | 54,998 | 1,858,893 | 83,641 | 173,757 | 1,749,643 | 3,080,696 |
| `r2_J7.rup.z` | 60,061 | 2,120,270 | 92,217 | 181,978 | 1,652,291 | 3,243,687 |
| `r2_J8.rup.z` | 65,349 | 2,400,943 | 80,137 | 106,180 | 881,737 | 1,768,336 |
| `r2_J9.rup.z` | 70,866 | 2,701,586 | 44,017 | 37,322 | 237,272 | 511,304 |
| `r2_Y12.rup.z` | 6,815 | 109,024 | 942 | 190 | 779 | 2,295 |
| `r2_I14.rup.z` | 7,733 | 131,600 | 2,275 | 944 | 4,675 | 12,654 |
| `r2_S5.rup.z` | 19,399 | 606,947 | 1,729 | 506 | 1,802 | 4,327 |
| `r2_S6.rup.z` | 21,889 | 725,877 | 7,665 | 4,719 | 31,251 | 55,354 |
| `r2_S7.rup.z` | 24,522 | 856,619 | 14,898 | 17,905 | 166,710 | 248,278 |
| `r2_S8.rup.z` | 27,301 | 999,693 | 26,794 | 54,226 | 495,569 | 805,367 |
| `r2_S9.rup.z` | 30,229 | 1,155,626 | 34,132 | 79,237 | 726,376 | 1,176,823 |
| `r2_S10.rup.z` | 33,309 | 1,324,952 | 33,782 | 64,153 | 532,420 | 924,515 |
| `r2_S11.rup.z` | 36,544 | 1,508,212 | 23,612 | 28,997 | 201,041 | 372,811 |
| `r2_M3.rup.z` | 25,805 | 1,007,720 | 1,406 | 420 | 915 | 2,841 |
| `r2_M4.rup.z` | 29,289 | 1,207,751 | 9,972 | 5,654 | 32,882 | 72,377 |
| `r2_M5.rup.z` | 32,728 | 1,424,296 | 41,595 | 66,853 | 708,360 | 1,182,915 |
| `r2_M6.rup.z` | 36,335 | 1,658,738 | 103,072 | 441,068 | 6,166,905 | 9,589,007 |
| `r2_L3.rup.z` | 34,874 | 951,499 | 9,555 | 6,348 | 24,837 | 57,873 |
| `r2_L4.rup.z` | 38,576 | 1,124,227 | 65,389 | 122,776 | 1,003,920 | 2,235,732 |
| `r2_L5.rup.z` | 42,229 | 1,311,043 | 114,794 | 357,936 | 4,622,827 | 8,436,709 |
| `r2_L6.rup.z` | 46,046 | 1,513,278 | 166,321 | 752,825 | 11,196,594 | 19,879,645 |
| `r2_Q14.rup.z` | 11,289 | 232,403 | 12,324 | 13,258 | 100,802 | 237,111 |
| `r2_N1.rup.z` | 17,661 | 427,394 | 253 | 9 | 13 | 253 |
| `r2_N2.rup.z` | 17,655 | 427,100 | 279 | 23 | 41 | 279 |
| `r2_N3.rup.z` | 17,649 | 426,841 | 1,510 | 338 | 883 | 3,511 |
| `r2_N4.rup.z` | 17,643 | 426,615 | 2,397 | 594 | 1,636 | 6,257 |
| `r2_N5.rup.z` | 17,637 | 426,420 | 3,858 | 1,136 | 3,716 | 13,052 |
| `r2_N6.rup.z` | 17,670 | 426,372 | 4,847 | 1,390 | 4,708 | 17,753 |
| `r2_N7.rup.z` | 17,625 | 426,115 | 6,753 | 2,900 | 13,082 | 38,549 |
| `r2_N8.rup.z` | 17,619 | 426,001 | 6,327 | 2,670 | 11,261 | 35,340 |
| `r2_N9.rup.z` | 17,613 | 425,910 | 8,047 | 3,473 | 16,250 | 47,666 |
| `r2_N10.rup.z` | 17,608 | 425,845 | 7,730 | 3,531 | 17,438 | 49,185 |
| `r2_N11.rup.z` | 17,604 | 425,803 | 9,040 | 4,807 | 24,170 | 69,812 |
| `r2_N12.rup.z` | 17,600 | 425,780 | 5,301 | 2,825 | 13,064 | 34,448 |
| `r2_N13.rup.z` | 19,492 | 490,055 | 4,982 | 1,421 | 4,796 | 16,803 |
| `r2_N14.rup.z` | 19,492 | 490,055 | 5,057 | 1,721 | 6,578 | 20,824 |
| `r2_N15.rup.z` | 19,492 | 490,055 | 4,772 | 1,396 | 4,634 | 16,655 |
| `r2_N16.rup.z` | 19,492 | 490,055 | 4,768 | 1,508 | 5,106 | 18,286 |
| `r2_N17.rup.z` | 19,492 | 490,055 | 4,648 | 1,520 | 5,276 | 18,269 |
| `r2_N18.rup.z` | 19,491 | 490,050 | 4,312 | 1,187 | 4,154 | 14,238 |
| `r2_N19.rup.z` | 19,490 | 490,045 | 4,078 | 1,218 | 3,908 | 13,795 |
| `r2_N20.rup.z` | 19,489 | 490,040 | 4,684 | 1,498 | 4,977 | 18,075 |
| `r2_N21.rup.z` | 19,488 | 490,035 | 4,125 | 1,205 | 3,702 | 13,922 |
| `r2_N22.rup.z` | 19,487 | 490,030 | 3,213 | 910 | 2,617 | 9,327 |

**Proof format and soundness.** Discovery used CaDiCaL 2.2.0 with LRAT output. I traced the empty clause back to its sources, converted propagation reasons to resolution chains and removed unused steps. I then repeated local unit propagation to shorten rows, pruned further unused steps and inlined some intermediate derivations. During development a separate checker reconstructed the resolvents. The distributed certificates retain the smaller clauses and just the earlier rows needed for each group of 64 steps. The solver, conversion and development checker are all outside the trust boundary. The verifier performs a fresh unit propagation proof for the learned clauses.

Each stream has a zlib wrapper. The verifier checks the SHA-256 from its inventory, complete framing, and canonical unsigned base-128 little-endian integers with continuation in the top bit. The header counts retained sources and derived clauses. Positive deltas from zero index the retained one-based source rows in increasing order. The Python generator recreates their literals. Duplicate literals are removed and opposite signs in one source row are rejected. The checker input begins with the number of variables and the two counts, followed by normalized source rows, length then literal codes \(2|v|+[v<0]\) in increasing variable order.

Store source rows first, then derived rows, in one global list numbered from one. Before each group the proof gives a count and positive deltas from zero for the earlier rows to import. The checker rejects every index at or beyond this group's first row. It starts with a fresh working database containing only the imported rows. A learned clause consists of a length and strictly positive deltas from zero of the literal codes, also in increasing variable order. The only possible axioms are the regenerated source clauses. Exactly the final clause must have length zero, followed by EOF.

To prove a clause, temporarily set all its literals false. A clause with all but one literal false forces the remaining literal, and a clause with all literals false gives a contradiction. After such a contradiction the assumptions can be removed and the proposed clause added. This is reverse unit propagation. By induction on the global list every imported or established row follows from the generated source. In particular the last row, the empty disjunction, proves impossibility.

Within a group, unit consequences independent of temporary assumptions may be kept. A learned clause already satisfied by them is immediate. If they yield a contradiction, all clauses of that group follow. The original rows are kept unchanged in the global list. A working copy can discard literals permanently false within this group. Two watched literals per nonunit row accelerate the search. Before a propagated literal or a conflict is accepted the checker tests that all the requisite row entries are false. Skipping a satisfied or irrelevant row cannot fabricate a unit or a contradiction. The temporary trail is cleared after each test, all group-local assignments and watches are reset at every group boundary, and no inferred literal supplied by the solver is used as an axiom.

**Second proof engine.** Audit mode checks the full proof a second time with an independent C++ implementation. It represents the 64 goals of a group by 64 bits. In each bit it assumes the negation of the corresponding goal and makes available precisely the imported rows and the earlier goals in the same group. It rescans whole clauses. For each mask of still-open goals it counts which goals have zero or one nonfalse literal left in a row. Zero closes the corresponding goals by contradiction. One forces that literal, after which that row can be dropped for those goals. The assignments within a bit only grow. If a scan stops making progress while a goal is open, verification fails. All bits must close. There is no circular argument because each bit uses claims at strictly smaller indices. This engine has its own decoder and has no watches or backtracking. The only shared input is the regenerated source material and proof bytes.

**Integer controls.** The checker constructs small examples directly using the classical block construction described by [Baek and Balko, Section 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol332-socg2025/LIPIcs.SoCG.2025.13/LIPIcs.SoCG.2025.13.pdf#page=7). For \(a=2\) or \(b=2\) set \(L(a,b)=[0]\). Otherwise concatenate \(L(a,b-1)\) with \(L(a-1,b)\) shifted up by \(100^{a+b-5}\). For each block index \(i\) and each zero-based entry \(y\) at position \(j\) in \(L(9-i,i)\), use the point \((1000i+j,10^{13}i^2+y)\). The index intervals 4–6, 4–7, 3–6 and 2–7 give 25 restricted points, 26 residual points, 30 balanced points and 32 points without a heptagon respectively. For the sharper terminal example use the 32-point list (interval 2–7, zero-based indices) and retain the following subsequence in the indicated new order
\[
 15,14,13,12,11,10,9,8,7,6,25,24,23,22,21,20,19,4,18,3,17,2,1,16,30,29,0.
\]
Replace every retained \((x,y)\) by \((10000(y-80000000000x)+x,-x)\). The determinant of the linear map is \(10000>0\). The verifier checks the new abscissa order directly. All 27 points together are balanced. The first 23 have no five-cap, and the last five are a cup. Thus **\(T=23\) in the plane**. No geometric tolerance is used to justify these properties.

**Sharpness even for a common retained tail.** Keep those first 23 points and replace the four later points by the following five, adding \(10^{21}\) to each displayed abscissa
\[
 (0,-3000000000),\quad (100000000,-10000000),\quad (100010000,1246877),
 \quad (100010100,5000000),\quad (100010101,3000000000000).
\]
The verifier checks that the 28 points avoid six-caps and convex seven-sets. Each of the 23 initial points forms a six-cup with these same five final points. Thus greedy processing keeps the final five and rejects the first 23. This is also checked by recomputing all six-cups and the partition. The rejected set needs no deletions. The upper bound of 23 for a subset of rejected points containing no six-cup is therefore sharp even for actual planar greedy partitions. The inverse projection described for G16 below applies here too.

For additional structure let \(W\) be any set of rejected points sharing the same five retained points \(q_1<\cdots<q_5\) this way. For \(i<j\) in \(W\), write \(a=I_+(i,j), b=I_-(i,j)\) computed within \(W\). In fact \(a+b\le5\). First \(a\le4\), since a six-cup ending in \(i,j\) would force \(i,j,q_5\) negative by nonextension but positive by the chord of the retained cup from \(i\). Next \(i,j,q_a\) is negative, since appending \(q_a,\ldots,q_5\) to an \((a+1)\)-cup would give a seven-cup. Append \(q_a\) to a \((b+1)\)-cap ending in \(i,j\). From its first point the common cup up through \(q_a\) has \(a+1\) vertices. The two chains have the same endpoints, so \((b+2)+(a+1)\le8\), as claimed.

For each sign, fixed initial point and final edge \(j,k\), the checker stores the longest chain, or zero when absent. A direct edge from the initial point has length two. For every other edge take the maximum of one plus a positive earlier length at \(h,j\) over the allowed turns \(h,j,k\), or zero if none. This is exact by appending and by removing the last vertex. Maximize over penultimate points for every endpoint pair. By Section 1 the sum of the two lengths never exceeding eight proves heptagon avoidance. The row maxima give the chain restrictions and the incoming and outgoing maxima check the residual junction. The lower examples establish \(B'_7=B_7=25\), \(26\le D_7\), \(30\le C_7\) and \(33\le ES(7)\).

For the smaller sharp example use abscissae \(0,\ldots,22\) and ordinates
\[
\begin{gathered}
0,-260345,-520699,-781064,-1033022,-1293855, -1554697,-1815467,\\
-2076286,-1927980,-2224469,-2524076,-2814986,-3113926,-3410415,\\
-3654017,-3956165,-4258304,-4560432,-4945203,-5206502,-5466827,0 .
\end{gathered}
\]
The verifier checks that the full set is balanced, its first 19 points avoid both five-chains, and the final five form a cup. Thus \(Z=19\) also holds for real points.

The three final positions in Section 2 are sharp as well. Take the 20 points \((j,L(5,5)_j)\) with zero-based indices, followed by \((20,10^{18})\). The verifier checks that the prefix avoids both five-chains, the full set is balanced and the last five points are a cup. It starts at the fourth-last point of the prefix.

**The six-endpoint case occurs in the plane.** The 18 integer pairs in `six_ends()` in the verifier give a residual whose six-cup endpoints, in zero-based order, are exactly \(5,10,12,14,16,17\). This attains the upper bound six from Section 4. Each of \((11,12),(13,14),(15,16)\) really occurs as the final pair of a six-cup, by enumeration. Thus the three disjoint final pairs in these gaps are jointly possible. This example does not assert that five deletions are required. The search used coordinate fitting, followed by an exact integer check of all the signs and claims.

**Why some greedy deletion is necessary.** A second integer example, G16, uses abscissae \(0,\ldots,15\) and ordinates
\[
 0,-1300,-2117,-2285,-2088,-6511,-5396,-4270,-3134,-818,-880,-998,-1107,-1200,-1118,0.
\]
It has no five-cap and no convex seven-set. Its six-cup starters are precisely \(0,1,2,3,4,10\), themselves a six-cup. Every one of them starts a six-cup with its remaining vertices outside these six, as checked by enumeration. Greedy processing keeps every nonstarter and rejects each of these six points. It therefore sometimes needs at least one deletion even on real input in this direction. Such a set can also occur after projection. Translate its ordinates far enough down that all are negative. Invert the map of Section 3 on these points and adjoin the origin. Every triple involving the root is negative with the other two in their projected order. In a convex seven-set containing the root, clockwise cyclic order starting there would therefore have the other six in increasing projected order, giving a forbidden six-cap. Discovery used a search over signs followed by coordinate fitting. Only these integers enter the proof.

The larger example G22 needs **two** deletions. Multiply both coordinates of G16 by 1000. Immediately after each old point of index \(0,1,2,3,4,10\), insert one point by adding \(1\) to its new abscissa and respectively \(-979,-127,-1262,-1575,-3038,101\) to its new ordinate. The verifier checks the resulting set directly, including all determinant signs and chain maxima. Its greedy rejected set consists of positions \(0,\ldots,9,15,16\). It contains two disjoint six-cups, and deleting its two actual six-cup endpoints suffices. The construction inverts to an original planar example by the same argument as for G16.

**Abstract controls.** Each row of `r2_models.txt` gives the signs of the increasing triples in lexicographic order, with a label. For each row the verifier checks all four-point packets and computes all endpoint-pair chain maxima. The 27-point T23 example is balanced in this sense. Its first 23 points avoid five-caps and its last five form a cup. Thus the abstract terminal bound is sharp. D24 is the 24-point abstract residual control copied from the Stage 1 sign tables for reproducibility. Only its signs and the freshly checked conditions here are used. G25 is a new 25-point sign table for the entire ordered set \(Q\). It has no six-cap or pair of opposite chains giving a heptagon. The verifier recomputes the greedy partition. Its rejected set is \(0,\ldots,11,17,18,19\). There are exactly 21 six-cups wholly there, ending at the last three of these indices. Every two-element deletion misses one of the cups. Thus three deletions really are needed in this abstract example. This prevents a uniform two-deletion argument relying only on these sign rules. None of the three sign tables is asserted to be realizable in the plane.

## 7. Adversarial audit

* **Input coverage.** The argument chooses a strict hull support and uses only nonzero determinants. Equal abscissae among transformed nonroots would give two originals collinear with the root. No coordinate discretization or prescribed shape of the hull is used. The result concerns a convex subset, with arbitrary points allowed in its interior.
* **Signs and order.** Neither a first-turn assumption nor a fixed order of incomparable states occurs. Tail points occur strictly after the selected core because they are from the actual cup of its last point. Reversal changes endpoints, and horizontal reflection changes colors. The proof uses each operation only when the ambient restrictions are preserved.
* **Crossing intervals.** A vertex belonging to neither starter nor endpoint class can be counted twice, which is valid for an upper bound. An uncovered vertex in their overlap would have to belong to both classes, impossible by joining. Tied first ends and the empty cases are covered explicitly.
* **Ambient versus internal.** The bridge uses a genuine distinction between a second point in \(R\) and a terminal point in \(K\). The four-cup obstruction uses actual retained cups lying in separated intervals. The fifth point discarded in the truncation argument is available in the ambient set for the nonextension test. All four earlier tail points follow the entire core. A deletion can remove witnesses, so no reverse attainment is applied to an unretained ambient point. The bound on greedy \(R\) does not follow for a standalone residual.
* **Completeness versus necessity.** Dropping source clauses is sound because one common assignment suffices. The exact numerical work depends on the generated source and the implications above, not on feasibility testing of sample point sets. A reported solver timeout would contribute no information to the bounds.
* **Mixed labels.** The exclusion of a label does not exclude it from the downward closure. All role counts are lower bounds on sets of distinct vertex owners. A vertex may have several roles. A penultimate vertex is counted if its six-cup ends before some vertex, even if none of those later vertices is itself an endpoint. No particular shape is assumed for the last owner.
* **Positive controls.** Independently of the refutations, the audit enumerates all chains of lengths three through six on integer and abstract examples. It builds the truth value of each semantic variable directly from those chains and evaluates every generated clause at the matching smaller size. The examples have 25 core points for B and 23 for T, with four tail points in the latter case. The counts checked are 1,973,178 and 2,491,112 clauses. It also checks 2,491,112 and 3,506,789 clauses using the 23-point terminal core and 24-point abstract residual respectively. A second 26-point real residual, copied as integer coordinates from the last Stage 1 example and checked afresh, exercises the full D role constraints on 3,506,911 clauses. Using G25 it checks 134,564 fixed-order clauses, 1,183,711 J clauses and 974,874 F clauses. Using G16 it checks 41,912 fixed-order clauses and 656,268 F clauses. It checks 658,562 and 582,043 clauses for integer controls of M and L, and 3,641, 5,536 and 606,811 for I, Y and S respectively. For Q14 the audit checks 45,431 clauses on each of two G25 selections and 14,047 clauses on G16. For N it checks 135,363 on G25 without an extra point, 162,844 on each of two G25 selections with one, and 58,294 on G16. This tests truth conventions and threshold aliasing. Universal validity comes from the arguments in Section 5.
* **Selection and order.** The entire retained block at the last ordinary point is before the first endpoint. For the high-point cutoffs the retained cup is taken at the last high point instead. It also finishes in time. The fixed-order proofs only request the four predecessors of the first chosen high point. In F the endpoint still receives a six-cup after one earlier deletion. In J only two endpoints are required, and the next rejected point need not be an endpoint. The projected order never fixes incomparable low shapes, nor does it require the high vertices to be consecutive.
* **The four equalities.** The extra terminal bound is used only when the last point actually starts a five-chain. The two trimmed runs are allowed to be empty. Their disjointness for each color follows from the through-point set being nonempty. The counting argument applies to the actual balanced set. The high count is recomputed in each selection, and need only be bounded above by the number of through points. The integer example of Section 2.3 detects the invalid extension of the three-position result to arbitrary subsets.
* **The cut inequality.** A last pair in a five-cap on the starts of five-cups must have a six-cup start first and a point that starts no six-cup second. The order of the cut is essential. The proof never assumes a first point of the right-hand set follows all the retained successors of any left-hand point.
* **The ambient test.** Only a cup with both final vertices rejected defines a marked endpoint. In contrast, the first four witnesses may be anywhere in the projection. A rejected point may be high even if it is not the end of a five-cup among rejected points alone. This is why the second G25 control omits the first four rejected points from its designated rejected set. When inserting the extra predecessor, the ten earlier slots and the case where that predecessor is already selected exhaust the possibilities. The extra point cannot belong to either retained block because it precedes the starts of both.
* **Checker failures.** The audit mutates the separate negative premises of both 24-point implications and both trailing-point branches, source deltas and numbers, compressed streams and each decoded proof after digest validation. It checks the rejection reason for an illegal import. Positive controls include a proof using a temporary assumption, and an import across a 64-step boundary. Negative controls include a missing premise, forward reference, excessive import count, invalid or repeated variable, nonempty last clause, truncated or trailing data, noncanonical or overflowing integers, a false claim after a valid step and a false claim after a reset. The same binary corruption controls run against both C++ implementations. All checks still run with Python optimization.
* **Remaining trust.** The hand proofs, generator, Python runtime, C++ source, compiler and execution environment are trusted in the usual sense of a computational mathematics proof. The code is not a formal proof of the geometric translation. A separate human review and a verified replay would remain valuable. The package does not check or rely on Schroeder's native Lean evaluations.

## 8. Scope, reproducibility and next steps

The main upper bound uses T24, H12, K10, F3 through F11, J1 through J9 and the geometric reductions. B26 gives the exact answer for the restricted question together with its integer example, and is used in the separate residual proof. The elementary count of 35 suffices for the empty-class case of the main result. D29 is a separate result about a residual set presented without an ambient partition. The small four-cup argument can be checked by hand or by its finite implication checker. All lower examples use integer determinants. Searches, fitted coordinates prior to rounding and partial SAT runs are outside the proof.

The comparison is with [Schroeder's version 1 and companion archive](https://michaelschroeder.ai/research/ErdosSzekeres/companion). In that calculation the balanced and residual contributions are 49 and 30. Here they are 46 and 24. The separate bound 28 on a standalone residual cannot be subtracted again. The forcing number increases the avoiding maximum by one. The other one in the sum pays for the chosen projection point.

A natural Lean 4 follow-up would first formalize the terminal-set reduction, the bridge and the ordered four-cup implication, then the rank assignment and a kernel-checked version of the grouped RUP inference. The inputs have explicit clause identifiers and no reliance on a SAT solver during verification. The human part most in need of a second reading is the use of ambient versus selected witnesses. The principal computational interface to formalize is the assertion that one semantic assignment satisfies every retained source clause. No Lean formalization is claimed here.

The separate structure theorem of Sections 2.1–2.3 uses B26, T24, Y12, I14, S5 through S11, M3 through M6 and L3 through L6. The separate matching restriction uses B26, T24, Q14 and, for the sharper conditional version, N1 through N22. The exact heptagon threshold remains open in this work. The example attaining 23 rules out lowering the terminal maximum on its own. Further gains must use additional information, for instance the placements of the opposite endpoints relative to the terminal point, or the simultaneous presence of discarded and retained cups.
