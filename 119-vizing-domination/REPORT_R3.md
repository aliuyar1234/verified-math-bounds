# Round 3. Domination in Cartesian products

**Theorem.** For finite graphs \(G,H\), the certified universal bound is
\[
 \gamma(G\mathbin{\square}H)\ge \frac{1387}{2000}\,\gamma(G)\gamma(H).
\]
The new coefficient is **0.6935**. Round 2 established \(13777/20000=0.68885\). The new disjoint-direction count excludes its scalar obstruction. The universal graph bound and the obstruction for this counting method are within \(1/2500=0.0004\) of each other. The full scalar inequalities admit \(t=6939/10000=0.6939\) with zero Fano-triple loss. Repeating the specified packing replacement indefinitely still admits \(t=139/200=0.695\). The target \(7/10\) remains open.

A product vertex can lack a dominator in its row, or it can lack one in its column. It cannot lack both. Counting these two sets together gives information that separate estimates on the two graphs discard. A second gain comes from repeating the packing partition on the part left over in each factor. Both arguments work for unequal factors.

## 1. Notation and how to read the proof

All graphs are finite, undirected and simple. An empty factor is immediate. Let \(k=\gamma(G),\ l=\gamma(H),\ M=kl\), and let \(D\) dominate the Cartesian product. Set \(t=|D|/M\). A token is a member of \(D\). Write \(D_g\) for its columns in row \(g\), \(D^h\) for its rows in column \(h\), and \(d_g=|D_g|\). A packing consists of vertices with disjoint closed neighborhoods. Write \(x=\rho(G)/k, y=\rho(H)/l\). Write \(\gamma_F(T)\) and \(\rho_F(T)\) for the minimum number of centers covering \(T\) and the maximum size of a packing contained in \(T\). Centers may lie anywhere in the graph.

For \(q\ge1\), let \(L_q(T)\) be the largest sum of weights supported on \(T\), individually in \([0,1]\), with sum at most \(q\) in each closed neighborhood. Put \(\Phi(T)=L_2(T)/2\). The ordinary fractional packing optimum is \(L_1(T)\). The capped parameter \(\psi_G=\Phi(V(G))/k\) has an optimal weight \(\mu\le1/2\) of neighborhood capacity one. Write \(\rho^{\{q\}}_F(T)\) for the integer packing-function optimum with neighborhood capacity \(q\) and individual values in \(\{0,\ldots,q\}\).

Appendix A gives the underlying partition proof, including all inequalities retained from Round 2. In its notation \(P\) is the selected packing in \(H\), of size \(pl\). Partition \(H\) into its centers, their open-neighborhood region, and \(W=V(H)\setminus N[P]\). The corresponding normalized token totals are \(a,b,w\). Cover \(W\) with \(fl=\gamma_H(W)\) centers and assign a part \(\pi_i\) to each. In \(G\), \(T_i\) is the set of rows with a token in that part, and \(R_i=V(G)\setminus N[T_i]\). Subscripts \(g\) on counts denote *integers* in row \(g\). In particular \(z_g=\#\{i:g\in T_i\}\), \(m_g=\#\{i:g\in R_i\}\), \(o_g=w_g-z_g\), and \(C_g=b_g+w_g-m_g\). Uppercase \(C,O\) are sums divided by \(M\). The scalar \(z=p+f-1\) differs from the row counts \(z_g\). Write \(e=3t-2\), \(L=(1+p+z)/2\), and \(D_0=C+O+d'\), where \(d'\) counts repeated rows within packed blocks, divided by \(M\). A prime exchanges the factors. Unless indicated otherwise, \(p=y\) for the initial partition.

For a row weight \(v_g\), abbreviate \([v]=\sum_g v_g/k\) and \(P_j(v)=\sum_gj_gv_g/M\) for token type \(j\in\{a,b,w,d\}\). Write \(P(v)=P_d(v)\). Write \(\langle v_g u_h\rangle_D=M^{-1}\sum_{(g,h)\in D}v_gu_h\). These conventions also fix the units in the executable inequalities.

## 2. Simultaneous cores and the local covering bound

On one demand \(R\), remove whole intersections of size \(j\ge5\) with closed neighborhoods, charging \(j-2\) to \(h_5\). Call the remainder \(R_4\). Remove whole four-point intersections, charging two each to \(h_4\), to obtain \(R_3\). Define \(c^4=1_{R_4}\), \(c^3=1_{R_3}\), and take \(c^2\) to maximize the capacity-two objective *on* \(R_3\), extending it by zero. This explicit choice ensures \(c^2\le c^3\le c^4\). Independently maximizing three LPs would require a compatibility proof.

Let \(h_3\) be the maximum matching size of the three-point intersections on \(R_3\). Remove those triples, then pair remaining vertices with a common dominator until no pair remains. The survivors \(Y\) form a packing and belong to both \(R_3\) and \(R_4\). One center covers each removed group. Consequently
\[
 2\gamma_G(R)\le |R|-h_3-h_4-h_5+|Y|.
\]
For \(q=2,3,4\), put \(\delta_q=|R|-\sum c^q\). Then
\[
 \delta_2\le 5h_5/3+2h_4+7h_3/3,\qquad
 \delta_3\le5h_5/3+2h_4,\qquad \delta_4\le5h_5/3. \tag{28}
\]
Indeed \(j/(j-2)\le5/3\) for \(j\ge5\). The fractional-transversal argument in Appendix A gives the remaining \(7h_3/3\). In particular, a Fano triple costs nothing at capacity three. For every original part, \(k\le |T_i|+\gamma_G(R_i)\), so the savings budget in Appendix A still holds for these chosen cores. None of its scalar constraints requires an optimum on the *original* demand when the size and loss inequalities are satisfied.

The chosen cores give stronger difference bounds. The capacity-four loss is exactly the total size of the groups of size at least five, so \(h_5\le\delta_4\le5h_5/3\). Every removed four-set costs four units of mass and contributes two to its budget, hence \(\delta_3-\delta_4=2h_4\). On \(R_3\) the capacity-two loss is precisely the fractional transversal number of the three-point intersections: the change of variables is \(u_g=1-c_g^2\), and transversal weights may be capped at one. Its lower bound is the number of disjoint matching triples, and its upper bound is the one in (28). Thus \(h_3\le\delta_2-\delta_3\le7h_3/3\). The survivors \(Y\) also omit all \(3h_3\) points of that matching. These statements sum directly over parts.

There is a separate improvement to the local affine covering theorem. For an \(r\)-uniform hypergraph its fractional matching number is at most \((r-1+1/r)\nu\). Here is a proof of the cases used. At an optimal extreme fractional matching let \(m\) edges have positive weight. At least \(m\) vertex inequalities are tight by the rank condition. Some tight vertex is incident to at most \(r\) positive edges, because there are only \(rm\) incidences in total. One incident edge has weight at least \(1/r\). Deleting the edges meeting it removes weight at most \(r-(r-1)/r\), by summing the vertex loads along that edge and subtracting the overcount on the edge itself. Write \(H'\) for the edges disjoint from the chosen edge and \(b=r-1+1/r\). The surviving fractional weights give \(\nu^*(H)\le b+\nu^*(H')\). Every matching of \(H'\) extends by the chosen edge, so induction gives \(b+\nu^*(H')\le b(1+\nu(H'))\le b\nu(H)\), starting with the empty hypergraph. Fractional matching and fractional transversal have equal optimum by finite LP duality.

On a rank-four demand \(U\), let \(v\) be a maximum matching of its full four-point intersections, writing \(v\) also for its size. Lowering the all-ones vector by a fractional transversal of those intersections makes it capacity-three feasible. Thus \(|U|-3\Phi(U)\le13v/4\), since the feasible capacity-three vector divided by three is also half-capped. Delete the \(v\) disjoint four-sets using one center each. Apply the \(2/7,3/7\) inequality from Appendix A to the remainder. The result is
\[
 \gamma_F(U)\le (2/7)|U|+(3/7)\Phi(U)+\rho_F(U)/2-v/7
 \le (22/91)|U|+(51/91)\Phi(U)+\rho_F(U)/2.
\]
For a general demand, first remove entire intersections of size at least five. Their cost per point is at most \(1/5<22/91\). The packing parameters of the remainder only decrease. All the following pairs therefore satisfy
\[
 \gamma_F(T)\le |T|/K+c\Phi(T)+\rho_F(T)/2:
\]
\[
 (2,0),\ (3,1/3),\ (7/2,3/7),\ (4,15/28),\ (91/22,51/91),
 \quad (5,c_5),\ (6,c_5+1/6),\ (7,c_5+1/6+1/7),
 \qquad c_5=139/91-4/5. \tag{29}
\]
The slope three follows by interpolation. To pass to the next integer \(K\), remove groups of size at least \(K\). The remainder has at most \((K-1)\Phi(T)\) vertices because uniform weight \(1/(K-1)\) is feasible there. This gives the remaining coefficients by direct substitution.

In fact the minimum possible coefficient of \(\Phi\) in \(\gamma(T)\le\alpha|T|+\beta\Phi+\rho/2\) is determined throughout \(22/91\le\alpha\le1/2\). It equals \(1-2\alpha\) above \(2/7\), and \(9/7-3\alpha\) below \(2/7\). Interpolating the proved endpoints gives sufficiency. For necessity use independent demand points with a clique of pair centers, one for each pair. The covering number is \(\lceil n/2\rceil\), the fractional optimum is \(n/2\), and \(\rho=1\) for \(n\ge3\). Next take the joined Fano blocks in Appendix A. Their demand has size \(7n\), covering number \(3n\), fractional optimum \(7n/3\), and packing number one. Divide by \(n\) and let \(n\) increase. In both examples an uncapped fractional packing has the same optimum, by the pair or line inequalities. Thus the same two lower obstructions apply to the uncapped version. This determines the tradeoff on the stated interval. For \(\alpha\ge1/2\), the pairing bound suffices with \(\beta=0\). For \(\alpha<22/91\), (29) supplies upper estimates at the listed slopes. The pair and Fano examples still supply lower estimates there; their coincidence with the best achievable coefficient is open in this calculation.

We give a proof of the local version of the two-packing inequality. [Steiner, *A constant-factor step towards Vizing’s conjecture*](https://arxiv.org/html/2606.14414v1)

The inequality is
\[
 3\gamma_F(T)\le |T|+\rho^{\{2\}}_F(T)\le |T|+2L_1(T). \tag{30}
\]
Remove triples until every remaining closed neighborhood meets the remainder \(U\) at most twice. Let \(Q\) be a maximum packing in \(U\). Form a bipartite graph between \(Q\) and \(U\setminus Q\), joining two vertices if they share a dominator. A matching of size \(j\) gives a cover of \(U\) of size \(|U|-j\). A maximum matching gives an independent set \(I\) of that size: start alternating paths at the unmatched left vertices. The unreached left vertices and reached right vertices cover every edge and contain exactly one endpoint of each matched edge. Take the complement of that cover. The function \(1_I+1_Q\) has capacity two. A neighborhood meets at most two vertices of \(U\); if it meets a double-weight vertex it cannot meet a further positive vertex, by the packing and independence conditions. Its sum is at least \(\gamma_F(U)+\rho_F(U)\). Add \(2\gamma_F(U)\le |U|+\rho_F(U)\), cancel \(\rho_F(U)\), and restore the triples. The resulting integer weight is supported on \(T\). Dividing it by two gives the second inequality. Higher integral capacities obey \(q\rho_F(T)\le\rho^{\{q\}}_F(T)\le q L_1(T)\) by scaling. The computations check \(q=2,3,4\). The universal numerical certificate uses the supported capacity-two consequence of (30).

## 3. Row counts and weighted rectangles

Put \(p_g^q=\sum_i c^q_{ig}/l\), \(S_q=[p^q]\), \(P_j^q=P_j(p^q)\), and let \(\Delta_q\) be the sum of the corresponding losses divided by \(M\). Then
\[
 S_q=t-a-C-\Delta_q,\quad 0\le p_g^q\le m_g/l,\quad
 p_g^q+z_g/l\le f,\quad
 \sum_{v\in N[g]}p_v^q\le q(f-z_g/l),\quad S_q\le qf\psi_G. \tag{31}
\]
More precisely, if \(\psi_q=L_q(V(G))/(qk)\), then \(S_q\le qf\psi_q\) by comparison part by part. Rescaling feasible weights gives \(\psi_2\ge\psi_3\ge\psi_4\) and \(2\psi_2\le3\psi_3\le4\psi_4\). At the scalar obstruction in Section 8, both stronger mass bounds allow the assignment \(\psi_q=2\psi_2/q\) in each factor, as checked by exact substitution. The atlas test computes the separate optima. The last assertion in (31) divides each core by \(q\); the resulting packing is half-capped for \(q\ge2\). All the typewise capacity and degree upper bounds from (13) use only the coordinate bound and remain valid. The summed masses and token moments are nondecreasing in \(q\).

For an additional estimate, cover each nontrivial component of the graph induced by \(R_i\) by the smaller color class of a spanning tree, then pair isolated vertices with common dominators. The surviving packing \(Y_i^0\) comprises vertices isolated in \(G[R_i]\). Write \(\eta_g=\#\{i:g\in Y_i^0\}/l\), \(I_0=[\eta]\), \(J_0=P(\eta)\), \(J_{0w}=P_w(\eta)\). Then \(fx-E+2O\le I_0\le fx\), by the same covering count as (5). In (31) the upper bound improves by \((q-1)\eta_g\), since only the vertex itself can contribute from such a part in \(N[g]\). The two packing-score lower bounds (24)–(25) apply to \(J_0\). Multiplication of (7) gives \(J_0\le L I_0+fD_0/2\), and \(J_{0w}\ge J_0-p I_0-fd'\). For either extracted packing, its frequency is bounded by \(m_g/l\), hence by \(p_g^q+\delta_g^q/l\), where \(\sum_g\delta_g^q/M=\Delta_q\). This gives \(J\le P^q+L\Delta_q+fD_0/2\) for its degree moment by letting the excess frequency be at most \(f\) and using (7). For the packing \(Y\) surviving the triple removal, the stronger \(J_Y\le P^3,P^4\) holds pointwise. Also \(2J_Y\le(1+z)Y+P_a^q+p\Delta_q+fD_0\).

Write \(B_W=K(f-y/2-c\psi_H)\), \(B_1=K(1-y/2-c\psi_H)\). The proof of (15), with the improved capacity in (31), gives
\[
 \begin{split}
 B_WS_q&\le qf(w+b+O)+(K-1-q)P_w^q+(K-q)P_b^q-qZ_C-(q-1)J_{0w},\\
 B_1S_q&\le qft+(K-1-q)P^q+q(1+z)(b+O)+qfC-(q-1)J_0 .
 \end{split}\tag{32}
\]
Indeed summing the open-neighbor portion of (14) subtracts the self term. For the first bound use \(P_w^q-[w_g z_g/l]_M\le fb-P_b^q+fO-Z_C\), where \([\cdot]_M\) sums row counts divided by \(M\). This follows by writing \(w_g=z_g+o_g\) and \(lp_g^q-z_g=b_g+o_g-C_g-\delta_g^q\). The negative credit is \(Z_C=\sum_g C_g z_g/(lM)\); the remaining loss term \(\sum_g\delta_g^q z_g/(lM)\) can be dropped. Both the isolation credit and this credit enter the *same* sum. Its left side can simultaneously use \(K(f-\rho_H(W)/[2l]-c\Phi_H(W)/l)S_q\). For a conditional optimum on each row, use \(K(f-\rho_H(W)/[2l])S_q-KcV\), with \(V\) as in Section 5. The same replacement on the left applies in (38) and in both orders of the reversed neighborhood sums of Section 6 because the demand in (14) is a subset of \(W\). For the full bound use the truncation in Appendix A before (15). A demand restricted to \(W_H\) may use \(\rho_H(W_H)\) and \(\Phi_H(W_H)\) throughout (29). In particular the coefficient of \(P_w^3\) is \(K-4\), including its negative values.

For every capacity pair \(q,j\), let \(p=p_g^q\), \(v=p_h^{\prime j}\), \(u_g=z_g/l\), and \(u'_h=z'_h/k\) in the following display only. Summing over the union of each token's row and column in a weighted rectangle gives
\[
 S_q S'_j\le j f' P^q+q f P'^j-
 \left\langle p v+j p u'_h+q v u_g\right\rangle_D . \tag{33}
\]
Indeed the total product weight is \(S_qS'_j M\), every product vertex is dominated, the two closed-neighborhood contributions have the bounds (31), and the shared token has weight \(pv\).

The three subtractions in (33) are separate nonnegative variables in the LP. Set \(U=(1+z)/2\). From (7), \((p_g^q-U)_+\le(o_g+d'_g)/(2l)\). Truncating \(d_g\) at \((1+z)l\) proves \(\langle(p_g^q-U)_+\rangle_D\le f(O+d')\): on a row above the clip, \(2lp_g^q\le(1+z)l+o_g+d'_g-C_g\), whence \(C_g\le o_g+d'_g\). The excess of \(d_g\) above \((1+z)l\) is at most \(C_g\). When \(f\le U\) the loss is zero, and otherwise the two coefficients are \(U\) and \(f-U\). The product of nonnegative complements of the two clipped weights now gives
\[
 \langle pv\rangle_D\ge U'P^q+UP'^j-UU't-U'f(O+d')-Uf'(O'+d'{}').
\]
Also \(\langle(p_g^q-u_g)_+\rangle_D\le(1+z)(b+O)+f C\), by truncating at \((1+z)l\) and using \(d_g\le(1+z)l+C_g\). This compares each mixed subtraction to \(\langle pv\rangle_D\) at an error no larger than the last bound times the opposite coordinate cap.

For the proposed coefficient five, take both capacities equal to two and write \(e_g=(b_g+o_g-C_g-\delta_g^2)/l\), so \(u_g=p-e_g\). Define \(e'_h\) in the same way. On each token the signed correction in (33) is exactly \(-5pv+2pe'_h+2ve_g\). The coefficient has the suggested sign, but both error terms require control, and the product expectation itself can vanish.

There is no general positive-correlation inequality. Number four vertices from 0. Take \(E(G)=\{13,23\}\), \(E(H)=\{03,12,13,23\}\), packed sets \(\{0,1\}\) and \(\{0\}\), and tokens \((0,3),(1,1),(2,2),(3,0)\). Here \(k=2,l=1,t=2\). The two core vectors are \((1,0,0,0)\) and \((1/2,0,0,0)\). Their token moments are \(1/2,1/4\), so the proposed product-of-means lower bound is \(1/16\). All three overlap terms in (33) are exactly zero. The token incidence in a part enforces a positive *integer* occupancy at the appropriate endpoint, which does not force any of these mixed moments to be positive.

## 4. Two directions of domination and restricted demands

Write the joint token table as \(d_{ij}=|D\cap(i_G\times j_H)|/M\) for classes \(i,j\in\{a,b,w\}\), meaning packed centers, the rest of their neighborhoods, and the leftover region. Its column and row sums are the two original censuses. Disjointness of the packed blocks gives \(d_{aa}+d_{ab}\le xp+d'\). Every packed center pair requires one token on its row or column in its own pair of blocks, so \(d_{aa}+d_{ab}+d_{ba}\ge xp\) for the initial maximum pair. Let \(C_i\) be the credit summed on row class \(i\). These sum to \(C\), and each is at most \(d_{ib}+d_{iw}\).

Put \(x_W=\rho_G(W_G)/k\), \(\psi_W=\Phi_G(W_G)/k\). Consider the original leftover parts in \(H\), while asking to dominate only \(W_G\) in \(G\). Packed center rows of \(G\) cannot help. Noncenter rows of \(T_i\) and a cover of \(R_i\cap W_G\) suffice. The total size of these residuals divided by \(M\) is exactly \(d_{wb}+d_{ww}-C_w\). Likewise, in a packed column \(h\) use the token rows outside \(P_G\) and cover the missed rows in \(W_G\), whose total is at most \(d_{wb}\). Thus, with \(V=K(f'-x_W/2-c\psi_W)\),
\[
 Vf\le K(w-d_{aw})+d_{wb}+d_{ww}-C_w,\qquad
 Vp\le K(a-d_{aa})+d_{wb}. \tag{34}
\]
Each follows from (29), and using the unrestricted factor parameters also gives a valid bound. On \(P_G\) at most \(m_g\) parts are missed by \(N[g]\); every other part has a distinct token in \(N[g]\times W_H\). Summing over the disjoint neighborhoods gives \(xf\le d_{aw}+d_{bw}+d_{ab}+d_{aw}-C_a\). Restricting the weights in (31) to \(W_G\) gives \(d_{wb}+d_{ww}-C_w-\Delta_q\le q f\psi_W\).

For a second packing choose a maximum packing \(Q\) *inside* \(W_H\), of normalized size \(y_W\). Split its token mass into \(c_a,c_b,c_w\) according to the row class. Each is bounded by the matching entry of column \(w\). Let \(u,v\) count tokens in rows \(W_G\) above \((N[Q]\setminus Q)\cap W_H\) and \((N[Q]\setminus Q)\cap b_H\), respectively. No vertex of \(P_H\) is in \(N[Q]\). Its disjoint blocks must dominate \(W_G\), so
\[
 c_b+c_w+u+v\ge f'y_W,\quad 2(c_b+c_w)+u+v\ge(2f'-x_W)y_W.
\]
The second bound again pairs the rows missed by each center column. The remaining demand \(W_H\setminus N[Q]\) has covering number at least \((f-y_W)l\). Partition it by a minimum cover. Its projection count is at most \(w-d_{aw}-c_b-c_w-u\), and its residual count on \(W_G\) is at most \(d_{wb}+d_{ww}-c_w\). This proves the corresponding last inner-part inequality in the code by (1). The coefficient \(2f'-x_W\) is nonnegative since a packing in \(W_G\) requires at least its size in centers. Summing (7) only over \(Q\) charges its credits to the opposite \(W\) class. Summing (14) over \(Q\) charges neighbor tokens only outside \(P_H\), and in the \(W_G\)-only version only to \(W_G\) columns. These are precisely the full and restricted row bounds for \(c_a+c_b+c_w\). The ordinary score bounds apply since \(Q\) is a packing of the original graph.

Here is the weighted count of missed directions. Let \(A\subseteq V(G),B\subseteq V(H)\) and let \(\alpha,\beta\) be half-capped neighborhood-capacity-one weights supported there. Write \(s=[\alpha],s'=[\beta]'\). Let \(U\) be the sum over \(g\) of \(\alpha_g\) times the number of columns of \(B\) missed by \(D_g\), divided by \(M\). Define \(V\) in reverse. Use any supersets \(A^+\supseteq N[A], B^+\supseteq N[B]\). Put \(T_v=d(A^+,B), T_h=d(A,B^+)\), using \(d(E,F)=|D\cap(E\times F)|/M\). Write \(m=P_{B^+}(\alpha),n=P_B(\alpha)\), with \(m',n'\) the reversed quantities. If \(h\in B\) is missed horizontally at \(g\), an open vertical neighbor must have a token in column \(h\). The \(\alpha\)-weighted count there is at most the sum of \(1-\alpha_a\) over its tokens in rows \(a\in A^+\). There is an identical bound on horizontal witnesses. Multiplying these upper bounds by the complementary weights \(1/2-\beta_h\), \(1/2-\alpha_g\), and bounding the remaining counts by the total rectangle weight proves
\[
 (U+V)/2\le ss'+(T_v+T_h)/2-m-m'-(n+n')/2+\langle\alpha_g\beta_h\rangle_D . \tag{35}
\]
Indeed the two missed directions are disjoint and every token itself misses neither. The product term is subtracted once there and added once in each complementary expansion. It is at most \(\min(n,n')/2\). Also \(U\le T_v-n\), and \(U\ge K(\gamma_H(B)/l-\rho_H(B)/(2l)-c\Phi_H(B)/l)s-Km\) by (29). This proves the four full/leftover combinations. For \(A,B\) full, keeping only the full misses gives \((U+V)/2\le\psi_G\psi_H+t-3(m+m')/2+\langle\mu_g\mu'_h\rangle_D\). If the column weight is the indicator of \(P_H\), its open sources lie only in \(b_H\) and each such vertex sees at most one center. The same expansion gives \(U+V_P/2\le\psi_G y+t-a-P(\mu)+b/2-P_b(\mu)\), where \(V_P\) counts missed rows of the packed columns.

The code also uses (35)'s underlying expansion for clipped core weights \(\alpha=\min(p_g^q,U_0)\), \(U_0=(1+z)/2\); denote the opposite cap by \(V_0\). Their mass loss is at most \((O+d')/2\), and their token-moment loss at most \(f(O+d')\) by the truncation in Section 3. For any upper bound on the open load of the form \(h-b\alpha_g+\epsilon_g\), with \(\langle\epsilon_g\rangle_D\le e_0\), and reverse bound \(h'-b'\beta_h+\epsilon'_h\), the expansion gives
\[
 V_0 U+U_0 V\le ss'+(V_0h+U_0h')t-(h+U_0b')m'-(h'+V_0b)m
 +(b+b'-1)\langle\alpha_g\beta_h\rangle_D+V_0e_0+U_0e'_0 . \tag{36}
\]
Use \((h,b,e_0)=(1,1,0)\) for \(\mu\). For a clipped core take either \((qf,1,0)\) or \((q(f+p),q+1,q(1+z+f)(O+d'))\), with \(p\) the selected packing size ratio. For the latter, \(z_g/l\ge\alpha_g-p-(d'_g+o_g)/l\). The positive error in this estimate is at most \(f\), and summing it on tokens using the last bound in (7) gives the displayed error budget. Lower bounds on full and leftover missed counts use (29) separately.

For the three-layer version repeat the choice of a maximum packing in the current residual, then remove its *closed neighborhoods* from the demand. Let \(P_i,B_i,R_{i+1}\) be its centers, the remaining newly removed vertices, and the remaining demand, starting with \(R_0=V\). Distinct center layers are disjoint and have no edges between them. Write \(p_i,f_i,\psi_i\) for their normalized packing size, covering number of \(R_i\), and capped packing number of \(R_i\). All three sequences decrease weakly, \(f_{i+1}\ge f_i-p_i\), and \(2\psi_i\ge p_i+p_{i+1}\) by giving weight one-half on two disjoint packings. The last residual also has its three parameters. Let \(R_i^+\) exclude just the earlier packed centers, so \(N[R_i]\subseteq R_i^+\). Partition the token table by the six removed classes and the final remainder.

For selected rows in layer \(i\), the number of horizontal misses in any column class is bounded by its tokens in row classes \(B_0,\ldots,B_i\). Each open neighbor sees at most one selected row there. For an opposite center layer, at most its own center and its earlier or current boundary classes can cover it horizontally. These observations give both the upper and lower bounds on the directional-count variables. On a pair of selected center layers the two counts plus tokens in their intersection cannot exceed the number of center pairs. For arbitrary residuals the cover-by-parts proof of (34) gives
\[
 K(f_i-p_i/2-c\psi_i) f'_j
 \le K d(R_i^+,R'_j)+d(R_i,(R'_j)^+).
\]
Partition \(R'_j\) by a minimum cover; every row in \(R_i\) outside the projected neighborhoods must cover the corresponding part, using tokens whose columns are in \((R'_j)^+\). The same proof summed just over a selected row layer uses its directional missed count in (29). Finally (35) with \(K=2\) gives \((2f'_j-p'_j)\psi_i+(2f_i-p_i)\psi'_j-2\psi_i\psi'_j\le d(R_i^+,R'_j)+d(R_i,(R'_j)^+)\). These are the constraints in the layer calculation. Summing (7) over the disjoint later centers charges their credits to \(C_w\) only once.

## 5. A fractional cover carried by the leftover tokens

We give the required form of the construction of Hou and Lu. It works for any packing of size \(pl\). There exist integers \(0\le u_g\le b_g\) such that
\[
 \sum_g u_g/M\le A,\qquad
 \sum_{a\in N[g]}(w_a+u_a)\ge (1-p)l\quad\text{for every }g. \tag{37}
\]
For each packed block \(i\), let \(b_i(g)\) count its open tokens in row \(g\), let \(n_i(g)\) count *all* its tokens in rows \(N[g]\), and set \(v_i(g)=\min(b_i(g),n_i(g)-1)\). Each \(n_i(g)\ge1\) since the product cell over that block's center is dominated. Put \(L_g=\sum_{a\in N[g]}w_a\). The graph \(H\) has a cover of size at most \(L_g+\sum_i(1+v_i(g))\). Take all leftover token columns in those rows. For each packed block take either its center plus every open token in row \(g\), or all its token columns in \(N[g]\), whichever costs less. This covers all own-row token columns and their neighbors: each own-row token is retained as a column of the cover. Any remaining demand needs its own column in a neighboring row and is covered by the block choice or the leftover choice. Thus \(\sum_i v_i(g)\ge(1-p)l-L_g\).

Process the rows with \(L_g<(1-p)l\) in nondecreasing order of \(L_g\), retaining a row whenever it has no previously retained neighbor. Set \(u_g=\sum_i v_i(g)\) on the retained independent set and zero elsewhere. Every deficient row sees a retained row with at least its deficit, proving the neighborhood inequality. In each packed block remove \(v_i(g)\) open tokens at each retained row. The projection of the surviving block still dominates \(G\). At a retained row its closed neighborhood lost tokens only at itself, and at least one of its original \(n_i(g)\) survives. At another row any original token in its own block row survives, or the cell over the block center requires a neighboring center token, which always survives. At least \(k\) tokens per block remain, proving the total budget. This is the ordinary-domination instance of the residual-cover construction. [Hou and Lu, Theorem 3](https://www.sciencedirect.com/science/article/pii/S0012365X08004810)

Multiplying (37) by a capacity-one packing gives \((1-p)\psi_G\le t-p\), in fact with the uncapped parameter as well. If it is supported in \(W_G\), the \(w\)-tokens in rows \(P_G\) are unavailable, so the upper side is \(t-p-d_{aw}\). Define \(Z_w=\sum_g w_g z_g/(lM)\) and \(H_{aw}=\sum_g a_gw_g/(lM)\). Equations (31) and (37) give
\[
 (1-p)S_q\le qf(t-p)-qZ_w-(q-1)J_{0w}.
\]
In this calculation the sum of \(w_g+u_g\) is at most \((t-p)M\); the two subtractions use just its \(w_g\) part. The packing frequencies of \(Y_i\) and \(Y_i^0\) have closed load at most \(f-z_g/l\). The corresponding right side for either packing mass is \(f(t-p)-Z_w\). The packed-column isolated packings \(X_h\) have closed load at most \(p-a_g/l\), giving right side \(p(t-p)-H_{aw}\) for \((1-p)I\).

For each \(R_i\), (30) furnishes a capacity-one packing supported there of mass at least \((3(k-|T_i|)-|R_i|)/2\). It sees no neighborhood centered in \(T_i\). Multiplying by (37) and summing proves
\[
 (1-p)\{3(f-w+O)-(t-a-C)\}/2\le f(t-p)-Z_w .
\]
Similarly for the packed-column residuals the left side is \((1-p)\{3(p-a)-b\}/2\), and the right side is \(p(t-p)-H_{aw}\). From Section 3, \(Z_w\ge P_w^q+P_b^q-f(b+O)\). Cauchy–Schwarz on the original packed rows gives \(x Z_w\ge[d_{aw}-O]_+^2\), and using \(\mu_g\le1/2\) gives \(\psi_G Z_w\ge2[P_w(\mu)-O/2]_+^2\). The code uses tangents to the squares, valid also at zero denominators.

For the conditional estimates let \(U_g=W_H\setminus N[D_g]\). Its capped optimum \(\mu^g\) has zero closed load at every vertex of \(P_H\cup D_g\). For any row weight \(\alpha\) already used put \(V=\sum_g\alpha_g\Phi_H(U_g)/M\). Write \(E_\alpha=\sum_g\alpha_g\sum_{h\in P_H\cup D_g}|D^h|/(kM)\). It is at least \([\alpha]a\); it also exceeds \(\langle\alpha_g p_h^{\prime j}\rangle_D\) since \(p_h^{\prime j}\le |D^h|/k\). The clipping estimate following (33) supplies the LP lower bound for each of these products. Sum the full opposite (14) against \(\mu^g\); its closed load is zero on \(P_H\cup D_g\). Use each of the two degree estimates in (17) on this packing. Multiplication by \(\alpha_g\) and addition gives
\[
 (B'_1-(K-1)L')V\le[t+(K-1)D'_0/4][\alpha]-E_\alpha,
\]
and the version with \(L'\) replaced by \((1+z')/2\) and \(D'_0\) by \(a'+D'_0\) on the right. Always \(V\le[\alpha]\psi_{H,W}\). In the opposite leftover-only sum the analogous (18) bound for \(V\) uses \([\alpha](w'-d_{wa})\) for the neighbor term, \([\alpha](K+1)d_{bw}/4\) for open-block tokens, and \([\alpha](K-1)(C'_w+O')/4\) for the credit and repetitions. This follows because every \(\mu^g\) is supported on \(W_H\). Finally (29) on \(U_g\) itself gives (32), or (18) for \(\alpha=\mu\), with the product \([\alpha]\psi_H\) replaced by \(V\) in its left side. These arguments justify each conditional row separately.

## 6. Packed-block weights and the rows carrying the weight

For each packed column take a capacity-two core on \(S_h=V(G)\setminus N[D^h]\) by the construction of Section 2. Denote the aggregate weight by \(v_g\), its normalized mass by \(s_b\), and its three token moments by \(v_a,v_b,v_w\). Each incidence in \(S_h\) needs a token in that row in the open part of the block. In particular \(v_g\le b_g/l\) and \(v_g+a_g/l\le p\). Also \(b-s_b\le7B/3\). To see this, write \(s_0=\sum_h|S_h|/M\). Then \(B\ge b-s_0+\sum_h h_{S_h}/M\) by the cover inequality from Section 2, while \(b\ge s_0\) and \(s_0-s_b\le7\sum_h h_{S_h}/(3M)\). Restricting to \(W_G\) also gives \(d_{wb}\le2p\psi_W+7B/3\): at most the same total loss separates the restricted token and core counts.

Let \(j_g/l\) be the aggregate weight of the isolated packings \(X_h\) from Appendix A. These have mass \(I\), degree moment \(J\), and individual type moments \(j_a,j_b,j_w\). Then \(j_g/l\le b_g/l\), \(a_g+j_g\le pl\), and \(b-I\le2A\). Summing (7) gives all typewise upper bounds, including \(j_a+j_b\le pI+pd'\) and \(2j_w+j_b\le fI+p(C+O)\). The closed load of \(v\) is bounded by \(2(p-a_g/l)-j_g/l\) by isolation, while that of the \(X_h\) weight is at most \(p-a_g/l\). Summing the leftover row estimate against these two weights gives, with \(V=K(f-y_W/2-c\psi_{H,W})\) or its unrestricted counterpart,
\[
 V s_b\le2pw-2H_{aw}+(K-1)v_w+Kv_b-j_w,\qquad
 V I\le pw-H_{aw}+(K-1)j_w+Kj_b. \tag{38}
\]
Dropping a nonnegative amount from the subtraction in the first inequality is valid; the implemented lower variable for \(j_w\) is at least \(J-pI-pd'\).

For completeness, denote \(H_{ab}=\sum a_gb_g/(lM)\) and \(H_{az}=\sum a_gz_g/(lM)\). The elementary moment comparisons used in the code follow as below.

- \(0\le H_{aw}-H_{az}\le pO\), \(H_{aw}\le pw\), \(H_{az}\le fa\), \(H_{ab}\le pb\), from \(a_g/l\le p,z_g/l\le f\).
- \(0\le H_{ab}-v_a\le7pB/3\) and \(0\le H_{ab}-j_a\le p(b-I)\) by the two mass losses above. Also \(H_{aw}+v_w\le pw\) since \(v_g+a_g/l\le p\).
- Multiplying (7) by \(a_g/l\) and using \(a_g/l\le p\) gives \(2(H_{aw}+H_{ab})\le(1+z+p)a+pD_0\). In the other direction \(\alpha=H_{ab}+H_{aw}+\sum a_g^2/(lM)\); the last term is at least \(d_{aa}^2/x\) using only packed rows. The code uses tangents.
- The identity \(m_g=lp_g^q+\delta_g^q=b_g+w_g-C_g\) gives \(0\le H_{ab}+H_{aw}-P_a^q\le p(C+\Delta_q)\). Multiplying \(w_g/l\le p_g^q+(C_g+\delta_g^q)/l\) by \(v_g\le\min(p,b_g/l)\) gives \(v_w\le P_b^q+p(C+\Delta_q)\).
- To bound \(Z_w\) from below more closely, in \(P_w^q-Z_w\le\sum b_gz_g/(lM)+fO\), split \(b_g\) into \(j_g\), the remaining distinct occupied open blocks, and block repetitions. For the middle count use \(2z_g\le fl+C_g+o_g\) and its upper bound \(pl\). This gives \(Z_w\ge P_w^q-j_w-f(b-I)/2-p(C+O)/2-f(O+d')\).
- In summing (14) against \(v\) or \(\mu\), one may instead bound \(w_g/l\le p_g^q+(C_g+\delta_g^q)/l\) on the *neighbor* side. Symmetry of closed neighborhoods transfers the main term to (31). The error has coefficient at most \(2p\) for \(v\) and one for \(\mu\). Replacing \(z_g\) by \(w_g-o_g\) costs at most \(qpO\) or \(qO/2\), respectively. Subtract the ordinary own-row term when passing from closed to open neighborhoods. This proves the reversed sums in the certificate.

The row bins enforce these constraints on the same tokens. Divide \([0,1/2]\) into six equal intervals and include the remaining interval up to one. In each original row class, group rows by \(p_g^2\), where the superscript here denotes capacity two. For endpoints \(u,v\), let \(N\) be the number of these rows divided by \(k\), and give each count its partial sum on this group. If \(u=0\) outside the packed rows, omit \(N\) and the inequalities using it. Otherwise \(N\le t/u\), or \(N\le x\) on packed rows. The core mass in the group is \(s=b+w-C-\Delta\). It obeys
\[
 uN\le s\le vN,\quad a+b\le pN+d',\quad 2w+b\le fN+C+O,\quad s+w-O\le fN .
\]
Its three token moments are between \(u\) and \(v\) times the corresponding token counts. For the partial \(\mu\) mass \(m\) and token moments \(m_a,m_b,m_w\), we have \(m\le N/2\), each moment is at most half its count, and
\[
 um\le m_b+m_w\le vm+(C+\Delta)/2,\quad
 m_a+m_b\le pm+d'/2,\quad 2m_w+m_b\le fm+(C+O)/2.
\]
These follow by multiplying the row identity above and (7) by \(\mu_g\). Also \(m_w\le fm+O/2\) since \(w_g=z_g+o_g\). On each bin \(Z_w\le\min(fw,vw+f(C+\Delta+O))\): expand \(w_g=z_g+o_g\), then use \(z_g/l\le p_g^2+(C_g+\delta_g^2)/l\). Cauchy–Schwarz gives \(NZ_w\ge(w-O)^2\). The partial masses, moments and credits sum to their global values. Using interval upper endpoints for \(p,f,z\) only weakens these upper bounds.

The stronger bin version also keeps the partial \(X_h\) incidence mass, bad mass and three moments. Pointwise \(j_g\le zl+C_g+\mathrm{bad}_g\) by the cover exchange (8). Thus \(I_{\rm bin}\le zN+C+\mathrm{bad}\) whenever that bin retains \(N\). The total bad mass is at most both \(2A\) and \(B-F_0-d'\). The moment bounds on these incidences follow by the same multiplications, now with \(j_g/l\le p\). In particular \(uI_{\rm bin}\le j_b+j_w\le vI_{\rm bin}+p(C+\Delta)\). This conditional bound addresses the possibility of spreading good incidences over many low-degree rows.

## 7. Changing the packing

First use the two score-minimizing packings of (25). For any pair of selected packings, its joint table has the same margins and center-pair lower bound as in Section 4, with the *selected* size ratios in place of the maximum ones. The true packing ratio of the factor still bounds every extracted packing. All covering counts, (30), and the residual-cover inequalities (37) apply with the selected \(p\) and its actual residual. For an original maximum packing in the opposite factor, (7) also gives \(d(P_G,W_H)\ge a' -xp-d'\). This gives the second tangent lower bound on the scored \(Z_w\). For a mixture of choices the restriction of any original core to an alternative \(W_G\) has mass at least \(w'_{{\rm alt}}-a-C-\Delta_q\), even without its joint table, since at most \(a\) center tokens can lie there. This explains the comparisons between different choices. In applying (19) to the scored pair keep \(I=px-F_0\), \(F_0+d'\le B\) and \(J+2F_0\ge p m_G\); both upper bounds (9) remain valid. They give the displayed scored inequalities directly, including \((1-p)I\le p(t-p)\) from (37).

Uniform deletion has an exact first-moment test. Retain each packed center with probability \(\theta\). Because the packed neighborhoods are disjoint, the expected leftover count in row \(g\) is \(\theta w_g+(1-\theta)d_g\), the expected open count is \(\theta b_g\), and the expected surcharge budget is \(\theta A\). In the averaged version of (37) one may take \(\theta u_g\): its loads are bounded below by the convex combination of the old lower load \((1-p)l\) and the empty-packing load \(l\) from the full projection. The resulting bound is exactly \((1-\theta p)l\). Thus averaging this particular constraint under uniform deletion contributes no extra restriction. The graph verifier constructs the integer \(u_g\) and checks these loads at \(\theta=0,1/3,2/3,1\). The additive terms of Suen–Tarr and Zerbib likewise tend to zero after division by \(kl\) when both factors are copied equally often; the size-dependent counts retained above scale with \(kl\). [Suen and Tarr](https://doi.org/10.37236/15) [Zerbib](https://arxiv.org/abs/1706.03682)

One more packing can actually realize the *average* size and center mass of the isolated packed-column witnesses. Make disjoint copies of each factor. In their product, use an identical copy of \(D\) on every component pair. Size ratios, the two domination and maximum packing ratios and the minimized scores are unchanged. For example, an optimal score on a disjoint union is the mean of the per-copy scores, since both size and cost add and packings in different components never conflict. To choose a new packing of \(G\), take a copy for each packed column of the selected \(H\) packing and use its actual \(X_h\) in that copy. Repeat independently for the reverse orientation. Thus if the source packing has size ratio \(p\), the output has size and center mass ratios \(u,v\) satisfying \(pu=I\) and \(pv=J\). With an empty source both quantities on the right vanish and one may use the empty output packing. Original maximum packings are still available in every copy. Apply the same partition and scored-pair bounds to the two outputs, with their own \(u,v\). This proves the one additional generation in the full system. In the graph check the row counts are averaged over the copied components *before* multiplying them to compute \(P_w,P_b,Z_w\).

## 8. Exact computation and graph checks

### From a fixed-ratio exclusion to a universal theorem

Let \(T=u/v<1\) be the rational tested by the program. If some nonempty product had a dominating set of ratio \(t\le T\), take the disjoint union of \(v\) copies of \(G\) and keep \(H\). Domination numbers add over components, so the new denominator is \(vM\). Repeat the old set on every copy. It now has \(v|D|\le uM\) tokens. The product has at least \(vM\) vertices, so add arbitrary unused vertices until it has exactly \(uM\) tokens. Its new ratio is exactly \(T\). All the preceding inequalities hold for *any* dominating set, including this padded one. Consequently, excluding the single slice \(t=T\) suffices for every graph pair and requires no previously certified numerical lower bound.

Set \(x\le y\) by swapping the factors. Appendix A gives \(0\le x\le y\le T\) and \(y-x\le3T-2\). The verifier covers this entire region. It partitions the \(x\) interval into 48 equal strips. On each of the three slow central strips it also divides the \(x\) interval into six and the admissible encompassing \(y\) interval into fourteen. At each subsequent bisection the two closed children cover their parent. A box outside the ordered band is empty by the preceding inequalities. For every other discarded box, the verifier uses a positive rational lower bound on the constant zero objective in (27), a negative rational upper bound on a nonnegative combination of the rows, or incompatible rational bounds on one coordinate. To tighten a coordinate it applies (27) first to the coordinate and then to its negative, rounding outwards. A small box with no contradiction is an **unresolved** box and fails the certificate. Every bound and row used for rejection is evaluated in `fractions.Fraction`. HiGHS supplies candidate multipliers. Its feasibility status alone cannot reject a box.

The preliminary system, omitting the simultaneous restricted row credits, already excludes \(t=3467/5000\) by 368 exact parameter-box rejections. This run uses the same staged bisection and tightening as `staged_cover(F(3467,5000), workers, strong=False)` in `r3_frontier.py`. Adding the stronger inequalities preserves the exclusion.

The direct run at \(867/1250=0.6936\) left seven starting regions unresolved at its specified mesh, out of 297. In the zero-based numbering of the verifier these are \((15,2,0),(15,3,1),(15,4,1),(15,4,2),(15,5,1),(15,5,2)\) and the unsplit strip 16. The reported small rectangle in each is the first unresolved descendant. The remaining descendants of that starting region cannot be treated as certified.

A targeted check can combine two fixed slices. Disjoint copies preserve the ratios \(x,y\), because both the maximum packing number and domination number add over the components. Adding tokens to the copied dominating set changes neither factor. Consequently, a starting region excluded at \(0.6936\) is already excluded there for graphs with any lower ratio. One need only cover the seven *whole* starting regions again at the lower slice. `r3_refine.py` implements this division and the corresponding full replay. In its inner LP, fixed variables are substituted, and products of affine expressions are expanded in the elementary monomials already present by Appendix A. The bounds of removed variables are imposed after substitution. Among rows with the same linear part only the strongest is retained, after positive rescaling. These substitutions preserve every true graph assignment. The smaller LP therefore gives valid dual contradictions and coordinate bounds by (27). Both full-system witnesses are also projected into this smaller LP, where every row and bound is checked, and expanded back to their complete exact vectors. The high-slice run certified the other 290 starting regions. At \(1387/2000\) the targeted run covered all 120 starting subrectangles of the seven remaining regions. It used 113 exact rejections after removing geometrically empty pieces and subdividing where needed. A putative graph pair below \(1387/2000\) falls in one of these two sets of regions and can be padded to that set's excluded ratio. This proves the theorem.

### Why the old point fails and why the new point survives

At the rounded Round 2 point, \(x=y=0.0307083908\), \(\psi_G=\psi_H=0.4680076452\). Assign the entire match budget to triples. On the numbers given in Round 2, the recovered capacity-three mass is \(4201993871659534529/6250000000000000000\), about 0.672319. The capacity-two mass at those same rounded parameters is about 0.550952, so the difference is exactly 0.1213674443 in this substitution. Direct substitution at the original token moments satisfies the capacity-three and capacity-four row bounds at all eight slopes, including the negative coefficients at slopes two and three. It also satisfies all nine uncorrected core rectangles. The new mass by itself therefore does not rule out those parameters. In contrast, (35) at slope two for the full factors implies \(t\ge (2-x)\psi_G-\psi_G^2\) in this symmetric case. To see the cancellation, (29) yields \(U\ge(2-y)\psi_G-2m\) and its reverse. Substitute into (35) and use \(2\langle\mu_g\mu'_h\rangle_D\le\min(m,m')\le(m+m')/2\). This gives \(2t\ge(2-y)\psi_G+(2-x)\psi_H-2\psi_G\psi_H\). At the old parameters the right-hand requirement on \(t\) exceeds 0.70261. This is a calculation at one parameter choice.

Here are exact coordinates of the intermediate scalar point, before both row credits are applied to the restricted demand. A superscript on \(S\) denotes capacity. The complete two-orientation vector is in `r3_obstruction.py`.

| Quantity | Exact value |
|---|---:|
| \(t\) | \(3471/5000\) |
| \(x=y\) | \(219/1000\) |
| \(\psi_G=\psi_H\) | \(3641/8834\) |
| \(S_2\) | \(4941/9583\) |
| \(S_3=S_4\) | \(1645/3148\) |
| \(h_3\) in the displayed first orientation | \(629301/211170988\) |
| \(h_4,h_5,O,d'\) in that orientation | \(0,0,0,0\) |
| \(z\) | \(1/100000\) |
| Two successive extracted packing-size ratios | \(962/4957,\ 332/1761\) |

Now the gain from the third capacity is only \(S_3-S_2\simeq0.00695346\). The scored packing and the first residual packing both have size ratio \(219/1000-1/10000000\), strictly below the original maximum. The witness verifies the exact positive-part equation (23), not just its lower inequalities. With its specified anchors every product simplifies exactly; the unsampled function in (16) also takes its value at a single threshold. The independent replay in the wider model recomputes every lifted product as the ordinary rational product of its two factors. It separately checks every continuous Cauchy inequality, including four in the additional generation.

There is an exact obstruction even to repeating the specific replacement in Section 7 indefinitely. Label the first two outputs \(U,V\). In each orientation the size of the source \(V\) times the opposite size of \(U\) equals \(I_V\); the size of \(V\) times the opposite center mass of \(U\) equals \(J_V\). These four identities are checked with fractions. They are exactly the transition equations back to \(U\). Every state retains the original minimized score and maximum-packing parameters. Hence the same two verified states can follow each other in either order forever. These are feasible numbers for the intermediate counting inequalities. In the complete system, use \(q=2,K=91/22\) in the restricted form of (32). At this point the right side minus the left is exactly \(-333434038217737663681656135075997/5871734448285752312700000000000000\). Thus the combination excludes the point despite the periodic packing construction.

### Obstructions for the full system

At \(t=6939/10000=0.6939\) the combined estimates, the exact differences of the three core losses, and all 54 continuous Cauchy inequalities admit a rational solution. Both factors have the following coordinates. The vector in `r3_min_witness.py` also specifies every entry of the joint tables, conditional optima and degree moments.

| Quantity | Exact value |
|---|---:|
| \(x=y\) | \(11/50\) |
| \(\psi_G=\psi_H\) | \(3811/8771\) |
| \(S_2=S_3\) | \(3393/6590\) |
| \(S_4\) | \(2841/5456\) |
| \(h_3\) | \(0\) |
| \(h_4\) | \(104991/35955040\) |
| \(z\) | \(1/100000\) |

The Fano-triple contribution vanishes exactly. Raising capacity from two to three recovers zero mass, and raising it from three to four recovers about 0.00584013. This point survives the estimate that excludes the intermediate point at 0.6942. Its first orientation has \(A\simeq0.03858665\) and \(C\simeq0.03788513\). Together they account for about 93.6% of the budget \(3t-2=0.0817\). Here \(A\) measures the excess tokens in packed blocks above their basic domination requirement, and \(C\) measures the excess noncenter row tokens above the number of leftover parts that require coverage from those rows. This identifies the main surviving terms in this specific obstruction.

Requiring the same replacement to work for arbitrarily many generations gives a second obstruction. At \(t=139/200=0.695\) and \(x=y=11/50\), a three-step cycle satisfies the complete inequalities. Its size ratios in sequence are \(172/993,11/50,11/50\); the two equal sizes can carry different center masses. The exact return equations take the third state back to the first, as in the two-state calculation above. Here \(h_3=h_4=0\) and \(S_2=S_3=S_4=559/1101\). `r3_witness_data.py` gives the coordinates, and `r3_obstruction.py` verifies all 62 continuous Cauchy inequalities and the periodic transitions. These two obstructions establish upper limits on the corresponding methods. Neither is known to be realizable by a pair of graphs. The fixed-slice proof uses a graph construction to pass between ratios. For the nonlinear scalar system itself, we also checked the entire interval \(691/1000\le t\le693/1000\). The preliminary outer LP rejects every box there, in 217 rejections: 139 in the 47 ordinary strips, 78 in the subdivisions of strip 14. The rational finite-mesh minimum below already excludes all smaller ratios through \(691/1000\). Thus its nonlinear infimum lies in \([693/1000,6939/10000]\). Its precise value remains undetermined. The interval run can be reproduced with `cover(F(693,1000), F(691,1000), F(1,3000), 8, subdivide=(14,), strong=False, split_mesh=F(1,2500))` from `r3_frontier.py`.

### Reproduction

| Script | Part to audit |
|---|---|
| `r3_certificates.py` | The two orientations of the core, row, rectangle and residual-cover inequalities in Sections 2–6. The last rows combine the local demand, the isolation credit and the row credit. |
| `r3_layers.py`, `r3_scored.py`, `r3_bins.py` | The successive residual packings in Section 4, the change of packing in Section 7 and the row intervals in Section 6, respectively. |
| `r3_frontier.py`, `r3_search.py` | The covering of the ordered parameter region and rational checks of (27), including the elastic-LP fallback. |
| `r3_refine.py`, `r3_compact.py` | The targeted recheck of all seven unresolved regions, the two-ratio graph argument and exact substitution in the lifted LP. |
| `r3_curves.py`, `r3_obstruction.py` | The continuous quadratic constraints, exact products and packing return identities at the stated witnesses. |

Run in the directory containing this report. The scripts use the existing Round 1 and Round 2 modules. Python 3.13.13 and the versions shown below reproduce the calculation. Use ordinary Python execution with assertions enabled.

```sh
uv run --python 3.13.13 --with numpy==2.5.5 --with scipy==1.18.1 --with highspy==1.16.1 python r3_certificates.py
uv run --python 3.13.13 --with numpy==2.5.5 --with scipy==1.18.1 --with highspy==1.16.1 --with networkx==3.7 python r3_stress.py
uv run --python 3.13.13 --with numpy==2.5.5 --with scipy==1.18.1 --with highspy==1.16.1 --with python-flint==0.9.0 python r3_optimize.py
```

`r3_witness.py --reconstruct primary` and `r3_witness.py --reconstruct periodic` regenerate witnesses from their fixed nonlinear coordinates, without using the stored remaining coordinates. Use the same `uv` dependencies as for `r3_optimize.py`. Both reconstructions were run and their full rational outputs passed the independent replay.

`r3_certificates.py --quick` replays the old point, the rejected two-state point and the two full-system obstructions. The default reruns the 290 upper-slice regions and all seven lower-slice regions. Below are the exact point-replay and region-verification outputs in default invocation order. For this calculation the two region batches were verified separately, as detailed above.

```text
R2 point, capacities 3 and 4: full recovery and all tested raw row/rectangle inequalities pass
R2 point, capacity-3 mass and smallest W-row slack: 4201993871659534529/6250000000000000000 4042888213122547652589800159/62500000000000000000000000000
disjoint-direction lower bound at its factor parameters: 439132732980100983/625000000000000000
exact violation: 8548395480100983/625000000000000000
preliminary two-step cycle excluded by the joint row credit: 333434038217737663681656135075997/5871734448285752312700000000000000
full-system rational obstruction t, x, y: 139/200 11/50 11/50
pinned coordinates and inequalities: 1361 5023
coordinates and inequalities at exact products: 4414 21493
continuous Cauchy bounds checked: 62
verified packing period: 3
full-system rational obstruction t, x, y: 6939/10000 11/50 11/50
pinned coordinates and inequalities: 1251 4579
coordinates and inequalities at exact products: 3852 18725
continuous Cauchy bounds checked: 54
starting regions excluded at 867/1250: 290
remaining starting regions covered at 1387/2000: 7
lower-slice parameter boxes excluded by exact arithmetic: 113
universal lower bound by disjoint copies and padding: 1387/2000
```

The finite LP optimum depends on its mesh. The default experiment in `r3_optimize.py` uses \(2/3\le t\le347/500\), 32 equally spaced intervals on both packing ratios, all the Round 3 rows, and outward rational tightening from the inherited model on each box. The ordered band intersects 150 of the squares. The program orders these by rigorous dual lower bounds. On a candidate box it reconstructs the simplex basis over the rationals, checks the primal coordinates against every row and bound, and verifies that the dual bound equals the primal objective. Its exact minimum is
\[
 \frac{79135994280546404886788189}{114302818686091136224000000}
 = 0.6923363324738029\ldots,
\]
on \([3123/16000,347/1600]^2\). `--full` prints the exact minimizing vertex. Coarse variable intervals make this finite LP weaker than the adaptive threshold proof. As additional resolution checks, the model before the simultaneous row credits, with upper endpoint \(3471/5000\), had exact minima \(3920414014582043/5677590000000000\) on a 12-by-12 mesh and \(861527557088823974672562559861/1244384910653442708488064000000\) on a 32-by-32 mesh. These can be reproduced with `--preliminary --grid-upper 3471/5000` and the respective `--grid` value.

For every nonempty atlas factor through seven vertices, the graph test constructs a product with a three-vertex path or four-cycle and evaluates the new product rows on its actual counts. It also checks every demand subset for the local results. It checks all factor pairs through four vertices with optimum product dominating sets and exhaustively checks every dominating set for pairs through three vertices. The larger cases exercise fractional triples, nontrivial residuals, scored packings, repeated partitions, and directional overlap. Floating-point candidates in the local fraction computations are reconstructed and verified exactly. None of these finite graph tests is used to infer universality. `r3_stress.py` printed

```text
small atlas optimal products 171 exhaustive dominating sets 2530
named families 14, product dominating sets 210
full atlas nonempty factors 1252 demand subsets 144922
local parameters: eight slopes, capped and uncapped optima, integral capacities 2, 3, 4
split square m,arity,vertices,gamma,residual 5 2 30 4 1
split square m,arity,vertices,gamma,residual 8 2 246 7 3
split square m,arity,vertices,gamma,residual 9 3 933 7 5
Fano cover, points, cap2 loss, cap3 loss, cap4 loss
blocks 1 3 7 7/3 0 0
blocks 2 6 14 14/3 0 0
four-vertex overlap example: three corrections 0, 0, 0; product of means 1/16
all exact graph comparisons passed
```

## Appendix A. Underlying partition inequalities

The following derivation is included so that the universal argument can be read without opening the Round 2 report. Its references to a second partition designate the original score-minimizing choice. Sections 2–7 above add the further constraints.

### A.1. Definitions and the partition count

All graphs are finite, simple and undirected. An empty factor gives zero on both sides. For nonempty factors put \(k=\gamma(G),\ l=\gamma(H),\ M=kl\), and let \(D\) be any dominating set in \(G\square H\). Write \(d_g=|\{h:(g,h)\in D\}|\), \(t=|D|/M\), \(e=3t-2\). A *packing* is a set with pairwise disjoint closed neighborhoods. Write \(u=\rho(G),v=\rho(H), x=u/k,y=v/l\). Vertices dominating a demand set can be chosen anywhere in its graph. Write \(\gamma_F(S)\) for their minimum number. Pair vertices of \(S\) having a common dominator until no pair remains. The survivors form a packing \(X\), and one center per pair and one per survivor give
\[
 2\gamma_F(S)\le |S|+|X|\le |S|+\rho(F). \tag{1}
\]

The following partition originates with Aliabadi and Krop. [Aliabadi and Krop, arXiv:2607.01109](https://arxiv.org/abs/2607.01109v3)

Select a packing \(P\) in \(H\), initially of any size \(r\). Put \(p=r/l\), \(W=V(H)\setminus N[P]\), \(s=\gamma_H(W)\), \(f=s/l\), \(z=p+f-1\). We have \(0\le z\le p\) because \(P\) and the \(s\) centers dominate \(H\), and \(s\le l\). Partition \(W\) into parts \(\pi_i\) assigned to these centers. Define \(T_i=\{g:D_g\cap\pi_i\ne\varnothing\}\) and \(R_i=V(G)\setminus N[T_i]\). The tokens in row \(g\in R_i\) must dominate all of \(\pi_i\) from that row. Their columns outside \(P\), and the original centers for all remaining parts, dominate \(W\).

Use integer counts with subscript \(g\) and divide global counts by \(M\). In row \(g\) let \(a_g,b_g,w_g\) count tokens above \(P,N[P]\setminus P,W\), let \(m_g=\#\{i:g\in R_i\}\), \(z_g=\#\{i:g\in T_i\}\). The last observation gives \(C_g=b_g+w_g-m_g\ge0\). Put \(o_g=w_g-z_g\ge0\). Lowercase \(a,b,w\) and uppercase \(C,O\) are the corresponding sums divided by \(M\). Put
\[
 A=a+b-p,\quad B=2a+b-p(2-x),\quad
 E=2w+M^{-1}\sum_i|R_i|-f(2-x).
\]
For every \(h\in P\), all rows with a token in \(N[h]\) dominate \(G\). The neighborhoods are disjoint, giving \(A\ge0\). Write \(Z_h=D^h\) for the token rows in column \(h\), and \(S_h=V(G)\setminus N[Z_h]\). Each vertex of \(S_h\) has an own-row token above the open neighborhood of \(h\). Equation (1) gives \(2k\le2|Z_h|+|S_h|+u\); summing proves \(B\ge0\). Similarly \(2k\le2|T_i|+|R_i|+u\), and \(\sum_i|T_i|=M(w-O)\) proves \(E\ge2O\). Expansion now gives
\[
 A+B+C+E+(2-x)z=e+x-p,\quad a=p(1-x)+B-A,\quad b=px+2A-B,\quad w=t-p-A. \tag{2}
\]
Taking maximum packings first in each direction shows \(e\ge |x-y|\), \(t\ge\max(x,y,2/3)\). We henceforth need only consider \(t\le0.70\). Swapping the factors allows \(x\le y\) when optimizing.

### A.2. Exactly how much the fractional core costs

On a demand \(R\), maximize \(\sum c_g\) with \(0\le c_g\le1\), support in \(R\), and \(\sum_{g\in N[a]}c_g\le2\) for every \(a\). Its LP dual minimizes \(2\sum_a v_a+\sum_{g\in R}b_g\) subject to \(v,b\ge0\) and \(\sum_{a\in N[g]}v_a+b_g\ge1\). The upper coordinate bounds matter: a singleton demand has value one and twice its fractional domination number is two.

Greedily remove *entire* intersections of size \(j\ge4\) with a closed neighborhood until none remains. Charge \(j-2\) to a counter \(h_R\) for each. In the remainder the neighborhoods of size three form a triple hypergraph. Take a maximum matching of its triples and add its size \(\nu\) to \(h_R\). Remove those triples, then apply (1) to obtain the packing \(Y\). Using one center per removed group and the pair cover gives
\[
 2\gamma_G(R)\le |R|-h_R+|Y|. \tag{3}
\]
Independently choose an optimal fractional core \(c\) on the original \(R\). Its loss satisfies
\[
 |R|-\sum c_g\le \tfrac73 h_R. \tag{4}
\]
Here are the details. On the remainder after the large groups, the least loss is the fractional transversal number of the triples, by putting \(c_g=1-d_g\). A transversal can be truncated at one. LP duality identifies its minimum with the fractional matching number. An extreme optimal fractional matching on triples has an edge of weight at least \(1/3\) whenever it is nonempty. Indeed, the number of tight vertex constraints is at least the number of positive variables, by the rank condition for an extreme point. There are at most three times as many incident pairs as positive variables, so some tight vertex has at most three positive incident edges. For an edge of weight at least \(1/3\), the sum of weights of all edges meeting it is at most \(3-2/3=7/3\), by summing its three vertex loads and correcting the triple counting of the edge itself. Delete all meeting edges and reoptimize. Induction bounds the initial optimum by \(7\nu/3\), since the chosen edges form a matching. Finally each previously removed group loses at most \(j\le2(j-2)\) weight. This proves (4).

**Sharpness.** Use \(n\) disjoint copies of the seven points of the Fano plane as independent demand vertices. Take a clique of centers, one for each Fano line and one for every pair of demand vertices, incident to the specified points. All demand pairs share a center, and the graph has packing number one. A feasible core gives weight \(2/3\) to each point. Summing the seven line constraints in each copy proves optimality. Its loss is \(7n/3\). Three concurrent lines cover each copy. Within any copy, one chosen line covers three points, two lines cover five, and three or more lines cover at most seven. Thus the number covered by lines is at most twice their number plus one per copy. Pair centers cover at most two each, and a point can be replaced by an incident center. Hence \(\gamma(R)=3n\). The ratio of the loss to \(|R|+\rho-2\gamma(R)=n+1\) tends to \(7/3\). For the counter \(h_R=n\) equality is exact. This rules out keeping two units of weight from *every* triple for a loss of only one per unit of budget. For integral cores the Fano lines also show that a triple-free subset of a copy has at most four points: five points determine ten pairs, more than the seven lines could hold without a triple. Four are attained by the complement of a line. Integral loss three per copy is possible.

Apply (3) and (4) to every \(R_i\). Use \(h=\sum h_{R_i}/M\), \(Y=\sum |Y_i|/M\), \(\Delta=\sum_i(|R_i|-\sum_g c_{ig})/M\), \(S=\sum_{ig}c_{ig}/M\). Because \(T_i\) and a cover of \(R_i\) dominate \(G\), summing yields
\[
 0\le fx-Y\le E-2O-h,\quad 0\le\Delta\le7h/3,\quad S=t-a-C-\Delta. \tag{5}
\]
The proposed Round 1 leftover exchange works with the original integer triple cores as well. If \(q_i\) whole triples were deleted before pairing, (3) holds with \(h_{R_i}=q_i\); this gives exactly the proposed budget for the lost packing sizes. The packing \(Y_i\) in (5) need not lie in the separately optimized fractional core.

Define \(\psi_G\) as the largest total of a packing weight \(0\le\mu_g\le1/2\), \(\sum_{g\in N[a]}\mu_g\le1\), divided by \(k\). Then \(x/2\le\psi_G\), \(S\le2f\psi_G\). The projections onto \(H\) of all tokens in rows \(N[g]\) dominate \(H\), so \(l\le\sum_{a\in N[g]}d_a\). Multiply by any capacity-one packing weight and sum to get Fisher's bound \(t\ge\gamma_f(G)/k\ge\psi_G\). This proof applies also with the factors exchanged.

For *any* demand \(T\) in factor \(F\), write \(\Phi_F=\psi_F\gamma(F)\). The following four affine upper bounds hold:
\[
 \gamma_F(T)\le |T|/K+c\Phi_F+\rho(F)/2,
 \quad(K,c)\in\{(2,0),(7/2,3/7),(4,15/28),(5,103/140)\}. \tag{6}
\]
The first is (1). For the second, combine (3), (4) and \(\sum c_g\le2\Phi_F\) to eliminate \(h_T\). To advance from slope \(K_0\) to integer \(K\), remove disjoint entire neighborhood intersections of size at least \(K\). The residual has size at most \((K-1)\Phi_F\), since uniform weight \(1/(K-1)\) on it is feasible for \(\Phi_F\). Pay \(1/K\) per removed point and use the preceding bound on the residual. This adds \((K-1)(1/K_0-1/K)\) to the previous coefficient \(c\).

### A.3. Row counts and two packings charged to the same tokens

Let \(d'_g\) count repeated token rows within the packing blocks: it is \(a_g+b_g\) minus the number of blocks \(N[h]\) having any token in row \(g\). Write \(d'=\sum_g d'_g/M\), \(D_0=C+O+d'\), \(L=(f+2p)/2\). Since each block projects onto at least \(k\) distinct rows, \(d'\le A\). The stronger \(d'\le B\) follows below. Directly from the definitions,
\[
 m_g+z_g\le s,\quad a_g+b_g\le r+d'_g,\quad
 2w_g+b_g\le s+C_g+o_g,
\]
\[
 2d_g\le (1+z)l+a_g+C_g+o_g+d'_g\le2Ll+C_g+o_g+d'_g,
 \qquad d_g\le(1+z)l+o_g+d'_g. \tag{7}
\]
The final inequality counts the occupied parts of both kinds directly.

For each packed column \(h\) use the induced graph on \(S_h\) from Section 1. Its nonisolated vertices can be dominated by at most half their number. In each nontrivial connected component take the smaller color class of a spanning tree. On the isolated vertices use (1) and call the surviving packing \(X_h\). The two covers together yield \(2k\le2|Z_h|+|S_h|+|X_h|\). Call an incidence \(g\in X_h\) good when row \(g\) dominates all of \(N[h]\). Otherwise some column in that block needs a token in a neighboring row \(a\). Its column differs from \(h\) because row \(g\) itself has a token above a neighbor of \(h\). Its row is outside both \(S_h\) and \(Z_h\), by isolation and the definition of \(S_h\). For a fixed block such witness rows are distinct since \(X_h\) is a packing. The number of open-neighborhood tokens in excess of \(|S_h|\) is exactly the number of repeated rows in the block plus the number of distinct projected rows outside \(S_h\cup Z_h\). Consequently, with \(I=\sum_h|X_h|/M\), \(F_0=px-I\),
\[
 F_0+\#\mathrm{bad}/M+d'\le B,\qquad \#\mathrm{bad}/M\le2A. \tag{8}
\]
For the second bound reserve one own-row token for each incidence. The witness for a bad incidence is unreserved and different incidences use different tokens. Hence \(\#\mathrm{bad}/M\le b-I=2A-B+F_0\le2A\).

A good incidence saves one packing center in the row cover of \(H\). Indeed, that row covers the entire block without using the center itself, since \(g\in S_h\). Other packing centers do not meet the block. The row's noncenter tokens, the original centers of uncredited leftover parts and the other packing centers cover \(H\). Thus a row's number of good incidences is at most \(zl+C_g\).

Write \(j_g\) for all its incidences and \(J=\sum_g j_gd_g/(lM)\). Since each incidence lacks its packing-center token, \(a_g\le r-j_g\). After subtracting \((o_g+d'_g)/2\) from \(d_g\) and truncating below at zero, the remaining weight \(d_g^0\) is at most \(Ll+(C_g-j_g)/2\). If \(C_g\ge j_g\), this implies \(d_g^0 j_g\le LlC_g\) since \(j_g/2\le Ll\). Otherwise \(d_g^0\le Ll\) and \(j_g\le zl+C_g+\mathrm{bad}_g\). Summation gives both bounds
\[
 J\le zt+L(C+B-F_0-d')+p(o+d')/2,
 \qquad J\le zt+L(C+2A)+p(o+d')/2, \tag{9}
\]
where \(o=O\). These estimates also apply to any subset of rows, using their partial sums, with \(zt\) an upper bound for the corresponding first term.

Fix a maximum packing \(P_G\) in the opposite factor. Let \(a'\) be its center token mass, \(b_{00}=|D\cap(P_G\times P)|/M\), and \(C_P=\sum_{g\in P_G}C_g/M\). Thus \(0\le b_{00}\le xp\), \(b_{00}\le a\), \(0\le C_P\le C\). Summing (7) only over these rows proves
\[
 2a'\le (1+z)x+b_{00}+C_P+d'+O. \tag{10}
\]
At most \((xp-b_{00})M\) of the incidences in (8) lie in these rows: each needs a distinct missing pair of packing centers. Apply (9) outside \(P_G\) and bound the inside weights first by the middle, then by the last bound in (7). This gives two further upper bounds for \(J\), with \(U=zt+L(C-C_P+B-F_0-d')\):
\[
 J\le U+L(xp-b_{00})+p(d'+O+C_P)/2,
 \quad J\le U+(1+z)(xp-b_{00})+p(d'+O). \tag{11}
\]
Define \(Z_C=\sum_g z_gC_g/(lM)\). On \(P_G\), \(C_g\le b_g+z_g+o_g\) and \(\sum b_g/M\le xp-b_{00}+d'\). It follows by Cauchy–Schwarz that
\[
 xZ_C\ge [C_P-xp+b_{00}-d'-O]_+^2. \tag{12}
\]
Indeed \(z_g C_g\ge[C_g-b_g-o_g]_+^2\). The linear certificate uses the consequences \(Z_C\ge2v_0(C_P-xp+b_{00}-d'-O)-v_0^2x\) for \(v_0=0,1/16,\ldots,1\).

### A.4. Row domination, including the leftover region alone

Set \(p_g=\sum_i c_{ig}/l\), \(\delta_g=m_g-lp_g\), \(n_g=b_g+w_g\). Thus \(0\le p_g\le n_g/l\), \(p_g+z_g/l\le f\), and \(\sum\delta_g/M=\Delta\). Write \(P_a=\sum a_gp_g/M\) and analogously \(P_b,P_w,P=P_a+P_b+P_w\). In particular \(P_j\le f j\) for \(j=a,b,w\). The following inequalities keep track of the same row's occupancy in both kinds of parts:
\[
 P_a+P_b\le pS+fd',\quad 2P_w+P_b\le fS+f(C+O),\quad
 2P\le(1+z)S+P_a+fD_0,\quad
 2P_b\le(1+z)b+fd'+pO. \tag{13}
\]
The first three follow by multiplying (7) and the block bound by \(p_g\). For the last, \(2lp_g\le2m_g\le s+b_g+o_g-C_g\le (1+z)l+d'_g+o_g\). Apply it to \(\min(b_g,r)\), bounding its coefficient on the error terms by \(r\); use \(p_g\le f\) on the excess. Since \(\sum (b_g-r)_+/M\le d'\) and \(f+p=1+z\), the displayed bound follows. The nonnegative coefficient on this excess may be replaced by zero when \(f<p\): in that case the elementary bound \(2P_b\le2fb\le(f+p)b\) suffices.

Fix a slope \((K,c)\) of (6); set \(B_1=K(1-y/2-c\psi_H)\), \(B_W=K(f-y/2-c\psi_H)\). For row \(g\), the columns missed by its own-row tokens need tokens in open neighboring rows. On \(W\), tokens above \(P\) cover none of the demand. Apply (6) to the missed demand in each case and add the own-row cover. This proves
\[
 B_1l\le Kd_g+\sum_{a\in N(g)}d_a,\qquad
 B_Wl\le Kn_g+\sum_{a\in N(g)}w_a. \tag{14}
\]
For \(K=2\) the second inequality also holds with the sharper unnormalized left side \(2s-\rho_H(W)\), where the packing is required to lie in \(W\).

In summing (14) against \(p_g\), each closed neighborhood has load at most \(2(f-z_g/l)\), by the capacity constraints of the cores and their disjointness from \(N[T_i]\). The open-neighborhood bound subtracts its own \(p_g\). For the full row estimate use
\[
 M^{-1}\sum_g d_g(p_g-z_g/l)\le(1+z)(b+O)+fC.
\]
Indeed \(p_g-z_g/l\le(b_g+o_g)/l\), and \(d_g\le(1+z)l+C_g\) since \(m_g\le s, a_g\le r\). Truncate the token count at \((1+z)l\) where the difference is positive. For the \(W\) estimate use the exact identity \(lp_g-z_g=b_g+o_g-C_g-\delta_g\). Writing \(w_g=z_g+o_g\) gives
\[
 M^{-1}\sum_g w_g(p_g-z_g/l)\le M^{-1}\sum_g (b_gz_g/l+o_gp_g)-Z_C.
\]
Using \(p_g+z_g/l\le f\) now gives
\[
 B_1S\le2ft+(K-3)P+2(1+z)(b+O)+2fC,
\]
\[
 B_WS\le2f(w+b+O)+(K-3)P_w+(K-2)P_b-2Z_C. \tag{15}
\]

Different rows may use different slopes. For \(K>2\) write \(b_*=K-2\), \(c_*=K+2\), \(a_*=f-y/2-Kc\psi_H/b_*\). Taking the stronger of the \(K\) and 2 bounds in each row adds \(b_*[n_g/l-a_*]_+\) to the required number of neighbor tokens in the \(K\) estimate. Write \(H_*=M^{-1}\sum_g lp_g[n_g/l-a_*]_+\). Set \(u_g=\min(b_g/l,p)\). Since \(p_g\le n_g/l\),
\[
 u_gp_g-p_g[n_g/l-a_*]_+\le u_g\max(a_*,p).
\]
This follows separately for \(p_g\le\max(a_*,p)\) and \(p_g\) above it, where \(u_g\le p_g\). Thus \(P_b-H_*\le b\max(a_*,p)+fd'\), and this expression may replace \(P_b\) in (15).

There is a second useful bound. In the summation before (15), the terms involving the \(b\) tokens have coefficients \(Kp_g+2z_g/l\). On the repeated tokens their coefficient is at most \(Kf\), because \(p_g+z_g/l\le f\). On the others use \(z_g/l\le p_g-u_g+(C_g+\delta_g)/l\). This costs at most \(2p(C+\Delta)\) in total. Subtract the gain \(b_*H_*\) from choosing the better row slope. For \(u_g>0\), the remaining coefficient per token is bounded by the supremum of
\[
 c_*v-2u-b_*v[v-a_*]_+/u,\qquad v\ge0,\quad 0<u\le p.
\]
An upper bound \(H_K(a_*,p)\) is as follows. Put \(a_+=\max(a_*,0)\). If \(p=0\) or \(b_*a_+\ge c_*p\), use \(c_*a_+\). Otherwise use the larger of \(c_*a_+\) and \((c_*p+b_*a_+)^2/(4b_*p)-2p\). To verify it, maximize first in \(v\). For \(u\le b_*a_+/c_*\) the maximum is \(c_*a_+-2u\). Otherwise it is \((c_*u+b_*a_+)^2/(4b_*u)-2u\), a convex function of \(u\); its maximum on the remaining interval occurs at an endpoint. This bound is nondecreasing in \(p\) by the supremum description. It is convex in \(a_*\): for fixed \(u\) the quadratic branch joins its linear continuation with identical derivative at \(a_+=c_*u/b_*\); taking their supremum and replacing negative arguments by zero preserves convexity and monotonicity. We obtain
\[
 B_WS\le 2f(w+O)+(K-3)P_w+H_K(a_*,p)b+2p(\Delta+C)+Kfd'-2Z_C. \tag{16}
\]

### A.5. Fractional weights, rectangles and the cost of changing packings

Take an optimal capped weight \(\mu\) defining \(\psi_G\), and write \(m_\mu=M^{-1}\sum_g\mu_g d_g\), \(\alpha=(lM)^{-1}\sum_g a_gd_g\). From (7), the capacity of \(\mu\), and \(\mu_g\le1/2\),
\[
 m_\mu\le L\psi_G+D_0/4,\qquad
 2m_\mu\le(1+z)\psi_G+(a+D_0)/2,\qquad
 B_1\psi_G\le t+(K-1)m_\mu. \tag{17}
\]
For the last inequality sum (14) with weights \(\mu_g\), subtracting the self term from each closed neighborhood. The \(W\)-only version gives
\[
 B_W\psi_G\le w+(K-1)f\psi_G/2+(K+1)b/4+(K-1)(C+O)/4. \tag{18}
\]
Indeed let \(m_w,m_b\) denote the analogous two weighted masses. The immediate bound is \(w+(K-1)m_w+Km_b\); now \(2m_w+m_b\le f\psi_G+(C+O)/2\) by (7), and \(m_b\le b/2\).

Summing the full row inequality instead over the packings \(X_h\) gives
\[
 B_1 I\le pt-\alpha+(K-1)J. \tag{19}
\]
For each \(h\) every neighborhood sees at most one member of \(X_h\), and sees none if its center is in \(Z_h\). When summing over \(h\in P\), these exclusions subtract exactly the mass \(\alpha\) from the upper bound. An additional lower bound is \(\alpha\ge p a'-L(xp-b_{00})-pD_0/2\): on the opposite packed rows subtract \((r-a_g)d_g\) from \(r d_g\) and use (7). Applying (6) to each \(S_h\) and \(R_i\) also gives, with \(B_G=K(1-x/2-c\psi_G)\),
\[
 B_Gp\le Ka+b,\qquad B_Gf\le K(w-O)+t-a-C. \tag{20}
\]

The unpadded rectangle estimate is \(SS'\le2(f'P+fP')\). For each pair of cores a token covers weight at most twice its row membership plus twice its column membership. One can subtract the weight of the token itself when counted in both directions. More precisely, for a token \((g,h)\), its normalized total upper contribution is
\[
 2p_g(f'-z'_h/k)+2p'_h(f-z_g/l)-p_gp'_h.
\]
Summing this expression over tokens and dividing by \(M\) still bounds \(SS'\). On the rectangle restricted in *both* coordinates to the corresponding \(W\)'s, tokens with a coordinate at the corresponding packing center cannot contribute. The full opposite core is a subset of a residual in its own factor; it need not lie outside the packing neighborhoods of the first construction. For a concrete example take two paths 0–1–2, packing {0} in each, and tokens (0,0), (0,1), (1,0), (2,2). Both leftover regions are {2}, both residual cores are {0}, and the token (0,0) covers the entire core rectangle. The atlas test also found 80 opposite packing-center incidences in the integer residuals. The graph script checks the unpadded, overlap-corrected and restricted rectangles. The main scalar certificate needs only the unpadded full rectangle.

For clarity, the following exchange also controls packings of *nonmaximum* size. If \(Q\subseteq G\) has size \(\xi k\), write \(a_Q=M^{-1}\sum_{g\in Q}d_g\). Reversing (2) gives the identity
\[
 a_Q=(2-y)\xi-(e+y)+2B_Q+C_Q+E_Q+(2-y)z_Q. \tag{21}
\]
The subscripted quantities belong to the partition formed with \(Q\). Thus every such packing has a linear lower bound of slope \(2-y\). It admits the following iteration. Suppose every packing in \(G\) has lower bound \(a_Q\ge K_G\xi-(e+y)\), with \(2-y\le K_G\le2\). For an arbitrary packing in \(H\) of size \(pl\), summing over its \(X_h\) and using (8)–(9) proves
\[
 p[K_G x-(e+y)]\le zt+LC+K_G(B-d')+p(d'+O)/2
 \le (2-x)z+C+2B+E. \tag{22}
\]
Here \(L\le1\). From (2), \(p+z\le p+(e+x-p)/(2-x)\), an increasing function of \(p\) bounded by \(y+2e/(2-x)<1\) for \(t\le0.70\). Also \(K_G\ge L\), \(K_G\le2\), \(t\le2-x\), and \(2O\le E\). Applying (21) in the other orientation now increases its slope from \(2-x\) to \(2-x+[K_Gx-(e+y)]_+\). The increase is at most \(x\), since \(K_G\le2\) and \(x-y\le e\). Start with both old slopes and iterate monotonically. Their bounded limits take the form
\[
 K_G=2-y+\beta_G,\quad K_H=2-x+\beta_H,
 \quad \beta_H=[K_Gx-e-y]_+,\quad \beta_G=[K_Hy-e-x]_+. \tag{23}
\]
In the certificate the equality is relaxed by keeping the lower affine bound, nonnegativity and the just-proved upper bounds on the increases. Equation (21) with these slopes applies individually to every packed column, to every leftover packing and to a maximum packing. In particular with \(J_Y=(lM)^{-1}\sum_i\sum_{g\in Y_i}d_g\),
\[
 J\ge K_G I-p(e+y),\qquad
 K_G Y-f(e+y)\le J_Y\le LY+fD_0/2,\qquad a'\ge K_G x-e-y. \tag{24}
\]
The upper bound follows by summing (7) and noting that each row occurs in at most \(s\) packings. With (5) this proves the proposed linear leftover exchange while retaining its size-deficit term.

For the original integer cores \(U_i\), \(Y_i\subseteq U_i\) and the complementary token mass is indeed the full core token mass minus \(J_Y\). Inserting the integer version of (5) into (24) already gives the explicit estimate
\[
 J_Y\ge f[(2-y)x-e-y]-(2-y)(E-2O-q),
\]
where \(q\) is the normalized number of deleted triples. The complementary part can still cover vertices of a crossed rectangle. Equations (24)–(26) use the positive mass of \(Y\) directly to constrain the next packing choice, without requiring the fractional core to contain the integer packing.

Finally choose, independently in each factor, a packing minimizing
\[
 m_H=a_Q+2(y-|Q|/l),\qquad m_G=a_Q+2(x-|Q|/k)
\]
with the corresponding orientation for \(a_Q\). Denote its relative size in \(H\) by \(p\). This is a finite minimization over actual packings. For the original maximum-packing partition, denoting by primes the data from reversing factors, minimality gives
\[
 m_H\le a,\qquad x m_H\le J'+2F'_0,\qquad f'm_H\le J'_Y+2(f'y-Y'). \tag{25}
\]
These follow by comparison with the maximum packing, then with each extracted packing separately. Form a second partition using this minimizing packing. Equations (2), (5), (7), (10), (13), (15) and (16) apply using its own \(p\), budgets and cores. The packing ratio in the pair estimate for \(H\) remains \(y\). The fractional parameters belong to the original factors. For this partition, \(pm_G\le J+2F_0\) and \(f m_G\le J_Y+2(fx-Y)\). Substitution into (9), (11), (24) yields the four inexpensive closure constraints used in the code:
\[
\begin{aligned}
 pm_G&\le V+LC,\\
 pm_G&\le V+L(C-C_P+xp-b_{00})+pC_P/2,\\
 pm_G&\le V+L(C-C_P)+(1+z)(xp-b_{00})+p(d'+O)/2,\\
 fm_G&\le Lfx+fD_0/2+2(E-2O-3\Delta/7),
\end{aligned}\tag{26}
\]
where \(V=zt+2(B-d')+p(d'+O)/2\). For the first three inequalities use \(F_0\le B-d'\) and \(2\ge L\); for the last use (5). In the second partition the LP uses (15)–(16) without subtracting \(2Z_C\); dropping that nonnegative improvement is valid. These extra partitions test the information discarded by a single choice of maximum packing.

### A.6. How the universal certificate is checked

The computation has two logically distinct steps. First, every pair of nonempty graphs and every product dominating set determines numbers satisfying the displayed inequalities. This step uses no graph enumeration. Second, rational linear inequalities bound their possible range. The executable definition of the finite relaxation is `make` in `r2_certificates.py`. All mass variables are nonnegative. It includes both orientations, the scored packings in (25), and the trivial size and budget bounds in (2), (5), (7), (13), (17), and (24). For instance \(S\le t\), \(J_Y\le ft\), \(I\le xy\), and \(J\le xy+e+x-y\) in the maximum orientation, since the last bound of (7) gives \(J\le(1+z)I+y(O+d')\). The parameter called `phi` in code is the **capped** parameter \(\psi\). It may be less than the usual fractional domination ratio. In both orientations \(\psi\le t\).

For the initialization of numerical intervals, write \(b_0=e+x-y\) for the available maximum-packing budget. Equations (2) and (5) imply \(z\le b_0/(2-x)\), \(D_0\le b_0\), \(\Delta\le7b_0/3\) and \(S\ge t-y(1-x)-7b_0/3\): the coefficient on each of \(B,C,E\) is at most \(7/3\). Combining the \(K=2\) case of (17) with its two upper bounds yields \((3-3y)\psi_G\le2t+b_0\) and \((3-2y-z)\psi_G\le2t+(a+b_0)/2\). For the first bound use \(z\psi_G+D_0/2\le b_0\), itself a consequence of (2). All denominators are positive for the tested range. The lower bound \(S/(2f)\le\psi_G\) is used when tightening the same interval. In the scored partition (25) gives \(p\ge y-a/2\) because its center mass is nonnegative.

For a rectangular box in \((x,y)\), a product variable \(v=ab\) for known intervals \([a_0,a_1],[b_0,b_1]\) is relaxed using the four inequalities
\[
 v\ge a_i b+b_i a-a_ib_i\ (i=0,1),\qquad
 v\le a_0 b+b_1 a-a_0b_1,\quad v\le a_1 b+b_0 a-a_1b_0.
\]
Each follows by multiplying two signed differences. Equivalent expansions of the same product share elementary monomial variables. The convex bound in (16) is majorized by its secant over the threshold interval using the upper endpoint of \(p\). Interval bounds for all variables use rational arithmetic. The ordered triangle is covered by repeated bisection; trimming uses \(0\le y-x\le3T-2\) when testing \(t\le T\).

Here is the arithmetic check underlying every discarded box and every tightening. Write the LP rows as \(c_j+v_j\cdot X\ge0\), variable bounds as \(l_i\le X_i\le u_i\), and objective as \(h\cdot X\). For **any** nonnegative rational multipliers \(\lambda_j\), set \(q=h-\sum_j\lambda_jv_j\). Every feasible point obeys
\[
 h\cdot X\ \ge\ -\sum_j\lambda_jc_j+
 \sum_i q_i\begin{cases}l_i&q_i\ge0,\\u_i&q_i<0.\end{cases} \tag{27}
\]
A floating-point simplex solver proposes multipliers from an elastic LP. The script rounds them to nonnegative fractions and recomputes (27) exactly; it never uses the reported floating-point objective as a proof. Tightening applies the same argument to individual coordinates with either sign, rounding the resulting bounds *outward*. An empty interval proves an empty box. The maximum packing comparison covers \(t\ge 0.70\) immediately for the present theorem, so all domain restrictions used in (22) hold throughout the calculation.

For the exact optimum of the finite LP system, `r2_optimize.py` first orders the boxes by (27). On a potentially minimizing feasible box it takes a proposed simplex basis, reconstructs the primal vector and dual multipliers by exact rational linear algebra, checks every row and bound, and verifies equality between its objective and (27). No objective value is accepted on the strength of solver tolerance. The `--full` option prints the complete extremal vector, including the lifted product coordinates. The outer LP can admit products different from their true values. Section 8 supplies a separate exact point for the Round 3 constraints.


