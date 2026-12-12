# Total coloring by moving uncolored edges

Track 164, Round 2. Research manuscript for independent audit.

## Main results

For a finite simple graph \(G\) of maximum degree \(D\), a total coloring gives colors to vertices and edges. Adjacent vertices have different colors, incident edges have different colors, and an edge differs from each endpoint. The minimum palette size is \(\chi''(G)\). Take \(D=0\) for an empty graph.

* **Every degree, including zero.** Theorem U gives \(\chi''(G)\le D+4\). In fact every prescribed proper vertex coloring from \([D+4]\) extends to a total coloring from that same palette. The proof is deterministic, and the algorithm uses no parameter threshold.
* **Large degree.** Theorem II gives \(\chi''(G)\le D+3\) for \(D\ge2^{10^{12}}\). Its separate probabilistic proof uses the machinery of Part I. Part I also gives a two-injection assertion for an arbitrary fixed edge coloring, for \(D\ge10^{120000}\).

There is no order, density, connectivity, girth or chromatic-number restriction. Part U stands alone. Parts I and II use a different starting point to save a further color. All proofs are submitted for independent review. The companion [verify_r2.py](verify_r2.py) checks numerical bounds and runs finite regressions. Neither these experiments nor this manuscript constitute a formal verification.

# Part U. A constant for every degree

## U.1. Statement

**Theorem U.** Suppose \(G\) is finite and simple, \(q\ge1\), and we are given a proper edge coloring \(\psi:E(G)\to[q]\) and a proper vertex coloring \(\phi:V(G)\to[q+3]\). There is a total coloring from \([q+3]\) preserving \(\phi\).

In fact, let \(Z\) consist of the vertices \(x\) where some incident edge originally has color \(\phi(x)\). The construction keeps \(\psi\) on every edge with both ends outside \(Z\). Each edge receiving one of the three extra colors can be charged to a different endpoint in \(Z\). Thus at most \(|Z|\) edges use extra colors.

Take \(q=D+1\) and any prescribed proper vertex coloring from \([D+4]\). Vizing's theorem supplies the edge coloring. In particular a proper vertex coloring can always be found. Greedy vertex coloring works in any order because at most \(D\) colors can be forbidden by already colored neighbors. Consequently
\[
             \boxed{\chi''(G)\le D+4\qquad (D\ge0).}
\]
If \(G\) is edgeless its given vertex coloring already suffices. We need no regularization in this proof.

Here is a short proof of that edge-coloring input. Insert one uncolored edge \(uv_0\) at a time, keeping a proper coloring of the previously inserted edges. At \(u\) form a sequence of distinct neighbors \(v_0,\ldots,v_l\) by appending any new neighbor such that the color on its edge to \(u\) is missing at the preceding neighbor. Stop when no such appendage is possible. Take a color \(\alpha\) missing at \(u\) and a color \(\beta\) missing at \(v_l\). If \(\beta\) is missing at \(u\), move the colors on \(uv_i\), \(1\le i\le l\), to \(uv_{i-1}\), then use \(\beta\) at \(uv_l\). Otherwise the \(\beta\)-edge at \(u\) goes to \(v_j\) with \(1\le j<l\) by maximality. Swap \(\alpha,\beta\) on their component through \(u\). This is a path since it starts at a degree-one vertex of a graph of maximum degree two. It frees \(\beta\) at \(u\). Both \(v_{j-1}\) and \(v_l\) had \(\beta\) missing, so at most one is met, at the other end. If \(v_{j-1}\) is not met, use the same shift up to \(v_{j-1}\) and finish there with \(\beta\). Otherwise \(v_{j-1}\) now lacks \(\alpha\), the new color on \(uv_j\), and \(v_l\) still lacks \(\beta\), so use the full shift. No other shifted color is one of the interchanged colors. Each shift preserves the root's distinct colors and uses available colors at its other ends, completing the induction.

Call an uncolored edge a blank. Give every blank a direction. Its tail is responsible for it and its head is the vertex where we count it as incoming. Write \(F\) for these arrows. All other edges carry one of the original colors. We will not ask that a vertex accept every edge sent to it. When too many arrows would enter, we move some to other edges of the color currently being processed. The moves will be simultaneous. Here \([q]\) is the original palette and \(q+1,q+2,q+3\) are the three repair colors. Only \([q]\) is processed. Vertices with repair colors will never be tails.

Processing forbidden colors in sequence is motivated by the proof of Lemma 1.1 in Chetwynd and Häggkvist, [*An Improvement of Hind's Upper Bound on the Total Chromatic Number*](https://doi.org/10.1017/S0963548300001899), Combinatorics, Probability and Computing 5 (1996), 99–104. That proof uses alternating paths for prescriptions on an independent set. Here the outstanding blanks for **all** earlier colors are kept as a single oriented graph. The selection lemma below coordinates the transfers even when the sets of heads and tails overlap. No result from that paper is required as a black box.

## U.2. A simultaneous selection lemma

The following finite lemma is the main device. It is stated independently of the coloring problem. Let \(V\) be a finite set and \(m\) an involution on it, allowing fixed points. Let \(X\subseteq V\). For each \(x\in X\) there are two options \(y\in V\). All \(2|X|\) options are distinct. If \(y\) is an option at \(x\), assume
\[
                          y\ne x,\qquad m(y)\ne x .
\]
An option can itself belong to \(X\).

**Lemma U.** We can select one option \(f(x)\) at each \(x\) and a set \(A\subseteq X\) of active rows so that, with \(B=\{f(x):x\in A\}\),
\[
 x\in A\quad\Longleftrightarrow\quad
 x\notin B\quad\text{and}\quad
                  (m(x)=x\ \text{or}\ m(x)\in B)
                 \qquad(x\in X).                             \tag{U1}
\]
In particular \(A\cap B=\varnothing\), and every fixed point in \(X\) belongs to one of these sets.

**Proof.** First form a directed graph on \(X\). For each option \(y\) at \(x\), draw \(x\to m(y)\) if \(m(y)\in X\). It has indegree at most one by the distinct options and the bijectivity of \(m\). There is no loop. A component after ignoring directions, retaining parallel edges in case of opposite arrows, has at most as many edges as vertices. Thus a spanning tree leaves at most one edge. If there is a cycle, delete one option responsible for one cycle edge. This includes a pair of opposite arrows as a cycle of length two. The remaining directed graph \(D_1\) is acyclic. Use \(C(x)\) for the original component of \(x\). At most one row in each component now has a single option. All others have two.

Build an undirected bipartite multigraph. On the left are the rows \(X\), on the right the orbits of \(m\) in \(V\) that are used. An option \(y\) at \(x\) gives an edge between \(x\) and the orbit of \(y\). Keep parallel edges distinct. Both sides have degrees at most two, and every row has degree at least one. Each component is a path or a cycle. On a cycle choose edges alternately, including the case of two parallel edges. On a path with an orbit endpoint, each row chooses its incident edge toward that endpoint. In these cases each row chooses once and each orbit is chosen at most once.

A path with two row endpoints has the form
\[
        x_0,e_1,x_1,\ldots,e_s,x_s,
\]
where \(s\ge1\) and the \(e_i\) are orbit vertices. Both end rows have degree one. Choose a single \(e_i\) to be used twice. This is possible by having every row choose toward that orbit, giving it the choices from \(x_{i-1}\) and \(x_i\). All other orbits of the path are chosen once. The repeated orbit is necessarily a two-element orbit.

We specify the repetitions so that the links \(C(x_{i-1})C(x_i)\), one per such path, form a forest, with no loops or parallel pairs. Initially put a provisional link \(C(x_0)C(x_s)\) for every path of this kind. These links form a matching since there is at most one degree-one row per original component. Replace them one at a time. Remove the provisional link being replaced from the current forest. Its endpoints are now disconnected. In the sequence
\(C(x_0),\ldots,C(x_s)\)
some consecutive pair lies in different connected components of the remaining forest. Link this pair and use the orbit between their rows twice. The forest property is preserved. This proves the claimed choice of all the \(f(x)\). In particular the two rows choosing any repeated orbit lie in different original components.

It remains to solve (U1), since choosing the options alone does not determine a consistent simultaneous move without further argument. For a selected option \(y\), let \(p(y)\) be the unique row that selected it. Use Boolean variables \(a_x\) for \(x\in X\), and write \(b_y=a_{p(y)}\) if \(p(y)\) exists and \(b_y=0\) otherwise. The equations are
\[
 a_x=\begin{cases}
 1-b_x& m(x)=x,\\
 0& m(x)\ne x\text{ and }p(m(x))\text{ does not exist},\\
 b_{m(x)}(1-b_x)&\text{otherwise}.
 \end{cases}                                                  \tag{U2}
\]
Draw an arrow from each variable on a right-hand side to the variable being defined. The middle case has no dependencies, even if \(p(x)\) exists. In the fixed-point case any arrow is in \(D_1\). In the last case the arrow from \(p(m(x))\) to \(x\) is also in \(D_1\). The only possible extra arrow is from \(p(x)\) to \(x\) in this last case, when both elements of a two-element orbit are selected. This crosses the forest link joining the components of \(p(x)\) and \(p(m(x))\), because \(p(m(x))\to x\) is in \(D_1\).

There is no directed dependency cycle. An internal one would be a cycle of \(D_1\). If a cycle uses links, take a leaf component among the links it uses. The cycle must cross into and back out of this component by the same link. A link from one repeated orbit supplies at most one arrow in each direction. On entry, say at \(x\), the only possible exit by that link starts at \(p(m(x))\), since the reverse extra arrow would run from \(p(m(x))\) to \(m(x)\). Thus inside the leaf component there would be a directed path in \(D_1\) from \(x\) to \(p(m(x))\), contradicting the internal arrow \(p(m(x))\to x\) and acyclicity. If no reverse arrow exists there is already no exit.

Now evaluate (U2) successively at variables with all predecessors evaluated. A finite acyclic graph always has a vertex with no incoming edge, since otherwise following predecessors eventually repeats a vertex. Thus every variable is evaluated, giving the required \(A\) and \(B\). This proves the lemma.

## U.3. Processing one original color

Process the colors \(t=1,\ldots,q\) in order. At the end of each phase require the following invariants.

1. The colored edges are properly edge-colored. No edge of a processed color has that color on an endpoint. Every unprocessed color still occupies precisely its original matching in \(\psi\).
2. Every tail has a processed vertex color. Outdegrees in \(F\) are at most one. A vertex has incoming capacity two, increased to three if its vertex color has been processed and it has no outgoing arrow. Every indegree is at most its capacity.

These hold before the first phase with no arrows. Fix a phase \(t\). Write \(F\) for the arrows already present and call them old. Write
\[
            k(v)=2+{\bf1}_{\{\phi(v)<t\text{ and }d_F^+(v)=0\}}
\]
for the incoming capacity at the start. Call \(v\) full when \(d_F^-(v)=k(v)\).

Remove the color from every edge of color \(t\) incident with a vertex of color \(t\). Orient each such edge from this endpoint, unique by properness of \(\phi\). These new arrows form a matching \(N\), with tails distinct from the old tails. Write \(R\) for the heads of \(N\) and \(M\) for the remaining matching of color \(t\). Its endpoints avoid both \(N\) and the vertices of vertex color \(t\). Let \(m\) interchange the ends of each edge of \(M\) and fix all other vertices.

Use Lemma U with the set
\[
     X=\{x:x\text{ is full and }(x\in R\text{ or }m(x)\ne x)\}.
\]
Each member of \(X\) has vertex color different from \(t\). Take as its two options any two old incoming tails. They exist since \(k(x)\ge2\), and they are globally distinct by the old outdegree bound. None has vertex color \(t\). If \(y\to x\) is such an arrow, then \(y\ne x\) by simplicity and \(m(y)\ne x\) because the same edge cannot be both an old blank and in \(M\). This checks all hypotheses of the lemma.

Obtain \(A,B,f\) from (U1). Give color \(t\) to the old blank \(f(x)\to x\) for every \(x\in A\). These edges are a matching, since \(f\) is injective and \(A\cap B=\varnothing\). Remove color \(t\) from every edge of \(M\) touching \(A\cup B\), leaving all the other edges of \(M\) intact. Both instructions are simultaneous. **Every removed edge of \(M\) has an end in \(B\)**. Indeed if it touches \(A\), (U1) at that end forces its mate into \(B\). Orient each removed edge from an end in \(B\), using either if both are in \(B\). Keep every arrow of \(N\) fixed.

The new color-\(t\) edges are proper and avoid all vertices of that color. Other colored edges have not changed. Every vertex of \(B\) gave up its only outgoing blank, and can be the new tail of at most one removed matching edge. No other old tail gains an outgoing arrow. New tails in \(N\) have vertex color \(t\), whereas members of \(B\) have vertex color strictly less than \(t\). Thus the outdegree and tail invariants hold.

For the incoming bound, a vertex gains at most one incoming arrow, since \(N\) and \(M\) together came from a single matching. Its capacity cannot decrease. Indeed no vertex of previously increased capacity can become a tail, and a new tail of \(N\) had capacity two already. A vertex that was not full therefore has room. For full vertices the only possible gains are as follows.

* At \(x\in R\) full, \(m(x)=x\) and \(x\in X\). If \(x\in A\) it loses an old incoming arrow. Otherwise \(x\in B\) by (U1), and it loses its outgoing arrow without replacement since it is unmatched by \(M\). Its capacity increases by one.
* If a removed edge of \(M\) is oriented \(y\to x\) with \(x\) full, then \(x\in X\) and \(m(x)=y\in B\). If \(x\notin B\) then \(x\in A\) by (U1), so it loses an old incoming arrow. If \(x\in B\) it loses its outgoing arrow and cannot receive a new outgoing arrow, since this edge of \(M\) was oriented toward it. Its capacity increases by one in this case as well.

This proves both invariants, including after updating the set of processed colors. By induction the construction terminates after all \(q\) phases. It uses only finite graph operations. Even recomputing forest components after every link deletion takes polynomial time in the size of the graph and palette.

For the extra assertion about \(Z\), every first-time tail comes from \(N\), so belongs to \(Z\) by the untouched-matching invariant. Every removed edge from \(M\) has an end in \(B\), hence an old tail. Thus no edge disjoint from \(Z\) ever changes. Charging each final blank to its tail is injective by the outdegree bound. Equivalently, a phase exposes \(|N|\) initial conflicts and makes at most \(|B|=|A|\) transfers while filling \(|A|\) old blanks. Each initial conflict is encountered just once, and there is exactly one per vertex of \(Z\) by properness of the two input colorings.

## U.4. Final repair

In the final graph of blanks every degree is at most three, since indegree three requires outdegree zero. Every connected component has at most as many edges as vertices by the outdegree bound. A spanning tree of the component thus leaves at most one more edge, so there is at most one cycle.

A vertex with a prescribed repair color has outdegree zero and indegree at most two, because its color was never processed. A component containing such a vertex has at most one fewer edge than vertices, by summing outdegrees, so it is a tree. It cannot have a second such vertex, since a tree has exactly one fewer edge than vertices.

Use the three repair colors on the blanks. On a cycle alternate two of them, using the third on the closing edge for an odd cycle. Then color the attached trees outwards. For a tree component start at its unique vertex with a prescribed repair color if present, and at any vertex otherwise. This possible special root has at most two child edges and two allowed repair colors. At every other vertex the number of uncolored child edges is at most the number of repair colors still free there. Each child has no previously colored repair edge and no prescribed repair color. No retained original edge has a repair color. This gives a proper total coloring with all vertex labels unchanged, proving Theorem U.

## U.5. Adversarial audit

* **Same-phase interference.** An old tail has a vertex color strictly earlier than \(t\). This is why a matching edge can be put on its old blank. A new tail would forbid exactly \(t\), so all its arrows are held fixed. The two sets of incoming gains are endpoints of disjoint edges in one matching. Dropping this last condition would invalidate the capacity calculation.
* **Overlap of roles.** The proof does not assume that old heads and tails are disjoint. They may even lie on a directed cycle. Equations (U1)–(U2) allow a full vertex to stop acting as a tail instead of losing an incoming arrow. A full fixed point of \(m\) might be used by another row. It then gains capacity. A two-element orbit can have both ends used as tails. Only one of the two needs to take responsibility for the new blank. The other gains capacity. These are reasons for tracking incoming capacity separately from total degree.
* **Re-entry through a long alternating chain.** The option graph is formed before selecting moves. Its indegree bound includes options whose destinations are themselves rows. Two opposite arrows count as two edges. In the different bipartite graph of options and orbits there can be parallel edges in one row. The exceptional paths in this graph can force two rows to use the same orbit. Simply assuming distinct orbits throughout, or just forbidding directed cycles of options, would not prove consistency of the decisions. The forest of links rules out the extra dependencies in (U2) even if an arbitrary number of long chains interact.
* **Small and irregular graphs.** An isolated vertex and an empty matching need no moves. Every degree is allowed, and the proof is componentwise, with no regularity or parity requirement. The counting applies unchanged to even cliques, balanced complete bipartite graphs, and powers of odd cycles. Odd cycles of blanks use a third fresh color. The last tree step needs the full maximum degree bound, including at a cycle vertex with an attached tree.
* **Scope and limitation.** This proof can change edges initially free of conflicts. It does not assert that the original set of conflicts alone admits a three-color repair. Lowering base capacity to one would remove the two-option hypothesis. In the selection lemma with just one option each, take three rows, \(m\) the identity, and let every row's only choice be the next row cyclically. The equations force consecutive Boolean values to be complementary around a triangle. This is impossible. Also a maximum-degree-two graph of remaining blanks could be an odd cycle. Neither obstruction is a counterexample to total coloring.

**A stronger obstruction to lowering the capacity.** Even allowing arbitrary simultaneous changes within the union of the old blanks and a single current matching does not always preserve the corresponding capacity-one invariant. On vertices \(0,\ldots,7\) take the old arrows
\[
              2\to1,\quad 4\to3,\quad 5\to4,
                        \quad 6\to5,\quad 7\to6,
\]
the current matching \(\{05,16,24,37\}\), the current vertex \(0\), and the later vertices \(1,3\). Here \(uv\) abbreviates an edge. All five tails are past vertices. This is a legitimate starting configuration even with old indegree at most one. For example, give the five old arrows five distinct earlier edge colors and give those colors to their respective tails, then process those conflicts just by blanking them. Give vertex 0 the current color and vertices 1 and 3 a common later color. Both original colorings on the union of the nine edges are proper.

A replacement matching for the current color must avoid vertex 0. If the remaining blanks are to have degree at most two, and degree at most one at later vertices, the matching must cover \(1,3,4,5,6\). At 5 the two options are \(45\) and \(56\). With \(45\), vertex 3 forces \(37\), and 6 forces \(16\). With \(56\), vertex 1 forces \(12\), and 4 forces \(34\). In each case no further edge can be added. In the first complement there is the blank path \(1,2,4,3\), and in the second the blank path \(1,6,7,3\). Neither admits an orientation of outdegree at most one with both ends later, since both ends must be sinks and the two internal vertices cannot supply three tails. Thus the obstruction persists even if all the old arrows may be redirected. It concerns a particular invariant and order of phases. It places no lower bound on the chromatic number of this eight-vertex graph.

## U.6. Reproduction

Run `python3 -B verify_r2.py` with assertions enabled in the track directory. No part of Theorem U relies on a computer-only case split. The first six check groups test the general constructions directly.

* **U1** enumerates the directed simple blank graphs on zero through five labeled vertices with outdegree at most one, the disjoint matchings of the remaining possible edges, and each consistent assignment of past, current and later roles. A tail must be past. A non-tail of indegree three must also be past. A matching edge cannot join two current vertices. These tests cover 214,042 phase inputs, including the empty phase.
* **U2** checks 582 complete colorings, starting with independently specified proper vertex and edge colorings. Examples include the empty graph, isolated vertices, cliques, complete bipartite graphs, odd cycle powers, near-cliques, disconnected examples, mixtures, and random regular and irregular graphs. In two runs of each nontrivial ordinary example, every neighbor of a maximum-degree vertex is deliberately given the color of its original edge to that vertex. This partial vertex coloring is proper since those edge colors are distinct. It extends greedily and forces all \(D\) original conflicts at that center. Two additional runs per ordinary example allow all three repair colors as vertex labels, including a forced center with such a label. An additional set of 15 tests uses explicit edge factorizations of even cliques, so that \(q=D\), with all three repair colors used on vertices. The tests verify every phase and the complete final total coloring, including preservation of all vertex labels.
* **U3** tests 34,387 small selection systems, using zero through three rows. It assigns any row vertex to at most one option slot outside its own row, labels the remaining slots by distinct new vertices, and tries every involution on the used vertices with a possible private outside mate for each row, discarding the prohibited \(m(y)=x\) cases. A non-row option paired to an unused outside vertex has the same effect as a singleton orbit in this test. It checks (U1) on the actual output. The eight possible activations of the one-option triangle all fail. The same check group enumerates all subsets of the nine edges of the capacity-one obstruction, and all orientations of the remaining blanks for every candidate meeting the degree conditions.
* **U4** makes several paths interact in the forest-link step. It constructs up to 31 paths with two row endpoints. Interior rows revisit original components already connected by earlier replacement links. The tests force the search to skip as many as 31 consecutive candidates on one path. They check the resulting forest and the full activation and phase invariants.
* **U5** enumerates every connected labeled simple graph of maximum degree at most three on \(1\le n\le6\) vertices with \(n-1\) or \(n\) edges. It checks all 4,219 shapes without a prescribed repair color, then each possible root of degree at most two in every tree with each of the three prescribed repair colors. This gives 24,415 complete repairs.
* **U6** calls the public constructor on every labeled graph through order four, once with greedy vertex colors and once with a prescribed coloring, for 152 checks. It also checks the rejection of invalid input. In Python the call `total_color(n, edges, vertex_colors=None)` in the verifier returns a vertex-color list and an edge-color dictionary. The input labels are \(0,\ldots,n-1\), the edges are pairs in either orientation, each given once, and the optional vertex colors use \(0,\ldots,D+3\). The returned dictionary uses increasing pairs. The constructor runs the independent total-coloring check before returning.

An independent count checks the enumeration in U5. Let \(A_i\) count rooted trees on \(i\) given labels with at most two children at each vertex. Let \(B_{jn}\) count ordered lists of \(j\) nonempty such trees partitioning \(n\) given labels. Choosing the first tree gives \(B_{0n}={\bf1}_{n=0}\) and \(B_{jn}=\sum_{i=1}^n\binom ni A_i B_{j-1,n-i}\) for \(j>0\). Choosing a root and forgetting the order of its disjoint child trees gives \(A_n=n\sum_{j=0}^2 B_{j,n-1}/j!\). This counts the possible labeled trees with a permitted special root. Fixing the root at label 0 and allowing it three children gives the count of trees without a distinguished root, \(\sum_{j=0}^3 B_{j,n-1}/j!\). For a cycle on \(k\) labels there are \((k-1)!/2\) cyclic orders up to reversal. Each cycle vertex takes at most one attached tree. Choosing the cycle labels and the \(j\) attachment sites therefore gives the count
\[
  \sum_{k=3}^n \binom nk\frac{(k-1)!}{2}
                         \sum_{j=0}^k\binom kj B_{j,n-k}
\]
for the unicyclic case.

For long chains, use the zero-based palette \(0,1,2,3\). Each internal head of vertex color 3 receives two arrows from tails of colors 0 and 1 along edges in those same colors. Each such tail has a color-2 edge to a distinct next head, repeated for the prescribed depth, except that we can leave the last tails unmatched instead. An extra color-2 edge from a vertex of color 2 enters the first head. The first phases load the tree. The color-2 phase requires activation all the way to the bottom. These are among the complete tests in U2. In every complete test the verifier computes \(Z\) from the input before any phase. It checks that all tails stay in \(Z\), all edges disjoint from \(Z\) retain their original colors, and the final edges using repair colors are precisely the directed blanks. The counters for these tests are separate from the isolated phase examples below.

U2 also forces the repeated-orbit case in isolated phase tests. In a block with vertices \(x,u,c,d,w,f,g,h\) in this order, put old arrows
\(x\to u,c\to x,d\to x,w\to u,g\to w,h\to w\).
All tails are past, \(f\) is current, and \(u\) is later. Put \(xf,uc\) in the phase matching. Take two copies and match their \(w\)'s to one another in this same matching. The two opposite option arrows between \(x,u\) in each block lead the implementation to cut the option from \(u\) using \(x\). Both \(u\)'s must now use the orbit of the two \(w\)'s. The tests verify both cross-component dependencies and both active donations. They also combine up to seven such pairs. Separate examples test a full head released by donating its arrow and a full retired vertex with three incoming arrows. These tests are separate from the proof for arbitrary numbers of linked components.

## U.7. Independent review and formalization priorities

Part U can be checked without any of the probabilistic sections. First check Lemma U as a statement about finite sets with an involution. In particular keep the two graphs of options separate. The first is a directed graph on rows, and the second is a bipartite multigraph whose edges are the surviving options. The forest replacement argument refers to components of the first graph **before** its cycle deletions. The absence of directed dependency cycles then gives (U1) by finite recursion. This is the only place where a choice in one component can depend on one in another.

Next check a single phase on the union of the old blanks and a matching. The two edge sets are disjoint and can have common endpoints. Its interface is just the old partial map of outgoing arrows, the matching, the past and current sets, and the incoming bounds. In a formal development the useful identities for an individual vertex \(x\) are
\[
 \begin{split}
 d_{\rm new}^-(x)&=d_{\rm old}^-(x)-{\bf1}_{x\in A}
       +{\bf1}_{x\in R}+{\bf1}_{x\text{ is a new head from }M},\\
 d_{\rm new}^+(x)&=d_{\rm old}^+(x)-{\bf1}_{x\in B}
       +{\bf1}_{x\text{ is a tail of }N}
       +{\bf1}_{x\text{ is a new tail from }M}.
 \end{split}
\]
Each pair of positive indicators has sum at most one. These identities and the two full-vertex cases in Section U.3 establish the invariant independently of the order on the original palette. Finally use induction over that palette and the tree and cycle argument of Section U.4. No part of this verification requires the thresholds of Parts I–II.

# Part I. Two injections

## 1. Statement

**Theorem I.** For every finite simple graph \(G\) of maximum degree
\(D\ge D_0=10^{120000}\),
\[
                         \chi''(G)\le D+4.
\]
There is no order, density, connectivity, girth or chromatic-number restriction.

**More precise assertion.** Let \(G\) be finite, simple and \(D\)-regular with \(D\ge D_0\). Fix **any** proper edge coloring with palette \([D+1]\). Complete the colors at each vertex by putting the missing color on a formal loop there, counted once. There is a proper vertex coloring from this same palette for which the vertices split into two sets, such that sending each vertex along the edge or formal loop of its color gives an injection into \(V(G)\) on each set.

The enormous threshold is an explicit sufficient condition. This is an asymptotic result. The all-degree single-digit result is in Part U. The conjectured \(D+2\) and the unrestricted exact degree-seven case are not claimed. The companion [verify_r2.py](verify_r2.py) checks numerical inequalities and tests the combinatorial reductions separately. This manuscript has not been independently refereed or formally verified.

### 1.1. Idea

The edge-first reduction goes back to the work of Molloy and Reed (*A bound on the total chromatic number*, Combinatorica 18 (1998), 241–280). The difference here is to give each target a **single ticket** throughout a long sequence of batches. A real hit uses it up. Extra random removals make the probability of losing an available color and that of losing a ticket exactly the same, conditionally on the entire past. At surviving fraction \(p\), a sender has about \(p^2D\) choices. For either way a choice could be lost, one factor \(p\) is already present in the count of potential competitors. This is what keeps the process running. Counting all past proposals into a bin would lose this factor.

We deliberately run almost-cliques a little more slowly. What is crucial is a second estimate, on the **unused colors seen along the edges at a target**, even if those edges lead to different groups. A sum of live cells gives a lower bound on actual use of these particular colors. The second injection is made on everything left over, including the last permutations of the groups. We will not use independence between separately chosen successful batches.

### 1.2. Reduction

To embed a graph of maximum degree \(D>0\) in a finite simple \(D\)-regular graph, take two disjoint copies and join copies of corresponding vertices of degree below \(D\). Repeat until regular. Each step increases every deficient degree by one and the original graph embeds. A total coloring restricts to a total coloring. The edge-coloring input is proved in Section U.1.

In the finite tests one may also regularize with \(2D\) copies indexed by two sides of \(\mathbb Z/D\mathbb Z\), joining the copies of a deficient vertex on opposite sides at offsets \(0,\ldots,D-\deg(v)-1\). These distinct offsets give every copy exactly the required number of extra edges.

Write \(q=D+1\), let \(g_x(c)\) be the other end at \(x\) of color \(c\), or \(x\) itself for its missing color. Thus \(g_x\) is a bijection from \([q]\) to the closed neighborhood \(N[x]\), and for fixed \(c\), \(x\mapsto g_x(c)\) is an involution. Write \(c_{ux}\) for the corresponding color when \(x\in N[u]\). For fixed \(u\) these colors are distinct. All graph degrees and adjacency tests ignore the formal loops.

Given the two injections, remove the actual edges on which an endpoint chose the edge color. Orient each removed edge from that endpoint, which is unique by properness. Outdegree is at most one, indegree at most two. Each component has maximum degree at most three and at most as many edges as vertices. A spanning tree leaves at most one further edge. Color the possible cycle with three fresh colors, alternating two and using the third on the closing edge if needed. Color the attached trees outward, starting in a tree component at an arbitrary root. At each vertex the number of child edges is at most the number of fresh colors still free there. This is a proper edge coloring of the removed edges, and the fresh colors are absent from all vertices and retained edges. This proves the theorem from the more precise assertion.

## 2. Constants and conventions

All terminating decimals are rational. Put
\[
\begin{array}{c|c@{\qquad}c|c}
\tau&10^{-6}& r&10^{-18}\\
a&10^{-40}& E&10^{-150}\\
\epsilon&10^{-180}& P&10^{-200}\\
\delta&10^{-590}& f&10^{-700}\\
\eta&10^{-900}& \xi&10^{-4000}\\
b&10^{-12500}& h&10^{-16000}\\
F&10^{50000}& \lambda&2\cdot10^{35}\\
I&60000& M&10^{20000}
\end{array}
\]
Write \(L=10000,\ K=1000\). The integers \(P/h,(1-f)/h\) are exact. A batch has time length \(h\). At elapsed time \(s\) at its start write
\[
             p=1-(1+\eta)s,\qquad d=(1+\eta)h/p .
\]
Thus \(p\ge(1-s)/2\ge f/2\), \(d<1/10\), and
\[
      \sum h/p\le 2\int_0^{1-f}(1-u)^{-1}\,du
                         =2\ln(1/f)<5000.                    \tag{1}
\]
We use \(2<e<3\) and \(\ln 10<3\), immediate from the exponential series. In estimates of absolute errors a test on a set of small cardinality may use a much larger prescribed normalizing size. No relative concentration on small sets is assumed.

## 3. Probability tools

We give details of the local argument, including the cost of tests involving very many mostly irrelevant trials. All spaces are finite. A trial has a finite alphabet of positive-probability outcomes. A word restricts some trials independently to specified nonempty subsets of their alphabets. Full-alphabet restrictions can be erased. The underlying trial variables are mutually independent.

### 3.1. A local lemma with projections

A resource is a pair \((i,z)\) consisting of a trial and an outcome. A small bad event will always be a word of singleton assignments. Give it the resources of the assignments it makes. A large bad event is given **every** outcome resource at every trial in its determining scope. These labels concern the event, even when it is bounded by shorter words.

Give each resource \(j\) a weight \(w_j\ge0\). For a word \(W\) put \(T(W)=\{(i,z):z\text{ is excluded by }W\}\). An upper bound
\[
 {\bf1}_{A}\le \sum_W a_W{\bf1}_W,\qquad a_W\ge0,
 \qquad
 C(A)=\sum_W a_W\Pr(W)\exp\Big(\sum_{j\in T(W)} w_j\Big)       \tag{2}
\]
is called a cost bound. For a small event use its own word. For a large one use words within its scope. It suffices that at each resource \(j\),
\[
                    \sum_{A\ {\rm labeled\ by}\ j} C(A)
                                    \le 1-e^{-w_j}.           \tag{3}
\]
Events that are impossible can be discarded. All possible bad events have nonempty resource sets.

Here is a proof. For a family \(\mathcal F\) write \(Q(\mathcal F)\) for its avoidance probability, and \(\mathcal F_j\) for the subfamily labeled by \(j\). Induct on family size to prove positivity and
\(Q(\mathcal F\setminus\mathcal F_j)\le e^{w_j}Q(\mathcal F)\).
For a nonempty \(\mathcal F_j\), bound the loss from the smaller family by summing (2) over \(\mathcal F_j\), with avoidance of the smaller family. For each word delete from that smaller family the events labeled by resources of \(T(W)\). This costs at most the exponential factor in (2) by induction, one resource at a time. For the resulting family \(\mathcal U\),
\[
              \Pr(W\text{ and avoid }\mathcal U)
                                \le\Pr(W)Q(\mathcal U).
\]
Indeed, force \(W\) by resampling each excluded outcome from the conditional law on the allowed set, leaving allowed outcomes alone. This produces the conditional product law. Every previously occurring small event of \(\mathcal U\) still occurs, as all its prescribed outcomes were allowed. A large event left in \(\mathcal U\) is untouched. Thus the loss is at most \(1-e^{-w_j}\) times the avoidance probability of the smaller family. This proves the induction, with empty resource subfamilies giving the identity.

We use \(w_{iz}=\beta\Pr(X_i=z)+D^{-100}\), where \(\beta=b\) in the main batches and will be specified later in other applications. Always \(b\le\beta\le10^{-6}\), the alphabets have size at most \(2D\), and the per-trial weight is at most \(2\beta\). Hence a positive singleton costs at most \(e^{2\beta}\) times its probability. Take the small-word cost at each resource to be at most \(\beta\Pr(X_i=z)/4\), and the total of large costs there at most \(D^{-100}/4\). These suffice since \(1-e^{-x}\ge x/2\) for \(0\le x\le1\).

The locality bounds used below are polynomial. We record a common convention and justify it explicitly in Section 10. Large tests have at most \(D^{40}\) trials, and each trial is in at most \(D^{80}\) large scopes in any one application. A cost of
\[
                          \exp(-10^{-90000}D)\le D^{-400}      \tag{4}
\]
suffices. For (4), at \(D_0\) use \(\ln D_0<360000\), and \((\ln D)/D\) decreases thereafter.

### 3.2. Concentration estimates used for a main batch

We use the following common tolerance. Let \(N\ge hD\) be a normalizing number. Suppose only some outcomes of each trial matter, of total probability \(r_i\) at trial \(i\). Keep their values, and merge all other outcomes at that trial into a default value. All outcomes can be declared relevant. Put \(R=\sum r_i\). If a statistic of these projections changes by at most 4 on changing one trial and \(R\le10^{1500}hN\), either deviation by \(\xi hN\) from its conditional product-law expectation has cost at most (4), for \(\beta=b\).

For proof, expose the projections successively. The martingale difference of the conditional expectations has absolute value at most 4 and conditional second moment at most \(16r_i\). For the second assertion compare the function of the next trial to its value at the default, using any fixed outcome if \(r_i=1\). With \(u=10^{-5600}\), the inequality \(e^z\le1+z+z^2\) for \(|z|\le1\) gives the probability bound
\[
                      \exp(-u\xi hN+16u^2R)
\]
for either specified tail. This argument also proves the same bound for any \(0<u\le1/4\). Now sum in (2) the words giving the projected outcomes of the bad tail. If \(J\) trials give relevant values, the tilt is at most \(\exp(b(J+R)+2D^{-59})\). This uses the complement of the default set for the default literal. By Cauchy–Schwarz and
\(\mathbb E e^{2bJ}\le\exp((e^{2b}-1)R)\), the cost is at most
\[
               \exp\big((-u\xi hN+16u^2R)/2+4bR+2D^{-59}\big).
\]
This is at most (4). In particular we do not pay a constant tilt at each of \(D^2\) trials when only a rare outcome matters.

For a nonnegative sum \(Z=\sum Z_i\) of single-trial functions bounded by 4, with \(\mu=\sum\mathbb E Z_i\le10^{1500}hN\), we can use the same upper tolerance \(\xi hN\) even if \(R\) is large. Expand \(\prod_i(1+(u+4u^2)Z_i)\) in singleton indicators. It dominates \(e^{u Z}\). The cost after dividing by \(e^{u(\mu+\xi hN)}\) is at most
\[
        \exp\big(-u\xi hN+((u+4u^2)e^{2b}-u)\mu\big)
\]
and satisfies (4). We will also use this simpler variant at other stages. For \(0\le Z_i\le1\), a tilted mean bound \(\sum e^{2\beta}\mathbb E Z_i\le m\) gives cost at most \(e^{m-z\ln2}\) for \(Z>z\), by expanding \(\prod_i(1+Z_i)\). Here \(\ln2>1/2\).

### 3.3. Uniform permutations

For independent uniform bijections of rows to columns, use as resources the separate rows and columns in each bijection. A bad event is a compatible set of specified cells. If \(R_i\ge1\) and
\[
          \sum_{A\ni i}\Pr(A)\prod_{k\in A}R_k\le R_i-1        \tag{5}
\]
at every resource, the events can be avoided. To see the needed lopsided inequality, force the cells of \(A\) in sequence by swapping the required column into its required row. At each step the image is uniform conditional on the cells forced so far, since every output has the same number of possible former holders among the remaining rows. Previously forced cells are unchanged. Any event disjoint in resources from \(A\) that held before still holds. Neither the row being forced nor the old holder of the required column could be a prescribed cell of that event. Apply the induction of Section 3.1 with ratios \(R_i\). From the family already avoiding all events not using \(i\), deleting events using the other resources of \(A\) costs at most \(\prod_{k\in A,\,k\ne i}R_k\). Thus (5) gives loss at most \(1-1/R_i\), as needed.

## 4. Preparing the graph

### 4.1. Groups

A seed is a vertex whose open neighborhood has fewer than \(\epsilon D^2\) missing unordered pairs. Its closed neighborhood has edge boundary at most \(2\epsilon D^2\) by regularity. From this closed neighborhood delete vertices with fewer than \((1-r)D\) neighbors left, one at a time until there is no such vertex. Then add outside vertices with at least that many neighbors in the set until none is possible.

Fewer than \(10^{-100}D\) deletions are possible. Otherwise the first \(\lfloor10^{-100}D\rfloor\) cost more than \((r-10^{-100})D\) original boundary edges each, impossible. The same count then gives at most \(2\epsilon D/(r-10^{-100})<10^{-160}D\) deletions. The seed stays. Count newcomers from outside the original set separately from possible returns. If the first \(\lceil10^{-100}D\rceil\) newcomers existed they would each see at least \((1-r-10^{-100})D\) original vertices, again impossible. Thus there are fewer than \(10^{-160}D\) newcomers as well. A deletion increases the boundary by at most \(D\), an addition decreases it, and additions preserve the minimum internal degree. The final set \(B\) satisfies
\[
  \big||B|-q\big|\le10^{-160}D,\quad |\partial B|\le ED^2,
 \quad x\in B\ \Longleftrightarrow\ |N(x)\cap B|\ge(1-r)D.     \tag{6}
\]
Every member is at distance at most two from the seed.

Take a maximal disjoint collection of these sets. They cover all seeds. Indeed if two candidates meet at \(x\), then \(x\) sees at least \((1-r-10^{-160})D\) vertices in each original closed neighborhood. Their intersection has size at least \(.9D\). Between this intersection and the part of the second closed neighborhood outside the first there are at most \(2\epsilon D^2\) edges and at most \(\epsilon D^2\) missing pairs. Hence the latter part has size at most \(4\epsilon D\). Even after deletions, the second seed sees at least \((1-4\epsilon-10^{-160})D\) neighbors in the first final set, so belongs to it by (6). From now on “group” means a selected set. Let \(S\) be the vertices outside all groups.

### 4.2. Forced pairs

For each group let \(k_B=\max(0,|B|-q)\). Reserve \(k_B\) disjoint nonedges to remain uncolored throughout the main process. They will be double rows in the last permutation. We can ensure that at every vertex at most \(\tau D\) members of its closed neighborhood are reserved endpoints.

Indeed when \(k_B>0\) the complement inside \(B\) has minimum degree at least \(k_B\) and maximum at most \(2rD\). A maximal matching of size \(l\) has endpoints meeting every complement edge. Summing degrees there gives \(4lrD\ge |B|k_B/2\), so \(k_B/l\le8r\). Independently in each group choose \(k_B\) matching edges uniformly without replacement. Any prescribed \(j\) matching edges in a group are all chosen with probability at most \((8r)^j\), by the falling-factorial formula. At a fixed closed neighborhood count the selected endpoints \(X\) using weights \(w\in\{0,1,2\}\) on matching edges. Expanding the product for \(2^{X/2}\) and using \(2^{w/2}-1\le w/2\) gives \(\mathbb E 2^{X/2}\le e^{4rq}\). Thus the failure probability is at most \(e^{4rq-\tau D/4}\). The symmetric local lemma gives simultaneous success by the locality check in Section 10. Throughout, the symmetric lemma in use says that failure probability \(p_0\) and dependency neighborhoods of size at most \(n_0\) including the event itself suffice if \(ep_0 n_0\le1\). This follows by the same avoidance induction, taking ratio \(1/(1-1/n_0)\) for deleting each event, since \((1-1/n_0)^{n_0-1}\ge e^{-1}\) for \(n_0\ge2\). For \(n_0=1\) use independence.

### 4.3. Auxiliary edges and contacts

For \(x\notin B\) put \(a_B(x)=|N_G(x)\cap B|/D\). A contact is heavy if \(a_B(x)>a\). Make the heavy contacts of each group a clique, and make each group a clique, retaining all original edges. Call the resulting graph \(H\). We use \(H\) for the main batches and for coloring the last vertices of \(S\). Only original adjacency is used in the final group completion. The maps \(g\) never change.

There are at most \((E/a)D\) heavy contacts per group by the boundary. A vertex heavy at some groups has at most \(1/a\) such memberships. At \(x\in S\) let \(m_xD\) be its number of neighbors in groups. The extra heavy-contact edges there are at most \((E/a^2)m_xD\). Elsewhere they are at most \((E/a^2)D\). Write \(\sigma_x=1\) on \(S\), \(1-\tau\) on unreserved group vertices, and 0 on reserved endpoints. Then
\[
       \Delta(H)\le2D,\qquad
       \sum_{z\in N_H(x)}\sigma_z\le D .                       \tag{7}
\]
For \(x\in S\) the latter uses \(E/a^2<\tau\). For a group vertex use
\((1-\tau)(1+10^{-160})+r+E/a^2<1\). Each \(H\)-edge has endpoints at \(G\)-distance at most six.

Set \(a_i=a2^{-i}\) for \(i\ge0\), and \(Y_{Bi}=\{x\notin B:a_i/2<a_B(x)\le a_i\}\), \(n_{Bi}=|Y_{Bi}|\). Only nonempty sets are used. They are the light contacts. We will use
\[
 \sum_i a_i n_{Bi}\le2ED,\qquad
 |\{B:x\in Y_{Bi}\}|\le 2/a_i,\qquad
 \sum_{0\le i<I}2/a_i<M.                                      \tag{8}
\]
The middle inequality uses disjointness of groups. A group has at most \(D\) nonempty scales, since positive contact sizes are integer multiples of \(1/D\).

### 4.4. A fixed timetable

Independently give \(x\) label \(j\) with probability \(h\sigma_x\) for each of the \((1-f)/h\) batches, and give it the remaining label \(*\) otherwise. Write \(X_j\) for a batch, \(S_*=S\cap X_*\) and \(U\) for the group vertices of \(X_*\).

Here and below a weighted test set has weights in \([0,1]\), with unweighted sets as a special case. For each of the following sets of total weight \(W\) require, in every batch, a sum within \(\xi h(D+W)\) of the expectation. Use tolerance \(\xi(D+W)\) for the last label.
* \(N_H(v), N_G[v]\), either of these restricted to \(S\) or to group vertices, each \(B\), and \(B\setminus N_G(x)\) for every exterior contact.
* Each \(Y_{Bi}\), the set of heavy contacts of each \(B\), and **each of these sets intersected with \(S\)**. This last restriction matters because group vertices have a higher probability of the last label.
* For each \(v\in S\) put \(T_v=N_G(v)\cap S\). For \(y\in T_v\) put \(Z_{vy}=T_v\setminus N_H[y]\). Use all \(Z_{vy}\) and also \(T_v\) weighted at \(y\) by \(|Z_{vy}|/D\).

These requirements are simultaneous. For independent \([0,1]\)-valued summands of total mean \(\mu\), the log moment bound at \(u\) is \((e^u-1)\mu\), by convexity and \(1+x\le e^x\). With \(u=\pm \xi/2\) and \(\mu\le h W\) either batch tail is at most \(\exp(-\xi^2 h(D+W)/4)\), and for the last label use \(h=1\) in this estimate. Apply the symmetric local lemma as in Section 10 and fix the labels.

Here are useful consequences, including slack in the displayed constants.
\[
\begin{split}
 |X_j\cap N_H(v)|,\ |X_j\cap N_G[v]|&\le (1+4\xi)hD,\\
 (1-2\tau)hD\le |B\cap X_j|&\le 2hD,\\
 |N_H(v)\cap S_*|,\ |N_G[v]\cap S_*|&\le 3 fD,\\
 |U\cap N_G[v]|&\le3\tau D,\qquad
 \tfrac12\tau D\le |U\cap B|-k_B\le2\tau D.                  \tag{9}
\end{split}
\]
For the penultimate bound use the reserved endpoint bound and the remaining group probability \(\tau+(1-\tau)f\). Inside a group at most \(2\cdot10^{-160}D\) endpoints were reserved. For any exterior vertex \(x\) at least \(.9r\tau D\) vertices of \(U\cap B\) are nonneighbors of \(x\), by (6) and the last-label bound. This holds trivially for a noncontact. At \(x\in S\), at least \((\tau m_x-3\xi)D\) original neighbors lie in \(U\).

## 5. The main injection

### 5.1. State and tests

At each unprocessed vertex \(x\) keep a set \(A_x\) of colors, initially all \(q\). A color in it has never been used by a processed \(H\)-neighbor. At each target \(y\) keep a bit \(e_y\), initially 1. A bit 1 certifies that nobody has sent to \(y\). A zero bit may also be the result of a dummy removal. The live cells are
\[
           (x,c)\quad\text{with }c\in A_x,\quad e_{g_x(c)}=1 .
\]
There will also be small sets of vetoed colors \(V_x\), initially empty. Vetoes do not change the live cells. They prevent further uses of a color by specified light contacts. We prove below that \(|V_x|\le \xi D\).

Here are the inductive tests at time \(s\). A future batch includes the one just about to be processed. An error specified as \(s\xi N\) is absolute.
1. At each unprocessed \(x\), the number of live cells equals \(p^2 q\) within \(s\xi D\).
2. At each \(y\) and future batch \(X_j\), put \(W=N_G[y]\cap X_j\). The number of \(x\in W\) with \(c_{yx}\in A_x\) equals \(p|W|\) within \(s\xi hD\).
3. For each fixed \(c\), future \(X_j\), and test set \(Y\) from the list below, count its members \(z\in X_j\) with \(e_{g_z(c)}=1\), counting each member once. Require \(p\) times its size in \(X_j\), within \(s\xi N\). Use
   * \(Y=N_H(v)\), \(N=hD\),
   * \(Y=Y_{Bi}\), \(N=h(D+n_{Bi})\),
   * the set of heavy contacts of each \(B\), \(N=h(D+|Y|)\).

All hold initially. At each \(x\in X_j\), independently choose uniformly one of the live colors outside \(V_x\). The denominator lies between
\[
                  (p^2-2\xi)D\quad\text{and}\quad(p^2+2\xi)D.  \tag{10}
\]
Forbid, as small two-trial words, equal colors on adjacent vertices in \(H\) and two choices sending to the same target. Other tests to be imposed in this same product experiment are given below.

### 5.2. Exact equalization

At any vertex \(v\) that will still be unprocessed after this batch, delete a present color \(c\) if any current \(H\)-neighbor chooses it. For a live ticket \(e_y\), delete it if any current choice sends to \(y\). The sum of the probabilities of the possible real deletions of **either one** of these resources is at most
\[
        \frac{[p(1+4\xi)+\xi]h}{p^2-2\xi}\le (1+\eta)h/p=d.  \tag{11}
\]
For a color use test 3 and ignore whether the competitor has this color in its own set. For a ticket use test 2, ignoring vetoes. Use (9), (10) in both cases. The last inequality follows from \(p\ge f/2\).

For each such resource let \(w\) be the actual probability of deletion by at least one of the real trials, computed before forbidding any current words. Add a private independent coin deleting this resource with probability \((d-w)/(1-w)\). These are valid probabilities by (11). The new survival probability of each resource is exactly \(1-d\). For a live cell at a vertex \(v\) outside this batch, a trial at \(z\) that can remove \(c\) at \(v\) might also send to \(g_v(c)\) **by a different choice**. The two survival events need not be independent.

No single outcome at \(z\ne v\) can both choose \(c\) and send to \(g_v(c)\), by injectivity at fixed color. Let \(\alpha_z,\gamma_z\) be its respective removal probabilities for these two resources. Their joint survival factor is \(1-\alpha_z-\gamma_z\), as compared with \((1-\alpha_z)(1-\gamma_z)\) in the product of the two marginal survivals. The coins are separate. By telescoping products of factors in \([0,1]\), a live cell thus survives with probability between
\[
              (1-d)^2-\sum_z\alpha_z\gamma_z
                     \quad\text{and}\quad (1-d)^2.
\]
The sum is at most \(d/((p^2-2\xi)D)\le \xi h/10\). This estimate needs neither an independence assumption for distinct choices at one sender nor any independence in the successful outcome. We will use the stronger direct concentration tolerance \(\xi hN/2\) wherever this small bias is present. The proof of Section 3.2 still gives (4) with that tolerance by replacing the first negative term by half of itself.

### 5.3. Updating the tests

For each of tests 1–3, impose a deviation at most \(\xi h N/2\) from expectation for the new statistic, where for test 1 use \(N=D\). These are large tests. A sender can ruin at most two live cells at a fixed vertex, one via color and one via its ticket. At test 2 all the colors \(c_{yx}\) are distinct, so a sender affects at most one summand. In test 3 the targets \(g_z(c)\) are distinct at fixed \(c\). Each coin concerns just one resource. Hence changing an outcome changes any of these statistics by at most 4.

For each test, project a trial to default if it makes no deletion attempt relevant to the statistic. For an individual resource the sum of the probabilities of all attempts, including the coin, is at most \(-\ln(1-d)\le d+2d^2\), from the product of its survival factors. Thus in tests 1–3, \(R\le 20dN\). The expected statistics for tests 2 and 3 equal the old ones times \(1-d\). For test 1 use Section 5.2 and \(q\le2D\). The test costs and induction follow from Section 3.2 and \(p(1-d)=p-(1+\eta)h\).

We also need a weighted consequence of the unweighted ticket tests. Whenever a weighted ticket upper bound is needed, sum the light tests multiplied by \(a_i\), and the heavy test multiplied by 1. Thus, with
\[
                            E'=10^{-100},
\]
the sum of \(a_B(z)e_{g_z(c)}\) on exterior contacts of any group in any current batch is at most \(2p h E'D\). Indeed the sum of the weighted set sizes is at most \((2E+E/a)D\) and the errors at most \(10\xi hD\), by (8) and the timetable. This also follows if there are no contacts.

### 5.4. Simultaneous small words

At a specified outcome of a sender, competing outcomes for each of the two kinds of pair words have total probability at most \(d\), by (11) also for a vertex in the batch (the same test 3 still applies). The two-trial tilt is at most \(e^{4b}\). Thus the charge at this resource is at most \(2d e^{4b}\) times its probability, less than \(b/16\) times that probability. Section 6 adds some small words. Everything else during a main batch will be a large test.

## 6. Preventing an exterior color from blocking a group

The main batches and \(S_*\) together will be called the preliminary vertices. We will establish two facts.
* for each group and color, light preliminary contacts using that color have total contact weight below \(10^{-29}\),
* for each target, only a tiny number of its group edges can have colors with substantial outside restrictions.

For \(t\in V\) put \(Q_t=N_G[t]\cap U\). For \(x\in Q_t\) write \(B_x\) for its group and \(c_x=c_{tx}\) when \(t\) is fixed. These \(c_x\) are distinct.

### 6.1. Increments

For each \(B,i,c\), cap the number of current members of \(Y_{Bi}\) choosing \(c\) at
\[
 L_i=L+i+\lfloor K w_i\rfloor,\qquad
 w_i=\frac{10h}{p}\left(\frac{n_{Bi}}D+\frac{5\xi}{p}\right).    \tag{12}
\]
Indeed the total of the tilted probabilities for this choice on the set is at most \(w_i\). Use test 3, the timetable bound and (10), discarding vetoes in the upper bound. Explicitly it is at most
\[
 \frac{e^{2b}[p h(n_{Bi}+\xi(D+n_{Bi}))+\xi h(D+n_{Bi})]}{(p^2-2\xi)D}.
\]
We will use the same cap when the last sparse vertices \(S_*\) choose their colors, with the replacement
\[
                    w_i=\frac{10 f}{\delta}(n_{Bi}/D+1).
\]
There, the last-label bound on \(Y_{Bi}\cap S\) and at least \(\delta D\) available colors per sender suffice. The exponent in the tilt at that step will use \(\beta=10^{-50}\).

Forbid each set of \(L_i+1\) such specified choices as a small word. For a fixed trial outcome in this set the remaining tilted word cost, before the factor for this outcome, is at most \(w_i^{L_i}/L_i!\), by expanding the power. The inequality \(m!\ge(m/3)^m\) follows from \(e^m\ge m^m/m!\) and \(e<3\). Summing at the resource over memberships costs at most its probability times
\[
       2\sum_{i\ge0}\frac{2^{i+1}}{a}(3/K)^{L+i}< b/16 .       \tag{13}
\]
Here \(L_i\ge K w_i\) even after flooring. The factor 2 covers the tilt at the given outcome itself.

The sum of the \(K a_i w_i\) over all steps including the last sparse step and all scales is less than \(10^{-100}\), by (1), (8), \(p\ge f/2\) and \(\sum a_i=2a\). More explicitly an upper bound is
\[
 10K\big[5000(2E+20a\xi/f)+(f/\delta)(2E+2a)\big].
\]
The remaining terms \(a_i(L+i)\) sum to \(2a(L+1)<10^{-34}\) in any one step. On scales \(i\ge I\) even their sum over \(1/h+1\) steps is at most \((1/h+1)a\,2^{1-I}(L+I+1)<10^{-100}\).

### 6.2. Vetoes and their distribution

For \(i<I\) together, keep the actual total contact weight \(Z_{Bc}\) of earlier light choices of \(c\) on these scales. Set
\[
                       U_{Bc}=\min(F,e^{\lambda Z_{Bc}}).
\]
Once \(U_{Bc}=F\), veto \(c\) at every future vertex in these same sets \(Y_{Bi}\), \(i<I\), for this group. Let \(V_x\) be the union of such vetoes at \(x\). The weight at any column before the step in which it first reaches \(F\), or before its last nonzero increment if it never does, is at most \(\ln(F)/\lambda<10^{-30}\). The last increment is bounded by (12), also for \(S_*\). With the tail estimate above this proves the required \(10^{-29}\).

We need control both on \(V_x\) and on the number of vetoes falling on the following special cells.
\[
       \mathcal C_{tj}=\{(z,c_x): x\in Q_t,\ z\in B_x\cap X_j\}.
\]
For fixed \(t,j\) and \(c=c_x\), give \(U_{Bc}\) weight
\[
   \omega_{Bc}=\frac{|\{z\in B_x\cap X_j:z\in
                             \bigcup_{i<I}Y_{Bi}\}|}{2M hD}
\]
for each \(B\). For colors absent from this description put weight 0. For a second kind of test, at each fixed \(B_0\) give its \(U_{B_0c}\) weight 1 at every \(c\) and the other groups weight 0. In each test \(\sum_B\omega_{Bc}\le1\) by (8), (9). The weights are fixed by the timetable. Require for each test
\[
        \frac1q\sum_c \sum_B\omega_{Bc} U_{Bc}
              \le (1+s)\exp\left(\sum_{\rm past} \gamma\right),
       \qquad \gamma=10^3\lambda E' h/p .                     \tag{14}
\]
The right side starts at 1 and stays below 3 by (1). We only need updates through the main batches. Consequently
\[
   |V_x|\le 3M q/F\le \xi D,\qquad
   |\{(z,c)\in\mathcal C_{tj}:c\in V_z\}|
                             \le 6MhDq/F\le \xi hD^2.         \tag{15}
\]
The second statement uses the weighted test, so even vetoes coming from entirely different groups at different \(z\)'s are covered.

For proof of the updates, in a main batch an unfrozen \(U_{Bc}\) increases to at most
\[
      U_{Bc}\prod_z \big(1+(e^{\lambda a_B(z)}-1)
                                      {\bf1}_{z\text{ chooses }c}\big),
\]
over current contacts on the indicated scales. Use just the old value if frozen. Since \(\lambda a<1\), \(e^{\lambda a_B(z)}-1\le 2\lambda a_B(z)\). By the weighted consequence of Section 5.3 and (10), the tilted sum of the terms added inside the individual factors is at most \(\gamma\). Thus the expansion has tilted cost at most \(U_{Bc} e^\gamma\).

Write \(V_c'=\sum_B\omega_{Bc} U'_{Bc}\) for the updated weighted sum and \(A\) for the old right side in (14). Expand \(\prod_c(1+\theta V_c')\), where \(\theta=h/(100F)\), using the upper bounds just given. A term requiring one trial to choose two different colors vanishes. In a single color only one \(B\) is selected in each linear sum. Consequently the cost of the product is at most \(\exp(\theta q A e^\gamma)\). On failure of (14) the actual product is at least
\[
       \exp\big(\theta q(1-\theta F/2)(A e^\gamma+h)\big)
\]
because \(0\le V_c'\le F\), \(\ln(1+x)\ge x-x^2/2\) for \(x\ge0\), and the new threshold is at least \(A e^\gamma+h\). Dividing gives cost at most \(\exp(-h^2D/(200F))\), sufficient in (4). This proves the veto induction.

### 6.3. Exterior restrictions seen at a target

For every \(t\) keep the following total over preliminary vertices.
\[
 J_t=\sum_{x\in Q_t}
        \sum_{\substack{z\notin B_x,\ z\ {\rm preliminary}\\
                                      z\ {\rm chooses}\ c_x}}a_{B_x}(z).
\]
We require \(J_t\le10^{-80}D\). Each current trial contributes to at most one \(x\), by distinctness of \(c_x\), and its contribution lies in \([0,1]\). In a main step the tilted mean is at most \(20E'hD/p\), by Section 5.3 and (10) summed over at most \(q\) colors. Require the increment at most \((20E'h/p+\xi h)D/\ln2\). Section 3.2 gives cost at most \(e^{-\xi hD}\). On \(S_*\), the last-label estimates on the light scales and the heavy set, all restricted to \(S\), give total available exterior weight at most \(2fE'D\) for any group. Thus take tilted mean bound \(20fE'D/\delta\) and increment at most \((20fE'/\delta+10^{-90})D/\ln2\). These requirements imply the stated bound by (1).

## 7. Two further estimates for the main batches

### 7.1. Unused colors along the edges at a target

At the end of the main process let \(P_B\) denote all colors unused by main vertices **inside** \(B\). We will have
\[
          |\{x\in Q_t:c_x\in P_{B_x}\}|\le 10\tau^2 D
                         \qquad \text{for every }t.            \tag{16}
\]
This test is needed even at a vertex with one neighbor in each of many different groups. A per-group count alone would not establish it.

For each \(t,j\) and as long as \(X_j\) is future, let \(W=|\mathcal C_{tj}|\) and let \(Y\) count its live cells. They are distinct since the \(c_x\) are different. Require
\[
                           Y\ge p^2 W-2s\xi hD^2.              \tag{17}
\]
Initially all are live. To advance through an earlier batch, upper bound the loss by the sum of all deletion attempts at either resource of each currently live cell. Count every attempt, including coins, even in case of duplication. Its expectation is at most \((2d+4d^2)Y\). Each independent trial contributes at most \(4D\). Indeed, via its color it can affect cells of just one \(c_x\), on at most \(2hD\) rows. Via its target it affects at most one row at each color by the involution property. The same bound holds for coins. Divide by \(D\) and use the nonnegative sum estimate of Section 3.2 with \(N=hD\), imposing a loss at most
\[
                        (2d+4d^2)Y+\xi h^2D^2 .
\]
Here \(Y\le W\le 2qhD\), so the normalized mean is within the required bound. Since \(5d^2 W\le \xi h^2D^2\), the new value is at least \((1-d)^2Y-2\xi h^2D^2\), proving (17). In particular we did not use a bounded-differences estimate with one independent trial per cell.

When processing \(X_j\), count the actual choices of cells in \(\mathcal C_{tj}\). The expected number is at least
\[
 \frac{p^2 W-3\xi hD^2}{(p^2+2\xi)D}
                  \ \ge\ (1-2\tau)h|Q_t|-10^{-100}hD          \tag{18}
\]
by (9), (15), (17). The sum of the probabilities of choosing one of these cells over all trials is at most \(2qhD/((p^2-2\xi)D)\le10^{1500}hD\). Take precisely those choices to be relevant in the projection lemma, with \(N=D\). Require a count at least its expectation minus \(\xi hD\). On success of the small words and all earlier deletions, a color is used at most once inside its group, since each group was made a clique in \(H\). Thus every counted choice removes a different \(x\) from the left of (16), over the entire process. Summing (18) leaves at most \((2\tau+f)|Q_t|+2\cdot10^{-100}D\le10\tau^2D\). The estimates use the already fixed \(U\), including the reserved endpoints.

### 7.2. Repeats for the last sparse vertices

Consider \(v\in S\) with \(m_v\le\epsilon/10\). There are at least \(.9\epsilon D^2\) missing unordered pairs of \(G\) in \(T_v\), since \(v\) is not a seed. If their number is \(l\), then
\[
       \sum_{y\in T_v} m_y D\le |T_v|(m_v D+1)+2l .
\]
Indeed the \(G\)-neighbors of \(y\) within \(T_v\) leave at most \(D-|T_v|+1\) plus its number of missing neighbors there for all outside edges. Thus at most \((E/a^2)(|T_v|(m_vD+1)+2l)\) of the missing pairs become edges of \(H\). In particular
\[
                 \sum_{y\in T_v}|Z_{vy}|\ge\epsilon D^2.       \tag{19}
\]

Use the first time window \([0,P)\) to supply colors, and \([P,2P)\) to repeat them. For every \(y\in T_v\) scheduled in the second window keep a set \(C_{vy}\) of distinct colors used on \(Z_{vy}\) during the first window and still live at \(y\). Start empty. We may discard extra colors. We show that just before \(y\)'s batch,
\[
                     |C_{vy}|\ge P|Z_{vy}|-500P^2D .          \tag{20}
\]
Throughout these two windows (10) gives choice probabilities at most \(2/D\) for individual colors, and each unprocessed row has at most \(6P D\) nonlive colors. Also \(d\le2h\), and \(|C_{vy}|\le 2P D\) by the timetable.

In each first-window batch count distinct new colors chosen at \(Z_{vy}\cap X_j\), live at \(y\) just before this step and absent from \(C_{vy}\). If \(n=|Z_{vy}\cap X_j|\le2hD\), the mean count is at least
\[
             n-16Pn-\binom n2(2/D).
\]
The two subtractions account for unavailable or old colors and for equal pairs of proposals, respectively. Expose just these \(n\) trials and impose the lower tolerance \(\xi hD\) by Section 3.2. The count changes by at most two on changing one trial. In either window the old retained colors lost to deletion attempts have sum of expected attempts at most \(2P D(2d+4d^2)\le 10PhD\), each trial contributing at most two. Require at most \(10PhD+\xi hD\) such attempts using the nonnegative sum test.

We must also handle a newly supplied color lost in the **same** batch. For each distinct such color choose a supplying trial and a trial attempting its deletion at \(y\), possibly a dummy coin. They are different trials. The supplier is not an \(H\)-neighbor of \(y\), and it cannot use \(y\)'s ticket for that color by injectivity at fixed color. Among the selected pairs a trial belongs to at most three pairs, once as a supplier and at most once for each kind of deletion, since the colors are distinct. If more than \(50PhD\) distinct new colors are so lost, greedy selection gives at least \(k=\lceil 10PhD\rceil\) disjoint pairs, as each selected pair removes at most five pairs including itself. The sum of probabilities of all specified witness pairs, with their two outcomes, is at most
\(2hD(2d+4d^2)\le10h^2D\), by summing first over the supplying choices and then the independent deleting trials. The tilted cost of the union over disjoint \(k\)-sets is at most
\[
              (20h^2D)^k/k!\ \le\ (6h/P)^k ,
\]
which suffices in (4). Treat the union as a large event with its entire scope. This argument does not condition on other small words.

Keep the surviving new colors and all surviving old colors. The first-window sum of \(n\) is at least \(P|Z_{vy}|-2\xi P D\). Subtracting the losses above over at most \(P/h\) first-window and \(P/h\) second-window batches gives (20). For each second-window batch the weighted timetable and (19) give
\[
             \sum_{y\in T_v\cap X_j}|Z_{vy}|\ge \epsilon hD^2/2 .
\]
The probability that \(y\) chooses a retained color is at least \((|C_{vy}|-\xi D)/(2D)\) by (10), (15). Thus the expected number of repeats here is at least \(\epsilon P hD/5\), using (20) and \(|T_v\cap X_j|\le2hD\). Require at least \(\epsilon P hD/10\) by the projection estimate on these trials. Over the second window this saves at least \(\epsilon P^2 D/10\) subtractions when counting distinct colors on earlier neighbors of \(v\). Every counted occurrence repeats a color already in the first window, even if several of the counted occurrences use the same color.

### 7.3. Completing the main induction

Each batch is a fresh finite product experiment given the previous successful outcomes. Tests specified only as desired one-sided inequalities can be imposed via the sufficient tests above. Small words satisfy (3) by (11) and (13). All other tests have cost (4), with locality as in Section 10. Consequently Section 3.1 gives success of all requirements of this batch together. This advances the deterministic bounds needed before the next experiment. At the end we have a proper \(H\)-coloring on the main vertices and an injection on them, by the irrevocable deletions and the small words.

## 8. Starting the second injection

The vertices of \(S_*\) have at least \(\delta D\) choices each after excluding vetoes and the colors of all main \(H\)-neighbors. Indeed at \(x\) the extra edges in \(H\) cost at most \((E/a^2)m_xD\) while the uncolored group vertices save at least \((\tau m_x-3\xi)D\). If \(m_x>\epsilon/10\), these savings suffice after subtracting another \(\xi D\) for vetoes. Otherwise include the savings of Section 7.2. We no longer exclude colors on account of main tickets. This starts a **new** injection.

Choose independently uniformly on these sets. Use (3) with \(\beta=10^{-50}\). Prohibit equal colors on adjacent \(H\)-vertices of \(S_*\), and equal targets. The small-word charge per outcome, divided by its probability, is at most \(e^{4\beta}6f/\delta\) from these two kinds combined, by (9). Also impose (12), (13) with the last-step parameters and the last bound in Section 6.3.

We require a further local estimate on the set of occupied targets. Use the test sets
\[
 \mathcal T=\{N_G[x]:x\in V\}\ \cup\
       \{\{g_x(c):x\in U\cap B\}: B\text{ a group},\ c\in[q]\}.
\]
Each has size at most \(2D\). Every target has total choice probability at most \(3f/\delta\), by (9). In any test set require at most \(10^{-60}D\) sends from \(S_*\). Each trial sends at most once, so the final positive-sum bound of Section 3.2 applies with tilted mean at most \(12 f D/\delta\). It gives (4). Thus these requirements hold jointly by (3). This fixes the preliminary vertices and proves both claims of Section 6 for them.

## 9. Completing the second injection in the groups

In \(U\cap B\) make the reserved pairs double rows and the other vertices singleton rows. Every row is independent in \(G\). Write \(n_B=|U\cap B|-k_B\). There are at least \(n_B\) colors in \(P_B\), because the main vertices of \(B\) received distinct colors. Retain any \(n_B\) of those colors as columns. This entails no probability or typicality assumption. A cell of color \(c\) sends from each member \(x\) of its row to \(g_x(c)\). Two sends in one cell are distinct.

Call a column exceptional if more than \(.001n_B\) rows see that color across an edge to a preliminary vertex outside \(B\). There are at most \(2\cdot10^3 E D/\tau\) such columns in each group, by the boundary. For a fixed target \(t\), at most
\[
           2\cdot 10^{3}\cdot 10^{-80}D/\tau
                          =2\cdot10^{-71}D                     \tag{21}
\]
members \(x\in Q_t\) can have \(c_x\) an exceptional column in \(B_x\). Indeed each contributes at least \(.001 n_{B_x}/D\) to \(J_t\), since every forbidden row has an exterior adjacency of this color. This explains the need for the second statistic of Section 6.

### 9.1. Assigning exceptional columns

For each such column make a list of rows that have no outside preliminary neighbor of its color and send to no target already used by \(S_*\). Also discard rows with more than \(10^{-60}D\) edges out of their group. There are at least \(r\tau D/2\) rows remaining. To check this, at most one exterior heavy contact has this color by properness in \(H\). There are at least \(.9r\tau D\) residual vertices nonadjacent to it by the nonneighbor bound after (9), or all residual vertices are available if it is absent. Light contacts exclude at most \(10^{-29}D\) vertices. We may discard all \(2k_B\) paired vertices for this count. At most \(10^{-60}D\) vertices are excluded by occupied targets at this color by the second kind of set in \(\mathcal T\) and injectivity at fixed color. The last row restriction excludes at most \(10^{60}ED\) rows. These losses prove the list bound.

Choose a row independently uniformly in each list. Use (3) with \(\beta=10^{-30}\). Forbid equal rows in the same group, any equal sends between two choices, and adjacent vertices of equal color across groups. At a given outcome divide its word charges by its probability. The resulting total for these three kinds is at most
\[
  e^{4\beta}\frac{2}{r\tau D}
       \left(2\cdot10^3 ED/\tau+4\cdot10^{-71}D+10^{-60}D\right)
                                                     <\beta/16. \tag{22}
\]
Indeed for the two possible sends use (21) twice, each candidate coming from one specified row in one column. Across groups a boundary edge has at most one opposing row choice of the given color. The last restriction on the lists is useful precisely for this per-outcome estimate.

For each set of \(\mathcal T\) require at most \(10^{-34}D\) new sends into it. By (21) the total choice probability per target is at most \(4\cdot10^{-71}/(r\tau)\). Each trial contributes at most two, so apply the last estimate of Section 3.2 after dividing by two. This gives (4).

We need an additional bound, for each \(B,c\), on the number of vertices of \(B\) seeing that color from other exceptional assignments. An outside candidate row has weight equal to its number of edges into \(B\) divided by \(D\). It has weight at most \(2r\) and the total over all candidate rows for color \(c\) is at most \(ED\), by the boundary and the fact that each group has at most one such column. Split positive weights into intervals \((a_i'/2,a_i']\), where \(a_i'=2r\,2^{-i}\). Let \(l_i\) be the number of candidate rows in the interval, counting their groups as part of the row identification. The total tilted mass there is at most \(w_i'=4l_i/(r\tau D)\). Prohibit \(L+ i+\lfloor K w_i'\rfloor+1\) simultaneous choices there, using words on distinct trials. Each specified outcome belongs to at most \(4/a_i'\) such intervals at scale \(i\) across groups, since its total contact weight is at most two. The factorial estimate of (13) gives divided charge at most
\[
           2\sum_{i\ge0}(4/a_i')(3/K)^{L+i}<\beta/16 .
\]
The resulting normalized number of edges is at most
\[
                  4r(L+1)+8KE/(r\tau)<10^{-12}.                \tag{23}
\]
These tests work also when no exceptional column occurs. Fix a successful outcome by (3). All exceptional assignments now form part of the second injection together with \(S_*\).

### 9.2. Ordinary permutations

Delete the used rows and exceptional columns. Each remaining square has order \(m_B\) between \(\tau D/3\) and \(2\tau D\). Independently permute its columns onto its rows. Forbid a cell for a conflict with a colored vertex outside the group or a send to an already used target of the second injection. The numbers of such cells are bounded as follows.
* In a row there are at most \(2rD+2(10^{-60}+10^{-34})D\), counting all outside adjacencies and using the first kind of set in \(\mathcal T\).
* In a column there are at most \(.001 n_B+10^{-12}D+(10^{-60}+10^{-34})D\), by its ordinary status, (23), and the second kind of set in \(\mathcal T\).

Both are less than \(.01m_B\). Distinctness within a group already ensures that no other conflict with previously assigned vertices of the same group is possible.

As well as these single cells, forbid two compatible cells giving an equal color on an edge across groups, or sending to a common target. By (16) there are at most \(10\tau^2D\) candidate sends to any given target, since a candidate always uses an unused main color. For a fixed cell, the number of other conflicting cells is therefore at most \(2rD+20\tau^2D\). This counts the possible outside adjacencies for its color and both possible sends. The conditional probability of a specified compatible second cell given the first is at most \(4/(\tau D)\), including when the two cells are in the same square, by \(m_B-1\ge\tau D/4\). Apply (5) with all \(R_i=1.1\). At any row or column the sum of the probabilities of its cells is 1. Its cost is bounded by
\[
              .01(1.1)^2+(1.1)^4\,4(2r+20\tau^2)/\tau
                                                           <.1 .
\]
This covers all remaining constraints. In particular it counts pairs of cells in different rows of a single group with the same target. This proves the second injection and finishes the combinatorial construction.

## 10. Locality and simultaneity

Here are details supporting the polynomial locality bounds, so that no dependence on the total order of the graph is hidden in the proof. Anchor a group at its seed and a vertex at itself. A member is within distance 2, any contact within 3. A pair of vertices in one group has distance at most 4. An \(H\)-edge has length at most 6 in \(G\). In the timetable and reserved-pair applications the scopes are within radius 10 of their center or seed. The label of a reserved endpoint is determined by the single trial of its group. The weights and index sets in the timetable are already fixed before drawing labels.

In one main batch anchor a trial at its vertex, a ticket coin at its target, and a color coin at its vertex. The past, timetable, sets of vetoes and current distributions are fixed, not random inputs in the current experiment. For the tests of Section 5, a neighbor set or contact set uses radius at most 6 and a deletion test extends this by at most 6, or 2 for a send to a ticket. In Section 6 a cell of \(\mathcal C_{tj}\) uses a neighbor \(x\) of \(t\) or \(t\) itself and a member of its group, hence distance at most 5. The weighted veto tests extend from there to a group at which the member is a contact and then to another contact, adding at most 6. The exterior statistic uses at most radius 6. In Section 7 the live-cell updates add at most 6 to radius 5. A repeat test uses \(T_v\), deletions at a member of \(T_v\), their coins and current senders, all within radius 7. The word union for simultaneous spoiling uses exactly these same types of trials.

For the last sparse and exceptional choices, the sets in \(\mathcal T\) have radius at most 3. A sender using a target therein is at distance at most one more, and its exceptional trial is anchored at most two further away. All large scopes in any one application are thus within radius 14. Even allowing every possible empty or nonempty index, there are fewer than \(D^{12}\) large tests per anchor. One may count a type and sign (fewer than 100 choices), at most two vertex indices in closed neighborhoods of the anchor for repeat tests, one batch, one color, one scale, and the two choices of window or restricted set. For the weighted veto and aggregate cell tests the index is just \(t,j\), not the set of members in the sum. There are at most \(D^3\) trials per anchor, using \(q\le2D\) and \(1/h<D\). The ball of radius \(l\) has at most \(2D^l\) vertices for \(l\ge1\). This gives fewer than \(D^{40}\) trials per large scope and \(D^{80}\) large scopes per trial. In the two symmetric applications dependency neighborhoods, including self, have size at most \(D^{80}\) by radius 28. Their stated probabilities are at most (4). In every application disjoint sets of trial variables are independent of the full family on the other set of variables. Small words, including the unbounded scale sizes, are charged by their resource estimates, not counted as large scopes.

## 11. Adversarial audit

**What limits the degree range.** The obstruction here is in the finite-batch invariant. It is not a counterexample to total coloring. For example take a nonempty regular graph with at least one vertex in \(S\) and \(0<D<1/((1+4\xi)h)\). The upper bound on the integer \(|N_G[v]\cap X_j|\) in (9) then forces every batch to be empty. On a regular graph all of whose vertices belong to \(S\), the last-label bound \(|N_G[v]\cap S_*|\le3 fD\) is now impossible. Such graphs exist throughout this range for \(D\ge2\), for example \(K_{D,D}\). This is an exact incompatibility, independent of the choice of constants in the final permutation estimate. Coarsening time while keeping the rest of the proof also encounters a real obstruction. Simultaneous equalization needs individual probabilities below the step hazard, and in a late batch a list of scale \(p^2D\) need not even contain one color if \(p\) is taken below \(D^{-1/2}\). These observations delimit the method and do not rule out different all-degree methods.

**Why the repair stops at four.** The two injections permit two incoming edges and one outgoing edge at the same vertex. An explicit example is a properly 3-edge-colored \(K_4\), with colors 1 on \(01,23\), 2 on \(02,13\), 3 on \(03,12\), and formal color 4 everywhere. Vertex colors \((3,1,2,4)\) send \(0\) to \(3\), \(1,2\) to \(0\), and \(3\) to itself, with injections on \(\{0,1\}\) and \(\{2,3\}\). The removed star needs three colors disjoint from the original palette. Also an odd unicyclic component need not be two-edge-colorable. These are limitations of the fresh-palette repair, not lower bounds on the total chromatic number.

**Extremal and irregular inputs.** An isolated \(K_{D+1}\) forms a single group without any contact restrictions. The procedure does not assume a parity-compatible missing-color assignment. An even-order clique and a balanced complete bipartite graph can require the conjectured second extra color. The former goes through the permutation step, while a \(K_{D,D}\) at the stated threshold has no seeds and its neighborhoods have every possible missing pair. Powers of odd cycles can have extensive overlap of neighborhoods. The proof uses the actual number of missing pairs and actual intersections in (6), and never requires a chosen parity, a girth condition or distinct outside witnesses. Regularization allows arbitrary deficits and disconnected input. Isolated vertices in a graph of positive maximum degree cause no exception in regularization. A purely edgeless graph is outside the main theorem and needs at most one color.

**Probabilistic dependencies.** In a given batch the coins depend on the previously fixed state and on product-law probabilities. The coin outcomes are independent of each other and of proposal outcomes. None are computed from the actual current proposals. The covariance of color and ticket survival in one cell is accounted for in Section 5.2. The projection in Section 3.2 requires deleting small events that *would be lost* by forcing a word, including outcomes forbidden by a default literal. A large event using a changed coordinate is always deleted. Paying a full positive-literal penalty at every projected default would invalidate the concentration estimate. The aggregate in (17) is charged as a sum of deletion attempts because one trial can affect many cells. For (14) it is essential to aggregate influences at the same color before multiplying. A contact can affect several groups at once.

**Order of choices and marginal information.** The forced endpoints precede the timetable. The timetable controls \(S_*\) separately inside contact sets, since the total last-label mass there can be much larger. All \(\mathcal C_{tj}\) and all their weights are fixed before the main trials start. Equations (15) and (17) hold for the relevant future batch before (18) is used. Even perfectly balanced per-vertex list lengths do not alone bound the number of unconsumed columns at an exterior target. A potential froze only the first \(I\) scales. Counting vetoes on every positive contact without the tail estimate would invalidate (15).

**Simultaneous choices and switches.** The first and second injections may have a common image. They may also produce cycles with incoming trees. The orientation argument counts the actual edges after dropping loops. All initial equal-color neighbor pairs and equal targets in a batch are explicitly forbidden. In later batches used colors at neighbors and tickets never return. In the last bijections same-square incompatible words have probability zero, and same-square compatible words pay a conditional \(1/(m_B-1)\). A double row has two distinct potential sends, and both are charged. The construction uses no interaction of Kempe paths beyond the initial edge coloring. Afterward the retained original edge colors never move. These facts exclude re-entry into earlier color switches as a hidden assumption.

## 12. Reproduction and status

Run `python3 -B verify_r2.py` with assertions enabled in the track directory. The script uses Python integers and rational numbers, geometric sums and the explicit one-sided exponential bounds proved above. Its probability-space checks cover nonuniform forcing, permutation forcing, shared-trial joint bias, weighted products and selection without replacement. Its graph checks construct edge colorings by fans, check the send involutions and the equalizing formulas, find two injections on finite examples, repair the removed components and check all vertex, edge and incidence constraints independently. It includes assignments with nontrivial double rows. The finite tests use direct search or a finite batch with its actual maximum hazard. They do not purport to run \(10^{16000}(1-f)\) batches or to verify a universal quantifier by sampling.

The arguments most in need of independent proof review are the projection accounting in (2)–(4), the use of distinct colors and distinct ticket images in opposite directions in (11), the weighted veto test in (15), and the passage from (17) to the uniform bound (16). The threshold is chosen for error margins and has not been optimized. There is no computer-only finite case split in the proof.

# Part II. Saving one more color by controlling path ends

## 13. Stronger asymptotic theorem and proof plan

**Theorem II.** For every finite simple graph of maximum degree
\[
                        D\ \ge\ 2^{10^{12}},
                  \qquad \chi''(G)\le D+3 .
\]
This theorem chooses the initial edge coloring. It need not preserve an arbitrary one. Part I gives a separate statement about arbitrary edge colorings. Part U gives a uniform bound without a threshold.

We will make the graph of removed edges a disjoint union of paths. Use Section 1.2 to reduce to a regular input. We use the notation for formal loops and sends from that section. First we change the edge coloring so that its missing colors are locally spread out. On a thin set \(W\) of vertices the missing colors will be used as vertex colors immediately. These vertices have no outgoing edge and can accept **two** incoming edges. All other vertices can accept one. Independently of this first selection we construct a small reserve set \(R\) of targets. The main process can use a first ticket at every target outside \(R\), and an additional ticket at every member of \(W\), including inside \(R\). The final vertices can only send to \(R\), and do so injectively. No actual or formal directed cycle will be allowed among senders. A component containing an undirected cycle would have to orient that cycle consistently since outdegree is at most one. This proves the claimed path property, so the repair uses just two fresh colors.

The argument below gives all changes to the estimates of Part I. The following convention applies throughout Part II. Put
\[
 \ell=\lceil\log_2 D\rceil,\quad T=\ell^{1000},\quad
 \alpha=\ell^{-10},\quad \rho=\alpha/4,\quad B_0=(1-\alpha)(1+\alpha-\rho).
\]
Here \(D\ge T^{120000}\). For example \(D>2^{\ell-1}\), and
\(\ell-1>120000000\log_2\ell\) at \(\ell=10^{12}\) and thereafter by monotonicity of \((\ell-1)/\ln\ell\). Define the entries of the table in Section 2 by replacing the **base** 10 in its powers by \(T\), leaving the prefactor 2 in \(\lambda\). Use
\[
 L=100000,\quad K=T,\quad I=17000\lceil\log_2 T\rceil,\quad
 E'=T^{-100},\quad \theta=T^{-65},\quad \gamma_0=T^{-14}.
\]
Thus \(T^{17000}\le2^I<T^{18000}\), \(\sum_{i<I}2/a_i<M\),
\(\ln(F)/\lambda<T^{-30}\). All times are still integral numbers of batches. As before \(p=1-(1+\eta)s\) and \(d=(1+\eta)h/p\). Define
\[
 v=1-\frac{(1+\eta)s}{1+\alpha-\rho},\qquad
 d_e=\frac{(1+\eta)h}{(1+\alpha-\rho)v}.
\]
Here \(v\) denotes a survival fraction when used in formulas for probabilities, not a graph vertex. We have \(v\ge p\), \(v\ge\alpha/2\), \(d_e\le d\), and \(\sum h/p\le 1400\ln T<T\).

For Section 3.2 use \(u=T^{-5600}\), the upper bound \(T^{1500}hN\) and the desired cost \(\exp(-T^{-90000}D)\le D^{-400}\). We may reduce the tolerance to \(\xi hN/1000\). Indeed \(16uT^{1500}\le \xi/10000\) and \(10bT^{1500}\le u\xi/10000\), so the projected and positive-sum bounds there give the stated cost even at \(N=hD\). This allows tests on quantities with sensitivity at most 40 or summands at most 40 by first dividing by ten, with error at most \(\xi hN/100\). The per-resource proof (2)–(3) is unchanged. For preparatory independent trials below we use the elementary bounded-differences bound
\[
 \Pr(|X-\mathbb E X|\ge t)\le2\exp(-2t^2/\textstyle\sum c_i^2)
\]
for changes of at most \(c_i\) in coordinate \(i\). To recall its proof, a variable in an interval of length \(c_i\) has variance at most \(c_i^2/4\), by comparison to its distance from the midpoint. This holds under every exponential tilt. Integrating the second derivative of the log moment generating function twice gives a centered log moment bound of \(u^2 c_i^2/8\). Apply this conditionally to the martingale differences of successive exposures, whose conditional ranges have the stated lengths, and optimize Markov's inequality at \(u=4t/\sum c_i^2\) for each sign.

We take groups \(B\), sparse set \(S\), graph \(H\), contacts, \(m_x\) at \(x\in S\), \(T_x,Z_{xy}\), exactly as in Sections 4.1, 4.3, 4.4, with (6) using \(T^{-160}\) in place of \(10^{-160}\). The proofs there use only \(T^{-100}\) for the preliminary deletion cutoff and the comparisons
\[
  2\epsilon/(r-T^{-100})<T^{-160},\qquad
  2\epsilon+T^{-160}< E,\qquad 4\epsilon+T^{-160}<r.
\]
We defer the choice of pairs and timetable. In particular no pair is required to meet \(W\). Throughout, an added edge between two different groups or from a group to \(S\) that is not in \(G\) arose from making heavy contacts a clique. Each vertex has at most \(E D/a^2\) such edges. Across the boundary of \(B\) there are at most \((E/a^2)|\partial_G B|\) of them. Indeed the number of other groups at which a member \(z\) of \(B\) is heavy is at most its exterior degree divided by \(aD\), and each such group adds at most \(ED/a\) incident edges.

## 14. Spreading the missing colors

Let \(\mu_x\) denote the missing color at \(x\) in a proper \(q\)-edge coloring. We can arrange, for each set \(Y\) listed below and each color \(c\),
\[
                |\{x\in Y:\mu_x=c\}|
                      \le 10|Y|/D+\ell^5.                     \tag{24}
\]
Use \(N_H[x]\), each group, the set of heavy contacts of each group, and each \(Y_{Bi}\). Also use the analogous dyadic sets for **added** outside adjacency to a group, with weights equal to the number of added neighbors inside divided by \(D\), and upper scales \((E/a^2)2^{-i}\). This includes \(N_H[x]\) at vertices with no group neighbors.

Start with any Vizing coloring. Let \(m\) be the largest power of two at most \(q\). Two subsets of the colors of size \(m\) suffice to cover them all, allowing overlap. Process one subset then the other. In a subset, identify its colors with binary strings of length \(\log_2 m\). In step \(j\) pair colors differing just in bit \(j\). In every pair of colors the nontrivial alternating paths pair up precisely the vertices missing one of the two colors, since each vertex misses exactly one color. On each such path independently choose with equal probabilities to exchange the two colors or to leave the path alone. The simultaneous exchanges are valid even with shared interior vertices, because different pairs have disjoint color sets. The missing-color changes are confined to endpoints. No bound on path length is needed.

For a prescribed prefix of length \(j\), let \(n\) be the number of members of \(Y\) in the subset with the preceding prefix. The new count has mean \(n/2\), and each trial affects at most two of these \(n\) vertices. Require the count at most
\[
                 (1+1/\ell)n/2+\ell^4/10 .
\]
For \(n=0\) this is automatic. Otherwise the squared changes sum to at most \(2n\), and the one-sided failure probability is at most \(\exp(-\ell^3/10)\), using \((x+y)^2\ge4xy\). Each path trial can occur in tests only through its two endpoints. The sets are local as in Section 10, and the number of prefix indices at most \(2D\). Each test uses at most \(2D^2\) trials, each in fewer than \(D^{30}\) tests, so the symmetric lemma applies at each step. The initial bound for the empty prefix is \(|Y|\). Iteration through at most \(\ell+1\) steps gives at most \(4|Y|/m+\ell^5\) per color in the processed subset, proving (24) after both subsets. Fix this edge coloring now. All the maps \(g\) and colors \(c_{tx}\) below refer to it.

For a group \(B\) and a color \(c\), the total weight of **all** light exterior contacts of missing color \(c\) is at most \(20E+2a\ell^5\), by (8), (24). For the added exterior edges the corresponding bound is \(20E^2/a^2+2(E/a^2)\ell^5\). In particular the sum of these two bounds is below \(T^{-38}\).

## 15. Two selections and a reservation of pairs

### 15.1. The sinks \(W\)

Let \(J\) consist of those \(H\)-edges whose ends have equal missing colors. Its maximum degree is at most \(2\ell^5\) by (24). Use independent marks of probability \(2\alpha\) at all vertices, retain a marked vertex if no \(J\)-neighbor is marked, and independently thin each surviving vertex \(x\) with retention probability
\[
              \frac{\alpha}{2\alpha(1-2\alpha)^{\deg_J x}} .
\]
This is at most 1 by the union bound. The selected set \(W\) is independent in \(J\), has marginal \(\alpha\) at every vertex, and the selection processes for distinct missing colors are independent. In particular \(W\) is properly colored in \(H\) by \(\mu_x\). A changed trial affects at most \(3\ell^5\) memberships.

We detail the simultaneous estimates needed from this selection. In this section a count “within tolerance” means within \(\xi^2 D\) of expectation, unless another tolerance is stated. For ordinary set counts on sets of size at most \(2D\), and sums with weights in \([0,2]\) on these sets, this tolerance holds simultaneously for the particular tests enumerated below. Indeed at most \(10D\ell^5\) independent trials enter any such test, each with change at most \(6\ell^5\). For the other sums below there are at most \(100 D\ell^{10}\) relevant trials with change at most \(100\ell^{10}\), giving failure probability at most \(2\exp(-\xi^4D/(10^6\ell^{30}))\). All tests have polynomial locality, justified in Section 21. We impose the following.
* Count \(W\) within tolerance in each \(N_H(x),N_G[x]\), in \(B\), in \(N_G(x)\) restricted to group vertices, in \(N_H(x)\) weighted by \(1-\tau/2\) on group members and 1 on \(S\), and on \(T_x\) weighted by \(|Z_{xy}|/D\) at \(y\in T_x\).
* For each \(B,c\), count in \(B\setminus N_G(z)\) and in its intersection with \(\{x:g_x(c)\in B\}\), where \(z\) is an exterior contact or there is no restriction by \(z\). These sets will provide rows not blocked by one heavy contact.
* With \(A_x^0=[q]\setminus\{\mu_z:z\in W\cap N_H(x)\}\), count \(\sum_{c\in A_x^0}{\bf1}_{g_x(c)\in W}\) within tolerance. Its expectation differs from \(\alpha\mathbb E|A_x^0|\) by at most 1. In fact unless \(c=\mu_x\), the image \(g_x(c)\) has missing color different from \(c\), so its membership is independent of the entire test that determines \(c\in A_x^0\). Also require \(|A_x^0|\) within tolerance. One changed membership can affect at most one color by the image and one by the set \(A_x^0\).
* Define \(k_{zy}=1-\alpha\) if \(\mu_z=\mu_y\), and \(k_{zy}=1\) otherwise. For fixed \(c\) put \(y=g_z(c)\). Use within-tolerance tests for sums of
\[
            {\bf1}_{z\notin W}(1+k_{zy}{\bf1}_{y\in W})
\]
over \(z\in N_H(x)\), also with weight \(1-\tau/2\) on group members and 1 on \(S\), and over \(z\in B\). The expectation per unweighted summand is \((1-\alpha)(1+\alpha)\) except possibly at \(z=y\), where it is \(1-\alpha\). For distinct \(z,y\) of equal missing color these vertices are adjacent in \(G\) and cannot both be selected, which explains the factor \(1-\alpha\). The number of exceptions in \(B\) is bounded by (24). For changes of trials use injectivity of \(z\mapsto g_z(c)\).

We will also impose two tests at smaller scales, specified in Section 15.2. The restrictions on \(W\) are all applied to the same experiment. We record useful consequences. The lower estimate is
\[
 |A_x^0|\ge (1-\alpha)D-\alpha u_x D-2\xi^2D,\qquad
 u_x=\begin{cases}(E/a^2)m_x&x\in S,\\ 2r&x\notin S.\end{cases} \tag{25}
\]
This counts all \(W\)-neighbors, including extra ones. In a group, all selected vertices there have distinct colors. Hence for \(x\in B\) we also have \(|A_x^0|\le(1-\alpha+3T^{-160}+3\xi^2)D+2\), by the count on \(B\).

### 15.2. Columns that must be omitted

Call a color \(c\) at \(B\) marked if some heavy exterior contact \(z\in W\) has \(\mu_z=c\). There is at most one such \(z\) by \(H\)-properness. Write \(e_B(c)=|\{x\in B:g_x(c)\notin B\}|/D\). A marked color is dangerous if
\[
                         a_B(z)+e_B(c)>1-\gamma_0.
\]
For all other marked colors there are at least \((\gamma_0-T^{-160})D\) vertices inside with an internal target for this color and no adjacency to \(z\).

Write \(b_B=|\partial_G B|/D,\ s_B=q-|B|\), and let \(u\) be the number of dangerous colors. We will reserve
\[
                            k=\max(0,u-s_B)
\]
disjoint nonedges of \(B\) outside \(W\). This allows all dangerous colors to be omitted, even if they had not been used inside. We prove that if \(k>0\), there is a matching of at least \(T^{12}k\) available nonedges.

First \(u\le (E/a)D\), and charging both summands in the definition of dangerous gives
\[
                         u(1-\gamma_0)\le b_B+u^2/D.
\]
Indeed an exterior edge is counted twice only if incident with one of the \(u\) selected heavy contacts and of one of the \(u\) dangerous colors. At most one edge per contact and color is possible. Hence \(u\le(1+3\gamma_0)b_B\le2b_B\).

For \(b_B\ge T\), we require \(u\le b_B/2\) by an additional test in the \(W\) experiment. The candidate vertices for danger are among contacts of weight at least \(1/3\), or heavy contacts with a missing color \(c\) for which \(e_B(c)\ge1/3\). There are at most \(3b_B\) of the former and at most \(3b_B\) such colors. By (24) and the heavy-set size each color accounts for at most \(2\ell^5\) heavy contacts. Thus at most \(10\ell^5 b_B\) vertices are candidates, with expected selected count below \(b_B/4\). The bounded-differences estimate gives failure probability at most \(2\exp(-b_B/(10^6\ell^{20}))\), using at most \(50\ell^{10}b_B\) trials each of change at most \(3\ell^5\).

Let \(M_B\) be any fixed maximal matching of nonedges before selecting \(W\). For \(|M_B|\ge T^{13}\) require that at least half the edges avoid \(W\), our other additional test. The expected number touched is at most \(2\alpha|M_B|\), and the same bound on failure holds with \(|M_B|\) in place of \(b_B\). For the matching size, count the complement edges at their covering endpoints as in Section 4.2:
\[
           |M_B|\ge (b_B-s_B |B|/D)/(8r).
\]
If \(k>0\) and \(b_B<T\), the numerator is at least \(k-3\gamma_0 T-1/D\). Here \(s_B>0\) implies \(|B|\le D\), and \(s_B\le0\) implies \(|B|\ge D\). If \(k>0\) and \(b_B\ge T\), the numerator is at least \(k\) by \(u\le b_B/2\). Thus it is always at least \(k/2\), proving the claim by the matching test. In particular \(k\le 3 ED\) by (6) and \(u\le2b_B\).

Fix \(W\). Independently in each group choose \(k\) available matching edges uniformly without replacement, or none when \(k=0\). The proof in Section 4.2 with inclusion probability at most \(T^{-12}\) gives a choice in which at most \(\tau D\) vertices in any closed neighborhood are reserved endpoints. The failure exponent is now at most \(T^{-12}q/2-\tau D/4\). Reserved endpoints will stay in \(U\) and be paired at the end.

### 15.3. The independent reserve \(R\)

With the previous choices fixed, independently include each vertex in \(R\) with probability \(\rho\). Write
\[
  w_{zc}=1-{\bf1}_{y\in R}+k_{zy}{\bf1}_{y\in W},
  \quad y=g_z(c),\qquad L_z^0=\sum_{c\in A_z^0} w_{zc}.
\]
The two summands in \(w_{zc}\) are the weights of the first and extra ticket. They specify actual options only when their indicated ticket exists. A given extra ticket can have different weights for different senders, always at most 1. Put
\[
 \kappa_z=\begin{cases}(1-\theta m_z)^{-1}&z\in S,\\
                           (1-T^{-16})^{-1}&z\notin S,\end{cases}
 \quad
 \sigma_z=\begin{cases}
 0& z\in W\text{ or a reserved endpoint},\\
 1-\theta m_z& z\in S\setminus W,\\
 1-\tau&\text{otherwise}.
 \end{cases}
\]
In particular \(\kappa_z\le2\). We can and do impose the following requirements.
\[
\begin{split}
 \kappa_z L_z^0&\ge (B_0-10\xi^2)D,\qquad
 L_z^0\le (B_0+10r)D\ \ (z\text{ in a group}),\\
 \sum_{z\in N_H(x)}\sigma_z\kappa_z w_{zc}
       &\le (B_0+10\xi^2)D,\qquad
 \sum_{z\in N_G[y]}\sigma_z\kappa_z\le (1-\alpha+10\xi^2)D,\\
 \sum_{z\in B\setminus W} w_{zc}&\ge (B_0-T^{-140})D .
                                                               \tag{26}
\end{split}
\]
We justify all these estimates. In each relevant sum impose the within-tolerance bound of Section 15.1 on the terms arising from \(R\). Each \(g_z\) is bijective onto \(N_G[z]\), and at fixed \(c\) the images for different \(z\) are distinct. Consequently these are sums of independent indicators with weights at most 2. In \(L_z^0\) the correction from \(k_{zy}\ne1\) is bounded by the number of \(G\)-neighbors of \(z\) with missing color \(\mu_z\), plus one, at most \(3\ell^5\) by (24). Therefore
\[
                  \left|L_z^0-(1+\alpha-\rho)\,|A_z^0|\right|\le 6\xi^2D .
\]
This gives the first line by (25). For the first sum of the second line, \(\sigma_z\kappa_z\le {\bf1}_{z\notin W}\) with a further factor at most \(1-\tau/2\) for group vertices. Use the within-tolerance bound on this weighted sum from Section 15.1, subtract \(\rho\) times the weighted non-\(W\) count within tolerance, and use (7) with \(\tau/2\) in place of \(\tau\). The weighted non-\(W\) count in Section 15.1 uses the set \(N_H(x)\) with weight \(1-\tau/2\) on group members and 1 on \(S\). Its expectation is \(1-\alpha\) times the sum of those weights. The second sum follows from the original \(G\)-neighbor count. For the last line use the corresponding group test, subtracting \(\rho |B\setminus W|\) within tolerance and allowing for the at most \(2\ell^5\) fixed points of \(g_{\cdot}(c)\) in \(B\). These computations take place before any activation labels are drawn.

Here are the additional reserve tests. For a singleton \(X=\{x\}\) write \(C_X=\{c:g_x(c)\in R\}\), and for a reserved pair \(X=\{x,y\}\) take the intersection of the two such sets. Write \(j_X=|X|\). For \(z\notin X\) in the same group as \(X\) or an \(H\)-neighbor of its singleton member require
\[
 \left|\sum_{c\in A_z^0\cap C_X} w_{zc}-\rho^{j_X} L_z^0\right|
                 \le 4\xi^2 D,\qquad
 \big||C_X|-\rho^{j_X}q\big|\le \xi^2 D .                     \tag{27}
\]
Also count \(C_X\) within \(\xi^2D\) of the expected fraction \(\rho^{j_X}\) on the colors of the selected \(W\)-vertices inside its group, and on the **distinct** colors at \(W\cap N_H(x)\) for \(X=\{x\}\). For (27) the expectations factor for every individual color, because its target at \(z\) differs from its targets at the one or two members of \(X\). Changing a reserve bit affects at most three color summands, with weights at most 2. Thus bounded differences gives all these tests at cost below \(D^{-400}\). We additionally require the following two kinds of tests with the same bound on failure.
* In the sets of Section 15.1 inside \(B\) restricted by nonadjacency or internal target or neither, after removing \(W\), count the vertices \(x\) with \(g_x(c)\in R\) within \(\xi^2 D\) of the expected fraction \(\rho\), at every color.
* For \(x\in S,\ y\in T_x,\ z\in Z_{xy}\), count colors \(c\in A_y^0\cap A_z^0\) with
\[
             g_x(c)\in R,\qquad g_y(c),g_z(c)\notin R .
\]
There are at least \(\rho D/2\) such colors. Indeed the three images are distinct at every color, the intersection has size at least \((1-4\alpha)D\) by (25), the expected fraction is \(\rho(1-\rho)^2\), and we use tolerance \(\xi^2D\). Each bit affects at most three summands.

We require one further simultaneous property, for **all** row and column subsets of each group. Let \(P\) be the zero-one matrix on \(B\times[q]\) with entry \({\bf1}_{g_x(c)\in R}\) at \((x,c)\). For all subsets \(X\subseteq B,\ Y\subseteq[q]\),
\[
             \big|e_P(X,Y)-\rho |X||Y|\big|\le \xi^2 D^2,      \tag{28}
\]
where \(e_P\) counts ones. This is one event per group. To prove it, put the centered matrix \(P-\rho{\bf1}\) in the upper-right block of a real symmetric matrix \(Z\), its transpose in the lower-left and zeros in the diagonal blocks. In the trace of \(Z^{2k}\) each nonzero walk contribution corresponds to a closed walk of \(2k\) steps in the complete row-column graph. Label each step by its target. A label occurring only once makes the expectation zero, by independence and centering. From any current vertex, a previously specified label determines at most one step by injectivity on each side. With \(k=1000\ell\), at most \(k\) new labels can occur. The start has at most \(4D\) choices, the pattern of label repetitions at most \((2k)^{2k}\), and the new-label steps at most \((2D)^k\) choices. Every product has absolute expectation at most 1. Thus
\[
   \Pr(\|Z\|>10 k\sqrt D)
          \le 4D(2k)^{2k}(2D)^k/(100k^2 D)^k < D^{-400}.
\]
Here the operator norm to the even power is bounded by the trace by the spectral theorem. On success use the two subset indicator vectors, of product of norms at most \(2D\), and \(20k\sqrt D\le\xi^2D\). This proves (28) for arbitrary subsequently chosen submatrices without a union bound over subsets. Apply the symmetric lemma to all reserve tests and fix \(R\).

## 16. Timetable and main trial rules

### 16.1. Timetable

Leave \(W\) permanently fixed. On the other vertices use the timetable of Section 4.4 with the new \(\sigma_z\). The set \(U\) consists of the still unprocessed group vertices with label \(*\), including reserved endpoints. Similarly \(S_*\) excludes \(W\). We specify the precise additional weighted estimates here. For any listed deterministic weights \(0\le t_z\le 4\) on a set \(Y\) require
\[
   \left|\sum_{z\in Y\cap X_j}t_z-h\sum_{z\in Y}\sigma_z t_z\right|
              \le \xi h(D+|Y|),
\]
and the analogous final-label bound with tolerance \(\xi(D+|Y|)\), using only \(z\notin W\) for that label. Take membership counts on the sets of Section 4.4 and the following supplementary sets or weights.
* Use \(\kappa_z w_{zc}\) on each \(N_H(x)\), \(\kappa_z\) on each \(N_G[y]\), and \(w_{zc}\) on \(B\), also restricted to \(c\in A_z^0\) in the last case.
* Use the group subsets in the reserve tests for a column \(c\) after removing \(W\) and requiring \(g_x(c)\in R\), including the restrictions by an exterior contact and by internal targets.
* For the repeat tests on \(T_x\) use the weights \(|Z_{xy}\setminus W|/D\) at \(y\in T_x\setminus W\).
* Put \(s_z=\delta+T^{-7} m_z\) on \(S\). Use weights \(\delta/s_z\) on the restrictions to \(S\) of \(N_H(x),N_G[y]\), each light scale and the heavy contacts of each group.

The proof of Section 4.4 after division by 4 and use of \(\xi/4\) gives a failure bound \(\le2\exp(-\xi^2 hD/64)\). Locality is unchanged up to constants. We will use the following consequences.
\[
\begin{split}
 |N_H(x)\cap X_j|,\ |N_G[y]\cap X_j|&\le2hD,\\
 (1-2\alpha)hD\le |B\cap X_j|&\le 2hD,\qquad
 |U\cap N_G[y]|\le 3\tau D,\\
 .9\tau D\le |U\cap B|-k&\le 2\tau D,\\
 \sum_{z\in S_*\cap Y}1/(s_zD)&\le T^{-57}(1+|Y|/D).         \tag{29}
\end{split}
\]
In the last line use the sets with the last type of weight. Indeed a sparse vertex has last-label probability at most \(f+\theta m_z\), so use \(f/\delta+T^7\theta+\xi/\delta<T^{-57}\). For the second and third lines use \(|B\cap W|=\alpha |B|\pm\xi^2D\), at most \(6ED\) reserved endpoints per group, and the bound \(\tau D\) on such endpoints in a neighborhood. At each \(x\in S\) at least \(((1-\alpha)\tau m_x-4\xi)D\) of its original neighbors lie in \(U\). At each color, at least \(.8\rho\tau D\) members of \(U\cap B\) have a reserve target. At least \(.7r\rho\tau D\) have a reserve target and are nonadjacent to any one specified exterior contact. For a marked nondangerous color at least \(.7\gamma_0\rho\tau D\) have an internal reserve target and are nonadjacent to its marking contact. These follow in sequence from the set sizes in (6) or Section 15.2, the counts in \(W,R\), and the last-label probability at least \(\tau\) on the remaining group members. These estimates are for a fixed exterior vertex or for the absence of a restriction, not a simultaneous exclusion of every contact.

### 16.2. Forest convention

At any point the arrows previously assigned form an acyclic directed graph. Members of \(W\) have no outgoing arrow. Outside \(W\) both indegree and outdegree are at most one, and membership in \(W\) permits indegree at most two. At every still unprocessed vertex \(z\), following the earlier arrows backwards gives a path to a unique vertex \(H_z\) of indegree zero outside \(W\), possibly \(z\) itself. These paths are pairwise disjoint, since they cannot visit \(W\) and no earlier vertex on them has two successors. In particular \(z\mapsto H_z\) is injective. This notation is distinct from the graph \(H\).

In one simultaneous step, an arrow into \(H_y\) can be followed through the previously fixed path to \(y\). Any newly created directed cycle must have this form between consecutive new arrows. Indeed its intervening vertices are outside \(W\), the new arrow cannot point to an already occupied non-\(W\) target, and one traces the old path up to the next new sender. For simultaneous choices on rows, contract each row to a single object for this test. Draw an arc from its chosen cell to the row containing \(y\) if it sends into \(H_y\) for some sender \(y\) in this step. Forbid a cell with an arc to its own row, and forbid each compatible choice on a directed simple cycle of two or more rows. Any closed walk contains a simple cycle, so this suffices even for rows with two members.

We record the cost calculation for independent trials. Suppose every target has total tilted probability of incoming candidates at most \(m\), counting all sends. Fix an outcome of a trial. In a cycle through that outcome of length \(i+1\), list its \(i\) predecessors in reverse order. At each step a predecessor sends to one of at most two roots in the current row. The total additional tilted mass is at most \((2m)^i\), even ignoring the final closure and allowing overcount. Only words on distinct trials are actually used. Summing over \(i\ge1\) and including the original tilt costs at most \(2\cdot 2m/(1-2m)\) times the original probability. It imposes no radius requirement for these small words. A self-arc restriction excludes at most four colors of a row, since each ordered pair of its members specifies at most one color. For a fixed column it can exclude many rows. Section 17.3 supplies a separate bound for that case.

### 16.3. Main experiment and invariants

Start with \(A_z^0\) instead of \([q]\). At target \(y\) give the first ticket if \(y\notin R\) and an extra ticket if \(y\in W\). A live option is a color still in \(A_z\) together with one surviving ticket at \(g_z(c)\), with the ticket weight specified in Section 15.3. At a row in the current batch suppress the color sending to \(H_z\), as well as the light vetoes of Section 6. Choose one remaining option independently in proportion to its weight. An option fixes its ticket, even if the same color has two options. The small pair words prohibit equal colors on adjacent \(H\)-vertices and using the very same ticket twice. Also use the cycle words of Section 16.2. Color restrictions that specify either ticket may always be expanded into their disjoint singleton options. The alphabet at a sender has size at most \(q+|N_G[z]\cap W|\le 2D\) by Section 15.1. When updating a row we delete a color on use by a main \(H\)-neighbor, and delete an individual ticket only upon a send to that ticket, in both cases with additional equalizing coins as specified below. Vetoes and cycle restrictions suppress options only for the current choice. They do not remove resources from the live-weight accounting.

Here is the weighted replacement of Section 5. The errors in all the following invariants are absolute, of size at most \(s\xi N\) at elapsed time \(s\).
* At unprocessed \(z\) the live weight is \(p v L_z^0\) within this error for \(N=D\). The same holds for the weight restricted to any \(C_X\) in (27), with \(L_z^0\) replaced by its corresponding initial restricted weight.
* In each future \(N_G[y]\cap X_j\), count membership \(c_{yz}\in A_z\) with weights \(\kappa_z\). Its reference value is \(p\) times the initial count, \(N=hD\).
* For each fixed \(c\) in each future \(N_H(x)\cap X_j\), count surviving tickets at \(g_z(c)\) with weights equal to their option weights times \(\kappa_z\), ignoring the color sets. The reference is \(v\) times the initial sum, \(N=hD\). Do the same on each exterior light scale and heavy set intersected with \(X_j\), omitting the factor \(\kappa_z\), with \(N=h(D+|Y|)\) for the corresponding whole set \(Y\).

In particular, after excluding vetoes of size at most \(\xi D\) and one self-arc color the denominator at \(z\) lies between
\[
             p v L_z^0-4\xi D\quad\text{and}\quad
             p v L_z^0+4\xi D.
\]
It is at least \((B_0 p v-20\xi)D/\kappa_z\). As a result the sum of probabilities of real attempts to delete a particular color by neighbors is at most
\[
           \frac{[v(B_0+20\xi)+\xi]h}{B_0 p v-20\xi}\le d,    \tag{30}
\]
and the sum attempting to use an individual ticket is at most
\[
           \frac{[p(1-\alpha+20\xi)+\xi]h}{B_0 p v-20\xi}
                                                        \le d_e .
\]
For the former use the weighted ticket test, (26) and the timetable. For the latter use the weighted color test, (26) and the fact that any one ticket has weight at most one. The final comparisons use \(B_0=(1-\alpha)(1+\alpha-\rho)>1/2\), \(p,v\ge f/2\), and \(500\xi/f^2<\eta\).

Equalize the deletion probabilities by separate independent coins as in Section 5.2, now to \(d\) for colors and \(d_e\) for each ticket. The proof of the joint estimate there applies to every individual option. A real outcome cannot both choose its color and use its ticket at another sender. The summed joint bias per option is at most \(10d/(p v D)<\xi h/1000\). The marginal factors are \(1-d\) and \(1-d_e\), taking \(p,v\) to their next values. For all the invariant tests, changing an outcome changes a sum by less than 40. At a fixed row a color removes at most two options and a ticket at most one, and in the other tests the relevant colors or target images are distinct. Each test has at most \(10N\) resources subject to deletion, with total attempt probability at most \(20dN\). Imposing deviation \(\xi hN/10\) by Section 13 advances all invariants, including the restricted row counts. The preceding steps give in particular
\[
 \left|\Pr(z\text{ chooses in } C_X)-\rho^{j_X}\right|
                       \le T^{-2000}                          \tag{31}
\]
for the rows of (27), in the product experiment before exclusions of bad words. Indeed the error of the live numerator compared to \(\rho^{j_X}\) times the actual denominator is at most \(20\xi D\), using (27) and both suppression rules, and the denominator is at least \(p v D/5\).

For small words, the total tilted probability of choices sending to a target is at most \(4d\) by (30). The divided charge at a trial outcome for equal colors, equal tickets and cycles together is at most
\(4d+16d/(1-8d)< b/16\). We explain the remaining tests next.

## 17. Main estimates for the second construction

### 17.1. Light contacts and vetoes

In this part “preliminary” in Sections 6–9 refers to main vertices and \(S_*\) only, **excluding** \(W\). The contribution of \(W\) has already been separated in Sections 14–15. Use scales (8). For (12) take the larger bounds
\[
       w_i=\frac{100h}{p}\left(\frac{n_{Bi}}D+\frac{5\xi}{p}\right)
                 \quad\text{or}\quad
       w_i=T^{-56}(1+n_{Bi}/D) \quad\text{on } S_* .
\]
For the main bound, the weighted ticket test gives a sum at most \(2v h(n_{Bi}+\xi(D+n_{Bi}))+\xi h(D+n_{Bi})\). Divide by the minimum denominator \(p v D/5\) and allow a factor 2 for tilt. For \(S_*\) use (29) and the list size \(s_zD\) proved below. Thus the factorial sum in (13) with the new \(K,L\) is at most \(b/16\). The sum of \(K a_i w_i\) is at most
\[
       K\,[100T(2E+20a\xi/f)+T^{-56}(2E+2a)]<T^{-93}.
\]
The remaining terms per step sum to \(2a(L+1)<T^{-38}\), and on \(i\ge I\) their sum over \(1/h+1\) steps is below \(T^{-100}\). Use \(U_{Bc},Z_{Bc},V_z\) as in Section 6.2. For all \(t\), now use the special cells \(\mathcal C_{tj}\) of that section only for \(x\) in
\[
 Q_t'=\{x\in U\cap N_G[t]: c_x\text{ is neither marked at } B_x
         \text{ nor used by }W\text{ inside } B_x\}.
\]
The weighted tests and the per-group tests (14) are exactly as there, with \(\gamma=T^3\lambda E'h/p\). Indeed summing the ticket tests with scale coefficients \(a_i\) and the heavy test with coefficient 1 gives total weighted surviving ticket mass at most \(4v h E'D\) for exterior weight at one color. This follows from \((2E+E/a)+10\xi/p<E'\). With the denominator and tilt bounds just used, the tilted single-color contact mean is at most \(40h E'/p\). Multiplying by \(2\lambda\) suffices for (14), and \(\sum\gamma\le T^4\lambda E'<1/10\). The product expansion is unchanged because one trial still chooses just one color. Its exponent \(h^2D/(200F)\) suffices. Thus both veto bounds (15) follow with the new parameters. The total preliminary light weight per column is at most \(T^{-29}\) including \(S_*\), since the prefrozen weight is below \(T^{-30}\).

Use \(J_t\) of Section 6.3 on **all** \(Q_t=U\cap N_G[t]\), excluding \(W\) as specified above. The main tilted mean is at most \(100 E'hD/p\). On \(S_*\), summing (29) over scales with coefficients \(a_i\) and the heavy set with coefficient 1 would incur an unacceptable constant for that set. Instead use the following sharper consequence of the weighted timetable, valid for each set \(Y\) in its last type of test.
\[
  \sum_{z\in S_*\cap Y}1/(s_zD)
       \le (f/\delta+T^7\theta)|Y|/D
                         +(\xi/\delta)(1+|Y|/D).
\]
Thus the tilted mean over all the distinct colors at \(t\) is below \(T^{-130}D\), using \(2E+E/a\) for the weighted sizes divided by \(D\). In each main step use the bound \((100E'h/p+\xi h)D/\ln 2\) for the increment, and on \(S_*\) use \((T^{-130}+T^{-90})D/\ln 2\). This gives \(J_t\le T^{-80}D\) by the same positive-sum test.

### 17.2. The residual color bound

The following bound plays the role of (16).
\[
 |\{x\in Q_t':c_x\text{ is unused inside }B_x
                \text{ after the main batches}\}|\le100\tau^2 D. \tag{32}
\]
For each \(\mathcal C_{tj}\) with the new \(Q_t'\), let \(Y_0\) be its initial total live weight, each cell counted with its tickets. By (26), (24) and the weighted timetable,
\[
                  Y_0\ge (B_0-3\tau)hD\,|Q_t'| .
\]
Indeed in \(B_x\setminus W\) the ticket weight for \(c_x\) is at least \((B_0-T^{-140})D\). The color is absent on \(W\) inside and absent on heavy exterior members of \(W\). The number of rows where it is forbidden from the remaining \(W\)-neighbors, including added edges, is below \(T^{-38}D\) by Section 14. Reserved endpoints lose at most \(12 ED\) weight, and the remaining group rate is \(1-\tau\).

For every earlier step require current weight \(Y\) to obey
\[
                     Y\ge p v Y_0-2s\xi hD^2 .
\]
To advance this bound, sum deletion attempts on the live options, with their weights. The mean is at most \((d+d_e+4d^2)Y\). Each trial contributes at most \(10D\), using distinct \(c_x\) for the color and injectivity at each color for the ticket. Divide by \(D\) and take tolerance \(\xi h^2 D\) with normalizer \(hD\) as in Section 7.1. Since \(Y\le 4qhD\) and \(5d^2\cdot 4qhD\le\xi h^2D^2\), this proves the update with the factor \((1-d)(1-d_e)\).

When \(X_j\) is current, the light vetoes suppress at most \(2\xi hD^2\) weight by (15). The self-arc suppression removes at most \(2\xi hD^2\) more, by the root test in Section 17.3 below. For these group rows the upper bound on the denominator is \([(B_0+10r)p v+4\xi]D\) by (26). Therefore the expected count of actual cell choices in this set is at least
\[
       \frac{p v(B_0-3\tau)hD |Q_t'|-6\xi hD^2}
                   {[(B_0+10r)p v+4\xi]D}
                 \ \ge (1-10\tau)h|Q_t'|-T^{-100}hD .
\]
As in (18), take lower tolerance \(\xi hD\) with \(N=D\), since the total probability of the relevant choices is at most \(20 q h/(p v)\le T^{1500}hD\). Internal \(H\)-properness ensures no \(x\) is counted twice. Summing and using (29) proves (32).

### 17.3. Re-entry and current roots

At every group \(B\), fixed color \(c\) and late set \(Y=B\cap X_j\) for a future batch, or \(Y=B\cap U\), maintain
\[
                  |\{z\in Y:H_z=g_z(c)\}|\le \xi hD/2          \tag{33}
\]
at the start of each main step, and for \(B\cap U\) at the end as well. Initially \(H_z=z\), and (24) gives at most \(2\ell^5\) coincidences. We bound all newly created coincidences by \(\xi h^2D/4\) per step for sets still future after that step. This implies (33) since \(2\ell^5\le\xi hD/4\). It also gives the claimed suppression bound over \(\mathcal C_{tj}\), by summing over at most \(q\) distinct colors.

If a root changes, trace backwards through the new arrows and old paths. With one new arrow a coincidence requires a current sender \(x\) with \(H_x=g_z(c)\) and its choice to send to \(H_z\). There is at most one such \(x\) per \(z\), and no such \(x\) is counted for two \(z\)'s. The expected number is at most \(2D\cdot 10/(p v D)\). This is below \(\xi h^2D/32\) at the degree threshold. The positive-sum test with \(N=hD\) and the reduced tolerance in Section 13 permits requiring at most \(\xi h^2D/8\).

For a chain with two or more new arrows consider its last two senders \(x,y\), in the forward direction. They send respectively to \(H_y,H_z\). In an outcome with no ticket conflicts or directed cycles these chains are disjoint for distinct unprocessed \(z\), by the path structure. The tilted mass per target is at most \(4d\) by (30). We use the following tests, with different bounds according to the size of the set.

For a future batch, \(|Y|\le2hD\) and the sum of tilted masses of all two-trial witnesses on distinct senders is at most \(2hD(4d)^2\). For \(Y=B\cap U\) and exactly two arrows, the first sender \(x\) is determined by \(H_x=g_z(c)\). Thus we may sum over the possible \(y\) sending to \(H_z\), at tilted mass at most \(4d\) in total, and for each the specified \(x\) sends to \(H_y\) with tilted probability at most \(20/(p v D)\). The mass bound is \(2D\cdot4d\cdot20/(p v D)\). For chains of at least three new arrows into this last set use three consecutive senders instead, at total tilted mass at most \(2D(4d)^3\). In each case use a threshold of \(\lceil\xi h^2D/16\rceil\) disjoint witnesses. Each mass bound is below \(\xi h^2D/200\), so the factorial bound gives cost at most \((48/200)^{\lceil\xi h^2D/16\rceil}\), sufficient in (4) with base \(T\). The two tests together permit at most \(\xi h^2D/8\) new coincidences of length at least two. The disjoint-witness union is a large event in the original product law. Its sufficiency is used together with the separate pair and cycle prohibitions, with no conditioning in the probability estimates.

### 17.4. Repeats pointing to the reserve

For \(x\in S\setminus W\) with \(m_x\le\epsilon/10\), (19) holds with the new constants by the same missing-pair count. Removing the vertices of \(W\) from \(T_x\) costs at most twice the sum of \(|Z_{xy}|\) over \(y\in W\cap T_x\). By the weighted \(W\) test,
\[
           \sum_{y\in T_x\setminus W}|Z_{xy}\setminus W|
                                      \ge .8\epsilon D^2 .
\]
In each batch of the second window the sum restricted to \(y\in T_x\cap X_j\) is at least \(.6\epsilon hD^2\), using \(\sigma_y\ge1-\theta\) there.

Count only first-window supplies at colors in \(C_{\{x\}}\) using an available **first** ticket both at the supplier \(z\in Z_{xy}\cap X_j\) and at \(y\). We retain the colors for which this particular option at \(y\) survives. The last reserve intersection test of Section 15.3 gives at least \(\rho D/2\) possible common first options initially at \(z,y\). In the first two windows, the total lost live weight at either vertex is at most \(30PD\), since \(p,v\ge1-3P\) and \(L_z^0,L_y^0\le 2q\). A lost first option costs weight one. Subtract the at most \(2PD\) old supplied colors at \(y\), the current supplier vetoes and self-arc restriction. At least \(\rho D/3\) first options remain. The probability that \(z\) chooses one is at least \(\rho/10\) by the upper denominator \(2q\). Each specified color has probability at most \(20/D\) in these windows. Consequently if \(n=|Z_{xy}\cap X_j|\) the expected distinct new supply is at least
\[
                        \rho n/10-\binom n2(20/D).
\]
Use lower tolerance \(\xi hD\) as in Section 7.2. The old retained colors lose at most \(10PhD+\xi hD\) per step, by the same attempt test, since the hazards for both resources are at most \(2h\). For the same-step losses use exactly the two-trial witness proof of Section 7.2 with the first ticket at \(y\). A supplying choice cannot kill this option. The pair mass bound \(10h^2D\) before tilt still holds by summing first over outcomes of each supplier. The disjoint extraction and \((6h/P)^{\lceil10PhD\rceil}\) bound thus apply.

The first-window sum of \(n\) is at least \(P(1-\theta)|Z_{xy}\setminus W|-2\xi PD\). At the turn of \(y\) in the second window, at least
\[
               \rho P |Z_{xy}\setminus W|/20-500P^2D
\]
supplies remain, using \(n\le2hD\) in the pair correction. Each can be used via its first ticket unless vetoed or suppressed at \(y\), costing at most \(\xi D+1\) options. The probability per remaining first option is at least \(1/(3D)\). Summing over \(y\) in this batch gives expected repeats at least \(\rho P\epsilon hD/200\). Require at least \(\rho P\epsilon hD/400\) by the projection estimate. Thus we save \(\rho P^2\epsilon D/400\) subtractions of colors **in** \(C_{\{x\}}\) when accounting for earlier \(H\)-neighbors.

In this same induction include the two upper count tests specified in Sections 18.1 and 18.3 below. Their index sets are determined by the timetable, and (31) uses only previously established estimates. Small words have the bounds in Sections 16.3, 17.1 and 16.2. All large tests are covered by Section 13 and the locality counts in Section 21. At every step the current roots and all earlier outcomes are fixed. In particular the directed forest convention and the root estimates hold simultaneously with (30)–(32).

## 18. The last independent choices

All remaining sends use targets in \(R\). They may enter a vertex of \(W\) already receiving one main arrow. They may not duplicate any other final send. Carry forward the acyclicity requirement of Section 16.2.

### 18.1. The last sparse vertices

At \(x\in S_*\) there are at least \(s_xD=(\delta+T^{-7}m_x)D\) options in \(C_{\{x\}}\) excluding all previously colored \(H\)-neighbors' colors, light vetoes and the self-arc color. In fact (27) gives the original fraction \(\rho\) within \(\xi^2D\), as well as that fraction of the distinct \(W\)-neighbor colors within the same tolerance. At each main step require that the number of main \(H\)-neighbors choosing in \(C_{\{x\}}\) is at most
\[
           (\rho+T^{-2000})|N_H(x)\cap X_j|+\xi hD .
\]
This is a main large test by (31) and the projection estimate with \(N=D\). These separate estimates give at least
\[
  \rho\big((1-\alpha)\tau m_x-(E/a^2)m_x-4\xi\big)D
                                      - 5T^{-2000}D
\]
choices after the subtractions, using the unprocessed group-neighbor bound in (29), the extra degree in (7), and allowing for all vetoes and the self-arc. Add the repeat savings of Section 17.4 for \(m_x\le\epsilon/10\). For the other case use \(m_x>\epsilon/10\). Both give the claimed bound since \(T^{-1/50}<\rho\) and \(\rho\epsilon P^2/400>2\delta\).

Choose uniformly from the resulting lists with \(\beta=T^{-40}\) in (3). At a given outcome the competing probability for the two kinds of pair words is at most \(6T^{-57}\), by the last line of (29) applied to \(N_H(x)\) and \(N_G[y]\). At a target the total tilted probability is at most \(6T^{-57}\). Thus the pair words and cycle words together cost less than \(\beta/16\) times the outcome probability. Enforce the last light increments and \(J_t\) estimate of Section 17.1. In addition, at the beginning of each of the three steps in this section use the family
\[
     \mathcal T\quad\text{of Section 8, together with }
     \{\{H_z:z\in B\text{ still unprocessed}\}: B\text{ a group}\}.
\]
In this step require at most \(T^{-45}D\) sends into any one test set. Its size is at most \(2D\), the tilted mean at most \(12 T^{-57}D\), so use the positive-sum bound of Section 3.2. These are simultaneous by (3). The root tests imply that in a group at most this many unprocessed vertices can have their roots changed by this step, since a new arrow must reach each affected old root.

### 18.2. Exceptional columns

Write \(n_B=|U\cap B|-k\). The colors unused inside the group by \(W\) and the main vertices number \(q-|B|+|U\cap B|=s_B+|U\cap B|\), since the group was a clique in \(H\). Retain any \(n_B\) columns avoiding the dangerous colors. This is possible by \(k\ge u-s_B\). At most \(s_B+k\le 4ED\) colors are discarded.

Call a retained column exceptional if it is marked, or if more than \(T^{-1}n_B\) rows see its color from main or \(S_*\) vertices across the boundary. Their number in a group is at most
\[
                   (E/a)D + 2TE D/\tau \le T^{-109}D .        \tag{34}
\]
Assign exceptional columns to **singleton** rows only. Require a marked column to send internally. At any target, marked candidates then number at most \(T^{-109}D\). Indeed their rows must belong to the target's group, and for each color only one vertex can send there. All other exceptional candidates at a target number at most \(2T\cdot T^{-80}D/\tau\) by the \(J_t\) bound. In particular the combined number is at most \(T^{-72}D\).

Use rows sending into \(R\), with no outside colored neighbor of the prescribed color. Also exclude occupied final targets, self-arcs, and rows with more than \(T^{-70}D\) edges out of their group. There are at least \(T^{-25}D\) choices per exceptional column. For a marked column use the internal nonneighbor count in (29). For any other column there is at most one heavy exterior contact of that color among \(W\), main and \(S_*\) together by properness in \(H\), so use the nonneighbor count there without the internal restriction. Light exterior contacts exclude fewer than \(2T^{-29}D\) vertices by Sections 14 and 17.1. There are at most \(6ED\) reserved endpoints, \(T^{-45}D\) occupied-target exclusions by the test sets, and \(T^{70}ED\) high-boundary rows. By (33) and the most recent root test, at most \(\xi hD/2+T^{-45}D\) rows close a path at this color. These losses leave the required number from \(.7r\rho\tau D\).

Choose independently from these lists using \(\beta=T^{-35}\). At a specified choice the sum of competing probabilities for row conflicts, send conflicts and adjacency conflicts between distinct assignments is at most
\[
                  T^{25}(T^{-109}+T^{-72}+T^{-70}).
\]
The total tilted probability at a target is at most \(2T^{-47}\). Thus the two-trial and cycle costs together divided by the original probability are below \(\beta/16\). Require at most \(T^{-40}D\) sends per enlarged test set by the positive-sum bound. To limit exterior effects of the same color on a group use the dyadic row test from Section 9.1 with \(a'_i=2r2^{-i}\) and \(w'_i=2T^{25}l_i/D\). The factorial sum \(2\sum(4/a_i')(3/K)^{L+i}\) is below \(b/16\). As \(\sum_i a_i'l_i\le2ED\), the exterior normalized count at any group and color is at most
\[
                      4r(L+1)+4KT^{25}E<T^{-16}.              \tag{35}
\]
These choices can therefore be fixed. For clarity, in this step the trial is indexed by a column and the random outcome specifies its singleton row. In the cycle-word bound one lists predecessor **outcomes** in reverse, summing over all possible preceding column trials. In a successful choice the rows are distinct. Hence a directed cycle uses distinct trials, and the same proof as for row trials applies.

### 18.3. Double rows

Before assigning the pairs we give the general row count. For every singleton of \(U\cap B\) and every reserved pair \(X\) of \(B\), writing \(X\) also for the singleton set, impose in each main batch of Section 16 the additional upper test
\[
          \#\{z\in B\cap X_j:z\text{ chooses in } C_X\}
                \le (\rho^{j_X}+T^{-2000})|B\cap X_j|+\xi hD .
\]
Here \(z\notin X\) because \(X\) is in \(U\). This is another direct use of (31) and the projection bound with \(N=D\). Together with (27), the count of colors of \(W\) inside \(B\), and the at most \(4ED\) discarded columns, it leaves at least
\[
               \rho^{j_X} n_B-5T^{-2000}D-4ED                 \tag{36}
\]
columns of the required reserve type before exceptional assignments.

For a double row take a remaining ordinary column for which both targets are in \(R\cap B\). Avoid already occupied final targets, outside colored neighbors, and self-arcs to either member of this row. The targets in one row are distinct by the involution property. At most \(2rD\) colors fail the internal-target requirement. The outside adjacency cost is at most \(2rD\), and the occupied-target cost at most \(2(T^{-45}+T^{-40})D\), by the neighborhood tests. At most four colors create self-arcs. By (34) and (36), lists have size at least \(T^{-7}D\).

Choose one uniformly for each pair with \(\beta=T^{-8}\). There are at most \(3ED\) pairs per group. At a target only pairs inside its group can send to it, giving tilted probability at most \(12 T^7 E\), counting both endpoints. Competing probabilities for column conflicts, coincident targets and boundary conflicts at any fixed outcome sum to at most
\(T^7(3E+12E+2r)\). With the cycle words their divided charge is below \(\beta/16\). Impose at most \(T^{-40}D\) sends per enlarged test set, using the positive-sum bound after dividing the count by two. Impose (35) also for these pair assignments. In the dyadic test a fixed outcome is now a row choosing a specified color. At a group and color take all possible outside pair rows, with mass at most \(2T^7 l_i/D\) at each scale. Their total weight is again at most \(ED\), and each outcome belongs to at most \(4/a_i'\) groups at its scale. Thus the same small-word and weight bounds hold. Fix these choices using (3). All remaining rows are singletons.

## 19. A switching lemma for the restricted permutations

The restriction to \(R\) makes a direct application of (5) with forbidden cells too expensive. We prove a replacement, including an estimate for words of unrestricted length.

Consider disjoint squares of orders \(\tau D/3\le m\le2\tau D\). A zero-one allowed-cell matrix in each square has minimum row and column degree at least \(\rho m/3\). Suppose every submatrix on at least \(\ell^{-20}m\) rows and at least \(\ell^{-20}m\) columns has density at least \(\rho/2\). A word is a set of allowed cells compatible as a partial matching in each square. Suppose a family of nonempty forbidden words satisfies at each cell \(e\)
\[
 \sum_{A\ni e}\ \prod_{g\in A\setminus\{e\}}
             \frac{2J}{m(g)}\le \ell^{-2800},
               \qquad J=\ell^{100},                            \tag{37}
\]
where \(m(g)\) is its square's order. Then perfect matchings of the squares exist simultaneously avoiding all the words.

**Proof.** Each square has a perfect matching. A set of at most \(\rho m/3\) rows has at least that many neighbors if nonempty, and a set of more than \(m-\rho m/3\) rows meets every column. In between, failure of Hall's condition would give an empty submatrix with both sizes at least \(\rho m/3\), impossible. Hall's condition suffices by the ordinary alternating-path proof: from an unmatched row of a maximum matching, reach columns via unused edges and rows via matching edges. An unmatched reached column would augment, otherwise the reached rows outnumber their full set of neighboring columns.

Use the product of uniform laws on these perfect matchings. Here is a counting observation for one square. To remove an assigned cell \(e=(x,c)\) from a matching \(\pi\), choose two other rows \(a,b\) and replace
\[
  (x,c),(a,\pi(a)),(b,\pi(b))
       \quad\text{by}\quad
  (x,\pi(a)),(a,\pi(b)),(b,c).
\]
Keep all three new cells allowed. For any output there are at most \(m\) reverse switches with the old \(e\) specified. The row \(b\) is the new holder of \(c\), and choosing \(a\) determines the rest.

If a pattern fixes \(k<\rho m/20\) rows in this square including \(x\), then for every matching realizing it, while preserving the other prescribed cells, the number of such switches is at least \(m^2/\ell^{40}\). Indeed among the \(m-k\) free rows, at least \(\rho m/4\) have a column allowed at \(x\) and at least that many admit \(c\). Apply the submatrix density to rows of the first set and matched columns of the second, and subtract at most \(m\) diagonal pairs \(a=b\).

For larger patterns the following unconditional estimate will be useful:
\[
      \Pr(\text{a prescribed } k\text{-cell pattern in one square})
                                  \le (\ell^{50}/m)^k.         \tag{38}
\]
First drop, with no probability saving, just enough prescribed cells to leave at least \(\lceil m/\ell^2\rceil\) free rows. As long as \(k'\ge\rho m/20\) cells are still prescribed, choose among them an \(e=(x,c)\) with at least \(\rho m/(4\ell^2)\) allowed positions in the free columns of \(x\) and at least that many in the free rows of \(c\). Fewer than \(\ell^{-20}m\) rows or columns, respectively, fail the indicated condition, by submatrix density. Thus some prescribed cell qualifies. The same switching count is at least
\[
          (\rho/2)(\rho m/(4\ell^2))^2-m\ge m^2/\ell^{40}.
\]
Each removal therefore costs at most a factor \(\ell^{40}/m\) in the upper bound for the more specified pattern in terms of the less specified one. Continue with the small-pattern observation when appropriate. If there were initial dropped cells their number is at most \(2m/\ell^2\) and \(k>m/2\). Their loss relative to \((\ell^{40}/m)^k\) is at most \(m^{2m/\ell^2}\le\exp(2m/\ell)\le\ell^{10k}\), giving (38).

Set \(w=\ell^{-1000}\). For every subfamily \(F_1\) of forbidden words write \(Q(F_1)\) for its avoidance probability. Resources here are rows and columns. We prove positivity, a ratio at most \(e^w\) for deleting all words using one resource, and the following bound for every compatible pattern \(P_1\):
\[
 \Pr(P_1\mid\text{avoid } F_1)
       \le e^{w l(P_1,F_1)}
             \prod_{g\in P_1}\frac{J}{m(g)},                  \tag{39}
\]
where \(l\) is the number of resources of \(P_1\) touched by at least one word of \(F_1\). Induct on \(|F_1|\). The empty family follows from (38) and independence. For a nonempty family the ratio and positivity follow first. From the family omitting the words through one resource, the relative loss upon reinstating them is at most the sum of their bounds (39) in the smaller family. This sum is at most \(2J\ell^{-2800}<1-e^{-w}\), by (37), summing over at most \(m\) cells at the resource and using \(e^{2w}\le2\). This proves the ratio for every resource, including those with no words. To obtain (39) when there is overlap, delete the overlapping words resource by resource and apply induction in the smaller family. This uses exactly the allowed factor \(e^{w l(P_1,F_1)}\).

It remains to prove (39) when all resources are disjoint between \(P_1,F_1\). Use a secondary induction on \(|P_1|\), with the empty pattern trivial. If in some square \(k\ge\rho m/20\) of its cells are prescribed, delete all words touching this square, at ratio cost at most \(e^{wm}\) by its rows. The square is now independent, so (38) and the induction bound on the other cells suffice, since
\(e^{wm}\ell^{50k}\le J^k\). If no words were deleted it is the secondary induction that applies.

Otherwise pick \(e=(x,c)\in P_1\). Write \(P_0=P_1\setminus\{e\}\). Count switches as above from matchings realizing \(P_1\) and avoiding \(F_1\). We count with their product-law masses divided by \(Q(F_1)\), constant per state. Outputs still avoiding \(F_1\) contribute at most \(m\prod_{g\in P_0} J/m(g)\), by the reverse count and secondary induction. In any other output every newly present word must contain the **middle cell** \(z=(a,\pi(b))\), since the first and last new cells use \(x\) or \(c\). For each fixed tuple of rows \(a,b\) and old columns \(\pi(a),\pi(b)\), choose a witnessing word \(A\ni z\), overcounting if necessary. Delete all words of \(F_1\) through \(z\) (only those containing that cell), at ratio cost at most \(e^w\) by comparison to deleting all words using its row. The output avoids the remaining, strictly smaller family. It must realize \(P_0\), the three specified new cells and \(A\setminus\{z\}\). In a compatible output all these cells are distinct. The cells of \(P_0\) still use **no** resources of this smaller family. Thus (39) in the smaller family, and (37), bound the total bad-output contribution by
\[
        m^4 e^w(2J/m)^3\ell^{-2800}
                                  \prod_{g\in P_0} J/m(g).
\]
The factor \(m^4\) counts the tuples. With a tuple fixed an output determines its input. Dividing the two contributions together by the forward count \(m^2/\ell^{40}\) proves (39), since \(\ell^{40}(1+2(2J)^3\ell^{-2800})<J\). This completes both inductions and proves the lemma.

## 20. Final assignment and proof of Theorem II

The remaining ordinary squares have order \(m_B\) between \(\tau D/3\) and \(2\tau D\), by (29), (34) and the bound on pairs. Allow only cells with target in \(R\), no exterior color conflict with earlier vertices, no earlier final send to that target, and no self-arc to the current root of the row.

Before the last three prohibitions, (36) gives row degree at least \(\rho m_B/2\) after deleting the exceptional and pair columns. The reserve column bound in (29) is \(.8\rho\tau D\) before deletion of rows. In fact the same timetable gives
\[
 |U\cap B|\le (\tau+f)|B\setminus W|+6ED+3\xi D
                 \le 1.01\tau D.
\]
Thus after deleting exceptional rows and paired vertices the column degree is at least \(\rho m_B/2\). In each row the further prohibitions cost at most
\((r+T^{-45}+2T^{-40})D+1\), by the outside degree and the neighborhood test sets. For a column, the cost is at most
\[
  T^{-1}n_B+T^{-38}D+2T^{-16}D
       +2(T^{-45}+2T^{-40})D+\xi hD/2 .
\]
Indeed it is unmarked and ordinary, (35) is used twice, and the occupied-target and changed-root tests are both counted. The initial coincidences of roots were bounded in (33). Each bound is at most \(10 T^{-1}m_B\), so the minimum degree is at least \(\rho m_B/3\). For subsets of at least \(\ell^{-20}m_B\) rows and columns, (28) applies before the further prohibitions. Their density loss is at most \(10T^{-1}\ell^{20}\), and the discrepancy in (28) costs at most \(9\xi^2\ell^{40}/\tau^2\) in density. The remaining density is at least \(\rho/2\).

Prohibit compatible pairs of cells with the same target or equal colors at adjacent vertices in different groups. Prohibit also the cycle words of Section 16.2. These are all the needed restrictions. By (32) at most \(100\tau^2 D\) candidates send to a fixed target in the ordinary squares. The columns are unmarked and were unused in their groups, and the senders belong to \(U\), as required in (32). Thus a cell has at most \(rD+100\tau^2D\) pair conflicts. With weights \(2J/m_B\) the bound (37) follows from
\[
      \frac{6J}{\tau}(r+100\tau^2)
       +\sum_{j\ge1}(600J\tau)^j < \ell^{-2800}.
\]
For the series follow predecessors backwards as before, now with just one sender per row. The estimate applies also to cycles with many cells in one group. Section 19 supplies the required permutations.

Every vertex is now properly colored. The vertices in \(W\) chose missing colors. All other vertices send along actual edges. A loop at a vertex with no previous incoming arrow is excluded by the self-arc test. At one with an earlier incoming arrow it would duplicate an occupied target of capacity one. The ticket bounds and the cycle test of Section 16.2 give an acyclic subgraph of maximum degree two on the edges requiring repair. Alternating the two fresh colors on its paths proves Theorem II.

## 21. Locality check for Part II

The initial binary exchanges use one trial per path, and for dependence only the two endpoints count. The current paths are fixed before each step. The subsequent \(W\)-tests use vertices within distance at most 10 of their anchors and marks or thinning coins within 6 more. All count sets in (24) are fixed before the exchanges. For the reserve tests the edge coloring and \(W\) are fixed. Set \(X\) in (27) is either a vertex or one of the selected pairs in a group. The trials for (28) are the reserve bits of targets within distance 3 of its seed. A test indexed by a contact uses a vertex within distance 3. No subsets from (28) are separate events. The smaller-scale failure bounds \(\exp(-\ell^3/10)\), \(2\exp(-T/(10^6\ell^{20}))\) and all the displayed bounded-differences bounds are below \(D^{-400}\), since \(\ln D\le\ell\). Each preselection uses its own symmetric lemma.

For the main steps and the independent final choices, augment \(G\) for counting distances by the fixed links \(\{z,H_z\}\) in that step, ignoring loops. The maximum degree is at most \(D+2\) by injectivity. This augmentation is fixed before sampling. The new row tests involve a vertex in the same group or an \(H\)-neighbor, and deletions at distance at most six from it. Each of the short witnesses of Section 17.3 adds at most three links and three ordinary edges to a set in \(B\). The root test sets in Section 18 add one link to the earlier radii. All large scopes use radius at most 18 in this metric. At most \(D^{15}\) large tests are anchored at one vertex. In addition to Section 10, one can count a pair inside a group by at most \(4D^2\) choices, an exterior contact by at most \(2D^2\), and a color, future batch, scale and individual neighboring sender by at most \(2D\) choices each, with fewer than \(10^5\) types and signs. The triple \(x,y,z\) in Section 15.3 has at most \(D^2\) choices for \(y,z\) at \(x\). Scopes have fewer than \(D^{40}\) trials, each trial is in fewer than \(D^{80}\) such scopes, and symmetric dependency neighborhoods have size below \(D^{80}\) by radius 36. For example a radius-\(l\) ball here has size at most \(2(2D)^l\). Long cycle words are small events accounted for by their full predecessor sums. They do not appear in these counts. There is no invocation of a spatial dependency assumption on a long Kempe component, on an entire path of earlier sends, or on a conditioned uniform perfect matching.

## 22. Adversarial audit of the stronger construction

* **Paired or very long alternating components.** Two endpoints on a path may receive identical missing colors in either orientation, or may exchange distinct missing colors. The bit estimate uses a mean of one half per endpoint and a squared-change bound for a single joint coin. In a prefix step the previous bits agree within every color pair. No assertion about a product law after all steps is used. Even an arbitrarily long path, or a path visiting other paths' interior vertices, changes missing colors only at its endpoints.
* **A sink can be adjacent to another potential sink.** Independent sampling without the conflict test could leave a monochromatic edge. The thinning uses all \(H\)-edges of equal missing color. At a real edge of equal missing colors the selections of its ends are mutually exclusive. Omitting \(k_{zy}=1-\alpha\) there would give the wrong upper bound on a color's incoming pressure. Loops have their own smaller expectation and are counted using (24).
* **Independence of the reserve.** Different colors in one row do not share an image. Different rows at the same color do not share an image either. The three-target computation explicitly excludes the supplying or later vertex being the center. For (27) the row \(z\) is distinct from every member of \(X\). These identities give the claimed single-color expectations, even though different matrix entries can be identical random variables. The trace argument handles that dependence and controls all adaptively remaining submatrices.
* **Near-cliques and parity.** A marked color can be blocked on almost all rows by one exterior sink. It can also have most of its possible sends leave the group. These are simultaneous obstructions. Section 15.2 charges their sum, deducts double counts and uses the integer surplus of columns or reserved nonedges. Restricting the remaining marked assignments to internal targets prevents a concentration of sends across unrelated groups. A group just one vertex over the palette size still needs a genuine nonedge. The small-boundary case of the matching argument does not divide by an unknown or vanishing surplus. No assumption on parity, overlap of neighborhoods or a minimum order relative to \(D\) is made.
* **Extra tickets, first tickets and final sends.** A single sender never takes both options at a color. For a live color-ticket pair the two deletions can have the same trial in their scopes. Section 5.2 controls this bias also for the weighted version. The reserve is withheld even at main vertices that will never receive a final send. Outside \(W\) this ensures indegree at most one. Inside \(W\) a member of the reserve can receive one main send and one final send. It has no outgoing arrow. A point outside \(W\) that has already received an arrow cannot be entered again through a loop.
* **Cycles across several stages.** A directed cycle can close through a long previously fixed path. Checking only short cycles in \(G\) would not suffice. The relevant predecessor is the current root \(H_y\). Contracting a double row can introduce spurious cycles, which only strengthens the prohibition. Under collision avoidance, the independently sampled columns in Section 18.2 correspond to distinct selected rows, so no cycle-word computation needs to prescribe two outcomes of one column. The predecessor sums include cycles of all lengths. Section 17.3 bounds simultaneous root re-entry separately on future batches and on the whole residual group.
* **Switching dependence.** A uniform allowed perfect matching does not have the same disjoint-event property as an unrestricted permutation. For example take the union of the identity and the cyclic shift by one on three rows and columns indexed by residues modulo three. There are exactly two perfect matchings since the union is a six-cycle. Cells \((0,0)\) and \((1,2)\) have disjoint resources. Conditioning on avoidance of the latter raises the probability of the former from \(1/2\) to 1. This small matrix illustrates the issue with a direct forcing argument, independently of the size and density hypotheses of Section 19. The switched middle cell can complete a forbidden word. In (39) all words present in a bad output must contain that very cell. The probability bound for the old untouched pattern \(P_0\) carries no overlap penalty. Paying a separate penalty for every cell of \(P_0\) on each removal would not justify the induction. Arbitrarily long cycles can occupy almost an entire square, which is why (38) and the large-pattern case are needed.
* **Why the initial edge coloring matters.** The stronger path assertion with vertex colors from \([q]\) is false for an arbitrary fixed edge coloring, even at unbounded degree. Take the complete graph on the additive group \(V=\mathbb F_2^j\), \(j\ge2\), using \(V\) as the palette. Give edge \(xy\) color \(x+y\). At each vertex these are the distinct nonzero group elements. A proper vertex coloring is a permutation of \(V\), so every nonzero color causes exactly one edge to be removed, and the removed edges are distinct. A union of paths on \(|V|\) vertices with \(|V|-1\) edges must be a single spanning path. Along any spanning path the sum of its edge colors is the sum of its distinct endpoints, hence nonzero. Yet the sum of all nonzero elements is zero since each coordinate is 1 exactly \(2^{j-1}\) times. Thus the requirement to obtain paths alone can force a change to the original edge coloring. Even cycles are not excluded by this counterexample to the path assertion.
* **Exact limitations.** With the parameters of Part II, the per-batch upper bound \(2hD\) in (29) is again incompatible with a nonempty main schedule if \(2hD<1\). There is also a separate obstruction to saving one further fresh color in this construction. Every non-sink has one outgoing edge, and (by the sink count on closed neighborhoods and regularity) \(|W|\le(\alpha+\xi^2)n\), where \(n=|V|\). To see this sum \(|N_G[x]\cap W|\) over all \(x\) and divide by \(q\). Thus more than \(n/2\) distinct edges require repair. A matching has at most \(n/2\) edges. Recoloring all of them with a single fresh color cannot work. Even the freedom to choose the vertex coloring from scratch does not suffice for this repair with every fixed edge coloring. In \(K_{2m}\) with \(m\ge3\), take a proper \((2m-1)\)-edge coloring. For example label vertices by \(\infty\) and the residues modulo \(2m-1\), coloring \(\infty x\) by \(x\) and \(xy\) by \((x+y)/2\) in this odd cyclic group. Each vertex sees every color. With two more colors for vertices and only one of them for edge repairs, at least \(2m-2>m\) vertices use old colors, all causing distinct conflicts. This obstruction is specific to the fixed base and the single fresh matching. It is not a counterexample to the conjecture.

## 23. Verification and review priorities

The command in Section 12 runs the entire suite. Part II uses sparse Laurent polynomials in \(\ell\). Each positivity check divides through by the largest power, discards positive terms of smaller degree, and uses \(\ell\ge10^{12}\) on the negative lower terms. Thus the arithmetic is uniform on the full unbounded degree range. The verifier also enumerates the independent thinning on small examples, checks the reserve-mask moment identity, and tests three-row switches on every allowed matrix of orders 3 and 4 admitting a perfect matching. The graph experiments for Part II change the edge coloring by entire alternating paths, use direct search to obtain a finite path certificate, replay the main and reserve tickets in batches, and independently check the total coloring before and after restriction to the original graph. They exercise the combinatorial invariants at practical sizes. They are separate from the existence proof.

For independent review, first check (25)–(31) with the two different survival fractions, in particular the compensating rates on sparse contacts and the use of distinct \(W\)-colors inside each group. Next check (32)–(36) with the path-root suppressions and the extra marked columns. Finally check the two nested inductions proving (39). Those are the main dependencies added to the argument of Part I. A formalization would also need finite product spaces with conditional probabilities, polynomial cost bounds and the real symmetric trace estimate. No Lean certificate or external audit is claimed here.
