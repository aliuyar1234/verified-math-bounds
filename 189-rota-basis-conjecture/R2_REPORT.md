# Rota’s basis conjecture in rank five

**Track 189 · Phase 2 · 12 December 2026**

**SOLVED (General Rank 5)** · Computer-assisted proof

Five rows of five elements, each row a basis, can always be rearranged so that all five columns are bases. This includes repeated bases, parallel elements in different rows, triangles and nonrepresentable matroids. The proof is local and exact. It has not undergone external peer review.

## Statement and outline

Let $A_0,\ldots,A_4$ be bases of a rank-five matroid $M$. Call the input rows colors. A column is **rainbow** if it uses one occurrence from each row $A_i$. Indexing occurrences separately allows the same element to appear in more than one row. Give a set of occurrences the rank of the set of underlying elements. This is a matroid by the rank axioms and different copies of the same element are parallel. For the square problem we may restrict to the 25 labels. In particular there are no loops among them.

**Theorem.** The 25 occurrences can be partitioned into five rainbow bases.

The main idea is to look at the single dependence in an almost complete answer. A small problem involving just three columns can be impossible by itself. The other two columns restrict *which* impossible problems can occur. We exploit this twice, first to select the columns, then to exclude an obstruction after a rearrangement.

1. If three rows contain bases of a common flat of rank one through four, separate the parts inside and outside that flat. Schedules in lower rank and a lemma for placing the two remaining rows solve this case.
2. Otherwise choose two rainbow bases. Split the remaining entries into three columns of rank at least four. By rearranging three columns at a time obtain four bases and one last column of rank at least four.
3. If this last column is deficient, it has a unique circuit of size two through five. Use the flat counts from the first step to choose two of the other columns. On those fifteen entries either we finish, we increase the size of the circuit, or we expose a configuration that forces such an improvement in the very next move. This process terminates.
4. The largest formulas concern just fifteen labelled entries. There is no SAT search over all rank-five matroids on 25 elements. The main proof requires no field representation.

The [standalone verifier](verify_r2.py) checks the finite lemmas and includes an implementation of the construction. All its certificates and the optional C++17 checker are in [proofs_r2](proofs_r2). The proof of the main theorem ends at “Normalization and conclusion”. The later sections on stronger placement requirements are independent of the last-column repair. They include an exact criterion for placing three rows before learning the last two, a result over every field, and a sharp bound on the number of projective points that suffice to preserve a placement under arbitrary matroid extensions.

### Matroid facts and conventions

Write $U+V$ for union, $U-x$ for deletion of an element, and $\operatorname{cl}U$ for the set of elements whose addition does not raise $r(U)$. A flat is its own closure. A point, a line and a plane mean flats of ranks one, two and three. A hyperplane has rank one less than the matroid. We use integer rank, the bound $0\le r(U)\le |U|$, monotonicity and submodularity. These give diminishing marginal ranks, each zero or one. A set is independent if its rank equals its cardinality. A maximal independent subset of $U$ spans $U$, since otherwise an element can be added, and has size $r(U)$. This also gives augmentation of an independent set by an element of any larger independent set. A circuit is a minimal dependent set.

In a set of size $m+1$ and rank $m$ the circuit is unique. Two distinct circuits $C,D$ have independent intersection. Submodularity would give $r(C+D)\le |C+D|-2$, and the deficit cannot decrease on adding elements. In such a set deleting a member of its circuit and only such a member leaves a basis of the set. This proves the fundamental circuit facts used below. Contraction by $S$ has rank $r_{M/S}(X)=r(S+X)-r(S)$. The same formula can be used on labels of $S$ if assigned rank zero there. We call $q$ a quotient rank of $r$ when its one-element marginal ranks are at most the corresponding marginal ranks of $r$. In particular contractions restricted to the same test labels are quotients. All arguments with intersections below concern actual flats, and use only submodular **upper** bounds on their intersection ranks.

**Matroid partition.** If $r_j$ are matroid ranks on one finite set $V$ and $\sum_j r_j(X)\ge |X|$ for every $X\subseteq V$, we can partition $V$ into sets independent in their respective matroids. Induct on $|V|$, starting with the empty set. If a proper nonempty $S$ has equality, partition $S$ by induction. All the parts then span $S$ in their respective matroids. The contractions by $S$ satisfy the inequality on the complement by subtracting equality on $S$ from the inequality on $S+X$. Partition the complement by induction and combine the parts. Otherwise take $x\in V$. Some matroid has $x$ as a nonloop by the singleton inequality. Contract $x$ there and delete it from the other matroids. Each nonempty subset of $V-x$ had at least one unit of slack and loses at most one. Apply induction and put $x$ in its designated part. This proves the principle. Taking one matroid of rank at most one per available slot, with disallowed items loops, gives Hall’s criterion. A matching covering all items exists if every set of items has at least as many available slots in its combined neighborhood.

**Pivot labelling.** For any two bases $A,B$ of the same matroid we can label them so $A-a_i+b_i$ is a basis for every $i$. Join $b$ to all $a$ replaceable by it. The neighbors of $b$ span $b$ by the fundamental circuit in $A+b$. Hence the neighbors of $B'\subseteq B$ span $B'$, and there are at least $|B'|$ of them. Hall's theorem proves the claim. This needs neither reverse exchange nor simultaneous exchange.

### How to read the finite arguments

For each impossibility proof we write down clauses that must hold in a counterexample. Only the implication from an actual counterexample to a satisfying assignment is needed. All disjunction and conjunction gates introduced with the Boolean gate constructors in the verifier impose exact equivalence. Unless specified otherwise, a counter for at least $j$ truths starts true at zero and false above zero. With the next input $z$, the new bit for $j$ is the old bit for $j$ OR the conjunction of $z$ with the old bit for $j-1$. Updates run in descending order. The unit propagation proofs and the limitations of this method are explained under Reproduction.

The rank tables used in the small lower-rank lemmas are built as follows. A literal $R(S,k)$ means $r(S)\ge k$. Every marked independent group gives the lower bound equal to its intersection size with $S$. The upper bound is the minimum of the ambient rank and $|S|$. Use constants at these bounds. Impose nested thresholds, monotonicity and growth by at most one. For $|S|>k$ and $R(S,k)$, some single deletion retains rank at least $k$, by taking an independent $k$-subset. For $x,y\in S$ the square clauses are
$$
 R(S,k)\land R(S-x-y,k-1)
   \Longrightarrow R(S-x,k)\lor R(S-y,k).
$$
They follow by submodularity, since the two ranks on the left sum to at least $2k-1$ and two false conclusions give sum at most $2k-2$. Some redundant inequalities may be left out. A truncation at rank four uses $\min(4,r)$, which is a rank function by diminishing returns.

Throughout the report, file stems for the finite certificates refer to the compressed .z files in the Phase 2 proof directory. Each bit mask uses $2^i$ for label $i$, starting at zero. In the small rank-table formulas the independent input rows are consecutive equal-sized groups of labels, starting with the first row. An occurrence attached to a whole row of the square and an occurrence in a column are the same label, never two uses of one label.

## A lemma for two remaining rows

This is a new, smaller verification of the completion lemma in Phase 1. Its proof here is self-contained. In particular the verifier does not call the earlier verifier or use its certificates.

Let $D,E$ be disjoint labelled bases of a rank-five matroid on $U=D+E$. Let $q_i$, $0\le i<5$, be rank-two quotient ranks on $U$ spanned by each of $D,E$. If
$$
                      \sum_i q_i(X)\ge 2r(X)\quad(X\subseteq U), \tag{C}
$$
then the elements of the two rows can be assigned bijectively to the five slots with $q_i(\{d_i,e_i\})=2$ in each. For five independent triples $F_i$ of a placed prefix we take $q_i(X)=r(F_i+X)-3$. Equation (C) then reads $\sum_i r_{M/X}(F_i)\ge3(5-r(X))$.

### Normalizing the two rows

For $D$ alone duplicate each member in all five quotients, regarding its two copies as parallel or both loops. A set with support $S\subseteq D$ has size at most $2|S|\le\sum_i q_i(S)$. Partition the ten copies by the principle above. Each slot receives exactly two independent entries. Each original entry joins two different slots, so the five edges on the five slots form a loopless 2-regular multigraph. This graph has cycle type $5$ or $3+2$, allowing a double edge. Orient the cycles. Label each edge by its end slot. Each slot $i$ receives a pair of labels $i,p(i)$ with $p$ a derangement. Do the same independently for $E$ with permutation $q$.

The labellings of elements within the two rows are independent, the slot labelling is simultaneous, and the two rows may be interchanged. The invariant is an unordered pair of undirected edge multisets up to a common vertex permutation. This is complete because any graph isomorphism lifts to a bijection of edge labels, including the individual parallel edges of a double edge. The verifier checks the 44 derangements give the two single types, pairs each normalized first type with all derangements, and minimizes over the 120 slot permutations and both orders. It finds nine representatives. It separately verifies that their images cover all pairs from the $44^2$ choices.

We make two further choices. Neither assumes any special symmetry of the matroid.

1. Among all valid doubled assignments choose two minimizing the size of the **multiset intersection** of the edge multisets. A double edge in both counts twice. This number is invariant under the normalization above. In either row, take two or three distinct slots in cyclic order. Send one of the two labels in each to the next slot, leaving its other label in place. Skip transfers where an incoming label was already present at the destination. Each transfer considered retains two copies of every label in different slots. If the intersection count would decrease, the new same-row pair in at least one affected slot must be dependent. Otherwise we would have better doubled assignments. These are clauses on just two or three pairs. We use only these consequences of minimality.
2. With the representative fixed, form a bit string of length 20. In slot order, then increasing first-row label and increasing second-row label, record independence in $q_i$ for the four mixed pairs of the designated elements. Choose the smallest possible string in lexicographic order, with false before true. For each of the 120 slot permutations and both row orders, map an element label to any target label with exactly the transformed pair of incident slots. Enumerate bijections within equal incidence classes. The verifier checks every such bijection and its action on the designated pairs. Relabelling by its inverse realizes the string in the indicated image order and preserves choice 1. Thus the original string must be no larger than every such image. The fact that the quotient tables themselves can change under this relabelling is harmless. We are choosing a labelling without assuming any automorphism of the underlying matroid.

The same Boolean comparison is used elsewhere. Start with an equal-prefix flag true. On comparing $x,y$ with the flag true, forbid $x=1,y=0$. Replace the flag by its conjunction with $x\lor\neg y$. Given the preceding clause this is exactly equality so far. Identical literals can be skipped.

### The finite proof

Assume no completion exists. The following clauses are all necessary under the above choices.

* For each slot use one bit per label for being a nonloop and one per pair for independence. The designated same-row pairs and their members are true. An independent pair consists of nonloops, and any third nonloop pairs independently with some member of an independent pair by augmentation.
* For every set $S$ of size through five, compute the two rank thresholds $q_i(S)\ge1,2$ by disjoining the member bits and the pair bits respectively. Use $I(S)$ true for pure subsets of a row. If $S=T+x$, truth of $I(T)$ and a rise of either threshold in any quotient force $I(S)$. The bits can be taken to be actual independence because a rise in a quotient forces a rise of $r$. On every mixed $S$, require $I(S)\Rightarrow\sum_i q_i(S)\ge2|S|$. After removing constants, if $k>0$ further true bits are needed among $m$ bits, include the disjunction of each $m-k+1$ of them guarded by $\neg I(S)$. This expresses the lower bound without a numerical approximation. In particular the size-five tests are included. No converse of the independence implication is needed. A true bit imposes a condition, and does not stand for a claimed obstruction.
* To forbid success, use states $(X,Y)$ of used labels of the two rows after the first $j$ slots, with $|X|=|Y|=j$. The empty state is true. From a true state, each unused mixed pair independent at slot $j$ forces the extended state with those labels added. The final state is false. The actual reachable states satisfy these clauses if there is no completion. Conversely a successful pair of permutations would force the final state true.
* Include the improving-transfer exclusions and the lexicographic comparisons just proved.

Only necessity of the clauses for an actual counterexample is used. Each of the following formulas is refuted. The image count includes the identity. File names in [the proof directory](proofs_r2) are residual- followed by the case number and suffix .z. The case number is 100 for a first cycle or 200 for a first split, plus the zero-based lexicographic index of the second permutation.

| Case | Images | Variables | Clauses | Derived clauses |
| ---: | ---: | ---: | ---: | ---: |
| 127 | 4 | 3,457 | 34,603 | 48,221 |
| 133 | 20 | 3,897 | 36,339 | 28,945 |
| 134 | 4 | 3,457 | 34,585 | 85,249 |
| 137 | 4 | 3,481 | 34,593 | 77,086 |
| 140 | 4 | 3,450 | 34,450 | 66,804 |
| 164 | 20 | 4,117 | 36,739 | 42,327 |
| 227 | 96 | 4,544 | 39,630 | 21,114 |
| 231 | 32 | 3,819 | 36,193 | 17,981 |
| 261 | 16 | 3,668 | 35,302 | 22,716 |

These 410,443 steps prove the lemma. The doubled assignments provide witnesses for setting up the proof. Only the single-copy mixed pairs enter the answer.

**Exact converse for a fixed ambient matroid.** Given a placement of three rows into five independent triples, (C) on the whole ambient matroid is equivalent to accepting *every* pair of further bases from it, placed jointly. Sufficiency follows by restricting to their labelled occurrences. For necessity, extend a basis of an arbitrary $X$ to a basis $D$ of the ambient matroid and take two copies of $D$. There are $2r(X)$ occurrences from the chosen basis of $X$. At most $q_i(X)$ can go into slot $i$. This proves (C), and also gives an explicit adverse pair if it fails. For a single specified pair the sufficiency direction alone is used.

## Three rows saturating a common flat

### Three bases adapted to a common line or rank-three flat

Suppose a rank-$d$ flat $H$, $d=2$ or $3$, contains $d$ members of each of three rows. Those three rows can be placed with full capacity for any final pair, even in rank-preserving extensions.

Each row restricts to a basis of $M|H$ and its complement is a basis of $M/H$. One of these two matroids has rank three and the other has rank two. In the rank-three part put the three bases into three disjoint transversal bases. Keep two triples intact and distribute the third as three singleton entries in the other three columns. In the rank-two part arrange its three two-element bases into three independent pairs, each missing a different row. Match each missing row to its singleton. This uses exactly one entry of each row in every column. The rank-three assertion is the small square problem, checked with the rank-table clauses above. The checker normalizes each of the second and third input rows against the first by the same Hall argument as above, forbids the $6^2$ placements, and refutes the 4,255 clauses on 352 variables with a [244-step proof](proofs_r2/rank-three.z). The rank-two assertion is checked for every assignment of six parallel-class names to the six points with distinct names in each input pair. One point of each row is put on the cyclic edge to its successor, the other on the edge from its predecessor. The eight orientations exhaust the choices.

Here is why the construction survives an arbitrary test set $X$, even a nonmodular one. For the entries $U_i$ inside the flat and $V_i$ outside in column $i$, we have
$$
 r_{M/X}(U_i+V_i)\ge r_{M/X}(U_i)+r_{M/(X+H)}(V_i)
$$
by diminishing returns. In the induced quotient of either part, the three rank-two bases used as pairs each span that part. The two intact rank-three bases span their part, and the sum of the three singleton ranks is at least the rank of their union, another spanning set. Thus the sum of the five displayed left sides is at least
$$
3(r(X+H)-r(X))+3(5-r(X+H))=3(5-r(X)).
$$
At $X=\varnothing$ this also verifies independence of every triple, since the sum attains fifteen. For general $X$ this is exactly the required capacity inequality. The proof never substitutes $r(X\cap H)$ for a rank difference.

### Three bases adapted to any common proper positive-rank flat

The square conclusion of the last result extends to ranks one and four as well. A rank-five counterexample would therefore have to satisfy
$$
 |H\cap (A+B+C)| \le 3r(H)-1
$$
for every proper nonzero flat and *every* three input rows. In particular no point occurs in more than two rows. Across all five rows the bound is $5r(H)-3$ since at most two rows can attain equality with $r(H)$.

It remains to prove the extension. Take the rank-four part $N$ and the rank-one part from the same restriction/contraction split as above. If the common flat has rank one, $N$ is the contraction by that flat. If it has rank four, $N$ is the restriction to it. We may suppose the three bases of $N$ have no common flat of rank one or two containing a basis from each. For the contraction case a common flat of either rank would lift to a common rank-two or rank-three flat in the original problem, already treated. For the restriction case first solve the common rank-one case and then the rank-four case, using the common rank-one and rank-two conclusions to exclude these coincidences inside the restriction.

**Rank-four schedule lemma.** Given these three bases of $N$, we can choose two disjoint transversal triples $T_1,T_2$, independent and jointly spanning. The remaining six entries, two of each color, can be put in three pairs, one per unordered pair of colors. Call an orientation admissible if any two pairs together span rank four. Write $H_i=\operatorname{cl}_N T_i$. One of the following is possible.

* There is an admissible orientation in which some pair is contained in $H_1\cap H_2$, or has one entry in $H_i\setminus H_{3-i}$ and the other outside $H_i$.
* For the chosen triples all eight orientations are admissible.

We check this schedule lemma in two stages. Use twelve occurrence labels, three groups of four. The first formula normalizes each of the last two bases independently against the first using the Hall argument. It excludes a common point on matching labels, and a common rank-two flat on matching two-sets of labels. These are only necessary instances of the no-common-flat hypotheses. The formula forbids every admissible schedule. There are $4^3\cdot3^3/2=864$ unordered disjoint pairs of transversal triples, ordered by the smaller first-row label. Of the two remaining elements of each row choose which one goes to the edge to its successor on the three-row cycle. The other goes to its predecessor. These eight choices are all possibilities. Independence, spanning and pairwise rank four are tested exactly. The [first trace](proofs_r2/schedule-existence.z) refutes 144,187 clauses on 12,217 variables in 67,063 steps.

We can consequently normalize an admissible schedule instead. Label the triples by the first element in each row and then the second, and order the remaining two elements of each row so its third goes to its successor. The earlier Hall labelling is dropped. The second formula excludes common points and common rank-two flats on **all** choices of one or two entries per row. It requires the normalized schedule to be admissible. For each admissible schedule it forbids the first outcome by the direct closure tests just stated, in both endpoint and hyperplane orders. For each pair of triples it forbids all eight schedules being admissible. The [second trace](proofs_r2/schedule-choice.z) refutes 242,082 clauses on 12,217 variables in 12,591 steps. This proves the lemma.

**Application to the square.** Place the two triples intact and add to each pair the rank-one part of the row it misses. The result is independent in every column. For a test set $X$ in the two remaining bases, the preceding diminishing-returns argument still applies. The rank-one part contributes three times its induced rank. In the rank-four part the induced quotient has rank $4-u$, where $0\le u\le4$. Write its rank function as $r'$. Explicitly, in the common rank-one case it is $N$ contracted by the image of $X$. In the common rank-four case it is $r_{M/X}$ restricted to $H$. For a schedule block $B$ of size two or three define
$$
 a_B=u+r'(B)-|B|.
$$
The five block sizes sum to twelve. Thus $\sum a_B=5u+\sum r'(B)-12$, and the required contribution $\sum r'(B)\ge 3(4-u)$ is equivalent to $\sum a_B\ge 2u$. Always $\max(0,u-|B|)\le a_B\le\min(u,4-|B|)$ by the quotient property, since the rank difference on any subset is between zero and the difference $u$ on the whole. For two pair blocks $a_B+a_{B'}\ge u$ since they span, and for the two triples $a_{T_1}+a_{T_2}\ge u-2$.

These inequalities leave just one possible failure. For $u=1$ the pairs contribute at least two in total. For $u=3$ each pair contributes at least one, at most one contributes one, and the triples contribute at least one together. The extreme ranks $u=0,4$ are automatic. For $u=2$ a zero pair forces the other two to contribute two each. Thus the only failure has $u=2$, each pair contributing one and each triple zero. In other words, in the induced rank-two quotient all five blocks have rank one. The pairs occupy three distinct nonloop directions because any two jointly span, and the two triples occupy different directions.

The loops in this quotient on $N$ are precisely $R=H_1\cap H_2$. In the common rank-one case the contracted rank-two flat is contained in both hyperplanes, whose intersection has rank at most two. The same proof works in the common rank-four case when $X\subseteq H$. Otherwise $X$ has rank three since $u=2$ and $H$ is a hyperplane. Each $\operatorname{cl}_M(X+T_i)$ is a hyperplane, and they are distinct since $T_1+T_2$ spans $H$ and $X$ is outside it. They meet exactly in $\operatorname{cl}_M X$ by submodularity, and their intersections with $H$ are exactly $H_i$. This proves the loop claim in every case. Furthermore, the elements of $H_i\setminus R$ all project to the direction of $T_i$, and no element outside $H_i$ projects to that direction or to a loop. This follows by the same rank equalities.

The first outcome of the schedule lemma thus precludes the only possible failure. The pair within $R$ would have rank zero, and the pair crossing one of the $H_i$ in the stated way would have rank two. In the second outcome consider all eight orientations. For any one fixed projection there are at most four failing orientations. In fact for zero, one, two or three loop entries among the remaining six the respective maxima are $1,1,2,4$. A nonloop class present twice forces its two entries to be paired, since directions of different pairs must be distinct. One remaining singleton direction needs a loop, and two singleton directions can be matched to their loops in at most two ways. With three loops, if every row has one loop the pairings of loops to nonloops are derangements of three labels, giving two ways. With loop counts $2,1,0$, the sole nonloop in the middle row must go to one of the first row's loops and its lone loop to one of the last row's nonloops, giving at most four ways. More than three loops cannot give the required three nonloop directions.

If $r_N(R)=2$ the projection of $N$ is determined. In the restriction case with an outside $X$, contraction by $X$ on $H$ is then just contraction by $R$, since a basis of $R$ and one outside point span $X$ in closure. Thus at least one orientation succeeds. If $r_N(R)\le1$, only the restriction case with $X$ outside $H$ is possible. There is at most one loop among the six paired entries, because any two are independent in an admissible arrangement. Each projection can now block at most one orientation. Distinct blocking flats $\operatorname{cl}_M X$ have disjoint sets of outside elements. In fact one shared outside element $w$ determines both hyperplanes as $\operatorname{cl}_M(T_i+w)$ and thus determines their intersection. Each blocking test set uses at least two outside occurrences since it has rank three and its part inside $H$ has rank at most one. Only ten residual occurrences exist, so at most five of the eight orientations can fail. The use of a specified pair of future bases here is important. We have proved the required capacity for some orientation, finishing this case by the two-row completion lemma.

## Getting to four bases and one deficient column

For the rest of the main proof suppose that no three input rows saturate the same flat of rank one through four. Write **saturate** to mean that the row contains as many elements in a flat as the flat's rank. The property is inherited by subsets of the rows. A flat of rank $s$ contains at most $5s-3$ of the labels, since at most two rows can contribute $s$ and the others contribute at most $s-1$. The four bounds are $2,7,12,17$.

### Two initial bases

Select a first rainbow basis greedily. Each next row spans the whole matroid, so it has an element outside the span of the selected ones. Remove these five occurrences. Select one representative from each of the first four remaining rows greedily, since each has four independent entries. If the fifth row has any point outside their hyperplane, take it. Otherwise its four remaining entries span that hyperplane. Some earlier row has an outside entry, since all five rows cannot saturate this hyperplane. Replace the chosen representative of that row by the outside entry. The four remain independent and now span a different hyperplane, so some entry of the last row escapes it. This gives a second rainbow basis.

### Three more columns of rank at least four

We have five row triples, each independent. We want three rainbow columns of rank at least four. We first choose two rows $D,E$ whose triples span distinct planes and which do not both saturate any line. We require also that the other three triples span pairwise distinct planes. Here a plane is a rank-three flat.

Classes of equal planes have size at most two. If there are no repeated planes, each row has just three lines spanned by its pairs. Each can be shared with at most one other row, so some pair of rows works. If there is a repeated plane, call it the first. Choose $E$ from the second repeated plane if it exists, and otherwise from any other plane. Choose $D$ from the first plane as follows. Any line shared by $E$ and a row from this first plane must be the full intersection of the two distinct planes, by the rank bound on that intersection. It cannot be shared with both rows of the first plane. Thus one of them works for $D$, and all unchosen planes are distinct.

Place the other three triples as three independent transversal triples, also with pairwise distinct planes. This is a nine-label lemma. Truncate the restriction to rank four, which preserves ranks through four and the tests of whether two planes are distinct. Use three groups of three independent labels. Each pair of groups together has rank four. Every choice of one or two entries per group has joint rank at least two or three respectively, by the shared-flat exclusion. For each of the $6^2$ placements fixing the first group in order, forbid all three transversal triples having rank three and each of their two-triple unions having rank four. The formula uses the rank inequalities in “How to read the finite arguments”. The three-planes proof refutes 11,240 clauses on 734 variables in 2,988 steps.

Join each of these three new columns to the entries of $D,E$ outside its plane. Every column has a neighbor, since $D,E$ span distinct planes. Two columns have at least two neighbors between them because their planes meet in rank at most two and hence have at most four of the six labels in common. All three columns together have at least three neighbors. Otherwise the intersection contains four labels, two from each row, on a common line, which we excluded. Hall's theorem assigns a different outside entry to each column. Distribute the unused entries of each row to the columns still missing that row. Every column now has rank at least four.

### Improving two deficient columns together

Call a column of rank four deficient. We have at least two bases and all other columns are deficient. If there are at least two deficient columns we select two, called $Y,Z$, and one basis $B$. We will rearrange these three into at least two bases and a column of rank at least four.

If all deficient columns have the same closure $H$, at least eight labels outside $H$ lie in the two or three basis columns. Choose $B$ with at least three such entries. Otherwise choose $Y,Z$ with distinct closures. A plane containing four entries of each would lie in both closures. Indeed each four-set has rank at least three because its column has rank four. If such a plane exists, it is therefore the whole intersection and is unique. It contains at most twelve labels, eight already in $Y,Z$. Among the at least two basis columns choose $B$ with at most two entries in this plane. If no such plane exists take any basis column. In the equal-closure case the chosen $B$ also has at most two elements on any plane carrying four entries of each.

Here are the exact clauses for this three-column step, using the independence variables and local matroid rules specified in the next section. Use $Z$ as the third column in the fifteen-label convention. Require $Y,Z$ dependent, $B$ independent and every row triple independent. For a rank-four column of size five, the five bits recording independence after one deletion are the indicator of its unique circuit. Choose $Y$ with at least as large a circuit as $Z$. Simultaneously sort the five rows by decreasing lexicographic order of
$$
 \big([y_i\text{ on circuit}],[z_i\text{ on circuit}],
     [b_i\notin\operatorname{cl}Y],[z_i\notin\operatorname{cl}Y]\big).
$$
Hence $Y-y_0$ and $Y-y_1$ are independent. Require at least two true deletion bits for $Z$, and require its number of such bits not to exceed the number for $Y$. Every outside test for $\operatorname{cl}Y$ uses $Y-y_0$ as basis. If no $z_i$ escapes, at least three $b_i$ escape. For each $y_i$ off the circuit, $Y-y_i$ spans a plane with basis $Y-y_i-y_0$. Either at least two $Z$ entries escape it or at least three $B$ entries do. This expresses exactly the selection properties needed above.

Finally for every three-column redistribution, forbid two full bases and an independent four-subset of the remaining column, in all choices of that column and deleted entry. The two-defects proof refutes the 446,064 clauses on 5,013 variables in 37,115 steps. Repeating the improvement at most twice gives four bases and a fifth column of rank at least four. We call this a **near solution**. For this part of the proof we needed no hypothesis on which particular entries the first two bases used.

## Finishing the square by rearranging three columns

Let $Y$ be the deficient column of a near solution. Call the four basis columns **donors**. Write $T$ for the unique circuit of $Y$, $d=|T|$, $H=\operatorname{cl}Y$ and $K=\operatorname{cl}T$. Here $2\le d\le5$. We will prove that we can finish or reach another near solution with **strictly larger** $d$ in at most two local rearrangements.

Use $y_i$ for the entry of $Y$ in row $i$ and $b_i,c_i$ for entries of donors $B,C$. We can order the rows so $T=\{y_i:0\le i<d\}$. Each $Y-y_i$ for $i<d$ is a basis of $H$, and $T-y_i$ is a basis of $K$. Write $O_B=\{i:b_i\notin H\}$ and $h_B=|O_B|$. Each donor has $h_B\ge1$, their sum is at least eight, every row occurs in at least one $O_B$ and at most two rows occur in just one. These statements follow respectively from the donor being a basis, the 17-label bound, the input rows being bases, and the exclusion of three rows saturating $H$.

**Size two is immediate.** If $T$ is a parallel pair $y_0,y_1$, take any donor with $b_0\notin H$ and interchange $b_0,y_0$. This makes $Y$ a basis. The changed donor contains four independent elements. It must have rank four or we are done. Its circuit includes $y_0$ and has size at least three, since the only other occurrence parallel to $y_0$ is in the new basis.

### The common fifteen-label problem

In each remaining case we select two donors $B,C$. Leave the other two bases untouched. On these fifteen labels use $I(S)$ for independence, $|S|\le5$. Number $y_i,b_i,c_i$ respectively by $i,5+i,10+i$. The preceding two-defect step uses the same convention, with $Z$ in the position of $C$.

* In all these problems the empty set, singletons, subsets of the designated bases or independent four-sets, and subsets of each row triple are true constants. Impose heredity by one-element deletions. The augmentation clauses are
  $$
     I(A+x+y)\land I(A+z)\ \Longrightarrow\ I(A+x+z)\lor I(A+y+z)
  $$
  for distinct $x,y,z$ outside $A$, $|A|\le3$. This is augmentation by a member of the larger independent set.
* For $t=1,2,3$, choose three rows and $t$ of their entries each. Some $(t+1)$-subset of their union must be independent. Otherwise it has rank $t$ and its closure contradicts the shared-flat exclusion. At $t=1$ the clause permits two parallel labels.
* Consider every redistribution into three labelled rainbow columns, up to permuting the output columns. Fix the order of the three entries of row zero, then use an arbitrary permutation in each other row. This gives exactly $6^4=1{,}296$ choices. There is no prescription on which output column is deficient.

For the single-defect part we specify $B,C$ as bases, all $Y-y_i$ for $i<d$ as independent, and $T,Y$ as dependent. An outside test for $H$ is simply $I((Y-y_0)+b_i)$ and one for $K$ is $I((T-y_0)+b_i)$, likewise for $C$.

An **improvement** means all three columns become bases or two are bases and the remaining one $Z$ has rank four with a circuit of size greater than $d$. To express no improvement we forbid three bases in every redistribution. For each possible $Z$, conditioned on the other two columns being bases, add the following.

* At $d=5$ nothing further is needed.
* At $d=4$ forbid all five four-subsets of $Z$ being independent. Their independence already gives rank at least four.
* At $d=3$ forbid the conjunction of at least one independent four-subset and every three-subset independent. The four-subset guard matters, since a set of rank three need not have a three-circuit.

These are exactly the exclusions wanted, by uniqueness of the circuit in a set of size five and rank four. No assumption is made on redistributions with fewer than two bases.

### A configuration forcing immediate improvement

For $d=3,4$ call $B$ isolated in this proof if
$$
   B\cap K=\varnothing,\qquad h_B=1,\qquad
   \text{the sole outsider is in a row outside }T.                 \tag{I}
$$
Saying a row is outside $T$ refers to its $Y$ entry. In this situation order the rows so the outsider is $b_d$. At least one of the remaining three donors has $h_C\ge3$, because at least seven outsiders remain. Sort the $O_C$ bits on circuit rows in decreasing order, valid because $B$ has no outsider there and avoids $K$ entirely. The two formulas called **isolated donor** in the table are precisely the common fifteen-label problem with these constraints and no improvement. Both are refuted, so this situation gives an immediate improvement.

It is important that this argument uses the two extra donors in the full square, even though its finite computations use only three columns. We can now treat an outcome with the **same** circuit size $d$ that exposes (I) among the three rearranged columns as a success in a first step. It guarantees an improvement in the second step, possibly using a previously untouched donor.

Here is the precise clause to forbid even that first step. For each candidate deficient column $Z$, candidate circuit $T'\subseteq Z$ of size $d$ and proposed donor $B'$ among the three, take the following guard. The two columns other than $Z$ are bases, $I(T')$ is false and $I(Z-x)$ is true for all $x\in T'$. This implies $Z$ has rank four and unique circuit exactly $T'$. A proper subcircuit would survive some indicated deletion. Pick any $x\in T'$ and test the outsider bits using $Z-x$ and $T'-x$. If all five donor entries are outside the circuit flat, for every row $i$ outside $T'$ require at least one donor entry in another row to escape the hyperplane. This is precisely exclusion of (I), because a basis cannot lie entirely inside a hyperplane. The verifier uses these guarded clauses on all redistributions at $d=3,4$.

### Avoiding a crossing on a line

Suppose $d\ge4$, so every three labels of $Y$ are independent. After fixing $B$ we have three choices for $C$. Require, for the ordered row pairs $i\ne j$ under consideration, that
$$
                I(y_i+y_j+b_j)\ \lor\ I(y_i+y_j+c_i). \tag{L}
$$
For each fixed $j$, the first test can fail for at most one $i$. Indeed $y_j,b_j$ are independent in their input row, and their line cannot contain two more members of $Y$. For that $i$ at most one of the three candidate entries $c_i$ can be on the line, since row $i$ already contains $y_i$ and is independent. Thus each eligible $j$ costs at most one choice of $C$. When only circuit rows are tested, $b_j$ must be in $K$ to cost a choice. When all rows are tested it must be in $H$.

### Selecting two donors at size five

Choose $B$ maximizing $h_B$. Hence $h_B\ge2$ and $h_C\le h_B$ for any other donor. If $h_B\ge3$ impose (L) for all rows, costing at most $5-h_B\le2$ candidates.

If the maximum is two, all four donors have exactly two outsiders. Choose a pair of donors with disjoint outside row pairs. They exist since all five rows occur and at most two occur just once. Indeed eight incidences force degrees $2,2,2,1,1$. For any edge the other edges can meet it at most twice in total, so one is disjoint. Thus in this case require $h_C\ge2$ and $O_B\cap O_C=\varnothing$ in place of (L).

### Selecting two donors at size four

Besides at least eight outsiders of $H$ there are at least twelve donor entries outside $K$, because $K$ has rank three and already contains four entries of $Y$. Choose a donor $B$ of maximum $h_B$ with at least three entries outside $K$. If $h_B\ge3$ this is automatic. Otherwise all donors have $h_B=2$ and some donor has at least three entries outside $K$ by averaging.

When $h_B=2$ use (L) on the four circuit rows only, costing at most two candidates since $|B\cap K|\le2$. When $h_B\ge3$ use (L) on all five rows, again costing at most two candidates. In both cases $h_C\le h_B$.

### Selecting two donors at size three

The circuit spans a line $K$. The flats
$$
        J=\operatorname{cl}(T+y_3),\qquad J'=\operatorname{cl}(T+y_4)
$$
are distinct rank-three flats in $H$ with intersection $K$. Indeed adding both extra entries raises rank from two to four, and submodularity bounds the intersection rank by two.

For any donor record $m,j,t,h$ counting **inside** entries in $K,J,J',H$ respectively, with $h=5-h_B$ when the donor is $B$. Each quadruple obeys
$$
 0\le(m,j,t,h)\le(2,3,3,4),\qquad
 m\le\min(j,t),\qquad j+t\le h+m.
$$
The last inequality counts a union inside $H$. Across all four donors the componentwise total is at most $(4,8,8,12)$, subtracting the $3,4,4,5$ entries of $Y$ from the flat bounds. We can select two donors with componentwise total at most $(2,5,5,6)$.

If one donor has at most two entries in $H$, take it first. Either intermediate flat then automatically meets the two-donor bound, as does $H$. If its $m$ is two, some other donor has $m=0$ by the bound on the total. If its $m$ is one, some other donor has $m\le1$. If it is zero, take any other donor.

It remains to consider the case where every donor has at least three entries in $H$. The total bound of twelve forces exactly three in each. Choose one minimizing $m$. If the minimum is zero, every other donor meets the bound with it, and if it is one, all four values are one. For each intermediate flat an unacceptable partner would require three entries of each donor on that flat. The total of eight permits at most one such partner per flat, so some partner is acceptable for both.

The verifier also checks this selection by enumeration. There are 59 integer quadruples in the box satisfying the two inequalities. Traverse all multisets of four such quadruples by nondecreasing list indices, allowing repetitions. Retain the 257,494 whose sum is within the four-donor bound. Check the six pairs of indices in each, finding at least one within the two-donor bound.

Order the selected donors so $h_B\ge h_C$. We have $h_B\ge2$ because there are at least four outsiders of $H$ between them. The 10 entries have at least $8,5,5,4$ outsiders of $K,J,J',H$ respectively. Interchanging the last two rows may interchange $J,J'$, which have identical bounds.

### Normalization and conclusion

For each of the three selected-pair problems, we use one last symmetry. Keep the circuit rows in the first $d$ positions. Among their permutations and the permutations of the other rows, minimize lexicographically the twenty off-diagonal bits
$$
                 I((B-b_i)+y_j)\qquad(0\le i,j<5,\ i\ne j)
$$
in order of $i$, then of $j$. The entries are used only as a binary string for choosing a labelling. The permutations considered are precisely the $d!(5-d)!$ simultaneous row permutations preserving the two groups. All the selection conditions are preserved. In particular the role of $y_0$ in testing closure is unchanged in meaning, since every circuit member can be omitted from a spanning set. The comparison against every permitted permutation is implemented explicitly. There is no assumption that the donor basis supports a simultaneous exchange.

The table gives the exact numbers of variables and input clauses and the number of derived clauses checked by unit propagation. An isolated-donor formula forbids an immediate improvement. A selected-pair formula also forbids exposing (I) at unchanged size when $d=3,4$. All five are refuted.

| Formula | Certificate | Variables | Clauses | Derived clauses |
| --- | --- | ---: | ---: | ---: |
| Size 5, selected donors | repair-five | 7,358 | 434,547 | 154,131 |
| Size 4, isolated donor | isolated-four | 4,849 | 428,740 | 39,219 |
| Size 4, selected donors | repair-four | 5,430 | 468,118 | 180,092 |
| Size 3, isolated donor | isolated-three | 5,065 | 430,235 | 29,727 |
| Size 3, selected donors | repair-three | 5,608 | 569,587 | 77,006 |

These five local refutations use 480,175 derived clauses. Including the two-row lemma, the three shared-flat schedules and the two preliminary steps, the main proof uses 1,010,619 derived clauses in 19 files.

**Conclusion.** In this branch every near solution can be repaired. Otherwise our choices would satisfy the refuted formula for that size. The circuit grows strictly at each improvement. The size-two and size-five stages cost at most one move each and the middle two cost at most two moves each. Thus at most six three-column redistributions suffice from a near solution. Together with the two preliminary improvements after the initial placement this gives at most eight moves on at most three columns each. This last assertion is for the branch without a shared saturated flat. The earlier splitting argument handles all other inputs. This proves the theorem for every rank-five matroid.

### A separate short verification in girth at least four

For comparison the verifier includes two independent local refutations for the girth-at-least-four specialization, where all label sets of size at most three are declared independent. Use the same common problem without any local shared-flat clauses. At size four the identical condition excluding five independent deletions is listed five times, with each deletion first in turn, for the original certificate numbering. At $d=5$ require just $b_0,b_1$ outside $H$, possible by choosing a donor with at least two outsiders. At $d=4$ use the same donor existence argument as above, requiring at least two outsiders of $H$ and at least three of $K$. Order the four circuit rows by their two $B$ outsider bits. There is no extra condition on $C$. The two certificates girth-four-5 and girth-four-4 refute respectively 404,251 clauses on 4,352 variables in 10,746 steps and 423,909 clauses on 4,380 variables in 2,413 steps. The specialization still uses the near solution and shared-flat reductions. It serves as a cross-check and is unnecessary for the theorem.

## Adversarial audit

### A local repair cannot be assumed

The verifier includes three actual rank-five matroids on the fifteen local labels, specified by hyperplane masks in COUNTERTESTS. A five-set is a basis exactly if no listed mask contains it. For each list we derive the ranks of all $2^{15}$ sets from the bases, check single-element increments and diminishing returns on every Boolean square, and verify that the hyperplanes reconstructed from those ranks are exactly the list. We also evaluate every clause of the common fifteen-label problem **before** the donor selection restrictions using these genuine ranks.

All three examples have independent row triples, two rainbow bases and one deficient rainbow column. They obey the local exclusion of three rows saturating a flat of rank one, two or three. None of the 1,296 redistributions yields three bases or a near solution with a larger circuit. The following counts are direct enumerations, with row zero in fixed order.

| Initial circuit size | Bases of the matroid | Near redistributions | Witnesses to (I) at unchanged size | Ordered pairs failing (L) in the initial layout |
| ---: | ---: | ---: | ---: | --- |
| 3 | 1,255 | 304 | 72 | none |
| 4 | 1,040 | 240 | 0 | $(3,4)$ |
| 5 | 1,185 | 300 | 0 | $(3,4)$ |

The count of witnesses to (I) counts a redistribution together with the choice of donor. In the middle example $h_B=4$ and the crossing uses the noncircuit row. Testing just the circuit rows there would leave this obstruction. These examples explain why the full problem cannot be reduced to the unrestricted assertion that any three columns can be repaired. The conclusion about at most six moves uses access to all four donors.

### Checks using actual successful rearrangements

The proof files establish contradictions in the generated formulas. To test the meaning of the clauses we also do the reverse experiment. Give the formulas actual matroids admitting successful rearrangements, set each atom from the ranks and evaluate the gates in creation order. Independently enumerate the successful rearrangements by permuting the actual row triples. The number of false clauses must equal the number of excluded successes, with multiplicity. For example, with two deficient columns each possible independent deletion from the third output column counts separately when the other two outputs are bases. In the single-defect test at $d=3,4$ a full solution violates four clauses, one for being a full solution and one for each choice of a candidate better column.

For these checks the verifier uses ten rank tables on fifteen labels. In most of them $T$ is the first $d$ entries of $Y$ and $H$ a prescribed set containing $Y$. The rank is
$$
 \min\big(5,\ |S-H|+\min(4,|S\cap H|-[T\subseteq S])\big).
$$
For each $d=3,4,5$ we try both $H=Y$ and a larger $H$ excluding just rows $0,1$ of $B$ and $2,4$ of $C$. For $d=3,4$ we also take $H=Y+(B-b_d)$. To test two deficient columns with equal closures use $d=5$ and $H=Y+Z$. For different closures use a four-circuit on the first four entries of $Y$ and a three-circuit on the first three of $Z$, subtracting one for each whole circuit contained in the set before truncating to five. All ten tables pass the full rank axioms. The two counts agree separately in all ten tests, with 57,022 exclusions in total, including 16 exposures of (I).

Three further tests concern the two-row lemma. In cases 133 and 227 take two copies of a coordinate basis. At slot $i$ project to coordinates $i,p(i)$, giving equality in (C) and forcing the doubled assignments. The two designated mixed pairs of equal directions are dependent and the other two are independent. In case 164 use the uniform rank-five matroid on ten labels with all five quotients uniform of rank two. The two incidence graphs are edge-disjoint, hence already minimize overlap. We count the reachable states separately. The only violated clauses count successful transitions to the forbidden final state, respectively two, two and twenty-five.

These checks include parallel copies and nontrivial incidence symmetries. They test the encodings. The universal claims follow from the mathematical reductions and the replayed refutations.

### Independent attempts to defeat the capacity test

For each of eight inputs we tested all ten choices of two remaining rows. For each choice we fixed the first prefix row in order and tried all $120^2$ placements of the other two. Thus there are 144,000 layouts per input and 1,152,000 in total. For every independent prefix we tested (C) on every independent residual subset, a sufficient test by monotonicity on extending a basis of a subset. Each five-bit arithmetic lane holds a sum of at most ten, plus a guard of sixteen, minus a threshold at most ten. No carry or borrow crosses a lane. The first passing prefix of **every** split is checked again by scalar ranks and completed by an explicit pair of permutations. The verifier checks the output column ranks and row multisets.

| Input | Independent prefixes | Satisfying (C) |
| --- | ---: | ---: |
| Extended simple three-base obstruction | 37,244 | 14,180 |
| Extended parallel three-base obstruction | 30,258 | 19,414 |
| Vámos extension | 41,172 | 26,001 |
| Non-Pappus extension | 81,994 | 81,374 |
| Non-Desargues extension | 85,946 | 85,694 |
| Vámos with three points on each distinguished line | 83,708 | 79,252 |
| Fano and relaxed Fano glued at a point | 63,022 | 55,181 |
| Dual Fano with three added line points | 73,068 | 70,706 |

The first two start from the three-base obstruction data of Phase 1 and extend each prescribed triple to its first available basis. Their original no-repair assertions are checked again. The two Vámos tests include a strict Ingleton violation, $15<16$. The middle rank-three configurations have precisely their listed lines. The Fano gluing uses one common point, with one line relaxed in the second plane. The dual Fano test uses the dual rank formula and three successive point additions on specified lines. The exact tables, defining formulas and rows are in the verifier. **All** resulting rank tables are independently tested on every Boolean square. Thus validity of the tests does not rest on a named extension construction. Repeated underlying points in different rows stand for separate parallel occurrences. The expanded Vámos input even has two identical rows.

The last five examples have no three rows saturating a proper positive-rank flat. For each, the verifier also runs the constructive local method for all 120 input row orders, giving 600 starts. In these tests the program deliberately selects a placement minimizing total rank among the acceptable ways to place the last three columns initially. It checks every intermediate row multiset and all ranks, with the two preliminary and six final move limits enforced.

Four more controls take 25 distinct labels, designate the first $s$ entries of three rows as a set $L$, and use $r(X)=\min(5,\min(s,|X\cap L|)+|X-L|)$ for $s=1,2,3,4$. The verifier checks that $L$ is the only proper positive-rank flat saturated by three rows and constructs the square in each case. It also constructs the square with five copies of the same basis, given both as identical rows and as 25 separately labelled occurrences.

This search found no instance defeating (C) on every layout. The rank-five theorem does not require that stronger conclusion to hold. The proof uses (C) in the shared-flat branch and bypasses it in the other branch. In particular no SAT bit is allowed to invent a blocker by claiming certification.

### Counting placements that satisfy (C)

Fix three initial bases on fifteen occurrence labels. There are $125$ possible rainbow triples. In this section call such a triple **good** if adding any two other initial labels to it always gives a basis. For a specified set $W$ of $m$ future labels, consider imposing (C) on every subset of $W$. Every successful layout then accepts any two bases drawn from $W$, including two copies of one basis.

**Proposition.** Count layouts with the first row fixed in order.

* If at least $76$ triples are good, at least $288-4m-\binom m3$ layouts pass. In particular at least $128$ pass for any two specified future bases, using $m=10$ occurrence labels.
* If all triples are good, at least $14{,}400-m-\binom m3$ layouts pass. This applies when the initial labels restrict to the uniform rank-five matroid. It gives at least $14{,}270$ layouts for any two specified bases and at least $165$ that work simultaneously on an entire reservoir of $45$ labels.

**Proof.** With at least $76$ good triples all rainbow triples are independent. Indeed a dependent triple prevents every triple meeting it from being good, since their union has size at most five. There are $125-4^3=61$ triples meeting it, too many. Each fixed triple occurs in $(4!)^2=576$ layouts. At most $49$ triples are not good, so at most $49\cdot576/2$ layouts use at least two such triples. This leaves at least $288$ with four or more good triples. In the second case retain all $14{,}400$ layouts.

Every two triples of a retained layout jointly span, since one of them is good. For a test set $X\subseteq W$, put $k=5-r(X)$ and $a_i=r_{M/X}(F_i)$. A failure means $\sum a_i<3k$, with $a_i\ge\max(0,k-2)$ and $a_i+a_j\ge k$ for distinct indices. The only possible failures are $k=4$ with at least four twos, or $k=2$ with five ones. At $k=4$ the entries are twos or threes, so two threes already give the required twelve. Indeed at $k=3$ a one forces four other entries at least two, at $k=2$ a zero forces four twos, and at $k=1$ there is at most one zero. The extremes give equality. One may replace $X$ by any basis of $X$ throughout.

For $k=4$ a single nonloop $x\in W$ is in at least four triple closures, including at least three disjoint good triples. Consider **all** rainbow triples whose closures contain that point. Any good one is disjoint from every distinct one in this family. Otherwise their intersection $A$ has size one or two and their union is independent by goodness. The two closures therefore intersect exactly in $\operatorname{cl} A$, by submodularity, so $x\in\operatorname{cl} A$. Among the three disjoint good triples through $x$ some triple avoids $A$. Its union with $A$ is independent, a contradiction.

If at least four good triples contain $x$ in closure, they are disjoint, and the only possible further triple through $x$ uses the remaining three labels. Four members of this family force the whole layout. Otherwise there are exactly three good ones and all three are forced. With two entries remaining per row there are at most $(2!)^2=4$ layouts. Thus each future point can block at most four retained layouts, or at most one when all triples are good.

For $k=2$ the contraction by a rank-three test set puts the five triples into five distinct nonloop parallel classes, allowing some entries to be loops. Every class together with the loops contains at most four initial labels if it contains a good triple. Indeed two further labels would give an original basis, which must retain rank two in the contraction. Write $l$ for the number of projected loops and $l_i$ for their number in $F_i$. For each of four good triples $l-l_i\le1$. Summing gives $3l\le4$, hence at most one loop. The partition into triples is now forced. With one loop there are four three-element classes and one two-element class, and the loop goes into the latter. Without loops each class is already a triple. Thus each independent three-set in $W$ blocks at most one layout. Subtracting these bounds proves both claims.

### Why a large reservoir of future choices is different

There is a rank-five paving matroid on $1{,}743$ labels with three prescribed bases that restrict to a uniform matroid, but no one placement of them accepts every pair of bases from the remaining $1{,}728$ labels. Here the last pair can be chosen **after** the placement.

Write a layout as $l=(p,q)$, with triples $F_{l,i}=\{a_i,b_{p(i)},c_{q(i)}\}$. In the permutation group on five labels choose three different cyclic subgroups $G_j$ of order five, generated by the cycles in orders $(0,1,2,3,4)$, $(0,1,2,4,3)$ and $(0,1,3,2,4)$. Each has 24 cosets. Take as the future labels all triples $(j,G_jp,G_jq)$, giving $3\cdot24^2=1{,}728$ choices. Associate to each layout the three-element set
$$
                 S_l=\{(j,G_jp,G_jq):0\le j<3\}.
$$
If two layouts share two of these labels they coincide, since different order-five subgroups intersect trivially. If they share one such label and one initial triple they also coincide. Indeed both permutations then agree at the index of the shared triple and differ from the corresponding permutations only by elements of a group acting freely on its five letters.

Declare the bases to be the five-sets contained in none of the $72{,}000$ six-element blocks
$$
                 S_l+F_{l,i},\qquad 0\le i<5 .
$$
Two blocks from the same layout meet exactly in its future triple. Blocks from different layouts intersect in at most three elements by the preceding two facts. Every four-set belongs to at most one block and always extends to a basis. For basis exchange, delete $x\in U-V$ from a basis $U$, where $V$ is another basis. If no entry of $V-U$ extends $U-x$, the unique block containing $U-x$ must contain all those entries and hence all of $V$, impossible. This is a rank-five paving matroid. The initial fifteen labels and the future labels each restrict to a uniform matroid of rank five.

For layout $l$, $S_l$ has rank three and each $S_l+F_{l,i}$ has rank four. The five gains sum to five, one short of six. Use two copies of a basis consisting of $S_l$ and any two other future labels. Six occurrences from $S_l$ would need to occupy five slots with at most one per slot. This rules out the chosen placement, while a different placement can still complete the square.

The [reservoir checks](verify_r2.py#L2009) enumerate the layouts and verify the incidences, using a table for pairs of future labels and one for the original triples used with each future label. Within this particular six-element block construction with pairwise intersections of size at most three, the size $1{,}728$ is best possible. The $576$ layouts containing any one fixed initial triple must use pairwise disjoint future triples. No optimality claim is made over unrestricted constructions.

### Other logical checks

* In a contraction, intersecting two flats never presupposes a point at their expected projective intersection. Every argument with an intersection either starts with actual common elements or uses an upper bound on rank.
* Duplicate input bases and parallel entries remain different occurrence labels. The bound of two on a parallel class is used only after the common-point branch has been proved. A circuit of size two is handled by an actual swap.
* The formulas use only necessary matroid clauses. In particular the independence variables for the three-column problems are evaluated on all actual independent subsets through size five. In the residual lemma the one-way implications impose lower bounds. They are never used in reverse to certify an alleged failing subset.
* All row and slot relabellings take place before reconstructing auxiliary variables. In particular the order-dependent reachability bits are recomputed from the relabelled tables. The representative check covers every labelled pair of the two incidence graphs, including all double edges. Every applied slot symmetry is checked on its two edge incidences.
* The projection argument in the shared-flat case is checked a second way. The function **audit_incidence** propagates lower and upper rank bounds on the unions of $T_1,T_2,X$, a test element and an outside witness. It uses only monotonicity and $r(A)+r(B)\ge r(A+B)+r(A\cap B)$ on unions of these blocks. The rank of the union of shared blocks is a valid lower bound on intersection rank. In both ambient ranks it rules out either direction of a disagreement between membership in $H_i$ and membership in the projected direction including loops. It also checks the loop intersection and determination of the blocking flat by an outside witness.
* Both truth values of each comparison are tested explicitly on all pairs of five-bit strings. The threshold counters are tested on all ten-bit vectors. Independent checks of all donor count selections and the small orientation counts accompany the general arguments.

## Reproduction and trust boundary

Run the following command using Python 3.10 or later.

    python3 verify_r2.py

The only inputs are [verify_r2.py](verify_r2.py) and [proofs_r2](proofs_r2). No network, SAT solver, Lean installation, Python package or Phase 1 file is required. If a C++17 compiler is available the driver builds [check_ordered.cpp](proofs_r2/check_ordered.cpp) in a temporary directory under the track. Otherwise it uses the standard-library Python checker. To force the latter, run

    python3 verify_r2.py --python

**Guide for checking the main proof.** Start at [the verification sequence](verify_r2.py#L2620). The [basic clauses](verify_r2.py#L35) and [ordered proof reader](verify_r2.py#L303) are shared by all cases. These are the four groups needed for the square theorem.

| Formula generators and checks | Proofs | Derived clauses |
| --- | ---: | ---: |
| [Final two rows](verify_r2.py#L448) | 9 | 410,443 |
| [Schedules for shared flats](verify_r2.py#L934) | 3 | 79,898 |
| [Three initial columns and the first repairs](verify_r2.py#L1268) | 2 | 40,103 |
| [Final repairs](verify_r2.py#L1170) | 5 | 480,175 |
| **Main total** | **19** | **1,010,619** |

The [donor selection checks](verify_r2.py#L1334) are separate from the refutations. See also the [constructive repair procedure](verify_r2.py#L1406) and the [public entry point](verify_r2.py#L1878). The remaining five proof files check the girth specialization, the cyclic pairing theorem, the linked third row and the repeated-basis theorem. The field and sharpness arguments have additional [integer identity checks](verify_r2.py#L695) and [quotient and incidence checks](verify_r2.py#L2484).

The driver regenerates every formula and checks its inventory. The certificates are compressed with zlib. Each line contains a derived clause, zero, then positive ordered hint indices. Input clauses are numbered starting at one. Derived clauses are appended in order. A checker assumes all literals of the proposed clause false. Each cited clause must then be unit until the last one is entirely false. Assigning the unit true preserves every model of the earlier formula satisfying the assumptions. Thus the conflict proves the proposed clause. The final empty clause proves unsatisfiability. No negative RAT hints, unexplained preprocessing, unverified solver status, external symmetry generator or floating-point calculation enters the proof. CaDiCaL 2.1.3 was used in discovery. Both proof readers use the actual regenerated axioms. The driver also challenges the readers with invalid inferences, forward references, missing conflicts and extra proof data. It requires the expected number of steps and a final contradiction. A failure raises an error and exits nonzero.

The main and supplementary results together use 1,057,490 derived clauses in 24 files. An optional [SHA-256 inventory](proofs_r2/SHA256SUMS) identifies this exact report, verifier, checker and proof set. From the track directory the command below checks file integrity.

    shasum -a 256 -c proofs_r2/SHA256SUMS

The verifier checks the subtotal at the end of the main proof and the full total after the supplementary results. The finite checks establish the stated Boolean and arithmetic claims. The correspondence between an arbitrary matroid counterexample and the formulas is the mathematical argument above. This is a computer-assisted proof with explicit finite certificates. It has not been formalized in a proof assistant.

**Using the construction.** The function **arrange(rows, rank)** in the verifier accepts five rows of hashable labels and a function giving the matroid rank of a tuple of labels. It returns five columns in the original row order. The rank oracle is assumed to describe a matroid and each supplied row must be a basis. In the shared-flat case it searches for a certified prefix, caching the ranks for each independent triple when needed. It then tests the 125 possible choices of a slot and one entry of each remaining row, and finds compatible permutations by lookup. Otherwise it uses the at-most-eight-move procedure. The choice of order when rows or entries tie is immaterial.

## Literature and scope as of 12 December 2026

[Kirchweger, Scheucher and Szeider, SAT 2022, §5.1 and Table 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol236-sat2022/LIPIcs.SAT.2022.4/LIPIcs.SAT.2022.4.pdf) report rank four and the rank-five case of girth at least four. We do not use their solver outcomes as premises. Previously solved classes include [paving matroids, Geelen and Humphries](https://www.math.uwaterloo.ca/~jfgeelen/Publications/RBC.pdf) and [strongly base-orderable matroids, Wild](https://doi.org/10.1006/aima.1994.1073). [Chow's reduction](https://timothychow.net/rotathree.pdf) and [Harvey, Király and Lau](https://www.cs.ubc.ca/~nickhar/papers/Chow/Chow.pdf) provide context for the dangers of unrestricted local repair.

[Ercan, arXiv:2612.11136, Theorem A](https://arxiv.org/abs/2612.11136) covers dimension $p$ in characteristic $p$, including characteristic five here. In [§8, Theorems 43–45](https://arxiv.org/pdf/2612.11136#page=41), Ercan discusses Bollen’s conditions, including the graphic version of the capacity inequality, and proves a completion result for spanning trees on six vertices. [Theorem 31](https://arxiv.org/pdf/2612.11136#page=33) treats two further rows placed irrevocably after $n-2$ identical vector bases. The repeated-basis result below uses two copies in rank five, an arbitrary third basis, and two final bases placed jointly.

[Ercan, Theorem 34](https://arxiv.org/pdf/2612.11136#page=35) gives a sharp projective-point bound for **one** last basis with independent column normals. The last section below studies **two** last bases placed jointly after three rows in rank five, and distinguishes an extra abstract element from an extra point in a fixed representation.

[Ercan, arXiv:2612.11180, Corollary 14.6](https://arxiv.org/pdf/2612.11180#page=67) includes regular matroids through rank 121. Neither field nor regularity is assumed in the main theorem. The search did not identify a prior proof covering every rank-five matroid. Priority remains unverified. The theorem makes no claim in higher rank. Its two-row completion step allows the last two bases to be placed jointly. Fully online play with irrevocable placement of each row is a different problem, with [field-dependent obstructions in odd rank](https://arxiv.org/abs/1312.5953).

## Supplementary results on stronger placement requirements

The square theorem above is complete without these results. Here we permit the first rows to be placed with limited information about later inputs. In particular we give a different route to a near solution in which the first three rows work uniformly for all later pairs of bases in a fixed ambient matroid.

## The two-row cyclic capacity theorem

Let $M$ be a rank-five matroid and let $A,B$ be any two bases. Treat repeated elements as separate parallel copies. There is a cyclic ordering of five pairs $P_i$, each having one occurrence from each basis and using every occurrence once, with the following properties. Indices are modulo five.

1. $r(P_i\cup P_{i+1})=4$ and $r(P_i\cup P_{i+1}\cup P_{i+2})=5$.
2. There is no rank-two flat $L$ in $M$ with $r(P_i\cup L)\le3$ for all five $i$.
3. For **every** $X$ in this matroid,
   $$\sum_i\big(r(P_i\cup X)-2\big)\ge 3r(X).$$

This quantifies over any given ambient matroid. The pairing may depend on the ambient matroid. The assertion does not require the same pairing to handle all future extensions of the restriction to $A\cup B$.

### Why these are the right tests

Call a pairing cyclic if it admits the order in 1. In a cyclic pairing every pair is independent. Any two indexed pairs lie in some consecutive triple, so their union has rank at least three. Every four contain a consecutive triple. Among any three indices there are cyclic neighbors.

Put $s=r(X)$ and $q_i(X)=r(P_i\cup X)-2$, the rank of $X$ in the contraction by $P_i$. The sum in 3 is the available capacity. It is necessary if three further copies of any basis of the ambient matroid are to be placed. Indeed, extend a basis of $X$ to a basis of $M$ and use three copies. Column $i$ can receive at most $q_i(X)$ members from the copies of $X$.

Here is the proof that 1 and 2 give 3.

* For $s=0,5$ the assertion follows directly. For $s=1$, a point in the closure of both of two neighboring pairs would make their joint rank at most three by submodularity. At most two terms are zero.
* For $s=2$, if some $q_i(X)=0$ then $\operatorname{cl} X=\operatorname{cl} P_i$. Its two neighbors contribute two each and each other column contributes at least one. Otherwise every term is at least one and 2 guarantees a two.
* For $s=3$, every term is at least one. A term of one means $P_i\subseteq\operatorname{cl}X$, so two neighboring terms cannot both be one. If there are two ones, the index between them on the shorter arc contributes three by 1. Hence the sum is at least nine even in this case.
* For $s=4$, each term is at least two. A two requires $P_i\subseteq\operatorname{cl}X$, possible for at most three pairs. This gives at least twelve.

Thus for cyclic pairings the rank-two test is exactly the missing capacity condition.

### The geometric reduction to just ten labels

Throughout, $+$ between sets denotes union, and a single point can stand for its singleton. Suppose the result fails. Every cyclic pairing then has a flat $L$ as in the negation of 2. Call such pairings active. Other pairings need not be marked active. We record two implications that use the ambient matroid but mention only the ranks of labelled subsets of $A+B$ in the eventual formula.

For an active pairing, $r(P_i+L)=3$ for every $i$. Equality to two would force $P_i$ to span $L$ and violate the test on a neighbor. Moreover
$$
r(P_i+P_j+L)=4 \quad(i\ne j).
$$
The upper bound follows from submodularity. If the rank were at most three, adding any third pair could raise it by at most one, since $L$ is already present. A consecutive triple containing $i,j$ gives a contradiction. Consequently, whenever $r(P_i+P_j)=4$, the flat $H_{ij}=\operatorname{cl}(P_i+P_j)$ contains $L$. In $M/L$ each $P_i$ spans a single nonloop direction and these five directions are pairwise distinct.

**First implication.** If $y\in P_i$ and $r(P_j+y)\le 2$ for $j\ne i$, then $y\in L$. Otherwise $y$ in the contraction would witness equal directions for $i$ and $j$. For any other two pairs $P_c,P_d$ of joint rank four this implies $r(P_c+P_d+y)\le4$. The checker uses only $c,d$ outside $\{i,j\}$.

**Second implication.** Take two active pairings differing by exchanging the two $B$ entries at indices $i,j$. Let the three unchanged pairs have indices $a,b,c$. Suppose their three two-pair unions have rank four and the three pairs together span rank five. Then their three hyperplanes $H_{ab},H_{bc},H_{ca}$ have intersection of rank at most two. Indeed $H_{ab}\ne H_{bc}$ so the first two meet in rank at most three. Their intersection contains $P_b$, which is not contained in $H_{ca}$. Intersecting with $H_{ca}$ therefore drops the rank again. The intersection contains both witnessing rank-two flats, so these flats are equal. Denote the common flat by $L$.

In $M/L$, if there is a nonloop among the two swapped positions of row $A$ and also a nonloop among the two of $B$, those two nonloops are paired in one layout and separated in the other. The first requires them to be parallel and the second requires different directions, a contradiction. So the two $A$ entries or the two $B$ entries are both in $L$. They are independent since they belong to the same basis. For one of those two labelled two-sets $Z$ it follows that $r(Z+P_k)\le3$ for every $k$ of the first matching.

Neither implication inserts fictitious points of intersection. The common flat in the second implication is forced by actual witnesses in one fixed matroid. This is essential in a nonrepresentable matroid.

### Finite proof

Label $A$ by $0,\ldots,4$ and $B$ by $5,\ldots,9$. After relabelling $B$ we may require that $A-a_i+b_i$ is a basis for every $i$. To see this, join $b\in B$ to every $a\in A$ replaceable by $b$. The fundamental circuit in $A+b$ consists of $b$ and just these neighbors. Thus any $B'\subseteq B$ is spanned by its neighbor set, which has size at least $|B'|$ by independence. Hall's marriage theorem gives the labelling. A two-element circuit works identically. No reverse exchange and no simultaneous exchange are assumed.

The verifier generates a Boolean formula as follows.

* For a subset $S$ of the ten labels, $R(S,k)$ means $r(S)\ge k$. Bounds forced by the two independent rows and by cardinality and rank are constants. The constraints express nested thresholds, rank monotonicity and growth by at most one. For $|S|>k$ and $R(S,k)$ true, some one-element deletion retains rank at least $k$, by taking an independent $k$-subset. The submodular square is
  $$R(S,k)\land R(S-x-y,k-1)\Longrightarrow R(S-x,k)\lor R(S-y,k).$$
  It follows from $r(S-x)+r(S-y)\ge r(S)+r(S-x-y)$. Only necessary clauses are needed.
* There are $120$ matchings $p$, with $P_i=\{a_i,b_{p(i)}\}$. A bit $t_p$ must hold if at least one cyclic order satisfies 1. Among the $120$ orders, fixing index zero first removes rotations and comparing the second and last removes reversal, leaving twelve orders. These operations preserve 1.
* The two implications above are imposed on true bits. For the second, each exchange of two positions need be considered in only one lexicographic orientation because both matchings are active. A conjunction for each of the two choices of $Z$ tests all five inequalities. The verifier gives both directions of every auxiliary gate.
* A counterexample can set **exactly** its cyclic matchings active. No soundness claim is needed for artificial assignments of additional true bits.

There are 2,621 variables including the true constant and 43,571 clauses. The ordered unit-propagation certificate in [cyclic.z](proofs_r2/cyclic.z) derives a contradiction in 13,847 steps. A genuine counterexample would satisfy every clause, so this proves 1 and 2, and the preceding argument proves 3.

## The linked third row

**Lemma.** Fix any cyclic pairing as above. It suffices that property 2 hold for flats spanned by two elements of the incoming basis $C$. There is an arrangement of $C$ into independent triples $F_i=P_i+c_i$ with the following three properties.

* Any two triples jointly have rank at least four.
* There is a cycle through the five triples in which consecutive triples jointly have rank five. This order may differ from the original pair order.
* No nonloop lies in the closures of all five triples.

Call an arrangement with independent triples satisfying the first two bullets linked. Among any three triples in such an arrangement, two span the whole matroid because a five-cycle has no independent set of size three.

**Proof.** Compress each two-point set $P_i$ to one label of weight two. Keep the five entries of $C$ as labels of weight one. For any label set, use the actual rank of the union of the indicated sets. This function is monotone and submodular because the blocks are disjoint sets of occurrences. Even if two occurrences are parallel, they retain their different labels. No contraction of all ten entries of the first rows is taken.

First normalize the labels of $C$ so that $r(P_i+c_i)=3$ for the identity assignment. The bipartite graph of allowed choices has minimum degree at least three on both sides. A pair spans at most two members of a basis, and a member can belong to at most two pair closures because consecutive pairs are disjoint in rank. Any set of one to three columns therefore has at least as many neighbors. A set of four or five columns meets the neighborhood of every basis element. Hall's theorem proves the normalization, which imposes no subsequent commitment.

Suppose that every linked arrangement has a common nonloop $x$. We have two rules within an arrangement and two between arrangements.

1. For some $m$, $x$ is outside the closure of $C-c_m$. This follows from the fundamental circuit of $x$ with respect to $C$, or just deletion of $x$ if $x\in C$. For this $m$ every $F_i+(C-c_m)$ has rank five.
2. If $F_i,F_j$ have union rank five, the intersection of their closures has rank at most one by submodularity. Any $c_a$ in both closures is parallel to $x$ and hence in every triple closure.
3. Two linked arrangements that differ by exchanging $c$ entries at positions $i,j$ retain three triples. Some two of these jointly span rank five. Thus the two common points are parallel, and we can use the same $x$ for both. If the two versions of $F_i$ have union rank four, their closures intersect in rank at most two, and both contain $P_i$. Hence $x\in\operatorname{cl} P_i$. In particular $r(P_i+F_k)\le4$ for each unchanged $k$. The same implication holds for $j$.
4. If both changed triples have rank-four union with their respective replacements, $x$ belongs to both pair closures, forcing $r(P_i+P_j)\le3$.

The formula is in [verify_r2.py](verify_r2.py), functions `contracted_table` and `three_rows`. The rank bits have the same meaning as before. Forced lower bounds are the number of ordinary elements and the cyclic bounds on the selected blocks. Two blocks have rank at least three, with four for cyclic neighbors. Three have rank at least four, with five for consecutive triples. Four or five span. The upper bound is the total weight capped at five. Each marginal gain is at most the label's weight. The additional submodular clauses have the form
$$
R(S,k)\land R(S-x-y,k-1-u-v)
\ \Longrightarrow\ R(S-x,k-u)\lor R(S-y,k-v),
\qquad u,v\in\{0,1\}.
$$
If both conclusions fail, the sum of the two deletion ranks is at most $2k-2-u-v$, less than the lower bound $2k-1-u-v$ from submodularity. The clauses with $u+v>0$ are used for two weight-two labels. For each pair of ordinary labels some block combined with them must have rank four by the rank-two test. Then come the normalized independent triples.

For every permutation, an exact Boolean gate recognizes the linked property using all twelve possible cycle orders. Rules 1 and 2 are conditional on this gate. Rules 3 and 4 are conditional on both gates in a transposition. The two cycles may differ. No rank test on the unknown common point is assumed to be decidable from the compressed labels. Only the displayed consequences of its existence are used.

One last normalization uses the ten bits $[r(F_i+F_j)=5]$ of the identity placement on unordered pairs in lexicographic order. Simultaneously rotate or reflect the pair labels and the normalized $C$ labels so this bit string is lexicographically least under the ten dihedral symmetries. Each preserves the cyclic conditions and the placement of $c_i$ on $P_i$. The verifier compares the string with all nine other images by the equal-prefix comparison proved in the two-row lemma.

The 2,892 variables and 43,229 clauses are refuted by 18,372 checked steps in [the third-row certificate](proofs_r2/linked.z). This proves the lemma.

## Four full bases and a fifth independent four-set, with a choice of exceptional position

**Theorem.** For any five bases of any rank-five matroid, there is a placement of the first three rows such that for at least four choices of exceptional column $k$, the remaining two rows can be placed with all other columns bases and column $k$ of rank at least four. The four choices can be made available before the last two bases are specified, provided the ambient matroid is fixed. In the exceptional column, if a deletion is needed it can be made in one of the last two rows. All 25 entries are arranged, and 24 can always be retained independently in their columns.

**Proof.** Apply the preceding two results and use the new cycle on the triples. Write $q_i(X)=r(F_i+X)-3$, $s=r(X)$. For any two triples submodularity gives
$$
q_i(X)+q_j(X)\ge s + r(F_i+F_j)-6.
$$
This is at least $s-1$ on the cycle edges, and at least $s-2$ otherwise. We also have $\max(0,s-3)\le q_i(X)\le\min(2,s)$. No positive-rank set has all gains zero.

Here are all ways $\sum_i q_i(X)<2s$ can occur, with entries sorted. Each misses by exactly one.

| $s$ | Gains |
| --- | --- |
| 1 | $0,0,0,0,1$ |
| 2 | $0,0,1,1,1$ |
| 3 | $1,1,1,1,1$ |

For rank two, zeros cannot be neighbors and there are at most two. For rank three, if a zero occurs its two neighbors are twos and the rest are positive because two triples cannot share a rank-three closure. Otherwise five ones is the only shortage. For rank four the gains are positive and two ones cannot be neighbors, giving at least eight. Ranks zero and five give equality.

All rank-one failures involve a single parallel class. Two independent failing points would both be in three or more of the closures, including a neighboring pair whose intersection has rank at most one. Choose $k$ among the four positions with zero gain on that class, or arbitrarily if there is no such class.

At this one position replace the rank-two quotient by
$$
\widehat q(X)=\min\{2,r(X),1+q_k(X)\}.
$$
This is a rank-two matroid quotient of $M$. For completeness, $r-q_k$ is nonnegative and nondecreasing by the quotient property. Before truncating at two, the displayed rank equals $r$ when $r-q_k\le 1$ and equals $1+q_k$ when $r-q_k\ge 1$. For a one-element addition its increment is the increment of $r$ if the initial difference is zero, and that of $q_k$ if the initial difference is at least one. These are unit or zero gains and never exceed the original gain. They diminish on larger sets, including across the switch because the later $q_k$ gain is bounded by the later $r$ gain. Truncation preserves these properties. The empty set has rank zero and a basis has rank two. This proves the claim without any representability assumption.

The change never decreases a gain. At every failure of rank two or three the gain at *every* position is at most one, so the change adds one. It also adds one to every rank-one failure by choice of $k$. Thus the five rank-two quotients now satisfy (C) on the entire ambient matroid. Apply the two-row lemma to the two specified final bases, taking labelled parallel copies if necessary. Its proof uses only that the ranks are rank-two quotients spanned by both bases, so it applies to the replaced quotient as well. If a pair $d,e$ is accepted there, $\widehat q(d,e)=2$ implies $q_k(d,e)\ge1$. The original exceptional triple therefore extends by at least one of the two entries, as required.

The one-column change is a proof of an exact packing statement. A pair accepted by $\widehat q$ can be dependent in $q_k$. Treating the five resulting columns as bases of the original matroid without checking this last rank would be an error.

## Two rows equal up to parallelism

Suppose two rows are copies of one basis $D$. There is a placement with any third basis $C$ that has full capacity in every rank-preserving matroid extension. In particular this solves all square instances with such two rows.

Index $D,C$ by the matching used in the two-row proof so that $c_j$ is outside the coordinate hyperplane $H_j=\operatorname{cl}(D-d_j)$. Use both copies of $D$ in the five triples
$$
 F_i=\{d_i,d_{i+1},c_{i+2}\}
$$
where a cyclic order of the matched labels is still to be chosen. Parallel copies are implicit. Write $P_i=\{d_i,d_{i+1}\}$ for the coordinate pair. Each $F_i$ is independent. Also $F_i+P_{i-2}$ has rank five by the pivot at $i+2$. Thus nonconsecutive triples jointly span. Consecutive triples have union rank at least four, since $c_{i+3}$ is outside the span of $d_i,d_{i+1},d_{i+2}$.

The linked-layout analysis rules out rank-four failures and leaves only three possibilities, with the extra possibility of a point in all five closures if the common-point condition has not yet been proved. A rank-three failure must have five gains of one. In the contraction by its rank-three flat, the $d$ entries span rank two and cyclic neighbors are parallel unless a loop occurs. At least two loops are necessary to separate different directions around the cycle. There are either two nonloops separated by gaps of sizes one and two, or three nonloops in runs of one and two. In the former case the nonloop after the shorter gap, and in the latter case the isolated nonloop, has a direction occurring once and at least one of its two predecessors is a nonloop. Call this index $j$. All the other $d$ entries and the contracted flat lie in $H_j$, since together they have rank four. But $F_{j-2}$ has a nonloop from the other direction and $c_j$ outside $H_j$, a contradiction.

For a rank-one failure a nonloop $x$ belongs to four triple closures, say $F_0,F_1,F_2,F_3$ after rotation. For a rank-two failure a rank-two flat $L$ belongs to the closures of two consecutive triples, say $F_0,F_1$, and all the other gains are one. Both cases force the same pattern.
$$
 r(F_0+F_1)=r(F_1+F_2)=4,
 \qquad c_2\notin H_3\cup H_4,\quad c_3\notin H_4\cup H_0,\quad c_4\notin H_0. \tag{R}
$$

For the point case $x$ is outside $P_0,P_1,P_3$ in the sense of closure, by the rank-five unions with $F_2,F_3,F_0$ respectively. For any $i$ where $x$ is outside $\operatorname{cl} P_i$ and inside $\operatorname{cl} F_i$, the sets $P_i+x$ and $F_i$ have the same closure. Therefore $x$ is outside $H_2,H_3,H_0$ by the pivots of $c_2,c_3,c_0$. This puts it outside $\operatorname{cl}P_2$ as well, hence outside $H_4$ by $c_4$. The same closure equalities now imply every nonmembership in (R). The first two rank equalities hold since neighboring triples in question share both $x$ and their common coordinate point, which are independent.

For the line case $L$ is the whole intersection of the first two closures, of rank two by submodularity, and contains $d_1$. It differs from $\operatorname{cl}P_0$ and $\operatorname{cl}P_1$ because $F_2,F_3$ give full gains on those respective pairs. Choose $x\in L$ outside the closure of $d_1$. As before $P_0+x$ and $P_1+x$ span $F_0,F_1$ respectively, so $x$ is outside $H_2,H_3$. First, $L+P_3$ has rank four because $F_0+P_3$ is independent and $L$ is a rank-two flat inside $\operatorname{cl}F_0$. Since $L+F_3$ has rank four too, $c_0\in\operatorname{cl}(L+P_3)$. The pivot $c_0\notin H_0$ then implies $x\notin H_0$, since $d_1,d_3,d_4$ are all in $H_0$ and $L$ is spanned by $d_1,x$.

Now $L+P_2$ has rank four because $x\notin H_0$ and $d_1,d_2,d_3$ are independent in $H_0$. Since $L+F_2$ has rank four, $c_4\in\operatorname{cl}(L+P_2)$. Its pivot implies $x\notin H_4$ in the same way. Also $d_1,d_2,d_3,c_4$ span $L+P_2$ since $c_4$ escapes $H_4$. Therefore $c_4\notin H_0$, as otherwise their closure could not contain $x$. Finally $\operatorname{cl}(L+P_2)$ contains both $F_1$ and $F_2$, giving their joint rank four. The requirements on $c_2,c_3$ again follow from the first two closure equalities.

As a cross-check, **audit_repeat** treats $x$ as an eleventh label. Besides the pivots, it imposes $r(F_i+x)\le3$ for $0\le i<4$ in the point case. In the line case it imposes $r(d_1+x)=2$, $r(F_i+d_1+x)\le3$ for $i=0,1$ and $r(F_i+d_1+x)\le4$ otherwise. Negating any one of the seven required conditions in (R), using upper bounds for the two equalities, gives a contradiction by direct unit propagation on the rank-table clauses. All fourteen tests are checked without a solver.

The verifier uses the same ten-label rank formula as in the two-row proof. It considers all 24 directed cyclic orders, fixing just the first label, and assumes each has a rotation satisfying the five nonmemberships and the two upper rank bounds in (R). These necessary clauses have 1,421 variables and 23,315 clauses. The [repeat certificate](proofs_r2/repeat.z) refutes them in 1,493 steps. Consequently one directed cycle avoids every failure. This argument uses only the ten-label ranks, even if the alleged offending point or flat is external.

## Exact theorem for all fields in dimension five

**Theorem.** Over every field $K$, five bases of $K^5$ admit five disjoint transversal bases. The first three rows can be placed individually and irrevocably on arrival, and the final two together. Once the first three have been placed, adjoining at most two particular projective points guarantees completion by any two bases in **any rank-preserving matroid extension** of that augmented restriction.

In particular the conclusion allows arbitrary field extensions for the last two rows. Characteristic five itself was already covered by [Ercan's Theorem A](https://arxiv.org/abs/2612.11136). The proof below treats that characteristic independently. The final two-row step is the completion lemma proved here. The determinant argument is only for the first three rows.

### A test on five pairs

Fix coordinates and a volume form. For a list of five bivectors $P_i=u_i\wedge v_i$, put
$$
n_{jk}(x)=\det[u_j,v_j,u_k,v_k,x],\qquad
I_{i;jk;lm}(P)=n_{jk}(u_i)n_{lm}(v_i)-n_{jk}(v_i)n_{lm}(u_i).
$$
Here $i,j,k,l,m$ are distinct. These expressions are linear in each bivector. There are fifteen tests up to sign, ordered lexicographically by the five indices with $j<k,l<m,j<l$. Index them starting at zero. Put $J=(I_0,I_1,I_2,I_3,I_4,I_7)$, a row vector.

For $c\in V=K^5$, $*(P_i\wedge c)$ denotes the alternating form on $V$ sending $(x,y)$ to $\det[u_i,v_i,c,x,y]$. This is a bivector of $V^*$. It is zero for a dependent triple, otherwise it is a nonzero exterior product of two covectors annihilating the triple. To see the latter, extend the triple to a basis. In its dual coordinates the form is a nonzero multiple of the product of the last two coordinate forms.

**Why the test suffices at the third row.** Let $Y_i=*(P_i\wedge c_i)$, and suppose $I_{i;jk;lm}(Y)\ne0$, now computed in the dual coordinates. All triples $F_a$ are independent. The four covectors forming $Y_j,Y_k$ are independent, and likewise for $Y_l,Y_m$. Their two one-dimensional common kernels are spanned respectively by nonzero vectors $x,y$ in the intersections of the corresponding triple spans. Indeed $n_{jk}$ on the dual space is a nonzero functional annihilating the four covectors and defines $x$ under the double-dual identification. The last nonzero two-by-two determinant says exactly $r(F_i+x+y)=5$.

Adjoin $x,y$ if absent. In any rank-preserving matroid extension, $F_j+F_k$ still spans rank five, and the two closures still contain $x$. Applying submodularity to the closures of $X+F_j$ and $X+F_k$ yields
$$
q_j(X)+q_k(X)\ \ge\ r(X+x)-1
 =r(X)-[x\in\operatorname{cl}X].
$$
The second pair gives the analogous inequality for $y$. The term $q_i(X)$ is at least the sum of the two bracketed indicators, since $x,y$ are independent modulo $F_i$. This gives the full condition (C) for every $X$. All that remains for the theorem is to produce a nonzero test.

### Transferring a test through one arriving basis

For a fixed list $P$ of pairs and incoming basis $C=(c_0,\ldots,c_4)$, write
$$
Y(p)_i=*(P_i\wedge c_{p(i)}).
$$
We verify two integral identities by a finite coefficient calculation.
$$
(I_0,\ldots,I_{14})(P)=J(P)R,\qquad
\sum_{p\in S_5}\operatorname{sgn}(p)J(Y(p)) = \det(C) J(P)T,
$$
where
$$
T=\begin{pmatrix}
 2&-4&0&0&4&-4\\
 4&-2&0&-4&0&-4\\
 4&0&2&0&-4&0\\
 4&-4&4&-2&0&0\\
 4&-4&-4&0&2&-4\\
 -4&-4&-4&4&4&-2
\end{pmatrix},\qquad T^2=20\,\mathrm{Id}_6.
$$
The $6\times15$ matrix $R$ is given explicitly as `EXTEND` in the verifier.

Here is the complete coefficient argument. The alternating sum is multilinear and alternating in $C$, so it is enough to take $C$ to be the coordinate basis. The identities are multilinear in the five $P_i$, so it suffices to substitute five increasing coordinate pairs. Each coordinate must occur exactly twice for a nonzero product of two determinants on the input side. If it occurs $m$ times, any nonzero list of dual pairs has this coordinate $5-m-1=4-m$ times, again requiring $m=2$. This leaves 2,040 of the $10^5$ tuples. In a coordinate determinant use its permutation sign, or zero for a repeat. The dual of an ordered coordinate triple is its increasing complementary pair multiplied by the sign of the concatenation. The checker verifies both identities on every surviving tuple and multiplies out $T^2$. No division was used. In characteristics other than two and five, $J(P)\ne0$ therefore suffices. In characteristic five, $J(P)T\ne0$ suffices.

**Characteristic two.** For any nonzero input test, relabel to put its pattern at $0;12;34$. Use the incoming basis for coordinates. This coordinate change preserves nonvanishing because the determinant changes by a nonzero scalar and dualization by an invertible map and a scalar. Write $p_{uv}$ for the coordinate minor of $P_0$ on $u,v$, and put $a_u=n_{12}(c_u), b_v=n_{34}(c_v)$. For any disjoint two-sets $U,W$ of coordinate labels, assign the leftover label to position zero and sum the output test $I_{0;12;34}$ over the four orders of $U$ on $1,2$ and $W$ on $3,4$. In characteristic two the sum is
$$
\sum_{u\in U,\ v\in W} p_{uv} a_u b_v.
$$
The checker verifies this third identity by the same multilinearity and weight count. On the right each contributing coordinate is used twice, once in each determinant with the missing coordinates supplied by $P_0$. Checking $U=\{1,2\},W=\{3,4\}$ suffices by coordinate permutations. Signs disappear modulo two.

If every output vanished, the off-diagonal array $A_{uv}=p_{uv}a_u b_v$ would have every disjoint two-by-two rectangle sum zero. For rows $u,u'$ the difference $A_{uv}-A_{u'v}$ is then constant for $v$ outside those rows. The differences add consistently around any triple of rows by choosing a column outside the triple. Hence $A_{uv}=r_u+s_v$ off the diagonal, for example by taking row differences against a reference row and subtracting them from each column. The total off-diagonal sum is zero since each term appears four times. But that sum is $P_0(n_{12},n_{34})=I_{0;12;34}(P)\ne0$. Thus in characteristic two a nonzero input test again suffices. This argument covers infinite and nonprime fields of characteristic two.

### Choosing the second row in characteristics other than five

Use the first basis $A$ for coordinates. Write the second basis as an invertible matrix $B$, and let $G=B^{-1}$. On ordered pairs of two-sets define the normalized complementary minors
$$
W_{R,U}=\det B[R,U]\,\det G[U,R]
=\frac{(-1)^{\sum R+\sum U}\det B[R,U]\det B[R^c,U^c]}{\det B}.
$$
The second identity follows by permuting rows and columns to put the selected two first, then using block elimination on the complementary block. Multiplying out gives a polynomial identity, so the formula extends from an invertible symbolic block to every invertible $B$. Each row and column of $W$ sums to one by Laplace expansion. Put $t_{iu}=B_{iu}G_{ui}$. For $R=\{i,j\}$ one also has
$$
\sum_{U\ni u} W_{R,U}=t_{iu}+t_{ju}.
$$
Expand the two-by-two products with the other column $v$ summed over all five labels. The $v=u$ term vanishes, and $BG=\mathrm{Id}$ gives the formula.

For a placement $P_i=e_i\wedge B_{p(i)}$ the test divided by $\operatorname{sgn}(p)\det B$ is
$$
 W_{\{l,m\},\{p(j),p(k)\}}-W_{\{j,k\},\{p(l),p(m)\}}. \tag{W}
$$
This is expansion along the coordinate vectors in the two products. As an independent sign check, each surviving monomial of $B$ uses each row and column once since the coordinate vectors use each coordinate once. The verifier compares coefficients for all $120^2\cdot 15$ choices of placement, determinant monomial and test.

If every placement fails all input tests, (W) gives equality between each two entries of $W$ whose row labels are disjoint and whose column labels are disjoint. This graph on 100 positions is connected, as checked by breadth-first reachability. Thus $W$ is constant. In characteristic two this contradicts the row sum. Outside characteristics two and five its entries must be $1/10$. The preceding sum for $t$ gives $t_{iu}=1/5$ for all $i,u$, by comparing row pairs. In particular every entry of $B,G$ is nonzero.

Fix two rows $i,j$ and put $z_u=B_{iu}/B_{ju}$. Expansion gives
$$
1/10=(2-z_u/z_v-z_v/z_u)/25 \quad(u\ne v).
$$
All $z_u$ must be distinct, since equality of two would give zero. With $v$ fixed the other four ratios satisfy the same nonzero quadratic, impossible over a field. We have proved existence of a second placement with a nonzero test without using the third basis.

### The singular transfer in characteristic five

For completeness the following argument establishes the same three-row procedure in characteristic five. It does not divide by $5$, and does not invoke a solver claim about fields.

Suppose $J(P)T=0$ for every placement of $B$. Use (W) to express the fifteen normalized test values $b(p)$ as differences of entries of a formal $10\times10$ array $W$. Every placement must satisfy the linear equations
$$
 b(p)=b(p)_{\rm piv} R, \qquad b(p)_{\rm piv}T=0
$$
where the pivot indices are $0,1,2,3,4,7$. The verifier constructs all $120\cdot21$ rows over $\mathbb F_5$ and eliminates them, giving rank 92. The 25 arrays $[h\in R']+[k\in U]$, with $h,k\in\{0,\ldots,4\}$, lie in the kernel and have span of dimension eight. The same row operations work over any field of characteristic five. Therefore
$$
 W_{ij,uv}=\alpha_i+\alpha_j+\beta_u+\beta_v,
 \qquad \sum_i\alpha_i=\sum_u\beta_u=-1 .
$$
Here $ij,uv$ denote two-sets. The sums agree on the generators, and the row and column sums give $4\sum\beta=4\sum\alpha=1$. The preceding two-row identity for $t$ now gives $t_{iu}=2-\alpha_i-\beta_u$.

**No value of $\alpha$ can occur three times.** Otherwise restrict to three such rows. On them let $t_u$ be the common entry in column $u$ of $t$. Then for each pair of those rows and $u\ne v$,
$$
 W_{ij,uv}=4-t_u-t_v.
$$
If $t_u=0$, at least two of the three rows have zero in column $u$ of $B$ or at least two have zero in column $u$ of $G^{\mathsf T}$. Their minors force $W_{ij,uv}=0$ for all $v\ne u$, hence all four other $t_v=4$.

For any two columns $u,v$ with $t_ut_v\ne0$, consider the three ratios $z_i=B_{iu}/B_{iv}$ on the equal rows. Each row pair satisfies
$$
 4-t_u-t_v=t_ut_v(2-z_i/z_j-z_j/z_i).
$$
If the left side is nonzero, the three ratios are distinct and their pairwise quotients have a common sum with their inverses. Fixing one of the three ratios, the other two relative to it must be the two distinct inverse roots $z,z^{-1}$ of a quadratic. Their quotient $z^2$ must be one of the same roots. Since $z\ne1$, $z^3=1$ and $z+z^{-1}=-1$. Thus either $t_u+t_v=4$ or $t_u+t_v+3t_ut_v=4$. Two entries $4,4$ satisfy neither, excluding the zero case above.

Fix $t_u$. The other four values have at most two possibilities from the two equations. The second equation cannot be an identity in $t_v$ since $t_u=4$ and $1+3t_u=0$ cannot hold together. Thus some value $a$ repeats. If $a=2$, all entries belong to $\{1,2\}$, and their sum one forces exactly one two, impossible. Otherwise $3a^2+2a-4=0$, which has no root in the prime field. All entries now belong to $\{a,4-a\}$. If $k$ of them equal $a$, their sum is $(2k-5)a+4(5-k)$. To be one this requires $k=0$ or $5$, and either gives zero. This contradiction proves the assertion. Transposing $B$ gives the same conclusion for $\beta$.

**A rank bound on the pair sums.** For fixed rows $i,j$ form the symmetric five-by-five matrix whose off-diagonal entries are $W_{ij,uv}$ and whose diagonal is zero. Its rank is at most four. Each determinant factor is a difference of two rank-one matrices in the indices $u,v$, and entrywise multiplication gives four rank-one terms. Write $z=(\alpha_i+\alpha_j)/2$, $r_u=z+\beta_u$. The matrix is
$$r\mathbf1^{\mathsf T}+\mathbf1 r^{\mathsf T}-2\operatorname{diag}(r).$$
For $G_0(Z)=\prod_u(Z+\beta_u)$ its determinant is $(-2)^5(G_0(z)-G_0'(z))$. Indeed, factor the diagonal part over the rational function field in $Z$ and use $\det(1+UV)=\det(1+VU)$ on the remaining rank-two update. The two-by-two determinant is $(1-5/2)^2-(\sum r_u)(\sum 1/r_u)/4$ with $\sum r_u=-1$ in characteristic five. Clearing denominators proves the polynomial formula at zeros too. Consequently all pair means of $\alpha$ are roots of a monic degree-five polynomial with fourth coefficient $-1$. There are at most five distinct means, and if there are five their sum must be one.

The following elementary enumeration now finishes the contradiction. A common shift of all $\alpha$ offset by the opposite shift of $\beta$ is harmless. It preserves their sums and all tests, including the sum of five distinct means.

* If the five $\alpha$ are distinct, a pair sum occurs at most twice, on disjoint pairs. Thus there are five sums, each twice. The sum of the five distinct means is one quarter of the sum of the ten pair sums, namely $\sum\alpha=-1$, impossible.
* For four distinct values shift to $0,0,a,b,c$. The possible sums are $0,a,b,c,a+b,a+c,b+c$. To have at most five distinct sums requires both a pair adding to zero and a pair adding to the remaining nonzero member. Each kind of coincidence can occur at most once in odd characteristic. After a permutation the nonzero values are $a,-a,2a$. The five sums are the five prime-field multiples of $a$, with sum zero, again impossible.
* The remaining multiplicities are $2,2,1$. Shift to $0,0,a,a,b$ with $2a+b=-1$. The sums $0,a,b,2a,a+b$, if distinct, give means adding to $2a+b=-1$. Thus $b=2a$ or $a+b=0$. Shifting and exchanging the two repeated values if necessary, the list becomes $0,0,1,1,2$.

The same classification applies to $\beta$, with a possible translation $d$ since $\alpha$ has already been normalized. For the unshifted list $0,0,1,1,2$ the polynomial $G_0-G_0'$ takes the values $0,2,3,1,0$ on $0,1,2,3,4$. The four distinct means of $\alpha$ are $0,1,3,4$. All four translated values would have to be roots of the unshifted polynomial. If $d$ is in the prime field, only two roots there are available. Otherwise they are four roots outside the prime field in addition to the two already found. Both alternatives are impossible. This proves existence of a placement with $J(P)T\ne0$ and completes the theorem.

## Sharpness of the two projective points

This section concerns a stronger question than the square theorem. After fixing the first three rows as five independent triples $F_i$, we may adjoin some extra points to their rank-five restriction. The extra points take no cells. We ask whether **every rank-preserving matroid extension** of the resulting matroid permits **every pair** of later bases to complete these same triples. Throughout this section call this property universal completion. Later matroid extensions may be nonrepresentable.

**Theorem.** Two extra projective points in the field theorem are best possible. Over every infinite field there are three vector bases for which every placement needs two such points for universal completion. We give an explicit rational example in which every placement works with two. For its underlying uniform matroid a single suitably chosen abstract matroid element suffices for every fixed placement, with the choice allowed to depend on the placement. With zero extra points every placement fails this stronger requirement.

### A criterion entirely on the initial labels

Let $r$ be the rank on the known labels, including any extra points. Universal completion holds if and only if
$$
              \sum_{i=0}^4 p(F_i)\ge 3k
              \quad\text{for every quotient rank }p\text{ of }r
              \text{ of rank }k.                                  \tag{Q}
$$

Indeed, in an extension take any test set $X$ and contract it. The resulting rank $p$ on the known labels is a quotient of rank $k=5-r(X)$, since the known labels already span. Thus (Q) gives (C) throughout the extension. Conversely every such quotient can be tested by a set of new elements. Put $s=5-k$ and adjoin a disjoint set $S$ of size $s$. For old $A$ and $J\subseteq S$ set
$$
              R(A+J)=\min\{r(A)+|J|,\ p(A)+s\}.
$$
Here $r-p$ is nondecreasing from zero to $s$. Thus $R$ restricts to $r$, has rank five, and $R(A+S)=p(A)+s$. For clarity, if $r(A)-p(A)+|J|<s$ the gain from adding an old element is its $r$ gain and a new one gives one. Otherwise the gains are the $p$ gain and zero. These increments diminish, also across the switch because each $p$ gain is bounded by the corresponding $r$ gain. This proves the rank axioms. The verifier checks the possible increments for all six values of $s$. A violation of (Q) now gives a violation of (C) on $S$, so two copies of any basis extending $S$ are an adverse pair.

One useful instance is a rank-two quotient. Choose a loop set $L$ and partition the other elements into at least two nonempty classes. Count the classes met, capped at two. This defines a rank-two matroid by diminishing returns. It is a quotient of $r$ if $L$ and each union of $L$ with a single class are $r$-flats. In fact whenever this rank increases, the new element lies outside the corresponding flat containing the old set, so the original rank also increases.

### One abstract element for a uniform prefix

Consider the uniform rank-five matroid on fifteen labels, with any placement as five disjoint triples. With no extra elements, take the five triples themselves as the five classes in the rank-two construction, with no loops. Each triple is a flat. All five gains in (Q) are one, so $5<6$. The verifier constructs the resulting eighteen-element extension, checks every rank axiom, and checks a basis consisting of the three new elements and one element from each of the first two triples. Two copies cannot complete this prefix.

Now choose different $u,v\in F_0$ and add an abstract element $x$. Mark the five sets
$$
                 F_0,\ F_1,\ F_2,\ F_3+u,\ F_4+v .
$$
For old $A$ keep its original rank and set
$$
          r(A+x)=\min(5,\ |A|+[A\text{ contains no marked set}]).
$$
This is a matroid. Its increments are zero or one and the increment of $x$ diminishes. For the remaining submodular squares consider adding two distinct old elements to $A+x$. A failure would require both additions separately to give zero but their union to increase rank. Necessarily $|A|\le3$ and $A$ contains no marked set. Each new element must therefore separately complete a different marked set. The union of any two marked sets has size at least six, whereas $A$ and the two additions have size at most five. This is impossible. The verifier independently checks every square of the sixteen-element rank table.

For any quotient $p$ of rank $k$ put $a_i=p(F_i)$. Each pair of triples spans already, so
$$
          \max(0,k-2)\le a_i\le\min(3,k),\qquad a_i+a_j\ge k\quad(i\ne j).
$$
The individual lower bound uses $r-p\le 5-k$. For $k=0,5$ the bound in (Q) is immediate. At $k=1$ there is at most one zero. At $k=3$ a one forces four other entries at least two, and otherwise every entry is at least two. At $k=2$ a zero forces four twos. Thus the only possible failures are five ones at $k=2$, or at least four twos at $k=4$. The verifier enumerates exactly these profiles.

In either case some pair among $F_0,F_1,F_2$ has $a_i+a_j=k$. Since $x$ is in both closures, also in the quotient, submodularity gives $p(x)=0$. At $k=4$ we then have $p(A)=r(A+x)-1$ for every old $A$. The lower bound follows from total rank loss one, and the upper from the quotient inequality after starting at $x$. Consequently $a_3=a_4=3$, a contradiction.

At $k=2$, $u\in\operatorname{cl}(F_3+x)$ and $v\in\operatorname{cl}(F_4+x)$ by the defining ranks. In the quotient they lie in the closures of $F_3,F_4$ respectively, and both are in $F_0$. These rank-one directions are distinct because every two triples span. Hence $u,v$ are both quotient loops. But $F_2+u+v$ spans the original matroid and must span the quotient. This contradicts $a_2=1$ and proves (Q).

### Why a single projective point can fail

Use fifteen vectors in dimension five, in three rows of five. We require every five vectors to be independent. For disjoint rainbow triples $A,B$ the two spans therefore meet in a unique projective point $x_{AB}$. Require also that for any third rainbow triple $G$ disjoint from $A,B$ and any one of the fifteen labels $u$ outside $G$,
$$
                  x_{AB}\notin\operatorname{span}(G+u).              \tag{P}
$$
In particular the point is outside the span of $G$. The label $u$ may belong to $A$ or $B$.

Fix any placement and any one projective point $x$ to be adjoined. We may treat an already present point as a parallel copy. We construct a rank-two quotient violating (Q).

* If $x$ lies on at most one triple span, take the five triples as classes, putting $x$ in the class of that triple if one exists and in a new class otherwise. The loop set is empty. The classes are flats by uniformity on the original labels and the choice of classes.
* If $x$ lies on two triple spans, it is their unique intersection point, and lies on no third by (P). It is parallel to no original vector since each original vector is outside at least one of the two spans. Take $x$ as the only quotient loop and the five triples as the nonloop classes. The singleton is a flat. Each of the two triples through $x$ together with $x$ is a flat by uniformity. For any other triple $G$, $G+x$ has rank four, and contains no other original point in its closure. Otherwise $x$ would be in the span of $G$ and that point, contrary to (P). Thus all the required sets are flats.

In both cases $p(F_i)=1$ for all five triples. As before, (Q) fails. This proof works even if the single projective point is chosen after seeing all fifteen vectors and the placement.

### Explicit integer check and infinite fields

Over the rationals take
$$
 v(t)=(1,t,t^2,t^3,t^4)^{\mathsf T},\qquad
 t_j=2^j+j\quad(0\le j<15)
$$
in consecutive groups of five. Uniformity follows from the Vandermonde determinant. For $A,B$ concatenate the six parameters and take the alternating signed five-column minors. The linear combination of the first three vectors with their signed coefficients is a nonzero vector $x_{AB}$, equal to the negative combination of the last three. The verifier checks these equalities.

Write $P_G(z)=\prod_{t\in G}(z-t)$. The coefficient rows of $P_G$ and $zP_G$ are a basis of the annihilator of the span of $G$, by evaluation and their different degrees. If these rows give $r,s$ on $x_{AB}$ then (P) is exactly $s-t_u r\ne0$, from the polynomial $(z-t_u)P_G(z)$. There are $125\cdot64/2=4{,}000$ unordered disjoint pairs, $27$ remaining triples per pair, and $12$ choices of the fourth label. All 1,296,000 tests pass over the integers.

For every one of the $14{,}400$ placements, choose any one central triple $G$ and split the other four into two unordered pairs $A,B$ and $D,E$. Compute the two rows of evaluations $(r,s)$ on $x_{AB},x_{DE}$ just described. All $14{,}400\cdot15=216{,}000$ resulting two-by-two determinants are nonzero. Thus these two points are independent modulo $G$. The two-pair submodularity argument of the field theorem proves universal completion with these points adjoined. This gives the sharp result for every placement of the displayed vectors.

For any infinite field the same incidences hold for a suitable choice of the fifteen vectors. Work first with their coordinates as independent indeterminates. The five-column determinants are nonzero polynomials. For fixed $A,B,G,u$, a vector for the intersection point obtained by signed minors and the vector at $u$ are linearly independent. Indeed the vector at $u$ is outside at least one of the two triple spans. The three vectors of $G$ still have independent indeterminate coordinates over the field of the chosen $A,B,u$, so adjoining them gives a nonzero determinant. This proves (P) over that rational function field in every characteristic. For two disjoint pairs of triples, their two intersection points are linearly independent by (P). The remaining central triple has independent indeterminate coordinates, so it extends those points to a basis too. All the indicated determinant tests are polynomial nonvanishings, with intersection vectors given by signed minors. Their finite product is nonzero and has a nonzero evaluation over any infinite field, by induction on the number of variables and the univariate root bound.

The distinction is about the permitted extra point and the subsequent extensions. The abstract element is chosen to have specified incidences. In the displayed representation no single projective point can serve that purpose. Neither obstruction gives a counterexample to Rota’s square, where all five rows may be rearranged together.
