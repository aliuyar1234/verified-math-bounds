# Nine measurable classes in three-space

**Proposed theorem.** Nine Lebesgue-measurable unit-distance-independent classes cannot cover almost all of $\mathbb R^3$. Consequently, using the ordinary-to-measurable transfer of [Koshelev, Kupavskii and Voronov](https://arxiv.org/abs/2610.18907), the unit-distance graph of $\mathbb R^3$ requires at least ten colors.

This is a research proof for external review. The computations are reproducible integer and rational checks. The analytic and topological proof is written mathematics. There is no claim of formal verification or independent peer review.

## Overview

Suppose nine classes suffice. At a spatial point where three labels repeatedly occur close together in sufficient quantity, a limiting coloring of its unit sphere misses those labels. Several different such triples can occur at the same point. Their limiting colorings are compatible across unit chords. The task is to find one point at which the triples are linked to one another both combinatorially and geometrically.

We do that by tracking the parity of triangles of labels on many small enclosing surfaces. A witness of a color fixes which side of its unit sphere an occurrence of that color can move on. Retaining those sides at finer and finer resolutions gives connected sets on which several colors obey the same restrictions. There is a parallel argument in dimension two, used first on the unit sphere.

The spatial argument produces four possible lists of triples. Each gives a coloring on the direction sphere in which some classes are pairs of the original labels. For each of those pairs, both the order of its labels and its location matter. The final contradictions use these location constraints. This is why the argument can address nine spatial colors without first excluding six arbitrary measurable colors on the sphere.

## Proof and dependencies

Work with disjoint Borel subsets of full combined measure, discarding null sets. This is possible by disjointification and Borel inner approximation on an exhaustion by bounded regions. Empty classes are allowed.

1. **Spherical input.** [The five-label proof](FIVE_PROOF.md) rules out a cover up to null sets of $S^2$ by five measurable unit-chord-independent classes. A local cycle of persistent label pairs is either a square or a pentagon. With connected continuations on all its edges the square is excluded by the local square analysis of [Pelleriti, Sections 9–10](https://lemmata.iol.berlin/three-space-nine). The pentagon is excluded by a ten-state calculation and the strict inequality $5\arccos(1/3)<2\pi$. The rest of the proof forces simultaneous continuations, including when the set of centers has accumulation points. The proof does not assume the absence of a rainbow circle.
2. **Spatial reduction.** Apply [the link argument](SPATIAL_LINKS.md). The five-label obstruction implies there are at most three active trace labels in almost every direction. A finite search on collections of triples, followed by a degree argument on a cube, gives a point with connected continuations on every triangle of a single link. Passing to traces from each side of its sphere leaves four cases. Each gives a measurable assignment by exterior singletons and ordered nonedge pairs. Two states sharing a label cannot be unit neighbors, after the density-point discard. For each face the inside label enforces an entire family of inequalities and the outside label the reverse family, as specified by (1) of the link argument.
3. **Six vertices.** The link is the boundary of an octahedron. [The three-label arc lemma](ANCHOR_PROOF.md) forces contacts between different special labels on both sides of sufficiently long arcs covered by the three exterior labels. The four pairs of opposite faces constrain the locations of those contacts. [The octahedral argument](OCTA_PROOF.md) first forces a four-cycle of them and then rules it out by the wedge and angle calculation. No regularity of the color boundaries is imposed.
4. **Seven vertices.** For the pentagonal suspension, [Sections 1–3 of the larger bipyramid proof](PYRAMID_PROOF.md) show that the two exterior supports meet only finitely often. The finite set can be avoided by a generic small rotation of a compact arc. The [face-circle argument](FACE_PROOF.md) produces an arc carrying three consecutive unit steps whose four labels would have to be strictly ordered among three possibilities.
5. **Eight vertices.** In the hexagonal suspension, the [larger bipyramid proof, Section 4](PYRAMID_PROOF.md) merges the pole pair with the one exterior class and obtains a forbidden five-label spherical coloring. In the other triangulation, the face $014$ leaves just the exterior singleton and two nonedges with at most finitely many contacts. The [same ordered-chord argument](FACE_PROOF.md) applies directly.

This exhausts the cases, proving the proposed almost-everywhere exclusion. A proper measurable nine-coloring everywhere would in particular cover almost all of space. The transfer theorem cited above turns an arbitrary finite proper spatial coloring into a measurable one with the same number of colors. This is the only use of that transfer in the implication to the ordinary chromatic number.

For comparison, [Pokutta's Theorems 1 and 2](https://lemmata.iol.berlin/three-space-color-bounds) would give ten directly from a seven-color lower bound for the unit sphere. That comparison with the five-label exclusion alone gives only nine. Neither the comparison theorem nor the weighted-drawing criterion is needed in steps 1–5. There is no need to identify the precise minimum number of colors for the sphere to apply this argument.

## Checking the local inputs

The [trace note](TRACE_PROOF.md) proves the mixed weak-limit and single-coordinate exclusions for the sampling schemes used here. The [square calculation](SQUARE_PROOF.md) gives the full local square argument, including a proof of the two arc restrictions by integrating the longitude speed of inversion. These arguments build on Pelleriti. The references to that paper in the local steps can thus be checked from the hypotheses stated here. The transfer from arbitrary to measurable spatial colorings remains an external theorem.

## A separate check on the topology

[The component proof](COMPONENTS.md) gives a second derivation of the simultaneous continuations used in steps 1 and 2. It first chooses minimal closed supports in the measurable coloring problem. Their interiors are dense in the respective supports. At finite resolution one can then work directly with components of the intersections of the closed supports and group simplices around compact totally disconnected sets. The argument does not require the estimates on covering exceptional sets by balls in the first route. Both proofs use the same local angular restrictions, finite enumeration and final case arguments.

## A route using only open regions after regularization

[The dense-open proof](OPEN_PROOF.md) proves the stronger topological statement that nine independent open sets in space cannot even have dense union, with the corresponding five-set statement on the unit sphere. It uses the finite chains of the component proof and [a separate proof of the great-circle step](OPEN_ANCHOR.md). In this route a relatively open patch of a neighbor sphere supplies an actual closed list of labels. Poles whose neighbor surface has an entirely uncolored patch lie in a countable union of totally disconnected compact sets. This replaces the joint weak-limit arguments after regularization. It gives the same exclusions for colorings by sets with the Baire property. To apply this route to a merely measurable partition one still uses the minimal closed-support reduction. Both routes rely on the same finite enumerations and final geometric exclusions.

## Computational scope

The standard-library replay consists of [five_check.py](five_check.py), [link_check.py](link_check.py), [octa_check.py](octa_check.py), [pyramid_check.py](pyramid_check.py) and [face_check.py](face_check.py), all included in [verify.py](verify.py). No numerical solver or random search is used in this proof. In particular these programs check the finite case eliminations. They do not prove weak compactness, measure disintegration, the topological steps, the imported results or the whole theorem by machine.


An independent search in [link_replay.py](link_replay.py) visits 44,729 partial lists, using a fixed first odd edge and introducing the next new vertex without quotienting any partial list by isomorphisms. It checks intersecting-family covers of minimal missing sets and propagates an ordering from each directed triangle only after reaching a closed edge-even family. Every additional triangle using any of the nine labels is tried directly, and each extension by an edge-even subset of surviving additional triangles is tested. This replay gives the same 72 terminal surfaces and the same final cases before the heptagonal-suspension determinant argument.
