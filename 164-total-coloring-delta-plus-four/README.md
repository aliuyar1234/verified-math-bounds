# Total Coloring with Δ + 4 Colors: An Elementary Deterministic Proof in Lean 4

[Ali Uyar](https://orcid.org/0009-0005-7490-8446) · Independent Researcher, Austria · Graph Theory · 12 December 2026

[Paper](PAPER.pdf) · [LaTeX](PAPER.tex) · [10.5281/zenodo.25112355](https://doi.org/10.5281/zenodo.25112355) · [Project page](https://aliuyar.dev/math/total-coloring-delta-plus-four-lean4/) · [Standalone Lean repository](https://github.com/aliuyar1234/total-coloring-delta-plus-four-lean4)

**Theorem U.** Every finite simple graph satisfies $\chi''(G) \le \chi'(G)+3 \le \Delta(G)+4$. Given a proper edge coloring from $q \ge 1$ colors, any prescribed proper vertex coloring from the same palette enlarged by three colors extends unchanged. Only edges incident with an initial conflict need change. Each edge receiving an extra color can be assigned a distinct endpoint where the original vertex and edge colors conflicted.

The Behzad–Vizing conjecture asks for $\Delta+2$. Peng and Wu obtained $\chi'(G)+3$ asymptotically for sufficiently large maximum degree ([10.5281/zenodo.25016115](https://doi.org/10.5281/zenodo.25016115), 9 December 2026); the present deterministic Lean 4.35.0 proof establishes $\chi''(G)\le\chi'(G)+3\le\Delta(G)+4$ for every degree, including zero, while preserving any prescribed proper vertex coloring.

## Reproduce

Start in this folder with Python 3.10 or later, Git and [Elan](https://github.com/leanprover/elan) on the path. The first Lean run needs network access for the pinned dependencies. From a clean checkout run

```sh
python3 -IB verify_u.py
cd lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Finite Mathlib.Order.Interval.Finset.Nat
lake build
lake env leanchecker -v Solution
lake env leanchecker -v TotalColoring Challenge
lake env lean --stdin <<'LEAN'
module
import Solution
#print axioms TotalColoring.Results.lemmaU
#print axioms TotalColoring.Results.vizing_edge_coloring
#print axioms TotalColoring.Results.theoremU_extension_support
#print axioms TotalColoring.Results.theoremU_extension
#print axioms TotalColoring.Results.total_coloring_le_maxDegree_add_four
LEAN
cd ..
```

The cache step is optional. The toolchain pins Lean 4.35.0 and the manifest pins Mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run `tectonic PAPER.tex` here to rebuild the PDF.

## Verification scope

[Challenge.lean](lean/Challenge.lean) gives the definitions and exact statements. [Solution.lean](lean/Solution.lean) exposes the same names separately. Import one entry point at a time. The [verification log](LEAN_VERIFICATION.txt) records both replays, each with exit code 0. All five results use only `propext`, `Classical.choice` and `Quot.sound`. The standalone challenge includes private proofs so it can compile without importing the solution. The separate local comparator check ran without a Linux sandbox and does not establish Palomar acceptance. The 15 Lean files contain 2,417 lines and no `sorry`.

| Name in `TotalColoring.Results` | Checked statement |
| --- | --- |
| `lemmaU` | Simultaneous selection with activation equation (U1) |
| `vizing_edge_coloring` | Proper edge coloring from Δ + 1 colors |
| `theoremU_extension_support` | Extension, unchanged edges away from conflicts and injective assignment of repair edges |
| `theoremU_extension` | Extension preserving all vertex labels |
| `total_coloring_le_maxDegree_add_four` | Total coloring from Δ + 4 colors |

Taking a minimum edge palette in the extension theorem gives the bound in terms of χ′, with edgeless graphs handled directly. The complexity discussion and the eight-vertex obstruction are outside the five formal statements.

[The standalone Python suite](verify_u.py) contains only tests U1–U6 and their dependencies. These check 214,042 phase inputs, 582 complete colorings, 34,387 selection systems, interacting links, 24,415 repairs and 152 constructor runs. They also check the capacity-one obstruction. The Lean proof is independent of these tests.

## Authorship and review

AI coding agents operated by Ali Uyar assisted with proof discovery, Lean 4 formalization, verification and manuscript preparation. Independent human peer review and priority review are pending. The preprint is licensed under CC BY 4.0. The Lean source carries its own [Apache 2.0 license](lean/LICENSE).

## SHA-256

| File | SHA-256 |
| --- | --- |
| `lean/Challenge.lean` | `23df90d16e487358fcbe38583db708fd2de3f4cf28d7b00bc5784e51dec16deb` |
| `lean/LICENSE` | `c71d239df91726fc519c6eb72d318ec65820627232b2f796219e87dcf35d0ab4` |
| `lean/Solution.lean` | `e7c5079ec17093b4e1cf442e6d95754468debe82b2c6b617037263e933f214a7` |
| `lean/TotalColoring/Defs.lean` | `45ea4ac10d2ce7a2a9f27841d604d1e6a2b66f8f388f01a18cef0329bcc42278` |
| `lean/TotalColoring/Edges.lean` | `ccd9be41633cca5064d630fd5606d5465a240f8fd6afba0d3ca17b4b358876bb` |
| `lean/TotalColoring/Fan.lean` | `a46e6d3a887289d9b198dba3b891447833d63649d6dcdb3c58cedeae4bf61616` |
| `lean/TotalColoring/Kempe.lean` | `43956859a0eabb1493d6abed9bb44ad2e55445681207320f47db62278d90f975` |
| `lean/TotalColoring/LemmaU.lean` | `eeeaaa94856736cf7e16c50a93d6238da9a3e1f8759e4c50bacd6094db737508` |
| `lean/TotalColoring/Links.lean` | `39efe2f2e4d5f0ddc0ce6ff7acfc94dd4ac367f70fc3a1917b59ce3f570d3c6d` |
| `lean/TotalColoring/Main.lean` | `1c7f88486f4c9d8f7388778845122c19f9e5205a602f47a47274f49671fcb397` |
| `lean/TotalColoring/OptionForest.lean` | `16beb57df84dc8fcf92d5c31cafe59e52042e108be23bf00720243ff7ca78513` |
| `lean/TotalColoring/Phase.lean` | `444d3cba0ea7fe52942733f48590552cda14dc550feff9ab3f3977d73819ec47` |
| `lean/TotalColoring/Process.lean` | `2e03a83a10fd505c0620290ae6c36dd291ed74113afc8361792902d6a8199a06` |
| `lean/TotalColoring/Repair.lean` | `9eb055e5c8d38345bc8031f068a732fa7981c445d08af071abff071b54b90727` |
| `lean/TotalColoring/Vizing.lean` | `cbc0ec40bca2bdafd0924e29d0b5773fcf72408d6da8faf0ea992fe6f08e2768` |
| `lean/TotalColoring.lean` | `3201e14e3c6ffce13981af961a753d47d4756e941465ef7aa723d88170e5277c` |
| `lean/comparator.json` | `54f4f6cd42cca5830896f7ae5e65fdff0a49f3b1cf5008f88fcd8e34f19ea94c` |
| `lean/lake-manifest.json` | `29dc4dec1674520860d30519304abdd8a662f63a49d65da0dca5447f2687d291` |
| `lean/lakefile.toml` | `7058f9a9c8b713861a20fa7a3828e3fb318120ef298cd72ed4908584ed0e4934` |
| `lean/lean-toolchain` | `ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c` |
| `PAPER.tex` | `b16f4d56aa2608dbe514f00e2e416e5d50e499d2b5ca76f5eeefdd45cc657e7f` |
| `PAPER.pdf` | `05743c948578b60bc4b01092673eb17958280dcb1223cf9a2d93668392cbf1ab` |
| `metadata.json` | `6fdd704ba62377f2a5b256fb1331691df5238fd2d70432eba7ba0e83aabbc2a6` |
| `verify_u.py` | `f598d2b55a3b6651687bb20563117d122b912eac73a8eb685beafc79fcc6c249` |
| `LEAN_VERIFICATION.txt` | `20b5268fe1f842fba601f989a89009c359e4a15e7d504bd4e75988e3b7d7aa5d` |
