# Convex heptagons in 72 points

The statement in [ES7/Encoded.lean](ES7/Encoded.lean) quantifies over finite subsets
of the real plane. Its expanded form is `ES7.erdos_szekeres_seven`. The two
hypotheses are a size of at least 72 and a nonzero determinant for each triple
of distinct points. The conclusion gives a seven-element subset whose inclusion
into the plane is convex independent over the reals in Mathlib.

## Reproduce the checks

Download the [proof plans](https://github.com/aliuyar1234/verified-math-bounds/releases/tag/es7-72-v2-lean4) or the [identical Zenodo archive](https://zenodo.org/records/25128413/files/es7-72-lean4-plans.tar.gz?download=1). From the `lean/` directory, verify the archive **before** extracting it. Then check each of the 63 files and run the proof.

```sh
curl -fL https://github.com/aliuyar1234/verified-math-bounds/releases/download/es7-72-v2-lean4/es7-72-lean4-plans.tar.gz -o es7-72-lean4-plans.tar.gz &&
printf '%s  %s\n' 213f6b8c483ea361461946f63739e9d7583de9d527881086350547db3baa3ffb es7-72-lean4-plans.tar.gz | shasum -a 256 -c - &&
tar -xzf es7-72-lean4-plans.tar.gz &&
shasum -a 256 -c inputs.sha256 &&
scripts/check
```

Use zsh, Python 3.10+ and Elan with Lean and Mathlib v4.35.0. If a ZIP extractor drops executable permissions, run `chmod +x scripts/build-cases scripts/build-project scripts/check scripts/replay-cases` first. Allow about 55 GiB for the compiled certificate modules alone, plus space for dependencies and the extracted plans.

To run the checks individually after extraction, use the following commands.

```sh
export LEAN_NUM_THREADS=3
python3 -B scripts/inventory.py
scripts/build-project
lake build
lake env lean Verify.lean
lake env leanchecker -v ES7 Verify
```

The final step of `scripts/build-project` is `lake build`. Keep the input files unchanged during compilation. When
changing a plan, rebuild the affected modules from source, since Lake does not
track files read directly by a command.

## Proof structure

1. [Plane](ES7/Plane.lean), [Chains](ES7/Chains.lean) and [Polygon](ES7/Polygon.lean)
   pass from real points to ordered cups and caps. The supporting lines are
   interpreted back in the original plane.
2. [Count](ES7/Count.lean), [Greedy](ES7/Greedy.lean) and
   [Reduction](ES7/Reduction.lean) bound a counterexample by one distinguished
   point, at most 46 retained points and at most 24 rejected points.
   [Terminal](ES7/Terminal.lean) handles the terminal selection. The last bound
   uses [Cases](ES7/Cases.lean) and [High](ES7/High.lean).
3. [Transfer](ES7/Transfer.lean) reduces the remaining geometric claims to
   valuations of the specific input conjunctions. The model proofs in
   [Encoded](ES7/Encoded.lean) supply those valuations for all 18 remaining cases.
   [Refutations](ES7/Refutations.lean) applies the matching contradictions.
4. [Compiler](ES7/Compiler.lean) builds an ordinary proof term for each
   propagation step from earlier clauses. Each case ends with the empty clause.
   [FixedCompiler](ES7/FixedCompiler.lean) builds proofs of the geometric input
   clauses using the same conjunction definitions. The kernel checks these
   terms, including all numerical side conditions. Python and C++ only prepare
   instructions for constructing the terms.

## Optional regeneration

This is unnecessary for verification. To regenerate in a separate copy on a
little-endian system, put the original compressed streams in the parent directory
and set `P` to the directory containing the matching R2 generator sources.
Both are in [the certificate archive](https://zenodo.org/records/25128413/files/es7-72-certificates.tar?download=1).
Use zsh, Python 3.10+ and a C++17 compiler. The model scripts inspect the
generator's call sites, so they require that source version.

```zsh
mkdir -p .lake ES7/Data
python3 -B scripts/extract.py "$P" T24 H12 K10 F{3..11} J{1..9}
python3 -B scripts/shard.py
python3 -B scripts/fixed.py "$P"
python3 -B scripts/terminal.py "$P"
python3 -B scripts/contact.py "$P" F{3..11} J{1..9}
python3 -B scripts/inventory.py
```

Each case has a binary clause and reason file, its index, and a text plan for
the geometric input proofs. [inputs.sha256](inputs.sha256) covers all 63 such
files for the 21 cases used here.
