# Evasiveness of degree thresholds

Paper and Lean 4 formalization for

> Stephanie S. Buss and Sam Buss, *Evasiveness of degree thresholds*, December 2026.

[Paper (PDF)](degree_thresholds_3.pdf) · [LaTeX source](degree_thresholds_3.tex) · [Lean proof](Lean/DegreeThresholds.lean) · [Verification log](Lean/Verification.txt)

<!-- Add the link to the Hexagon posting here once the paper is posted. -->

## The result

For 1 ≤ *k* ≤ *n* and 1 ≤ *d* ≤ *n* − 1, let *P*(*n*, *k*, *d*) be the property of graphs on *n* vertices of having at least *k* vertices of degree at least *d*. The paper proves that *P*(*n*, *k*, *d*) is evasive for all *n*, *k* and *d*: every deterministic decision tree that decides it by adjacency queries must query all *n*(*n* − 1)/2 pairs of vertices on some input.

These are cases of the Aanderaa–Karp–Rosenberg conjecture, also called the evasiveness conjecture, which asserts the same for every nontrivial monotone graph property. To our knowledge the conjecture is proved only when *n* is a prime power or *n* = 6.

The proof computes the signed number of graphs that fail the property and are invariant under an *n*-cycle, or under two disjoint *n*/2-cycles, and shows that one of the two numbers is not zero. Many cases of the theorem were known; the paper lists them, together with the literature that was not consulted. We know of no earlier proof that covers all *n*, *k* and *d*.

The proof of evasiveness has been formalized and checked in Lean 4.

## Files

| File | Contents |
| --- | --- |
| [`degree_thresholds_3.pdf`](degree_thresholds_3.pdf) | The paper. |
| [`degree_thresholds_3.tex`](degree_thresholds_3.tex) | Its source, one pdfLaTeX file. The figure is drawn with TikZ and the bibliography is in the file, so nothing else is needed to compile it. |
| [`Lean/DegreeThresholds.lean`](Lean/DegreeThresholds.lean) | The formal proof: 2,802 lines and 174 theorems, importing only mathlib. |
| [`Lean/Audit.lean`](Lean/Audit.lean) | A script that collects the axioms behind every theorem of the development and prints the main statements. |
| [`Lean/lakefile.toml`](Lean/lakefile.toml), [`Lean/lake-manifest.json`](Lean/lake-manifest.json), [`Lean/lean-toolchain`](Lean/lean-toolchain) | The Lake project files. They pin Lean 4.19.0 and mathlib `v4.19.0`. |
| [`Lean/Verification.txt`](Lean/Verification.txt) | The log that came with the formalization: the output of the build and of the audit. |
| [`LICENSE`](LICENSE) | GNU General Public License, version 3. |

## The formal statement

The declarations are in the namespace `Evasiveness`. The main theorem is

```lean
theorem degree_threshold_evasive {n k d : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hd : 1 ≤ d) (hdn : d < n) :
    Evasive (atLeastDegree (n := n) k d)
```

Here `atLeastDegree k d G` says that at least `k` vertices of the graph `G` have degree at least `d`, and `Evasive f` says that every decision tree that computes `f` has depth at least the number of pairs of vertices. Section 6 of the paper prints these definitions and relates the steps of the proof to the Lean declarations.

## Checking the proof

Install [elan](https://github.com/leanprover/elan). The file `lean-toolchain` then selects Lean 4.19.0. Run

```sh
cd Lean
lake exe cache get        # optional: fetches compiled mathlib files
lake build
lake env lean Audit.lean
```

Without the optional command, the part of mathlib that the proof uses is compiled from source. That took a little over 20 minutes in the check reported in the paper.

`lake build` should end with `Build completed successfully.` The audit should then print

```
Checked 414 theorem declarations across 1 project module, including private and generated theorems.
Axioms in their dependency closure: [propext, Quot.sound, Classical.choice]
```

followed by the statements of the main theorems, as in `Lean/Verification.txt`. These are the three standard axioms of Lean's classical logic. The script stops with an error if any theorem of the development depends on another axiom, `sorryAx` included.

SHA-256 digests of the two Lean source files, as printed in the paper:

```
d25c6ea191aa4c9b2268aaf936be6a889f0dc43ac54d7af07753ea8f0896194c  Lean/DegreeThresholds.lean
9ad44600d47be9615b4c2854b7ce461a44445e4bfdf2d2df1d2bb9b4c436ebcb  Lean/Audit.lean
```

The digests are those of the files as stored here, with Unix line endings. The file `.gitattributes` keeps the Lean project files that way in every checkout, so the digests can be checked on Windows as well.

## What is formalized

Formalized in Lean:

- the main theorem, `degree_threshold_evasive`;
- that every decision tree for the property queries all pairs on some input, `degree_threshold_all_queries`, with the matching upper bound `exists_full_tree`;
- the statements on certificates, `atLeastDegree_certificate` and `degree_threshold_sharp`.

Proved in the paper only: the statements on the homology of the complex of graphs that fail the property, the lower bound on the number of inputs that force all queries, the duality lemma, and the formula for the Euler characteristic. Section 6 of the paper has the full list.

## How this work was produced

The theorem, its proof and the Lean formalization were produced by ChatGPT (OpenAI), prompted by Stephanie Buss. Claude (Anthropic), prompted by Sam Buss, checked the proof, rebuilt and audited the Lean development, ran numerical checks, compared the result with the literature, and wrote and revised the paper. Both systems reviewed the paper. The AI statement at the end of the paper gives the details. This README was drafted by Claude.

## License

GNU General Public License, version 3; see [`LICENSE`](LICENSE).
