# Vacuum cleaner

**A vacuum cleaner in million dimensions escapes to infinity leaving dust behind**

[Read the paper](vacuum%20cleaner.pdf) · [LaTeX source](vacuum%20cleaner.tex) · [Theorem 1.1 in Lean](capacity_lean/Paper62/JointTheoremOneOne.lean) · [Proof guide](capacity_lean/COMPARISON.md)

A vacuum cleaner starts at the origin and repeatedly moves to the nearest remaining point of a unit-intensity Poisson process in Euclidean space. Each visit removes one point. Theorem 1.1 couples the walk in sufficiently high dimension to a single Brownian motion. The same deterministic diffusion coefficient appears in the coupling, its calibration, and the functional limit on every compact time interval.

For each integer $n\ge 2$, the maximal error through time $n$ is at most $C a_d n^{0.48}$ except on an event of probability at most $C\exp(-c\log^2(2n))$. Here $a_d$ is the radius of a ball of volume one, and $c,C$ are independent of the dimension.

The Lean proof verifies Theorem 1.1. The [proof guide](capacity_lean/COMPARISON.md) explains how the revised join estimate and Brownian comparison are formalized and where intermediate arguments differ from the manuscript.

## Check the Lean proofs

Install [Elan](https://github.com/leanprover/elan) and Git. Run these commands from the repository root. The toolchain and Lake manifests pin Lean and Mathlib to v4.33.1.

```sh
cd capacity_lean
lake exe cache get
lake build
lake env lean Capacity/Audit.lean
```

The first command after changing directories downloads the Mathlib build cache. The first build of the local proofs can take considerable time. The audit prints the axioms used by selected declarations. Look for `Capacity.Paper62.theorem_one_one_joint`. Its expected dependencies are `propext`, `Classical.choice`, and `Quot.sound`.

The [joint theorem](capacity_lean/Paper62/JointTheoremOneOne.lean) starts from a Poisson cloud satisfying `UnitPoissonCountLaw`. Its joint law preserves the original cloud. The [all-scale induction](capacity_lean/Paper62/AllScaleInduction.lean) establishes the return and relaxed-window estimates used in the proof.

The project includes the required [underlying library](capacity_lean/vacuumCapacity/). No sibling checkout is needed. [Paper62.lean](capacity_lean/Paper62.lean) imports the manuscript modules, and [Capacity/Audit.lean](capacity_lean/Capacity/Audit.lean) lists the audit targets.

## Build the paper

From the repository root, use a TeX distribution with XeLaTeX, BibTeX, and latexmk.

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error "vacuum cleaner.tex"
```

Keep the [bibliography](poisson_greedy_walk.bib) and [BibTeX style](alphaabbr.bst) beside the source. The paper includes the author's statement on the use of AI in developing the arguments, preparing the manuscript, and formalizing the proofs.
