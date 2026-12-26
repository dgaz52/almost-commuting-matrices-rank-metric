# Almost commuting matrices in the rank metric

How small must the rank of AB − BA be for two matrices to be close to a commuting pair? [Theorem A](https://hexagonmath.org/2612.06947v1) gives a threshold independent of the field and of the matrix size.

For every ε > 0 there is a δ > 0 such that, over any field, if two n × n matrices satisfy rank(AB − BA) ≤ δn, then there are n × n matrices A′ and B′ over that field with

- A′B′ = B′A′,
- rank(A − A′) ≤ εn and rank(B − B′) ≤ εn,
- A′ invertible whenever A is invertible, and B′ invertible whenever B is invertible.

Both invertibility guarantees hold for the same pair. The statement allows both matrices to change. It gives no sharp dependence of δ on ε.

## Reading the proof

The [Challenge](Challenge.lean) uses only Mathlib definitions. [Solution](Solution.lean) proves the identical declaration, `almostCommutingMatrices`. The proof works with endomorphisms of a finite-dimensional space until the [transfer to matrices](Repair/MatrixTransfer.lean).

1. [Selection](Repair/Selection.lean) finds a vector whose images are independent. Over finite fields the proof counts kernels. Over infinite fields it chooses a scalar outside a finite set of eigenvalues. [Packing](Repair/Packing.lean) repeats this argument modulo the span already chosen.
2. [Point separation](Repair/PointPhase.lean) removes large common kernels of univariate equations. [Projections](Repair/Projection.lean) control how much the two operators move across the splitting.
3. Without a short polynomial relation on a large kernel, [rectangular arrays](Repair/RectangleFree.lean) cover enough dimensions. Two cyclic shifts give commuting, invertible replacements.
4. Otherwise an irreducible relation defines a curve. [Elimination](Repair/Elimination.lean) cancels the positive powers of one variable by a dimension count. The [joint kernel bound](Repair/Joint.lean) permits [packing chains](Repair/CurvePacking.lean) and [closing each array](Repair/CurveRepair.lean) over a finite-dimensional algebra.
5. [Compression](Repair/Compression.lean) bounds the extra error on the remaining space. [Two nested inductions](Repair/Assembly.lean) stop after finitely many steps. Each point step or curve step removes a fixed fraction of the original dimension at its scale. The scales are chosen before the field or the matrices.

## Verification

Use Lean 4.36.0 and the committed Lake manifest. From the repository root run

```sh
lake exe cache get
lake build
```

The Challenge leaves one intentional proof hole for comparison. No solution module imports it. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. On Linux with Bubblewrap and unprivileged user namespaces available, run `bash scripts/verify-comparator.sh`. The manual [GitHub workflow](.github/workflows/verify.yml) also runs this check.

See [formalization.yaml](formalization.yaml) for the theorem scope and use of AI, [LICENSE](LICENSE) for Apache-2.0 and [NOTICE](NOTICE) for attribution. The formalization covers Theorem A. The manuscript's other results on lower bounds and plane representations are separate.
