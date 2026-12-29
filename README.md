# Every sufficiently large tree is graceful

<p align="center">
  <a href="https://github.com/walidelkersh/large-trees-graceful/actions/workflows/lean_action_ci.yml"><img src="https://github.com/walidelkersh/large-trees-graceful/actions/workflows/lean_action_ci.yml/badge.svg" alt="CI"></a>
  <a href="lean-toolchain"><img src="https://img.shields.io/badge/Lean-4.19.0-blue" alt="Lean version"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-Apache--2.0-blue" alt="Apache 2.0 license"></a>
</p>

A Lean 4 proof, built on Mathlib, that every sufficiently large tree is graceful. It follows the preprint
of Akram Younso [1].

A tree on `n` vertices is *graceful* if its vertices can be numbered `0, …, n - 1` so that the differences
along the edges are exactly `1, …, n - 1`.

```lean
theorem LargeTrees.large_trees_graceful :
    ∃ n₀, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree → Graceful G
```

The definition of `Graceful` is in [LargeTrees/Reduction.lean](LargeTrees/Reduction.lean), the theorem in
[LargeTrees/Main.lean](LargeTrees/Main.lean).

## What is not proved

The theorem gives no value for `n₀`: the proof is by contradiction, along a sequence of growing
counterexamples. The Graceful Tree Conjecture, which asks for all trees, stays open.

## The proof

Suppose there are counterexamples of every size. After passing to a subsequence they fall into one of four
classes, and each class is impossible.

1. **Bounded skeleton.** The number of vertices of degree other than 2 is bounded. The tree is assembled from
   long paths, whose lengths are adjusted step by step.
2. **Many leaves.** At least `ηn` leaves. A random partial labelling is completed by one leaf at each of many
   parents. Trees with a vertex of linear degree and trees with few leaf parents are treated separately.
3. **Few leaves, no concentration of degree.** Long bare paths are cut into packets. A labelling of the packets
   is lifted to the tree, and small forks supply the longest lengths.
4. **Few leaves, some very large degrees.** As in 3, but the neighbours of the large vertices supply the
   longest lengths.

[docs/paper_mapping.md](docs/paper_mapping.md) maps the sections of the preprint to the Lean files and lists the
places where the Lean proof takes another route.

## Repository layout

| Path in `LargeTrees/` | Role |
|---|---|
| `Main.lean`, `Reduction.lean`, `Sequences.lean` | the theorem, the four classes, sequences of counterexamples |
| `BoundedSkeleton/` | Class 1 |
| `ManyLeaves/` | Class 2: large sites, anchors, assembly |
| `LeafParents/`, `Place/`, `Start/`, `Struct/` | Class 2: trees with linearly many leaf parents |
| `Rows/`, `Round/` | Class 2: exact completion by rows `(a, y, \|a - y\|)`, rounding with many objectives |
| `LongChains/`, `Fork/` | Classes 3 and 4 |
| `Completion/` | completion of paths with prescribed ends, used in Classes 3 and 4 |

Folder and file names say what is proved there. The names of single lemmas inside a file are often short.

## Build

Install Lean through [elan](https://github.com/leanprover/elan), then run:

```bash
git clone https://github.com/walidelkersh/large-trees-graceful.git
cd large-trees-graceful
lake exe cache get
lake build
lake test
```

The build takes about an hour on a desktop computer with 16 threads. `lake test` fails if a theorem of
the library depends on anything but the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

GitHub also runs two [proof checks](.github/workflows/proof_checks.yml). `leanchecker` sends this library and [2]
through Lean's kernel again. [nanoda](https://github.com/ammkrn/nanoda_lib), a separate checker written in Rust,
checks the theorem and everything it uses, Mathlib included.

## Credits

- The mathematics is due to Akram Younso [1].
- Jonathan Dumas's Lean library [2] is a dependency. Several files, mostly in `Completion/`, adapt arguments from
  it to longer paths. Their headers say which.

## References

1. A. Younso, *Every sufficiently large tree is graceful*, preprint, December 2026.
   <https://github.com/Aky-lab/graceful-asymptotic-preprint>
2. J. Dumas, *Almost all trees are graceful*, Lean library.
   <https://github.com/udoj/almost-all-trees-are-graceful>

## License

[Apache License 2.0](LICENSE)
