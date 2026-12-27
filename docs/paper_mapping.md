# From the preprint to the Lean files

The preprint is A. Younso, *Every sufficiently large tree is graceful* (December 2026). File names ending in
`.tex` refer to its source. Lean paths are relative to `LargeTrees/`.
Comments in the Lean files also cite the appendices of the PDF: F is `fixed.tex`, D.3 is `bare_path_completion.tex`.

## Reduction

| Preprint | Lean | Main declaration |
|---|---|---|
| `paper.tex`, The reduction | `Reduction.lean` | `reduction` |
| "passing to subsequences freely" | `Sequences.lean` | `Failures.comp` |
| Main theorem | `Main.lean` | `large_trees_graceful` |

## Class 1: bounded skeletons

| Preprint | Lean | Main declaration |
|---|---|---|
| `alpha_tail_merge.tex` | `BoundedSkeleton/Seeds.lean`, `BoundedSkeleton/MergeSeeds.lean` | `Seed.merge` |
| `fixed.tex`, Starting tree | `BoundedSkeleton/StartingTree.lean` | `start` |
| `fixed.tex`, A local path operation | `BoundedSkeleton/LocalOperation.lean` | `localOp0`, `localOp2` |
| `fixed.tex`, Preparing one edge per layer | `BoundedSkeleton/PrepareEdge.lean` | `prepAll` |
| `fixed.tex`, Returning paths | `BoundedSkeleton/ReturningPaths.lean` | `returns` |
| `fixed.tex`, Exact allocation | `BoundedSkeleton/LayerZero.lean`, `BoundedSkeleton/Allocation.lean` | `layer0Sw`, `alloc` |
| conclusion | `BoundedSkeleton/Class1.lean` | `class1_holds` |

## Class 2: positive leaf density

| Preprint | Lean | Main declaration |
|---|---|---|
| `anchor.tex` | `ManyLeaves/Anchor/Main.lean` | `anchor` |
| `degree.tex`, Ordered packing | `ManyLeaves/Packing.lean` | `ordered_packing` |
| `degree.tex`, few leaves elsewhere | `ManyLeaves/FewLeaves.lean`, `ManyLeaves/FewOutside.lean` | `graceful_few_leaves`, `graceful_of_params` |
| `degree.tex`, second pile | `ManyLeaves/TwoPiles.lean` | `graceful_of_rooted_piles` |
| `ports.tex` | `ManyLeaves/Signed.lean`, `ManyLeaves/PortFinish.lean`, `ManyLeaves/PortCases.lean` | `signed`, `graceful_of_port`, `graceful_of_split` |
| `chains.tex` | `ManyLeaves/Indexed.lean`, `ManyLeaves/SectionLabels.lean` | `section_labels` |
| `completion.tex`, Lemma `rows` | `Rows/Main.lean` | `rows` |
| `dense.tex`, Lemma `roundboth` | `Round/Many.lean`, `Round/Availability.lean` | `round_many`, `round_avail` |
| `parents.tex`, Theorem `parenttheorem` | `LeafParents/Main.lean` | `parents` |
| `parents.tex`, Separator | `Place/Closure.lean` | `exists_sealed` |
| `finish.tex` | `Place/Finish.lean`, `Place/Restore.lean` | `Stage.graceful`, `graceful_of_rows` |
| conclusion | `ManyLeaves/Class2.lean` | `class2_holds` |

## Classes 3 and 4: few leaves

| Preprint | Lean | Main declaration |
|---|---|---|
| `bare_path_completion.tex` | `Completion/Main.lean` | `bare_path_completion` |
| `paper.tex`, The scale and the starting tree | `Fork/TipCongruence.lean`, `LongChains/Start/StartTree.lean` | `tipcong`, `Presc.start` |
| `prescribed_deficits.tex` | `LongChains/Deficits/Prescribed.lean` | `Presc.exact` |
| `bounded_degree_arbitrary_chains.tex`, `unrestricted_quotient_start.tex`, `general_asymptotic.tex` §1 | `LongChains/Start/EverySequence.lean` | `start_exists` |
| `integrable_skeleton_degrees.tex` §3 | `LongChains/Start/Shifted.lean` | `shift_start` |
| `automatic_midpoint_ports.tex` | `LongChains/Ports/Units.lean`, `LongChains/Ports/Labels.lean`, `LongChains/Flow/IntegralFlow.lean` | `word`, `labels`, `flow_fix` |
| `isolated.tex` | `LongChains/Ports/IsolatedPacket.lean`, `LongChains/Ports/JoinStarts.lean` | `turn`, `donate_start` |
| `paper.tex`, Lemma `join` | `LongChains/Start/LiftQuotient.lean` | `Lift.graceful` |
| `fork.tex` | `LongChains/Forks/Slopes.lean` | `fork_gain` |
| Class 3, labelling of the packets | `LongChains/Class3/LayoutLabelling.lean` | `lay3` |
| Class 3, conclusion | `LongChains/Class3.lean` | `class3_holds` |
| Class 4, labelling of the packets | `LongChains/Class4/LayoutLabelling.lean` | `lay4` |
| Class 4, conclusion | `LongChains/Class4.lean` | `class4_holds` |

## Where the Lean proof takes another route

- **Rounding.** The preprint iterates a Poisson nibble and bounds martingales. `Round/` applies a minimum principle
  for growing matchings to exponential potentials, so no random process is needed.
- **Allocation in Class 1.** `alloc` distributes the lengths greedily by thresholds instead of rounding shares.
- **Labels of the packets in Classes 3 and 4.** Free labels are independent and uniform, with integer tilts, instead
  of following biased kernels. Small errors in the numbers of labels and lengths are removed by a bounded density on
  paths with fresh uniform labels (`LongChains/Deficits/FreshPaths.lean`, `fresh_corr`).
- **Connections between packets.** The flow that balances the packets runs through a net fixed before the labelling
  (`LongChains/Flow/`).
- **Class 4.** The idea is the preprint's: few sites carry many edges. The intermediate statements, and the way the
  neighbours of large vertices serve as centres of leaf gadgets, are this repository's.

## Two remarks on the text of the preprint

Both concern revision 1.5. Neither affects the theorem.

- `automatic_midpoint_ports.tex` §1 assumes `W ≥ 20000` and `18 ≤ e ≤ W/1000`, and uses `8M ≤ K`. For `W = 20000`,
  `e = 18` this reads `1024 ≤ 200`. The construction only needs large `W`, and revision 1.6 states `K ≥ 8M`.
- `general_asymptotic.tex` §1 says "Reflect if necessary to put the spikes high". The orientation has to be chosen
  before the shift `b`: reflecting afterwards turns `b` into `W - b`.
