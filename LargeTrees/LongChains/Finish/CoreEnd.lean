import LargeTrees.LongChains.Finish.FillHoles

/-!
# Classes 3/4: the end of the labelling

`freeL`, `freeD`: the labels and lengths that a partial labelling has not used. The end of the labelling itself is `end_fin` in `LongChains/Finish/ParityEnd.lean`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

variable {V 𝓛 I : Type} [Fintype V] [Fintype 𝓛] [Fintype I] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V}

theorem mem_freeL {q : V → ℕ} {x : Fin H} : x ∈ freeL H S q ↔ ∀ v ∈ S, q v ≠ x.val := by unfold freeL; rw [mem_filter]; exact and_iff_right (mem_univ _)
omit [Fintype V] in
theorem mem_freeD {q : V → ℕ} {d : Fin H} : d ∈ freeD H a b S q ↔ 0 < d.val ∧ ∀ l, Ins a b S l → llen a b q l ≠ d.val := by unfold freeD; rw [mem_filter]; exact and_iff_right (mem_univ _)

variable {kd : ℕ → V ⊕ (V × V × V)} {N₀ R N : ℕ} {u : I → Fin 8 → V} {ed : I → Fin 7 → 𝓛}

end LargeTrees.LongChains
