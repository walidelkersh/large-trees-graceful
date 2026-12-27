import LargeTrees.Place.BulkLengths

/-!
# The bulk near the ends

Close to depth zero only the distinguished parents contribute.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

namespace Slab
variable {m n H w : ℕ} {Kx : Type} {S : Slab m n Kx} [Fintype Kx] [DecidableEq Kx] {E : Env m H} {L A J₀ s₀ : ℕ}
  {e : ℝ} {ε₁ ε₂ : ℕ → ℝ}

omit [Fintype Kx] [DecidableEq Kx] in
theorem full_zero {U : ℕ} (h : min U (n-1-U) < 2*S.b) : S.full U = 0 := by
  have h2 := wgt_le (𝒯:=S.tilts) (s:=S.s) (b:=S.b) (l:=S.l) U
  rw [prof_zero h] at h2
  exact le_antisymm h2 (wgt_nn _)

/-- Contacts of distinguished parents at any length. -/
theorem Good.LD_small (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hdb : m + 5 ≤ d + S.b) :
    (E.fam w (S.part E.PI)).LD h.hw (E.fam w (S.part E.PI)).new d = S.pc E h.hw d/m := by
  have c2 := h.c₂
  have c3 := h.c₃
  have hn := h.hn
  have h1 (k : Kx) : ∑ a ∈ internal E.G (S.Z k), S.ed h.hw S.full a d = 0 := by
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨u, v, huv, _, h3⟩ := h.edge ha d
    refine sum_eq_zero fun U hU => ?_
    rw [h3 U hU]
    by_cases h4 : inner h.hw (S.tl u) (S.tl v) u v d U = 0
    · rw [h4, mul_zero]
    · obtain ⟨X, hX⟩ := prob_ne h4
      have g1 := (h.slope u).pos_rel h.he (mem_range.1 hU)
      have g2 := (h.slope v).pos_rel h.he (mem_range.1 hU)
      have := (X u).isLt; have := (X v).isLt
      rw [full_zero (by unfold dst at hX; omega), zero_mul]
  have h2 (k : Kx) {v : Fin (m+1)} (hv : v ∈ S.Z k) {y : Fin (m+1)} (hy : y ∈ E.nbs v) :
      S.ct h.hw S.full v (E.f₀ y) d = 0 := by
    have hy := mem_filter.1 hy
    have hA := h.ct k v hv y hy.1 hy.2
    refine sum_eq_zero fun U hU => ?_
    by_cases h4 : cont h.hw (S.tl v) (S.cl v) (E.f₀ y) v d U = 0
    · rw [h4, mul_zero]
    · have h5 := (cont_rel h.hw (b:=S.b) (h.slope v) h.he (by omega) h.c₃ h.hn hdm hU h4).1
      rw [full_zero (by omega), zero_mul]
  rw [h.LD_eq]
  congr 1
  rw [sum_eq_zero fun k _ => ?_, zero_add]
  · refine sum_congr rfl fun k _ => sum_congr rfl fun v hv => sum_congr rfl fun y hy => ?_
    rw [h2 k (mem_inter.1 hv).1 hy, zero_add]
  · rw [h1 k, zero_add]
    exact sum_eq_zero fun v hv => sum_eq_zero fun y hy => h2 k hv hy

end Slab
end LargeTrees.Place
