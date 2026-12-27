import LargeTrees.Place.Sums

/-!
# Demand and load

Lengths paid by hub tokens and free lengths together are at most the new lengths, contacts of distinguished parents
that are paid with their label left out (`dem_le`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

namespace Fam
variable {m H n w : ℕ} {I ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι} [Fintype I] (hw : 0 < w)

/-- Contact of a distinguished parent that is paid with its label. -/
def anc (F : Fam m H n w I ι) (i : I) (a : Sym2 (Fin (m+1))) : Prop :=
  ∃ v ∈ F.Z i, v ∈ F.Λ.image F.par ∧ ∃ y, a = s(v, y) ∧ F.cov v y

omit [Fintype ι] [DecidableEq ι] in
theorem LD_split (d : ℕ) : F.LD hw F.new d =
    F.LD hw (fun i => (F.new i).filter (F.anc i)) d + F.LD hw (fun i => (F.new i).filter fun a => ¬ F.anc i a) d := by
  unfold LD
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_add, sum_filter_add_sum_filter_not]

omit [Fintype ι] [DecidableEq ι] in
theorem dem_le {r : ℕ} (h : F.Fit r)
    (hct : ∀ i, ∀ v ∈ F.Z i, v ∉ F.Λ.image F.par → ∀ j, F.ct v = some j →
      ∃ y ∈ F.Y₀, F.G.Adj v y ∧ (F.f₀ y).val = F.C.a j) (d : ℕ) :
    F.LD hw F.free d + ∑ j, F.LQ j (d + F.C.a j) ≤ F.LD hw (fun i => (F.new i).filter fun a => ¬ F.anc i a) d := by
  unfold LD LQ LV
  rw [sum_comm (s:=(univ : Finset (Fin H))), ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s:=(univ : Finset (Fin H))), ← sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  by_cases hφ : F.φ i U = 0
  · simp only [hφ, zero_mul, sum_const_zero, add_zero, le_refl]
  rw [← mul_sum, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (h.nn i U)
  let W := (F.Z i).filter fun v => v ∉ F.Λ.image F.par ∧ ∃ j, F.ct v = some j
  have hW (v) (hv : v ∈ W) : ∃ y ∈ F.Y₀, F.G.Adj v y ∧ ∃ j, F.ct v = some j ∧ (F.f₀ y).val = F.C.a j := by
    obtain ⟨h1, h2, j, h3⟩ := mem_filter.1 hv
    obtain ⟨y, hy, h4, h5⟩ := hct i v h1 h2 j h3
    exact ⟨y, hy, h4, j, h3, h5⟩
  choose! Y hY using hW
  let p (a : Sym2 (Fin (m+1))) : ℝ := prob (offs (Fin (m+1)) w hw) fun X => F.len i U X a = d
  have disj {u} (h1 : u ∈ F.Z i) (h2 : u ∈ F.Y₀) : False := disjoint_left.1 (h.out i) h1 h2
  have hinj : Set.InjOn (fun v => s(v, Y v)) W := fun v hv v' hv' he => by
    rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1
    · exact (disj (mem_filter.1 hv).1 (h1 ▸ (hY v' hv').1)).elim
  have h1 : ∑ j, ∑ v ∈ (F.Z i).filter (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = some j),
      win (F.step i) w (F.P i U v) (d + F.C.a j) ≤ ∑ a ∈ W.image fun v => s(v, Y v), p a := by
    have e : ∑ v ∈ W, p s(v, Y v) = ∑ v ∈ F.Z i,
        if v ∉ F.Λ.image F.par ∧ ∃ j, F.ct v = some j then p s(v, Y v) else 0 := sum_filter _ _
    rw [sum_image hinj, e]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun v hv => ?_
    by_cases h2 : v ∉ F.Λ.image F.par ∧ ∃ j, F.ct v = some j
    · rw [if_pos h2]
      obtain ⟨h3, j, h4⟩ := h2
      have hvW : v ∈ W := mem_filter.2 ⟨hv, h3, j, h4⟩
      obtain ⟨h5, h6, j', h7, h8⟩ := hY v hvW
      obtain rfl : j = j' := Option.some.inj (h4.symm.trans h7)
      rw [sum_eq_single_of_mem j (mem_univ _), if_pos ⟨h3, h4⟩, ← prob_lb hw h hφ hv]
      · refine prob_le _ fun X hX => ?_
        show distLabel (over F.f₀ (F.Z i) (F.lb i U X) v) (over F.f₀ (F.Z i) (F.lb i U X) (Y v)) = d
        rw [over_in hv, over_out h h5]
        unfold distLabel; rw [hX, h8]; omega
      · intro j' _ hj
        exact if_neg fun h9 => hj (Option.some.inj (h9.2.symm.trans h4))
    · rw [if_neg h2]
      exact (sum_eq_zero fun j _ => if_neg fun h3 => h2 ⟨h3.1, j, h3.2⟩).le
  refine (add_le_add_left (le_trans (le_of_eq (sum_congr rfl fun j _ => by congr)) h1) _).trans ?_
  have h2 : Disjoint (F.free i) (W.image fun v => s(v, Y v)) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hb
    obtain ⟨h5, _, j, h7, h8⟩ := hY v hv
    exact (mem_filter.1 ha).2 ⟨v, (mem_filter.1 hv).1, Y v, rfl, h5, Or.inr ⟨(mem_filter.1 hv).2.1, j, h7, h8⟩⟩
  show ∑ a ∈ F.free i, p a + _ ≤ ∑ a ∈ (F.new i).filter fun a => ¬ F.anc i a, p a
  rw [← sum_union h2]
  refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => prob_nn _ _
  rcases mem_union.1 ha with ha | ha
  · obtain ⟨h3, h4⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨h3, fun ⟨v, hv, _, y, e, hc⟩ => h4 ⟨v, hv, y, e, hc⟩⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
    obtain ⟨h5, h6, _⟩ := hY v hv
    obtain ⟨h7, h8, _⟩ := mem_filter.1 hv
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_internal.2 ⟨h6, mem_union_right _ h7, mem_union_left _ h5⟩,
      fun h9 => disj h7 (mem_internal.1 h9).2.1⟩, ?_⟩
    rintro ⟨u, hu, hu', y, e, _⟩
    rcases Sym2.eq_iff.1 e with ⟨h9, _⟩ | ⟨_, h9⟩
    · exact h8 (h9 ▸ hu')
    · exact disj hu (h9 ▸ h5)

end Fam
end LargeTrees.Place
