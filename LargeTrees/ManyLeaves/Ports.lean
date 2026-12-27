import LargeTrees.ManyLeaves.SignedOn

/-!
# From signed labels to ranks (`ports.tex`, "Opening the two ports")

A signed label `x` becomes the rank `x` for `x > 0` and `P + x` for `x < 0`; the actual parent of `y`
carries `g (p y)` or `P + g (p y)`. Every class `d = |g y|` then has one rank, `d` or `P - d`, and one
length, `d`, `P - d` or `P + d`; the last occurs only below a parent with rank above `P`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

theorem exists_factor {α β γ : Type*} [Nonempty α] (S : Finset α) (e : α → β) (ψ : α → γ)
    (he : Set.InjOn e S) : ∃ l : β → γ, ∀ y ∈ S, l (e y) = ψ y :=
  ⟨fun d => ψ (Function.invFunOn e S d), fun y hy => by
    show ψ (Function.invFunOn e S (e y)) = ψ y
    rw [he.leftInvOn_invFunOn hy]⟩
theorem SCons.natAbs_bal {C : Finset V} {v : V} {p : V → V} {g : V → ℤ} (h : SCons C v p g) :
    (C.erase v).val.map (fun y => (g y - g (p y)).natAbs) =
      (C.erase v).val.map fun y => (g y).natAbs := by
  have := congrArg (Multiset.map Int.toNat) h.bal
  rw [Multiset.map_map, Multiset.map_map] at this
  refine Eq.trans (Multiset.map_congr rfl fun y _ => ?_)
    (this.symm.trans (Multiset.map_congr rfl fun y _ => ?_)) <;>
  · simp only [Function.comp_apply, Int.abs_eq_natAbs, Int.toNat_natCast]

theorem port_classes {C : Finset V} {v : V} {p : V → V} {g : V → ℤ} (h : SCons C v p g) {P : ℕ}
    (hP : ∀ y ∈ C, 4 * |g y| < P) (φ Q : V → ℕ)
    (hφ : ∀ y ∈ C, y ≠ v → (0 < g y ∧ (φ y : ℤ) = g y) ∨ (g y < 0 ∧ (φ y : ℤ) = P + g y))
    (hQ : ∀ y ∈ C, y ≠ v → (Q y : ℤ) = g (p y) ∨ (Q y : ℤ) = P + g (p y)) :
    ∃ (Δ : Finset ℕ) (lab lg : ℕ → ℕ),
      (∀ d, d ∈ Δ ↔ ∃ y ∈ C, y ≠ v ∧ (g y).natAbs = d) ∧ Δ.card + 1 = C.card ∧
      (∀ d ∈ Δ, 0 < d ∧ 4 * d < P) ∧
      (∀ y ∈ C, y ≠ v → lab (g y).natAbs = φ y) ∧
      (∀ y ∈ C, y ≠ v → (g y - g (p y)).natAbs ∈ Δ ∧
        lg (g y - g (p y)).natAbs = len s(φ y, Q y)) ∧
      (∀ d ∈ Δ, lab d = d ∨ lab d = P - d) ∧
      (∀ d ∈ Δ, lg d = d ∨ lg d = P - d ∨ lg d = P + d) ∧
      (C.erase v).val.map φ = Δ.val.map lab ∧
      ((C.erase v).val.map fun y => len s(φ y, Q y)) = Δ.val.map lg ∧
      (∀ d ∈ Δ, ∀ y ∈ C, y ≠ v → (φ y = d ∨ φ y = P - d) → φ y = lab d) ∧
      ∀ d ∈ Δ, lg d = P + d → ∃ y ∈ C, y ≠ v ∧ (Q y : ℤ) = P + g (p y) ∧ (d : ℤ) < g (p y) := by
  have : Nonempty V := ⟨v⟩
  have hP' : ∀ y ∈ C, 4 * (g y).natAbs < P := fun y hy => by
    have := hP y hy; rw [Int.abs_eq_natAbs] at this; omega
  have hinj : Set.InjOn (fun y => (g y).natAbs) (C.erase v : Finset V) := fun a ha b hb e => by
    refine h.inj a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) ?_
    have : (g a).natAbs = (g b).natAbs := e
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, this]
  have hnd : ((C.erase v).val.map fun y => (g y - g (p y)).natAbs).Nodup := by
    rw [h.natAbs_bal]; exact Multiset.Nodup.map_on (fun a ha b hb e => hinj ha hb e) (C.erase v).nodup
  have hinj' : Set.InjOn (fun y => (g y - g (p y)).natAbs) (C.erase v : Finset V) :=
    fun a ha b hb e => Multiset.inj_on_of_nodup_map hnd a ha b hb e
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = (C.erase v).image fun y => (g y).natAbs := ⟨_, rfl⟩
  have hval : Δ.val = (C.erase v).val.map fun y => (g y).natAbs := by
    rw [hΔ]; exact image_val_of_injOn hinj
  have hmem : ∀ d, d ∈ Δ ↔ ∃ y ∈ C, y ≠ v ∧ (g y).natAbs = d := fun d => by
    rw [hΔ, mem_image]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, mem_of_mem_erase hy, ne_of_mem_erase hy, e⟩,
      fun ⟨y, hy, hv, e⟩ => ⟨y, mem_erase.2 ⟨hv, hy⟩, e⟩⟩
  have hlen : ∀ y ∈ C, y ≠ v → (g y - g (p y)).natAbs ∈ Δ := fun y hy hv => by
    rw [mem_def, hval, ← h.natAbs_bal]
    exact Multiset.mem_map_of_mem (fun y => (g y - g (p y)).natAbs) (mem_def.1 (mem_erase.2 ⟨hv, hy⟩))
  have hlen' : ∀ d ∈ Δ, ∃ y ∈ C, y ≠ v ∧ (g y - g (p y)).natAbs = d := fun d hd => by
    rw [mem_def, hval, ← h.natAbs_bal, Multiset.mem_map] at hd
    obtain ⟨y, hy, e⟩ := hd
    exact ⟨y, mem_of_mem_erase (mem_def.2 hy), ne_of_mem_erase (mem_def.2 hy), e⟩
  have hpos : ∀ d ∈ Δ, 0 < d ∧ 4 * d < P := fun d hd => by
    obtain ⟨y, hy, hv, rfl⟩ := (hmem d).1 hd
    exact ⟨Int.natAbs_pos.2 (h.ne y hy hv), hP' y hy⟩
  obtain ⟨lab, hlab⟩ := exists_factor (C.erase v) (fun y => (g y).natAbs) φ hinj
  obtain ⟨lg, hlg⟩ := exists_factor (C.erase v) (fun y => (g y - g (p y)).natAbs)
    (fun y => len s(φ y, Q y)) hinj'
  have hlab' : ∀ y ∈ C, y ≠ v → lab (g y).natAbs = φ y := fun y hy hv => hlab y (mem_erase.2 ⟨hv, hy⟩)
  have hlg' : ∀ y ∈ C, y ≠ v → lg (g y - g (p y)).natAbs = len s(φ y, Q y) :=
    fun y hy hv => hlg y (mem_erase.2 ⟨hv, hy⟩)
  refine ⟨Δ, lab, lg, hmem, ?_, hpos, hlab', fun y hy hv => ⟨hlen y hy hv, hlg' y hy hv⟩,
    fun d hd => ?_, fun d hd => ?_, ?_, ?_, fun d hd y hy hv e => ?_, fun d hd e => ?_⟩
  · rw [hΔ, card_image_of_injOn hinj, card_erase_add_one h.root]
  · obtain ⟨y, hy, hv, rfl⟩ := (hmem d).1 hd
    have := hφ y hy hv
    have := hP' y hy
    rw [hlab' y hy hv]; omega
  · obtain ⟨y, hy, hv, e⟩ := hlen' d hd
    have h1 := hφ y hy hv
    have h2 := hQ y hy hv
    have h3 := hP' y hy
    have h4 := (hpos d hd).2
    have h5 := hlg' y hy hv
    rw [e, len_mk] at h5
    omega
  · rw [hval, Multiset.map_map]
    exact Multiset.map_congr rfl fun y hy =>
      (hlab y (mem_def.2 hy)).symm
  · rw [hval, ← h.natAbs_bal, Multiset.map_map]
    exact Multiset.map_congr rfl fun y hy => (hlg y (mem_def.2 hy)).symm
  · have h1 := hφ y hy hv
    have h2 := hP' y hy
    have h3 := (hpos d hd).2
    have h4 : (g y).natAbs = d := by omega
    rw [← h4, hlab' y hy hv]
  · obtain ⟨y, hy, hv, e'⟩ := hlen' d hd
    have h1 := hφ y hy hv
    have h2 := hQ y hy hv
    have h3 := hP' y hy
    have h4 := (hpos d hd).2
    have h5 := hlg' y hy hv
    rw [e', len_mk, e] at h5
    refine ⟨y, hy, hv, ?_⟩
    omega

end LargeTrees.ManyLeaves
