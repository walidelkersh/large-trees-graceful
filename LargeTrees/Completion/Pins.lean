import LargeTrees.Completion.Counting
import LargeTrees.Completion.Paths

/-! D.3 §2. A prescribed interior label or absolute edge length fixes a
coordinate given its sign and the other entries. Two pins are triangular
in some order except the two adjacent boundary pairs. The one-bit
recovery uses Dumas Graceful/Pairs.oriented. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
variable {n : ℕ}

def feeds : Pin → Fin 6 → Bool
  | .inl a, i => decide (a = i)
  | .inr e, i => decide (e.val = i.val ∨ e.val = i.val+1)

def orientation (z : Row n) : Pin → Bool
  | .inl _ => false
  | .inr e => decide (vertices z.1 z.2 e.castSucc ≤ vertices z.1 z.2 e.succ)

abbrev Skew (r s : Pin) := ∃ j : Fin 6, feeds s j = true ∧ feeds r j = false
abbrev Boundary (r s : Pin) :=
  (r = .inl 0 ∧ s = .inr 0) ∨ (r = .inl 5 ∧ s = .inr 6)

variable {z w : Row n} {U : Finset (Slot n)} {r s : Pin}

theorem feeds_some : ∀ r : Pin, ∃ i, feeds r i = true := by decide

set_option maxHeartbeats 1200000 in
theorem two_pin_cases : ∀ r s : Pin, r ≠ s → Skew r s ∨ Skew s r ∨ Boundary r s ∨ Boundary s r := by
  have hall : ∀ r s : Pin, r = s ∨ Skew r s ∨ Skew s r ∨ Boundary r s ∨ Boundary s r := by
    unfold Skew Boundary
    decide
  exact fun r s h => (hall r s).resolve_left h

theorem vertices_agree (hp : z.1 = w.1) (k : Fin 8)
    (h : ∀ i : Fin 6, k.val = i.val+1 → z.2 i = w.2 i) :
    vertices z.1 z.2 k = vertices w.1 w.2 k := by
  by_cases hl : k = 0
  · subst k
    exact congrArg Prod.fst hp
  by_cases hr : k = 7
  · subst k
    exact congrArg Prod.snd hp
  let i : Fin 6 := ⟨k.val-1,by omega⟩
  have he : k = i.castSucc.succ := by ext; simp [i]; omega
  rw [he,vertices_inside,vertices_inside]
  exact h i (by simp [i]; omega)

theorem signed_edge {e : Fin 7} (h : num z (.inr e) = num w (.inr e))
    (ho : orientation z (.inr e) = orientation w (.inr e)) :
    ((vertices z.1 z.2 e.castSucc).val:ℤ) - (vertices z.1 z.2 e.succ).val =
    ((vertices w.1 w.2 e.castSucc).val:ℤ) - (vertices w.1 w.2 e.succ).val := RandomTree.Placement.oriented (diff.inj h) ho

theorem recover_pin (hp : z.1 = w.1) (h : num z r = num w r)
    (ho : orientation z r = orientation w r) {i : Fin 6} (hi : feeds r i = true)
    (he : ∀ j, feeds r j = true → j ≠ i → z.2 j = w.2 j) : z.2 i = w.2 i := by
  cases r with
  | inl a =>
    simp only [feeds,decide_eq_true_eq] at hi
    subst a
    exact pos.inj h
  | inr e =>
    have ha := signed_edge h ho
    simp only [feeds,decide_eq_true_eq] at hi he
    rcases hi with hi|hi
    · have hl := vertices_agree hp e.castSucc (fun j hj =>
        he j (Or.inr hj) (by intro he; subst j; simp at hj; omega))
      have hi' : e.succ = i.castSucc.succ := by ext; simp [hi]
      rw [hl,hi',vertices_inside,vertices_inside] at ha
      exact Fin.ext (by omega)
    have hr := vertices_agree hp e.succ (fun j hj =>
      he j (Or.inl (by simpa using hj)) (by intro he; subst j; simp at hj; omega))
    have hi' : e.castSucc = i.castSucc.succ := by ext; simp [hi]
    rw [hr,hi',vertices_inside,vertices_inside] at ha
    exact Fin.ext (by omega)

theorem recover_boundary (hb : Boundary r s) (hu : Separated U) (hz : pair z.1 ∈ U) (hw : pair w.1 ∈ U)
    (hr : num z r = num w r) (hs : num z s = num w s)
    (ho : orientation z s = orientation w s) : z.1 = w.1 := by
  apply hu _ hz _ hw
  rcases hb with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    have he := signed_edge hs ho
    change (z.1.1.val:ℤ) - (z.2 0).val = (w.1.1.val:ℤ) - (w.2 0).val at he
    rw [show z.2 0 = w.2 0 from pos.inj hr] at he
    exact Fin.ext (by omega)
  right
  have he := signed_edge hs ho
  change ((z.2 5).val:ℤ) - z.1.2.val = ((w.2 5).val:ℤ) - w.1.2.val at he
  rw [show z.2 5 = w.2 5 from pos.inj hr] at he
  exact Fin.ext (by omega)

theorem decode_single (hp : z.1 = w.1) (h : num z r = num w r)
    (ho : orientation z r = orientation w r) {i : Fin 6} (hi : feeds r i = true)
    (he : dropAt i z.2 = dropAt i w.2) : z = w := Prod.ext hp (recover he (recover_pin hp h ho hi (fun _ _ hj => dropAt_eq he hj)))

theorem decode_skew (hp : z.1 = w.1) (hr : num z r = num w r) (hs : num z s = num w s)
    (o₁ : orientation z r = orientation w r) (o₂ : orientation z s = orientation w s)
    {i j : Fin 6} (hi : feeds r i = true) (hj : feeds s j = true) (hx : feeds r j = false)
    (he : ∀ k, k ≠ i → k ≠ j → z.2 k = w.2 k) : z = w := by
  have ei := recover_pin hp hr o₁ hi (fun k hk hne => he k hne (by
    rintro rfl
    simp [hk] at hx))
  have hz (k) (hk : k ≠ j) : z.2 k = w.2 k := by
    by_cases hki : k = i
    · exact hki.symm ▸ ei
    exact he k hki hk
  have ej := recover_pin hp hs o₂ hj (fun k _ hk => hz k hk)
  refine Prod.ext hp ?_
  funext k
  by_cases hkj : k = j
  · exact hkj.symm ▸ ej
  exact hz _ hkj

end LargeTrees.Completion
