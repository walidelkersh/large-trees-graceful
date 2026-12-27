import LargeTrees.LongChains.Constants.FamilyAllotments
import LargeTrees.LongChains.Finish.MissingLongLengths
import LargeTrees.LongChains.Stage.SlotLoads

/-!
# Classes 3/4: long lengths of the bundle families

`bdFam_load`: the load of the family of a scale is `Bun.loadS`. `dld_bd`, `dld_bd_ne`: the load at a deficit and its support.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E] {I σ H U A : ℕ} {Q : ℕ → ℕ} {B : Bun J E} {η : ℕ → ℝ}

omit [DecidableEq J] in
theorem loadS_zero {j : ℕ} (h : η j = 0) (z : Fin 4 × Fin H) : B.loadS U Q η I σ j z = 0 := by
  have key : ∀ z : Fin 4 × Fin I, B.load U Q η I j z = 0 := fun z => by unfold Bun.load bl1 be1; simp [h]
  unfold Bun.loadS; split_ifs <;> first | rfl | exact key _

theorem bdFam_load (ok : B.Ok A) (hI0 : 0 < I) (hI : I + 2*σ = H) (h0 : 0 < H) (hU : 0 < U) (hQ0 : ∀ j, 0 < Q j) (hQ : ∀ j, Q j ≤ 2^j*U) (n : ℕ → ℕ) (j : ℕ) (hH : 0 < n j → 6*(A*(2^j*U)) + 1 < I) {cut : ℕ} {q : ℝ} {K Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω}
    {base : (Tr2 H → Ω) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (Tr2 H → Ω) → Option K} {al : Fin 4 × Fin H → K → ℝ} (pal : Pal cut q P base col al) (k : K) {N r s₁ : ℕ} {c p₀ : ℝ} (cl : Fin N) (W : Fin N → Fin 4 × Fin H → Prop)
    (hA : 1 ≤ A) (hn : n j ≤ r*(2^j*U)) (hσ : σ ≤ s₁*U) (hr : 64*A + 16*s₁ ≤ r) (hr' : Fintype.card J + Fintype.card E ≤ r) (h56 : 112 ≤ r) (hc : 1 ≤ c) (hcQ : ((2^j*U : ℕ):ℝ) ≤ c*Q j)
    (cap : ∀ z, 0 < B.loadS U Q (eta U n) I σ j z → B.loadS U Q (eta U n) I σ j z ≤ al z k ∧ p₀ ≤ al z k ∧ al z k ≤ 1) (z : Fin 4 × Fin H) :
    (bdFam ok hI0 hI h0 hU hQ0 hQ n j hH pal k cl W hA hn hσ hr hr' h56 hc hcQ cap).load z = B.loadS U Q (eta U n) I σ j z := by
  show ∑ ρ : Fin (n j), ∑ s, pr (rowL (St := Empty) (bdS B ok hI0 hI hU hQ0 j) (dumY h0)) (fun ω => (B.toRow.f one_pos s).slot ω = some z) = _
  by_cases h : 0 < n j
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; exact bd_slot ok hI0 hI h0 hU hQ0 hQ n (hH h) z
  · have h1 : n j = 0 := by omega
    haveI : IsEmpty (Fin (n j)) := ⟨fun ρ => h ρ.pos⟩
    rw [univ_eq_empty, sum_empty, loadS_zero (by unfold eta; rw [h1]; simp)]

variable {n r : ℕ} {c p₀ b : ℝ} {Ω : Type} [Fintype Ω] {P : Tr2 H → Law Ω}

omit [DecidableEq J] in
/-- Load at a deficit. -/
theorem dld_bd {D : Fam P H n r c p₀ b} {j : ℕ} (hD : ∀ x, D.load (3, x) = B.loadS U Q η I σ j (3, x)) (hI : I + 2*σ = H) {x : ℕ} (h1 : 2*σ < x) (h2 : x ≤ H) :
    dld D x = ∑ e, be1 U Q η (B.a (B.l e)) (B.a (B.r e)) j (dfc I (B.σ e) (B.τ e) false (H-x)) (dfc I (B.σ e) (B.τ e) true (H-x)) := by
  unfold dld
  rw [dif_pos ⟨by omega, h2⟩, hD, loadS_len, dif_pos (show H - x < I by omega), load_c3]

omit [DecidableEq J] in
/-- Support of the load. -/
theorem dld_bd_ne (ok : B.Ok A) (hU : 0 < U) (hQ : ∀ j, Q j ≤ 2^j*U) {D : Fam P H n r c p₀ b} {j : ℕ} (hD : ∀ z, D.load z = B.loadS U Q η I σ j z) (hI : I + 2*σ = H) {x : ℕ} (h : dld D x ≠ 0) :
    2*σ < x ∧ x ≤ 6*(A*(2^j*U)) + 2*σ + 2 ∧ (j = 0 ∨ 2^j*U + 2*σ ≤ x) := by
  unfold dld at h
  split_ifs at h with h1
  · rw [hD] at h
    have h2 := loadS_win ok hU hQ h
    rw [if_pos rfl] at h2
    obtain ⟨h3, h4, h5⟩ := h2
    dsimp only at h3 h4 h5
    refine ⟨by omega, by omega, h5.imp id fun h => by omega⟩
  · exact absurd rfl h

end LargeTrees.LongChains
