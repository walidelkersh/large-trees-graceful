import LargeTrees.LongChains.Labelling.Partial
import LargeTrees.LongChains.Rows.LabelVectors

/-!
# Classes 3/4: placed rows give a partial labelling

Rows of any scale, each with its own variables and requests. `pv ρ i none` is the packet of the variable `i`; if `i` is the centre of a gadget, `pv ρ i (some false)` and `pv ρ i (some true)`
are its sides with the labels `H-1-x` and `H-x`. A link with the constant `c` at its first end pays the request `Rq.fix _ _ c`. **`rows_part`**: outcomes with allowed and pairwise different slots label all these packets without a conflict.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- The variable `i` (or, for `some _`, the sides of its gadget) is labelled by the row. -/
def Act {J Req : Type} (f : Req → Rq J) (i : J) : Option Bool → Prop
  | none => ∃ q c, f q = .lab c i
  | some _ => ∃ q, f q = .lab 1 i

/-- Labels blocked by a slot. -/
def cell (H : ℕ) (x : Fin 4 × Fin H) : Set ℕ := {y | y = x.2.1 ∨ (x.1 = 1 ∧ (y = H - x.2.1 ∨ y = H - 1 - x.2.1))}

variable {V 𝓛 𝓡 : Type} {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {J Req : 𝓡 → Type}

theorem rows_part (hH : 0 < H) (f : ∀ ρ, Req ρ → Rq (J ρ)) (g : ∀ ρ, J ρ → Fin H) (M : Set 𝓡) (pv : ∀ ρ, J ρ → Option Bool → V) (lk : ∀ ρ, Req ρ → 𝓛) {S : Finset V} (good : Set (Fin 4 × Fin H))
    (hS : ∀ v, v ∈ S ↔ ∃ ρ ∈ M, ∃ i σ, Act (f ρ) i σ ∧ pv ρ i σ = v)
    (hpv : ∀ ρ ∈ M, ∀ ρ' ∈ M, ∀ i i' σ σ', Act (f ρ) i σ → Act (f ρ') i' σ' → pv ρ i σ = pv ρ' i' σ' → (⟨ρ, i, σ⟩ : (ρ : 𝓡) × J ρ × Option Bool) = ⟨ρ', i', σ'⟩)
    (hsl : ∀ ρ ∈ M, ∀ q x, (f ρ q).slot (g ρ) = some x → x ∈ good) (hbad : ∀ ρ ∈ M, ∀ q, ¬ (f ρ q).bad (g ρ))
    (hdis : ∀ ρ ∈ M, ∀ ρ' ∈ M, ∀ q q' x, (f ρ q).slot (g ρ) = some x → (f ρ' q').slot (g ρ') = some x → (⟨ρ, q⟩ : (ρ : 𝓡) × Req ρ) = ⟨ρ', q'⟩)
    (hcell : ∀ x ∈ good, ∀ y ∈ good, x.1 ≠ 3 → y.1 ≠ 3 → x ≠ y → Disjoint (cell H x) (cell H y)) (hc1 : ∀ x ∈ good, x.1 = 1 → 1 ≤ x.2.1 ∧ 2*x.2.1 ≠ H ∧ 2*x.2.1 + 1 ≠ H)
    (hl : ∀ l, Ins a b S l → ∃ ρ ∈ M, ∃ q, l = lk ρ q ∧ ((∃ i j σ τ, f ρ q = .len i j σ τ ∧ Act (f ρ) i σ ∧ Act (f ρ) j τ ∧
      ((a l = .inr (pv ρ i σ) ∧ b l = pv ρ j τ) ∨ (a l = .inr (pv ρ j τ) ∧ b l = pv ρ i σ))) ∨ ∃ i σ c, f ρ q = .fix i σ c ∧ Act (f ρ) i σ ∧ a l = .inl c ∧ b l = pv ρ i σ)) :
    ∃ q : V → ℕ, Part H a b S q ∧ (∀ ρ ∈ M, ∀ i σ, Act (f ρ) i σ → (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i)) ∧
      (∀ v ∈ S, ∃ ρ ∈ M, ∃ r x, (f ρ r).slot (g ρ) = some x ∧ x.1 ≠ 3 ∧ q v ∈ cell H x) ∧ ∀ l, Ins a b S l → ∃ ρ ∈ M, ∃ r x, (f ρ r).slot (g ρ) = some (3, x) ∧ llen a b q l = x.1 := by
  -- slot of an active variable
  have sl {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) : ∃ r c, f ρ r = .lab c i ∧ (f ρ r).slot (g ρ) = some (c.castSucc, g ρ i) ∧ (c.castSucc, g ρ i) ∈ good ∧ (σ ≠ none → c = 1) := by
    rcases σ with _ | σ
    · obtain ⟨r, c, h⟩ := h
      have h1 : (f ρ r).slot (g ρ) = some (c.castSucc, g ρ i) := by rw [h]; rfl
      exact ⟨r, c, h, h1, hsl ρ hρ r _ h1, fun h => absurd rfl h⟩
    · obtain ⟨r, h⟩ := h
      have h1 : (f ρ r).slot (g ρ) = some ((1 : Fin 3).castSucc, g ρ i) := by rw [h]; rfl
      exact ⟨r, 1, h, h1, hsl ρ hρ r _ h1, fun _ => rfl⟩
  have n3 (c : Fin 3) : c.castSucc ≠ (3 : Fin 4) := by fin_cases c <;> decide
  have vlr {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) : 0 ≤ vl H σ (g ρ i) ∧ vl H σ (g ρ i) < H := by
    obtain ⟨r, c, -, -, h3, h4⟩ := sl hρ h
    have h5 := (g ρ i).2
    rcases σ with _ | _ | _
    · unfold vl; dsimp only; omega
    · unfold vl; dsimp only; omega
    · have := (hc1 _ h3 (by rw [h4 (by simp)]; rfl)).1
      unfold vl; dsimp only at this ⊢; omega
  have vlc {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) {c : Fin 3} (hc : σ ≠ none → c = 1) : (vl H σ (g ρ i)).toNat ∈ cell H (c.castSucc, g ρ i) := by
    have h5 := (g ρ i).2
    rcases σ with _ | _ | _
    · left; unfold vl; dsimp only; omega
    · right; exact ⟨by rw [hc (by simp)]; rfl, .inr (by unfold vl; dsimp only; omega)⟩
    · right; exact ⟨by rw [hc (by simp)]; rfl, .inl (by unfold vl; dsimp only; omega)⟩
  let q : V → ℕ := fun v => if h : ∃ ρ ∈ M, ∃ i σ, Act (f ρ) i σ ∧ pv ρ i σ = v then (vl H h.choose_spec.2.choose_spec.choose (g h.choose h.choose_spec.2.choose)).toNat else 0
  have hq {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) : q (pv ρ i σ) = (vl H σ (g ρ i)).toNat := by
    have h1 : ∃ ρ' ∈ M, ∃ i' σ', Act (f ρ') i' σ' ∧ pv ρ' i' σ' = pv ρ i σ := ⟨ρ, hρ, i, σ, h, rfl⟩
    show (if h : _ then _ else _) = _
    rw [dif_pos h1]
    have h2 := h1.choose_spec.2.choose_spec.choose_spec
    have h3 := hpv _ h1.choose_spec.1 ρ hρ _ i _ σ h2.1 h h2.2
    exact congrArg (fun z : (ρ : 𝓡) × J ρ × Option Bool => (vl H z.2.2 (g z.1 z.2.1)).toNat) h3
  have hqz {ρ} (hρ : ρ ∈ M) {i σ} (h : Act (f ρ) i σ) : (q (pv ρ i σ) : ℤ) = vl H σ (g ρ i) := by rw [hq hρ h, Int.toNat_of_nonneg (vlr hρ h).1]
  have hls (l) (h : Ins a b S l) : ∃ ρ ∈ M, ∃ r, ∃ h' : llen a b q l < H, l = lk ρ r ∧ 0 < llen a b q l ∧ (f ρ r).slot (g ρ) = some (3, ⟨llen a b q l, h'⟩) := by
    obtain ⟨ρ, hρ, r, h2, ⟨i, j, σ, τ, h1, h3, h4, h5⟩ | ⟨i, σ, c, h1, h3, h5, h6⟩⟩ := hl l h
    · have e : llen a b q l = ln i j σ τ (g ρ) := by
        unfold llen ln
        rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · rw [h5, h6]; show ((q _ : ℤ) - (q _ : ℤ)).natAbs = _; rw [hqz hρ h3, hqz hρ h4]
        · rw [h5, h6]; show ((q _ : ℤ) - (q _ : ℤ)).natAbs = _; rw [hqz hρ h3, hqz hρ h4, ← Int.natAbs_neg, neg_sub]
      have h7 := hbad ρ hρ r
      rw [h1] at h7
      have h8 : ¬ (ln i j σ τ (g ρ) = 0 ∨ H ≤ ln i j σ τ (g ρ)) := h7
      have h9 : llen a b q l < H := by rw [e]; omega
      refine ⟨ρ, hρ, r, h9, h2, by rw [e]; omega, ?_⟩
      rw [h1]
      show (if h : ln i j σ τ (g ρ) < H then some ((3 : Fin 4), (⟨ln i j σ τ (g ρ), h⟩ : Fin H)) else none) = _
      rw [dif_pos (by rw [← e]; exact h9)]
      simp only [e]
    · have e : llen a b q l = fxl i σ c (g ρ) := by
        unfold llen fxl
        rw [h5, h6]; show ((c : ℤ) - (q _ : ℤ)).natAbs = _; rw [hqz hρ h3, ← Int.natAbs_neg, neg_sub]
      have h7 := hbad ρ hρ r
      rw [h1] at h7
      have h8 : ¬ (fxl i σ c (g ρ) = 0 ∨ H ≤ fxl i σ c (g ρ)) := h7
      have h9 : llen a b q l < H := by rw [e]; omega
      refine ⟨ρ, hρ, r, h9, h2, by rw [e]; omega, ?_⟩
      rw [h1]
      show (if h : fxl i σ c (g ρ) < H then some ((3 : Fin 4), (⟨fxl i σ c (g ρ), h⟩ : Fin H)) else none) = _
      rw [dif_pos (by rw [← e]; exact h9)]
      simp only [e]
  refine ⟨q, ⟨fun v => ?_, fun v hv v' hv' e => ?_, fun l h => ?_, fun l h l' h' e => ?_⟩, fun ρ hρ i σ h => hqz hρ h, fun v hv => ?_, fun l h => ?_⟩
  · by_cases hv : ∃ ρ ∈ M, ∃ i σ, Act (f ρ) i σ ∧ pv ρ i σ = v
    · obtain ⟨ρ, hρ, i, σ, h, rfl⟩ := hv
      have := vlr hρ h; have := hqz hρ h; omega
    · show (if h : _ then _ else _) < H
      rw [dif_neg hv]; exact hH
  · obtain ⟨ρ, hρ, i, σ, h, rfl⟩ := (hS v).1 (mem_coe.1 hv); obtain ⟨ρ', hρ', i', σ', h', rfl⟩ := (hS v').1 (mem_coe.1 hv')
    obtain ⟨r, c, k1, k2, k3, k4⟩ := sl hρ h; obtain ⟨r', c', k1', k2', k3', k4'⟩ := sl hρ' h'
    have m1 := vlc hρ h k4; have m2 := vlc hρ' h' k4'
    rw [← hq hρ h] at m1; rw [← hq hρ' h', ← e] at m2
    have e1 : ((c.castSucc, g ρ i) : Fin 4 × Fin H) = (c'.castSucc, g ρ' i') := Classical.byContradiction fun hne =>
      Set.disjoint_left.1 (hcell _ k3 _ k3' (n3 c) (n3 c') hne) m1 m2
    have e2 := hdis ρ hρ ρ' hρ' r r' _ k2 (by rw [k2', e1])
    obtain ⟨rfl, e3⟩ := Sigma.mk.inj_iff.1 e2
    obtain rfl := eq_of_heq e3
    rw [k1] at k1'
    injection k1' with _ e4
    subst e4
    have e5 : vl H σ (g ρ i) = vl H σ' (g ρ i) := by rw [← hqz hρ h, ← hqz hρ' h', e]
    have e6 : σ = σ' := by
      have hx := (g ρ i).2
      by_cases h1 : c = 1
      · obtain ⟨z1, z2, z3⟩ := hc1 _ k3 (by rw [h1]; rfl)
        dsimp only at z1 z2 z3
        rcases σ with _ | _ | _ <;> rcases σ' with _ | _ | _ <;> first | rfl | (exfalso; unfold vl at e5; dsimp only at e5; omega)
      · rcases σ with _ | σ
        · rcases σ' with _ | σ'
          · rfl
          · exact absurd ((Fin.castSucc_injective _ (congrArg Prod.fst e1 : c.castSucc = _)).trans (k4' (by simp))) h1
        · exact absurd (k4 (by simp)) h1
    rw [e6]
  · obtain ⟨ρ, -, r, h1, -, h2, -⟩ := hls l h; exact ⟨h2, h1⟩
  · obtain ⟨ρ, hρ, r, h1, h2, -, h3⟩ := hls l h; obtain ⟨ρ', hρ', r', h1', h2', -, h3'⟩ := hls l' h'
    have e1 := hdis ρ hρ ρ' hρ' r r' _ h3 (by rw [h3']; simp only [e])
    rw [h2, h2']
    exact congrArg (fun z : (ρ : 𝓡) × Req ρ => lk z.1 z.2) e1
  · obtain ⟨ρ, hρ, i, σ, h, rfl⟩ := (hS v).1 hv
    obtain ⟨r, c, k1, k2, k3, k4⟩ := sl hρ h
    exact ⟨ρ, hρ, r, _, k2, n3 c, by rw [hq hρ h]; exact vlc hρ h k4⟩
  · obtain ⟨ρ, hρ, r, h1, h2, -, h3⟩ := hls l h
    exact ⟨ρ, hρ, r, _, h3, rfl⟩

end LargeTrees.LongChains
