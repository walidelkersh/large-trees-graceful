import LargeTrees.Rows.Loss
import LargeTrees.Rows.Survive

/-!
# Available paths

For a typical colouring and any removals that pass the one-step test, every two available labels of equal parity are joined
by a constant share of the paths along every choice of separated targets.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ : ℝ}

/-- The colours `Y` keep the weight `c₁` of paths along all separated targets with ends in `As`. -/
def Keeps (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (l r : ℕ) (lo hi Δ : ℤ) (c₁ : ℝ) (As Y : Finset (Nm m)) : Prop :=
  ∀ f : Fin (l+1) → Fin (m+1), Tg {0} lo hi Δ f → ((1 : Fin 3), f 0) ∈ As → ((1 : Fin 3), f (Fin.last l)) ∈ As →
    c₁ ≤ val (fun e : Fin l → C => pat u (f 0) e) (bw u θ G r f) Y

/-- One-step test at the label `x`: `X` is removed, and the copies in `Uc` are used. -/
def StepTest (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (L : ℕ) (X : Finset (Nm m)) (Uc : C → Prop) (τ : ℝ)
    (x : Fin (m+1)) : Prop :=
  ∀ j < L, ∑ c, (if c ∈ G j ∧ ok x (u c) ∧ Stop u (fun y => ((1 : Fin 3), y) ∉ X) (fun d => ((2 : Fin 3), d) ∉ X) Uc x c
    then θ c else 0) ≤ τ

variable {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ} {c₁ τ : ℝ}

/-- The paths whose pattern lies in `Y`, avoids `X`, and uses no copy of `Uc`. -/
def Use (u : C → Fin (m+1)) (Y X : Finset (Nm m)) (Uc : C → Prop) (s : Fin (m+1)) {l : ℕ} (e : Fin l → C) : Prop :=
  pat u s e ⊆ Y \ X ∧ ∀ j, ¬ Uc (e j)

/-- **Available paths keep a constant weight.** -/
theorem Centres.available {As : Finset (Nm m)} (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p ≤ l) (hτ : 0 ≤ τ)
    (hY : Keeps u θ (fun j => G (i+j)) l r lo hi Δ c₁ As Y) (hAY : Y ⊆ As)
    (hT : ∀ x, ((1 : Fin 3), x) ∈ Y \ X → StepTest u θ G L X Uc τ x)
    {f : Fin (l+1) → Fin (m+1)} (hf : Tg {0} lo hi Δ f) (hs : ((1 : Fin 3), f 0) ∈ Y \ X) (ht : ((1 : Fin 3), f (Fin.last l)) ∈ Y \ X) :
    c₁ - l * (6*τ) ≤ ∑ e : Fin l → C, if Use u Y X Uc (f 0) e then bw u θ (fun j => G (i+j)) r f e else 0 := by
  have hK (j x c) : 0 ≤ ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c := ker_nonneg h.nn j x c
  have h1 := hY f hf (hAY (mem_sdiff.1 hs).1) (hAY (mem_sdiff.1 ht).1)
  have h2 := h.loss (i:=i) (l:=l) (K:=ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r))) (Av:=fun y => ((1 : Fin 3), y) ∉ X)
    (Al:=fun d => ((2 : Fin 3), d) ∉ X) (Uc:=Uc) (Dm:=fun x => ((1 : Fin 3), x) ∈ Y \ X) hK (ker_le h.nn) hi' hl hτ
    (fun x hx j hj => hT x hx (i+j) (by omega)) (mem_sdiff.1 hs).2 (mem_sdiff.1 ht).2 hs ht
  have h3 : val (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) Y ≤
      ∑ e : Fin l → C, ((if Use u Y X Uc (f 0) e then bw u θ (fun j => G (i+j)) r f e else 0) +
        if (∀ j, 1 ≤ j → j < l → ((1 : Fin 3), lab u (f 0) e j) ∉ X → ((1 : Fin 3), lab u (f 0) e j) ∈ Y \ X) ∧
          ¬ Free u (fun y => ((1 : Fin 3), y) ∉ X) (fun d => ((2 : Fin 3), d) ∉ X) Uc (f 0) e
        then pw u (ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r))) (f 0) (f (Fin.last l)) e else 0) := by
    refine sum_le_sum fun e _ => ?_
    have h0 : 0 ≤ bw u θ (fun j => G (i+j)) r f e := pw_nonneg hK _ _ e
    by_cases h4 : pat u (f 0) e ⊆ Y
    swap
    · rw [if_neg h4]
      exact add_nonneg (by split; exact h0; exact le_rfl) (by split; exact h0; exact le_rfl)
    rw [if_pos h4]
    have hlab (j : ℕ) (hj1 : 1 ≤ j) (hj : j < l) : ((1 : Fin 3), lab u (f 0) e j) ∈ pat u (f 0) e :=
      mem_union_left _ (mem_image.2 ⟨⟨j, hj⟩, mem_filter.2 ⟨mem_univ _, hj1⟩, rfl⟩)
    by_cases h5 : Free u (fun y => ((1 : Fin 3), y) ∉ X) (fun d => ((2 : Fin 3), d) ∉ X) Uc (f 0) e
    · have h6 : Use u Y X Uc (f 0) e := by
        refine ⟨fun v hv => mem_sdiff.2 ⟨h4 hv, ?_⟩, h5.copy⟩
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨j, hj, rfl⟩ := mem_image.1 hv
          exact h5.lab j (mem_filter.1 hj).2 j.2
        · obtain ⟨j, _, rfl⟩ := mem_image.1 hv
          exact h5.len j
      rw [if_pos h6, if_neg fun h7 => h7.2 h5, add_zero]
    · rw [if_pos (⟨fun j h6 h7 h8 => mem_sdiff.2 ⟨h4 (hlab j h6 h7), h8⟩, h5⟩ : _ ∧ _)]
      have : 0 ≤ if Use u Y X Uc (f 0) e then bw u θ (fun j => G (i+j)) r f e else 0 := by split; exact h0; exact le_rfl
      unfold bw at this ⊢
      linarith
  rw [sum_add_distrib] at h3
  exact sub_le_iff_le_add.2 (h1.trans (h3.trans (add_le_add_left
    ((le_of_eq (sum_congr rfl fun e _ => by congr)).trans h2) _)))

end LargeTrees.Rows
