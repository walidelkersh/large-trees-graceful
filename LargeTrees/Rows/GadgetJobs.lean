import LargeTrees.Rows.GadgetUse
import LargeTrees.Rows.Pick

/-!
# All absorbers together use every object little
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C J : Type} [Fintype C] [Fintype J] {m l : ℕ} {u : C → Fin (m+1)} {K₀ K₁ : ℕ → Fin (m+1) → C → ℝ} {ϑ θ : C → ℝ}
  {G₀ G₁ : ℕ → Finset C} {W : Finset (Fin (m+1))} {β t₀ N : ℝ} {y : J → Fin (m+1)} {x₀ : J → Fin (m+1) → Fin (m+1)}
  {w : C → Fin (m+1) → Fin (m+1)} {x₂ : J → C → Fin (m+1)}

theorem sum_dl_mul (s : Fin (m+1)) (g : Fin (m+1) → ℝ) : ∑ x, dl s x * g x = g s := by
  rw [sum_eq_single s (fun x _ hx => by unfold dl; rw [if_neg hx, zero_mul]) (fun h => absurd (mem_univ _) h)]
  simp [dl]

/-- Data for the choice of one absorber per job. -/
structure Jobs (u : C → Fin (m+1)) (K₀ K₁ : ℕ → Fin (m+1) → C → ℝ) (ϑ θ : C → ℝ) (G₀ G₁ : ℕ → Finset C) (W : Finset (Fin (m+1)))
    (β t₀ : ℝ) (l : ℕ) (y : J → Fin (m+1)) (x₀ : J → Fin (m+1) → Fin (m+1)) (w : C → Fin (m+1) → Fin (m+1))
    (x₂ : J → C → Fin (m+1)) : Prop where
  nn₀ : ∀ j x c, 0 ≤ K₀ j x c
  nn₁ : ∀ j x c, 0 ≤ K₁ j x c
  le₀ : ∀ j x c, K₀ j x c ≤ if c ∈ G₀ j then θ c else 0
  le₁ : ∀ j x c, K₁ j x c ≤ if c ∈ G₁ j then θ c else 0
  one₀ : ∀ k < l, ∑ c ∈ G₀ k, θ c ≤ 1
  one₁ : ∀ k < l, ∑ c ∈ G₁ k, θ c ≤ 1
  th : ∀ c, 0 ≤ θ c ∧ θ c ≤ t₀
  vt : ∀ a, 0 ≤ ϑ a ∧ ϑ a ≤ t₀
  sum : ∑ a, ϑ a ≤ 1
  t0 : 0 ≤ t₀
  sp₀ : ∀ s t, flow u K₀ (dl s) l t ≤ 3 / ((m+1 : ℕ) : ℝ)
  sp₁ : ∀ s t, flow u K₁ (dl s) l t ≤ 3 / ((m+1 : ℕ) : ℝ)
  injx : ∀ T, Set.InjOn (x₀ T) W
  injw : ∀ a, ϑ a ≠ 0 → Set.InjOn (w a) W
  st₀ : Starts u K₀ (fun s => ∑ T, dl (y T) s) (Fintype.card J) β
  st₁ : Starts u K₁ (fun s => ∑ T, ∑ a, ϑ a * dl (x₂ T a) s) (Fintype.card J) β
  ends : ∀ v, ∑ T, ∑ a, ϑ a * dl (x₂ T a) v ≤ β

theorem Jobs.beta (h : Jobs u K₀ K₁ ϑ θ G₀ G₁ W β t₀ l y x₀ w x₂) : 0 ≤ β :=
  (sum_nonneg fun _ _ => sum_nonneg fun a _ => mul_nonneg (h.vt a).1 (dl_nonneg _ _)).trans (h.ends 0)

/-- One job, outer objects. -/
theorem Jobs.outer (h : Jobs u K₀ K₁ ϑ θ G₀ G₁ W β t₀ l y x₀ w x₂) (T : J) (v : Md C m) :
    ∑ d ∈ W, ∑ a, ϑ a * (ic (pc a = v) + ic (ln d = v) + ic (lb (x₀ T d) = v) + ic (lb (w a d) = v) + ic (lb (x₂ T a) = v)) ≤
      ((m+1 : ℕ) : ℝ) * t₀ + 3 + ((m+1 : ℕ) : ℝ) * ∑ a, ϑ a * ic (lb (x₂ T a) = v) := by
  have hW : (W.card : ℝ) ≤ ((m+1 : ℕ) : ℝ) := by
    have := card_le_univ W
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hc (f : Fin (m+1) → ℝ) (hf : ∀ d, 0 ≤ f d) (hf1 : ∑ d ∈ W, f d ≤ 1) : ∑ d ∈ W, ∑ a, ϑ a * f d ≤ 1 := by
    calc _ = (∑ a, ϑ a) * ∑ d ∈ W, f d := by rw [sum_mul_sum, sum_comm]
      _ ≤ 1 * 1 := mul_le_mul h.sum hf1 (sum_nonneg fun d _ => hf d) zero_le_one
      _ = 1 := one_mul 1
  have e1 : ∑ d ∈ W, ∑ a, ϑ a * ic (pc a = v) ≤ ((m+1 : ℕ) : ℝ) * t₀ := by
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul hW ?_ (sum_nonneg fun a _ => mul_nonneg (h.vt a).1 (ic_nonneg _)) (Nat.cast_nonneg _)
    rcases v with c' | v
    · rw [sum_eq_single c' (fun a _ ha => by rw [ic, if_neg (by simpa [pc] using ha), mul_zero]) (fun h => absurd (mem_univ _) h)]
      rw [ic, if_pos (show pc c' = Sum.inl c' from rfl), mul_one]; exact (h.vt c').2
    · rw [sum_eq_zero fun a _ => by rw [ic, if_neg (by simp [pc]), mul_zero]]; exact h.t0
  have e2 : ∑ d ∈ W, ∑ a, ϑ a * ic (ln d = v) ≤ 1 := hc _ (fun d => ic_nonneg _)
    (sum_ic_inj (f:=fun d => (ln d : Md C m)) (fun d _ d' _ h => Sum.inr_injective (Sum.inr_injective h)) v)
  have e3 : ∑ d ∈ W, ∑ a, ϑ a * ic (lb (x₀ T d) = v) ≤ 1 := hc _ (fun d => ic_nonneg _)
    (sum_ic_inj (f:=fun d => (lb (x₀ T d) : Md C m)) (fun d hd d' hd' h' => h.injx T hd hd' (Sum.inl_injective (Sum.inr_injective h'))) v)
  have e4 : ∑ d ∈ W, ∑ a, ϑ a * ic (lb (w a d) = v) ≤ 1 := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun a _ => ?_) h.sum
    rw [← mul_sum]
    by_cases ha : ϑ a = 0
    · rw [ha, zero_mul]
    · exact mul_le_of_le_one_right (h.vt a).1 (sum_ic_inj (f:=fun d => (lb (w a d) : Md C m))
        (fun d hd d' hd' h' => h.injw a ha hd hd' (Sum.inl_injective (Sum.inr_injective h'))) v)
  have e5 : ∑ d ∈ W, ∑ a, ϑ a * ic (lb (x₂ T a) = v) ≤ ((m+1 : ℕ) : ℝ) * ∑ a, ϑ a * ic (lb (x₂ T a) = v) := by
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hW (sum_nonneg fun a _ => mul_nonneg (h.vt a).1 (ic_nonneg _))
  simp only [mul_add, sum_add_distrib] at e1 e2 e3 e4 e5 ⊢
  linarith

/-- **Every object is used little by all jobs together.** -/
theorem Jobs.use (h : Jobs u K₀ K₁ ϑ θ G₀ G₁ W β t₀ l y x₀ w x₂) (v : Md C m) :
    ∑ T, ∑ x : Cho C m l, fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W (y T) (x₀ T) w (x₂ T) x * ic (v ∈ sob u (y T) (x₀ T) w (x₂ T) x) ≤
      Fintype.card J * (9 * t₀ + 27 / ((m+1 : ℕ) : ℝ)) + 9 * β + 6 * (l * (3 * β + Fintype.card J * t₀)) := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hv (a) := (h.vt a).1
  have hth (c) := (h.th c).1
  have hNb : ((m+1 : ℕ) : ℝ) * (3 / ((m+1 : ℕ) : ℝ)) = 3 := mul_div_cancel₀ _ hN.ne'
  have one (T : J) : ∑ x : Cho C m l, fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W (y T) (x₀ T) w (x₂ T) x * ic (v ∈ sob u (y T) (x₀ T) w (x₂ T) x) ≤
      (9 * t₀ + 27 / ((m+1 : ℕ) : ℝ) + 9 * ∑ a, ϑ a * ic (lb (x₂ T a) = v)) + 3 * ∑ e : Fin l → C, wtp u K₀ (y T) e * ic (v ∈ pobj u (y T) e) +
        3 * ∑ a, ϑ a * ∑ e : Fin l → C, wtp u K₁ (x₂ T a) e * ic (v ∈ pobj u (x₂ T a) e) := by
    have a1 := fw_outer (l:=l) (W:=W) (y:=y T) (x₀:=x₀ T) (w:=w) (x₂:=x₂ T) h.nn₀ h.nn₁ hv hN.le h.sp₀ h.sp₁
      (φ:=fun d a => ic (pc a = v) + ic (ln d = v) + ic (lb (x₀ T d) = v) + ic (lb (w a d) = v) + ic (lb (x₂ T a) = v))
      (fun d a => by have := ic_nonneg (pc a = v); have := ic_nonneg (ln d = v); have := ic_nonneg (lb (x₀ T d) = v)
                     have := ic_nonneg (lb (w a d) = v); have := ic_nonneg (lb (x₂ T a) = v); positivity)
    have a2 := fw_first (l:=l) (W:=W) (y:=y T) (x₀:=x₀ T) (w:=w) (x₂:=x₂ T) h.nn₀ hv hN.le h.sp₀ h.sp₁ (h.injx T)
      (ψ:=fun e => ic (v ∈ pobj u (y T) e)) (fun e => ic_nonneg _) h.sum
    have a3 := fw_second (l:=l) (W:=W) (y:=y T) (x₀:=x₀ T) (w:=w) (x₂:=x₂ T) h.nn₀ h.nn₁ hv hN.le h.sp₀ h.injw
      (ψ:=fun a e => ic (v ∈ pobj u (x₂ T a) e)) (fun a e => ic_nonneg _)
    rw [hNb] at a1 a2 a3
    have a4 := mul_le_mul_of_nonneg_left (h.outer T v) (show 0 ≤ 3 * (3 / ((m+1 : ℕ) : ℝ)) by positivity)
    have a5 : 3 * (3 / ((m+1 : ℕ) : ℝ)) * (((m+1 : ℕ) : ℝ) * t₀ + 3 + ((m+1 : ℕ) : ℝ) * ∑ a, ϑ a * ic (lb (x₂ T a) = v)) =
        9 * t₀ + 27 / ((m+1 : ℕ) : ℝ) + 9 * ∑ a, ϑ a * ic (lb (x₂ T a) = v) := by
      field_simp; ring
    rw [a5] at a4
    refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ic_sob (y T) (x₀ T) w (x₂ T) x v)
      (fw_nonneg h.nn₀ h.nn₁ hv hN.le x)) ?_
    simp only [mul_add (fw _ _ _ _ _ _ _ _ _ _ _) (_ + _) _, sum_add_distrib] at a1 ⊢
    simp only [mul_add, sum_add_distrib] at a1 a2 a3 a4 ⊢
    linarith
  refine (sum_le_sum fun T _ => one T).trans ?_
  have b1 : ∑ T, ∑ a, ϑ a * ic (lb (x₂ T a) = v) ≤ β := by
    rcases v with c' | v | d
    · rw [sum_eq_zero fun T _ => sum_eq_zero fun a _ => by rw [ic, if_neg (by simp [lb]), mul_zero]]; exact h.beta
    · refine le_trans (le_of_eq (sum_congr rfl fun T _ => sum_congr rfl fun a _ => ?_)) (h.ends v)
      simp only [ic, lb, dl, Sum.inr.injEq, Sum.inl.injEq, eq_comm]
    · rw [sum_eq_zero fun T _ => sum_eq_zero fun a _ => by rw [ic, if_neg (by simp [lb]), mul_zero]]; exact h.beta
  have b2 := h.st₀.use_all (l:=l) hth h.nn₀ h.le₀ h.one₀ (fun c => (h.th c).2) h.t0 v
  have b3 := h.st₁.use_all (l:=l) hth h.nn₁ h.le₁ h.one₁ (fun c => (h.th c).2) h.t0 v
  have c2 : ∑ s, (∑ T, dl (y T) s) * ∑ e : Fin l → C, wtp u K₀ s e * ic (v ∈ pobj u s e) =
      ∑ T, ∑ e : Fin l → C, wtp u K₀ (y T) e * ic (v ∈ pobj u (y T) e) := by
    simp only [sum_mul (s:=(univ : Finset J))]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_dl_mul (y T) fun s => ∑ e : Fin l → C, wtp u K₀ s e * ic (v ∈ pobj u s e)
  have c3 : ∑ s, (∑ T, ∑ a, ϑ a * dl (x₂ T a) s) * ∑ e : Fin l → C, wtp u K₁ s e * ic (v ∈ pobj u s e) =
      ∑ T, ∑ a, ϑ a * ∑ e : Fin l → C, wtp u K₁ (x₂ T a) e * ic (v ∈ pobj u (x₂ T a) e) := by
    simp only [sum_mul (s:=(univ : Finset J))]
    rw [sum_comm]
    refine sum_congr rfl fun T _ => ?_
    simp only [sum_mul (s:=(univ : Finset C))]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    simp only [mul_assoc]
    rw [← mul_sum, sum_dl_mul (x₂ T a) fun s => ∑ e : Fin l → C, wtp u K₁ s e * ic (v ∈ pobj u s e)]
  simp only at b2 b3
  rw [c2] at b2
  rw [c3] at b3
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- `pick` for weights: `A` is supported on allowed choices, `B` is a simpler upper bound. -/
theorem pick_weights {X V : Type} [Fintype X] [Fintype V] {A B : J → X → ℝ} {Z r Δ : ℝ} (hA : ∀ T x, 0 ≤ A T x)
    (hAB : ∀ T x, A T x ≤ B T x) (hZ : 0 < Z) (hz : ∀ T, Z ≤ ∑ x, A T x) (s : J → X → Finset V) (hr : ∀ T x, ((s T x).card : ℝ) ≤ r)
    (hu : ∀ v, ∑ T, ∑ x, B T x * ic (v ∈ s T x) ≤ Δ) (hΔ : 0 ≤ Δ) (hs : r * (Δ / Z) ≤ 1/4) :
    ∃ f : J → X, (∀ T, A T (f T) ≠ 0) ∧ ∀ T T', T ≠ T' → Disjoint (s T (f T)) (s T' (f T')) := by
  have hS (T) : 0 < ∑ x, A T x := hZ.trans_le (hz T)
  let P (T : J) : RandomTree.Colour.Law X :=
    ⟨fun x => A T x / ∑ x, A T x, fun x => div_nonneg (hA T x) (hS T).le, by rw [← sum_div, div_self (hS T).ne']⟩
  have key (T : J) (v : V) : Rows.use P s T v ≤ (∑ x, B T x * ic (v ∈ s T x)) / Z := by
    rw [sum_div]
    refine sum_le_sum fun x _ => ?_
    show A T x / (∑ x, A T x) * (if v ∈ s T x then 1 else 0) ≤ _
    rw [div_mul_eq_mul_div]
    refine div_le_div₀ (mul_nonneg ((hA T x).trans (hAB T x)) (ic_nonneg _)) ?_ hZ (hz T)
    unfold ic
    split
    · simpa using hAB T x
    · simp
  obtain ⟨f, hf, hd⟩ := pick P s (r:=r) (δ:=Δ/Z) (fun T x _ => hr T x) (fun v => (sum_le_sum fun T _ => key T v).trans (by
    rw [← sum_div]; exact div_le_div_of_nonneg_right (hu v) hZ.le)) hs (by positivity)
  exact ⟨f, fun T h2 => hf T (by show A T (f T) / _ = 0; rw [h2, zero_div]), hd⟩

/-- **Disjoint absorbers.** If the allowed choices of every job have weight at least `Z`, all jobs can choose at once. -/
theorem Jobs.choose (h : Jobs u K₀ K₁ ϑ θ G₀ G₁ W β t₀ l y x₀ w x₂) (ok' : J → Cho C m l → Prop) {Z : ℝ} (hZ : 0 < Z)
    (hz : ∀ T, Z ≤ ∑ x : Cho C m l, if ok' T x then fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W (y T) (x₀ T) w (x₂ T) x else 0)
    (hs : ((5 + 6*l : ℕ) : ℝ) * ((Fintype.card J * (9 * t₀ + 27 / ((m+1 : ℕ) : ℝ)) + 9 * β + 6 * (l * (3 * β + Fintype.card J * t₀))) / Z) ≤ 1/4) :
    ∃ f : J → Cho C m l, (∀ T, ok' T (f T) ∧ fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W (y T) (x₀ T) w (x₂ T) (f T) ≠ 0) ∧
      ∀ T T', T ≠ T' → Disjoint (sob u (y T) (x₀ T) w (x₂ T) (f T)) (sob u (y T') (x₀ T') w (x₂ T') (f T')) := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hfw (T : J) (x : Cho C m l) := fw_nonneg (u:=u) (W:=W) (y:=y T) (x₀:=x₀ T) (w:=w) (x₂:=x₂ T) h.nn₀ h.nn₁ (fun a => (h.vt a).1) hN.le x
  have hβ := h.beta
  have ht := h.t0
  obtain ⟨f, hf, hd⟩ := pick_weights
    (A:=fun T x => if ok' T x then fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W (y T) (x₀ T) w (x₂ T) x else 0)
    (B:=fun T x => fw u K₀ K₁ ϑ ((m+1 : ℕ) : ℝ) W (y T) (x₀ T) w (x₂ T) x)
    (fun T x => by dsimp only; split; exact hfw T x; exact le_rfl) (fun T x => by dsimp only; split; exact le_rfl; exact hfw T x) hZ hz
    (fun T x => sob u (y T) (x₀ T) w (x₂ T) x) (fun T x => by exact_mod_cast card_sob (u:=u) (y T) (x₀ T) w (x₂ T) x) h.use (by positivity) hs
  refine ⟨f, fun T => ?_, hd⟩
  have h1 := hf T
  have h2 : ok' T (f T) := Classical.byContradiction fun h2 => h1 (if_neg h2)
  rw [if_pos h2] at h1
  exact ⟨h2, h1⟩

end LargeTrees.Rows
