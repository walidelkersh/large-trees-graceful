import LargeTrees.Rows.Absorbers
import LargeTrees.Rows.GadgetLower

/-!
# Spread of a potential on labels, through available paths
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ c₁ c₂ τ t₀ : ℝ}
  {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ}

variable (u) in
/-- All rows inside a set of copies, labels and lengths. -/
def rowsM (I : Finset (Md C m)) : Finset (Md C m × Md C m × Md C m) :=
  univ.filter fun e => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ I

theorem mem_rowsM {I : Finset (Md C m)} {e : Md C m × Md C m × Md C m} :
    e ∈ rowsM u I ↔ (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ I := mem_filter.trans (and_iff_right (mem_univ _))

/-- The row of a label and a centre. -/
def rw' (u : C → Fin (m+1)) (x : Fin (m+1)) (c : C) : Md C m × Md C m × Md C m := (pc c, lb x, ln (dst x (u c)))

omit [Fintype C] in
theorem rw'_row (x : Fin (m+1)) (c : C) : (med u).IsRow (rw' u x c).1 (rw' u x c).2.1 (rw' u x c).2.2 := ⟨rfl, rfl, rfl, rfl⟩

theorem rw'_mem {I : Finset (Md C m)} {x : Fin (m+1)} {c : C} (h0 : pc c ∈ I) (h1 : lb x ∈ I) (h2 : ln (dst x (u c)) ∈ I) :
    rw' u x c ∈ rowsM u I := mem_rowsM.2 ⟨rw'_row x c, by
  intro v hv
  simp only [rw', tri, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  exacts [h0, h1, h2]⟩

/-- Value of the row of a label and a centre. -/
def psi (u : C → Fin (m+1)) (I : Finset (Md C m)) (pot : Md C m → ℝ) (x : Fin (m+1)) (c : C) : ℝ :=
  if rw' u x c ∈ rowsM u I then |tot pot (rw' u x c)| else 0

theorem psi_nonneg (I : Finset (Md C m)) (pot : Md C m → ℝ) (x : Fin (m+1)) (c : C) : 0 ≤ psi u I pot x c := by
  unfold psi; split; exact abs_nonneg _; exact le_rfl

theorem sum_psi (I : Finset (Md C m)) (pot : Md C m → ℝ) : ∑ c, ∑ x, psi u I pot x c ≤ ∑ e ∈ rowsM u I, |tot pot e| := by
  rw [← Fintype.sum_prod_type' (f:=fun c x => psi u I pot x c)]
  have h0 : ∑ z : C × Fin (m+1), psi u I pot z.2 z.1 = ∑ z ∈ univ.filter (fun z : C × Fin (m+1) => rw' u z.2 z.1 ∈ rowsM u I), |tot pot (rw' u z.2 z.1)| := by
    rw [sum_filter]
    exact sum_congr rfl fun z _ => by unfold psi; congr
  rw [h0]
  have hi : Set.InjOn (fun z : C × Fin (m+1) => rw' u z.2 z.1) (univ.filter fun z : C × Fin (m+1) => rw' u z.2 z.1 ∈ rowsM u I) := by
    intro z _ z' _ h
    have h1 := Prod.ext_iff.1 h
    exact Prod.ext (pc_inj h1.1) (lb_inj (Prod.ext_iff.1 h1.2).1)
  rw [← sum_image (f:=fun e => |tot pot e|) hi]
  exact sum_le_sum_of_subset_of_nonneg (fun e he => by
    obtain ⟨z, hz, rfl⟩ := mem_image.1 he
    exact (mem_filter.1 hz).2) fun _ _ _ => abs_nonneg _

theorem sum_psi_nxt (I : Finset (Md C m)) (pot : Md C m → ℝ) (c : C) :
    ∑ x, (if ok x (u c) then psi u I pot (nxt x (u c)) c else 0) ≤ ∑ x, psi u I pot x c := by
  rw [← sum_filter]
  have hi : Set.InjOn (fun x => nxt x (u c)) (univ.filter fun x => ok x (u c)) := by
    intro x hx y hy h
    have h1 := (nxt_nxt (mem_filter.1 (mem_coe.1 hx)).2).2
    have h2 := (nxt_nxt (mem_filter.1 (mem_coe.1 hy)).2).2
    dsimp only at h
    rw [← h1, h, h2]
  rw [← sum_image (f:=fun x => psi u I pot x c) hi]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => psi_nonneg _ _ _ _

/-- One step costs two rows. -/
theorem step_cost {I : Finset (Md C m)} (pot : Md C m → ℝ) {x : Fin (m+1)} {c : C} (hok : ok x (u c)) (h0 : pc c ∈ I) (h1 : lb x ∈ I)
    (h2 : ln (dst x (u c)) ∈ I) (h3 : lb (nxt x (u c)) ∈ I) :
    |pot (lb x) - pot (lb (nxt x (u c)))| ≤ psi u I pot x c + psi u I pot (nxt x (u c)) c := by
  have hd := dst_nxt hok
  unfold psi
  rw [if_pos (rw'_mem h0 h1 h2), if_pos (rw'_mem h0 h3 (hd ▸ h2))]
  have h4 : pot (lb x) - pot (lb (nxt x (u c))) = tot pot (rw' u x c) - tot pot (rw' u (nxt x (u c)) c) := by
    simp only [tot, rw', hd]; ring
  rw [h4]
  exact abs_sub _ _

/-- One available path. -/
theorem path_cost (pot : Md C m → ℝ) {s : Fin (m+1)} {e : Fin l → C} (ho : ∀ j : Fin l, ok (lab u s e j) (u (e j)))
    (hu : Use u Y X Uc s e) (hs : ((1 : Fin 3), s) ∈ Y \ X) (ht : ((1 : Fin 3), lab u s e l) ∈ Y \ X) :
    |pot (lb s) - pot (lb (lab u s e l))| ≤
      ∑ j : Fin l, (psi u (gav Y X Uc) pot (lab u s e j) (e j) + psi u (gav Y X Uc) pot (nxt (lab u s e j) (u (e j))) (e j)) := by
  have hlab (j : ℕ) (hj : j ≤ l) : (lb (lab u s e j) : Md C m) ∈ gav Y X Uc := by
    rw [gav_lb]
    rcases Nat.eq_zero_or_pos j with rfl | h1
    · exact hs
    · rcases Nat.lt_or_ge j l with h2 | h2
      · exact hu.1 (mem_union_left _ (mem_image.2 ⟨⟨j, h2⟩, mem_filter.2 ⟨mem_univ _, h1⟩, rfl⟩))
      · obtain rfl : j = l := by omega
        exact ht
  have h1 : pot (lb s) - pot (lb (lab u s e l)) = ∑ j : Fin l, (pot (lb (lab u s e j)) - pot (lb (lab u s e (j+1)))) := by
    rw [Fin.sum_univ_eq_sum_range fun j => pot (lb (lab u s e j)) - pot (lb (lab u s e (j+1))), sum_range_sub']
    rfl
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have h2 := lab_next (u:=u) s j.2 e
  have h3 := hlab (j+1) j.2
  rw [h2] at h3 ⊢
  exact step_cost pot (ho j) (gav_pc.2 (hu.2 j)) (hlab j j.2.le)
    (gav_ln.2 (hu.1 (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))) h3

omit [Fintype C] in
theorem sum_pth (K : ℕ → Fin (m+1) → C → ℝ) (s : Fin (m+1)) (e : Fin l → C) : ∑ t, pth u K s t e = wtp u K s e := by
  unfold pth
  rw [sum_ite_eq, if_pos (mem_univ _)]

/-- A step quantity over all paths from all labels. -/
theorem all_steps {K : ℕ → Fin (m+1) → C → ℝ} {G' : ℕ → Finset C} (hθ : ∀ c, 0 ≤ θ c) (ht : ∀ c, θ c ≤ t₀) (h1 : ∀ k < l, ∑ c ∈ G' k, θ c ≤ 1)
    (hK : ∀ j x c, 0 ≤ K j x c) (hK' : ∀ j x c, K j x c ≤ if c ∈ G' j then θ c else 0) {Φ : Fin (m+1) → C → ℝ} (hΦ : ∀ x c, 0 ≤ Φ x c)
    (ht0 : 0 ≤ t₀) (j : Fin l) : ∑ s, ∑ e : Fin l → C, wtp u K s e * Φ (lab u s e j) (e j) ≤ t₀ * ∑ c, ∑ x, if ok x (u c) then Φ x c else 0 := by
  have h2 (s : Fin (m+1)) : ∑ e : Fin l → C, wtp u K s e * Φ (lab u s e j) (e j) ≤
      ∑ x, flow u K (dl s) j x * ∑ c, if ok x (u c) then K j x c * Φ x c else 0 := by
    obtain ⟨j, hj⟩ := j
    obtain ⟨n, rfl⟩ : ∃ n, l = j+1+n := ⟨l-(j+1), by omega⟩
    exact wtp_step hθ hK hK' hΦ s h1
  refine (sum_le_sum fun s _ => h2 s).trans ?_
  rw [sum_comm]
  have h3 (x : Fin (m+1)) : ∑ s, flow u K (dl s) j x * ∑ c, (if ok x (u c) then K j x c * Φ x c else 0) ≤
      ∑ c, t₀ * if ok x (u c) then Φ x c else 0 := by
    rw [← sum_mul]
    have h4 : 0 ≤ ∑ c, (if ok x (u c) then K j x c * Φ x c else 0) := sum_nonneg fun c _ => by
      split; exact mul_nonneg (hK _ _ _) (hΦ _ _); exact le_rfl
    refine (mul_le_of_le_one_left h4 (flow_from_all hθ h1 hK hK' j j.2.le x)).trans (sum_le_sum fun c _ => ?_)
    split
    · refine mul_le_mul_of_nonneg_right ((hK' _ _ _).trans ?_) (hΦ _ _)
      split; exact ht c; exact ht0
    · rw [mul_zero]
  refine (sum_le_sum fun x _ => h3 x).trans (le_of_eq ?_)
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun c _ => by rw [mul_sum]

/-- **Labels of one parity**: a potential varies no more than its values on rows. -/
theorem Centres.label_spread {As : Finset (Nm m)} (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p ≤ l) (hS : Size m l r lo hi Δ) (hτ : 0 ≤ τ)
    (hY : Keeps u θ (fun j => G (i+j)) l r lo hi Δ c₁ As Y) (hAY : Y ⊆ As) (hT : ∀ x, ((1 : Fin 3), x) ∈ Y \ X → StepTest u θ G L X Uc τ x)
    (hc : c₂ + l * (6*τ) ≤ c₁) (hc2 : 0 < c₂) (ht : ∀ c, θ c ≤ t₀) (ht0 : 0 ≤ t₀) (pot : Md C m → ℝ) {A : Finset (Fin (m+1))}
    (hA : ∀ s ∈ A, ((1 : Fin 3), s) ∈ Y \ X) (hp : ∀ s ∈ A, ∀ t ∈ A, s.val % 2 = t.val % 2) :
    ∑ s ∈ A, ∑ t ∈ A, |pot (lb s) - pot (lb t)| ≤
      ((m+1 : ℕ) : ℝ) / c₂ * (l * (t₀ * (2 * ∑ e ∈ rowsM u (gav Y X Uc), |tot pot e|))) := by
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  set I := gav Y X Uc with hI
  let Φ (x : Fin (m+1)) (c : C) : ℝ := if ok x (u c) then psi u I pot x c + psi u I pot (nxt x (u c)) c else 0
  have hΦ (x c) : 0 ≤ Φ x c := by dsimp only [Φ]; split; exact add_nonneg (psi_nonneg _ _ _ _) (psi_nonneg _ _ _ _); exact le_rfl
  have hK (j x c) : 0 ≤ fk θ G u i j x c := ker_nonneg h.nn j x c
  have hK' (j x c) : fk θ G u i j x c ≤ if c ∈ G (i+j) then θ c else 0 := ker_le h.nn j x c
  have h1 (s) (hs : s ∈ A) (t) (ht' : t ∈ A) : c₂ / ((m+1 : ℕ) : ℝ) * |pot (lb s) - pot (lb t)| ≤
      ∑ e : Fin l → C, pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) := by
    obtain ⟨f, f0, fl, hf⟩ := hS.targets (Av:=∅) (hp s hs t ht') (by simp)
    have h2 := h.path_lower hi' hl hτ hY hAY hT hc f0 fl hf (hA s hs) (hA t ht')
    refine (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun e _ => ?_
    have h3 : 0 ≤ pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) :=
      mul_nonneg (pth_nonneg hK s t e) (sum_nonneg fun j _ => hΦ _ _)
    split
    · next h4 =>
        obtain ⟨h5, h6⟩ := pw_ne h4.1
        subst f0
        rw [fl] at h5
        refine mul_le_mul_of_nonneg_left ?_ (pth_nonneg hK _ t e)
        have h7 := path_cost pot (fun j => (h6 j).1) h4.2 (hA _ hs) (by rw [h5]; exact hA t ht')
        rw [h5] at h7
        refine h7.trans (sum_le_sum fun j _ => ?_)
        dsimp only [Φ]
        rw [if_pos (h6 j).1]
    · rw [zero_mul]; exact h3
  have h2 : ∑ s ∈ A, ∑ t ∈ A, c₂ / ((m+1 : ℕ) : ℝ) * |pot (lb s) - pot (lb t)| ≤
      l * (t₀ * (2 * ∑ e ∈ rowsM u I, |tot pot e|)) := by
    calc _ ≤ ∑ s ∈ A, ∑ t ∈ A, ∑ e : Fin l → C, pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) :=
          sum_le_sum fun s hs => sum_le_sum fun t ht' => h1 s hs t ht'
      _ ≤ ∑ s, ∑ t, ∑ e : Fin l → C, pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) := by
          have h3 (s t) : 0 ≤ ∑ e : Fin l → C, pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) :=
            sum_nonneg fun e _ => mul_nonneg (pth_nonneg hK s t e) (sum_nonneg fun j _ => hΦ _ _)
          exact (sum_le_sum fun s _ => sum_le_sum_of_subset_of_nonneg (subset_univ A) fun t _ _ => h3 s t).trans
            (sum_le_sum_of_subset_of_nonneg (subset_univ A) fun s _ _ => sum_nonneg fun t _ => h3 s t)
      _ = ∑ j : Fin l, ∑ s, ∑ e : Fin l → C, wtp u (fk θ G u i) s e * Φ (lab u s e j) (e j) := by
          have h3 (s : Fin (m+1)) : ∑ t, ∑ e : Fin l → C, pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) =
              ∑ j : Fin l, ∑ e : Fin l → C, wtp u (fk θ G u i) s e * Φ (lab u s e j) (e j) := by
            calc _ = ∑ e : Fin l → C, ∑ t, pth u (fk θ G u i) s t e * ∑ j : Fin l, Φ (lab u s e j) (e j) := sum_comm
              _ = ∑ e : Fin l → C, ∑ j : Fin l, wtp u (fk θ G u i) s e * Φ (lab u s e j) (e j) :=
                  sum_congr rfl fun e _ => by rw [← sum_mul, sum_pth, mul_sum]
              _ = _ := sum_comm
          exact (sum_congr rfl fun s _ => h3 s).trans sum_comm
      _ ≤ ∑ j : Fin l, t₀ * ∑ c, ∑ x, (if ok x (u c) then Φ x c else 0) := sum_le_sum fun j _ =>
          all_steps h.nn ht (fun k hk => (h.one (i+k) (by omega)).le) hK hK' hΦ ht0 j
      _ ≤ ∑ j : Fin l, t₀ * (2 * ∑ e ∈ rowsM u I, |tot pot e|) := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ ht0
      _ = l * (t₀ * (2 * ∑ e ∈ rowsM u I, |tot pot e|)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 (c : C) : ∑ x, (if ok x (u c) then Φ x c else 0) ≤ 2 * ∑ x, psi u I pot x c := by
      have h5 : ∑ x, (if ok x (u c) then Φ x c else 0) ≤ ∑ x, (psi u I pot x c + if ok x (u c) then psi u I pot (nxt x (u c)) c else 0) :=
        sum_le_sum fun x _ => by
          by_cases h6 : ok x (u c)
          · simp only [Φ, if_pos h6]; exact le_rfl
          · rw [if_neg h6, if_neg h6, add_zero]; exact psi_nonneg _ _ _ _
      rw [sum_add_distrib] at h5
      linarith only [h5, sum_psi_nxt (u:=u) I pot c]
    refine (sum_le_sum fun c _ => h4 c).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_psi I pot) zero_le_two
  simp only [← mul_sum] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hc2]
  rw [div_mul_eq_mul_div, div_le_iff₀ hN] at h2
  linarith only [h2]

end LargeTrees.Rows
