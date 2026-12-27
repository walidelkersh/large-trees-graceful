import LargeTrees.Rows.Medium.ListsAfterEdits

/-!
# Paths after edits
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Rounding
open scoped Classical

variable {C C' : Type} [Fintype C] [Fintype C'] {m J : ℕ} {u : C → Fin (m+1)} {ι : C' → C} {Uc : C → Prop} {ρ ν : ℝ} {Gd X : Finset (Nm m)}
  {θ : C → ℝ} {G : ℕ → Finset C} {L p l r : ℕ} {ε c₀ : ℝ} {lo hi Δ : ℤ}

omit [Fintype C] [Fintype C'] in
theorem lab_comp (s : Fin (m+1)) (e : Fin l → C') : ∀ j, lab u s (fun i => ι (e i)) j = lab (fun c => u (ι c)) s e j
  | 0 => rfl
  | j+1 => by simp only [lab, lab_comp s e j]

omit [Fintype C] [Fintype C'] in
theorem pat_comp (s : Fin (m+1)) (e : Fin l → C') : pat u s (fun i => ι (e i)) = pat (fun c => u (ι c)) s e := by
  unfold pat; simp only [lab_comp]

omit [Fintype C] in
/-- Weights grow when copies are rejected. -/
theorem bw_comp (hθ : ∀ c, 0 ≤ θ c) (hd : ∀ i < L, ∀ j < i, Disjoint (G j) (G i)) (hs : ∀ j < L, rj θ G Uc j < 1) {i : ℕ} (hi' : i + l ≤ L)
    (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C') :
    bw u θ (fun j => G (i+j)) r f (fun j => ι (e j)) ≤ bw (fun c => u (ι c)) (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) r f e := by
  unfold bw pw wtp
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [lab_comp]
  split
  · refine prod_le_prod (fun j _ => ?_) fun j _ => ?_
    · split; exact ker_nonneg hθ _ _ _; exact le_rfl
    · rw [lab_comp]
      split
      · unfold ker kg
        simp only [mem_filter, mem_univ, true_and]
        split
        · next h =>
            have hj : i + j.val < L := by omega
            rw [rs_eq hd hj h.1]
            have h0 : 0 ≤ rj θ G Uc (i+j) := sum_nonneg fun c _ => by split; exact hθ c; exact le_rfl
            have h1 := hs _ hj
            rw [le_div_iff₀ (by linarith only [h1])]
            exact mul_le_of_le_one_right (hθ _) (by linarith only [h0])
        · exact le_rfl
      · exact le_rfl
  · exact le_rfl

theorem MEd.rejected (hE : MEd u ι J ρ ν Gd X Uc) (hθ : ∀ c, 0 ≤ θ c) {t₀ : ℝ} (hθ1 : ∀ c, θ c ≤ t₀) (ht : 0 ≤ t₀) (j : ℕ) : rj θ G Uc j ≤ ν * m * t₀ := by
  unfold rj
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => by split; exact hθ c; exact le_rfl).trans ?_
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ t₀ fun c _ => hθ1 c).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hE.rej ht

/-- Few copies lead from a label to a missing number. -/
theorem MEd.step (hE : MEd u ι J ρ ν Gd X Uc) {t₀ : ℝ} (hθ1 : ∀ c, θ c ≤ t₀) (ht : 0 ≤ t₀) (hJ : J ≤ m) {R : Finset (Nm m)}
    (hR : ∀ v ∈ R, v ∈ Gd ∧ v ∉ X) {x : Fin (m+1)} (hx : ((1 : Fin 3), x) ∈ X) : StepTest u θ G L R Uc ((2*ρ + ν) * m * t₀) x := by
  intro j _
  let P (c : C) : Prop := (ok x (u c) ∧ ((1 : Fin 3), nxt x (u c)) ∈ Vd X Gd ∨ ((2 : Fin 3), dst x (u c)) ∈ Vd X Gd) ∨ Uc c
  have h1 (c : C) : (if c ∈ G j ∧ ok x (u c) ∧ Stop u (fun y => ((1 : Fin 3), y) ∉ R) (fun d => ((2 : Fin 3), d) ∉ R) Uc x c then θ c else 0) ≤ if P c then t₀ else 0 := by
    split
    · next h =>
        obtain ⟨-, h2, h3⟩ := h
        rw [if_pos (show P c from ?_)]
        · exact hθ1 c
        · rcases h3 with h3 | h3 | h3
          · have h4 := hR _ (not_not.1 h3)
            exact .inl (.inl ⟨h2, mem_Vd1.2 fun h5 => h4.2 (h5.2 h4.1)⟩)
          · have h4 := hR _ (not_not.1 h3)
            exact .inl (.inr (mem_Vd2.2 fun h5 => h4.2 (h5.2 h4.1)))
          · exact .inr h3
    · split; exact ht; exact le_rfl
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ ht
  have h2 : ((univ.filter fun c => ((2 : Fin 3), dst x (u c)) ∈ Vd X Gd).card : ℝ) ≤ ρ * m :=
    le_trans (Nat.cast_le.2 (card_le_card fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2, Nat.sub_le _ _⟩)) (hE.ch1 x hx m hJ le_rfl)
  have h3 := card_or (card_or (hE.ch3 x hx) h2) hE.rej
  linarith only [h3]

/-- **Paths survive edits.** -/
theorem MEd.keeps (hE : MEd u ι J ρ ν Gd X Uc) (h : Centres u θ G L p l r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p ≤ l) (hl1 : 1 ≤ l) (hJ : J ≤ m)
    (hρ : 0 ≤ ρ) (hν : 0 ≤ ν) {t₀ c₁ : ℝ} (hθ1 : ∀ c, θ c ≤ t₀) (ht : 0 ≤ t₀) (hs : ν * m * t₀ < 1) (hk : Keeps u θ (fun j => G (i+j)) l r lo hi Δ c₁ univ Gd) :
    Keeps (fun c => u (ι c)) (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) l r lo hi Δ (c₁ - l * (6*((2*ρ + ν) * m * t₀)) - 2*(l * (9*ε)))
      (nv (Eo (ME X : Finset (Md C' m)))) (nv (Eo (ME X : Finset (Md C' m)))) := by
  intro f hf hf1 hf2
  have hK (j x c) : 0 ≤ ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c := ker_nonneg h.nn j x c
  have hK' (j x c) : ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c ≤ if c ∈ G (i+j) then θ c else 0 := ker_le h.nn j x c
  have hb (e) : 0 ≤ bw u θ (fun j => G (i+j)) r f e := pw_nonneg hK _ _ e
  let a₁ : Nm m := ((1 : Fin 3), f 0)
  let a₂ : Nm m := ((1 : Fin 3), f (Fin.last l))
  let Y := insert a₁ (insert a₂ Gd)
  let R := Gd.filter fun v => v ∉ X ∧ v ≠ a₁ ∧ v ≠ a₂
  have hR (v) (hv : v ∈ R) : v ∈ Gd ∧ v ∉ X := ⟨(mem_filter.1 hv).1, (mem_filter.1 hv).2.1⟩
  have hYX (x : Fin (m+1)) (hx : ((1 : Fin 3), x) ∈ Y \ R) : ((1 : Fin 3), x) ∈ X := by
    have h7 := Eo_lb.1 (mem_nv1.1 hf1)
    have h8 := Eo_lb.1 (mem_nv1.1 hf2)
    obtain ⟨h9, h10⟩ := mem_sdiff.1 hx
    rcases mem_insert.1 h9 with h11 | h11
    · rw [h11]; exact h7
    rcases mem_insert.1 h11 with h12 | h12
    · rw [h12]; exact h8
    refine Classical.byContradiction fun h13 => h10 (mem_filter.2 ⟨h12, h13, fun h14 => h13 ?_, fun h14 => h13 ?_⟩)
    · rw [h14]; exact h7
    · rw [h14]; exact h8
  have h1 := h.available (X:=R) (Y:=Y) (Uc:=Uc) (f:=f) (c₁:=c₁) (lo:=lo) (hi:=hi) (Δ:=Δ) hi' hl (τ:=(2*ρ + ν) * m * t₀) (by positivity)
    (hk.mono h.nn fun v hv => mem_insert_of_mem (mem_insert_of_mem hv)) (subset_univ _) (fun x hx => hE.step hθ1 ht hJ hR (hYX x hx)) hf
    (mem_sdiff.2 ⟨mem_insert_self _ _, fun h2 => (mem_filter.1 h2).2.2.1 rfl⟩)
    (mem_sdiff.2 ⟨mem_insert_of_mem (mem_insert_self _ _), fun h2 => (mem_filter.1 h2).2.2.2 rfl⟩)
  have h2 (v) := h.infl_le hK hK' hi' hl hl1 (f 0) (f (Fin.last l)) v
  let F (e : Fin l → C') : ℝ := if pat (fun c => u (ι c)) (f 0) e ⊆ nv (Eo (ME X : Finset (Md C' m))) then bw u θ (fun j => G (i+j)) r f (fun j => ι (e j)) else 0
  have hF (e) : 0 ≤ F e := by simp only [F]; split; exact hb _; exact le_rfl
  have h3 : ∑ e : Fin l → C, (if Use u Y R Uc (f 0) e then bw u θ (fun j => G (i+j)) r f e else 0) ≤
      ∑ e, F e + (infl (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) a₁ + infl (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) a₂) := by
    have h4 : ∑ e, F e = ∑ e : Fin l → C, ∑ e' : Fin l → C', if (fun j => ι (e' j)) = e then F e' else 0 := by
      rw [sum_comm]; exact sum_congr rfl fun e' _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
    unfold infl
    rw [h4, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    have n1 : 0 ≤ ∑ e' : Fin l → C', if (fun j => ι (e' j)) = e then F e' else 0 := sum_nonneg fun e' _ => by split; exact hF e'; exact le_rfl
    have n2 (v) : 0 ≤ if v ∈ pat u (f 0) e then bw u θ (fun j => G (i+j)) r f e else 0 := by split; exact hb e; exact le_rfl
    by_cases h5 : Use u Y R Uc (f 0) e
    · rw [if_pos h5]
      by_cases h6 : a₁ ∈ pat u (f 0) e
      · rw [if_pos h6]; linarith only [n1, n2 a₂]
      by_cases h7 : a₂ ∈ pat u (f 0) e
      · rw [if_pos h7]; linarith only [n1, n2 a₁]
      refine le_add_of_le_of_nonneg ?_ (add_nonneg (n2 _) (n2 _))
      choose e' he' using fun j => (hE.kept.mem (e j)).2 (h5.2 j)
      obtain rfl : (fun j => ι (e' j)) = e := funext he'
      refine le_trans ?_ (single_le_sum (f:=fun e'' : Fin l → C' => if (fun j => ι (e'' j)) = (fun j => ι (e' j)) then F e'' else 0)
        (fun e'' _ => by dsimp only; split; exact hF e''; exact le_rfl) (mem_univ e'))
      dsimp only
      rw [if_pos rfl]
      by_cases h8 : bw u θ (fun j => G (i+j)) r f (fun j => ι (e' j)) = 0
      · rw [h8]; exact hF e'
      · refine (if_pos ?_).ge
        rw [← pat_comp]
        intro v hv
        have h9 := mem_sdiff.1 (h5.1 hv)
        have h10 : v ≠ a₁ := fun h => h6 (h ▸ hv)
        have h11 : v ≠ a₂ := fun h => h7 (h ▸ hv)
        have h12 : v ∈ Gd := ((mem_insert.1 h9.1).resolve_left h10 |> mem_insert.1).resolve_left h11
        have h13 : v ∈ X := Classical.byContradiction fun h14 => h9.2 (mem_filter.2 ⟨h12, h14, h10, h11⟩)
        rcases mem_union.1 hv with h14 | h14
        · obtain ⟨j, -, rfl⟩ := mem_image.1 h14
          exact mem_nv1.2 (Eo_lb.2 h13)
        · obtain ⟨j, -, rfl⟩ := mem_image.1 h14
          refine mem_nv2.2 (Eo_ln.2 ⟨h13, ?_⟩)
          have h15 := two_dst (f 0) j.2 (fun j => ι (e' j)) ((pw_ne h8).2 j).1
          have a1 := (Rows.lab u (f 0) (fun j => ι (e' j)) j).2
          have a2 := (Rows.lab u (f 0) (fun j => ι (e' j)) (j+1)).2
          show 10 * (dst (Rows.lab u (f 0) (fun j => ι (e' j)) j) (u (ι (e' j)))).val ≤ 9 * m
          have h16 : 2 * ((dst (Rows.lab u (f 0) (fun j => ι (e' j)) j) (u (ι (e' j)))).val : ℤ) =
            |((Rows.lab u (f 0) (fun j => ι (e' j)) (j+1)).val : ℤ) - (Rows.lab u (f 0) (fun j => ι (e' j)) j).val| := h15
          rcases abs_cases (((Rows.lab u (f 0) (fun j => ι (e' j)) (j+1)).val : ℤ) - (Rows.lab u (f 0) (fun j => ι (e' j)) j).val) with ⟨h17, _⟩ | ⟨h17, _⟩ <;>
            rw [h17] at h16 <;> omega
    · rw [if_neg h5]; exact add_nonneg n1 (add_nonneg (n2 _) (n2 _))
  have h4 : ∑ e, F e ≤ val (fun e : Fin l → C' => pat (fun c => u (ι c)) (f 0) e) (bw (fun c => u (ι c)) (fun c => rs θ G Uc L (ι c)) (fun j => kg G ι (i+j)) r f)
      (nv (Eo (ME X : Finset (Md C' m)))) := by
    refine sum_le_sum fun e _ => ?_
    simp only [F]
    split
    · exact bw_comp h.nn h.dis (fun j _ => (hE.rejected h.nn hθ1 ht j).trans_lt hs) hi' f e
    · exact le_rfl
  have h5 := h2 a₁
  have h6 := h2 a₂
  have h7 : infl (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) a₁ ≤ l * (9*ε) := h5
  have h8 : infl (fun e : Fin l → C => pat u (f 0) e) (bw u θ (fun j => G (i+j)) r f) a₂ ≤ l * (9*ε) := h6
  linarith only [h1, h3, h4, h7, h8]

end LargeTrees.Rows
