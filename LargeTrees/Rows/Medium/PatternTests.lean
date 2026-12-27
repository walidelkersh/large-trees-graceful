import LargeTrees.Rows.Medium.ChargeTests

/-!
# Tests for the three random subsets: patterns
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

section nv
variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)}

/-- Object of a number. -/
def om (v : Nm m) : Md C m := if v.1 = 1 then lb v.2 else ln v.2

/-- Labels and lengths of `Z`, as numbers. -/
def nv (Z : Finset (Md C m)) : Finset (Nm m) := univ.filter fun v => v.1 ≠ 0 ∧ (om v : Md C m) ∈ Z

omit [Fintype C] in
theorem om_one (y : Fin (m+1)) : (om ((1 : Fin 3), y) : Md C m) = lb y := if_pos rfl
omit [Fintype C] in
theorem om_two (y : Fin (m+1)) : (om ((2 : Fin 3), y) : Md C m) = ln y := if_neg (show (2 : Fin 3) ≠ 1 by decide)

omit [Fintype C] in
theorem mem_nv1 {Z : Finset (Md C m)} {y : Fin (m+1)} : ((1 : Fin 3), y) ∈ nv Z ↔ lb y ∈ Z := by
  rw [nv, mem_filter, om_one]; exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, show (1 : Fin 3) ≠ 0 by decide, h⟩⟩
omit [Fintype C] in
theorem mem_nv2 {Z : Finset (Md C m)} {y : Fin (m+1)} : ((2 : Fin 3), y) ∈ nv Z ↔ ln y ∈ Z := by
  rw [nv, mem_filter, om_two]; exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, show (2 : Fin 3) ≠ 0 by decide, h⟩⟩

omit [Fintype C] in
theorem pat_ne {s : Fin (m+1)} {l : ℕ} {e : Fin l → C} {v : Nm m} (h : v ∈ pat u s e) : v.1 = 1 ∨ v.1 = 2 := by
  rcases mem_union.1 h with h | h
  · obtain ⟨j, _, rfl⟩ := mem_image.1 h; exact .inl rfl
  · obtain ⟨j, _, rfl⟩ := mem_image.1 h; exact .inr rfl

omit [Fintype C] in
theorem pat_nv {s : Fin (m+1)} {l : ℕ} {e : Fin l → C} {Z : Finset (Md C m)} : pat u s e ⊆ nv Z ↔ (pat u s e).image om ⊆ Z := by
  constructor
  · intro h v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    exact (mem_filter.1 (h hw)).2.2
  · intro h v hv
    refine mem_filter.2 ⟨mem_univ _, ?_, h (mem_image_of_mem _ hv)⟩
    rcases pat_ne hv with h1 | h1 <;> rw [h1] <;> decide

omit [Fintype C] in
theorem nv_mono {Z Z' : Finset (Md C m)} (h : Z ⊆ Z') : nv Z ⊆ nv Z' := fun v hv => by
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hv
  exact mem_filter.2 ⟨h1, h2, h h3⟩

omit [Fintype C] in
theorem nv_sdiff (Z Z' : Finset (Md C m)) : nv Z \ nv Z' = nv (Z \ Z') := by
  ext v; simp only [nv, mem_sdiff, mem_filter, mem_univ, true_and]; tauto

end nv

variable {C : Type} [Fintype C] {m : ℕ} {u : C → Fin (m+1)} {M : ℕ} {φ : Md C m ≃ Fin (M+1)} {ν : Fin 3 → ℝ} {h0 : ∀ p, 0 ≤ ν p}
  {h1 : ∑ p, ν p ≤ 1} {D R ρ η δ B : ℝ} {K : ℕ}

/-- Lower bounds for pattern tests. -/
theorem PatOK.low (h : PatOK φ h0 h1 D R ρ η δ K) (p : Fin 3) {ι E : Type} [Fintype ι] [Fintype E] {S : ι → E → Finset (Md C m)} {b : ι → E → ℝ}
    {k : ℕ} (hk : k ≤ K) (hι : (Fintype.card ι : ℝ) ≤ R) (hb : ∀ i e, 0 ≤ b i e) (hS : ∀ i e, (S i e).card ≤ k) (hD : ∀ i, ∑ e, b i e ≤ D)
    (hρ : ∀ i v, ∑ e, (if v ∈ S i e then b i e else 0) ≤ ρ) {g : ι → ℝ} (hg : ∀ i, g i ≤ ∑ e, b i e) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i, ν p ^ k * g i - η ≤ ∑ e, if S i e ⊆ marked φ y p then b i e else 0) ≤ δ := by
  have hν : ν p ≤ 1 := (single_le_sum (f:=ν) (fun p _ => h0 p) (mem_univ p)).trans h1
  refine (prob_sub _ fun y hy i => ?_).trans (h ι E (fun _ => p) S b hι hb (fun i e => (hS i e).trans hk) hD
    fun i v => (le_of_eq (sum_congr rfl fun e _ => by congr)).trans (hρ i v))
  have h2 := neg_le_sub_iff_le_add.1 (abs_le.1 (hy i)).1
  have h3 : ν p ^ k * g i ≤ ∑ e, b i e * ν p ^ (S i e).card := by
    refine (mul_le_mul_of_nonneg_left (hg i) (pow_nonneg (h0 p) k)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun e _ => by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (h0 p) hν (hS i e)) (hb i e)
  exact (sub_le_iff_le_add.2 (h3.trans h2)).trans (le_of_eq (sum_congr rfl fun e _ => by congr))

section paths
variable {θ : C → ℝ} {G : ℕ → Finset C} {L p₀ l₀ r l : ℕ} {ε c₀ c₁ : ℝ} {lo hi Δ : ℤ}

/-- Paths inside the first marked set. -/
theorem test_keep (h : PatOK φ h0 h1 D R ρ η δ (2*l)) (hc : Centres u θ G L p₀ l₀ r ε c₀) {i : ℕ} (hi' : i + l ≤ L) (hl : 2*p₀ ≤ l) (hl1 : 1 ≤ l)
    {Z : Finset (Md C m)} {As : Finset (Nm m)} (hK : Keeps u θ (fun j => G (i+j)) l r lo hi Δ c₁ As (nv Z)) (hR : ((m+1 : ℕ) : ℝ)^(l+1) ≤ R)
    (hD : 3 ≤ D) (hρ : l * (9*ε) ≤ ρ) (hε : 0 ≤ ε) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ Keeps u θ (fun j => G (i+j)) l r lo hi Δ (ν 0 ^ (2*l) * c₁ - η) As (nv (Z ∩ marked φ y 0))) ≤ δ := by
  have hK0 (f : Fin (l+1) → Fin (m+1)) (j x c) : 0 ≤ ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c := ker_nonneg hc.nn j x c
  have hK' (f : Fin (l+1) → Fin (m+1)) (j x c) : ker θ (fun j => G (i+j)) u (bx m (ez f) (rr l r)) j x c ≤
    if c ∈ G (i+j) then θ c else 0 := ker_le hc.nn j x c
  have hw (f) (e : Fin l → C) : 0 ≤ bw u θ (fun j => G (i+j)) r f e := pw_nonneg (hK0 f) _ _ e
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  let b (f : Fin (l+1) → Fin (m+1)) (e : Fin l → C) : ℝ := if pat u (f 0) e ⊆ nv Z then bw u θ (fun j => G (i+j)) r f e else 0
  have hb (f e) : 0 ≤ b f e := by dsimp only [b]; split; exact hw f e; exact le_rfl
  have hb' (f e) : b f e ≤ bw u θ (fun j => G (i+j)) r f e := by dsimp only [b]; split; exact le_rfl; exact hw f e
  have key := h.low 0 (ι:=Fin (l+1) → Fin (m+1)) (E:=Fin l → C) (S:=fun f e => (pat u (f 0) e).image om) (b:=b) (k:=2*l) le_rfl
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]; exact hR) hb (fun f e => card_image_le.trans (card_pat _ e))
    (fun f => by
      refine ((sum_le_sum fun e _ => hb' f e).trans ?_).trans hD
      unfold bw
      rw [sum_pw]
      have h2 := mul_le_mul_of_nonneg_left (hc.spread (hK0 f) (hK' f) hi' (by omega) (f 0) (f (Fin.last l))) hN.le
      rwa [mul_div_cancel₀ _ hN.ne'] at h2)
    (fun f v => by
      refine le_trans ?_ hρ
      have h3 (w : Nm m) (hv : ∀ e : Fin l → C, v ∈ (pat u (f 0) e).image om → w ∈ pat u (f 0) e) :
          ∑ e, (if v ∈ (pat u (f 0) e).image om then b f e else 0) ≤ l * (9*ε) :=
        (sum_le_sum fun e _ => by
          by_cases h4 : v ∈ (pat u (f 0) e).image om
          · rw [if_pos h4, if_pos (hv e h4)]; exact hb' f e
          · rw [if_neg h4]; split; exact hw f e; exact le_rfl).trans (hc.infl_le (hK0 f) (hK' f) hi' hl hl1 (f 0) (f (Fin.last l)) w)
      have h4 (w : Nm m) (e : Fin l → C) (hw : w ∈ pat u (f 0) e) : (om w : Md C m) = lb w.2 ∧ w.1 = 1 ∨ (om w : Md C m) = ln w.2 ∧ w.1 = 2 := by
        rcases pat_ne hw with h5 | h5
        · left; exact ⟨if_pos h5, h5⟩
        · right; exact ⟨if_neg (by rw [h5]; decide), h5⟩
      rcases v with c | y | d
      · rw [sum_eq_zero fun e _ => if_neg fun h5 => ?_]
        · positivity
        · obtain ⟨w, hw1, hw2⟩ := mem_image.1 h5
          rcases h4 w e hw1 with h6 | h6
          · exact pc_ne_lb (hw2.symm.trans h6.1)
          · exact pc_ne_ln (hw2.symm.trans h6.1)
      · refine h3 (1, y) fun e h5 => ?_
        obtain ⟨w, hw1, hw2⟩ := mem_image.1 h5
        rcases h4 w e hw1 with h6 | h6
        · have h7 : w = ((1 : Fin 3), y) := Prod.ext h6.2 (lb_inj (h6.1.symm.trans hw2))
          exact h7 ▸ hw1
        · exact absurd (hw2.symm.trans h6.1) lb_ne_ln
      · refine h3 (2, d) fun e h5 => ?_
        obtain ⟨w, hw1, hw2⟩ := mem_image.1 h5
        rcases h4 w e hw1 with h6 | h6
        · exact absurd (h6.1.symm.trans hw2) lb_ne_ln
        · have h7 : w = ((2 : Fin 3), d) := Prod.ext h6.2 (ln_inj (h6.1.symm.trans hw2))
          exact h7 ▸ hw1)
    (g:=fun f => if Tg {0} lo hi Δ f ∧ ((1 : Fin 3), f 0) ∈ As ∧ ((1 : Fin 3), f (Fin.last l)) ∈ As then c₁ else 0) (fun f => by
      dsimp only
      split
      · next hf => exact hK f hf.1 hf.2.1 hf.2.2
      · exact sum_nonneg fun e _ => hb f e)
  refine (prob_sub _ fun y hy f hf hf1 hf2 => ?_).trans key
  have h2 := hy f
  dsimp only at h2
  rw [if_pos ⟨hf, hf1, hf2⟩] at h2
  refine h2.trans (le_of_eq (sum_congr rfl fun e _ => ?_))
  dsimp only [b]
  by_cases h3 : pat u (f 0) e ⊆ nv (Z ∩ marked φ y 0)
  · have h4 := subset_inter_iff.1 (pat_nv.1 h3)
    rw [if_pos h3, if_pos h4.2, if_pos (pat_nv.2 h4.1)]
  · rw [if_neg h3]
    by_cases h4 : (pat u (f 0) e).image om ⊆ marked φ y 0
    · rw [if_pos h4, if_neg fun h5 => h3 (pat_nv.2 (subset_inter (pat_nv.1 h5) h4))]
    · rw [if_neg h4]

/-- Allowed lengths of a gadget. -/
theorem test_dl (h : PatOK φ h0 h1 D R ρ η δ K) (hK : 2 ≤ K) (hm : 1 ≤ m) {Z : Finset (Md C m)} {g : ℝ} {W : Fin (m+1) → Prop}
    (hg : ∀ (a : Fin (m+1)) (b : Fin 2), W a → g * m ≤ (((wd m).filter fun d => ln d ∈ Z ∧ lb (xo a d) ∈ Z ∧ d.val % 2 = b.val).card : ℝ))
    (hR : 2 * ((m+1 : ℕ) : ℝ) ≤ R) (hD : 2 ≤ D) (hρ : 2 / (m:ℝ) ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ (a : Fin (m+1)) (b : Fin 2), W a → (ν 0 ^ 2 * g - η) * m ≤
      (((wd m).filter fun d => ln d ∈ Z ∩ marked φ y 0 ∧ lb (xo a d) ∈ Z ∩ marked φ y 0 ∧ d.val % 2 = b.val).card : ℝ)) ≤ δ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hi : (0:ℝ) ≤ 1 / m := by positivity
  let P (i : Fin (m+1) × Fin 2) (d : Fin (m+1)) : Prop := d ∈ wd m ∧ ln d ∈ Z ∧ lb (xo i.1 d) ∈ Z ∧ d.val % 2 = i.2.val
  have hs (Q : Fin (m+1) → Prop) [DecidablePred Q] : ∑ d, (if d ∈ wd m ∧ Q d then 1 / (m:ℝ) else 0) = (((wd m).filter Q).card : ℝ) / m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
    congr 3
    ext d; simp only [mem_filter, mem_univ, true_and]
  have key := h.low 0 (ι:=Fin (m+1) × Fin 2) (E:=Fin (m+1)) (S:=fun i d => {ln d, lb (xo i.1 d)}) (b:=fun i d => if P i d then 1 / (m:ℝ) else 0) (k:=2) hK
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]; push_cast at hR ⊢; linarith only [hR])
    (fun i d => by dsimp only; split; exact hi; exact le_rfl) (fun i d => card_le_two)
    (fun i => by
      refine ((sum_le_sum (g:=fun _ => 1 / (m:ℝ)) fun d _ => by dsimp only; split; exact le_rfl; exact hi).trans ?_).trans hD
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div, div_le_iff₀ hm0]
      push_cast; linarith only [hm1])
    (fun i v => by
      refine le_trans ?_ hρ
      rcases v with c | y | d₀
      · rw [sum_eq_zero fun d _ => if_neg fun h2 => ?_]
        · positivity
        · rcases mem_insert.1 h2 with h2 | h2
          · exact pc_ne_ln h2
          · exact pc_ne_lb (mem_singleton.1 h2)
      · refine le_trans (b:=1 / (m:ℝ)) ?_ (div_le_div_of_nonneg_right one_le_two hm0.le)
        calc _ ≤ ∑ d ∈ (wd m).filter fun d => xo i.1 d = y, 1 / (m:ℝ) := by
              dsimp only
              rw [sum_filter, ← sum_subset (subset_univ (wd m)) fun d _ hd => by
                rw [show (if P i d then 1 / (m:ℝ) else 0) = 0 from if_neg fun h2 => hd h2.1, ite_self]]
              refine sum_le_sum fun d hd => ?_
              by_cases h2 : xo i.1 d = y
              · rw [if_pos h2]; split
                · split; exact le_rfl; exact hi
                · exact hi
              · rw [if_neg h2, if_neg fun h3 => ?_]
                rcases mem_insert.1 h3 with h3 | h3
                · exact lb_ne_ln h3
                · exact h2 (lb_inj (mem_singleton.1 h3)).symm
          _ ≤ 1 * (1 / (m:ℝ)) := by
              rw [sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ hi
              have h3 : ((wd m).filter fun d => xo i.1 d = y).card ≤ 1 := card_le_one.2 fun a ha b hb =>
                xo_inj i.1 (mem_filter.1 ha).1 (mem_filter.1 hb).1 ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
              exact_mod_cast h3
          _ = 1 / (m:ℝ) := one_mul _
      · rw [sum_eq_single d₀ (fun d _ hd => if_neg fun h2 => ?_) (fun h2 => absurd (mem_univ _) h2)]
        · refine le_trans (b:=1 / (m:ℝ)) ?_ (div_le_div_of_nonneg_right one_le_two hm0.le)
          dsimp only
          split
          · split; exact le_rfl; exact hi
          · exact hi
        · rcases mem_insert.1 h2 with h2 | h2
          · exact hd (ln_inj h2).symm
          · exact lb_ne_ln (mem_singleton.1 h2).symm)
    (g:=fun i => if W i.1 then g else 0) (fun i => by
      refine le_trans ?_ ((hs fun d => ln d ∈ Z ∧ lb (xo i.1 d) ∈ Z ∧ d.val % 2 = i.2.val).ge.trans (le_of_eq (sum_congr rfl fun d _ => by dsimp only [P])))
      dsimp only
      split
      · next hW => rw [le_div_iff₀ hm0]; exact hg i.1 i.2 hW
      · positivity)
  refine (prob_sub _ fun y hy a b hW => ?_).trans key
  have h2 := hy (a, b)
  simp only [if_pos hW] at h2
  rw [← le_div_iff₀ hm0]
  refine le_trans ?_ (hs fun d => ln d ∈ Z ∩ marked φ y 0 ∧ lb (xo a d) ∈ Z ∩ marked φ y 0 ∧ d.val % 2 = b.val).le
  refine h2.trans (sum_le_sum fun d _ => ?_)
  dsimp only
  by_cases h3 : ({ln d, lb (xo a d)} : Finset (Md C m)) ⊆ marked φ y 0 ∧ P (a, b) d
  · obtain ⟨h3, h4, h5, h6, h7⟩ := h3
    have h8 := h3 (mem_insert_self _ _)
    have h9 := h3 (mem_insert_of_mem (mem_singleton_self _))
    rw [if_pos h3, if_pos ⟨h4, h5, h6, h7⟩, if_pos ⟨h4, mem_inter.2 ⟨h5, h8⟩, mem_inter.2 ⟨h6, h9⟩, h7⟩]
  · have h4 : (if ({ln d, lb (xo a d)} : Finset (Md C m)) ⊆ marked φ y 0 then (if P (a, b) d then 1 / (m:ℝ) else 0) else 0) = 0 := by
      by_cases h5 : ({ln d, lb (xo a d)} : Finset (Md C m)) ⊆ marked φ y 0
      · rw [if_pos h5, if_neg fun h6 => h3 ⟨h5, h6⟩]
      · rw [if_neg h5]
    refine h4.le.trans ?_
    split; exact hi; exact le_rfl

/-- Extra copies of a gadget. -/
theorem test_al (h : PatOK φ h0 h1 D R ρ η δ K) (hK : 2 ≤ K) (hc : Centres u θ G L p₀ l₀ r ε c₀) (hl : 2*l < L) (hε : 0 ≤ ε) {Z : Finset (Md C m)} {g : ℝ} {Wd : Fin (m+1) → Prop}
    (hg : ∀ d d₂ : Fin (m+1), 5 * d.val ≤ m → 5 * d₂.val ≤ 2 * m → Wd d → Wd d₂ → g ≤ ∑ a, if lb (pl (u a) d) ∈ Z ∧ lb (mi (u a) d₂) ∈ Z then vt θ G l u a else 0)
    (hR : ((m+1 : ℕ) : ℝ)^2 ≤ R) (hD : 1 ≤ D) (hρ : 2 * ε ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ d d₂ : Fin (m+1), 5 * d.val ≤ m → 5 * d₂.val ≤ 2 * m → Wd d → Wd d₂ → ν 0 ^ 2 * g - η ≤
      ∑ a, if lb (pl (u a) d) ∈ Z ∩ marked φ y 0 ∧ lb (mi (u a) d₂) ∈ Z ∩ marked φ y 0 then vt θ G l u a else 0) ≤ δ := by
  obtain ⟨a1, a2, a3⟩ := hc.vt_facts hl
  let P (i : Fin (m+1) × Fin (m+1)) : Prop := 5 * i.1.val ≤ m ∧ 5 * i.2.val ≤ 2 * m ∧ Wd i.1 ∧ Wd i.2
  let b (i : Fin (m+1) × Fin (m+1)) (a : C) : ℝ := if P i ∧ lb (pl (u a) i.1) ∈ Z ∧ lb (mi (u a) i.2) ∈ Z then vt θ G l u a else 0
  have hb (i a) : 0 ≤ b i a := by dsimp only [b]; split; exact a1 a; exact le_rfl
  have hb' (i a) : b i a ≤ vt θ G l u a := by dsimp only [b]; split; exact le_rfl; exact a1 a
  have key := h.low 0 (ι:=Fin (m+1) × Fin (m+1)) (E:=C) (S:=fun i a => {lb (pl (u a) i.1), lb (mi (u a) i.2)}) (b:=b) (k:=2) hK
    (by rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq]; exact hR) hb (fun i d => card_le_two)
    (fun i => ((sum_le_sum fun a _ => hb' i a).trans a2).trans hD)
    (fun i v => by
      by_cases hP : P i
      · refine le_trans (sum_le_sum fun a _ => ?_) ((hc.al_point hl hε hP.1 hP.2.1 v).trans hρ)
        by_cases h2 : v ∈ ({lb (pl (u a) i.1), lb (mi (u a) i.2)} : Finset (Md C m))
        · have h3 : v ∈ Fal u i.1 i.2 a := by
            simp only [Fal, mem_insert, mem_singleton] at h2 ⊢; tauto
          rw [if_pos h2, if_pos h3]; exact hb' i a
        · rw [if_neg h2]; split; exact a1 a; exact le_rfl
      · rw [sum_eq_zero fun a _ => by rw [show b i a = 0 from if_neg fun h2 => hP h2.1, ite_self]]
        exact (by positivity : (0:ℝ) ≤ 2 * ε).trans hρ)
    (g:=fun i => if P i then g else 0) (fun i => by
      dsimp only
      split
      · next hP =>
          refine (hg i.1 i.2 hP.1 hP.2.1 hP.2.2.1 hP.2.2.2).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
          dsimp only [b]
          exact if_congr ⟨fun h2 => ⟨hP, h2⟩, fun h2 => h2.2⟩ rfl rfl
      · exact sum_nonneg fun a _ => hb i a)
  refine (prob_sub _ fun y hy d d₂ hd hd₂ hw hw₂ => ?_).trans key
  have h2 := hy (d, d₂)
  dsimp only at h2
  rw [if_pos (show P (d, d₂) from ⟨hd, hd₂, hw, hw₂⟩)] at h2
  refine h2.trans (sum_le_sum fun a _ => ?_)
  by_cases h3 : ({lb (pl (u a) d), lb (mi (u a) d₂)} : Finset (Md C m)) ⊆ marked φ y 0
  · have h8 := h3 (mem_insert_self _ _)
    have h9 := h3 (mem_insert_of_mem (mem_singleton_self _))
    rw [if_pos h3]
    dsimp only [b]
    by_cases h4 : P (d, d₂) ∧ lb (pl (u a) d) ∈ Z ∧ lb (mi (u a) d₂) ∈ Z
    · rw [if_pos h4, if_pos ⟨mem_inter.2 ⟨h4.2.1, h8⟩, mem_inter.2 ⟨h4.2.2, h9⟩⟩]
    · rw [if_neg h4]; split; exact a1 a; exact le_rfl
  · rw [if_neg h3]; split; exact a1 a; exact le_rfl

end paths

/-- Completions inside the second marked set. -/
theorem test_core (h : PatOK φ h0 h1 D R ρ η δ K) (hK : 3 ≤ K) (hB : 1 ≤ B) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) {O : ℝ} (hO : 1 ≤ O)
    (hocc : ∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) {Z A : Finset (Md C m)} {g : ℝ}
    (hg : ∀ s ∈ A, g * m ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
      ∀ z ∈ tri e, z ≠ s → z ∈ Z).card : ℝ))
    (hR : (Fintype.card (Md C m) : ℝ) ≤ R) (hD : 2 * B ≤ D) (hρ : 2 * O / m ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ s ∈ A, (ν 1 ^ 3 * g - η) * m ≤
      ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
        ∀ z ∈ tri e, z ≠ s → z ∈ Z ∩ marked φ y 1).card : ℝ)) ≤ δ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hi : (0:ℝ) ≤ 1 / m := by positivity
  let P (Z : Finset (Md C m)) (s : Md C m) (e : Md C m × Md C m × Md C m) : Prop := (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ ∀ z ∈ tri e, z ≠ s → z ∈ Z
  have hs (Z s) : ∑ e, (if P Z s e then 1 / (m:ℝ) else 0) = ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
      ∀ z ∈ tri e, z ≠ s → z ∈ Z).card : ℝ) / m := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  have key := h.low 1 (ι:=Md C m) (E:=Md C m × Md C m × Md C m) (S:=fun s e => (tri e).erase s) (b:=fun s e => if P Z s e then 1 / (m:ℝ) else 0) (k:=3) hK
    hR (fun i d => by dsimp only; split; exact hi; exact le_rfl) (fun s e => (card_le_card (erase_subset _ _)).trans card_le_three)
    (fun s => by
      rw [hs]
      refine le_trans ?_ hD
      rw [div_le_iff₀ hm0]
      refine le_trans (Nat.cast_le.2 (card_le_card fun e he => ?_)) (one_obj (u:=u) hB hm hC s)
      exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.1, (mem_filter.1 he).2.2.1⟩)
    (fun s v => by
      refine le_trans ?_ hρ
      by_cases hsv : s = v
      · rw [sum_eq_zero fun e _ => if_neg fun h2 => ne_of_mem_erase h2 hsv.symm]; positivity
      · refine le_trans ?_ (div_le_div_of_nonneg_right (rc_le (u:=u) hO hocc hsv) hm0.le)
        unfold rc
        rw [show ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e).card : ℝ) / m =
          ∑ e : Md C m × Md C m × Md C m, if (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ v ∈ tri e then 1 / (m:ℝ) else 0 by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]]
        refine sum_le_sum fun e _ => ?_
        dsimp only
        by_cases h2 : v ∈ (tri e).erase s ∧ P Z s e
        · rw [if_pos h2.1, if_pos h2.2, if_pos ⟨h2.2.1, h2.2.2.1, mem_of_mem_erase h2.1⟩]
        · have h3 : (if v ∈ (tri e).erase s then (if P Z s e then 1 / (m:ℝ) else 0) else 0) = 0 := by
            by_cases h4 : v ∈ (tri e).erase s
            · rw [if_pos h4, if_neg fun h5 => h2 ⟨h4, h5⟩]
            · rw [if_neg h4]
          refine h3.le.trans ?_
          split; exact hi; exact le_rfl)
    (g:=fun s => if s ∈ A then g else 0) (fun s => by
      dsimp only
      split
      · next hA => rw [hs, le_div_iff₀ hm0]; exact hg s hA
      · exact sum_nonneg fun e _ => by split; exact hi; exact le_rfl)
  refine (prob_sub _ fun y hy s hA => ?_).trans key
  have h2 := hy s
  dsimp only at h2
  rw [if_pos hA] at h2
  rw [← le_div_iff₀ hm0, ← hs]
  refine h2.trans (sum_le_sum fun e _ => ?_)
  dsimp only
  by_cases h3 : (tri e).erase s ⊆ marked φ y 1 ∧ P Z s e
  · rw [if_pos h3.1, if_pos h3.2, if_pos ⟨h3.2.1, h3.2.2.1, fun z hz hne => mem_inter.2 ⟨h3.2.2.2 z hz hne, h3.1 (mem_erase.2 ⟨hne, hz⟩)⟩⟩]
  · have h4 : (if (tri e).erase s ⊆ marked φ y 1 then (if P Z s e then 1 / (m:ℝ) else 0) else 0) = 0 := by
      by_cases h5 : (tri e).erase s ⊆ marked φ y 1
      · rw [if_pos h5, if_neg fun h6 => h3 ⟨h5, h6⟩]
      · rw [if_neg h5]
    refine h4.le.trans ?_
    split; exact hi; exact le_rfl

/-- Typed rows inside the second marked set. -/
theorem test_typed (h : PatOK φ h0 h1 D R ρ η δ K) (hK : 3 ≤ K) (hB : 1 ≤ B) (hm : 1 ≤ m) (hC : (Fintype.card C : ℝ) ≤ B * m) {Z : Finset (Md C m)} {g : ℝ}
    (hg : ∀ θ : Bool × Bool, g * (m:ℝ)^2 ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Z ∧
      (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ))
    (hR : 4 ≤ R) (hD : 2 * B ≤ D) (hρ : 2 * B / m ≤ ρ) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ θ : Bool × Bool, (ν 1 ^ 3 * g - η) * (m:ℝ)^2 ≤
      ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Z ∩ marked φ y 1 ∧
        (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ)) ≤ δ := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
  have hi : (0:ℝ) ≤ 1 / (m:ℝ)^2 := by positivity
  let P (Z : Finset (Md C m)) (θ : Bool × Bool) (e : Md C m × Md C m × Md C m) : Prop := (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Z ∧
      (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2
  have hs (Z θ) : ∑ e, (if P Z θ e then 1 / (m:ℝ)^2 else 0) = ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Z ∧
      (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ) / (m:ℝ)^2 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div]
  have key := h.low 1 (ι:=Bool × Bool) (E:=Md C m × Md C m × Md C m) (S:=fun _ e => tri e) (b:=fun θ e => if P Z θ e then 1 / (m:ℝ)^2 else 0) (k:=3) hK
    (by simpa using hR) (fun i d => by dsimp only; split; exact hi; exact le_rfl) (fun _ e => card_le_three)
    (fun θ => by
      rw [hs]
      refine le_trans ?_ hD
      rw [div_le_iff₀ hm2]
      have h2 : ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ True).card : ℝ) ≤ 2 * B * (m:ℝ)^2 := by
        rw [card_rows]
        simp only [if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have h3 : ((m+1 : ℕ) : ℝ) ≤ 2 * m := by push_cast; linarith only [hm1]
        calc _ ≤ (B * m) * (2 * m) := mul_le_mul hC h3 (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      exact le_trans (Nat.cast_le.2 (card_le_card fun e he => mem_filter.2 ⟨mem_univ _, (mem_filter.1 he).2.1, trivial⟩)) h2)
    (fun θ v => by
      refine le_trans ?_ hρ
      have h2 := one_obj (u:=u) hB hm hC v
      have h3 : (2 * B / m : ℝ) = 2 * B * m * (1 / (m:ℝ)^2) := by field_simp; ring
      rw [h3]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 hi)
      rw [← nsmul_eq_mul, ← sum_const, sum_filter]
      refine sum_le_sum fun e _ => ?_
      dsimp only
      by_cases h2 : v ∈ tri e ∧ P Z θ e
      · rw [if_pos h2.1, if_pos h2.2, if_pos ⟨h2.2.1, h2.1⟩]
      · have h3 : (if v ∈ tri e then (if P Z θ e then 1 / (m:ℝ)^2 else 0) else 0) = 0 := by
          by_cases h4 : v ∈ tri e
          · rw [if_pos h4, if_neg fun h5 => h2 ⟨h4, h5⟩]
          · rw [if_neg h4]
        refine h3.le.trans ?_
        split; exact hi; exact le_rfl)
    (g:=fun _ => g) (fun θ => by rw [hs, le_div_iff₀ hm2]; exact hg θ)
  refine (prob_sub _ fun y hy θ => ?_).trans key
  have h2 := hy θ
  rw [← le_div_iff₀ hm2, ← hs]
  refine h2.trans (sum_le_sum fun e _ => ?_)
  dsimp only
  by_cases h3 : tri e ⊆ marked φ y 1 ∧ P Z θ e
  · rw [if_pos h3.1, if_pos h3.2, if_pos ⟨h3.2.1, subset_inter h3.2.2.1 h3.1, h3.2.2.2⟩]
  · have h4 : (if tri e ⊆ marked φ y 1 then (if P Z θ e then 1 / (m:ℝ)^2 else 0) else 0) = 0 := by
      by_cases h5 : tri e ⊆ marked φ y 1
      · rw [if_pos h5, if_neg fun h6 => h3 ⟨h5, h6⟩]
      · rw [if_neg h5]
    refine h4.le.trans ?_
    split; exact hi; exact le_rfl

end LargeTrees.Rows
