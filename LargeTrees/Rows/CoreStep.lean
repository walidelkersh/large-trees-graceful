import LargeTrees.Place.Steered
import LargeTrees.Rows.Medium.Concentration

/-!
# One step of the core placement

A step draws a position `z` (uniform) and an option `b` (uniform on a large set). The label is `z` if `z` is acceptable and `b` otherwise; the tracked
position is `z` for a completion site and `b` for the others. Objects are integers with a tag. `inc` is the new weight of copies that meet a given linear
relation with an object. `inc_mean`: it is small on average. `inc_le`: it is never large.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Colour
open scoped Classical

/-! ### Indicators -/

/-- Indicator. -/
def ind (p : Prop) : ℝ := if p then 1 else 0

theorem ind_nonneg (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
theorem ind_le_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num
theorem ind_pos {p : Prop} (h : p) : ind p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind p = 0 := if_neg h
theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact ind_nonneg q
theorem ind_or (p q : Prop) : ind (p ∨ q) ≤ ind p + ind q := by
  by_cases hp : p
  · rw [ind_pos (.inl hp), ind_pos hp]; linarith only [ind_nonneg q]
  · by_cases hq : q
    · rw [ind_pos (.inr hq), ind_pos hq]; linarith only [ind_nonneg p]
    · rw [ind_neg (not_or.2 ⟨hp, hq⟩)]; exact add_nonneg (ind_nonneg _) (ind_nonneg _)
theorem ind_ex {ι : Type} (s : Finset ι) (p : ι → Prop) : ind (∃ i ∈ s, p i) ≤ ∑ i ∈ s, ind (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · obtain ⟨i, hi, hp⟩ := h
    rw [ind_pos ⟨i, hi, hp⟩, ← ind_pos hp]
    exact single_le_sum (f:=fun i => ind (p i)) (fun i _ => ind_nonneg _) hi
  · rw [ind_neg h]; exact sum_nonneg fun i _ => ind_nonneg _

theorem mean_fsum {A ι : Type} [Fintype A] (P : Law A) (s : Finset ι) (F : A → ι → ℝ) : mean P (fun a => ∑ i ∈ s, F a i) = ∑ i ∈ s, mean P fun a => F a i := by
  simp only [mean, mul_sum]
  exact sum_comm

/-! ### The draw -/

variable {m T : ℕ} {Q : Finset (Fin (m+1))} {hQ : Q.Nonempty} {c₁ : ℝ}

/-- A uniform position and a uniform option. -/
def draw (m : ℕ) (Q : Finset (Fin (m+1))) (h : Q.Nonempty) : Law (Fin (m+1) × Fin (m+1)) := Place.both (unif m) (Place.unifOn Q h)

theorem unif_ind (U : Fin (m+1) → Prop) : mean (unif m) (fun a => ind (U a)) = (∑ a, ind (U a)) / ((m+1 : ℕ) : ℝ) := by
  show ∑ a, 1/((m+1 : ℕ) : ℝ) * ind (U a) = _
  rw [← mul_sum, one_div, inv_mul_eq_div]

theorem draw_snd (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) (U : Fin (m+1) → Fin (m+1) → Prop) {n : ℝ} (h : ∀ z, ∑ b, ind (U z b) ≤ n) :
    mean (draw m Q hQ) (fun x => ind (U x.1 x.2)) ≤ n / c₁ := by
  rw [draw, mean_both, ← constant (unif m) (n/c₁)]
  refine RandomTree.Colour.mono _ fun z => Place.unifOn_mean (fun b => ind_nonneg _) hc hQc (h z)

theorem draw_fst (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) (U : Fin (m+1) → Fin (m+1) → Prop) {n : ℝ} (hn : 0 ≤ n) (h : ∀ b, ∑ z, ind (U z b) ≤ n) :
    mean (draw m Q hQ) (fun x => ind (U x.1 x.2)) ≤ n / c₁ := by
  rw [draw, mean_both, exchange, ← constant (Place.unifOn Q hQ) (n/c₁)]
  refine RandomTree.Colour.mono _ fun b => ?_
  rw [unif_ind fun z => U z b]
  have h1 : c₁ ≤ ((m+1 : ℕ) : ℝ) := hQc.trans (by exact_mod_cast (card_le_univ Q).trans (Fintype.card_fin _).le)
  exact div_le_div₀ hn (h b) hc h1

theorem sum_ind (U : Fin (m+1) → Prop) : ∑ a, ind (U a) = (univ.filter U).card := sum_boole _ _

theorem card_mem {S : Finset (Fin (m+1))} {U : Fin (m+1) → Prop} (h : ∀ a, U a → a ∈ S) : ∑ a, ind (U a) ≤ S.card :=
  (sum_ind U).le.trans (Nat.cast_le.2 (card_le_card fun a ha => h a (mem_filter.1 ha).2))

theorem card_one {U : Fin (m+1) → Prop} (h : ∀ a b, U a → U b → a = b) : ∑ a, ind (U a) ≤ 1 := by
  rw [sum_ind]
  exact_mod_cast card_le_one.2 fun a ha b hb => h a b (mem_filter.1 ha).2 (mem_filter.1 hb).2

theorem lin_inj {e : ℤ} (he : e ≠ 0) {c t : ℤ} {a b : Fin (m+1)} (h1 : e * (a.val:ℤ) + c = t) (h2 : e * (b.val:ℤ) + c = t) : a = b := by
  have h3 : e * (a.val:ℤ) = e * (b.val:ℤ) := by linarith only [h1, h2]
  exact Fin.ext (by exact_mod_cast mul_left_cancel₀ he h3)

/-- Values of new objects. -/
def nval (n : Fin 4 × ℤ × ℤ) (a : Fin (m+1)) : ℤ := n.2.1 * (a.val:ℤ) + n.2.2

variable {acc : Fin (m+1) → Prop} {co : Prop}

/-- Label of a step. -/
def labz (acc : Fin (m+1) → Prop) (x : Fin (m+1) × Fin (m+1)) : Fin (m+1) := if acc x.1 then x.1 else x.2
/-- Tracked position of a step. -/
def trkz (co : Prop) (x : Fin (m+1) × Fin (m+1)) : Fin (m+1) := if co then x.1 else x.2

theorem mean_trk (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) (S : Finset (Fin (m+1))) : mean (draw m Q hQ) (fun x => ind (trkz co x ∈ S)) ≤ S.card / c₁ := by
  by_cases h1 : co
  · simp only [trkz, if_pos h1]
    exact draw_fst hc hQc (fun z _ => z ∈ S) (Nat.cast_nonneg _) fun _ => card_mem fun _ h => h
  · simp only [trkz, if_neg h1]
    exact draw_snd hc hQc (fun _ b => b ∈ S) fun _ => card_mem fun _ h => h

/-- The same with the exact probability for a uniform position. -/
theorem mean_trk' (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) (S : Finset (Fin (m+1))) :
    mean (draw m Q hQ) (fun x => ind (trkz co x ∈ S)) ≤ S.card / (if co then ((m+1 : ℕ) : ℝ) else c₁) := by
  by_cases h1 : co
  · rw [if_pos h1]
    simp only [trkz, if_pos h1]
    rw [draw, Place.both_fst (unif m) (Place.unifOn Q hQ) fun a => ind (a ∈ S), unif_ind]
    exact div_le_div_of_nonneg_right (card_mem fun _ h => h) (by positivity)
  · rw [if_neg h1]; exact mean_trk hc hQc S

/-- One relation with the tracked position. -/
theorem mean_trk_one (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) {be : ℤ} (hb : be ≠ 0) (o t : ℤ) :
    mean (draw m Q hQ) (fun x => ind (o + be * ((trkz co x).val:ℤ) = t)) ≤ 1 / c₁ := by
  have h (a b : Fin (m+1)) (h1 : o + be * (a.val:ℤ) = t) (h2 : o + be * (b.val:ℤ) = t) : a = b :=
    lin_inj hb (c:=o) (t:=t) (by linarith only [h1]) (by linarith only [h2])
  by_cases h1 : co
  · simp only [trkz, if_pos h1]
    exact draw_fst hc hQc (fun z _ => o + be * (z.val:ℤ) = t) zero_le_one fun _ => card_one h
  · simp only [trkz, if_neg h1]
    exact draw_snd hc hQc (fun _ b => o + be * (b.val:ℤ) = t) fun _ => card_one h

/-- One relation with the label. -/
theorem mean_lab_one (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) {n : Fin 4 × ℤ × ℤ} (hn : n.2.1 ≠ 0) (s t : ℤ) :
    mean (draw m Q hQ) (fun x => ind (nval n (labz acc x) + s = t)) ≤ 2 / c₁ := by
  have h (a b : Fin (m+1)) (h1 : nval n a + s = t) (h2 : nval n b + s = t) : a = b :=
    lin_inj hn (c:=n.2.2 + s) (t:=t) (by unfold nval at h1; linarith only [h1]) (by unfold nval at h2; linarith only [h2])
  refine (RandomTree.Colour.mono _ (g:=fun x => ind (nval n x.1 + s = t) + ind (nval n x.2 + s = t)) fun x => ?_).trans ?_
  · refine (ind_mono fun h1 => ?_).trans (ind_or _ _)
    unfold labz at h1
    split at h1
    · exact .inl h1
    · exact .inr h1
  · rw [RandomTree.Colour.add]
    refine (add_le_add (draw_fst hc hQc (fun z _ => nval n z + s = t) zero_le_one fun _ => card_one h) (draw_snd hc hQc (fun _ b => nval n b + s = t) fun _ => card_one h)).trans (le_of_eq ?_)
    ring

/-- A relation between the label and the tracked position of the same step. -/
theorem mean_self (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) (hac : ∀ z, acc z → co) {n : Fin 4 × ℤ × ℤ} {be : ℤ} (hb : be ≠ 0) (t : ℤ) :
    mean (draw m Q hQ) (fun x => ind (¬ (labz acc x = trkz co x ∧ n.2.1 + be = 0) ∧ nval n (labz acc x) + be * ((trkz co x).val:ℤ) = t)) ≤ 2 / c₁ := by
  have h0 (a b : Fin (m+1)) (h1 : n.2.1 + be ≠ 0 ∧ (n.2.1 + be) * (a.val:ℤ) + n.2.2 = t) (h2 : n.2.1 + be ≠ 0 ∧ (n.2.1 + be) * (b.val:ℤ) + n.2.2 = t) : a = b :=
    lin_inj h1.1 h1.2 h2.2
  by_cases h1 : co
  · refine (RandomTree.Colour.mono _ (g:=fun x => ind (n.2.1 + be ≠ 0 ∧ (n.2.1 + be) * (x.1.val:ℤ) + n.2.2 = t) + ind (nval n x.2 + be * (x.1.val:ℤ) = t)) fun x => ?_).trans ?_
    · refine (ind_mono fun h2 => ?_).trans (ind_or _ _)
      simp only [labz, trkz, if_pos h1] at h2
      split at h2
      · refine .inl ⟨fun h3 => h2.1 ⟨rfl, h3⟩, ?_⟩
        have h4 := h2.2
        unfold nval at h4
        linarith only [h4]
      · exact .inr h2.2
    · rw [RandomTree.Colour.add]
      refine (add_le_add (draw_fst hc hQc (fun z _ => n.2.1 + be ≠ 0 ∧ (n.2.1 + be) * (z.val:ℤ) + n.2.2 = t) zero_le_one fun _ => card_one h0)
        (draw_fst hc hQc (fun z b => nval n b + be * (z.val:ℤ) = t) zero_le_one fun b => ?_)).trans (le_of_eq ?_)
      · exact card_one fun z z' h2 h3 => lin_inj hb (c:=nval n b) (t:=t) (by linarith only [h2]) (by linarith only [h3])
      · ring
  · refine (RandomTree.Colour.mono _ (g:=fun x => ind (n.2.1 + be ≠ 0 ∧ (n.2.1 + be) * (x.2.val:ℤ) + n.2.2 = t)) fun x => ind_mono fun h2 => ?_).trans ?_
    · have h3 : ¬ acc x.1 := fun h => h1 (hac _ h)
      simp only [labz, trkz, if_neg h1, if_neg h3] at h2
      refine ⟨fun h4 => h2.1 ⟨trivial, h4⟩, ?_⟩
      have h4 := h2.2
      unfold nval at h4
      linarith only [h4]
    · refine (draw_snd hc hQc (fun _ b => n.2.1 + be ≠ 0 ∧ (n.2.1 + be) * (b.val:ℤ) + n.2.2 = t) fun _ => card_one h0).trans ?_
      gcongr
      norm_num

/-! ### New weight in one step -/

variable {w : Fin T → ℝ} {τ : Fin T → Fin (m+1)} {j : Fin T} {N : Finset (Fin 4 × ℤ × ℤ)} {V : Finset (Fin 4 × ℤ)} {tag : Fin 4} {be t : ℤ}

/-- New weight of a test: old copies that meet a new object, and the new copies if they meet an object. -/
def inc (w : Fin T → ℝ) (τ : Fin T → Fin (m+1)) (j : Fin T) (N : Finset (Fin 4 × ℤ × ℤ)) (V : Finset (Fin 4 × ℤ)) (tag : Fin 4) (be t : ℤ) (a p : Fin (m+1)) : ℝ :=
  ∑ i, w i * ind (i.val < j.val ∧ ∃ n ∈ N, n.1 = tag ∧ nval n a + be * ((τ i).val:ℤ) = t) +
    w j * ind ((∃ o ∈ V, o.1 = tag ∧ o.2 + be * (p.val:ℤ) = t) ∨ ∃ n ∈ N, n.1 = tag ∧ ¬ (a = p ∧ n.2.1 + be = 0) ∧ nval n a + be * (p.val:ℤ) = t)

theorem inc_nonneg (hw : ∀ i, 0 ≤ w i) (a p : Fin (m+1)) : 0 ≤ inc w τ j N V tag be t a p :=
  add_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (ind_nonneg _)) (mul_nonneg (hw j) (ind_nonneg _))

theorem inc_le (hw : ∀ i, 0 ≤ w i) (hb : be ≠ 0) {O : ℝ} (hO : ∀ a, ∑ i, w i * ind (i.val < j.val ∧ τ i = a) ≤ O) (hO0 : 0 ≤ O) (a p : Fin (m+1)) :
    inc w τ j N V tag be t a p ≤ w j + N.card * O := by
  have h1 : ∑ i, w i * ind (i.val < j.val ∧ ∃ n ∈ N, n.1 = tag ∧ nval n a + be * ((τ i).val:ℤ) = t) ≤ N.card * O := by
    calc _ ≤ ∑ i, ∑ n ∈ N, w i * ind (i.val < j.val ∧ nval n a + be * ((τ i).val:ℤ) = t) := by
          refine sum_le_sum fun i _ => ?_
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ((ind_mono ?_).trans (ind_ex N _)) (hw i)
          rintro ⟨h2, n, hn, -, h3⟩
          exact ⟨n, hn, h2, h3⟩
      _ = ∑ n ∈ N, ∑ i, w i * ind (i.val < j.val ∧ nval n a + be * ((τ i).val:ℤ) = t) := sum_comm
      _ ≤ ∑ n ∈ N, O := by
          refine sum_le_sum fun n _ => ?_
          by_cases h2 : ∃ q : Fin (m+1), nval n a + be * (q.val:ℤ) = t
          · obtain ⟨q, hq⟩ := h2
            refine le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ind_mono fun h3 => ⟨h3.1, ?_⟩) (hw i)) (hO q)
            exact lin_inj hb (c:=nval n a) (t:=t) (by linarith only [h3.2]) (by linarith only [hq])
          · rw [sum_eq_zero fun i _ => by rw [ind_neg fun h3 => h2 ⟨_, h3.2⟩, mul_zero]]
            exact hO0
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h2 := mul_le_of_le_one_right (hw j) (ind_le_one ((∃ o ∈ V, o.1 = tag ∧ o.2 + be * (p.val:ℤ) = t) ∨
    ∃ n ∈ N, n.1 = tag ∧ ¬ (a = p ∧ n.2.1 + be = 0) ∧ nval n a + be * (p.val:ℤ) = t))
  unfold inc
  linarith only [h1, h2]

theorem inc_mean (hw : ∀ i, 0 ≤ w i) (hc : 0 < c₁) (hQc : c₁ ≤ Q.card) (hac : ∀ z, acc z → co) (hb : be ≠ 0) (hN : ∀ n ∈ N, n.2.1 ≠ 0) :
    mean (draw m Q hQ) (fun x => inc w τ j N V tag be t (labz acc x) (trkz co x)) ≤
      (∑ i, w i) * (N.card * (2/c₁)) + w j * ((V.card + N.card) * (2/c₁)) := by
  have h1 (x : Fin (m+1) × Fin (m+1)) : inc w τ j N V tag be t (labz acc x) (trkz co x) ≤
      ∑ i, w i * ∑ n ∈ N, ind (nval n (labz acc x) + be * ((τ i).val:ℤ) = t) +
      w j * (∑ o ∈ V, ind (o.2 + be * ((trkz co x).val:ℤ) = t) +
        ∑ n ∈ N, ind (¬ (labz acc x = trkz co x ∧ n.2.1 + be = 0) ∧ nval n (labz acc x) + be * ((trkz co x).val:ℤ) = t)) := by
    refine add_le_add (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((ind_mono ?_).trans (ind_ex N _)) (hw i))
      (mul_le_mul_of_nonneg_left ((ind_or _ _).trans (add_le_add ((ind_mono ?_).trans (ind_ex V _)) ((ind_mono ?_).trans (ind_ex N _)))) (hw j))
    · rintro ⟨-, n, hn, -, h3⟩; exact ⟨n, hn, h3⟩
    · rintro ⟨o, ho, -, h3⟩; exact ⟨o, ho, h3⟩
    · rintro ⟨n, hn, -, h3⟩; exact ⟨n, hn, h3⟩
  refine (RandomTree.Colour.mono _ h1).trans ?_
  rw [RandomTree.Colour.add, mean_fsum, RandomTree.Colour.mul, RandomTree.Colour.add, mean_fsum, mean_fsum, sum_mul]
  refine add_le_add (sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_left ?_ (hw j))
  · rw [RandomTree.Colour.mul, mean_fsum]
    refine mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ _ fun n hn => mean_lab_one hc hQc (hN n hn) _ t).trans (le_of_eq ?_)) (hw i)
    rw [nsmul_eq_mul]
  · rw [add_mul]
    refine add_le_add ((sum_le_card_nsmul _ _ (2/c₁) fun o _ => (mean_trk_one hc hQc hb o.2 t).trans ?_).trans (le_of_eq ?_))
      ((sum_le_card_nsmul _ _ _ fun n _ => mean_self hc hQc hac hb t).trans (le_of_eq ?_))
    · gcongr; norm_num
    · rw [nsmul_eq_mul]
    · rw [nsmul_eq_mul]

end LargeTrees.Rows
