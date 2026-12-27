import LargeTrees.Rows.Solid

/-!
# Rows: spreading deficits over completion lists

`Base`: row weights with loads at most one, small total deficit on ordinary objects and small
deficit at each long length. Spreading every deficit uniformly over a list of completions makes
long lengths exact and moves ordinary loads by `O(ε)` (`fill`). `Fractional solution` in
`completion.tex`.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

variable {m : ℕ} {X Y : Fin 3 → Finset ℕ} {w : Nm m × Nm m × Nm m → ℝ} {r B ε c c₁ : ℝ}

structure Base (m : ℕ) (X Y : Fin 3 → Finset ℕ) (w : Nm m × Nm m × Nm m → ℝ) (r B ε : ℝ) :
    Prop where
  nn : ∀ e, 0 ≤ w e
  le : ∀ e, w e ≤ B/m
  row : ∀ e, w e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ objs m X
  floor : ∀ e ∈ rowsIn (objs m Y), r/m ≤ w e
  load_le : ∀ s ∈ objs m X, load tri w s ≤ 1
  total : ∑ s ∈ objs m Y, (1 - load tri w s) ≤ ε * m
  long : ∀ s ∈ objs m X, s ∉ objs m Y → 1 - load tri w s ≤ ε

/-- Completion lists; those of a long length `d` use labels at depth comparable to `m - d`. -/
structure Compl (m : ℕ) (X Y : Fin 3 → Finset ℕ) (c c₁ : ℝ) : Prop where
  le : ∀ i, ∀ x ∈ X i, x ≤ m
  sub : ∀ i, Y i ⊆ X i
  same : ∀ i, i ≠ 2 → Y i = X i
  lab : ∀ i, i ≠ 2 → ∀ x ∈ Y i, c * m ≤ (((Y (oth i)).filter fun y => gap x y ∈ Y 2).card : ℝ)
  ord : ∀ d ∈ Y 2, c * m ≤ (((Y 0).filter fun a => a + d ∈ Y 1).card : ℝ)
  far : ∀ d ∈ X 2, d ∉ Y 2 → m < 2*d ∧ c₁ * m ≤ c * (m - d : ℕ) ∧ c * (m - d : ℕ) ≤
    (((Y 0).filter fun a => a + d ∈ Y 1 ∧ m - d ≤ 3*a ∧ 3*a ≤ 2*(m - d)).card : ℝ)

/-- The completions of `s` by ordinary objects. -/
def comps (m : ℕ) (Y : Fin 3 → Finset ℕ) (s : Nm m) : Finset (Nm m × Nm m × Nm m) :=
  univ.filter fun e => (num m).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
    (∀ z ∈ tri e, z ≠ s → z ∈ objs m Y) ∧
    (s.1 = 2 → s.2.val ∉ Y 2 → m - s.2.val ≤ 3*e.1.2.val ∧ 3*e.1.2.val ≤ 2*(m - s.2.val))

theorem mem_comps {s : Nm m} {e : Nm m × Nm m × Nm m} : e ∈ comps m Y s ↔
    (num m).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧ (∀ z ∈ tri e, z ≠ s → z ∈ objs m Y) ∧
    (s.1 = 2 → s.2.val ∉ Y 2 → m - s.2.val ≤ 3*e.1.2.val ∧ 3*e.1.2.val ≤ 2*(m - s.2.val)) := by
  simp [comps]

theorem card_inj_le {A : Finset ℕ} {F : Finset (Nm m × Nm m × Nm m)} (f : ℕ → Nm m × Nm m × Nm m)
    (hf : ∀ x ∈ A, f x ∈ F) (hi : Set.InjOn f A) : (A.card : ℝ) ≤ F.card :=
  Nat.cast_le.2 (card_le_card_of_injOn f hf hi)

theorem Compl.lab_card (h : Compl m X Y c c₁) {s : Nm m} (hs : s ∈ objs m Y) :
    c * m ≤ (comps m Y s).card := by
  have hle (i) (x) (hx : x ∈ Y i) : x ≤ m := h.le i x (h.sub i hx)
  obtain ⟨i, x⟩ := s
  have hx : x.val ∈ Y i := (mem_filter.1 hs).2
  have hxm := hle _ _ hx
  have he : (ob i x.val : Nm m) = (i, x) := ob_eta (i, x)
  have tri_ord {a b d : ℕ} (hA : a ∈ Y 0) (hb : b ∈ Y 1) (hd : d ∈ Y 2) (z : Nm m)
      (hz : z ∈ tri ((ob 0 a, ob 1 b, ob 2 d) : Nm m × Nm m × Nm m)) : z ∈ objs m Y := by
    simp only [tri, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_objs (hle _ _ hA)).2 hA
    · exact (mem_objs (hle _ _ hb)).2 hb
    · exact (mem_objs (hle _ _ hd)).2 hd
  by_cases h2 : i = 2
  · subst h2
    refine (h.ord _ hx).trans (card_inj_le (fun a => (ob 0 a, ob 1 (a + x.val), ob 2 x.val))
      (fun a ha => ?_) fun a ha a' ha' he' => ?_)
    · obtain ⟨h1, h3⟩ := mem_filter.1 ha
      refine mem_comps.2 ⟨isRow_ob (hle _ _ h1) (hle _ _ h3) (by unfold gap; omega), ?_,
        fun z hz _ => tri_ord h1 h3 hx z hz, fun _ h4 => absurd hx h4⟩
      rw [← he]
      simp [tri]
    · exact ob_inj (hle _ _ (mem_filter.1 ha).1) (hle _ _ (mem_filter.1 ha').1)
        (congrArg Prod.fst he')
  · refine (h.lab i h2 _ hx).trans (card_inj_le (fun y => rowOf m i x.val y)
      (fun y hy => ?_) fun y hy y' hy' he' => ?_)
    · obtain ⟨h1, h3⟩ := mem_filter.1 hy
      have h4 := mem_rowsIn.1 (rowOf_mem h2 hxm (hle _ _ h1) hx h1 h3)
      refine mem_comps.2 ⟨h4.1, ?_, fun z hz _ => h4.2 hz, fun h5 => absurd h5 h2⟩
      rw [← he]
      unfold rowOf
      split
      · next h5 => subst h5; simp [tri]
      · next h5 =>
          have : i = 1 := by fin_cases i <;> simp_all
          subst this; simp [tri]
    · exact (rowOf_inj hxm (hle _ _ (mem_filter.1 hy).1) hxm (hle _ _ (mem_filter.1 hy').1) he').2

theorem Compl.far_card (h : Compl m X Y c c₁) {s : Nm m} (hs : s ∈ objs m X)
    (hs' : s ∉ objs m Y) : s.1 = 2 ∧ m < 2*s.2.val ∧ c₁ * m ≤ c * (m - s.2.val : ℕ) ∧
      c * (m - s.2.val : ℕ) ≤ (comps m Y s).card ∧ s.2.val ∉ Y 2 := by
  have hle (i) (x) (hx : x ∈ Y i) : x ≤ m := h.le i x (h.sub i hx)
  obtain ⟨i, x⟩ := s
  have hx : x.val ∈ X i := (mem_filter.1 hs).2
  have hx' : x.val ∉ Y i := fun hx => hs' (mem_filter.2 ⟨mem_univ _, hx⟩)
  have h2 : i = 2 := Classical.byContradiction fun h2 => hx' (h.same i h2 ▸ hx)
  subst h2
  have he : (ob 2 x.val : Nm m) = (2, x) := ob_eta (2, x)
  obtain ⟨h3, h4, h5⟩ := h.far _ hx hx'
  refine ⟨rfl, h3, h4, h5.trans (card_inj_le
    (fun a => (ob 0 a, ob 1 (a + x.val), ob 2 x.val)) (fun a ha => ?_) fun a ha a' ha' he' => ?_), hx'⟩
  · obtain ⟨h1, h6, h7, h8⟩ := mem_filter.1 ha
    refine mem_comps.2 ⟨isRow_ob (hle _ _ h1) (hle _ _ h6) (by unfold gap; omega), ?_,
      fun z hz hne => ?_, fun _ _ => ?_⟩
    · rw [← he]; simp [tri]
    · simp only [tri, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact (mem_objs (hle _ _ h1)).2 h1
      · exact (mem_objs (hle _ _ h6)).2 h6
      · exact absurd he hne
    · show m - x.val ≤ 3*(ob 0 a : Nm m).2.val ∧ 3*(ob 0 a : Nm m).2.val ≤ 2*(m - x.val)
      rw [ob_val (hle _ _ h1)]
      exact ⟨h7, h8⟩
  · exact ob_inj (hle _ _ (mem_filter.1 ha).1) (hle _ _ (mem_filter.1 ha').1)
      (congrArg Prod.fst he')

/-- **Spreading deficits.** -/
theorem fill (h : Base m X Y w r B ε) (hC : Compl m X Y c c₁) (hm : 1 ≤ m) (hc : 0 < c)
    (hc1 : 0 < c₁) (hcc : c₁ ≤ c) (hε : 0 ≤ ε) :
    ∃ w', (∀ e, 0 ≤ w' e) ∧ (∀ e, w' e ≤ (B + 3/c₁)/m) ∧
      (∀ e, w' e ≠ 0 → (num m).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ objs m X) ∧
      (∀ e ∈ rowsIn (objs m Y), r/m ≤ w' e) ∧
      (∀ s ∈ objs m X, s ∉ objs m Y → load tri w' s = 1) ∧
      ∀ s ∈ objs m Y, |1 - load tri w' s| ≤ 6*ε/c := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hYX : objs m Y ⊆ objs m X := fun s hs =>
    mem_filter.2 ⟨mem_univ _, hC.sub _ (mem_filter.1 hs).2⟩
  let η : Nm m → ℝ := fun s => 1 - load tri w s
  have hη (s) (hs : s ∈ objs m X) : 0 ≤ η s := sub_nonneg.2 (h.load_le s hs)
  have hη1 (s) : η s ≤ 1 := by
    have : 0 ≤ load tri w s := sum_nonneg fun e _ => mul_nonneg (h.nn e) (inc_nn _ _ _)
    simp only [η]; linarith only [this]
  have hcard (s) (hs : s ∈ objs m X) : c₁ * m ≤ (comps m Y s).card := by
    by_cases hY : s ∈ objs m Y
    · exact (mul_le_mul_of_nonneg_right hcc hm0.le).trans (hC.lab_card hY)
    · obtain ⟨-, -, h1, h2, -⟩ := hC.far_card hs hY
      exact h1.trans h2
  have hpos (s) (hs : s ∈ objs m X) : (0:ℝ) < (comps m Y s).card :=
    (mul_pos hc1 hm0).trans_le (hcard s hs)
  let κ : Nm m → ℝ := fun s => η s / (comps m Y s).card
  have hκ (s) (hs : s ∈ objs m X) : 0 ≤ κ s := div_nonneg (hη s hs) (hpos s hs).le
  let w' : Nm m × Nm m × Nm m → ℝ := fun e =>
    w e + ∑ s ∈ objs m X, if e ∈ comps m Y s then κ s else 0
  have hex (e) : 0 ≤ ∑ s ∈ objs m X, if e ∈ comps m Y s then κ s else 0 :=
    sum_nonneg fun s hs => by split; exacts [hκ s hs, le_rfl]
  let cnt : Nm m → Nm m → ℝ := fun s z => (((comps m Y s).filter fun e => z ∈ tri e).card : ℝ)
  have hload (z) : load tri w' z = load tri w z + ∑ s ∈ objs m X, κ s * cnt s z := by
    unfold load
    simp only [w', add_mul, sum_add_distrib, sum_mul]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [cnt]
    rw [← nsmul_eq_mul', ← sum_const, sum_filter, ← sum_filter_add_sum_filter_not univ
      (fun e => e ∈ comps m Y s), sum_eq_zero (s:=univ.filter fun e => ¬ e ∈ comps m Y s)
      (fun e he => by rw [if_neg (mem_filter.1 he).2, zero_mul]), add_zero, filter_mem_eq_inter,
      univ_inter]
    refine sum_congr rfl fun e he => ?_
    rw [if_pos he]
    by_cases hz : z ∈ tri e <;> simp [inc, hz]
  have hself (s) (hs : s ∈ objs m X) : κ s * cnt s s = η s := by
    have h1 : (comps m Y s).filter (fun e => s ∈ tri e) = comps m Y s :=
      filter_true_of_mem fun e he => (mem_comps.1 he).2.1
    simp only [cnt, κ]
    rw [h1, div_mul_cancel₀ _ (hpos s hs).ne']
  have hcnt2 (s z) (hne : s ≠ z) : cnt s z ≤ 2 := by
    simp only [cnt]
    exact_mod_cast two_rows hne fun e he => by
      obtain ⟨h1, h2⟩ := mem_filter.1 he
      exact ⟨(mem_comps.1 h1).1, (mem_comps.1 h1).2.1, h2⟩
  have hcnt0 (s z) (hne : z ≠ s) (hz : z ∉ objs m Y) : cnt s z = 0 := by
    simp only [cnt, Nat.cast_eq_zero, card_eq_zero]
    exact filter_eq_empty_iff.2 fun e he hz' => hz ((mem_comps.1 he).2.2.1 z hz' hne)
  refine ⟨w', fun e => add_nonneg (h.nn e) (hex e), fun e => ?_, fun e he => ?_, fun e he => ?_,
    fun s hs hs' => ?_, fun z hz => ?_⟩
  · -- a row is used by at most its three objects
    have h1 : ∑ s ∈ objs m X, (if e ∈ comps m Y s then κ s else 0) ≤
        ∑ s ∈ tri e, 1/(c₁*m) := by
      rw [← sum_filter]
      refine (sum_le_sum fun s hs => ?_).trans (sum_le_sum_of_subset_of_nonneg
        (fun s hs => (mem_comps.1 (mem_filter.1 hs).2).2.1) fun _ _ _ => by positivity)
      exact div_le_div₀ zero_le_one (hη1 s) (mul_pos hc1 hm0) (hcard s (mem_filter.1 hs).1)
    have h2 : ((tri e).card : ℝ) ≤ 3 := by exact_mod_cast card_le_three
    rw [sum_const, nsmul_eq_mul] at h1
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1/(c₁*m) by positivity)
    have h4 : (B + 3/c₁)/m = B/m + 3*(1/(c₁*m)) := by field_simp; ring
    rw [h4]
    exact add_le_add (h.le e) (h1.trans h3)
  · by_cases h1 : w e = 0
    · have h2 : ∑ s ∈ objs m X, (if e ∈ comps m Y s then κ s else 0) ≠ 0 := fun h2 =>
        he (by simp only [w', h1, h2, add_zero])
      obtain ⟨s, hs, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
      have h4 : e ∈ comps m Y s := Classical.byContradiction fun h4 => h3 (if_neg h4)
      obtain ⟨h5, -, h6, -⟩ := mem_comps.1 h4
      refine ⟨h5, fun z hz => ?_⟩
      by_cases hzs : z = s
      · rw [hzs]; exact hs
      · exact hYX (h6 z hz hzs)
    · exact h.row e h1
  · exact (h.floor e he).trans (le_add_of_nonneg_right (hex e))
  · rw [hload, ← add_sum_erase _ _ hs, hself s hs, sum_eq_zero fun z hz => ?_]
    · simp only [η]; ring
    · rw [hcnt0 z s (ne_of_mem_erase hz).symm hs', mul_zero]
  · have hzX := hYX hz
    rw [hload, ← add_sum_erase _ _ hzX, hself z hzX]
    have h0 : 0 ≤ ∑ s ∈ (objs m X).erase z, κ s * cnt s z := sum_nonneg fun s hs =>
      mul_nonneg (hκ s (mem_of_mem_erase hs)) (Nat.cast_nonneg _)
    have h1 : 1 - (load tri w z + (η z + ∑ s ∈ (objs m X).erase z, κ s * cnt s z)) =
        -∑ s ∈ (objs m X).erase z, κ s * cnt s z := by simp only [η]; ring
    rw [h1, abs_neg, abs_of_nonneg h0]
    -- ordinary senders
    have h2 : ∑ s ∈ ((objs m X).erase z).filter (fun s => s ∈ objs m Y), κ s * cnt s z ≤ 2*ε/c := by
      calc _ ≤ ∑ s ∈ ((objs m X).erase z).filter (fun s => s ∈ objs m Y), 2/(c*m) * η s :=
            sum_le_sum fun s hs => by
              obtain ⟨h3, h4⟩ := mem_filter.1 hs
              have h5 := hC.lab_card h4
              have h6 : κ s ≤ η s / (c*m) :=
                div_le_div_of_nonneg_left (hη s (hYX h4)) (mul_pos hc hm0) h5
              have h7 := mul_le_mul h6 (hcnt2 s z (ne_of_mem_erase h3)) (Nat.cast_nonneg _)
                (div_nonneg (hη s (hYX h4)) (mul_pos hc hm0).le)
              refine h7.trans (le_of_eq ?_)
              ring
        _ ≤ ∑ s ∈ objs m Y, 2/(c*m) * η s := sum_le_sum_of_subset_of_nonneg
            (fun s hs => (mem_filter.1 hs).2) fun s hs _ =>
              mul_nonneg (by positivity) (hη s (hYX hs))
        _ ≤ 2/(c*m) * (ε*m) := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left h.total (by positivity)
        _ = _ := by field_simp; ring
    -- long senders
    have h3 : ∑ s ∈ ((objs m X).erase z).filter (fun s => ¬ s ∈ objs m Y), κ s * cnt s z ≤
        4*ε/c := by
      let x : ℕ := if z.1 = 0 then z.2.val else m - z.2.val
      let F := (((objs m X).erase z).filter fun s => ¬ s ∈ objs m Y).filter fun s =>
        3*x ≤ 2*(m - s.2.val) ∧ m - s.2.val ≤ 3*x
      have hF : ∑ s ∈ ((objs m X).erase z).filter (fun s => ¬ s ∈ objs m Y), κ s * cnt s z =
          ∑ s ∈ F, κ s * cnt s z := by
        refine (sum_subset (filter_subset _ _) fun s hs hs' => ?_).symm
        obtain ⟨h4, h5⟩ := mem_filter.1 hs
        obtain ⟨hne, h6⟩ := mem_erase.1 h4
        obtain ⟨p, hd, -, -, hdY⟩ := hC.far_card h6 h5
        refine mul_eq_zero_of_right _ ?_
        simp only [cnt, Nat.cast_eq_zero, card_eq_zero]
        refine filter_eq_empty_iff.2 fun e he hze => hs' (mem_filter.2 ⟨hs, ?_⟩)
        obtain ⟨hr, hse, -, hf⟩ := mem_comps.1 he
        obtain ⟨f1, f2⟩ := hf p hdY
        have hsd : s = e.2.2 := by
          rcases tri_part hr hse with ⟨q, _⟩ | ⟨q, _⟩ | ⟨_, q⟩
          · rw [p] at q; exact absurd q (by decide)
          · rw [p] at q; exact absurd q (by decide)
          · exact q
        obtain ⟨r0, r1, r2, r3⟩ := hr
        have r3' : ((e.1.2.val : ℤ) - e.2.1.2.val).natAbs = e.2.2.2.val := r3
        rw [← hsd] at r3'
        have l1 := e.2.1.2.isLt
        have l2 := s.2.isLt
        have r0' : e.1.1 = 0 := r0
        have r1' : e.2.1.1 = 1 := r1
        simp only [tri, mem_insert, mem_singleton] at hze
        rcases hze with rfl | rfl | hze
        · simp only [x, r0', if_true]; omega
        · have : ¬ e.2.1.1 = 0 := by rw [r1']; decide
          simp only [x, this, if_false]; omega
        · exact absurd (hsd.trans hze.symm) hne
      rw [hF]
      by_cases hx : x = 0
      · rw [sum_eq_zero fun s hs => ?_]
        · positivity
        · obtain ⟨h4, h5, h6⟩ := mem_filter.1 hs
          obtain ⟨h7, h8⟩ := mem_filter.1 h4
          obtain ⟨-, -, h9, -, -⟩ := hC.far_card (mem_of_mem_erase h7) h8
          have h10 : m - s.2.val = 0 := by omega
          rw [h10, Nat.cast_zero, mul_zero] at h9
          exact absurd h9 (not_le.2 (mul_pos hc1 hm0))
      · have hx1 : (1:ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hx
        have hterm (s) (hs : s ∈ F) : κ s * cnt s z ≤ 4*ε/(3*c*x) := by
          obtain ⟨h4, h5, h6⟩ := mem_filter.1 hs
          obtain ⟨h7, h8⟩ := mem_filter.1 h4
          have h9 := mem_of_mem_erase h7
          obtain ⟨-, -, -, h10, -⟩ := hC.far_card h9 h8
          have h11 : (3*x:ℝ) ≤ 2*((m - s.2.val : ℕ) : ℝ) := by exact_mod_cast h5
          have h12 : c*(3*x/2) ≤ (comps m Y s).card :=
            (mul_le_mul_of_nonneg_left (by linarith only [h11]) hc.le).trans h10
          have h13 : κ s ≤ ε/(c*(3*x/2)) := div_le_div₀ hε (h.long s h9 h8) (by positivity) h12
          refine (mul_le_mul h13 (hcnt2 s z (ne_of_mem_erase h7)) (Nat.cast_nonneg _)
            (by positivity)).trans (le_of_eq ?_)
          field_simp
          ring
        have hFc : (F.card : ℝ) ≤ 3*x/2 + 1 := by
          have h4 : 2*F.card ≤ 3*x + 2 := by
            have h5 : F.card ≤ (Finset.Icc ((3*x+1)/2) (3*x)).card := by
              refine card_le_card_of_injOn (fun s => m - s.2.val) (fun s hs => ?_)
                fun s hs s' hs' he => ?_
              · obtain ⟨_, h5, h6⟩ := mem_filter.1 (mem_coe.1 hs)
                exact mem_coe.2 (mem_Icc.2 ⟨by dsimp only; omega, h6⟩)
              · obtain ⟨h4, -⟩ := mem_filter.1 (mem_coe.1 hs)
                obtain ⟨h7, h8⟩ := mem_filter.1 h4
                obtain ⟨h4', -⟩ := mem_filter.1 (mem_coe.1 hs')
                obtain ⟨h7', h8'⟩ := mem_filter.1 h4'
                obtain ⟨p, -⟩ := hC.far_card (mem_of_mem_erase h7) h8
                obtain ⟨p', -⟩ := hC.far_card (mem_of_mem_erase h7') h8'
                have l1 := s.2.isLt
                have l2 := s'.2.isLt
                dsimp only at he
                exact Prod.ext (p.trans p'.symm) (Fin.ext (by omega))
            rw [Nat.card_Icc] at h5
            omega
          have h5 : (2*F.card:ℝ) ≤ 3*x + 2 := by exact_mod_cast h4
          linarith only [h5]
        refine (sum_le_card_nsmul _ _ _ hterm).trans ?_
        rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right hFc (by positivity)).trans ?_
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hc]
        nlinarith only [mul_nonneg (mul_nonneg hε hc.le) (sub_nonneg.2 hx1), mul_nonneg hε hc.le]
    have h4 : 6*ε/c = 2*ε/c + 4*ε/c := by ring
    rw [← sum_filter_add_sum_filter_not ((objs m X).erase z) (fun s => s ∈ objs m Y), h4]
    exact add_le_add h2 h3

end LargeTrees.Rows
