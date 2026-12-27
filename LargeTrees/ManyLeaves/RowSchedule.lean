import LargeTrees.BoundedSkeleton.Allocation
import LargeTrees.ManyLeaves.RowState

/-!
# Class 2, large sites: the schedule of the rows

`batch A E κ K x`: the batch of sites that serves the row `x`. Rows below `E` cost `2 A`, the others `1`; batch `k` pays `A κ k`.
**`uses_cap`**: no site gives more than `κ k` leaves. **`bad_card`**: few rows are near a change of batch or of section band.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

/-- Integers in one residue class with small diameter. -/
theorem card_diam {m : ℕ} (hm : 0 < m) {T : Finset ℤ} {ℓ : ℤ} (hℓ : 0 ≤ ℓ)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≤ y → y - x ≤ ℓ ∧ (m : ℤ) ∣ y - x) : (m : ℤ) * T.card ≤ ℓ + m := by
  have m0 : (0 : ℤ) < m := by exact_mod_cast hm
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp only [card_empty, Nat.cast_zero, mul_zero]; positivity
  have ha := T.min'_mem hT
  have hl : ∀ x ∈ T, T.min' hT ≤ x := fun x hx => T.min'_le x hx
  generalize T.min' hT = a at ha hl
  have h1 : T.card ≤ (Icc (0:ℤ) (ℓ / m)).card := by
    refine card_le_card_of_injOn (fun x => (x - a) / m) (fun x hx => ?_) fun x hx y hy e => ?_
    · have := h a ha x hx (hl x hx)
      exact mem_coe.2 (mem_Icc.2 ⟨Int.ediv_nonneg (sub_nonneg.2 (hl x hx)) m0.le, Int.ediv_le_ediv m0 this.1⟩)
    · have e1 := Int.mul_ediv_cancel' (h a ha x hx (hl x hx)).2
      have e2 := Int.mul_ediv_cancel' (h a ha y hy (hl y hy)).2
      simp only at e
      rw [e] at e1; linarith
  have h2 : (0:ℤ) ≤ ℓ / m := Int.ediv_nonneg hℓ m0.le
  rw [Int.card_Icc] at h1
  have h3 : (T.card : ℤ) ≤ ℓ / m + 1 := by omega
  have h4 := Int.mul_ediv_self_le (x := ℓ) m0.ne'
  have h5 := mul_le_mul_of_nonneg_left h3 m0.le
  linarith

/-- The same for several classes. -/
theorem card_classes {α : Type*} [DecidableEq α] {m : ℕ} (hm : 0 < m) (S : Finset α) (c : ℤ → α) {T : Finset ℤ} {ℓ : ℤ} (hℓ : 0 ≤ ℓ)
    (hT : ∀ x ∈ T, c x ∈ S) (h : ∀ x ∈ T, ∀ y ∈ T, x ≤ y → y - x ≤ ℓ ∧ (c x = c y → (m : ℤ) ∣ y - x)) :
    (m : ℤ) * T.card ≤ S.card * (ℓ + m) := by
  rw [card_eq_sum_card_fiberwise hT, Nat.cast_sum, mul_sum]
  refine (sum_le_card_nsmul _ _ (ℓ + m) fun s _ => card_diam hm hℓ fun x hx y hy hxy => ?_).trans (by rw [nsmul_eq_mul])
  obtain ⟨h1, h2⟩ := mem_filter.1 hx
  obtain ⟨h3, h4⟩ := mem_filter.1 hy
  exact ⟨(h x h1 y h3 hxy).1, (h x h1 y h3 hxy).2 (h2.trans h4.symm)⟩

/-- Few integers are near the threshold of a monotone predicate. -/
theorem card_near {Q : ℤ → Prop} (hQ : ∀ x y, x ≤ y → Q x → Q y) {g : ℕ} {T : Finset ℤ}
    (h : ∀ b ∈ T, ∃ x x', |x - b| ≤ g ∧ |x' - b| ≤ g ∧ Q x ∧ ¬ Q x') : T.card ≤ 2 * g + 1 := by
  have := card_diam (m := 1) one_pos (T := T) (ℓ := 2 * g) (by positivity) fun b hb b' hb' hbb => by
    refine ⟨?_, by simp⟩
    obtain ⟨x, -, h1, -, h2, -⟩ := h b hb
    obtain ⟨-, x', -, h3, -, h4⟩ := h b' hb'
    have h5 : x' < x := lt_of_not_le fun h6 => h4 (hQ _ _ h6 h2)
    have := abs_le.1 h1; have := abs_le.1 h3; linarith
  push_cast at this; omega

/-- Cost of the rows below `x`. -/
def cost (A E x : ℤ) : ℤ := if x ≤ E then 2 * A * x else 2 * A * E + (x - E)

theorem cost_lip {A E x y : ℤ} (hA : 1 ≤ A) (h : x ≤ y) : y - x ≤ cost A E y - cost A E x ∧ (y ≤ E → cost A E y - cost A E x = 2 * A * (y - x)) := by
  unfold cost
  refine ⟨?_, fun h1 => by rw [if_pos h1, if_pos (h.trans h1)]; ring⟩
  split_ifs with h1 h2 h2
  · nlinarith
  · exact absurd (h.trans h1) h2
  · nlinarith
  · linarith

theorem cost_mono {A E x y : ℤ} (hA : 1 ≤ A) (h : x ≤ y) : cost A E x ≤ cost A E y := by
  have := (cost_lip (E := E) hA h).1; linarith

/-- The batch of the row `x`. -/
def batch (A E : ℤ) (κ : ℕ → ℕ) (K : ℕ) (x : ℤ) : ℕ :=
  Nat.findGreatest (fun j => A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x) (K - 1)

theorem batch_lt {A E : ℤ} {κ : ℕ → ℕ} {K : ℕ} (hK : 0 < K) (x : ℤ) : batch A E κ K x < K := by
  have := Nat.findGreatest_le (P := fun j => A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x) (K - 1)
  unfold batch; omega

theorem batch_ne {A E : ℤ} {κ : ℕ → ℕ} {K : ℕ} (hK : 0 < K) {x y : ℤ} (h : batch A E κ K x ≠ batch A E κ K y) :
    ∃ j < K, ¬ (A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x ↔ A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E y) := by
  by_contra hc
  have key : ∀ x y : ℤ, (∀ j < K, A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x → A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E y) →
      batch A E κ K x ≤ batch A E κ K y := fun x y h1 => by
    by_cases h0 : batch A E κ K x = 0
    · rw [h0]; exact Nat.zero_le _
    · have h2 := batch_lt (A := A) (E := E) (κ := κ) hK x
      exact Nat.le_findGreatest (by omega) (h1 _ h2 (Nat.findGreatest_of_ne_zero rfl h0))
  have hc' : ∀ j < K, (A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x ↔ A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E y) := fun j hj => by
    by_contra h1; exact hc ⟨j, hj, h1⟩
  exact h (le_antisymm (key x y fun j hj => (hc' j hj).1) (key y x fun j hj => (hc' j hj).2))

/-- Rows of one batch are close to each other. -/
theorem batch_diam {A E : ℤ} {κ : ℕ → ℕ} {K : ℕ} (hA : 1 ≤ A) (hE : 0 ≤ E) {x y : ℤ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : cost A E y < A * ∑ i ∈ range K, (κ i : ℤ)) (h : batch A E κ K x = batch A E κ K y) :
    y - x ≤ A * κ (batch A E κ K x) ∧ (y ≤ E → 2 * (y - x) ≤ κ (batch A E κ K x)) := by
  obtain ⟨k, hk⟩ : ∃ k, k = batch A E κ K x := ⟨_, rfl⟩
  have c0 : (0:ℤ) ≤ cost A E x := by have := cost_mono (E := E) hA hx; rwa [show cost A E 0 = 0 by simp [cost, hE]] at this
  have K0 : 0 < K := Nat.pos_of_ne_zero fun h0 => by
    have := cost_mono (E := E) hA hxy
    rw [h0] at hy; simp at hy; linarith
  have h1 : A * ∑ i ∈ range k, (κ i : ℤ) ≤ cost A E x := by
    rw [hk]
    exact Nat.findGreatest_spec (P := fun j => A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x) (Nat.zero_le (K - 1)) (by simpa using c0)
  have h2 : cost A E y < A * ∑ i ∈ range (k + 1), (κ i : ℤ) := by
    have h3 : k < K := hk ▸ batch_lt K0 x
    by_cases h4 : k + 1 = K
    · rw [h4]; exact hy
    · exact not_le.1 (Nat.findGreatest_is_greatest (P := fun j => A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E y) (n := K - 1)
        (show batch A E κ K y < k + 1 by rw [← h, ← hk]; exact Nat.lt_succ_self k) (by omega))
  rw [sum_range_succ, mul_add] at h2
  rw [← hk]
  obtain ⟨h5, h6⟩ := cost_lip (E := E) hA hxy
  refine ⟨by linarith, fun h7 => ?_⟩
  have h8 := h6 h7
  have h9 : A * (2 * (y - x)) ≤ A * κ k := by linarith
  exact le_of_mul_le_mul_left h9 (by linarith)

theorem cap_ar {m c B κ n r : ℤ} (hm : 0 < m) (h : m * n ≤ c * (B + m)) (h2 : r * c * B ≤ m * κ) (hr : 0 ≤ r) : r * n ≤ κ + r * c := by
  refine le_of_mul_le_mul_left ?_ hm
  have := mul_le_mul_of_nonneg_left h hr
  linarith

variable {L₁ q : ℕ} {D : RowData L₁ q}

set_option maxHeartbeats 1000000 in
/-- **Capacity.** -/
theorem uses_cap (h : D.Ok) (hcop : Nat.Coprime L₁ q) {A E : ℤ} {κ : ℕ → ℕ} {K : ℕ} (hA : 1 ≤ A) (hE : 0 ≤ E) (hk : D.k = batch A E κ K)
    (hOp : ∀ x, ¬ D.Op x) (hq : 2 ≤ q) (h1 : 28 * D.D1.card * A ≤ L₁ * q) (h2 : 8 * D.D1.card * A ≤ L₁) (h3 : 8 * A ≤ q)
    (hκ : ∀ k, 28 * (q + 1) * L₁ ≤ κ k)
    (own : ℤ → ℕ × Option (Option (ZMod q)))
    (o1 : ∀ k < K, ∀ ρ ∈ D.D2, ∀ j, own (site7 D.P (D.t ρ k) (D.s₁ ρ k) (D.s₂ ρ k) (D.ψ ρ k) j) = (k, some (some ρ)))
    (o2 : ∀ k < K, own (D.P - D.σ k) = (k, none))
    (o3 : ∀ k < K, own (D.P - D.s k) = (k, some none) ∧ own (D.p k) = (k, some none) ∧ own (D.P - (D.s k + (q - 1) * D.p k)) = (k, some none))
    (X : Finset ℤ) (hX : ∀ x ∈ X, 0 ≤ x ∧ cost A E x < A * ∑ i ∈ range K, (κ i : ℤ)) (hSu : ∀ x ∈ X, D.Su x → x ≤ E) (l : ℤ) :
    D.uses X l ≤ κ (own l).1 := by
  classical
  haveI : NeZero L₁ := ⟨h.hL.ne'⟩
  haveI : NeZero q := ⟨h.hq.ne'⟩
  have L0 : (0:ℤ) < L₁ := by exact_mod_cast h.hL
  have q0 : (0:ℤ) < q := by exact_mod_cast h.hq
  have hK : 0 < K ∨ X = ∅ := by
    rcases Nat.eq_zero_or_pos K with rfl | h0
    · right; refine eq_empty_of_forall_not_mem fun x hx => ?_
      obtain ⟨a1, a2⟩ := hX x hx
      have := cost_mono (E := E) hA a1
      rw [show cost A E 0 = 0 by simp [cost, hE]] at this
      simp at a2; linarith
    · exact Or.inl h0
  rcases hK with hK | rfl
  swap; · simp [RowData.uses]
  have kK : ∀ x, D.k x < K := fun x => by rw [hk]; exact batch_lt hK x
  obtain ⟨w1, w2⟩ : (∀ x, ¬(D.Ref x ∧ D.Pr x)) ∧ ((∀ x, ¬(D.Ref x ∧ D.Sur x)) ∧ ∀ x, ¬(D.Pr x ∧ D.Sur x)) :=
    ⟨fun x => (h.not_two (x := x)).1, fun x => (h.not_two (x := x)).2.1, fun x => (h.not_two (x := x)).2.2⟩
  have own1 : ∀ x, D.Ref x → D.SiteOf x l → own l = (D.k x, some (some (x : ZMod q))) := fun x hr hs => by
    rcases hs with ⟨-, j, rfl⟩ | ⟨h5, -⟩ | ⟨h5, -⟩
    · exact o1 _ (kK x) _ hr.2 j
    · exact absurd ⟨hr, h5⟩ (w1 x)
    · exact absurd ⟨hr, h5⟩ (w2.1 x)
  have own2 : ∀ x, D.Pr x → D.SiteOf x l → own l = (D.k x, none) := fun x hr hs => by
    rcases hs with ⟨h5, -⟩ | ⟨-, rfl⟩ | ⟨h5, -⟩
    · exact absurd ⟨h5, hr⟩ (w1 x)
    · exact o2 _ (kK x)
    · exact absurd ⟨hr, h5⟩ (w2.2 x)
  have own3 : ∀ x, D.Sur x → D.SiteOf x l → own l = (D.k x, some none) := fun x hr hs => by
    rcases hs with ⟨h5, -⟩ | ⟨h5, -⟩ | ⟨-, rfl | rfl | rfl⟩
    · exact absurd ⟨h5, hr⟩ (w2.1 x)
    · exact absurd ⟨h5, hr⟩ (w2.2 x)
    · exact (o3 _ (kK x)).1
    · exact (o3 _ (kK x)).2.1
    · exact (o3 _ (kK x)).2.2
  rcases hol : own l with ⟨k, ty⟩
  have κk := hκ k
  have κk' : (28 * (q + 1) * L₁ : ℤ) ≤ κ k := by exact_mod_cast κk
  have dm : ∀ x ∈ X, ∀ y ∈ X, D.k x = k → D.k y = k → x ≤ y → y - x ≤ A * κ k ∧ (y ≤ E → 2 * (y - x) ≤ κ k) := fun x hx y hy e1 e2 hxy => by
    have := batch_diam (κ := κ) (K := K) hA hE (hX x hx).1 hxy (hX y hy).2 (by rw [← hk, e1, e2])
    rwa [← hk, e1] at this
  have dL : ∀ x y : ℤ, (x : ZMod L₁) = y → (L₁ : ℤ) ∣ y - x := fun x y e => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have dq : ∀ x y : ℤ, (x : ZMod q) = y → (q : ℤ) ∣ y - x := fun x y e => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have dLq : ∀ x y : ℤ, (x : ZMod L₁) = y → (x : ZMod q) = y → ((L₁ * q : ℕ) : ℤ) ∣ y - x := fun x y e e' => by
    rw [Nat.cast_mul]; exact (Nat.isCoprime_iff_coprime.2 hcop).mul_dvd (dL x y e) (dq x y e')
  have Lq0 : 0 < L₁ * q := Nat.mul_pos h.hL h.hq
  have Aκ : 0 ≤ A * κ k := by positivity
  have cD1 : (0:ℤ) ≤ D.D1.card := Nat.cast_nonneg _
  have cZ1 : (D.Z1.card : ℤ) ≤ L₁ := by exact_mod_cast (card_le_univ D.Z1).trans (ZMod.card L₁).le
  have cZ1' : (0:ℤ) ≤ D.Z1.card := Nat.cast_nonneg _
  have cD1' : (D.D1.card : ℤ) ≤ L₁ := by exact_mod_cast (card_le_univ D.D1).trans (ZMod.card L₁).le
  have κ0 : (0:ℤ) ≤ κ k := Nat.cast_nonneg _
  unfold RowData.uses
  simp only
  have e1 : ty ≠ none → (X.filter fun x => D.Pr x ∧ D.SiteOf x l) = ∅ := fun hty => filter_eq_empty_iff.2 fun x _ ⟨h5, h6⟩ => hty (by
    have := own2 x h5 h6; rw [hol] at this; exact (Prod.ext_iff.1 this).2)
  have e2 : ty ≠ some none → (X.filter fun x => D.Sur x ∧ D.SiteOf x l) = ∅ := fun hty => filter_eq_empty_iff.2 fun x _ ⟨h5, h6⟩ => hty (by
    have := own3 x h5 h6; rw [hol] at this; exact (Prod.ext_iff.1 this).2)
  have e3 : (∀ ρ, ty ≠ some (some ρ)) → (X.filter fun x => D.Ref x ∧ D.SiteOf x l) = ∅ := fun hty => filter_eq_empty_iff.2 fun x _ ⟨h5, h6⟩ =>
    hty _ (by have := own1 x h5 h6; rw [hol] at this; exact (Prod.ext_iff.1 this).2)
  rcases ty with - | (- | ρ)
  · -- pairs
    rw [e2 (by simp), e3 (by simp), card_empty, mul_zero, mul_zero, zero_add, add_zero]
    obtain ⟨T, hT⟩ : ∃ T, T = X.filter fun x => D.Pr x ∧ D.SiteOf x l := ⟨_, rfl⟩
    rw [← hT]
    have mT : ∀ x ∈ T, x ∈ X ∧ D.Pr x ∧ D.k x = k := fun x hx => by
      rw [hT] at hx
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 hx
      have := own2 x h6 h7; rw [hol] at this; exact ⟨h5, h6, (Prod.ext_iff.1 this).1.symm⟩
    have c1 := card_classes h.hL D.D1 (fun x : ℤ => (x : ZMod L₁)) (T := T.filter fun x : ℤ => (x : ZMod L₁) ∈ D.D1) Aκ
      (fun x hx => (mem_filter.1 hx).2) fun x hx y hy hxy => by
        obtain ⟨a1, a2, a3⟩ := mT x (mem_filter.1 hx).1
        obtain ⟨b1, b2, b3⟩ := mT y (mem_filter.1 hy).1
        exact ⟨(dm x a1 y b1 a3 b3 hxy).1, dL x y⟩
    have c2 := card_classes Lq0 D.Z1 (fun x : ℤ => (x : ZMod L₁)) (T := T.filter fun x : ℤ => (x : ZMod L₁) ∉ D.D1) Aκ
      (fun x hx => by
        obtain ⟨a1, a2⟩ := mem_filter.1 hx
        rcases (mT x a1).2.1 with h5 | h5
        · exact absurd h5.1 a2
        · exact h5.1) fun x hx y hy hxy => by
        obtain ⟨a1, a2, a3⟩ := mT x (mem_filter.1 hx).1
        obtain ⟨b1, b2, b3⟩ := mT y (mem_filter.1 hy).1
        have h6 : ∀ x : ℤ, D.Pr x → (x : ZMod L₁) ∉ D.D1 → (x : ZMod q) = 0 := fun x h5 h7 => by
          rcases h5 with h5 | h5
          · exact absurd h5.1 h7
          · exact h5.2.2.resolve_right (hOp x)
        exact ⟨(dm x a1 y b1 a3 b3 hxy).1, fun e => dLq x y e ((h6 x a2 (mem_filter.1 hx).2).trans (h6 y b2 (mem_filter.1 hy).2).symm)⟩
    have c3 := filter_card_add_filter_neg_card_eq_card (s := T) (fun x : ℤ => (x : ZMod L₁) ∈ D.D1)
    push_cast at c2
    generalize (T.filter fun x : ℤ => (x : ZMod L₁) ∈ D.D1).card = n₁ at c1 c3
    generalize (T.filter fun x : ℤ => (x : ZMod L₁) ∉ D.D1).card = n₂ at c2 c3
    have h2' : (8 * D.D1.card * A : ℤ) ≤ L₁ := h2
    have q1 := cap_ar (r := 8) (κ := κ k) L0 c1 (by have := mul_le_mul_of_nonneg_right h2' κ0; linarith) (by norm_num)
    have q2 := cap_ar (r := 8) (κ := κ k) (mul_pos L0 q0) c2 (by
      have a1 := mul_le_mul cZ1 h3 (by linarith) L0.le
      have a2 := mul_le_mul_of_nonneg_right a1 κ0
      linarith) (by norm_num)
    have q3 : (n₁ : ℤ) + n₂ = T.card := by exact_mod_cast c3
    have a5 : (0:ℤ) ≤ q * L₁ := by positivity
    have : (2 * T.card : ℤ) ≤ κ k := by linarith
    exact_mod_cast this
  · -- surplus
    rw [e1 (by simp), e3 (by simp), card_empty, mul_zero, mul_zero, zero_add, zero_add]
    obtain ⟨T, hT⟩ : ∃ T, T = X.filter fun x => D.Sur x ∧ D.SiteOf x l := ⟨_, rfl⟩
    rw [← hT]
    have mT : ∀ x ∈ T, x ∈ X ∧ D.Sur x ∧ D.k x = k := fun x hx => by
      rw [hT] at hx
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 hx
      have := own3 x h6 h7; rw [hol] at this; exact ⟨h5, h6, (Prod.ext_iff.1 this).1.symm⟩
    have c2 := card_classes Lq0 D.Z1 (fun x : ℤ => (x : ZMod L₁)) (T := T) (ℓ := κ k / 2) (by positivity) (fun x hx => (mT x hx).2.1.1)
      fun x hx y hy hxy => by
        obtain ⟨a1, a2, a3⟩ := mT x hx
        obtain ⟨b1, b2, b3⟩ := mT y hy
        have := (dm x a1 y b1 a3 b3 hxy).2 (hSu y b1 b2.2.2)
        exact ⟨by omega, fun e => dLq x y e (a2.2.1.trans b2.2.1.symm)⟩
    push_cast at c2
    have h5 : 2 * ((κ k : ℤ) / 2) ≤ κ k := by omega
    have q2 : (2 : ℤ) ≤ q := by exact_mod_cast hq
    have q1 := cap_ar (r := 4 * (q + 1)) (κ := 3 * κ k) (mul_pos L0 q0) c2 (by
      have a1 := mul_le_mul_of_nonneg_right cZ1 (show (0:ℤ) ≤ 4 * (q + 1) * ((κ k : ℤ) / 2) by positivity)
      have a2 := mul_le_mul_of_nonneg_left h5 (show (0:ℤ) ≤ 2 * (q + 1) * L₁ by positivity)
      have a3 := mul_le_mul_of_nonneg_right (show (2 * (q + 1) : ℤ) ≤ 3 * q by linarith) (show (0:ℤ) ≤ L₁ * κ k by positivity)
      linarith) (by positivity)
    have a4 := mul_le_mul_of_nonneg_left cZ1 (show (0:ℤ) ≤ 4 * (q + 1) by positivity)
    have a5 : (0:ℤ) ≤ (q + 1) * L₁ := by positivity
    have : ((q + 1) * T.card : ℤ) ≤ κ k := by linarith
    exact_mod_cast this
  · -- refill
    rw [e1 (by simp), e2 (by simp), card_empty, mul_zero, mul_zero, add_zero, add_zero]
    obtain ⟨T, hT⟩ : ∃ T, T = X.filter fun x => D.Ref x ∧ D.SiteOf x l := ⟨_, rfl⟩
    rw [← hT]
    have mT : ∀ x ∈ T, x ∈ X ∧ D.Ref x ∧ D.k x = k ∧ (x : ZMod q) = ρ := fun x hx => by
      rw [hT] at hx
      obtain ⟨h5, h6, h7⟩ := mem_filter.1 hx
      have := own1 x h6 h7; rw [hol] at this
      exact ⟨h5, h6, (Prod.ext_iff.1 this).1.symm, by have := (Prod.ext_iff.1 this).2; simp at this; exact this.symm⟩
    have c2 := card_classes Lq0 D.D1 (fun x : ℤ => (x : ZMod L₁)) (T := T) Aκ (fun x hx => (mT x hx).2.1.1)
      fun x hx y hy hxy => by
        obtain ⟨a1, a2, a3, a4⟩ := mT x hx
        obtain ⟨b1, b2, b3, b4⟩ := mT y hy
        exact ⟨(dm x a1 y b1 a3 b3 hxy).1, fun e => dLq x y e (a4.trans b4.symm)⟩
    push_cast at c2
    have h1' : (28 * D.D1.card * A : ℤ) ≤ L₁ * q := h1
    have q1 := cap_ar (r := 28) (κ := κ k) (mul_pos L0 q0) c2 (by have := mul_le_mul_of_nonneg_right h1' κ0; linarith) (by norm_num)
    have a5 : (0:ℤ) ≤ q * L₁ := by positivity
    have : (14 * T.card : ℤ) ≤ κ k := by linarith
    exact_mod_cast this

/-- The labels `x` near which the rows may fail. -/
theorem bad_card {A E : ℤ} {κ : ℕ → ℕ} {K G : ℕ} (hA : 1 ≤ A) (hK : 0 < K) (hk : D.k = batch A E κ K) (hG : D.G = G)
    (hFar : ∀ x, D.G < x → 2 * x + 2 * D.G < D.P → (∀ x', |x' - x| ≤ D.G → D.k x' = D.k x) →
      (∀ x', |x' - x| ≤ D.G → 4 ∣ x' - x → (D.Su x' ↔ D.Su x)) → D.Far x)
    (Ed : Finset ℤ) (hEd : ∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (D.Su x' ↔ D.Su x))
    (Sk B : Finset ℤ) (hB : ∀ b ∈ B, 0 < b ∧ 2 * b < D.P ∧ ∃ x, |x - b| ≤ D.G ∧ (¬ D.Far x ∨ x ∈ Sk)) :
    B.card ≤ (4 * G + 1) * (K + Ed.card + 2) + (2 * G + 1) * Sk.card := by
  classical
  have cov : B ⊆ (B.filter fun b : ℤ => b ≤ 2 * G) ∪ (B.filter fun b : ℤ => D.P ≤ 2 * b + 4 * G) ∪
      ((range K).biUnion fun j => B.filter fun b : ℤ => ∃ x x' : ℤ, |x - b| ≤ (2 * G : ℕ) ∧ |x' - b| ≤ (2 * G : ℕ) ∧
        A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x ∧ ¬ A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x') ∪
      (Ed.biUnion fun e => B.filter fun b : ℤ => ∃ x x' : ℤ, |x - b| ≤ (2 * G : ℕ) ∧ |x' - b| ≤ (2 * G : ℕ) ∧ e < x ∧ ¬ e < x') ∪
      Sk.biUnion fun x => Icc (x - G) (x + G) := fun b hb => by
    obtain ⟨b1, b2, x, b3, b4⟩ := hB b hb
    rw [hG] at b3
    have b5 := abs_le.1 b3
    have tr : ∀ x', |x' - x| ≤ (G : ℤ) → |x' - b| ≤ ((2 * G : ℕ) : ℤ) := fun x' h1 => by
      have := abs_le.1 h1; rw [abs_le]; push_cast; constructor <;> linarith
    have tx : |x - b| ≤ ((2 * G : ℕ) : ℤ) := tr x (by simp)
    simp only [mem_union, mem_biUnion, mem_filter, mem_range, mem_Icc]
    rcases b4 with b4 | b4
    · by_contra hc
      simp only [not_or] at hc
      obtain ⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, -⟩ := hc
      rw [not_and] at c1 c2
      have c1 := c1 hb
      have c2 := c2 hb
      refine b4 (hFar x (by rw [hG]; linarith) (by rw [hG]; linarith) (fun x' h1 => ?_) fun x' h1 h2 => ?_)
      · rw [hG] at h1
        by_contra h3
        rw [hk] at h3
        obtain ⟨j, hj, h4⟩ := batch_ne hK h3
        refine c3 ⟨j, hj, hb, ?_⟩
        by_cases h5 : A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x
        · exact ⟨x, x', tx, tr x' h1, h5, fun h6 => h4 ⟨fun _ => h5, fun _ => h6⟩⟩
        · exact ⟨x', x, tr x' h1, tx, by_contra fun h6 => h4 ⟨fun h => absurd h h6, fun h => absurd h h5⟩, h5⟩
      · rw [hG] at h1
        refine hEd x x' h2 fun e he => ?_
        by_contra h4
        refine c4 ⟨e, he, hb, ?_⟩
        by_cases h5 : x ≤ e
        · exact ⟨x', x, tr x' h1, tx, not_le.1 fun h6 => h4 ⟨fun _ => h6, fun _ => h5⟩, not_lt.2 h5⟩
        · exact ⟨x, x', tx, tr x' h1, not_le.1 h5, fun h6 => h4 ⟨fun h => absurd h h5, fun h => absurd h (not_le.2 h6)⟩⟩
    · exact Or.inr ⟨x, b4, by linarith, by linarith⟩
  have n1 : (B.filter fun b : ℤ => b ≤ 2 * G).card ≤ 4 * G + 1 := by
    have := card_diam (m := 1) one_pos (T := B.filter fun b : ℤ => b ≤ 2 * G) (ℓ := 2 * G) (by positivity) fun x hx y hy hxy => by
      have h1 := (hB x (mem_filter.1 hx).1).1
      have h2 := (mem_filter.1 hy).2
      exact ⟨by linarith, by simp⟩
    push_cast at this; omega
  have n2 : (B.filter fun b : ℤ => D.P ≤ 2 * b + 4 * G).card ≤ 4 * G + 1 := by
    have := card_diam (m := 1) one_pos (T := B.filter fun b : ℤ => D.P ≤ 2 * b + 4 * G) (ℓ := 2 * G) (by positivity) fun x hx y hy hxy => by
      have h1 := (hB y (mem_filter.1 hy).1).2.1
      have h2 := (mem_filter.1 hx).2
      exact ⟨by linarith, by simp⟩
    push_cast at this; omega
  have n3 : ((range K).biUnion fun j => B.filter fun b : ℤ => ∃ x x' : ℤ, |x - b| ≤ (2 * G : ℕ) ∧ |x' - b| ≤ (2 * G : ℕ) ∧
        A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x ∧ ¬ A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x').card ≤ K * (4 * G + 1) := by
    refine (card_biUnion_le_card_mul _ _ (4 * G + 1) fun j _ => ?_).trans (by rw [card_range])
    have := card_near (Q := fun x => A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x) (fun x y hxy h1 => h1.trans (cost_mono hA hxy)) (g := 2 * G)
      (T := B.filter fun b : ℤ => ∃ x x' : ℤ, |x - b| ≤ (2 * G : ℕ) ∧ |x' - b| ≤ (2 * G : ℕ) ∧
        A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x ∧ ¬ A * ∑ i ∈ range j, (κ i : ℤ) ≤ cost A E x') fun b hb => (mem_filter.1 hb).2
    omega
  have n4 : (Ed.biUnion fun e => B.filter fun b : ℤ => ∃ x x' : ℤ, |x - b| ≤ (2 * G : ℕ) ∧ |x' - b| ≤ (2 * G : ℕ) ∧ e < x ∧ ¬ e < x').card ≤
      Ed.card * (4 * G + 1) := by
    refine card_biUnion_le_card_mul _ _ (4 * G + 1) fun e _ => ?_
    have := card_near (Q := fun x => e < x) (fun x y hxy h1 => lt_of_lt_of_le h1 hxy) (g := 2 * G)
      (T := B.filter fun b : ℤ => ∃ x x' : ℤ, |x - b| ≤ (2 * G : ℕ) ∧ |x' - b| ≤ (2 * G : ℕ) ∧ e < x ∧ ¬ e < x') fun b hb => (mem_filter.1 hb).2
    omega
  have n5 : (Sk.biUnion fun x => Icc (x - G) (x + G)).card ≤ Sk.card * (2 * G + 1) := by
    refine card_biUnion_le_card_mul _ _ (2 * G + 1) fun x _ => ?_
    rw [Int.card_Icc]; omega
  refine (card_le_card cov).trans ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add n1 n2)) n3)) n4)) n5) |>.trans ?_)
  nlinarith

end LargeTrees.ManyLeaves
