import LargeTrees.ManyLeaves.ConsistentOn
import LargeTrees.ManyLeaves.Identities

/-!
# Expanding sections (`degree.tex`, "Few leaves elsewhere"; `chains.tex`, "Replacing a section")

`C` is the real tree. Section `i < r` is a bare downward path `y i 0, …, y i (36 + K)`. In the
compressed tree `C'` only `y i 0, …, y i 42` are kept, and what hung from `y i (36 + K)` hangs from
`y i 42`. A consistent labelling of the compressed tree with a hole (`HoleAt`) at positions
`t i + 9, …, t i + 15` of every section, and paths `x i 0, …, x i K` between the hole ends whose
ranks and lengths agree in total, give a consistent labelling of `C`.
-/

open Finset

namespace LargeTrees.ManyLeaves

open Anchor

/-- The six lengths of a hole are its five interior labels and its lower end. -/
theorem Anchor.HoleAt.bal {F A : ℤ} {x : ℕ → ℤ} (h : HoleAt F A x) :
    ∑ j ∈ range 6, ({|x (9 + j + 1) - x (9 + j)|} : Multiset ℤ) =
      ∑ j ∈ range 5, ({x (10 + j)} : Multiset ℤ) + {x 15} := by
  obtain ⟨h0, -, -, T, Y, hU, h1, h2, e1, e2, e3, e4, e5⟩ := h
  have := connect6 hU h0 h1 h2
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, e1, e2, e3, e4, e5]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] at this
  simp only [add_assoc] at this ⊢
  exact this

theorem Anchor.HoleAt.scale {F A : ℤ} {x : ℕ → ℤ} (h : HoleAt F A x) {L : ℤ} (hL : 0 < L) :
    HoleAt (L * F) (L * A) fun j => L * x j := by
  obtain ⟨h0, h61, hA, T, Y, hU, h1, h2, e1, e2, e3, e4, e5⟩ := h
  have m1 := mul_le_mul_of_nonneg_left h61 hL.le
  have m2 := mul_le_mul_of_nonneg_left hA hL.le
  have m3 := mul_lt_mul_of_pos_left h1 hL
  have m4 := mul_lt_mul_of_pos_left h2 hL
  refine ⟨mul_pos hL h0, ?_, ?_, L * T, L * Y, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> beta_reduce
  · linarith
  · linarith
  · rw [hU]; ring
  · linarith
  · linarith
  · rw [e1]
  · rw [e2]; ring
  · rw [e3]; ring
  · rw [e4]; ring
  · rw [e5]; ring
/-- Labels along an expanded section. -/
def splice (K t : ℕ) (g x : ℕ → ℤ) (k : ℕ) : ℤ :=
  if k ≤ t + 9 then g k else if k < t + 9 + K then x (k - (t + 9)) else g (k - (K - 6))

theorem splice_bal {K t : ℕ} (hK : 6 ≤ K) (ht : t ≤ 23) {g x : ℕ → ℤ} (hx0 : x 0 = g (t + 9))
    (hxK : x K = g (t + 15)) {P N : Multiset ℤ}
    (hhole : ∑ j ∈ range 6, ({|g (t + 9 + j + 1) - g (t + 9 + j)|} : Multiset ℤ) =
      ∑ j ∈ range 5, ({g (t + 10 + j)} : Multiset ℤ) + {g (t + 15)})
    (hbal : ∑ j ∈ range K, ({|x (j + 1) - x j|} : Multiset ℤ) + P =
      ∑ j ∈ range (K - 1), ({x (j + 1)} : Multiset ℤ) + {x K} + N) :
    ∑ k ∈ range (36 + K), ({|splice K t g x (k + 1) - splice K t g x k|} : Multiset ℤ) +
        ∑ k ∈ range 43, ({g k} : Multiset ℤ) + P =
      ∑ k ∈ range (37 + K), ({splice K t g x k} : Multiset ℤ) +
        ∑ k ∈ range 42, ({|g (k + 1) - g k|} : Multiset ℤ) + N := by
  have s1 : ∀ k ≤ t + 9, splice K t g x k = g k := fun k hk => by simp [splice, hk]
  have s2 : ∀ j ≤ K, splice K t g x (t + 9 + j) = x j := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · rw [s1 _ (by omega), hx0]
    · simp only [splice]
      rw [if_neg (by omega)]
      rcases hj.lt_or_eq with h | rfl
      · rw [if_pos (by omega)]; congr 1; omega
      · rw [if_neg (by omega), hxK]; congr 1; omega
  have s3 : ∀ j, splice K t g x (t + 9 + K + j) = g (t + 15 + j) := fun j => by
    simp only [splice]
    rw [if_neg (by omega), if_neg (by omega)]; congr 1; omega
  have a1 : ∑ k ∈ range (36 + K), ({|splice K t g x (k + 1) - splice K t g x k|} : Multiset ℤ) =
      ∑ k ∈ range (t + 9), ({|g (k + 1) - g k|} : Multiset ℤ) +
        ∑ j ∈ range K, ({|x (j + 1) - x j|} : Multiset ℤ) +
        ∑ j ∈ range (27 - t), ({|g (t + 15 + j + 1) - g (t + 15 + j)|} : Multiset ℤ) := by
    rw [show 36 + K = t + 9 + K + (27 - t) by omega, sum_range_add, sum_range_add]
    congr 1
    · congr 1
      · exact sum_congr rfl fun k hk => by
          have := mem_range.1 hk
          rw [s1 _ (by omega), s1 _ (by omega)]
      · exact sum_congr rfl fun j hj => by
          have := mem_range.1 hj
          rw [add_assoc, s2 _ (by omega), s2 _ (by omega)]
    · exact sum_congr rfl fun j _ => by rw [add_assoc (t + 9 + K) j 1, s3, s3]; rfl
  have a2 : ∑ k ∈ range (37 + K), ({splice K t g x k} : Multiset ℤ) =
      ∑ k ∈ range (t + 10), ({g k} : Multiset ℤ) +
        ∑ j ∈ range (K - 1), ({x (j + 1)} : Multiset ℤ) +
        ∑ j ∈ range (28 - t), ({g (t + 15 + j)} : Multiset ℤ) := by
    rw [show 37 + K = t + 10 + (K - 1) + (28 - t) by omega, sum_range_add, sum_range_add]
    congr 1
    · congr 1
      · exact sum_congr rfl fun k hk => by
          have := mem_range.1 hk
          rw [s1 _ (by omega)]
      · exact sum_congr rfl fun j hj => by
          have := mem_range.1 hj
          rw [show t + 10 + j = t + 9 + (j + 1) by omega, s2 _ (by omega)]
    · exact sum_congr rfl fun j _ => by
        rw [show t + 10 + (K - 1) + j = t + 9 + K + j by omega, s3]
  have a3 : ∑ k ∈ range 42, ({|g (k + 1) - g k|} : Multiset ℤ) =
      ∑ k ∈ range (t + 9), ({|g (k + 1) - g k|} : Multiset ℤ) +
        ∑ j ∈ range 6, ({|g (t + 9 + j + 1) - g (t + 9 + j)|} : Multiset ℤ) +
        ∑ j ∈ range (27 - t), ({|g (t + 15 + j + 1) - g (t + 15 + j)|} : Multiset ℤ) := by
    rw [show 42 = t + 9 + 6 + (27 - t) by omega, sum_range_add, sum_range_add]
  have a4 : ∑ k ∈ range 43, ({g k} : Multiset ℤ) =
      ∑ k ∈ range (t + 10), ({g k} : Multiset ℤ) +
        ∑ j ∈ range 5, ({g (t + 10 + j)} : Multiset ℤ) +
        ∑ j ∈ range (28 - t), ({g (t + 15 + j)} : Multiset ℤ) := by
    rw [show 43 = t + 10 + 5 + (28 - t) by omega, sum_range_add, sum_range_add]
  rw [a1, a2, a3, a4, hhole, ← hxK]
  have := hbal
  generalize ∑ j ∈ range K, ({|x (j + 1) - x j|} : Multiset ℤ) = X₁ at *
  generalize ∑ j ∈ range (K - 1), ({x (j + 1)} : Multiset ℤ) = X₂ at *
  calc _ = (X₁ + P) + (∑ k ∈ range (t + 9), ({|g (k + 1) - g k|} : Multiset ℤ) +
        ∑ j ∈ range (27 - t), ({|g (t + 15 + j + 1) - g (t + 15 + j)|} : Multiset ℤ) +
        (∑ k ∈ range (t + 10), ({g k} : Multiset ℤ) + ∑ j ∈ range 5, ({g (t + 10 + j)} : Multiset ℤ) +
          ∑ j ∈ range (28 - t), ({g (t + 15 + j)} : Multiset ℤ))) := by abel
    _ = _ := by rw [this]; abel

variable {V : Type*} [DecidableEq V]

theorem val_map_eq_sum (S : Finset V) (φ : V → ℤ) : S.val.map φ = ∑ v ∈ S, {φ v} := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [insert_val_of_not_mem ha, Multiset.map_cons, sum_insert ha, ih,
      Multiset.singleton_add]

set_option maxHeartbeats 1000000 in
/-- **Expansion.** -/
theorem ConsOn.expand {C C' : Finset V} {z : V} {p p' : V → V} {f' : V → ℤ} {r K : ℕ} (hK : 6 ≤ K)
    (y : ℕ → ℕ → V) (hyC : ∀ i < r, ∀ k < 37 + K, y i k ∈ C ∧ y i k ≠ z)
    (hyinj : ∀ i < r, ∀ k < 37 + K, ∀ i' < r, ∀ k' < 37 + K, y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 37 + K → p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 37 + K → ∀ v ∈ C, v ≠ z → p v = y i k → v = y i (k + 1))
    (hin : ∀ v ∈ C, v ≠ z → p v ∈ C)
    (hC' : ∀ v, v ∈ C' ↔ v ∈ C ∧ ∀ i < r, ∀ k, 43 ≤ k → k < 37 + K → v ≠ y i k)
    (hp1 : ∀ v ∈ C', v ≠ z → ∀ i < r, p v = y i (36 + K) → p' v = y i 42)
    (hp2 : ∀ v ∈ C', v ≠ z → (∀ i < r, p v ≠ y i (36 + K)) → p' v = p v)
    (h : ConsOn C' z p' f') (t : ℕ → ℕ) (ht : ∀ i < r, t i ≤ 23)
    (hhole : ∀ i < r, ∑ j ∈ range 6,
        ({|f' (y i (t i + 9 + j + 1)) - f' (y i (t i + 9 + j))|} : Multiset ℤ) =
      ∑ j ∈ range 5, ({f' (y i (t i + 10 + j))} : Multiset ℤ) + {f' (y i (t i + 15))})
    (x : ℕ → ℕ → ℤ) (hx0 : ∀ i < r, x i 0 = f' (y i (t i + 9)))
    (hxK : ∀ i < r, x i K = f' (y i (t i + 15)))
    (hxpos : ∀ i < r, ∀ j, 0 < j → j < K → 0 < x i j)
    (hxinj : ∀ i < r, ∀ j, 0 < j → j < K → ∀ i' < r, ∀ j', 0 < j' → j' < K → x i j = x i' j' →
      i = i' ∧ j = j')
    (hxold : ∀ i < r, ∀ j, 0 < j → j < K → ∀ v ∈ C', f' v ≠ x i j)
    (P N : ℕ → Multiset ℤ)
    (hbal : ∀ i < r, ∑ j ∈ range K, ({|x i (j + 1) - x i j|} : Multiset ℤ) + P i =
      ∑ j ∈ range (K - 1), ({x i (j + 1)} : Multiset ℤ) + {x i K} + N i)
    (hPN : ∑ i ∈ range r, P i = ∑ i ∈ range r, N i) :
    ∃ f : V → ℤ, ConsOn C z p f ∧
      ∀ v ∈ C, (∃ u ∈ C', f v = f' u) ∨ ∃ i < r, ∃ j, 0 < j ∧ j < K ∧ f v = x i j := by
  classical
  let q : V → Prop := fun v => ∃ i k, i < r ∧ k < 37 + K ∧ y i k = v
  let lab : ℕ → ℕ → ℤ := fun i => splice K (t i) (fun k => f' (y i k)) (x i)
  let f : V → ℤ := fun v => if hv : q v then lab hv.choose hv.choose_spec.choose else f' v
  have fy : ∀ i < r, ∀ k < 37 + K, f (y i k) = lab i k := fun i hi k hk => by
    have hv : q (y i k) := ⟨i, k, hi, hk, rfl⟩
    have h1 := hv.choose_spec.choose_spec
    have h2 := hyinj _ h1.1 _ h1.2.1 i hi k hk h1.2.2
    show (if hv : q (y i k) then lab hv.choose hv.choose_spec.choose else f' (y i k)) = _
    rw [dif_pos hv]; exact congrArg₂ lab h2.1 h2.2
  have fn : ∀ v, ¬ q v → f v = f' v := fun v hv => dif_neg hv
  have hzq : ¬ q z := fun ⟨i, k, hi, hk, e⟩ => (hyC i hi k hk).2 e
  have hyC' : ∀ i < r, ∀ k < 43, y i k ∈ C' := fun i hi k hk =>
    (hC' _).2 ⟨(hyC i hi k (by omega)).1, fun i' hi' k' h1 h2 e => by
      have := (hyinj i hi k (by omega) i' hi' k' h2 e).2; omega⟩
  have hnq : ∀ v ∈ C, ¬ q v → v ∈ C' := fun v hv hq =>
    (hC' v).2 ⟨hv, fun i hi k _ hk e => hq ⟨i, k, hi, hk, e.symm⟩⟩
  -- where labels come from
  let Rel : V → V → Prop := fun u v =>
    (v = u ∧ ∀ i < r, ∀ k, t i + 15 ≤ k → k < 43 → u ≠ y i k) ∨
      ∃ i < r, ∃ k, t i + 15 ≤ k ∧ k < 43 ∧ u = y i k ∧ v = y i (k + (K - 6))
  have relu : ∀ u v v', Rel u v → Rel u v' → v = v' := by
    rintro u v v' (⟨e, h1⟩ | ⟨i, hi, k, h1, h2, e, e'⟩) (⟨e₁, h1'⟩ | ⟨i', hi', k', h1', h2', e₁, e₁'⟩)
    · rw [e, e₁]
    · exact absurd e₁ (h1 i' hi' k' h1' h2')
    · exact absurd e (h1' i hi k h1 h2)
    · obtain ⟨rfl, rfl⟩ := hyinj i hi k (by omega) i' hi' k' (by omega) (e.symm.trans e₁)
      rw [e', e₁']
  have src : ∀ v ∈ C, (∃ u ∈ C', Rel u v ∧ f v = f' u) ∨
      ∃ i < r, ∃ j, 0 < j ∧ j < K ∧ v = y i (t i + 9 + j) ∧ f v = x i j := by
    intro v hv
    by_cases hq : q v
    · obtain ⟨i, k, hi, hk, rfl⟩ := hq
      have hti := ht i hi
      rw [fy i hi k hk]
      by_cases h1 : k ≤ t i + 9
      · refine Or.inl ⟨y i k, hyC' i hi k (by omega), Or.inl ⟨rfl, fun i' hi' k' h2 h3 e => ?_⟩, ?_⟩
        · obtain ⟨rfl, rfl⟩ := hyinj i hi k hk i' hi' k' (by omega) e; omega
        · simp [lab, splice, h1]
      by_cases h2 : k < t i + 9 + K
      · refine Or.inr ⟨i, hi, k - (t i + 9), by omega, by omega, ?_, ?_⟩
        · congr 1; omega
        · simp [lab, splice, h1, h2]
      · refine Or.inl ⟨y i (k - (K - 6)), hyC' i hi _ (by omega),
          Or.inr ⟨i, hi, k - (K - 6), by omega, by omega, rfl, ?_⟩, ?_⟩
        · congr 1; omega
        · simp [lab, splice, h1, h2]
    · refine Or.inl ⟨v, hnq v hv hq, Or.inl ⟨rfl, fun i hi k h1 h2 e => ?_⟩, fn v hq⟩
      exact hq ⟨i, k, hi, by omega, e.symm⟩
  -- the parent's label is unchanged off the inside of the sections
  have fpar : ∀ v ∈ C', v ≠ z → (∀ i < r, ∀ k, k + 1 < 37 + K → v ≠ y i (k + 1)) →
      f (p v) = f' (p' v) := by
    intro v hv hvz hne
    have hvC := ((hC' v).1 hv).1
    by_cases hq : q (p v)
    · obtain ⟨i, k, hi, hk, e⟩ := hq
      by_cases hk' : k + 1 < 37 + K
      · exact absurd (hbare i hi k hk' v hvC hvz e.symm) (hne i hi k hk')
      · obtain rfl : k = 36 + K := by omega
        rw [hp1 v hv hvz i hi e.symm, ← e, fy i hi _ hk]
        have hti := ht i hi
        simp only [lab, splice]
        rw [if_neg (by omega), if_neg (by omega)]
        congr 2; omega
    · rw [fn _ hq, hp2 v hv hvz fun i hi e => hq ⟨i, 36 + K, hi, by omega, e.symm⟩]
  have hzC' : z ∈ C' := h.root
  refine ⟨f, ⟨((hC' z).1 hzC').1, by rw [fn z hzq, h.zero], ?_, ?_, ?_⟩, fun v hv => ?_⟩
  · -- positive
    intro v hv hvz
    rcases src v hv with ⟨u, hu, hr, e⟩ | ⟨i, hi, j, h1, h2, -, e⟩
    · rw [e]
      refine h.pos u hu fun huz => hvz ?_
      subst huz
      exact relu u v u hr (Or.inl ⟨rfl, fun i hi k _ hk e => hzq ⟨i, k, hi, by omega, e.symm⟩⟩)
    · rw [e]; exact hxpos i hi j h1 h2
  · -- injective
    intro v hv w hw e
    rcases src v hv with ⟨u, hu, hr, e1⟩ | ⟨i, hi, j, h1, h2, e0, e1⟩ <;>
      rcases src w hw with ⟨u', hu', hr', e1'⟩ | ⟨i', hi', j', h1', h2', e0', e1'⟩
    · obtain rfl := h.inj hu hu' (e1.symm.trans (e.trans e1'))
      exact relu u v w hr hr'
    · exact absurd (e1.symm.trans (e.trans e1')) (hxold i' hi' j' h1' h2' u hu)
    · exact absurd (e1'.symm.trans (e.symm.trans e1)) (hxold i hi j h1 h2 u' hu')
    · obtain ⟨rfl, rfl⟩ := hxinj i hi j h1 h2 i' hi' j' h1' h2' (e1.symm.trans (e.trans e1'))
      rw [e0, e0']
  · -- balance
    have hb := h.bal
    rw [val_map_eq_sum, val_map_eq_sum] at hb ⊢
    let Y : ℕ → Finset V := fun n => (range r ×ˢ range n).image fun q => y q.1 q.2
    have mY : ∀ n v, v ∈ Y n ↔ ∃ i < r, ∃ k < n, y i k = v := fun n v => by
      simp [Y, and_assoc]
    have sumY : ∀ n ≤ 37 + K, ∀ φ : V → Multiset ℤ,
        ∑ v ∈ Y n, φ v = ∑ i ∈ range r, ∑ k ∈ range n, φ (y i k) := fun n hn φ => by
      rw [sum_image, sum_product]
      rintro ⟨i, k⟩ h1 ⟨i', k'⟩ h2 e
      have a1 := mem_product.1 h1
      have a2 := mem_product.1 h2
      simp only [mem_range] at a1 a2
      obtain ⟨e1, e2⟩ := hyinj i a1.1 k (by omega) i' a2.1 k' (by omega) e
      exact Prod.ext e1 e2
    have sub1 : Y (37 + K) ⊆ C.erase z := fun v hv => by
      obtain ⟨i, hi, k, hk, rfl⟩ := (mY _ _).1 hv
      exact mem_erase.2 ⟨(hyC i hi k hk).2, (hyC i hi k hk).1⟩
    have sub2 : Y 43 ⊆ C'.erase z := fun v hv => by
      obtain ⟨i, hi, k, hk, rfl⟩ := (mY _ _).1 hv
      exact mem_erase.2 ⟨(hyC i hi k (by omega)).2, hyC' i hi k hk⟩
    have hE : C'.erase z \ Y 43 = C.erase z \ Y (37 + K) := by
      ext v
      simp only [mem_sdiff, mem_erase, mY, hC']
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        rintro ⟨i, hi, k, hk, e⟩
        by_cases hk' : k < 43
        · exact h4 ⟨i, hi, k, hk', e⟩
        · exact h3 i hi k (by omega) hk e.symm
      · rintro ⟨⟨h1, h2⟩, h4⟩
        exact ⟨⟨h1, h2, fun i hi k _ hk e => h4 ⟨i, hi, k, hk, e.symm⟩⟩,
          fun ⟨i, hi, k, hk, e⟩ => h4 ⟨i, hi, k, by omega, e⟩⟩
    rw [← sum_sdiff sub2, ← sum_sdiff sub2, hE, sumY 43 (by omega), sumY 43 (by omega)] at hb
    rw [← sum_sdiff sub1, ← sum_sdiff sub1, sumY _ le_rfl, sumY _ le_rfl]
    have e1 : ∑ v ∈ C.erase z \ Y (37 + K), ({|f v - f (p v)|} : Multiset ℤ) =
        ∑ v ∈ C.erase z \ Y (37 + K), {|f' v - f' (p' v)|} := by
      refine sum_congr rfl fun v hv => ?_
      rw [← hE] at hv
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
      rw [hE] at hv
      have h3 := (mem_sdiff.1 hv).2
      obtain ⟨hvz, hvC'⟩ := mem_erase.1 h1
      rw [fn v fun ⟨i, k, hi, hk, e⟩ => h3 ((mY _ _).2 ⟨i, hi, k, hk, e⟩),
        fpar v hvC' hvz fun i hi k hk e => h3 ((mY _ _).2 ⟨i, hi, k + 1, hk, e.symm⟩)]
    have e2 : ∑ v ∈ C.erase z \ Y (37 + K), ({f v} : Multiset ℤ) =
        ∑ v ∈ C.erase z \ Y (37 + K), {f' v} := by
      refine sum_congr rfl fun v hv => ?_
      have h3 := (mem_sdiff.1 hv).2
      rw [fn v fun ⟨i, k, hi, hk, e⟩ => h3 ((mY _ _).2 ⟨i, hi, k, hk, e⟩)]
    let hd : ℕ → Multiset ℤ := fun i => {|f' (y i 0) - f' (p' (y i 0))|}
    have l1 : ∀ i ∈ range r, ∑ k ∈ range (37 + K), ({|f (y i k) - f (p (y i k))|} : Multiset ℤ) =
        ∑ k ∈ range (36 + K), {|lab i (k + 1) - lab i k|} + hd i := by
      intro i hi
      have hi := mem_range.1 hi
      rw [show 37 + K = 36 + K + 1 by omega, sum_range_succ']
      congr 1
      · refine sum_congr rfl fun k hk => ?_
        have hk := mem_range.1 hk
        rw [hch i hi k (by omega), fy i hi _ (by omega), fy i hi _ (by omega)]
      · rw [fpar _ (hyC' i hi 0 (by omega)) (hyC i hi 0 (by omega)).2 fun i' hi' k hk e => by
          have := (hyinj i hi 0 (by omega) i' hi' _ hk e).2; omega, fy i hi 0 (by omega)]
        simp [hd, lab, splice]
    have l2 : ∀ i ∈ range r, ∑ k ∈ range 43, ({|f' (y i k) - f' (p' (y i k))|} : Multiset ℤ) =
        ∑ k ∈ range 42, {|f' (y i (k + 1)) - f' (y i k)|} + hd i := by
      intro i hi
      have hi := mem_range.1 hi
      rw [sum_range_succ']
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have hk := mem_range.1 hk
      have hpk := hch i hi k (by omega)
      rw [hp2 _ (hyC' i hi _ (by omega)) (hyC i hi _ (by omega)).2 fun i' hi' e => by
        have := (hyinj i hi k (by omega) i' hi' _ (by omega) (hpk.symm.trans e)).2; omega, hpk]
    have l3 : ∀ i ∈ range r, ∑ k ∈ range (37 + K), ({f (y i k)} : Multiset ℤ) =
        ∑ k ∈ range (37 + K), {lab i k} := fun i hi => sum_congr rfl fun k hk => by
      rw [fy i (mem_range.1 hi) k (mem_range.1 hk)]
    have l4 : ∑ i ∈ range r, (∑ k ∈ range (36 + K), ({|lab i (k + 1) - lab i k|} : Multiset ℤ) +
          ∑ k ∈ range 43, {f' (y i k)} + P i) =
        ∑ i ∈ range r, (∑ k ∈ range (37 + K), ({lab i k} : Multiset ℤ) +
          ∑ k ∈ range 42, {|f' (y i (k + 1)) - f' (y i k)|} + N i) :=
      sum_congr rfl fun i hi => by
        have hi := mem_range.1 hi
        exact splice_bal hK (ht i hi) (g := fun k => f' (y i k)) (hx0 i hi) (hxK i hi) (hhole i hi)
          (hbal i hi)
    rw [e1, e2, sum_congr rfl l1, sum_congr rfl l3]
    rw [sum_congr rfl l2] at hb
    simp only [sum_add_distrib] at hb l4 ⊢
    rw [hPN] at l4
    generalize ∑ v ∈ C.erase z \ Y (37 + K), ({|f' v - f' (p' v)|} : Multiset ℤ) = E₁ at hb ⊢
    generalize ∑ v ∈ C.erase z \ Y (37 + K), ({f' v} : Multiset ℤ) = E₂ at hb ⊢
    generalize ∑ i ∈ range r, ∑ k ∈ range (36 + K), ({|lab i (k + 1) - lab i k|} : Multiset ℤ) = X₁ at l4 ⊢
    generalize ∑ i ∈ range r, ∑ k ∈ range (37 + K), ({lab i k} : Multiset ℤ) = X₂ at l4 ⊢
    generalize ∑ i ∈ range r, ∑ k ∈ range 42, ({|f' (y i (k + 1)) - f' (y i k)|} : Multiset ℤ) = X₃ at hb l4
    generalize ∑ i ∈ range r, ∑ k ∈ range 43, ({f' (y i k)} : Multiset ℤ) = X₄ at hb l4
    generalize ∑ i ∈ range r, hd i = X₅ at hb ⊢
    have l5 := add_right_cancel l4
    refine add_right_cancel (b := X₄ + X₃) ?_
    calc E₁ + (X₁ + X₅) + (X₄ + X₃) = (E₁ + (X₃ + X₅)) + (X₁ + X₄) := by abel
      _ = E₂ + X₂ + (X₄ + X₃) := by rw [hb, l5]; abel
  · rcases src v hv with ⟨u, hu, -, e⟩ | ⟨i, hi, j, h1, h2, -, e⟩
    · exact Or.inl ⟨u, hu, e⟩
    · exact Or.inr ⟨i, hi, j, h1, h2, e⟩

end LargeTrees.ManyLeaves
