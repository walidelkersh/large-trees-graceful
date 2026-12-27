import LargeTrees.ManyLeaves.SiteVectors
import LargeTrees.ManyLeaves.SortSites

/-!
# Class 2, large sites: from the large sites to batches

**`exists_layout`**: a set `X` of sites with piles `D ≤ B` is divided into normal sites, special sites and `a` converters. The special sites come
from one colour class, sorted by pile and cut into batches; in each batch the low sites have the smallest piles.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

/-- Place of a kind in its batch: high refill sites, high surplus sites, normal site, low sites. -/
def plc {q : ℕ} (idx : ZMod q → ℕ) (m : ℕ) : Fin 3 ⊕ ZMod q × Fin 7 → ℕ :=
  Sum.elim (![6 * m + 3, 6 * m, 6 * m + 1] : Fin 3 → ℕ) fun y => if y.2 = 0 then 6 * m + 4 + idx y.1 else 6 * idx y.1 + (y.2.val - 1)

theorem plc_inj {q m : ℕ} {D2 : Finset (ZMod q)} {idx : ZMod q → ℕ} (i1 : ∀ c ∈ D2, idx c < m) (i2 : ∀ c ∈ D2, ∀ c' ∈ D2, idx c = idx c' → c = c')
    {x x' : Fin 3 ⊕ ZMod q × Fin 7} (hx : ∀ y, x = .inr y → y.1 ∈ D2) (hx' : ∀ y, x' = .inr y → y.1 ∈ D2) (e : plc idx m x = plc idx m x') : x = x' := by
  rcases x with j | ⟨c, j⟩ <;> rcases x' with j' | ⟨c', j'⟩
  · have key : j = j' := by fin_cases j <;> fin_cases j' <;> simp [plc] at e ⊢
    rw [key]
  · have h1 := i1 _ (hx' _ rfl)
    have h2 := j'.isLt
    simp only [plc, Sum.elim_inl, Sum.elim_inr] at e h1
    exfalso
    split_ifs at e with h <;> fin_cases j <;> simp at e <;> omega
  · have h1 := i1 _ (hx _ rfl)
    have h2 := j.isLt
    simp only [plc, Sum.elim_inl, Sum.elim_inr] at e h1
    exfalso
    split_ifs at e with h <;> fin_cases j' <;> simp at e <;> omega
  · have h1 := i1 _ (hx _ rfl); have h1' := i1 _ (hx' _ rfl)
    have h2 := j.isLt; have h2' := j'.isLt
    simp only [plc, Sum.elim_inr] at e h1 h1'
    have h3 : idx c = idx c' ∧ j = j' := by
      split_ifs at e with h h' h'
      · exact ⟨by omega, by rw [h, h']⟩
      · exfalso; omega
      · exfalso; omega
      · have h4 : j.val ≠ 0 := fun h0 => h (Fin.ext h0)
        have h5 : j'.val ≠ 0 := fun h0 => h' (Fin.ext h0)
        exact ⟨by omega, Fin.ext (by omega)⟩
    rw [i2 c (hx _ rfl) c' (hx' _ rfl) h3.1, h3.2]

theorem plc_lt {q m : ℕ} {idx : ZMod q → ℕ} {x : Fin 3 ⊕ ZMod q × Fin 7} (hx : ∀ y, x = .inr y → idx y.1 < m) :
    plc idx m x < 7 * m + 4 ∧ plc idx m x ≠ 6 * m + 2 := by
  rcases x with j | ⟨c, j⟩
  · fin_cases j <;> simp [plc] <;> omega
  · have h1 := hx _ rfl
    have h2 := j.isLt
    simp only [plc, Sum.elim_inr] at h1 ⊢
    split_ifs <;> constructor <;> omega

theorem batch_index {d k k' r r' : ℕ} (hr : r < d) (hr' : r' < d) (e : k * d + r = k' * d + r') : k = k' ∧ r = r' := by
  have hd : 0 < d := by omega
  have h1 : (k * d + r) / d = k := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr, zero_add]
  have h2 : (k' * d + r') / d = k' := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hr', zero_add]
  have h3 : k = k' := by rw [← h1, e, h2]
  subst h3; exact ⟨rfl, by omega⟩

/-- Site of the same group with place `i`. -/
def grp {q : ℕ} (i : Fin 3) : Fin 3 ⊕ ZMod q × Fin 7 → Fin 3 ⊕ ZMod q × Fin 7 :=
  Sum.elim (fun _ => .inl i) fun y => .inr (y.1, Fin.castLE (by norm_num) i)

set_option maxHeartbeats 2000000 in
theorem exists_layout {p : Fin n → Fin n} {X : Finset (Fin n)} (hp : ∀ m ∈ X, p m ≠ m) (D : Fin n → ℕ) {B : ℕ} (hB : ∀ m ∈ X, D m ≤ B)
    {q : ℕ} (D2 : Finset (ZMod q)) {a : ℕ} (ha : 2 ≤ a) (hbig : 3 * ((2 * a + (7 * D2.card + 4)) * B) < ∑ m ∈ X, D m) :
    ∃ (N Sp K Lw : Finset (Fin n)) (o₁ o₂ : Fin n → Fin n) (aT : Fin n) (K₀ : ℕ) (ref : ZMod q → ℕ → Fin 7 → Fin n) (nor : ℕ → Fin n)
      (sur : ℕ → Fin 3 → Fin n) (kd : Fin n → ℕ × (Fin 3 ⊕ ZMod q × Fin 7)) (conv : ℕ → Fin n) (μ : ℕ → ℕ),
      N ∪ Sp ∪ K = X ∧ (∀ Tg : Finset (Fin n), (∀ m ∈ Tg, ∀ m' ∈ Tg, m = m') → Disjoint X Tg →
        Layout N Sp K Tg p o₁ o₂ (conv 0) aT K₀ D2 ref nor sur kd) ∧
      (∀ i < a, conv i ∈ K) ∧ (∀ i < a, ∀ j < a, conv i = conv j → i = j) ∧ (∀ m ∈ K, ∃ i < a, conv i = m) ∧ 0 < K₀ ∧ (∀ k < K₀, ∃ m ∈ X, μ k = D m) ∧
      (∀ k < K₀, μ k ≤ D (nor k)) ∧ (∀ m ∈ Sp, (kd m).1 < K₀ ∧ μ (kd m).1 ≤ D m) ∧
      ∑ m ∈ X, D m ≤ 3 * ((2 * a + (7 * D2.card + 4)) * B + (7 * D2.card + 4) * ∑ k ∈ range K₀, μ k) ∧
      Lw ⊆ X ∧ (∀ m ∈ X, m ∉ Lw → m ∈ N ∨ (m ∈ Sp ∧ (kd m).2 ≠ .inl 0 ∧ ∀ c, (kd m).2 ≠ .inr (c, 0))) ∧
      3 * ∑ m ∈ Lw, D m ≤ 3 * (a * B) + ∑ m ∈ X, D m := by
  classical
  obtain ⟨x₁, hx₁⟩ : X.Nonempty := nonempty_iff_ne_empty.2 fun h => by rw [h] at hbig; simp at hbig
  haveI : Inhabited (Fin n) := ⟨x₁⟩
  obtain ⟨m, hm⟩ : ∃ m, m = D2.card := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 7 * m + 4 := ⟨_, rfl⟩
  rw [← hm, ← hd] at hbig ⊢
  -- one colour class
  obtain ⟨c, hc⟩ := exists_colour p X
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 3, ∑ x ∈ X, D x ≤ 3 * ∑ x ∈ X.filter (fun x => c x = i), D x := by
    have h1 := sum_fiberwise X c D
    rw [Fin.sum_univ_three] at h1
    by_contra h2
    push_neg at h2
    have := h2 0; have := h2 1; have := h2 2
    omega
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = X.filter fun x => c x = i₀ := ⟨_, rfl⟩
  rw [← hX₁] at hi₀
  have mX₁ : ∀ x, x ∈ X₁ ↔ x ∈ X ∧ c x = i₀ := fun x => by rw [hX₁, mem_filter]
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_sorted D X₁
  have eX : ∀ i < X₁.card, e i ∈ X := fun i hi => ((mX₁ _).1 (e1 i hi)).1
  have par : ∀ i < X₁.card, ∀ j < X₁.card, p (e i) ≠ e j := fun i hi j hj h => by
    refine hc _ (eX i hi) (h ▸ eX j hj) (hp _ (eX i hi)) ?_
    rw [h, ((mX₁ _).1 (e1 i hi)).2, ((mX₁ _).1 (e1 j hj)).2]
  have sX₁ : ∑ x ∈ X₁, D x = ∑ i ∈ range X₁.card, D (e i) := by
    rw [← sum_image (f := D) (g := e) fun i hi j hj h => e2 i (mem_range.1 hi) j (mem_range.1 hj) h]
    refine sum_congr (Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩) fun _ _ => rfl
    · obtain ⟨i, hi, h⟩ := e4 x hx; exact mem_image.2 ⟨i, mem_range.2 hi, h⟩
    · obtain ⟨i, hi, h⟩ := mem_image.1 hx; exact h ▸ e1 i (mem_range.1 hi)
  have d0 : 0 < d := by omega
  have bs := batch_sum (f := fun i => D (e i)) (c := X₁.card) (a := 2 * a) (B := B) d0 (fun i j => e3 i j) fun i hi => hB _ (eX i hi)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = (X₁.card - 2 * a) / d := ⟨_, rfl⟩
  rw [← hK₀, ← sX₁] at bs
  have K0 : 0 < K₀ := Nat.pos_of_ne_zero fun h => by
    rw [h, range_zero, sum_empty, mul_zero, add_zero] at bs; omega
  have cX : ∀ k < K₀, ∀ r < d, 2 * a + k * d + r < X₁.card := fun k hk r hr => by
    have h1 := Nat.div_mul_le_self (X₁.card - 2 * a) d
    rw [← hK₀] at h1
    have h2 := Nat.mul_le_mul_right d (show k + 1 ≤ K₀ from hk)
    rw [add_mul, one_mul] at h2
    omega
  have cX2 : 2 * a < X₁.card := by have := cX 0 K0 0 d0; omega
  -- the places
  obtain ⟨idx, i1, i2⟩ : ∃ idx : ZMod q → ℕ, (∀ c ∈ D2, idx c < m) ∧ ∀ c ∈ D2, ∀ c' ∈ D2, idx c = idx c' → c = c' := by
    refine ⟨fun c => if h : c ∈ D2 then (D2.equivFin ⟨c, h⟩).val else 0, fun c hc => ?_, fun c hc c' hc' h => ?_⟩
    · simp only; rw [dif_pos hc, hm]; exact Fin.isLt _
    · simp only at h; rw [dif_pos hc, dif_pos hc'] at h
      exact congrArg Subtype.val (D2.equivFin.injective (Fin.ext h))
  obtain ⟨site, hsite⟩ : ∃ site : ℕ → Fin 3 ⊕ ZMod q × Fin 7 → Fin n, ∀ k x, site k x = e (2 * a + k * d + plc idx m x) := ⟨_, fun _ _ => rfl⟩
  have pl : ∀ {x : Fin 3 ⊕ ZMod q × Fin 7}, (∀ y, x = .inr y → y.1 ∈ D2) → plc idx m x < d ∧ plc idx m x ≠ 6 * m + 2 := fun hx => by
    rw [hd]; exact plc_lt fun y hy => i1 _ (hx y hy)
  have sinj : ∀ k < K₀, ∀ k' < K₀, ∀ {x x' : Fin 3 ⊕ ZMod q × Fin 7}, (∀ y, x = .inr y → y.1 ∈ D2) → (∀ y, x' = .inr y → y.1 ∈ D2) →
      site k x = site k' x' → k = k' ∧ x = x' := fun k hk k' hk' x x' hx hx' h => by
    rw [hsite, hsite] at h
    have h1 := e2 _ (cX k hk _ (pl hx).1) _ (cX k' hk' _ (pl hx').1) h
    obtain ⟨h2, h3⟩ := batch_index (pl hx).1 (pl hx').1 (by omega : k * d + _ = k' * d + _)
    exact ⟨h2, plc_inj i1 i2 hx hx' h3⟩
  obtain ⟨kd, hkd⟩ : ∃ kd : Fin n → ℕ × (Fin 3 ⊕ ZMod q × Fin 7), ∀ k < K₀, ∀ x, (∀ y, x = .inr y → y.1 ∈ D2) → kd (site k x) = (k, x) := by
    refine ⟨fun z => if h : ∃ w : ℕ × (Fin 3 ⊕ ZMod q × Fin 7), w.1 < K₀ ∧ (∀ y, w.2 = .inr y → y.1 ∈ D2) ∧ z = site w.1 w.2 then h.choose else (0, .inl 0),
      fun k hk x hx => ?_⟩
    have h : ∃ w : ℕ × (Fin 3 ⊕ ZMod q × Fin 7), w.1 < K₀ ∧ (∀ y, w.2 = .inr y → y.1 ∈ D2) ∧ site k x = site w.1 w.2 := ⟨(k, x), hk, hx, rfl⟩
    simp only
    rw [dif_pos h]
    obtain ⟨h1, h2, h3⟩ := h.choose_spec
    obtain ⟨h4, h5⟩ := sinj k hk _ h1 hx h2 h3
    exact Prod.ext h4.symm h5.symm
  obtain ⟨Sp, mSp⟩ : ∃ Sp : Finset (Fin n), ∀ z, z ∈ Sp ↔ z ∈ X ∧ ∃ k < K₀, ∃ x, (∀ y, x = .inr y → y.1 ∈ D2) ∧ z = site k x :=
    ⟨X.filter fun z => ∃ k < K₀, ∃ x, (∀ y, x = .inr y → y.1 ∈ D2) ∧ z = site k x, fun z => mem_filter⟩
  obtain ⟨K, mK⟩ : ∃ K : Finset (Fin n), ∀ z, z ∈ K ↔ z ∈ X ∧ ∃ i < a, e i = z := ⟨X.filter fun z => ∃ i < a, e i = z, fun z => mem_filter⟩
  obtain ⟨N, mN⟩ : ∃ N : Finset (Fin n), ∀ z, z ∈ N ↔ z ∈ X ∧ z ∉ Sp ∧ z ∉ K := ⟨X.filter fun z => z ∉ Sp ∧ z ∉ K, fun z => mem_filter⟩
  have sS : ∀ k < K₀, ∀ x, (∀ y, x = .inr y → y.1 ∈ D2) → site k x ∈ Sp := fun k hk x hx =>
    (mSp _).2 ⟨by rw [hsite]; exact eX _ (cX k hk _ (pl hx).1), k, hk, x, hx, rfl⟩
  have Se : ∀ z ∈ Sp, ∃ i < X₁.card, 2 * a ≤ i ∧ e i = z := fun z hz => by
    obtain ⟨-, k, hk, x, hx, h⟩ := (mSp z).1 hz
    exact ⟨_, cX k hk _ (pl hx).1, by omega, by rw [h, hsite]⟩
  have Ke : ∀ i < a, e i ∈ K := fun i hi => (mK _).2 ⟨eX i (by omega), i, hi, rfl⟩
  have dSK : ∀ z ∈ Sp, z ∉ K := fun z hz h => by
    obtain ⟨i, hi, h1, rfl⟩ := Se z hz
    obtain ⟨-, j, hj, h2⟩ := (mK _).1 h
    have := e2 j (by omega) i hi h2; omega
  have Ne : ∀ i, a ≤ i → i < 2 * a → e i ∈ N := fun i h1 h2 => (mN _).2 ⟨eX i (by omega), fun h => by
      obtain ⟨j, hj, h3, h4⟩ := Se _ h
      have := e2 j hj i (by omega) h4; omega, fun h => by
      obtain ⟨-, j, hj, h4⟩ := (mK _).1 h
      have := e2 j (by omega) i (by omega) h4; omega⟩
  have nor_mem : ∀ k < K₀, e (2 * a + k * d + (6 * m + 2)) ∈ N := fun k hk => by
    have h1 := cX k hk (6 * m + 2) (by omega)
    refine (mN _).2 ⟨eX _ h1, fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, k', hk', x, hx, h2⟩ := (mSp _).1 h
      rw [hsite] at h2
      have h3 := e2 _ h1 _ (cX k' hk' _ (pl hx).1) h2
      exact (pl hx).2 (batch_index (by omega) (pl hx).1 (by omega : k * d + _ = k' * d + _)).2.symm
    · obtain ⟨-, j, hj, h2⟩ := (mK _).1 h
      have := e2 j (by omega) _ h1 h2; omega
  have hX : N ∪ Sp ∪ K = X := by
    ext z
    rw [mem_union, mem_union]
    constructor
    · rintro ((h | h) | h)
      exacts [((mN z).1 h).1, ((mSp z).1 h).1, ((mK z).1 h).1]
    · intro h
      by_cases h1 : z ∈ Sp
      · exact Or.inl (Or.inr h1)
      by_cases h2 : z ∈ K
      · exact Or.inr h2
      · exact Or.inl (Or.inl ((mN z).2 ⟨h, h1, h2⟩))
  -- offset sites
  obtain ⟨off, hoff⟩ : ∃ off : Fin n → Fin n, ∀ i < a, off (e i) = e (a + i) := by
    refine ⟨fun z => if h : ∃ i < a, e i = z then e (a + h.choose) else default, fun i hi => ?_⟩
    have h : ∃ j < a, e j = e i := ⟨i, hi, rfl⟩
    simp only
    rw [dif_pos h, e2 _ (by have := h.choose_spec.1; omega) i (by omega) h.choose_spec.2]
  obtain ⟨o₁, ho₁⟩ : ∃ o₁ : Fin n → Fin n, ∀ z, o₁ z = if z ∈ N ∪ Sp then z else if z ∈ K then off z else e a := ⟨_, fun _ => rfl⟩
  obtain ⟨o₂, ho₂⟩ : ∃ o₂ : Fin n → Fin n, ∀ z, o₂ z = if z ∈ N ∪ Sp then z else if z ∈ K then off z else e (a + 1) := ⟨_, fun _ => rfl⟩
  have nK : ∀ z ∈ K, z ∉ N ∪ Sp := fun z hz h => (mem_union.1 h).elim (fun h => ((mN z).1 h).2.2 hz) fun h => dSK z h hz
  have vl : ∀ j : Fin 3, ∀ y : ZMod q × Fin 7, (Sum.inl j : Fin 3 ⊕ ZMod q × Fin 7) = .inr y → y.1 ∈ D2 := fun j y h => by simp at h
  have vr : ∀ c ∈ D2, ∀ j : Fin 7, ∀ y : ZMod q × Fin 7, (Sum.inr (c, j) : Fin 3 ⊕ ZMod q × Fin 7) = .inr y → y.1 ∈ D2 := fun c hc j y h => by
    rw [← Sum.inr.inj h]; exact hc
  obtain ⟨L₀, mL₀⟩ : ∃ L₀ : Finset (Fin n), ∀ z, z ∈ L₀ ↔ z ∈ Sp ∧ ((kd z).2 = .inl 0 ∨ ∃ c, (kd z).2 = .inr (c, 0)) :=
    ⟨Sp.filter fun z => (kd z).2 = .inl 0 ∨ ∃ c, (kd z).2 = .inr (c, 0), fun z => mem_filter⟩
  refine ⟨N, Sp, K, K ∪ L₀, o₁, o₂, e a, K₀, fun c k j => site k (.inr (c, j)), fun k => e (2 * a + k * d + (6 * m + 2)), fun k j => site k (.inl j), kd, e,
    fun k => D (e (2 * a + k * d + (d - 1))), hX, fun Tg T1 dT => ?_, Ke, fun i hi j hj => e2 i (by omega) j (by omega), fun z hz => ((mK z).1 hz).2, K0,
    fun k hk => ⟨_, eX _ (cX k hk _ (by omega)), rfl⟩,
    fun k hk => e3 _ _ (by omega) (cX k hk _ (by omega)), fun z hz => ?_, hi₀.trans (Nat.mul_le_mul_left 3 bs), fun z hz => ?_, fun z hz h => ?_, ?_⟩
  · have nT : ∀ z ∈ Tg, z ∉ X := fun z hz h => disjoint_left.1 dT h hz
    have sub : ∀ z, z ∈ N ∨ z ∈ Sp ∨ z ∈ K → z ∈ X := fun z h => by rw [← hX]; simp only [mem_union]; tauto
    exact
    { dNS := disjoint_left.2 fun z h => ((mN z).1 h).2.1
      dNK := disjoint_left.2 fun z h => ((mN z).1 h).2.2
      dNT := disjoint_left.2 fun z h h' => nT z h' (sub z (Or.inl h))
      dSK := disjoint_left.2 dSK
      dST := disjoint_left.2 fun z h h' => nT z h' (sub z (Or.inr (Or.inl h)))
      dKT := disjoint_left.2 fun z h h' => nT z h' (sub z (Or.inr (Or.inr h)))
      x0 := Ke 0 (by omega), T1 := T1
      pS := fun z hz h => by
        obtain ⟨i, hi, -, rfl⟩ := Se z hz
        obtain ⟨j, hj, -, h2⟩ := Se _ h
        exact par i hi j hj h2.symm
      pK := fun z hz h => by
        obtain ⟨-, i, hi, rfl⟩ := (mK z).1 hz
        obtain ⟨-, j, hj, h2⟩ := (mK _).1 h
        exact par i (by omega) j (by omega) h2.symm
      oN := fun z hz => ⟨by rw [ho₁, if_pos hz], by rw [ho₂, if_pos hz]⟩
      oK := fun z hz => by
        obtain ⟨-, i, hi, h⟩ := (mK z).1 hz
        rw [ho₁, ho₂, if_neg (nK z hz), if_pos hz, if_neg (nK z hz), if_pos hz, ← h, hoff i hi]
        exact ⟨Ne _ (by omega) (by omega), rfl⟩
      oKi := fun z hz z' hz' h => by
        rw [ho₁, ho₁, if_neg (nK z hz), if_pos hz, if_neg (nK z' hz'), if_pos hz'] at h
        obtain ⟨-, i, hi, rfl⟩ := (mK z).1 hz
        obtain ⟨-, j, hj, rfl⟩ := (mK z').1 hz'
        rw [hoff i hi, hoff j hj] at h
        have := e2 _ (by omega) _ (by omega) h
        rw [show i = j by omega]
      aTN := Ne a le_rfl (by omega)
      oT := fun z hz => by
        have h1 : z ∉ N ∪ Sp := fun h => nT z hz (sub z ((mem_union.1 h).imp id Or.inl))
        have h2 : z ∉ K := fun h => nT z hz (sub z (Or.inr (Or.inr h)))
        rw [ho₁, ho₂, if_neg h1, if_neg h2, if_neg h1, if_neg h2]
        exact ⟨rfl, Ne _ (by omega) (by omega), fun h => by have := e2 _ (by omega) _ (by omega) h; omega⟩
      nr := nor_mem
      ni := fun k hk k' hk' h => by
        have h1 := e2 _ (cX k hk _ (by omega)) _ (cX k' hk' _ (by omega)) h
        exact (batch_index (by omega) (by omega) (by omega : k * d + (6 * m + 2) = k' * d + (6 * m + 2))).1
      sr := fun k hk j => ⟨sS k hk _ (vl j), hkd k hk _ (vl j)⟩
      rr := fun k hk c hc j => ⟨sS k hk _ (vr c hc j), hkd k hk _ (vr c hc j)⟩
      cov := fun z hz => by
        obtain ⟨-, k, hk, x, hx, h⟩ := (mSp z).1 hz
        rcases x with j | ⟨c, j⟩
        · exact ⟨k, hk, Or.inl ⟨j, h⟩⟩
        · exact ⟨k, hk, Or.inr ⟨c, hx _ rfl, j, h⟩⟩ }
  · obtain ⟨-, k, hk, x, hx, rfl⟩ := (mSp z).1 hz
    rw [hkd k hk x hx]
    refine ⟨hk, ?_⟩
    show D (e (2 * a + k * d + (d - 1))) ≤ D (site k x)
    rw [hsite]
    exact e3 _ _ (by have := (pl hx).1; omega) (cX k hk _ (by omega))
  · rcases mem_union.1 hz with h | h
    · exact ((mK z).1 h).1
    · exact ((mSp z).1 ((mL₀ z).1 h).1).1
  · rw [mem_union, not_or, mL₀, not_and, not_or, not_exists] at h
    by_cases h1 : z ∈ Sp
    · exact Or.inr ⟨h1, h.2 h1⟩
    · exact Or.inl ((mN z).2 ⟨hz, h1, h.1⟩)
  · -- low sites
    have cK : ∑ z ∈ K, D z ≤ a * B := by
      have h1 : K ⊆ (range a).image e := fun z hz => by
        obtain ⟨-, i, hi, h⟩ := (mK z).1 hz; exact mem_image.2 ⟨i, mem_range.2 hi, h⟩
      have h2 := (card_le_card h1).trans card_image_le
      rw [card_range] at h2
      refine (sum_le_card_nsmul _ _ B fun z hz => hB z ((mK z).1 hz).1).trans ?_
      rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ h2
    have cL : 3 * ∑ z ∈ L₀, D z ≤ ∑ z ∈ X, D z := by
      have low : ∀ z ∈ L₀, ∃ k < K₀, ∃ x, (∀ y, x = .inr y → y.1 ∈ D2) ∧ z = site k x ∧ (x = .inl 0 ∨ ∃ c, x = .inr (c, 0)) := fun z hz => by
        obtain ⟨h1, h2⟩ := (mL₀ z).1 hz
        obtain ⟨-, k, hk, x, hx, rfl⟩ := (mSp z).1 h1
        rw [hkd k hk x hx] at h2
        exact ⟨k, hk, x, hx, rfl, h2⟩
      have gv : ∀ (i : Fin 3) (x : Fin 3 ⊕ ZMod q × Fin 7), (∀ y, x = .inr y → y.1 ∈ D2) → ∀ y, grp i x = .inr y → y.1 ∈ D2 := fun i x hx y hy => by
        rcases x with j | ⟨c, j⟩
        · simp [grp] at hy
        · simp only [grp, Sum.elim_inr, Sum.inr.injEq] at hy; rw [← hy]; exact hx (c, j) rfl
      have s1 : 3 * ∑ z ∈ L₀, D z ≤ ∑ w ∈ L₀ ×ˢ (univ : Finset (Fin 3)), D (site (kd w.1).1 (grp w.2 (kd w.1).2)) := by
        rw [sum_product, mul_sum]
        refine sum_le_sum fun z hz => ?_
        obtain ⟨k, hk, x, hx, rfl, h⟩ := low z hz
        have h1 : ∀ i : Fin 3, D (site k x) ≤ D (site k (grp i x)) := fun i => by
          rw [hsite, hsite]
          refine e3 _ _ (Nat.add_le_add_left ?_ _) (cX k hk _ (pl hx).1)
          rcases h with rfl | ⟨c, rfl⟩
          · fin_cases i <;> simp [plc, grp]
          · have := i1 c (hx _ rfl)
            fin_cases i <;> simp [plc, grp, Fin.castLE] <;> omega
        simp only [hkd k hk x hx]
        have := card_nsmul_le_sum (univ : Finset (Fin 3)) (fun i => D (site k (grp i x))) (D (site k x)) fun i _ => h1 i
        rwa [card_univ, Fintype.card_fin, smul_eq_mul] at this
      refine s1.trans ?_
      rw [← sum_image (f := D) (g := fun w : Fin n × Fin 3 => site (kd w.1).1 (grp w.2 (kd w.1).2))]
      · refine sum_le_sum_of_subset fun z hz => ?_
        obtain ⟨⟨z', i⟩, h1, rfl⟩ := mem_image.1 hz
        obtain ⟨k, hk, x, hx, rfl, -⟩ := low z' (mem_product.1 h1).1
        simp only [hkd k hk x hx]
        exact ((mSp _).1 (sS k hk _ (gv i x hx))).1
      · rintro ⟨z, i⟩ hz ⟨z', i'⟩ hz' h
        obtain ⟨k, hk, x, hx, rfl, hl⟩ := low z (mem_product.1 hz).1
        obtain ⟨k', hk', x', hx', rfl, hl'⟩ := low z' (mem_product.1 hz').1
        simp only [hkd k hk x hx, hkd k' hk' x' hx'] at h
        obtain ⟨rfl, h2⟩ := sinj k hk k' hk' (gv i x hx) (gv i' x' hx') h
        have h3 : x = x' ∧ i = i' := by
          rcases hl with rfl | ⟨c, rfl⟩ <;> rcases hl' with rfl | ⟨c', rfl⟩ <;> simp [grp, Fin.ext_iff] at h2 ⊢ <;> tauto
        rw [h3.1, h3.2]
    have := sum_union_inter (s₁ := K) (s₂ := L₀) (f := D)
    omega

end LargeTrees.ManyLeaves
