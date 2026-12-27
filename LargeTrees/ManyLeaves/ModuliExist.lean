import LargeTrees.ManyLeaves.Assembly
import LargeTrees.ManyLeaves.FewOutsideParams
import LargeTrees.ManyLeaves.ResidueShifts

/-!
# Class 2, large sites: the constant moduli exist

`QMods`: facts about `q = 2 ^ e - 1`. **`exists_qmods`**: `q` with a sparse `D2`. **`exists_mods`**: `L₁ = 2 ^ m - 1` with a sparse `R1` such
that every admissible `Z1` gives `Mods`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

structure QMods (q : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q) : Prop where
  q16 : 16 ≤ q
  c8 : Nat.Coprime 8 q
  cqY : Nat.Coprime q 32767
  c12 : Nat.Coprime 12 q
  qY : (32767 : ℤ) ∣ q - 1
  e2 : ∃ e, 0 < e ∧ q = 2 ^ e - 1
  R2 : ∀ V S : ZMod q, ∃ Y : ZMod q, Y ∈ D2 ∧ V + 2 * S - Y ∈ D2 ∧ V + 2 * S - 2 * Y ∈ D2 ∧ S - Y ∈ D2 ∧ V + S - Y ∈ D2
  z2 : 0 ∈ D2
  h2 : ∀ x, 2 * x ∈ D2 → x ∈ D2
  n2 : ∀ x ∈ D2, -x ∈ D2
  τn : ∀ c, τ (-c) = τ c
  τ1 : ∀ c ∈ D2, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → c + j * τ c ∉ D2
  τ2 : ∀ c ∈ D2, ∀ c' ∈ D2, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → c + j * τ c = c' + j' * τ c' → c = c' ∧ j = j'

theorem two_pow_mersenne {e : ℕ} : (2 : ZMod (2 ^ e - 1)) ^ e = 1 := by
  have h1 : ((2 ^ e - 1 + 1 : ℕ) : ZMod (2 ^ e - 1)) = 1 := by rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [Nat.sub_add_cancel Nat.one_le_two_pow] at h1
  exact_mod_cast h1

theorem halving {L e : ℕ} (he : 0 < e) (h1 : (2 : ZMod L) ^ e = 1) {X : Finset (ZMod L)} (h2 : ∀ x ∈ X, 2 * x ∈ X) (x : ZMod L) (hx : 2 * x ∈ X) : x ∈ X := by
  have hpow : ∀ i : ℕ, ∀ x ∈ X, 2 ^ i * x ∈ X := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun x hx => by rw [pow_succ', mul_assoc]; exact h2 _ (ih x hx)
  have := hpow (e - 1) _ hx
  rwa [← mul_assoc, ← pow_succ, Nat.sub_add_cancel he, h1, one_mul] at this

theorem exists_qmods {δ : ℝ} (hδ : 0 < δ) (hδ1 : 800 * δ ≤ 1) : ∃ (q : ℕ) (D2 : Finset (ZMod q)) (τ : ZMod q → ZMod q),
    QMods q D2 τ ∧ (D2.card : ℝ) ≤ 2 * δ * q ∧ 1 ≤ δ * q := by
  obtain ⟨m₀, hm₀⟩ := exists_reserve δ hδ
  obtain ⟨k, hk⟩ := exists_large 1 hδ
  obtain ⟨e, he⟩ : ∃ e, e = 30 * (m₀ + k + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨R2, r0, r2, rn, rc, r5⟩ := hm₀ e (by omega)
  have big : e < 2 ^ e := Nat.lt_two_pow_self
  have q32 : 2 ^ 5 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have c30 := coprime_mersenne (m := e) ⟨15 * (m₀ + k + 1), by omega⟩
  have hY : 32767 ∣ 2 ^ (30 * (m₀ + k + 1)) - 1 := by
    rw [show 30 * (m₀ + k + 1) = 15 * (2 * (m₀ + k + 1)) by ring, pow_mul]
    have := nat_sub_dvd_pow_sub_pow (2 ^ 15) 1 (2 * (m₀ + k + 1))
    rw [one_pow] at this; exact this
  have q1 : (32767 : ℤ) ∣ ((2 ^ e - 1 : ℕ) : ℤ) - 1 := by
    have h1 : (2 ^ e - 1 : ℕ) = 2 * (2 ^ (30 * (m₀ + k + 1)) - 1) + 1 := by
      have := Nat.one_le_two_pow (n := 30 * (m₀ + k + 1)); rw [he, pow_succ]; omega
    rw [h1]; push_cast [Nat.one_le_two_pow]
    have h2 : (32767 : ℤ) ∣ ((2 ^ (30 * (m₀ + k + 1)) - 1 : ℕ) : ℤ) := by exact_mod_cast hY
    push_cast [Nat.one_le_two_pow] at h2
    have := h2.mul_left 2; convert this using 1; ring
  have p2 : (2 : ZMod (2 ^ e - 1)) ^ e = 1 := two_pow_mersenne
  have qk : m₀ + k + 1 ≤ 2 ^ e - 1 := by omega
  have q31 : 31 ≤ 2 ^ e - 1 := by omega
  generalize hq : 2 ^ e - 1 = q at *
  haveI : NeZero q := ⟨by omega⟩
  have c12 : Nat.Coprime 12 q := by
    have h2 : Nat.Coprime 2 q := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 30) c30).symm
    have h3 : Nat.Coprime 3 q := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 30) c30).symm
    exact (h2.pow_left 2).mul h3
  have c8 : Nat.Coprime 8 q := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 30) c30).symm.pow_left 3
  have hq1 : 1 ≤ δ * q := hk q (by omega)
  have dn : ∀ x ∈ insert 0 R2, -x ∈ insert 0 R2 := fun x hx => by
    rcases mem_insert.1 hx with rfl | h
    · rw [neg_zero]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (rn x h)
  have d2 : ∀ x ∈ insert 0 R2, 2 * x ∈ insert 0 R2 := fun x hx => by
    rcases mem_insert.1 hx with rfl | h
    · rw [mul_zero]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (r2 x h)
  have cD : ((insert 0 R2).card : ℝ) ≤ 2 * δ * q := by
    have : ((insert 0 R2).card : ℝ) ≤ R2.card + 1 := by exact_mod_cast card_insert_le _ _
    linarith
  have c400 : 400 * (insert 0 R2).card ≤ q := by
    have h1 := mul_le_mul_of_nonneg_right hδ1 (Nat.cast_nonneg (α := ℝ) q)
    have : (400 * (insert 0 R2).card : ℝ) ≤ q := by linarith
    exact_mod_cast this
  obtain ⟨τ, t1, t2, t3⟩ := exists_shifts c30 (insert 0 R2) dn c400
  exact ⟨q, insert 0 R2, τ,
    { q16 := by omega, c8 := c8, c12 := c12, qY := q1, e2 := ⟨e, by omega, hq.symm⟩
      cqY := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have h1 : ((Nat.gcd q 32767 : ℕ) : ℤ) ∣ 1 := by
          have h2 : ((Nat.gcd q 32767 : ℕ) : ℤ) ∣ q := by exact_mod_cast Nat.gcd_dvd_left _ _
          have h3 : ((Nat.gcd q 32767 : ℕ) : ℤ) ∣ 32767 := by exact_mod_cast Nat.gcd_dvd_right q 32767
          have := dvd_sub h2 (h3.trans q1); rwa [sub_sub_cancel] at this
        exact Nat.dvd_one.1 (by exact_mod_cast h1)
      R2 := fun V S => by
        obtain ⟨Y, a1, a2, a3, a4, a5⟩ := r5 V S
        exact ⟨Y, mem_insert_of_mem a1, mem_insert_of_mem a2, mem_insert_of_mem a3, mem_insert_of_mem a4, mem_insert_of_mem a5⟩
      z2 := mem_insert_self _ _, h2 := halving (by omega) p2 d2, n2 := dn, τn := t1, τ1 := t2, τ2 := t3 }, cD, hq1⟩

theorem exists_mods {q : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} (H : QMods q D2 τ) {A : ℤ} (A1 : 1 ≤ A) (m3 : 8 * A ≤ q) {δ : ℝ}
    (hδ : 0 < δ) (hAδ : 8 * A * δ ≤ 1) : ∃ (L₁ m : ℕ) (R1 : Finset (ZMod L₁)), 0 < L₁ ∧ Odd L₁ ∧ 0 < m ∧ (2 : ZMod L₁) ^ m = 1 ∧ 2 * (m : ℝ) ≤ δ * L₁ ∧
      ((insert 0 R1).card : ℝ) ≤ δ * L₁ ∧ (∀ x ∈ insert 0 R1, 2 * x ∈ insert 0 R1) ∧ (∀ x ∈ insert 0 R1, -x ∈ insert 0 R1) ∧
      ∀ Z1 : Finset (ZMod L₁), Disjoint (insert 0 R1) Z1 → (∀ z ∈ Z1, 2 * z ∈ Z1) → (∀ z ∈ Z1, -z ∈ Z1) →
        ∃ R Z : Finset (ZMod (L₁ * q)), Mods q L₁ D2 τ R1 Z1 R Z A := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_reserve (δ / 2) (half_pos hδ)
  obtain ⟨k, hk⟩ := exists_large 32 hδ
  obtain ⟨e, e0, hqe⟩ := H.e2
  obtain ⟨m, hm⟩ : ∃ m, m = 15 * e * (m₀ + k + 1) + 1 := ⟨_, rfl⟩
  have mk : m₀ + k + 1 ≤ m := by
    have := Nat.mul_le_mul_right (m₀ + k + 1) (show 1 ≤ 15 * e by omega); omega
  obtain ⟨R1, r0, r2, rn, rc, r5⟩ := hm₀ m (by omega)
  have m2 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have L1 : (2 ^ m - 1) + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
  have odd : Odd (2 ^ m - 1) := Nat.Even.sub_odd Nat.one_le_two_pow ((Nat.even_pow.2 ⟨even_two, by omega⟩)) odd_one
  have cL : Nat.Coprime (2 ^ m - 1) q := by
    rw [hqe, Nat.coprime_iff_gcd_eq_one, Nat.pow_sub_one_gcd_pow_sub_one]
    have : Nat.gcd m e = 1 := by
      rw [hm, show 15 * e * (m₀ + k + 1) + 1 = 1 + e * (15 * (m₀ + k + 1)) by ring, Nat.gcd_add_mul_left_left]; exact Nat.gcd_one_left _
    rw [this]; norm_num
  have cY : Nat.Coprime (2 ^ m - 1) 32767 := by
    rw [show 32767 = 2 ^ 15 - 1 by norm_num, Nat.coprime_iff_gcd_eq_one, Nat.pow_sub_one_gcd_pow_sub_one]
    have : Nat.gcd m 15 = 1 := by
      rw [hm, show 15 * e * (m₀ + k + 1) + 1 = 1 + 15 * (e * (m₀ + k + 1)) by ring, Nat.gcd_add_mul_left_left]; exact Nat.gcd_one_left _
    rw [this]; norm_num
  have small : 2 * (m : ℝ) ≤ δ * (2 ^ m - 1 : ℕ) ∧ 1 ≤ δ / 2 * (2 ^ m - 1 : ℕ) := by
    have h1 : m / 2 + 1 ≤ 2 ^ (m / 2) := Nat.lt_two_pow_self
    have h2 := Nat.mul_le_mul h1 h1
    rw [← pow_add] at h2
    have h3 : 2 ^ (m / 2 + m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : m * m ≤ 4 * 2 ^ m := by
      have : m * m ≤ (2 * (m / 2 + 1)) * (2 * (m / 2 + 1)) := Nat.mul_le_mul (by omega) (by omega)
      calc _ ≤ _ := this
        _ = 4 * ((m / 2 + 1) * (m / 2 + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (h2.trans h3)
    have h5 : (m : ℝ) * m ≤ 4 * ((2 ^ m - 1 : ℕ) + 1) := by exact_mod_cast (by rw [L1]; exact h4)
    have h6 := hk m (by omega)
    have h7 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have h8 := mul_le_mul_of_nonneg_right h6 (zero_le_one.trans h7)
    have h9 := mul_le_mul_of_nonneg_left h5 hδ.le
    have h10 : (m : ℝ) ≤ (2 ^ m - 1 : ℕ) := by exact_mod_cast (by omega : m ≤ 2 ^ m - 1)
    have h11 := mul_le_mul_of_nonneg_left h10 hδ.le
    have h12 : δ * 1 ≤ δ * m := mul_le_mul_of_nonneg_left h7 hδ.le
    constructor <;> linarith
  have p2 : (2 : ZMod (2 ^ m - 1)) ^ m = 1 := two_pow_mersenne
  have L0 : 0 < 2 ^ m - 1 := by omega
  generalize 2 ^ m - 1 = L₁ at *
  haveI : NeZero L₁ := ⟨L0.ne'⟩
  haveI : NeZero q := ⟨by have := H.q16; omega⟩
  haveI : NeZero (L₁ * q) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have cD : ((insert 0 R1).card : ℝ) ≤ δ * L₁ := by
    have : ((insert 0 R1).card : ℝ) ≤ R1.card + 1 := by exact_mod_cast card_insert_le _ _
    linarith [small.2]
  have a2 : (8 * (insert 0 R1).card * A : ℤ) ≤ L₁ := by
    have A0 : (0 : ℝ) ≤ 8 * A := by have : (1 : ℝ) ≤ A := by exact_mod_cast A1
                                    linarith
    have h1 := mul_le_mul_of_nonneg_left cD A0
    have h2 := mul_le_mul_of_nonneg_right hAδ (Nat.cast_nonneg (α := ℝ) L₁)
    have : (8 * (insert 0 R1).card * A : ℝ) ≤ L₁ := by linarith
    exact_mod_cast this
  refine ⟨L₁, m, R1, L0, odd, by omega, p2, small.1, cD, fun x hx => ?_, fun x hx => ?_, fun Z1 dZ z2 zn => ?_⟩
  · rcases mem_insert.1 hx with rfl | h
    · rw [mul_zero]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (r2 x h)
  · rcases mem_insert.1 hx with rfl | h
    · rw [neg_zero]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (rn x h)
  obtain ⟨p, hp⟩ : ∃ p : ZMod (L₁ * q) →+* ZMod L₁, p = ZMod.castHom (Dvd.intro _ rfl) (ZMod L₁) := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p' : ZMod (L₁ * q) →+* ZMod q, p' = ZMod.castHom (Dvd.intro_left _ rfl) (ZMod q) := ⟨_, rfl⟩
  have crt : ∀ (a : ZMod L₁) (b : ZMod q), ∃ x, p x = a ∧ p' x = b := fun a b => by
    obtain ⟨x, x1, x2⟩ := Nat.chineseRemainder cL a.val b.val
    refine ⟨x, ?_, ?_⟩
    · rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 x1, ZMod.natCast_val, ZMod.cast_id', id]
    · rw [map_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).2 x2, ZMod.natCast_val, ZMod.cast_id', id]
  have zero2 : ∀ x : ZMod q, 2 * x = 0 → x = 0 := fun x hx => by
    have p2' : (2 : ZMod q) ^ e = 1 := by
      have := two_pow_mersenne (e := e); rwa [← hqe] at this
    have := halving (X := {0}) e0 p2' (by simp) x (by simp [hx]); simpa using this
  have z0 : 0 ∉ Z1 := fun h => disjoint_left.1 dZ (mem_insert_self _ _) h
  have dRZ : Disjoint R1 Z1 := disjoint_left.2 fun x h h' => disjoint_left.1 dZ (mem_insert_of_mem h) h'
  refine ⟨univ.filter fun x => p x ∈ R1 ∧ p' x ∈ D2, univ.filter fun x => p x ∈ Z1 ∧ p' x ≠ 0,
    { L0 := L0, q16 := H.q16, c8q := H.c8.mul cL, c8Y := Nat.Coprime.mul (by norm_num) cY, cqY := H.cqY, c12 := H.c12, qY := H.qY
      sum2 := fun x => by
        obtain ⟨Y, a1, -, -, a4, -⟩ := H.R2 0 x; exact ⟨Y, a1, a4⟩
      z2 := H.z2, h2 := H.h2, n2 := H.n2, τn := H.τn, τ1 := H.τ1, τ2 := H.τ2, zR := r0, zZ := z0, nR := rn, nZ := zn, dRZ := dRZ
      Rm := fun x hx => by rw [← hp, ← hp']; exact (mem_filter.1 hx).2
      Zm := fun x => by rw [← hp, ← hp', mem_filter]; exact and_iff_right (mem_univ _)
      R5 := fun V S => by
        obtain ⟨Y1, a1, a2, a3, a4, a5⟩ := r5 (p V) (p S)
        obtain ⟨Y2, b1, b2, b3, b4, b5⟩ := H.R2 (p' V) (p' S)
        obtain ⟨Y, c1, c2⟩ := crt Y1 Y2
        refine ⟨Y, ?_, ?_, ?_, ?_, ?_⟩ <;> refine mem_filter.2 ⟨mem_univ _, ?_⟩ <;> simp only [map_sub, map_add, map_mul, map_ofNat, c1, c2] <;>
          constructor <;> assumption
      RZ := disjoint_left.2 fun x h h' => disjoint_left.1 dRZ (mem_filter.1 h).2.1 (mem_filter.1 h').2.1
      Z2 := fun x hx => by
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [map_mul, map_ofNat]
        exact ⟨z2 _ h1, fun h => h2 (zero2 _ h)⟩
      Zn := fun x hx => by
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hx
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        simp only [map_neg]
        exact ⟨zn _ h1, neg_ne_zero.2 h2⟩
      A1 := A1, m2 := a2, m3 := m3
      m1 := by
        have q16 : (16 : ℤ) ≤ q := by exact_mod_cast H.q16
        have := mul_le_mul_of_nonneg_left q16 (Int.natCast_nonneg L₁)
        have := Int.natCast_nonneg L₁
        linarith }⟩

/-- Number of the section classes. -/
theorem Mods.card_Z {q L₁ : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} {R1 Z1 : Finset (ZMod L₁)} {R Z : Finset (ZMod (L₁ * q))} {A : ℤ}
    (H : Mods q L₁ D2 τ R1 Z1 R Z A) : Z.card = Z1.card * (q - 1) := by
  classical
  have cL : Nat.Coprime L₁ q := Nat.Coprime.coprime_dvd_left (Dvd.intro_left 8 rfl) H.c8q
  haveI : NeZero q := ⟨by have := H.q16; omega⟩
  haveI : NeZero L₁ := ⟨H.L0.ne'⟩
  have f1 : ∀ x, (ZMod.chineseRemainder cL x).1 = ZMod.castHom (Dvd.intro _ rfl) (ZMod L₁) x := fun x =>
    congrArg (fun f : ZMod (L₁ * q) →+* ZMod L₁ => f x) (Subsingleton.elim ((RingHom.fst _ _).comp (ZMod.chineseRemainder cL).toRingHom) _)
  have f2 : ∀ x, (ZMod.chineseRemainder cL x).2 = ZMod.castHom (Dvd.intro_left _ rfl) (ZMod q) x := fun x =>
    congrArg (fun f : ZMod (L₁ * q) →+* ZMod q => f x) (Subsingleton.elim ((RingHom.snd _ _).comp (ZMod.chineseRemainder cL).toRingHom) _)
  have mem : ∀ x, x ∈ Z ↔ ZMod.chineseRemainder cL x ∈ Z1 ×ˢ ((univ : Finset (ZMod q)).erase 0) := fun x => by
    rw [H.Zm, mem_product, mem_erase, f1, f2]; exact and_congr_right fun _ => (and_iff_left (mem_univ _)).symm
  rw [show q - 1 = ((univ : Finset (ZMod q)).erase 0).card by rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card], ← card_product]
  exact card_bij (fun x _ => ZMod.chineseRemainder cL x) (fun x hx => (mem x).1 hx) (fun x _ y _ h => (ZMod.chineseRemainder cL).injective h)
    fun y hy => ⟨(ZMod.chineseRemainder cL).symm y, (mem _).2 (by rw [RingEquiv.apply_symm_apply]; exact hy), RingEquiv.apply_symm_apply _ _⟩

end LargeTrees.ManyLeaves
