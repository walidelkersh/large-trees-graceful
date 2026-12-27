import LargeTrees.ManyLeaves.PlacedFinish

/-!
# Class 2, large sites: vectors, weights and residues of the sites

`Layout`: which site plays which role. **`exists_site_data`**: a layout has label vectors and start values with all properties that
`one_tree` and `Placed.graceful` ask for. The tag's first offset site `aT` has a residue of its own.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {n : ℕ}

structure Layout (N Sp K Tg : Finset (Fin n)) (p o₁ o₂ : Fin n → Fin n) (x₀ aT : Fin n) {q : ℕ} (K₀ : ℕ) (D2 : Finset (ZMod q))
    (ref : ZMod q → ℕ → Fin 7 → Fin n) (nor : ℕ → Fin n) (sur : ℕ → Fin 3 → Fin n) (kd : Fin n → ℕ × (Fin 3 ⊕ ZMod q × Fin 7)) : Prop where
  dNS : Disjoint N Sp
  dNK : Disjoint N K
  dNT : Disjoint N Tg
  dSK : Disjoint Sp K
  dST : Disjoint Sp Tg
  dKT : Disjoint K Tg
  x0 : x₀ ∈ K
  T1 : ∀ m ∈ Tg, ∀ m' ∈ Tg, m = m'
  pS : ∀ m ∈ Sp, p m ∉ Sp
  pK : ∀ m ∈ K, p m ∉ K
  oN : ∀ m ∈ N ∪ Sp, o₁ m = m ∧ o₂ m = m
  oK : ∀ m ∈ K, o₁ m ∈ N ∧ o₂ m = o₁ m
  oKi : ∀ m ∈ K, ∀ m' ∈ K, o₁ m = o₁ m' → m = m'
  aTN : aT ∈ N
  oT : ∀ m ∈ Tg, o₁ m = aT ∧ o₂ m ∈ N ∧ o₂ m ≠ aT
  nr : ∀ k < K₀, nor k ∈ N
  ni : ∀ k < K₀, ∀ k' < K₀, nor k = nor k' → k = k'
  sr : ∀ k < K₀, ∀ j, sur k j ∈ Sp ∧ kd (sur k j) = (k, .inl j)
  rr : ∀ k < K₀, ∀ c ∈ D2, ∀ j, ref c k j ∈ Sp ∧ kd (ref c k j) = (k, .inr (c, j))
  cov : ∀ m ∈ Sp, ∃ k < K₀, (∃ j, m = sur k j) ∨ ∃ c ∈ D2, ∃ j, m = ref c k j

/-- Value of the label vectors on `F`. -/
def sval (q : ℕ) (F : Fin 3 → ℤ) : Fin 3 → ℤ := ![-F 0, F 1, F 1 + (q - 1) * F 0]
def rval (F : Fin 7 → ℤ) : Fin 7 → ℤ := ![-F 0, F 1, F 2, F 1 + F 2, F 1 + F 2 - F 0, F 1 + F 2 + F 0, F 6]

/-- Label vectors of the surplus and of the refill sites. -/
def svec (q : ℕ) (s : Fin 3 → Fin n) : Fin 3 → Fin n → ℤ :=
  ![Pi.single (s 0) (-1), Pi.single (s 1) 1, Pi.single (s 1) 1 + Pi.single (s 0) ((q : ℤ) - 1)]
def rvec (s : Fin 7 → Fin n) : Fin 7 → Fin n → ℤ :=
  ![Pi.single (s 0) (-1), Pi.single (s 1) 1, Pi.single (s 2) 1, Pi.single (s 1) 1 + Pi.single (s 2) 1,
    Pi.single (s 1) 1 + Pi.single (s 2) 1 + Pi.single (s 0) (-1), Pi.single (s 1) 1 + Pi.single (s 2) 1 + Pi.single (s 0) 1, Pi.single (s 6) 1]

theorem svec_sum (q : ℕ) {s : Fin 3 → Fin n} {I : Finset (Fin n)} (hs : ∀ j, s j ∈ I) (F : Fin n → ℤ) (j : Fin 3) :
    ∑ i ∈ I, svec q s j i * F i = sval q (fun j => F (s j)) j := by
  have a : ∀ (j : Fin 3) (c : ℤ), ∑ i ∈ I, (Pi.single (s j) c : Fin n → ℤ) i * F i = c * F (s j) := fun j c => sum_single_mul (hs j) c F
  fin_cases j <;> simp [svec, sval, add_mul, sum_add_distrib, a]

theorem rvec_sum {s : Fin 7 → Fin n} {I : Finset (Fin n)} (hs : ∀ j, s j ∈ I) (F : Fin n → ℤ) (j : Fin 7) :
    ∑ i ∈ I, rvec s j i * F i = rval (fun j => F (s j)) j := by
  have a : ∀ (j : Fin 7) (c : ℤ), ∑ i ∈ I, (Pi.single (s j) c : Fin n → ℤ) i * F i = c * F (s j) := fun j c => sum_single_mul (hs j) c F
  fin_cases j <;> simp [rvec, rval, add_mul, sum_add_distrib, a, sub_eq_add_neg]

theorem svec_supp (q : ℕ) {s : Fin 3 → Fin n} {i : Fin n} (hi : ∀ j, i ≠ s j) (j : Fin 3) : svec q s j i = 0 := by
  fin_cases j <;> simp [svec, Pi.single_eq_of_ne (hi _)]

theorem rvec_supp {s : Fin 7 → Fin n} {i : Fin n} (hi : ∀ j, i ≠ s j) (j : Fin 7) : rvec s j i = 0 := by
  fin_cases j <;> simp [rvec, Pi.single_eq_of_ne (hi _)]

/-- Start values with prescribed residues. -/
theorem exists_start {a q y : ℕ} (ha : 0 < a) (hq : 0 < q) (hy : 0 < y) (h1 : Nat.Coprime (8 * a) q) (h2 : Nat.Coprime (8 * a) y)
    (h3 : Nat.Coprime q y) (α : ZMod q) (β : ℤ) : ∃ r : ℤ, 0 < r ∧ r < 8 * a * q * y ∧ (r : ZMod q) = α ∧ (y : ℤ) ∣ r - β ∧ (8 * a : ℤ) ∣ r - 4 * a := by
  haveI : NeZero q := ⟨hq.ne'⟩
  haveI : NeZero y := ⟨hy.ne'⟩
  obtain ⟨s, s1, s2⟩ := Nat.chineseRemainder h3 α.val (β : ZMod y).val
  obtain ⟨r, r1, r2⟩ := Nat.chineseRemainder (Nat.Coprime.mul_right h1 h2) (4 * a) s
  have pp : 0 < 8 * a * (q * y) := by positivity
  obtain ⟨r', hr'⟩ : ∃ r', r' = r % (8 * a * (q * y)) := ⟨_, rfl⟩
  have e1 : r' ≡ r [MOD 8 * a * (q * y)] := by rw [hr']; exact Nat.mod_modEq _ _
  have m1 : r' ≡ 4 * a [MOD 8 * a] := (e1.of_mul_right _).trans r1
  have m2 : r' ≡ s [MOD q * y] := (e1.of_mul_left _).trans r2
  have m3 : (r' : ZMod q) = α := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ((m2.of_mul_right _).trans s1), ZMod.natCast_val, ZMod.cast_id', id]
  have m4 : (r' : ZMod y) = β := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ((m2.of_mul_left _).trans s2), ZMod.natCast_val, ZMod.cast_id', id]
  have p0 : r' ≠ 0 := fun e => by
    rw [e] at m1
    have := Nat.le_of_dvd (by omega) ((Nat.modEq_zero_iff_dvd).1 m1.symm); omega
  refine ⟨r', by exact_mod_cast Nat.pos_of_ne_zero p0, ?_, by rw [← m3]; push_cast; rfl, ?_, ?_⟩
  · have := Nat.mod_lt r pp; rw [← hr'] at this
    rw [mul_assoc]; exact_mod_cast this
  · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
    push_cast; rw [m4]; ring
  · have := (Nat.modEq_iff_dvd.1 m1.symm); push_cast at this; exact this

def LX : List ℤ := [1, 20000, 70, -400, 1000, 1700, 2700, 2300, 3100, 5000, -9000, 13000]
def LS : List ℤ := [-400, 1000, 1700, 2700, 2300, 3100, 5000, -9000, 13000]

/-- A walk value that meets no site. -/
def Clear (c : ℤ) : Prop := ¬ (32767 : ℤ) ∣ c ∧ ∀ s ∈ LX, ¬ (32767 : ℤ) ∣ c - s ∧ ¬ (32767 : ℤ) ∣ c + s

instance (c : ℤ) : Decidable (Clear c) := by unfold Clear; infer_instance

set_option maxRecDepth 20000 in
theorem clear_own : ∀ e ∈ (1 : ℤ) :: 20000 :: LS, Clear (e + e) ∧ Clear (e + e + e) ∧ Clear (e + e + e + 70) := by decide

set_option maxRecDepth 20000 in
theorem clear_conv : ∀ o ∈ [(1 : ℤ), 20000], Clear (70 + o) ∧ Clear (70 + o + o) ∧ Clear (70 + o + o + 70) := by decide

set_option maxRecDepth 20000 in
theorem clear_tag : Clear (20000 + 1) ∧ Clear (20000 + 1 + 70) ∧ ¬ (32767 : ℤ) ∣ 20000 ∧
    ∀ s ∈ LX, (s ≠ 20000 → ¬ (32767 : ℤ) ∣ 20000 - s) ∧ ¬ (32767 : ℤ) ∣ 20000 + s := by decide

theorem small_weights : ∀ a ∈ [(1050 : ℤ), 1030, 1000, 1100, 1170, 2270, 3270, 1270, 1300], (1000 ≤ a ∧ a ≤ 3270) ∧
    ∀ b ∈ [(1050 : ℤ), 1030, 1000, 1100, 1170, 2270, 3270, 1270, 1300], a ≠ 2 * b ∧ a ≠ 3 * b ∧ 2 * a ≠ 3 * b := by decide

set_option maxHeartbeats 2000000 in
theorem exists_site_data {N Sp K Tg : Finset (Fin n)} {p o₁ o₂ : Fin n → Fin n} {x₀ aT : Fin n} {q : ℕ} {K₀ : ℕ} {D2 : Finset (ZMod q)}
    {ref : ZMod q → ℕ → Fin 7 → Fin n} {nor : ℕ → Fin n} {sur : ℕ → Fin 3 → Fin n} {kd : Fin n → ℕ × (Fin 3 ⊕ ZMod q × Fin 7)}
    (Ly : Layout N Sp K Tg p o₁ o₂ x₀ aT K₀ D2 ref nor sur kd) (τ : ZMod q → ZMod q) {L₁ : ℕ} (hL₁ : 0 < L₁) (hq : 16 ≤ q)
    (h1 : Nat.Coprime (8 * L₁) q) (h2 : Nat.Coprime (8 * L₁) 32767) (h3 : Nat.Coprime q 32767) (hqY : (32767 : ℤ) ∣ q - 1)
    (hsum : ∀ x : ZMod q, ∃ a ∈ D2, x - a ∈ D2) {M₀ : ℤ} (hM₀ : 0 < M₀) (h8 : (8 * L₁ : ℤ) ∣ M₀) (η : Fin n → ℕ) (hη0 : ∀ m, m ∉ K → η m = 0)
    {Hm : ℕ} (hηm : ∀ m, η m ≤ Hm) (Kx : ℕ) {Mv V S₀ : ℤ} (hMv : Mv = 8 * L₁ * q * 32767) (hV : V = Mv * (2 * Kx + 2))
    (hS : S₀ = M₀ * Hm + (q + 2) * V) :
    ∃ (vec : Fin n → Fin n → ℤ) (wt ρ : Fin n → ℤ) (ow : Fin n → ℕ × Option (Option (ZMod q))) (Yr : Fin n → ZMod q),
      Sites N Sp K Tg p o₁ o₂ x₀ vec wt ∧ Batches N Sp vec ρ K₀ D2 τ ref nor sur ow (Mv * Kx) V ∧
      (∀ m ∈ N, (∀ k < K₀, nor k ≠ m) → (ow m).1 = K₀) ∧ (∀ m ∈ Sp, (ow m).1 = (kd m).1) ∧ (∀ i, (4 * L₁ : ℤ) ∣ ρ i) ∧ (∀ s, Yr s ∈ D2) ∧
      (∀ m, ((M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * ρ i : ℤ) : ZMod q) - Yr m ∈ D2) ∧
      (∀ m ∈ N ∪ Sp ∪ K, ¬ (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec m i * ρ i) ∧
      (∀ m ∈ N ∪ Sp ∪ K ∪ Tg, ∀ k, 1 ≤ k → k ≤ 3 →
        ¬ (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m k i * ρ i ∧ ∀ s ∈ N ∪ Sp ∪ K,
          ((m ∈ Tg → k = 1 → s ≠ o₁ m) →
            ¬ (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m k i * ρ i - ∑ i ∈ vars N Sp x₀, vec s i * ρ i) ∧
          ¬ (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m k i * ρ i + ∑ i ∈ vars N Sp x₀, vec s i * ρ i) ∧
      ∀ x : Fin n → ℤ, (∀ i ∈ vars N Sp x₀, ∃ k : ℕ, k ≤ Kx ∧ x i = ρ i + Mv * k) → ∀ m ∈ N ∪ Sp ∪ K,
        |M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i| ≤ S₀ ∧
        (0 < M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i → ¬ (8 * L₁ : ℤ) ∣ M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i) ∧
        (m ∈ N ∨ (m ∈ Sp ∧ (kd m).2 ≠ .inl 0 ∧ ∀ c, (kd m).2 ≠ .inr (c, 0)) → M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * x i < 0) := by
  classical
  have q16 : (16 : ℤ) ≤ q := by exact_mod_cast hq
  have L0 : (0 : ℤ) < L₁ := by exact_mod_cast hL₁
  have nNS : ∀ {m}, m ∈ Sp → m ∉ N := fun h h' => disjoint_left.1 Ly.dNS h' h
  have nNK : ∀ {m}, m ∈ K → m ∉ N := fun h h' => disjoint_left.1 Ly.dNK h' h
  have nSK : ∀ {m}, m ∈ K → m ∉ Sp := fun h h' => disjoint_left.1 Ly.dSK h' h
  -- vectors
  obtain ⟨vec, hvec⟩ : ∃ vec : Fin n → Fin n → ℤ, ∀ m, vec m = if m ∈ N then Pi.single m 1 else if m ∈ K then Pi.single x₀ 1 else
      if m ∈ Sp then Sum.elim (fun j => svec q (sur (kd m).1) j) (fun y => rvec (ref y.1 (kd m).1) y.2) (kd m).2 else 0 := ⟨_, fun _ => rfl⟩
  have vN : ∀ m ∈ N, vec m = Pi.single m 1 := fun m hm => by rw [hvec, if_pos hm]
  have vK : ∀ m ∈ K, vec m = Pi.single x₀ 1 := fun m hm => by rw [hvec, if_neg (nNK hm), if_pos hm]
  have vT : ∀ m ∈ Tg, vec m = 0 := fun m hm => by
    rw [hvec, if_neg fun h => disjoint_left.1 Ly.dNT h hm, if_neg fun h => disjoint_left.1 Ly.dKT h hm, if_neg fun h => disjoint_left.1 Ly.dST h hm]
  have vs : ∀ k < K₀, ∀ j, vec (sur k j) = svec q (sur k) j := fun k hk j => by
    obtain ⟨a1, a2⟩ := Ly.sr k hk j
    rw [hvec, if_neg (nNS a1), if_neg fun h => nSK h a1, if_pos a1, a2]; rfl
  have vr : ∀ k < K₀, ∀ c ∈ D2, ∀ j, vec (ref c k j) = rvec (ref c k) j := fun k hk c hc j => by
    obtain ⟨a1, a2⟩ := Ly.rr k hk c hc j
    rw [hvec, if_neg (nNS a1), if_neg fun h => nSK h a1, if_pos a1, a2]; rfl
  -- weights
  obtain ⟨wt, hwt⟩ : ∃ wt : Fin n → ℤ, ∀ i, wt i = Sum.elim (![-1050, 1050 * (q - 1) + 1030, 0] : Fin 3 → ℤ)
      (fun y => (![-1000, 1100, 1170, 0, 0, 0, 1300] : Fin 7 → ℤ) y.2) (kd i).2 := ⟨_, fun _ => rfl⟩
  have G : ∀ (k₀ : ℕ) (g₀ : Option (ZMod q)), ∃ F : Fin n → ℤ, (∀ k < K₀, ∀ j, ∑ i ∈ Sp, vec (sur k j) i * F i =
        if k = k₀ ∧ none = g₀ then (![1050, 1050 * (q - 1) + 1030, 1030] : Fin 3 → ℤ) j else 0) ∧
      ∀ k < K₀, ∀ c ∈ D2, ∀ j, ∑ i ∈ Sp, vec (ref c k j) i * F i =
        if k = k₀ ∧ some c = g₀ then (![1000, 1100, 1170, 2270, 3270, 1270, 1300] : Fin 7 → ℤ) j else 0 := fun k₀ g₀ => by
    refine ⟨fun i => if (kd i).1 = k₀ ∧ Sum.elim (fun _ => none) (fun y => some y.1) (kd i).2 = g₀ then wt i else 0, fun k hk j => ?_, fun k hk c hc j => ?_⟩
    · rw [vs k hk, svec_sum q fun j => (Ly.sr k hk j).1]
      simp only [hwt, (Ly.sr k hk _).2, Sum.elim_inl]
      split_ifs with h
      · fin_cases j <;> simp [sval]; ring
      · fin_cases j <;> simp [sval]
    · rw [vr k hk c hc, rvec_sum fun j => (Ly.rr k hk c hc j).1]
      simp only [hwt, (Ly.rr k hk c hc _).2, Sum.elim_inr]
      split_ifs with h
      · fin_cases j <;> simp [rval]
      · fin_cases j <;> simp [rval]
  have Ws : ∀ k < K₀, ∀ j, ∑ i ∈ Sp, wt i * vec (sur k j) i = (![1050, 1050 * (q - 1) + 1030, 1030] : Fin 3 → ℤ) j := fun k hk j => by
    rw [sum_congr rfl fun i _ => mul_comm (wt i) _, vs k hk, svec_sum q fun j => (Ly.sr k hk j).1]
    simp only [hwt, (Ly.sr k hk _).2, Sum.elim_inl]
    fin_cases j <;> simp [sval]; ring
  have Wr : ∀ k < K₀, ∀ c ∈ D2, ∀ j, ∑ i ∈ Sp, wt i * vec (ref c k j) i = (![1000, 1100, 1170, 2270, 3270, 1270, 1300] : Fin 7 → ℤ) j :=
    fun k hk c hc j => by
      rw [sum_congr rfl fun i _ => mul_comm (wt i) _, vr k hk c hc, rvec_sum fun j => (Ly.rr k hk c hc j).1]
      simp only [hwt, (Ly.rr k hk c hc _).2, Sum.elim_inr]
      fin_cases j <;> simp [rval]
  have WL : ∀ m ∈ Sp, 10000 ≤ ∑ i ∈ Sp, wt i * vec m i ∧ ∑ i ∈ Sp, wt i * vec m i = 1050 * (q - 1) + 1030 ∨
      ∑ i ∈ Sp, wt i * vec m i ∈ [(1050 : ℤ), 1030, 1000, 1100, 1170, 2270, 3270, 1270, 1300] := fun m hm => by
    obtain ⟨k, hk, ⟨j, rfl⟩ | ⟨c, hc, j, rfl⟩⟩ := Ly.cov m hm
    · rw [Ws k hk]
      fin_cases j
      · right; simp
      · left; exact ⟨show (10000 : ℤ) ≤ 1050 * (q - 1) + 1030 by linarith, rfl⟩
      · right; simp
    · rw [Wr k hk c hc]; right; fin_cases j <;> simp
  have WW : ∀ m ∈ Sp, ∀ m' ∈ Sp, 0 < ∑ i ∈ Sp, wt i * vec m i ∧ ∑ i ∈ Sp, wt i * vec m i ≠ 2 * ∑ i ∈ Sp, wt i * vec m' i ∧
      ∑ i ∈ Sp, wt i * vec m i ≠ 3 * ∑ i ∈ Sp, wt i * vec m' i ∧ 2 * ∑ i ∈ Sp, wt i * vec m i ≠ 3 * ∑ i ∈ Sp, wt i * vec m' i := fun m hm m' hm' => by
    rcases WL m hm with ⟨a1, a2⟩ | a1 <;> rcases WL m' hm' with ⟨b1, b2⟩ | b1
    · refine ⟨by linarith, ?_, ?_, ?_⟩ <;> rw [b2.trans a2.symm] <;> intro e <;> linarith
    · have := (small_weights _ b1).1
      refine ⟨by linarith, ?_, ?_, ?_⟩ <;> intro e <;> linarith [this.1, this.2]
    · have := (small_weights _ a1).1
      refine ⟨by linarith [this.1], ?_, ?_, ?_⟩ <;> intro e <;> linarith [this.1, this.2]
    · exact ⟨by linarith [(small_weights _ a1).1.1], (small_weights _ a1).2 _ b1⟩
  have sites : Sites N Sp K Tg p o₁ o₂ x₀ vec wt :=
    { dNS := Ly.dNS, dNK := Ly.dNK, dNT := Ly.dNT, dSK := Ly.dSK, dST := Ly.dST, dKT := Ly.dKT, x0 := Ly.x0, vN := vN, vK := vK, vT := vT
      vS := fun m hm i hi => by
        obtain ⟨k, hk, ⟨j, rfl⟩ | ⟨c, hc, j, rfl⟩⟩ := Ly.cov m hm
        · rw [vs k hk]; exact svec_supp q (fun j e => hi (by rw [e]; exact (Ly.sr k hk j).1)) j
        · rw [vr k hk c hc]; exact rvec_supp (fun j e => hi (by rw [e]; exact (Ly.rr k hk c hc j).1)) j
      iS := fun m hm m' hm' e => by
        obtain ⟨k, hk, ⟨j, rfl⟩ | ⟨c, hc, j, rfl⟩⟩ := Ly.cov m hm
        · obtain ⟨F, F1, F2⟩ := G k none
          have e1 := F1 k hk j
          rw [if_pos ⟨rfl, rfl⟩, e] at e1
          have pos : (0:ℤ) < (![1050, 1050 * (q - 1) + 1030, 1030] : Fin 3 → ℤ) j := by
            fin_cases j <;> simp; linarith
          obtain ⟨k', hk', ⟨j', rfl⟩ | ⟨c', hc', j', rfl⟩⟩ := Ly.cov m' hm'
          · rw [F1 k' hk' j'] at e1
            split_ifs at e1 with h
            · obtain ⟨rfl, -⟩ := h
              have : j' = j := by
                fin_cases j <;> fin_cases j' <;> simp at e1 ⊢ <;> linarith
              rw [this]
            · linarith
          · rw [F2 k' hk' c' hc' j', if_neg fun h => by simp at h] at e1; linarith
        · obtain ⟨F, F1, F2⟩ := G k (some c)
          have e1 := F2 k hk c hc j
          rw [if_pos ⟨rfl, rfl⟩, e] at e1
          have pos : (0:ℤ) < (![1000, 1100, 1170, 2270, 3270, 1270, 1300] : Fin 7 → ℤ) j := by revert j; intro j _ _ _; fin_cases j <;> simp
          obtain ⟨k', hk', ⟨j', rfl⟩ | ⟨c', hc', j', rfl⟩⟩ := Ly.cov m' hm'
          · rw [F1 k' hk' j', if_neg fun h => by simp at h] at e1; linarith
          · rw [F2 k' hk' c' hc' j'] at e1
            split_ifs at e1 with h
            · obtain ⟨rfl, h⟩ := h
              obtain rfl := Option.some.inj h
              have : j' = j := by
                have key : ∀ a b : Fin 7, (![1000, 1100, 1170, 2270, 3270, 1270, 1300] : Fin 7 → ℤ) a =
                    (![1000, 1100, 1170, 2270, 3270, 1270, 1300] : Fin 7 → ℤ) b → a = b := by decide
                exact key _ _ e1
              rw [this]
            · linarith
      r0 := fun m hm => (WW m hm m hm).1
      r2 := fun m hm m' hm' => (WW m hm m' hm').2.1
      r3 := fun m hm m' hm' => (WW m hm m' hm').2.2.1
      r23 := fun m hm m' hm' => (WW m hm m' hm').2.2.2
      T1 := Ly.T1, pS := Ly.pS, pK := Ly.pK, oN := Ly.oN, oK := Ly.oK, oKi := Ly.oKi
      oT := fun m hm => by
        obtain ⟨a1, a2, a3⟩ := Ly.oT m hm
        exact ⟨a1 ▸ Ly.aTN, a2, fun e => a3 (e ▸ a1)⟩ }
  -- start values
  obtain ⟨α, hα⟩ : ∃ α : Fin n → ZMod q, ∀ i, α i = if i ∈ Sp then Sum.elim (fun _ => 1)
      (fun y => (![τ y.1, 2 * τ y.1, 2 * τ y.1, 0, 0, 0, -4 * τ y.1] : Fin 7 → ZMod q) y.2) (kd i).2 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : Fin n → ℤ, ∀ i, β i = if i ∈ Sp then Sum.elim (![9000, 13000, 0] : Fin 3 → ℤ)
      (fun y => (![400, 1000, 1700, 0, 0, 0, 5000] : Fin 7 → ℤ) y.2) (kd i).2 else if i = aT then 20000 else if i ∈ N then 1 else 70 := ⟨_, fun _ => rfl⟩
  have st := fun i => exists_start hL₁ (by omega : 0 < q) (by norm_num : 0 < 32767) h1 h2 h3 (α i) (β i)
  choose r r1 r2 r3 r4 r5 using st
  have r2' : ∀ i, r i < Mv := fun i => by have := r2 i; push_cast at this; rw [hMv]; exact this
  have M0 : 0 < Mv := (r1 x₀).trans (r2' x₀)
  have MY : (32767 : ℤ) ∣ Mv := by rw [hMv]; exact dvd_mul_left _ _
  have M8 : (8 * L₁ : ℤ) ∣ Mv := by rw [hMv, mul_assoc]; exact dvd_mul_right _ _
  have Mq : ((Mv : ℤ) : ZMod q) = 0 := by rw [hMv]; push_cast; rw [ZMod.natCast_self]; ring
  have Kx0 : (0 : ℤ) ≤ Kx := Nat.cast_nonneg _
  have MK : 0 ≤ Mv * Kx := mul_nonneg M0.le Kx0
  have V' : V = 2 * (Mv * Kx) + 2 * Mv := by rw [hV]; ring
  obtain ⟨sh, hsh⟩ : ∃ sh : Fin n → ℤ, ∀ i, sh i = if ∃ c, (kd i).2 = .inr (c, 1) then (Kx + 1 : ℤ) else 0 := ⟨_, fun _ => rfl⟩
  have sh0 : ∀ i, 0 ≤ Mv * sh i ∧ Mv * sh i ≤ Mv * Kx + Mv := fun i => by
    rw [hsh]; split_ifs
    · exact ⟨by rw [mul_add, mul_one]; linarith, by rw [mul_add, mul_one]⟩
    · rw [mul_zero]; exact ⟨le_rfl, by linarith⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin n → ℤ, ∀ i, ρ i = r i + Mv * sh i := ⟨_, fun _ => rfl⟩
  have ρ1 : ∀ i, 0 < ρ i ∧ ρ i + Mv * Kx < V := fun i => by
    have := r1 i; have := r2' i; have := sh0 i; rw [hρ, V']; constructor <;> linarith
  have ρ3 : ∀ i, (ρ i : ZMod q) = α i := fun i => by rw [hρ, Int.cast_add, Int.cast_mul, Mq, zero_mul, add_zero, r3]
  have ρ4 : ∀ i, (32767 : ℤ) ∣ ρ i - β i := fun i => by
    have := dvd_add (r4 i) (MY.mul_right (sh i)); rw [hρ]; convert this using 1; ring
  have ρ5 : ∀ i, (8 * L₁ : ℤ) ∣ ρ i - 4 * L₁ := fun i => by
    have := dvd_add (r5 i) (M8.mul_right (sh i)); rw [hρ]; convert this using 1; ring
  have big : ∀ k < K₀, ∀ c ∈ D2, ρ (ref c k 0) + Mv * Kx < ρ (ref c k 1) := fun k hk c hc => by
    have e0 : sh (ref c k 0) = 0 := by rw [hsh, (Ly.rr k hk c hc 0).2, if_neg]; rintro ⟨c', h⟩; simp at h
    have e1 : sh (ref c k 1) = Kx + 1 := by rw [hsh, (Ly.rr k hk c hc 1).2, if_pos ⟨c, rfl⟩]
    have := r2' (ref c k 0); have := r1 (ref c k 1)
    rw [hρ, hρ, e0, e1]; linarith
  -- sums
  have mV : ∀ {i}, i ∈ N ∪ Sp → i ∈ vars N Sp x₀ := fun h => mem_insert_of_mem h
  have SN : ∀ (F : Fin n → ℤ), ∀ m ∈ N, ∑ i ∈ vars N Sp x₀, vec m i * F i = F m := fun F m hm => by
    rw [vN m hm, sum_single_mul (mV (mem_union_left _ hm)), one_mul]
  have SK : ∀ (F : Fin n → ℤ), ∀ m ∈ K, ∑ i ∈ vars N Sp x₀, vec m i * F i = F x₀ := fun F m hm => by
    rw [vK m hm, sum_single_mul (I := vars N Sp x₀) (mem_insert_self _ _), one_mul]
  have ST : ∀ (F : Fin n → ℤ), ∀ m ∈ Tg, ∑ i ∈ vars N Sp x₀, vec m i * F i = 0 := fun F m hm => by simp [vT m hm]
  have Ss : ∀ (F : Fin n → ℤ), ∀ k < K₀, ∀ j, ∑ i ∈ vars N Sp x₀, vec (sur k j) i * F i = sval q (fun j => F (sur k j)) j := fun F k hk j => by
    rw [vs k hk, svec_sum q fun j => mV (mem_union_right _ (Ly.sr k hk j).1)]
  have Sr : ∀ (F : Fin n → ℤ), ∀ k < K₀, ∀ c ∈ D2, ∀ j, ∑ i ∈ vars N Sp x₀, vec (ref c k j) i * F i = rval (fun j => F (ref c k j)) j :=
    fun F k hk c hc j => by rw [vr k hk c hc, rvec_sum fun j => mV (mem_union_right _ (Ly.rr k hk c hc j).1)]
  -- residues of the sites
  have eN : ∀ m ∈ N, m ≠ aT → (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec m i * ρ i - 1 := fun m hm h => by
    have := ρ4 m; rw [hβ, if_neg fun h' => nNS h' hm, if_neg h, if_pos hm] at this; rw [SN ρ m hm]; exact this
  have eA : (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec aT i * ρ i - 20000 := by
    have := ρ4 aT; rw [hβ, if_neg fun h' => nNS h' Ly.aTN, if_pos rfl] at this; rw [SN ρ aT Ly.aTN]; exact this
  have eK : ∀ m ∈ K, (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec m i * ρ i - 70 := fun m hm => by
    have := ρ4 x₀
    rw [hβ, if_neg (nSK Ly.x0), if_neg fun h => nNK Ly.x0 (by rw [h]; exact Ly.aTN), if_neg (nNK Ly.x0)] at this; rw [SK ρ m hm]; exact this
  have eS : ∀ m ∈ Sp, ∃ e ∈ LS, (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec m i * ρ i - e := fun m hm => by
    obtain ⟨k, hk, ⟨j, rfl⟩ | ⟨c, hc, j, rfl⟩⟩ := Ly.cov m hm
    · have b := fun j => ρ4 (sur k j)
      simp only [hβ, if_pos (Ly.sr k hk _).1, (Ly.sr k hk _).2, Sum.elim_inl] at b
      have b0 : (32767 : ℤ) ∣ ρ (sur k 0) - 9000 := b 0
      have b1 : (32767 : ℤ) ∣ ρ (sur k 1) - 13000 := b 1
      have b2 : (32767 : ℤ) ∣ (q - 1) * ρ (sur k 0) := hqY.mul_right _
      rw [Ss ρ k hk]
      fin_cases j
      · exact ⟨-9000, by decide, by show (32767 : ℤ) ∣ -ρ (sur k 0) - -9000; omega⟩
      · exact ⟨13000, by decide, b1⟩
      · refine ⟨13000, by decide, ?_⟩
        show (32767 : ℤ) ∣ ρ (sur k 1) + (q - 1) * ρ (sur k 0) - 13000
        have := dvd_add b1 b2; convert this using 1; ring
    · have b := fun j => ρ4 (ref c k j)
      simp only [hβ, if_pos (Ly.rr k hk c hc _).1, (Ly.rr k hk c hc _).2, Sum.elim_inr] at b
      have b0 : (32767 : ℤ) ∣ ρ (ref c k 0) - 400 := b 0
      have b1 : (32767 : ℤ) ∣ ρ (ref c k 1) - 1000 := b 1
      have b2 : (32767 : ℤ) ∣ ρ (ref c k 2) - 1700 := b 2
      have b6 : (32767 : ℤ) ∣ ρ (ref c k 6) - 5000 := b 6
      rw [Sr ρ k hk c hc]
      fin_cases j
      · exact ⟨-400, by decide, by show (32767 : ℤ) ∣ -ρ (ref c k 0) - -400; omega⟩
      · exact ⟨1000, by decide, b1⟩
      · exact ⟨1700, by decide, b2⟩
      · exact ⟨2700, by decide, by show (32767 : ℤ) ∣ ρ (ref c k 1) + ρ (ref c k 2) - 2700; omega⟩
      · exact ⟨2300, by decide, by show (32767 : ℤ) ∣ ρ (ref c k 1) + ρ (ref c k 2) - ρ (ref c k 0) - 2300; omega⟩
      · exact ⟨3100, by decide, by show (32767 : ℤ) ∣ ρ (ref c k 1) + ρ (ref c k 2) + ρ (ref c k 0) - 3100; omega⟩
      · exact ⟨5000, by decide, b6⟩
  have eO : ∀ m ∈ N ∪ Sp, ∃ e ∈ (1 : ℤ) :: 20000 :: LS, (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec m i * ρ i - e ∧ (e = 20000 → m = aT) := fun m hm => by
    rcases mem_union.1 hm with h | h
    · by_cases ha : m = aT
      · exact ⟨20000, by simp, ha ▸ eA, fun _ => ha⟩
      · exact ⟨1, by simp, eN m h ha, fun e => by norm_num at e⟩
    · obtain ⟨e, he, h'⟩ := eS m h
      exact ⟨e, by simp [he], h', fun e' => absurd (e' ▸ he) (by decide : (20000 : ℤ) ∉ LS)⟩
  have eX : ∀ s ∈ N ∪ Sp ∪ K, ∃ e ∈ LX, (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec s i * ρ i - e ∧ (e = 20000 → s = aT) := fun s hs => by
    rcases mem_union.1 hs with h | h
    · obtain ⟨e, he, h1, h2⟩ := eO s h
      refine ⟨e, ?_, h1, h2⟩
      have : ∀ e ∈ (1 : ℤ) :: 20000 :: LS, e ∈ LX := by decide
      exact this e he
    · exact ⟨70, by decide, eK s h, fun e => by norm_num at e⟩
  have fin : ∀ S c : ℤ, (32767 : ℤ) ∣ S - c → Clear c → ¬ (32767 : ℤ) ∣ S ∧ ∀ s ∈ N ∪ Sp ∪ K,
      ¬ (32767 : ℤ) ∣ S - ∑ i ∈ vars N Sp x₀, vec s i * ρ i ∧ ¬ (32767 : ℤ) ∣ S + ∑ i ∈ vars N Sp x₀, vec s i * ρ i := fun S c hS hc => by
    refine ⟨fun h => hc.1 (by omega), fun s hs => ?_⟩
    obtain ⟨e, he, h1, -⟩ := eX s hs
    obtain ⟨h2, h3⟩ := hc.2 e he
    exact ⟨fun h => h2 (by omega), fun h => h3 (by omega)⟩
  have cv1 : ∀ m, ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 1 i * ρ i = ∑ i ∈ vars N Sp x₀, vec m i * ρ i + ∑ i ∈ vars N Sp x₀, vec (o₁ m) i * ρ i :=
    fun m => by simp [cv, add_mul, sum_add_distrib]
  have cv2 : ∀ m, ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 2 i * ρ i = ∑ i ∈ vars N Sp x₀, vec m i * ρ i + ∑ i ∈ vars N Sp x₀, vec (o₁ m) i * ρ i +
      ∑ i ∈ vars N Sp x₀, vec (o₂ m) i * ρ i := fun m => by simp [cv, add_mul, sum_add_distrib]
  have cv3 : ∀ m, ∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 3 i * ρ i = ∑ i ∈ vars N Sp x₀, vec m i * ρ i + ∑ i ∈ vars N Sp x₀, vec (o₁ m) i * ρ i +
      ∑ i ∈ vars N Sp x₀, vec (o₂ m) i * ρ i + ∑ i ∈ vars N Sp x₀, vec x₀ i * ρ i := fun m => by simp [cv, add_mul, sum_add_distrib]
  have e70 := eK x₀ Ly.x0
  choose Yr y1 y2 using fun m => hsum ((M₀ * η m - ∑ i ∈ vars N Sp x₀, vec m i * ρ i : ℤ) : ZMod q)
  -- batches of the sites
  obtain ⟨ow, how⟩ : ∃ ow : Fin n → ℕ × Option (Option (ZMod q)), ∀ m, ow m = if m ∈ N then
      (if h : ∃ k < K₀, nor k = m then (h.choose, none) else (K₀, none)) else
      ((kd m).1, Sum.elim (fun _ => some none) (fun y => some (some y.1)) (kd m).2) := ⟨_, fun _ => rfl⟩
  have ba : Batches N Sp vec ρ K₀ D2 τ ref nor sur ow (Mv * Kx) V :=
    { refS := fun k hk c hc j => by
        obtain ⟨a1, a2⟩ := Ly.rr k hk c hc j
        exact ⟨a1, by rw [how, if_neg (nNS a1), a2]; rfl⟩
      norN := fun k hk => by
        have h : ∃ k' < K₀, nor k' = nor k := ⟨k, hk, rfl⟩
        refine ⟨Ly.nr k hk, ?_⟩
        rw [how, if_pos (Ly.nr k hk), dif_pos h, Ly.ni _ h.choose_spec.1 k hk h.choose_spec.2]
      surS := fun k hk j => by
        obtain ⟨a1, a2⟩ := Ly.sr k hk j
        exact ⟨a1, by rw [how, if_neg (nNS a1), a2]; rfl⟩
      r0 := fun k hk c hc => vr k hk c hc 0, r1 := fun k hk c hc => vr k hk c hc 1, r2 := fun k hk c hc => vr k hk c hc 2
      r3 := fun k hk c hc => vr k hk c hc 3, r4 := fun k hk c hc => vr k hk c hc 4, r5 := fun k hk c hc => vr k hk c hc 5
      r6 := fun k hk c hc => vr k hk c hc 6, s0 := fun k hk => vs k hk 0, s1 := fun k hk => vs k hk 1, s2 := fun k hk => vs k hk 2
      nv := fun k hk => vN _ (Ly.nr k hk)
      c0 := fun k hk c hc => by
        have a := fun j => (ρ3 (ref c k j)).trans (hα _)
        simp only [if_pos (Ly.rr k hk c hc _).1, (Ly.rr k hk c hc _).2, Sum.elim_inr] at a
        exact ⟨a 0, a 1, a 2, a 6⟩
      c1 := fun k hk => by
        have a := fun j => (ρ3 (sur k j)).trans (hα _)
        simp only [if_pos (Ly.sr k hk _).1, (Ly.sr k hk _).2, Sum.elim_inl] at a
        exact ⟨by rw [ρ3, hα, if_neg fun h => nNS h (Ly.nr k hk)], a 1, a 0⟩
      pos := fun i _ => ⟨(ρ1 i).1, (ρ1 i).2.le⟩
      big := big }
  refine ⟨vec, wt, ρ, ow, Yr, sites, ba, fun m hm h => ?_, fun m hm => by rw [how, if_neg (nNS hm)], fun i => ?_, y1, y2, fun m hm => ?_, fun m hm k k1 k3 => ?_,
    fun x hx m hm => ?_⟩
  · rw [how, if_pos hm, dif_neg fun ⟨k, hk, e⟩ => h k hk e]
  · have := dvd_add ((Dvd.intro_left 2 (by ring) : (4 * L₁ : ℤ) ∣ 8 * L₁).trans (ρ5 i)) (dvd_refl (4 * L₁ : ℤ))
    rwa [sub_add_cancel] at this
  · obtain ⟨e, he, h1, -⟩ := eX m hm
    have : ∀ e ∈ LX, ¬ (32767 : ℤ) ∣ e := by decide
    exact fun h => this e he (by omega)
  · rw [union_assoc, mem_union] at hm
    rcases hm with hm | hm
    · obtain ⟨o1, o2⟩ := Ly.oN m hm
      obtain ⟨e, he, h1, -⟩ := eO m hm
      obtain ⟨c1, c2, c3⟩ := clear_own e he
      interval_cases k
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 1 i * ρ i) _ (by rw [cv1, o1]; omega) c1
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 2 i * ρ i) _ (by rw [cv2, o1, o2]; omega) c2
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 3 i * ρ i) _ (by rw [cv3, o1, o2]; omega) c3
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
    rcases mem_union.1 hm with hm | hm
    · obtain ⟨o1, o2⟩ := Ly.oK m hm
      have em := eK m hm
      obtain ⟨e, he, h1⟩ : ∃ e ∈ [(1 : ℤ), 20000], (32767 : ℤ) ∣ ∑ i ∈ vars N Sp x₀, vec (o₁ m) i * ρ i - e := by
        by_cases ha : o₁ m = aT
        · exact ⟨20000, by simp, ha ▸ eA⟩
        · exact ⟨1, by simp, eN _ o1 ha⟩
      obtain ⟨c1, c2, c3⟩ := clear_conv e he
      interval_cases k
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 1 i * ρ i) _ (by rw [cv1]; omega) c1
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 2 i * ρ i) _ (by rw [cv2, o2]; omega) c2
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 3 i * ρ i) _ (by rw [cv3, o2]; omega) c3
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
    · obtain ⟨o1, o2, o3⟩ := Ly.oT m hm
      have em := ST ρ m hm
      have e2 := eN _ o2 o3
      obtain ⟨c1, c2, c3, c4⟩ := clear_tag
      interval_cases k
      · rw [cv1, em, o1, zero_add]
        refine ⟨fun h => c3 (by omega), fun s hs => ?_⟩
        obtain ⟨e, he, h1, h2⟩ := eX s hs
        obtain ⟨h3, h4⟩ := c4 e he
        exact ⟨fun h h' => h3 (fun e' => h hm rfl (h2 e')) (by omega), fun h' => h4 (by omega)⟩
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 2 i * ρ i) _ (by rw [cv2, em, o1]; omega) c1
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
      · obtain ⟨a1, a2⟩ := fin (∑ i ∈ vars N Sp x₀, cv vec o₁ o₂ x₀ m 3 i * ρ i) _ (by rw [cv3, em, o1]; omega) c2
        exact ⟨a1, fun s hs => ⟨fun _ => (a2 s hs).1, (a2 s hs).2⟩⟩
  · -- sizes and signs
    have xF : ∀ i ∈ vars N Sp x₀, 0 < x i ∧ x i ≤ V ∧ (8 * L₁ : ℤ) ∣ x i - 4 * L₁ := fun i hi => by
      obtain ⟨k, hk, e⟩ := hx i hi
      have h1 : Mv * k ≤ Mv * Kx := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) M0.le
      have h2 : 0 ≤ Mv * k := mul_nonneg M0.le (Nat.cast_nonneg _)
      have := ρ1 i
      refine ⟨by linarith, by linarith, ?_⟩
      have := dvd_add (ρ5 i) (M8.mul_right k); rw [e]; convert this using 1; ring
    have ndv : ∀ y : ℤ, (8 * L₁ : ℤ) ∣ y - 4 * L₁ → ¬ (8 * L₁ : ℤ) ∣ y := fun y h h' => by
      have := (dvd_sub_right h').1 h
      have := Int.le_of_dvd (by linarith) this; linarith
    have V0 : 0 < V := by rw [V']; linarith
    have qV : 16 * V ≤ q * V := mul_le_mul_of_nonneg_right q16 V0.le
    have A0 : 0 ≤ M₀ * Hm := mul_nonneg hM₀.le (Nat.cast_nonneg _)
    have S' : S₀ = M₀ * Hm + q * V + 2 * V := by rw [hS]; ring
    rcases mem_union.1 hm with hm' | hm'
    · rw [hη0 m fun h => (mem_union.1 hm').elim (nNK h) (nSK h), Nat.cast_zero, mul_zero, zero_sub]
      rcases mem_union.1 hm' with h | h
      · obtain ⟨a1, a2, a3⟩ := xF m (mV hm')
        rw [SN x m h, abs_neg, abs_of_pos a1]
        exact ⟨by linarith, fun h => by linarith, fun _ => by linarith⟩
      · obtain ⟨k, hk, ⟨j, rfl⟩ | ⟨c, hc, j, rfl⟩⟩ := Ly.cov m h
        · have b := fun j => xF (sur k j) (mV (mem_union_right _ (Ly.sr k hk j).1))
          have kj := (Ly.sr k hk j).2
          have q1 : (q - 1) * x (sur k 0) ≤ (q - 1) * V := mul_le_mul_of_nonneg_left (b 0).2.1 (by linarith)
          have q2 : 0 < (q - 1) * x (sur k 0) := mul_pos (by linarith) (b 0).1
          rw [Ss x k hk, kj]
          have b0 := b 0; have b1 := b 1
          fin_cases j
          · show |-(-x (sur k 0))| ≤ S₀ ∧ (0 < -(-x (sur k 0)) → ¬ (8 * L₁ : ℤ) ∣ -(-x (sur k 0))) ∧ _
            rw [neg_neg, abs_of_pos b0.1]
            exact ⟨by linarith, fun _ => ndv _ b0.2.2, fun h' => (h'.elim (fun h' => nNS h h') fun h' => h'.2.1 rfl).elim⟩
          · show |-x (sur k 1)| ≤ S₀ ∧ (0 < -x (sur k 1) → ¬ (8 * L₁ : ℤ) ∣ -x (sur k 1)) ∧ _
            rw [abs_neg, abs_of_pos b1.1]
            exact ⟨by linarith, fun h => by linarith, fun _ => by show -x (sur k 1) < 0; linarith⟩
          · show |-(x (sur k 1) + (q - 1) * x (sur k 0))| ≤ S₀ ∧ (0 < -(x (sur k 1) + (q - 1) * x (sur k 0)) →
              ¬ (8 * L₁ : ℤ) ∣ -(x (sur k 1) + (q - 1) * x (sur k 0))) ∧ _
            rw [abs_neg, abs_of_pos (by linarith)]
            exact ⟨by linarith, fun h => by linarith, fun _ => by show -(x (sur k 1) + (q - 1) * x (sur k 0)) < 0; linarith⟩
        · have b := fun j => xF (ref c k j) (mV (mem_union_right _ (Ly.rr k hk c hc j).1))
          have kj := (Ly.rr k hk c hc j).2
          have b0 := b 0; have b1 := b 1; have b2 := b 2; have b6 := b 6
          have b3 : x (ref c k 0) < x (ref c k 1) := by
            obtain ⟨i0, h0, e0⟩ := hx _ (mV (mem_union_right _ (Ly.rr k hk c hc 0).1))
            obtain ⟨i1, h1, e1⟩ := hx _ (mV (mem_union_right _ (Ly.rr k hk c hc 1).1))
            have h2 : Mv * i0 ≤ Mv * Kx := mul_le_mul_of_nonneg_left (by exact_mod_cast h0) M0.le
            have h3 : 0 ≤ Mv * i1 := mul_nonneg M0.le (Nat.cast_nonneg _)
            have := big k hk c hc; linarith
          rw [Sr x k hk c hc, kj]
          have hi : ∀ y : ℤ, 0 < y → y ≤ 3 * V → |-y| ≤ S₀ ∧ (0 < -y → ¬ (8 * L₁ : ℤ) ∣ -y) ∧ -y < 0 := fun y h1 h2 => by
            rw [abs_neg, abs_of_pos h1]; exact ⟨by linarith, fun h => by linarith, by linarith⟩
          fin_cases j
          · show |-(-x (ref c k 0))| ≤ S₀ ∧ (0 < -(-x (ref c k 0)) → ¬ (8 * L₁ : ℤ) ∣ -(-x (ref c k 0))) ∧ _
            rw [neg_neg, abs_of_pos b0.1]
            exact ⟨by linarith, fun _ => ndv _ b0.2.2, fun h' => (h'.elim (fun h' => nNS h h') fun h' => h'.2.2 c rfl).elim⟩
          · obtain ⟨a1, a2, a3⟩ := hi (x (ref c k 1)) (by linarith) (by linarith); exact ⟨a1, a2, fun _ => a3⟩
          · obtain ⟨a1, a2, a3⟩ := hi (x (ref c k 2)) (by linarith) (by linarith); exact ⟨a1, a2, fun _ => a3⟩
          · obtain ⟨a1, a2, a3⟩ := hi (x (ref c k 1) + x (ref c k 2)) (by linarith) (by linarith); exact ⟨a1, a2, fun _ => a3⟩
          · obtain ⟨a1, a2, a3⟩ := hi (x (ref c k 1) + x (ref c k 2) - x (ref c k 0)) (by linarith) (by linarith); exact ⟨a1, a2, fun _ => a3⟩
          · obtain ⟨a1, a2, a3⟩ := hi (x (ref c k 1) + x (ref c k 2) + x (ref c k 0)) (by linarith) (by linarith); exact ⟨a1, a2, fun _ => a3⟩
          · obtain ⟨a1, a2, a3⟩ := hi (x (ref c k 6)) (by linarith) (by linarith); exact ⟨a1, a2, fun _ => a3⟩
    · obtain ⟨a1, a2, a3⟩ := xF x₀ (mem_insert_self _ _)
      have h1 : M₀ * η m ≤ M₀ * Hm := mul_le_mul_of_nonneg_left (by exact_mod_cast hηm m) hM₀.le
      have h2 : 0 ≤ M₀ * η m := mul_nonneg hM₀.le (Nat.cast_nonneg _)
      rw [SK x m hm']
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, fun _ h => ndv _ a3 ((dvd_sub_right (h8.mul_right _)).1 h), fun h => ?_⟩
      exact (h.elim (fun h => nNK hm' h) fun h => nSK hm' h.1).elim

end LargeTrees.ManyLeaves
