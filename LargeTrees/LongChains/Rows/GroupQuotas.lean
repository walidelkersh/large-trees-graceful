import Mathlib

/-! Classes 3 and 4 (`paper.tex`, Lemma `groups`): sizes and quotas of the groups. -/

namespace LargeTrees.LongChains
open Finset

private lemma sum_fin_ite_lt {α : Type*} [AddCommMonoid α] (n r : ℕ) (hr : r ≤ n) (c : α) :
    (∑ i : Fin n, if (i : ℕ) < r then c else 0) = r • c := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < r then c else 0) n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range r, (if x < r then c else 0) = r • c := by
    calc
      ∑ x ∈ Finset.range r, (if x < r then c else 0) = ∑ _x ∈ Finset.range r, c :=
        Finset.sum_congr rfl fun x hx => if_pos (Finset.mem_range.1 hx)
      _ = r • c := by rw [Finset.sum_const, Finset.card_range]
  have h2 : ∑ x ∈ Finset.range m, (if r + x < r then c else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => if_neg (by omega)
  rw [h1, h2, add_zero]

/-- An interior of `S` vertices with `j` reserved ones splits into `⌊S/(T+1)⌋` groups of sizes in `[T, 3T]`. -/
theorem split_sizes {T S j : ℕ} (hT : 1 ≤ T) (hj : j + 1 ≤ S / (T + 1)) :
    ∃ a : Fin (S / (T + 1)) → ℕ, ∑ i, a i = S - j ∧ ∀ i, T ≤ a i ∧ a i ≤ 3 * T := by
  set g : ℕ := S / (T + 1)
  have hj' : j + 1 ≤ g := hj
  have hg : 1 ≤ g := by omega
  have hdiv : (T + 1) * g + S % (T + 1) = S := Nat.div_add_mod S (T + 1)
  have hmod : S % (T + 1) < T + 1 := Nat.mod_lt S (by omega)
  have hS_low : g * T + g ≤ S := by
    have : (T + 1) * g = g * T + g := by ring
    omega
  have hS_high : S ≤ g * T + g + T := by
    have : (T + 1) * g = g * T + g := by ring
    omega
  have hgT1 : g ≤ g * T := (mul_one g).symm.trans_le (Nat.mul_le_mul (le_refl g) hT)
  have hgT2 : T ≤ g * T := (one_mul T).symm.trans_le (Nat.mul_le_mul hg (le_refl T))
  set M : ℕ := S - j
  have hM_low : g * T < M := by
    dsimp [M]
    omega
  have hM_high : M ≤ 3 * (g * T) := by
    dsimp [M]
    omega
  set q : ℕ := M / g
  set r : ℕ := M % g
  have hMdiv : g * q + r = M := Nat.div_add_mod M g
  have hrlt : r < g := Nat.mod_lt M (by omega)
  refine ⟨fun i => if (i : ℕ) < r then q + 1 else q, ?_, fun i => ?_⟩
  · have hite : ∀ i : Fin g,
        (if (i : ℕ) < r then q + 1 else q) = q + (if (i : ℕ) < r then 1 else 0) := fun i => by
      split_ifs <;> ring
    change ∑ i : Fin g, (if (i : ℕ) < r then q + 1 else q) = M
    rw [Finset.sum_congr rfl fun i _ => hite i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, sum_fin_ite_lt g r hrlt.le (1 : ℕ), Nat.nsmul_eq_mul,
      Nat.nsmul_eq_mul, mul_one]
    exact hMdiv
  · have hTq : T ≤ q := by
      by_contra hlt
      have hmul : g * (q + 1) ≤ g * T := Nat.mul_le_mul (le_refl g) (by omega)
      have hmul' : g * (q + 1) = g * q + g := by ring
      omega
    dsimp only
    split_ifs with hir
    · refine ⟨by omega, ?_⟩
      by_contra hlt
      have hmul : g * (3 * T) ≤ g * q := Nat.mul_le_mul (le_refl g) (by omega)
      have hmul' : g * (3 * T) = 3 * (g * T) := by ring
      omega
    · refine ⟨hTq, ?_⟩
      by_contra hlt
      have hmul : g * (3 * T + 1) ≤ g * q := Nat.mul_le_mul (le_refl g) (by omega)
      have hmul' : g * (3 * T + 1) = 3 * (g * T) + g := by ring
      omega

/-- Quotas: integers `k i ≡ S i (mod 2)` with the prescribed sum, each within `3` of `S i / D`. -/
theorem quotas {ι : Type*} [Fintype ι] (S : ι → ℤ) {D k₀ : ℤ}
    (h0 : (k₀ : ℝ) ≤ ∑ i, (S i : ℝ) / D) (h1 : ∑ i, (S i : ℝ) / D - k₀ < Fintype.card ι)
    (hp : Even (k₀ - ∑ i, S i)) :
    ∃ k : ι → ℤ, ∑ i, k i = k₀ ∧ (∀ i, Even (k i - S i)) ∧ ∀ i, |(k i : ℝ) - S i / D| < 3 := by
  have hGR : (0 : ℝ) < Fintype.card ι := by linarith
  set G : ℕ := Fintype.card ι
  have hG : 0 < G := by exact_mod_cast hGR
  have hG0 : (Fintype.card ι : ℝ) ≠ 0 := hGR.ne'
  have hne : (Finset.univ : Finset ι).Nonempty := by
    rw [← Finset.card_pos, Finset.card_univ]
    exact hG
  let δ : ℝ := (∑ i, (S i : ℝ) / D - k₀) / G
  have hnum : 0 ≤ ∑ i, (S i : ℝ) / D - k₀ := by linarith
  have hδ0 : 0 ≤ δ := div_nonneg hnum hGR.le
  have h1' : ∑ i, (S i : ℝ) / D - k₀ < G := h1
  have hδ1 : δ < 1 := (div_lt_one (hGR : (0 : ℝ) < G)).2 h1'
  let q : ι → ℝ := fun i => (S i : ℝ) / D - δ
  let f : ι → ℤ := fun i => S i + 2 * ⌊(q i - S i) / 2⌋
  have hf_even : ∀ i, Even (f i - S i) := fun i => ⟨⌊(q i - S i) / 2⌋, by dsimp [f]; ring⟩
  have hf_le : ∀ i, (f i : ℝ) ≤ q i := fun i => by
    have hfl : (⌊(q i - S i) / 2⌋ : ℝ) ≤ (q i - S i) / 2 := Int.floor_le _
    dsimp [f]
    push_cast
    linarith
  have hlt_f : ∀ i, q i < (f i : ℝ) + 2 := fun i => by
    have hfl : (q i - S i) / 2 < (⌊(q i - S i) / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp [f]
    push_cast
    linarith
  have hq_sum : ∑ i, q i = k₀ := by
    have hGδ : (Fintype.card ι : ℝ) * δ = ∑ i, (S i : ℝ) / D - k₀ := by
      dsimp [δ]
      exact mul_div_cancel₀ _ hG0
    simp_rw [q, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hf_sum_le : ∑ i, f i ≤ k₀ := by
    have hleR : ((∑ i, f i : ℤ) : ℝ) ≤ (k₀ : ℝ) := by
      push_cast
      calc
        ∑ i, (f i : ℝ) ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => hf_le i
        _ = k₀ := hq_sum
    exact_mod_cast hleR
  have hk_lt_sum : k₀ < ∑ i, f i + 2 * (G : ℤ) := by
    have hltR : (k₀ : ℝ) < ((∑ i, f i + 2 * (G : ℤ) : ℤ) : ℝ) := by
      push_cast
      calc
        (k₀ : ℝ) = ∑ i, q i := hq_sum.symm
        _ < ∑ i, ((f i : ℝ) + 2) := Finset.sum_lt_sum_of_nonempty hne fun i _ => hlt_f i
        _ = ∑ i, (f i : ℝ) + 2 * (G : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact_mod_cast hltR
  have hf_sum_eq : ∑ i, f i = ∑ i, S i + 2 * ∑ i, ⌊(q i - S i) / 2⌋ := by
    simp_rw [f, Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨u, hu⟩ := hp
  let m : ℤ := u - ∑ i, ⌊(q i - S i) / 2⌋
  have hd : k₀ - ∑ i, f i = 2 * m := by
    dsimp [m]
    linarith
  have hm0 : 0 ≤ m := by omega
  have hmG : m < (G : ℤ) := by omega
  set r : ℕ := m.toNat
  have hrZ : (r : ℤ) = m := Int.toNat_of_nonneg hm0
  have hr_le : r ≤ G := by exact_mod_cast (by omega : (r : ℤ) ≤ (G : ℤ))
  let e : ι ≃ Fin G := Fintype.equivFin ι
  refine ⟨fun i => if (e i : ℕ) < r then f i + 2 else f i, ?_, fun i => ?_, fun i => ?_⟩
  · have hite : ∀ i : ι,
        (if (e i : ℕ) < r then f i + 2 else f i) = f i + (if (e i : ℕ) < r then (2 : ℤ) else 0) :=
      fun i => by split_ifs <;> ring
    have heq : (∑ i : ι, if (e i : ℕ) < r then (2 : ℤ) else 0) =
        ∑ j : Fin G, if (j : ℕ) < r then (2 : ℤ) else 0 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [Finset.sum_congr rfl fun i _ => hite i, Finset.sum_add_distrib, heq,
      sum_fin_ite_lt G r hr_le (2 : ℤ), nsmul_eq_mul, hrZ]
    linarith
  · dsimp only
    split_ifs
    · refine ⟨⌊(q i - S i) / 2⌋ + 1, ?_⟩
      dsimp [f]
      ring
    · exact hf_even i
  · have hfi1 : (f i : ℝ) ≤ q i := hf_le i
    have hfi2 : q i < (f i : ℝ) + 2 := hlt_f i
    have hq : q i = (S i : ℝ) / D - δ := rfl
    have hδ1 : δ < 1 := by assumption
    dsimp only
    clear_value q f δ
    split_ifs
    · rw [abs_lt]
      push_cast
      constructor <;> linarith
    · rw [abs_lt]
      constructor <;> linarith

end LargeTrees.LongChains
