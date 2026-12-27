import LargeTrees.BoundedSkeleton.LayerZero

/-!
# Exact allocation (Younso, `fixed.tex`, "Exact allocation", second and third paragraphs)

Layer `j ≥ 1` carries the returning path `j - 1` of layer zero, whose strands sit at residues `j` and
`2a + 1 - j`. As in the switch table, group `g` (`1 ≤ g`, `2g < p`) holds the layers
`g, p+g, 2p+g, 2p-g, p-g` (strands `0, …, 4`, unit changes `1, -1, -1, 1, 0`). Group `x + 1` with
`x = 12b + 6d + r` (`r < 6`) is reserved for the boundary between chains `b` and `b + 1`: strand `0`
goes to the receiver `b + d`, the other four to the donor `b + 1 - d`.

`greedy` assigns the free layers by thresholds so that every partial deficit lies in `[-6n, 6n]`
(this replaces the paper's rounding of `(D ∑ T_h / T - 1) / 2`); `switches` moves each partial deficit
across its boundary with six groups of capacity `n`. Together: `alloc`.
-/

open Finset

namespace LargeTrees.BoundedSkeleton

theorem dm {p q r : ℕ} (hr : r < p) : (p * q + r) / p = q ∧ (p * q + r) % p = r :=
  (Nat.div_mod_unique (by omega)).2 ⟨by ring, hr⟩

/-- Group of layer `j` (`0` for none). -/
def grp (p j : ℕ) : ℕ := if 2 * (j % p) < p then j % p else p - j % p

/-- Strand of layer `j` in its group. -/
def idx (p j : ℕ) : ℕ := if 2 * (j % p) < p then j / p else 4 - j / p

/-- Layer of strand `i` of group `g`. -/
def lay (p g i : ℕ) : ℕ := if i < 3 then p * i + g else p * (4 - i) + (p - g)

theorem lay_spec {a p g i : ℕ} (hp : 2 * a + 1 = 5 * p) (hg : 1 ≤ g) (hgp : 2 * g < p)
    (hi : i < 5) :
    1 ≤ lay p g i ∧ lay p g i ≤ a ∧ grp p (lay p g i) = g ∧ idx p (lay p g i) = i := by
  rcases Nat.lt_or_ge i 3 with h3 | h3
  · have hl : lay p g i = p * i + g := if_pos h3
    obtain ⟨h1, h2⟩ := dm (q := i) (show g < p by omega)
    rw [hl]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · interval_cases i <;> omega
    · rw [grp, h2, if_pos hgp]
    · rw [idx, h2, h1, if_pos hgp]
  · have hl : lay p g i = p * (4 - i) + (p - g) := if_neg (by omega)
    obtain ⟨h1, h2⟩ := dm (q := 4 - i) (show p - g < p by omega)
    rw [hl]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · interval_cases i <;> omega
    · rw [grp, h2, if_neg (by omega)]; omega
    · rw [idx, h2, h1, if_neg (by omega)]; omega

theorem grp_spec {a p j : ℕ} (hp : 2 * a + 1 = 5 * p) (hj : j ≤ a) :
    2 * grp p j < p ∧ idx p j < 5 ∧ lay p (grp p j) (idx p j) = j := by
  have hp0 : 0 < p := by omega
  have hdm := Nat.div_add_mod j p
  have hr := Nat.mod_lt j hp0
  have hq : j / p < 3 := (Nat.div_lt_iff_lt_mul hp0).2 (by omega)
  unfold grp idx at *
  generalize j / p = q at *
  generalize j % p = r at *
  by_cases hc : 2 * r < p
  · rw [if_pos hc]
    rw [if_pos hc, lay, if_pos (by omega)]
    exact ⟨hc, by omega, hdm⟩
  · rw [if_neg hc]
    rw [if_neg hc]
    interval_cases q
    · refine ⟨by omega, by omega, ?_⟩
      rw [lay, if_neg (by omega)]; omega
    · refine ⟨by omega, by omega, ?_⟩
      rw [lay, if_neg (by omega)]; omega
    · omega

/-- Switch units of layer `j ≥ 1` (returning path `j - 1`). -/
def sv (a p : ℕ) (κ : ℕ → ℕ) (j : ℕ) : ℤ := if j = 0 then 0 else V p κ j + V p κ (2 * a + 1 - j)

theorem sv_eq {a p : ℕ} (hp : 2 * a + 1 = 5 * p) (κ : ℕ → ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ a) :
    sv a p κ j = if 1 ≤ grp p j then (κ (grp p j) : ℤ) * unit (idx p j) else 0 := by
  have hp0 : 0 < p := by omega
  have hdm := Nat.div_add_mod j p
  have hr := Nat.mod_lt j hp0
  have hq : j / p < 3 := (Nat.div_lt_iff_lt_mul hp0).2 (by omega)
  rw [sv, if_neg (by omega), V, V, grp, idx, show 2 * a + 1 - j = 5 * p - j by omega]
  generalize j / p = q at *
  generalize j % p = r at *
  by_cases hr0 : r = 0
  · subst hr0
    have e : 5 * p - j = p * (5 - q) + 0 := by interval_cases q <;> omega
    obtain ⟨-, h2⟩ := dm (q := 5 - q) hp0
    rw [e, h2]
    simp [hp0]
  · have e : 5 * p - j = p * (4 - q) + (p - r) := by interval_cases q <;> omega
    obtain ⟨h1, h2⟩ := dm (q := 4 - q) (show p - r < p by omega)
    rw [e, h1, h2]
    split_ifs <;> first | ring1 | (exfalso; omega)

theorem sum_layers {a p G : ℕ} (hp : 2 * a + 1 = 5 * p) (hG : 2 * G < p) (F : ℕ → ℕ → ℤ) :
    ∑ j ∈ range (a + 1), (if 1 ≤ j ∧ 1 ≤ grp p j ∧ grp p j ≤ G then F (grp p j) (idx p j) else 0) =
      ∑ x ∈ range G, ∑ i ∈ range 5, F (x + 1) i := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun j => (grp p j - 1, idx p j)) (fun x => lay p (x.1 + 1) x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hj
    obtain ⟨h2, h5, -⟩ := grp_spec (j := j) hp (by omega)
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_coe]
    omega
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_coe] at hx
    obtain ⟨h1, h2, h3, -⟩ := lay_spec hp (g := x.1 + 1) (by omega) (by omega) hx.2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe, h3]
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hj
    obtain ⟨-, -, h⟩ := grp_spec (j := j) hp (by omega)
    simp only [Nat.sub_add_cancel hj.2.2.1]
    exact h
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_coe] at hx
    obtain ⟨-, -, h3, h4⟩ := lay_spec hp (g := x.1 + 1) (by omega) (by omega) hx.2
    simp only [h3, h4, Nat.add_sub_cancel]
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hj
    simp only [Nat.sub_add_cancel hj.2.2.1]

theorem sum_range_blocks (f : ℕ → ℤ) (c : ℕ) : ∀ K : ℕ,
    ∑ x ∈ range (c * K), f x = ∑ b ∈ range K, ∑ y ∈ range c, f (c * b + y)
  | 0 => by simp
  | K + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_add, sum_range_blocks f c K, Finset.sum_range_succ]

/-- Part `r` (of six) of the transfer `S` in direction `d`. -/
def part (n : ℕ) (S : ℤ) (d r : ℕ) : ℕ :=
  if d = 0 then min n (S - r * n).toNat else min n (-S - r * n).toNat

theorem part_le (n : ℕ) (S : ℤ) (d r : ℕ) : part n S d r ≤ n := by
  unfold part; split_ifs <;> omega

theorem part_tel (n : ℕ) (x : ℤ) (r : ℕ) :
    ((min n (x - r * n).toNat : ℕ) : ℤ) =
      ((x - r * n).toNat : ℤ) - ((x - (r + 1 : ℕ) * n).toNat : ℤ) := by
  rw [show x - ((r + 1 : ℕ) : ℤ) * n = (x - r * n) - n by push_cast; ring]
  generalize x - r * n = y
  push_cast
  omega

theorem part_sum6 (n : ℕ) (x : ℤ) (h : x ≤ 6 * n) :
    ∑ r ∈ range 6, ((min n (x - r * n).toNat : ℕ) : ℤ) = x.toNat := by
  rw [Finset.sum_congr rfl fun r _ => part_tel n x r,
    Finset.sum_range_sub' (fun r : ℕ => (((x - (r : ℤ) * n).toNat : ℕ) : ℤ)) 6]
  simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat]
  omega

theorem part_sum (n : ℕ) {S : ℤ} (h1 : -(6 * n : ℤ) ≤ S) (h2 : S ≤ 6 * n) :
    (∑ r ∈ range 6, (part n S 0 r : ℤ)) - ∑ r ∈ range 6, (part n S 1 r : ℤ) = S := by
  simp only [part, eq_self_iff_true, if_true, one_ne_zero, if_false]
  rw [part_sum6 n S h2, part_sum6 n (-S) (by omega)]
  omega

/-- Reserved chain of strand `i` of group `g`. -/
def rch (g i : ℕ) : ℕ := (g - 1) / 12 + if i = 0 then (g - 1) % 12 / 6 else 1 - (g - 1) % 12 / 6

/-- Switch counts: group `x + 1`, `x = 12b + 6d + r`, carries part `r` of the transfer `S b`. -/
def kap (n k : ℕ) (S : ℕ → ℤ) (g : ℕ) : ℕ :=
  if 1 ≤ g ∧ g ≤ 12 * (k - 1) then part n (S ((g - 1) / 12)) ((g - 1) % 12 / 6) ((g - 1) % 6)
  else 0

theorem kap_le (n k : ℕ) (S : ℕ → ℤ) (g : ℕ) : kap n k S g ≤ n := by
  unfold kap; split_ifs
  · exact part_le _ _ _ _
  · omega

/-- **Switches.** If every reserved layer goes to its reserved chain, chain `β` gains
`S β - S (β - 1)` units from the switches. -/
theorem switches {a p k n : ℕ} (hp : 2 * a + 1 = 5 * p) (hG : 24 * (k - 1) < p)
    (ch : ℕ → ℕ) (hch : ∀ j ≤ a, 1 ≤ j → 1 ≤ grp p j → grp p j ≤ 12 * (k - 1) →
      ch j = rch (grp p j) (idx p j))
    (S : ℕ → ℤ) (hS : ∀ b, b + 1 < k → -(6 * n : ℤ) ≤ S b ∧ S b ≤ 6 * n) (β : ℕ) :
    ∑ j ∈ range (a + 1), (if ch j = β then sv a p (kap n k S) j else 0) =
      (if β + 1 < k then S β else 0) - (if 1 ≤ β ∧ β < k then S (β - 1) else 0) := by
  have step1 : ∀ j ∈ range (a + 1), (if ch j = β then sv a p (kap n k S) j else 0) =
      if 1 ≤ j ∧ 1 ≤ grp p j ∧ grp p j ≤ 12 * (k - 1) then
        (if rch (grp p j) (idx p j) = β then (kap n k S (grp p j) : ℤ) * unit (idx p j) else 0)
      else 0 := by
    intro j hj
    have hja : j ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    by_cases hj0 : j = 0
    · subst hj0; simp [sv]
    have hsv := sv_eq hp (kap n k S) (by omega : 1 ≤ j) hja
    by_cases hg : 1 ≤ grp p j ∧ grp p j ≤ 12 * (k - 1)
    · rw [hch j hja (by omega) hg.1 hg.2,
        if_pos (show 1 ≤ j ∧ 1 ≤ grp p j ∧ grp p j ≤ 12 * (k - 1) from ⟨by omega, hg⟩), hsv,
        if_pos hg.1]
    · rw [if_neg (show ¬ (1 ≤ j ∧ 1 ≤ grp p j ∧ grp p j ≤ 12 * (k - 1)) from fun h => hg h.2)]
      have h0 : sv a p (kap n k S) j = 0 := by
        rw [hsv]
        by_cases hg1 : 1 ≤ grp p j
        · have hk0 : kap n k S (grp p j) = 0 := if_neg (by omega)
          simp [hg1, hk0]
        · simp [hg1]
      simp [h0]
  rw [Finset.sum_congr rfl step1, sum_layers hp (G := 12 * (k - 1)) (by omega)
    (fun g i => if rch g i = β then (kap n k S g : ℤ) * unit i else 0)]
  have step3 : ∀ x, ∑ i ∈ range 5,
      (if rch (x + 1) i = β then (kap n k S (x + 1) : ℤ) * unit i else 0) =
      (kap n k S (x + 1) : ℤ) *
        ((if rch (x + 1) 0 = β then 1 else 0) - (if rch (x + 1) 1 = β then 1 else 0)) := by
    intro x
    have h2 : rch (x + 1) 2 = rch (x + 1) 1 := by simp [rch]
    have h3 : rch (x + 1) 3 = rch (x + 1) 1 := by simp [rch]
    have h4 : rch (x + 1) 4 = rch (x + 1) 1 := by simp [rch]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h2, h3, h4, unit]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => step3 x, sum_range_blocks _ 12 (k - 1)]
  have step4 : ∀ b ∈ range (k - 1), ∑ y ∈ range 12, (kap n k S (12 * b + y + 1) : ℤ) *
      ((if rch (12 * b + y + 1) 0 = β then 1 else 0) -
        (if rch (12 * b + y + 1) 1 = β then 1 else 0)) =
      S b * ((if b = β then 1 else 0) - (if b + 1 = β then 1 else 0)) := by
    intro b hb
    have hb' : b + 1 < k := by simp only [Finset.mem_range] at hb; omega
    have hf : ∀ y < 12, (kap n k S (12 * b + y + 1) : ℤ) *
        ((if rch (12 * b + y + 1) 0 = β then 1 else 0) -
          (if rch (12 * b + y + 1) 1 = β then 1 else 0)) =
        if y < 6 then (part n (S b) 0 y : ℤ) *
            ((if b = β then 1 else 0) - (if b + 1 = β then 1 else 0))
        else -((part n (S b) 1 (y - 6) : ℤ) *
            ((if b = β then 1 else 0) - (if b + 1 = β then 1 else 0))) := by
      intro y hy
      have e1 : (12 * b + y + 1 - 1) / 12 = b := by omega
      have e2 : (12 * b + y + 1 - 1) % 12 / 6 = y / 6 := by omega
      have e3 : (12 * b + y + 1 - 1) % 6 = y % 6 := by omega
      rw [kap, if_pos (by omega), rch, rch, e1, e2, e3, if_pos rfl, if_neg one_ne_zero]
      by_cases h6 : y < 6
      · rw [if_pos h6, show y / 6 = 0 by omega, show y % 6 = y by omega]
        simp
      · rw [if_neg h6, show y / 6 = 1 by omega, show y % 6 = y - 6 by omega]
        simp only [Nat.sub_self, add_zero]
        ring
    rw [Finset.sum_congr rfl fun y hy => hf y (Finset.mem_range.1 hy),
      show (12 : ℕ) = 6 + 6 from rfl, Finset.sum_range_add]
    rw [Finset.sum_congr rfl fun y hy => if_pos (Finset.mem_range.1 hy),
      Finset.sum_congr rfl fun y _ => if_neg (show ¬ 6 + y < 6 by omega)]
    simp only [show ∀ y, 6 + y - 6 = y from fun y => by omega, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    have hps := part_sum n (hS b hb').1 (hS b hb').2
    linear_combination ((if b = β then (1 : ℤ) else 0) - (if b + 1 = β then 1 else 0)) * hps
  rw [Finset.sum_congr rfl step4]
  simp only [mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq']
  rcases β with _ | β
  · simp only [Finset.sum_const_zero, show ∀ b, ¬ (b + 1 = 0) from fun b => by omega, if_false]
    simp only [Finset.mem_range, Nat.zero_le, true_and, le_refl]
    split_ifs <;> first | rfl | omega
  · rw [Finset.sum_congr rfl fun b _ => show (if b + 1 = β + 1 then S b else 0) =
      (if b = β then S b else 0) by simp, Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.add_sub_cancel]
    split_ifs <;> first | rfl | omega

/-- Deficit of chains `≤ b` when the free layers below `t` go to them. -/
def phi (a : ℕ) (τ cost : ℕ → ℤ) (R : ℕ → Bool) (rc : ℕ → ℕ) (b t : ℕ) : ℤ :=
  ∑ h ∈ range (b + 1), τ h - ∑ j ∈ range (a + 1),
    if R j then (if rc j ≤ b then cost j else 0) else (if j < t then cost j else 0)

/-- **Greedy thresholds.** Reserved layers keep their chains; the free layers below a threshold
`T b` go to chains `≤ b`. Every partial deficit then lies in `[-6n, 6n]`. -/
theorem greedy {a k n : ℕ} (hk : 1 ≤ k) (cost : ℕ → ℤ)
    (hc : ∀ j ≤ a, 0 ≤ cost j ∧ cost j ≤ 12 * n)
    (R : ℕ → Bool) (rc : ℕ → ℕ) (hrc : ∀ j ≤ a, R j → rc j < k)
    (B : ℤ) (hB : ∑ j ∈ range (a + 1), (if R j then cost j else 0) ≤ B)
    (τ : ℕ → ℤ) (hτ : ∀ β < k, B + 12 * n ≤ τ β)
    (hsum : ∑ β ∈ range k, τ β = ∑ j ∈ range (a + 1), cost j) :
    ∃ ch : ℕ → ℕ, (∀ j ≤ a, ch j < k) ∧ (∀ j ≤ a, R j → ch j = rc j) ∧
      ∀ b, b + 1 < k →
        -(6 * n : ℤ) ≤ ∑ h ∈ range (b + 1), τ h -
          ∑ j ∈ range (a + 1), (if ch j ≤ b then cost j else 0) ∧
        ∑ h ∈ range (b + 1), τ h -
          ∑ j ∈ range (a + 1), (if ch j ≤ b then cost j else 0) ≤ 6 * n := by
  classical
  have hmem : ∀ j ∈ range (a + 1), j ≤ a := fun j hj => Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hB0 : 0 ≤ B := le_trans (Finset.sum_nonneg fun j hj => by
    have := (hc j (hmem j hj)).1; split_ifs <;> omega) hB
  have hτ0 : ∀ β < k, 0 ≤ τ β := fun β hβ => by have := hτ β hβ; omega
  have hRle : ∀ f : ℕ → ℤ, (∀ j ≤ a, f j ≤ cost j) →
      ∑ j ∈ range (a + 1), (if R j then f j else 0) ≤ B :=
    fun f hf => le_trans (Finset.sum_le_sum fun j hj => by
      have := hf j (hmem j hj); split_ifs <;> omega) hB
  have hT0 : ∀ b, b + 1 ≤ k → τ 0 ≤ ∑ h ∈ range (b + 1), τ h := fun b hb =>
    Finset.single_le_sum (f := τ) (fun h hh => hτ0 h (by simp only [Finset.mem_range] at hh; omega))
      (Finset.mem_range.2 (Nat.succ_pos b))
  have hTk : ∀ b, b + 1 < k → ∑ h ∈ range (b + 1), τ h + τ (k - 1) ≤ ∑ h ∈ range k, τ h := by
    intro b hb
    rw [← Finset.sum_range_add_sum_Ico τ (show b + 1 ≤ k by omega)]
    have : τ (k - 1) ≤ ∑ h ∈ Ico (b + 1) k, τ h :=
      Finset.single_le_sum (f := τ) (fun h hh => hτ0 h (by simp only [Finset.mem_Ico] at hh; omega))
        (by simp only [Finset.mem_Ico]; omega)
    linarith
  have hmono : ∀ b, b + 1 < k → ∀ t, phi a τ cost R rc b t ≤ phi a τ cost R rc (b + 1) t := by
    intro b hb t
    have key := hRle (fun j => if rc j = b + 1 then cost j else 0) (fun j hj => by
      have := (hc j hj).1; beta_reduce; split_ifs <;> omega)
    have hd : ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b + 1 then cost j else 0)
          else (if j < t then cost j else 0)) =
        ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0)
          else (if j < t then cost j else 0)) +
        ∑ j ∈ range (a + 1), (if R j then (if rc j = b + 1 then cost j else 0) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    have := hτ (b + 1) hb
    unfold phi
    rw [Finset.sum_range_succ τ (b + 1), hd]
    linarith
  have hstep : ∀ b s, phi a τ cost R rc b s - 12 * n ≤ phi a τ cost R rc b (s + 1) := by
    intro b s
    have hd : ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0)
          else (if j < s + 1 then cost j else 0)) =
        ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0)
          else (if j < s then cost j else 0)) +
        ∑ j ∈ range (a + 1), (if j = s then (if R j then 0 else cost j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    have h2 : ∑ j ∈ range (a + 1), (if j = s then (if R j then 0 else cost j) else 0) ≤ 12 * n := by
      rw [Finset.sum_ite_eq']
      split_ifs with h1 h2
      · omega
      · exact (hc s (hmem s h1)).2
      · omega
    unfold phi
    rw [hd]
    linarith
  have hR2 : ∀ b, b + 1 < k → phi a τ cost R rc b (a + 1) ≤ 6 * n := by
    intro b hb
    have hd : ∑ j ∈ range (a + 1), cost j =
        ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0)
          else (if j < a + 1 then cost j else 0)) +
        ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then 0 else cost j) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := hmem j hj
      split_ifs <;> omega
    have key := hRle (fun j => if rc j ≤ b then 0 else cost j) (fun j hj => by
      have := (hc j hj).1; beta_reduce; split_ifs <;> omega)
    have h1 := hTk b hb
    have h2 := hτ (k - 1) (by omega)
    unfold phi
    linarith
  have hR1 : ∀ b, b + 1 < k → 12 * n ≤ phi a τ cost R rc b 0 := by
    intro b hb
    have key := hRle (fun j => if rc j ≤ b then cost j else 0) (fun j hj => by
      have := (hc j hj).1; beta_reduce; split_ifs <;> omega)
    have hd : ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0)
          else (if j < 0 then cost j else 0)) =
        ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0) else 0) :=
      Finset.sum_congr rfl fun j _ => by split_ifs <;> omega
    have h1 := hT0 b (by omega)
    have h2 := hτ 0 (by omega)
    unfold phi
    rw [hd]
    linarith
  have hQ : ∀ b, ∃ t, phi a τ cost R rc b t ≤ 6 * n ∨ a + 1 ≤ t :=
    fun b => ⟨a + 1, Or.inr le_rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ b, T b = if b + 1 < k then Nat.find (hQ b) else a + 1 :=
    ⟨_, fun b => rfl⟩
  have hTle : ∀ b, T b ≤ a + 1 := by
    intro b
    rw [hT]
    split_ifs
    · exact Nat.find_min' (hQ b) (Or.inr le_rfl)
    · exact le_rfl
  have hTspec : ∀ b, b + 1 < k → phi a τ cost R rc b (T b) ≤ 6 * n := by
    intro b hb
    have hs := Nat.find_spec (hQ b)
    have hl := hTle b
    rw [hT, if_pos hb] at hl ⊢
    rcases hs with hs | hs
    · exact hs
    · rw [show Nat.find (hQ b) = a + 1 by omega]
      exact hR2 b hb
  have hTmin : ∀ b, b + 1 < k → ∀ s < T b, 6 * n < phi a τ cost R rc b s := by
    intro b hb s hs
    rw [hT, if_pos hb] at hs
    have := Nat.find_min (hQ b) hs
    push_neg at this
    exact this.1
  have hTmono : Monotone T := by
    refine monotone_nat_of_le_succ fun b => ?_
    rw [hT, hT]
    by_cases h2 : b + 1 + 1 < k
    · rw [if_pos (by omega), if_pos h2]
      exact Nat.find_mono fun t ht =>
        ht.elim (fun h => Or.inl (le_trans (hmono b (by omega) t) h)) Or.inr
    · by_cases h1 : b + 1 < k
      · rw [if_pos h1, if_neg h2]
        exact Nat.find_min' (hQ b) (Or.inr le_rfl)
      · rw [if_neg h1, if_neg h2]
  have hF : ∀ j, ∃ b, j < T b ∨ a < j := fun j => ⟨k - 1, by
    by_cases hj : j ≤ a
    · left; rw [hT, if_neg (by omega)]; omega
    · right; omega⟩
  have hfind : ∀ j ≤ a, ∀ b, Nat.find (hF j) ≤ b ↔ j < T b := by
    intro j hj b
    rw [Nat.find_le_iff]
    constructor
    · rintro ⟨m, hm, h | h⟩
      · exact lt_of_lt_of_le h (hTmono hm)
      · omega
    · intro h
      exact ⟨b, le_rfl, Or.inl h⟩
  refine ⟨fun j => if R j then rc j else Nat.find (hF j), ?_, ?_, ?_⟩
  · intro j hj
    simp only
    split_ifs with hR
    · exact hrc j hj hR
    · have := (hfind j hj (k - 1)).2 (by rw [hT, if_neg (by omega)]; omega)
      omega
  · intro j _ hR
    simp [hR]
  · intro b hb
    have hsum_eq : ∑ j ∈ range (a + 1),
        (if (if R j then rc j else Nat.find (hF j)) ≤ b then cost j else 0) =
        ∑ j ∈ range (a + 1), (if R j then (if rc j ≤ b then cost j else 0)
          else (if j < T b then cost j else 0)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hR : R j
      · simp [hR]
      · simp [hR, hfind j (hmem j hj) b]
    rw [hsum_eq]
    change -(6 * n : ℤ) ≤ phi a τ cost R rc b (T b) ∧ phi a τ cost R rc b (T b) ≤ 6 * n
    refine ⟨?_, hTspec b hb⟩
    by_cases h0 : T b = 0
    · rw [h0]
      have := hR1 b hb
      omega
    · obtain ⟨s, hs⟩ : ∃ s, T b = s + 1 := ⟨T b - 1, by omega⟩
      rw [hs]
      have h1 := hTmin b hb s (by omega)
      have h2 := hstep b s
      linarith

/-- Reserved layers: layer zero and the layers of groups `1, …, G`. -/
def resv (p G j : ℕ) : Bool := decide (j = 0 ∨ (1 ≤ grp p j ∧ grp p j ≤ G))

/-- Reserved chain of a reserved layer. -/
def rcl (p j : ℕ) : ℕ := if j = 0 then 0 else rch (grp p j) (idx p j)

/-- **Exact allocation.** Layer `j` costs `cost j ≤ 12 n` units without switches; chain `β < k`
needs `τ β ≥ 720 k n` units in all. Some assignment `ch` of layers to chains and some switch counts
`κ ≤ n` give every chain exactly its units. -/
theorem alloc {a p k n : ℕ} (hp : 2 * a + 1 = 5 * p) (hk : 1 ≤ k) (hG : 24 * (k - 1) < p)
    (cost : ℕ → ℤ) (hc : ∀ j ≤ a, 0 ≤ cost j ∧ cost j ≤ 12 * n)
    (τ : ℕ → ℤ) (hτ : ∀ β < k, 720 * k * n ≤ τ β)
    (hsum : ∑ β ∈ range k, τ β = ∑ j ∈ range (a + 1), cost j) :
    ∃ ch κ : ℕ → ℕ, (∀ j ≤ a, ch j < k) ∧ (∀ g, κ g ≤ n) ∧
      ∀ β < k, τ β = ∑ j ∈ range (a + 1), if ch j = β then cost j + sv a p κ j else 0 := by
  classical
  have hmem : ∀ j ∈ range (a + 1), j ≤ a := fun j hj => Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hrc : ∀ j ≤ a, resv p (12 * (k - 1)) j → rcl p j < k := by
    intro j _ hR
    simp only [resv, decide_eq_true_eq] at hR
    unfold rcl rch
    split_ifs <;> omega
  have hB : ∑ j ∈ range (a + 1), (if resv p (12 * (k - 1)) j then cost j else 0) ≤
      720 * k * n - 708 * n := by
    have hsplit : ∀ j ∈ range (a + 1), (if resv p (12 * (k - 1)) j then cost j else 0) =
        (if j = 0 then cost j else 0) +
        (if 1 ≤ j ∧ 1 ≤ grp p j ∧ grp p j ≤ 12 * (k - 1) then
          cost (lay p (grp p j) (idx p j)) else 0) := by
      intro j hj
      simp only [resv, decide_eq_true_eq]
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hg : 1 ≤ grp p j ∧ grp p j ≤ 12 * (k - 1)
        · rw [if_pos (Or.inr hg), if_neg hj0, if_pos ⟨by omega, hg⟩,
            (grp_spec hp (hmem j hj)).2.2]
          ring
        · rw [if_neg (by tauto), if_neg hj0, if_neg (by tauto)]
          ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq',
      sum_layers hp (G := 12 * (k - 1)) (by omega) (fun g i => cost (lay p g i))]
    have h0 : (if 0 ∈ range (a + 1) then cost 0 else 0) ≤ 12 * n := by
      rw [if_pos (by simp)]; exact (hc 0 (Nat.zero_le _)).2
    have h1 : ∑ x ∈ range (12 * (k - 1)), ∑ i ∈ range 5, cost (lay p (x + 1) i) ≤
        ∑ x ∈ range (12 * (k - 1)), ∑ i ∈ range 5, (12 * n : ℤ) :=
      Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun i hi => by
        simp only [Finset.mem_range] at hx hi
        exact (hc _ (lay_spec hp (g := x + 1) (by omega) (by omega) hi).2.1).2
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    push_cast [Nat.cast_sub hk] at h1
    nlinarith
  obtain ⟨ch, hch, hchR, hS⟩ := greedy hk cost hc (resv p (12 * (k - 1))) (rcl p) hrc _ hB τ
    (fun β hβ => by have := hτ β hβ; linarith) hsum
  obtain ⟨S, hSd⟩ : ∃ S : ℕ → ℤ, ∀ b, S b = ∑ h ∈ range (b + 1), τ h -
      ∑ j ∈ range (a + 1), (if ch j ≤ b then cost j else 0) := ⟨_, fun b => rfl⟩
  have hch' : ∀ j ≤ a, 1 ≤ j → 1 ≤ grp p j → grp p j ≤ 12 * (k - 1) →
      ch j = rch (grp p j) (idx p j) := by
    intro j hj h1 h2 h3
    rw [hchR j hj (by simp [resv, h2, h3]), rcl, if_neg (by omega)]
  have hS' : ∀ b, b + 1 < k → -(6 * n : ℤ) ≤ S b ∧ S b ≤ 6 * n := fun b hb => by
    rw [hSd]; exact hS b hb
  refine ⟨ch, kap n k S, hch, kap_le n k S, fun β hβ => ?_⟩
  have hsw := switches hp hG ch hch' S hS' β
  have hC : ∀ b, b < k → ∑ j ∈ range (a + 1), (if ch j ≤ b then cost j else 0) =
      ∑ h ∈ range (b + 1), τ h - (if b + 1 < k then S b else 0) := by
    intro b hb
    split_ifs with h
    · rw [hSd]; ring
    · have hall : ∀ j ∈ range (a + 1), (if ch j ≤ b then cost j else 0) = cost j :=
        fun j hj => if_pos (by have := hch j (hmem j hj); omega)
      rw [Finset.sum_congr rfl hall, ← hsum, show b + 1 = k by omega]
      ring
  have hsplit : ∑ j ∈ range (a + 1), (if ch j = β then cost j + sv a p (kap n k S) j else 0) =
      ∑ j ∈ range (a + 1), (if ch j = β then cost j else 0) +
        ∑ j ∈ range (a + 1), (if ch j = β then sv a p (kap n k S) j else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsplit, hsw]
  rcases β with _ | β
  · have hc0 : ∑ j ∈ range (a + 1), (if ch j = 0 then cost j else 0) =
        ∑ j ∈ range (a + 1), (if ch j ≤ 0 then cost j else 0) :=
      Finset.sum_congr rfl fun j _ => by simp only [Nat.le_zero]
    rw [hc0, hC 0 hβ]
    simp only [zero_add, Finset.sum_range_one]
    split_ifs <;> first | ring1 | (exfalso; omega)
  · have hcβ : ∑ j ∈ range (a + 1), (if ch j = β + 1 then cost j else 0) =
        ∑ j ∈ range (a + 1), (if ch j ≤ β + 1 then cost j else 0) -
          ∑ j ∈ range (a + 1), (if ch j ≤ β then cost j else 0) := by
      rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    rw [hcβ, hC (β + 1) hβ, hC β (by omega), Finset.sum_range_succ τ (β + 1)]
    simp only [Nat.add_sub_cancel, if_pos (show β + 1 < k by omega),
      show 1 ≤ β + 1 by omega, true_and, if_pos hβ]
    split_ifs <;> ring1

end LargeTrees.BoundedSkeleton
