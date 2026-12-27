import LargeTrees.BoundedSkeleton.FiveStrandSwitch

/-!
# Layer zero with switches (Younso, `fixed.tex`, "Exact allocation", first paragraph)

Layer zero has stride `D = 2a + 1 = 5p` and `a` open paths. Group `g` (`1 ≤ g`, `2g < p`) is switched
on `κ g` of the first `n` triples of steps; the remaining steps are ordinary. One choice of path sides
`sw p` fits every group. Path `r` then carries `4(r+1) + 4w + 2(V(2a-r) + V(r+1))` vertices, where
`V ρ = κ(ρ mod p) · unit(ρ / p)` records the unit change `(1,-1,-1,1,0)` of the strand at residue `ρ`.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset

theorem lat_add (G l : ℤ) (w₁ w₂ : ℕ) :
    lat G l (w₁ + w₂) = lat G l w₁ + lat (G + l * w₁) l w₂ := by
  rw [lat, Finset.sum_range_add, lat, lat]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show G + l * ((w₁ + k : ℕ) : ℤ) = G + l * w₁ + l * k by push_cast; ring]

theorem latS_add (G l : ℤ) (w₁ w₂ : ℕ) :
    latS G l (w₁ + w₂) = latS G l w₁ + latS (G + l * w₁) l w₂ := by
  rw [latS, Finset.sum_range_add, latS, latS]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show G + l * ((w₁ + k : ℕ) : ℤ) = G + l * w₁ + l * k by push_cast; ring]

theorem lat3 (G l : ℤ) : lat G l 3 = rung G + rung (G + l) + rung (G + 2 * l) := by
  simp only [lat, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  ring_nf

theorem latS3 (G l : ℤ) : latS G l 3 = {2 * G} + {2 * G + l} + {2 * G + 2 * l} + {2 * G + 3 * l} +
    {2 * G + 4 * l} + {2 * G + 5 * l} := by
  simp only [latS, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  ring_nf
  abel

/-- Unit change of row `i` of the switch table. -/
def unit : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => 1
  | _ => 0

theorem swRow_len : ∀ i < 5, ((swRow i).length : ℤ) = 6 + 2 * unit i := by
  intro i hi
  interval_cases i <;> decide

theorem alt_length : ∀ (σ : Bool) (ks : List ℤ), (alt σ ks).length = ks.length
  | _, [] => rfl
  | σ, _ :: ks => by simp only [alt, List.length_cons, alt_length (!σ) ks]

/-- Unit change of the strand at residue `ρ` when the groups `S` are switched. -/
def uS (p : ℕ) (S : Finset ℕ) (ρ : ℕ) : ℤ := if ρ % p ∈ S then unit (ρ / p) else 0

theorem swE_len {F : ℤ} {b p : ℕ} (hp : 2 * b + 1 = 5 * p) (S : Finset ℕ) (s : ℕ → Bool) {ρ : ℕ}
    (hρ : ρ < 2 * b + 1) : ((swE F b p S s ρ).length : ℤ) = 6 + 2 * uS p S ρ := by
  unfold swE uS
  split_ifs with h
  · rw [List.length_map]
    exact swRow_len _ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by omega))
  · rw [alt_length]
    simp

/-- Iterated switches: `n` triples of steps, groups `S τ` switched at triple `τ`. -/
theorem Cut.triples {F : ℤ} {b p : ℕ} {s : ℕ → Bool} {c : ℕ → ℕ} {MS : Multiset BV}
    {XS : Multiset ℤ} (h : Cut F b s c MS XS) (hp : 2 * b + 1 = 5 * p) (S : ℕ → Finset ℕ)
    (hS : ∀ τ, ∀ g ∈ S τ, 1 ≤ g ∧ 2 * g < p)
    (hside : ∀ τ, ∀ g ∈ S τ, ∀ i < 5, sd s b (g + p * i) = tside i) : ∀ n : ℕ,
    ∃ c' : ℕ → ℕ, Cut (F + 3 * (2 * b + 1) * n) b s c' (MS + lat F (2 * b + 1) (3 * n))
      (XS + latS F (2 * b + 1) (3 * n)) ∧
      ∀ r < b, (c' r : ℤ) = c r + 12 * n +
        2 * ∑ τ ∈ Finset.range n, (uS p (S τ) (2 * b - r) + uS p (S τ) (r + 1))
  | 0 => ⟨c, h.congr (by simp) rfl rfl (by simp [lat]) (by simp [latS]), fun r _ => by simp⟩
  | n + 1 => by
    obtain ⟨c', hc', hv⟩ := Cut.triples h hp S hS hside n
    refine ⟨_, (hc'.switch hp (S n) (hS n) (hside n)).congr (by push_cast; ring) rfl rfl ?_ ?_,
      fun r hr => ?_⟩
    · rw [show 3 * (n + 1) = 3 * n + 3 by ring, lat_add, lat3]
      rw [show F + (2 * (b : ℤ) + 1) * ((3 * n : ℕ) : ℤ) = F + 3 * (2 * b + 1) * n by
        push_cast; ring]
      abel
    · rw [show 3 * (n + 1) = 3 * n + 3 by ring, latS_add, latS3]
      rw [show F + (2 * (b : ℤ) + 1) * ((3 * n : ℕ) : ℤ) = F + 3 * (2 * b + 1) * n by
        push_cast; ring]
      abel
    · push_cast
      rw [swE_len hp _ _ (by omega), swE_len hp _ _ (by omega), hv r hr, Finset.sum_range_succ]
      ring

/-- Path sides fitting every switch group. -/
def sw (p : ℕ) (r : ℕ) : Bool :=
  if r < p then decide (p < 2 * r + 3) else if r < 2 * p then decide (2 * (r - p) + 3 ≤ p) else true

theorem sw_ok {a p : ℕ} (hp : 2 * a + 1 = 5 * p) {g : ℕ} (hg : 1 ≤ g) (hgp : 2 * g < p) :
    ∀ i < 5, sd (sw p) a (g + p * i) = tside i := by
  intro i hi
  interval_cases i <;> simp only [sd, sw, tside] <;> split_ifs <;> (try simp) <;> omega

/-- Net unit change of the strand at residue `ρ` after the plan `κ`. -/
def V (p : ℕ) (κ : ℕ → ℕ) (ρ : ℕ) : ℤ :=
  if 1 ≤ ρ % p ∧ 2 * (ρ % p) < p then (κ (ρ % p) : ℤ) * unit (ρ / p) else 0

/-- Groups switched at triple `τ`. -/
def plan (p : ℕ) (κ : ℕ → ℕ) (τ : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun g => 1 ≤ g ∧ 2 * g < p ∧ τ < κ g

theorem sum_lt_ite (u : ℤ) {k n : ℕ} (hk : k ≤ n) :
    ∑ τ ∈ Finset.range n, (if τ < k then u else 0) = k * u := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Finset.sum_range_add, Finset.sum_congr rfl fun τ hτ => if_pos (Finset.mem_range.1 hτ),
    Finset.sum_congr rfl fun τ _ => if_neg (by omega)]
  simp

theorem sum_plan {p : ℕ} (hp : 0 < p) (κ : ℕ → ℕ) {n : ℕ} (hκ : ∀ g, κ g ≤ n) (ρ : ℕ) :
    ∑ τ ∈ Finset.range n, uS p (plan p κ τ) ρ = V p κ ρ := by
  unfold uS V plan
  by_cases hc : 1 ≤ ρ % p ∧ 2 * (ρ % p) < p
  · rw [if_pos hc, ← sum_lt_ite _ (hκ _)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hp, hc, true_and]
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun τ _ => ?_
    rw [if_neg]
    intro hm
    rw [Finset.mem_filter] at hm
    exact hc ⟨hm.2.1, hm.2.2.1⟩

/-- **Layer zero with switches.** -/
theorem layer0Sw {a p : ℕ} (hp : 2 * a + 1 = 5 * p) (w n : ℕ) (hn : 3 * n ≤ w) (κ : ℕ → ℕ)
    (hκ : ∀ g, κ g ≤ n) : ∃ c₀ : ℕ → ℕ,
    Cut ((a : ℤ) * (a + 1) + (2 * a + 1) * w) a (sw p) c₀ (lat ((a : ℤ) * (a + 1)) (2 * a + 1) w)
      (latS ((a : ℤ) * (a + 1)) (2 * a + 1) w) ∧
    ∀ r < a, (c₀ r : ℤ) = 4 * (r + 1) + 4 * w + 2 * (V p κ (2 * a - r) + V p κ (r + 1)) := by
  have hp0 : 0 < p := by omega
  obtain ⟨c', hc', hv⟩ := (cut_init a (sw p)).triples hp (plan p κ)
    (fun τ g hg => by simp only [plan, Finset.mem_filter] at hg; exact ⟨hg.2.1, hg.2.2.1⟩)
    (fun τ g hg => by
      simp only [plan, Finset.mem_filter] at hg
      exact sw_ok hp hg.2.1 hg.2.2.1) n
  refine ⟨_, (hc'.layer (w - 3 * n)).congr ?_ rfl rfl ?_ ?_, fun r hr => ?_⟩
  · rw [Nat.cast_sub hn]; push_cast; ring
  · conv_rhs => rw [← Nat.add_sub_cancel' hn, lat_add]
    rw [zero_add]
    congr 2
    push_cast; ring
  · conv_rhs => rw [← Nat.add_sub_cancel' hn, latS_add]
    rw [zero_add]
    congr 2
    push_cast; ring
  · push_cast
    rw [Nat.cast_sub hn, hv r hr, Finset.sum_add_distrib, sum_plan hp0 κ hκ, sum_plan hp0 κ hκ]
    push_cast
    ring

end LargeTrees.BoundedSkeleton
