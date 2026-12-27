import LargeTrees.ManyLeaves.ModuliExist
import LargeTrees.ManyLeaves.SectionZone
import LargeTrees.ManyLeaves.SortSites

/-!
# Class 2, large sites: the numbers of the sections

`SecOK`: what `graceful_of_scale` needs of `M`, `w`, `r`. **`secs_zero`** (no sections), **`secs_pos`** (all sections used).
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

/-- Section numbers for the length `P`. -/
def SecOK {q L₁ : ℕ} (Z1 : Finset (ZMod L₁)) (Z : Finset (ZMod (L₁ * q))) (w M r P : ℕ) (E : ℤ) : Prop :=
  ∃ (a : ℕ → ℕ) (Zn : ℤ → Prop) (Ed : Finset ℤ), (∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod (L₁ * q)) ∈ Z) ∧
    (∀ i < r, ∀ i' < r, a i = a i' → i = i') ∧ ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)) ∧
    (∀ i < r, ∀ y : ℤ, Occ w M (a i) y → Zn y) ∧ Ed.card ≤ 9 ∧
    (∀ x x', 4 ∣ x' - x → (∀ e ∈ Ed, x ≤ e ↔ x' ≤ e) → (Zn (P - x') ↔ Zn (P - x))) ∧
    (∀ y : ℤ, 0 < y → 2 * y < P → Zn y) ∧ (∀ y : ℤ, y < P - E → Zn y) ∧
    ∀ Z' : Finset ℕ, (∀ y ∈ Z', 0 < y ∧ y < P ∧ (y : ZMod L₁) ∈ Z1 ∧ (y : ZMod q) ≠ 0 ∧ Zn y) → Z'.card ≤ r * (2 * w + 2)

theorem secs_zero {q L₁ : ℕ} (Z : Finset (ZMod (L₁ * q))) (w M P : ℕ) : SecOK (∅ : Finset (ZMod L₁)) Z w M 0 P 0 :=
  ⟨fun _ => 0, fun _ => True, ∅, fun i hi => absurd hi (Nat.not_lt_zero i), fun i hi => absurd hi (Nat.not_lt_zero i), by simp, fun _ _ _ _ => trivial, by simp,
    fun _ _ _ _ => Iff.rfl, fun _ _ _ => trivial, fun _ _ => trivial, fun Z' h => by
      rw [zero_mul, Nat.le_zero, card_eq_zero, eq_empty_iff_forall_not_mem]
      exact fun y hy => not_mem_empty _ (h y hy).2.2.1⟩

theorem secs_pos {q L₁ : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} {R1 Z1 : Finset (ZMod L₁)} {R Z : Finset (ZMod (L₁ * q))} {A : ℤ}
    (H : Mods q L₁ D2 τ R1 Z1 R Z A) {m : ℕ} (hm : 0 < m) (h2m : (2 : ZMod L₁) ^ m = 1) (hZ2 : ∀ z ∈ Z1, 2 * z ∈ Z1)
    {w M P : ℕ} (hw : Even w) (hM : Odd M) (hD : L₁ * q ∣ M) (hP : P ≤ 2 * (w * M)) : SecOK Z1 Z w M (reps M Z).card P (P - w * M) := by
  classical
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) H.q16
  have D0 : 0 < L₁ * q := Nat.mul_pos H.L0 q0
  have z0 : (0 : ZMod (L₁ * q)) ∉ Z := fun h => ((H.Zm 0).1 h).2 (map_zero _)
  have hh : ∀ z, 2 * z ∈ Z → z ∈ Z := fun z hz => by
    obtain ⟨h1, h2⟩ := (H.Zm _).1 hz
    rw [map_mul, map_ofNat] at h1 h2
    exact (H.Zm _).2 ⟨halving hm h2m hZ2 _ h1, fun h => h2 (by rw [h, mul_zero])⟩
  obtain ⟨a, a1, a2, -, a4⟩ := exists_sorted (fun _ : ℕ => 0) (reps M Z)
  have sm : ∀ f : ℕ → Multiset ℤ, ∑ i ∈ range (reps M Z).card, f (a i) = ∑ x ∈ reps M Z, f x := fun f => by
    rw [← sum_image (f := f) (g := a) fun i hi j hj h => a2 i (mem_range.1 hi) j (mem_range.1 hj) h]
    refine sum_congr (Finset.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩) fun _ _ => rfl
    · obtain ⟨i, hi, h⟩ := mem_image.1 hx; exact h ▸ a1 i (mem_range.1 hi)
    · obtain ⟨i, hi, h⟩ := a4 x hx; exact mem_image.2 ⟨i, mem_range.2 hi, h⟩
  obtain ⟨Ed, e1, e2⟩ := zone_edges w M P
  refine ⟨a, Zone w M, Ed, fun i hi => mem_reps.1 (a1 i hi), fun i hi j hj => a2 i hi j hj, ?_, fun i hi y hy => ?_, e1, e2, fun y h1 h2 => ?_, fun y h1 => ?_,
    fun Z' hZ' => zone_count D0 hD hM hw z0 H.Zn hh Z' fun y hy => ?_⟩
  · rw [sm fun x => cls w M x, sm fun x => cls w M (2 * (x : ℤ))]
    refine (cls_balance w M hM _ (fun x hx => ⟨(mem_reps.1 hx).1, (mem_reps.1 hx).2.1⟩) fun x hx => ?_).symm
    obtain ⟨h1, h2, h3⟩ := mem_reps.1 hx
    obtain ⟨t, ht⟩ := hM
    split_ifs with h4
    · exact mem_reps.2 ⟨by omega, by omega, by push_cast; exact H.Z2 _ h3⟩
    · exact mem_reps.2 ⟨by omega, by omega, by rw [cast_sub_dvd hD h2.le]; push_cast; exact H.Zn _ (H.Z2 _ h3)⟩
  · obtain ⟨h1, h2, -⟩ := mem_reps.1 (a1 i hi)
    exact occ_zone hw hM h1 h2 hy
  · refine Or.inl ?_
    have : (P : ℤ) ≤ 2 * (w * M) := by exact_mod_cast hP
    linarith
  · exact Or.inl (by linarith)
  · obtain ⟨h1, -, h3, h4, h5⟩ := hZ' y hy
    exact ⟨h1, (H.Zm _).2 ⟨by rw [map_natCast]; exact h3, by rw [map_natCast]; exact h4⟩, h5⟩

/-- Twice the number of sections. -/
theorem two_reps {q L₁ : ℕ} {D2 : Finset (ZMod q)} {τ : ZMod q → ZMod q} {R1 Z1 : Finset (ZMod L₁)} {R Z : Finset (ZMod (L₁ * q))} {A : ℤ}
    (H : Mods q L₁ D2 τ R1 Z1 R Z A) {j : ℕ} (hj : Odd (L₁ * q * j)) : 2 * (reps (L₁ * q * j) Z).card = j * (Z1.card * (q - 1)) := by
  have D0 : 0 < L₁ * q := Nat.mul_pos H.L0 (lt_of_lt_of_le (by norm_num) H.q16)
  have z0 : (0 : ZMod (L₁ * q)) ∉ Z := fun h => ((H.Zm 0).1 h).2 (map_zero _)
  have := two_mul_card_reps D0 (Dvd.intro j rfl) hj Z H.Zn
  rw [if_neg z0, add_zero, Nat.mul_div_cancel_left _ D0, H.card_Z] at this
  exact this

end LargeTrees.ManyLeaves
