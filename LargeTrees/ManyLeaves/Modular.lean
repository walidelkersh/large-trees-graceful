import LargeTrees.ManyLeaves.ConsistentOn
import LargeTrees.ManyLeaves.Ports
import LargeTrees.ManyLeaves.SectionLabels

/-!
# Labelling a rooted core modulo `P`

`exists_modular`: the bare sections of a rooted core `C` are cut out, the rest gets signed labels
scaled by `4L`, the sections are grafted back (`chains.tex`) and signed labels become ranks. The
parent labels `Q` may be shifted by `P`; this freedom serves the port cases (`ports.tex`).
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem val_map_sum {β : Type*} (S : Finset V) (φ : V → β) :
    S.val.map φ = ∑ v ∈ S, ({φ v} : Multiset β) := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [insert_val_of_not_mem ha, Multiset.map_cons, sum_insert ha, ih,
      Multiset.singleton_add]

/-- `exists_scons` with an optional tag. -/
theorem exists_scons' {C : Finset V} {z : V} {p : V → V} (hz : z ∈ C)
    (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) (κ : V → ℕ) (hκ : Set.InjOn κ C)
    (hdec : ∀ v ∈ C, v ≠ z → κ (p v) < κ v) {L : ℕ} (hL : 0 < L) (t : V) :
    ∃ g : V → ℤ, SCons C z p g ∧ (t ∈ C → t ≠ z → 0 < g t) ∧ (∀ v ∈ C, (4 * L : ℤ) ∣ g v) ∧
      ∀ v ∈ C, |g v| ≤ 4 * L * (256 * C.card + 1032) := by
  by_cases h : ∃ t' ∈ C, t' ≠ z ∧ (t ∈ C → t ≠ z → t' = t)
  · obtain ⟨t', h1, h2, h3⟩ := h
    obtain ⟨g, g1, g2, g3, g4⟩ := exists_scons hz hin κ hκ hdec hL t' h1 h2
    exact ⟨g, g1, fun a b => h3 a b ▸ g2, g3, g4⟩
  · push_neg at h
    have h' : ∀ x ∈ C, x = z := fun x hx => by
      by_contra hxz
      by_cases ht : t ∈ C ∧ t ≠ z
      · exact (h t ht.1 ht.2).2.2 rfl
      · obtain ⟨a, b, -⟩ := h x hx hxz
        exact ht ⟨a, b⟩
    have hC : C = {z} := eq_singleton_iff_unique_mem.2 ⟨hz, h'⟩
    refine ⟨fun _ => 0, ⟨hz, rfl, fun x hx hxz => absurd (h' x hx) hxz, fun a ha b hb _ => by
      rw [h' a ha, h' b hb], by rw [hC]; simp⟩, fun a b => absurd (h' t a) b,
      fun _ _ => dvd_zero _, fun _ _ => by rw [abs_zero]; positivity⟩

/-- The core without its sections, their lower ends hung at the root. -/
theorem cut_sections {C : Finset V} {v : V} {p : V → V} (hv : v ∈ C) (hin : ∀ x ∈ C, x ≠ v → p x ∈ C) (κ : V → ℕ)
    (hdec : ∀ x ∈ C, x ≠ v → κ (p x) < κ x) {w r : ℕ} (y : ℕ → ℕ → V) (hyC : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ v)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x ∈ C, x ≠ v → p x = y i k → x = y i (k + 1))
    {C₂ : Finset V} {p₂ : V → V} (hC₂ : ∀ x, x ∈ C₂ ↔ x ∈ C ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1))
    (hp₂ : (∀ i < r, p₂ (y i (2 * w + 19)) = v) ∧ ∀ x, (∀ i < r, x ≠ y i (2 * w + 19)) → p₂ x = p x)
    : v ∈ C₂ ∧ (∀ x ∈ C₂, x ≠ v → p₂ x ∈ C₂) ∧ ∀ x ∈ C₂, x ≠ v → κ (p₂ x) < κ x := by
  have hv₂ : v ∈ C₂ := (hC₂ v).2 ⟨hv, fun i hi k hk e => (hyC i hi (k + 1) (by omega)).2 e.symm⟩
  have hpC₂ : ∀ x ∈ C₂, x ≠ v → (∀ i < r, x ≠ y i (2 * w + 19)) → p x ∈ C₂ := fun x hx hxv h => by
    obtain ⟨h1, h2⟩ := (hC₂ x).1 hx
    refine (hC₂ _).2 ⟨hin x h1 hxv, fun i hi k hk e => ?_⟩
    have h3 := hbare i hi (k + 1) (by omega) x h1 hxv e
    by_cases h4 : k + 1 < 2 * w + 18
    · exact h2 i hi (k + 1) h4 h3
    · exact h i hi (by rw [h3]; congr 1; omega)
  have hκv : ∀ m, ∀ x ∈ C, κ x = m → x ≠ v → κ v < κ x := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro x hx e hxv
      have h1 := hdec x hx hxv
      by_cases h2 : p x = v
      · rwa [h2] at h1
      · exact (ih _ (e ▸ h1) (p x) (hin x hx hxv) rfl h2).trans h1
  refine ⟨hv₂, fun x hx hxv => ?_, fun x hx hxv => ?_⟩ <;> have h1 := ((hC₂ x).1 hx).1 <;>
    by_cases h : ∃ i < r, x = y i (2 * w + 19)
  · obtain ⟨i, hi, rfl⟩ := h; rw [hp₂.1 i hi]; exact hv₂
  · push_neg at h; rw [hp₂.2 x h]; exact hpC₂ x hx hxv h
  · obtain ⟨i, hi, rfl⟩ := h; rw [hp₂.1 i hi]; exact hκv _ _ h1 rfl hxv
  · push_neg at h; rw [hp₂.2 x h]; exact hdec x h1 hxv

theorem card_cut {C : Finset V} {v : V} {w r s : ℕ} (y : ℕ → ℕ → V) (hyC : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ v)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20, y i k = y i' k' → i = i' ∧ k = k')
    {C₂ : Finset V} (hC₂ : ∀ x, x ∈ C₂ ↔ x ∈ C ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1))
    (hs : C.card ≤ s + r * (2 * w + 18)) : C₂.card ≤ s := by
  classical
  have h1 : ((range r ×ˢ range (2 * w + 18)).image fun q => y q.1 (q.2 + 1)).card =
      r * (2 * w + 18) := by
    rw [card_image_of_injOn, card_product, card_range, card_range]
    intro q hq q' hq' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hq hq'
    have := hyinj _ hq.1 _ (by omega) _ hq'.1 _ (by omega) e
    exact Prod.ext this.1 (by omega)
  have h2 : C₂ ∪ ((range r ×ˢ range (2 * w + 18)).image fun q => y q.1 (q.2 + 1)) ⊆ C := by
    refine union_subset (fun x hx => ((hC₂ x).1 hx).1) fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx
    rw [mem_product, mem_range, mem_range] at hq
    exact (hyC _ hq.1 _ (by omega)).1
  have h3 := card_le_card h2
  rw [card_union_of_disjoint, h1] at h3
  · omega
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hx'
    rw [mem_product, mem_range, mem_range] at hq
    exact ((hC₂ _).1 hx).2 _ hq.1 _ hq.2 rfl

set_option maxHeartbeats 2000000 in
/-- The rest `C₂` of the core (sections cut out, their lower ends hung at the root) already has labels `g₀`: divisible by
`4 L₁`, with residues modulo `q` in a set `Dq` closed under halving and `x ↦ -x`; `L = L₁ q`. -/
theorem exists_modular_from {C : Finset V} {v : V} {p : V → V} (hin : ∀ x ∈ C, x ≠ v → p x ∈ C)
    {L L₁ q M w r : ℕ} (hL : 0 < L) (hLq : L = L₁ * q) (Dq : Finset (ZMod q)) (hq0 : 0 ∈ Dq)
    (hq2 : ∀ x, 2 * x ∈ Dq → x ∈ Dq) (hqn : ∀ x ∈ Dq, -x ∈ Dq) (hLM : L ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    (R Z : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hZ2 : ∀ z ∈ Z, 2 * z ∈ Z) (hZn : ∀ z ∈ Z, -z ∈ Z)
    (h₁ : ∀ m : ℕ, (m : ZMod L) ∈ R ∪ Z → ¬ L₁ ∣ m)
    (a : ℕ → ℕ) (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z)
    (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    (y : ℕ → ℕ → V) (hyC : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ v)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20,
      y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x ∈ C, x ≠ v → p x = y i k → x = y i (k + 1))
    {C₂ : Finset V} {p₂ : V → V} (hC₂ : ∀ x, x ∈ C₂ ↔ x ∈ C ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1))
    (hp₂ : (∀ i < r, p₂ (y i (2 * w + 19)) = v) ∧ ∀ x, (∀ i < r, x ≠ y i (2 * w + 19)) → p₂ x = p x)
    {g₀ : V → ℤ} (G1 : SCons C₂ v p₂ g₀) (G3 : ∀ x ∈ C₂, (4 * L₁ : ℤ) ∣ g₀ x)
    (G5 : ∀ i < r, (g₀ (y i 0) : ZMod q) ∈ Dq ∧ (g₀ (y i (2 * w + 19)) : ZMod q) ∈ Dq)
    {P W s : ℕ} (G4 : ∀ x ∈ C₂, 4 * |g₀ x| ≤ W) (hs : C.card ≤ s + r * (2 * w + 18)) (hPL : 4 * L ∣ P)
    (hW : L * (1000 * (s + 6 * r + 1)) ≤ W)
    (hWP : 8 * W < P) (hU : (w + 9) * M + L * (400 * (r + 1)) + 2 * W ≤ P)
    (hc : 2 * W + L * (400 * (r + 1)) ≤ (w + 1) * M) :
    ∃ (g : V → ℤ) (B : Finset V) (φ : V → ℕ), B ⊆ C ∧ v ∈ B ∧ g v = 0 ∧ B.card ≤ s + 6 * r ∧
      (∀ x ∈ C₂, x ∈ B ∧ g x = g₀ x) ∧
      (∀ x ∈ B, (2 * L₁ : ℤ) ∣ g x ∧ |g x| ≤ 2 * W) ∧ (∀ x ∈ B, x ∉ C₂ → (g x : ZMod q) ∈ Dq ∧ W ≤ 4 * |g x|) ∧
      (∀ x ∈ B, x ≠ v → (0 < g x ∧ (φ x : ℤ) = g x) ∨ (g x < 0 ∧ (φ x : ℤ) = P + g x)) ∧
      (∀ x ∈ C, x ∉ B → (φ x : ZMod L) ∈ R ∪ Z ∧ 0 < φ x ∧ φ x < P) ∧
      Set.InjOn φ (C.erase v : Finset V) ∧
      (∀ x ∈ C, x ∉ B → (φ x : ZMod L) ∈ Z → ∃ i < r, Occ w M (a i) (φ x)) ∧
      r * (2 * w + 2) ≤ ((C \ B).filter fun x => (φ x : ZMod L) ∈ Z).card ∧
      ∀ Q : V → ℕ, (∀ x ∈ C, x ≠ v → (p x ∈ B → (Q x : ℤ) = g (p x) ∨ (Q x : ℤ) = P + g (p x)) ∧
          (p x ∉ B → Q x = φ (p x))) →
        ∃ (Δ : Finset ℕ) (lab lg : ℕ → ℕ),
          (∀ d, d ∈ Δ ↔ ∃ x ∈ B, x ≠ v ∧ (g x).natAbs = d) ∧ Δ.card + 1 = B.card ∧
          (∀ d ∈ Δ, 0 < d ∧ 4 * d < P ∧ 2 * L₁ ∣ d) ∧
          (∀ x ∈ B, x ≠ v → lab (g x).natAbs = φ x) ∧
          (∀ x ∈ B, x ≠ v → p x = v → lg (g x).natAbs = len s(φ x, Q x)) ∧
          (∀ d ∈ Δ, lab d = d ∨ lab d = P - d) ∧
          (∀ d ∈ Δ, lg d = d ∨ lg d = P - d ∨ lg d = P + d) ∧
          (C.erase v).val.map φ = (C \ B).val.map φ + Δ.val.map lab ∧
          ((C.erase v).val.map fun x => len s(φ x, Q x)) = (C \ B).val.map φ + Δ.val.map lg ∧
          (∀ d ∈ Δ, ∀ x ∈ C, x ≠ v → (φ x = d ∨ φ x = P - d) → φ x = lab d) ∧
          ∀ d ∈ Δ, lg d = P + d →
            ∃ x ∈ C, x ≠ v ∧ p x ∈ B ∧ (Q x : ℤ) = P + g (p x) ∧ (d : ℤ) < g (p x) := by
  classical
  -- cut the sections out
  have hv₂ : v ∈ C₂ := G1.root
  have hend : ∀ i < r, y i 0 ∈ C₂ ∧ y i (2 * w + 19) ∈ C₂ := fun i hi =>
    ⟨(hC₂ _).2 ⟨(hyC i hi 0 (by omega)).1, fun i' hi' k hk e => by
      have := (hyinj i hi 0 (by omega) i' hi' (k + 1) (by omega) e).2; omega⟩,
     (hC₂ _).2 ⟨(hyC i hi _ (by omega)).1, fun i' hi' k hk e => by
      have := (hyinj i hi (2 * w + 19) (by omega) i' hi' (k + 1) (by omega) e).2; omega⟩⟩
  have hpC₂ : ∀ x ∈ C₂, x ≠ v → (∀ i < r, x ≠ y i (2 * w + 19)) → p x ∈ C₂ := fun x hx hxv h => by
    obtain ⟨h1, h2⟩ := (hC₂ x).1 hx
    refine (hC₂ _).2 ⟨hin x h1 hxv, fun i hi k hk e => ?_⟩
    have h3 := hbare i hi (k + 1) (by omega) x h1 hxv e
    by_cases h4 : k + 1 < 2 * w + 18
    · exact h2 i hi (k + 1) h4 h3
    · exact h i hi (by rw [h3]; congr 1; omega)
  have hcard : C₂.card ≤ s := card_cut y hyC hyinj hC₂ hs
  have hcZ : (C₂.card : ℤ) ≤ s := by exact_mod_cast hcard
  have hLZ : (0 : ℤ) < L := by exact_mod_cast hL
  have hLZ' : (L : ℤ) = L₁ * q := by exact_mod_cast hLq
  have hL₁ : 0 < L₁ := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hLq; omega
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hLq; omega
  have hWZ : (L * (1000 * (s + 6 * r + 1)) : ℤ) ≤ W := by exact_mod_cast hW
  -- graft the triples
  let S : ℕ → ℕ → V := fun i k => if k < 3 then y i (k + 1) else y i (2 * w + 13 + k)
  have hSy : ∀ k < 6, ∃ k', k' < 2 * w + 18 ∧ (∀ i, S i k = y i (k' + 1)) ∧
      (k' + 1 = if k < 3 then k + 1 else 2 * w + 13 + k) := fun k hk => by
    by_cases h : k < 3
    · exact ⟨k, by omega, fun i => by simp only [S]; rw [if_pos h], by rw [if_pos h]⟩
    · exact ⟨2 * w + 12 + k, by omega, fun i => by
        simp only [S]; rw [if_neg h]; congr 1; omega, by rw [if_neg h]; omega⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset V, ∀ x, x ∈ B ↔ x ∈ C₂ ∨ ∃ i < r, ∃ k < 6, x = S i k :=
    ⟨C₂ ∪ (range r ×ˢ range 6).image fun q => S q.1 q.2, fun x => by
      simp only [mem_union, mem_image, mem_product, mem_range, Prod.exists]
      refine or_congr Iff.rfl ⟨?_, ?_⟩
      · rintro ⟨i, k, ⟨h1, h2⟩, rfl⟩; exact ⟨i, h1, k, h2, rfl⟩
      · rintro ⟨i, h1, k, h2, rfl⟩; exact ⟨i, k, ⟨h1, h2⟩, rfl⟩⟩
  obtain ⟨p₃, hp₃⟩ : ∃ p₃ : V → V, (∀ i < r, p₃ (y i (2 * w + 16)) = v) ∧
      ∀ x, (∀ i < r, x ≠ y i (2 * w + 16)) → p₃ x = p x :=
    ⟨fun x => if ∃ i < r, x = y i (2 * w + 16) then v else p x,
      fun i hi => if_pos ⟨i, hi, rfl⟩, fun x hx => if_neg fun ⟨i, hi, e⟩ => hx i hi e⟩
  have hp₃y : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → k ≠ 2 * w + 15 → p₃ (y i (k + 1)) = y i k :=
    fun i hi k hk h => by
      rw [hp₃.2 _ fun i' hi' e => h (by
        have := (hyinj i hi (k + 1) hk i' hi' (2 * w + 16) (by omega) e).2; omega), hch i hi k hk]
  obtain ⟨g, K1, K2, K3, K4, K5⟩ := G1.sections (C' := B) (p' := p₃)
    (fun x hx hxv => by
      by_cases h : ∃ i < r, x = y i (2 * w + 19)
      · obtain ⟨i, hi, rfl⟩ := h; rw [hp₂.1 i hi]; exact hv₂
      · push_neg at h; rw [hp₂.2 x h]; exact hpC₂ x hx hxv h)
    hL₁ hq Dq hq0 hq2 hqn G3 (r := r) (fun i => y i 0) (fun i => y i (2 * w + 19)) S G5
    (fun i hi => ⟨(hend i hi).1, (hyC i hi 0 (by omega)).2⟩)
    (fun i hi => ⟨(hend i hi).2, (hyC i hi _ (by omega)).2, hp₂.1 i hi⟩)
    (fun i hi j hj e => (hyinj i hi _ (by omega) j hj _ (by omega) e).1)
    (fun i hi k hk h => by
      obtain ⟨k', h1, h2, -⟩ := hSy k hk
      rw [h2 i] at h
      exact ((hC₂ _).1 h).2 i hi k' h1 rfl)
    (fun i hi k hk i' hi' k' hk' e => by
      obtain ⟨m, h1, h2, h3⟩ := hSy k hk
      obtain ⟨m', h1', h2', h3'⟩ := hSy k' hk'
      rw [h2 i, h2' i'] at e
      obtain ⟨e1, e2⟩ := hyinj i hi _ (by omega) i' hi' _ (by omega) e
      refine ⟨e1, ?_⟩
      split_ifs at h3 h3' <;> omega)
    hB
    (fun i hi => by
      have e : ∀ j k, k = j → y i k = y i j := fun j k h => by rw [h]
      refine ⟨hp₃y i hi 0 (by omega) (by omega), hp₃y i hi 1 (by omega) (by omega),
        hp₃y i hi 2 (by omega) (by omega), hp₃.1 i hi, ?_, ?_, ?_⟩
      · exact hp₃y i hi (2 * w + 16) (by omega) (by omega)
      · exact hp₃y i hi (2 * w + 17) (by omega) (by omega)
      · exact hp₃y i hi (2 * w + 18) (by omega) (by omega))
    (fun x hx h => by
      rw [hp₂.2 x h, hp₃.2 x fun i hi e => ((hC₂ x).1 hx).2 i hi (2 * w + 15) (by omega) e])
    W (le_trans (by
      have : (L : ℤ) * (1000 * (C₂.card + 6 * r + 1)) ≤ L * (1000 * (s + 6 * r + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) hLZ.le
      rw [hLZ'] at this ⊢; linarith) hWZ) G4
  have hWpos : (0 : ℤ) < W := by
    refine lt_of_lt_of_le ?_ hWZ
    positivity
  have hWPZ : (8 * W : ℤ) < P := by exact_mod_cast hWP
  have hPLZ : (4 * L : ℤ) ∣ P := by exact_mod_cast hPL
  have h2w : 2 * w + 13 + 3 = 2 * w + 16 := by omega
  have K5' : ∀ i < r, (4 * L₁ : ℤ) ∣ g (y i 3) ∧ -(2 * W : ℤ) ≤ g (y i 3) ∧ g (y i 3) ≤ -W ∧
      (4 * L₁ : ℤ) ∣ g (y i (2 * w + 16)) ∧ (W : ℤ) ≤ g (y i (2 * w + 16)) ∧
      g (y i (2 * w + 16)) ≤ 2 * W := fun i hi => K5 i hi
  have hUZ : ((w : ℤ) + 9) * M + L * (400 * (r + 1)) + 2 * W ≤ P := by exact_mod_cast hU
  have hcZ' : (2 * W : ℤ) + L * (400 * (r + 1)) ≤ (w + 1) * M := by exact_mod_cast hc
  have h2dvd : (2 : ℤ) ∣ 4 * L₁ := ⟨2 * L₁, by ring⟩
  have h2P : (2 : ℤ) ∣ P := dvd_trans ⟨2 * L, by ring⟩ hPLZ
  -- the interiors
  obtain ⟨x, X0, X1, X2, X3, X4, X5⟩ := section_labels hL hLM hM hw hw5 R Z hR hRZ hZ2 hZn a ha hainj
    (fun i => P + g (y i 3)) (fun i => g (y i (2 * w + 16)))
    (fun i hi => even_iff_two_dvd.2 (dvd_add h2P (h2dvd.trans (K5' i hi).1)))
    (fun i hi => even_iff_two_dvd.2 (h2dvd.trans (K5' i hi).2.2.2.1))
    (fun i hi => hWpos.trans_le (K5' i hi).2.2.2.2.1) (L * (400 * (r + 1))) le_rfl
    (fun i hi => by have := (K5' i hi).2.1; show _ ≤ (P : ℤ) + g (y i 3); linarith)
    (fun i hi => by have := (K5' i hi).2.2.2.2.2; show g (y i (2 * w + 16)) + _ ≤ _; linarith)
  obtain ⟨J, hJ⟩ : ∃ J, J = range r ×ˢ range (2 * w + 12) := ⟨_, rfl⟩
  have mJ : ∀ q, q ∈ J ↔ q.1 < r ∧ q.2 < 2 * w + 12 := fun q => by
    rw [hJ, mem_product, mem_range, mem_range]
  have hJinj : Set.InjOn (fun q : ℕ × ℕ => y q.1 (q.2 + 4)) J := fun q hq q' hq' e => by
    have h1 := (mJ q).1 hq
    have h2 := (mJ q').1 hq'
    have := hyinj _ h1.1 _ (by omega) _ h2.1 _ (by omega) e
    exact Prod.ext this.1 (by omega)
  have hBC : B ⊆ C := fun z hz => by
    rcases (hB z).1 hz with h | ⟨i, hi, k, hk, rfl⟩
    · exact ((hC₂ z).1 h).1
    · obtain ⟨k', h1, h2, -⟩ := hSy k hk
      rw [h2]; exact (hyC i hi _ (by omega)).1
  have hintB : ∀ i < r, ∀ k < 2 * w + 12, y i (k + 4) ∉ B := fun i hi k hk h => by
    rcases (hB _).1 h with h | ⟨i', hi', k', hk', e⟩
    · exact ((hC₂ _).1 h).2 i hi (k + 3) (by omega) rfl
    · obtain ⟨m, h1, h2, h3⟩ := hSy k' hk'
      rw [h2] at e
      have := (hyinj i hi _ (by omega) i' hi' _ (by omega) e).2
      split_ifs at h3 <;> omega
  have hBint : ∀ z ∈ C, z ∉ B → ∃ i < r, ∃ k < 2 * w + 12, z = y i (k + 4) := fun z hz hzB => by
    have h1 : z ∉ C₂ := fun h => hzB ((hB z).2 (Or.inl h))
    rw [hC₂] at h1
    push_neg at h1
    obtain ⟨i, hi, k, hk, e⟩ := h1 hz
    by_cases h3 : k < 3
    · refine absurd ((hB z).2 (Or.inr ⟨i, hi, k, by omega, ?_⟩)) hzB
      simp only [S]; rw [if_pos h3, e]
    by_cases h4 : 2 * w + 15 ≤ k
    · refine absurd ((hB z).2 (Or.inr ⟨i, hi, k - (2 * w + 12), by omega, ?_⟩)) hzB
      simp only [S]; rw [if_neg (by omega), e]; congr 1; omega
    · exact ⟨i, hi, k - 3, by omega, by rw [e]; congr 1; omega⟩
  have hCB : C \ B = J.image fun q => y q.1 (q.2 + 4) := by
    ext z
    rw [mem_sdiff, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, hi, k, hk, rfl⟩ := hBint z h1 h2
      exact ⟨(i, k), (mJ _).2 ⟨hi, hk⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := (mJ q).1 hq
      exact ⟨(hyC _ h1 _ (by omega)).1, hintB _ h1 _ h2⟩
  -- the ranks
  obtain ⟨φ₀, hφ₀⟩ := exists_factor J (fun q : ℕ × ℕ => y q.1 (q.2 + 4))
    (fun q => (x q.1 (q.2 + 1)).toNat) hJinj
  obtain ⟨φ, φB, φI⟩ : ∃ φ : V → ℕ,
      (∀ z ∈ B, φ z = if 0 < g z then (g z).toNat else ((P : ℤ) + g z).toNat) ∧
      ∀ i < r, ∀ k < 2 * w + 12, (φ (y i (k + 4)) : ℤ) = x i (k + 1) := by
    refine ⟨fun z => if z ∈ B then (if 0 < g z then (g z).toNat else ((P : ℤ) + g z).toNat)
      else φ₀ z, fun z hz => if_pos hz, fun i hi k hk => ?_⟩
    simp only
    rw [if_neg (hintB i hi k hk), hφ₀ (i, k) ((mJ _).2 ⟨hi, hk⟩)]
    exact Int.toNat_of_nonneg (X1 i hi k hk).1.le
  have F1 : ∀ z ∈ B, z ≠ v →
      (0 < g z ∧ (φ z : ℤ) = g z) ∨ (g z < 0 ∧ (φ z : ℤ) = P + g z) := fun z hz hzv => by
    have h1 := K1.ne z hz hzv
    have h2 := abs_le.1 (K4 z hz)
    rw [φB z hz]
    split_ifs with h
    · exact Or.inl ⟨h, Int.toNat_of_nonneg h.le⟩
    · exact Or.inr ⟨by omega, Int.toNat_of_nonneg (by linarith)⟩
  have hLP : (L₁ : ℤ) ∣ P := dvd_trans ⟨4 * q, by rw [hLZ']; ring⟩ hPLZ
  have hres : ∀ z ∈ C, z ∉ B → (φ z : ZMod L) ∈ R ∪ Z ∧ 0 < φ z ∧ φ z < P := fun z hz hzB => by
    obtain ⟨i, hi, k, hk, rfl⟩ := hBint z hz hzB
    have h1 := φI i hi k hk
    have h2 := X1 i hi k hk
    have h3 := X3 i hi k hk
    have h4 := (K5' i hi).2.2.1
    refine ⟨?_, by omega, by zify; rw [h1]; linarith [h2.2]⟩
    rw [← h1, Int.cast_natCast] at h3
    split_ifs at h3
    · exact mem_union_right _ h3
    · exact mem_union_left _ h3
  have hnz : ∀ z ∈ C, z ∉ B → ¬ L₁ ∣ φ z := fun z hz hzB => h₁ _ (hres z hz hzB).1
  have hz0 : ∀ z ∈ B, z ≠ v → L₁ ∣ φ z := fun z hz hzv => by
    have h1 : (L₁ : ℤ) ∣ g z := (Dvd.intro_left 2 rfl).trans (K3 z hz).1
    have h2 : (L₁ : ℤ) ∣ φ z := by
      rcases F1 z hz hzv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
      · exact h1
      · exact dvd_add hLP h1
    exact_mod_cast h2
  have hBcard : B.card ≤ s + 6 * r := by
    have h1 : B ⊆ C₂ ∪ (range r ×ˢ range 6).image fun q => S q.1 q.2 := fun z hz => by
      rcases (hB z).1 hz with h | ⟨i, hi, k, hk, rfl⟩
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.2 ⟨(i, k), by simp [hi, hk], rfl⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have h2 := card_image_le (s := range r ×ˢ range 6) (f := fun q => S q.1 q.2)
    rw [card_product, card_range, card_range] at h2
    omega
  refine ⟨g, B, φ, hBC, K1.root, K1.zero, hBcard, fun z hz => ⟨(hB z).2 (Or.inl hz), K2 z hz⟩,
    fun z hz => ⟨(K3 z hz).1, K4 z hz⟩, fun z hz => (K3 z hz).2, F1, hres, ?_, fun z hz hzB hzZ => ?_, ?_, fun Q hQ => ?_⟩
  · intro a ha b hb e
    rw [mem_coe, mem_erase] at ha hb
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · refine K1.inj a haB b hbB ?_
      have e' : (φ a : ℤ) = φ b := by exact_mod_cast e
      have h1 := abs_le.1 (K4 a haB)
      have h2 := abs_le.1 (K4 b hbB)
      rcases F1 a haB ha.1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        rcases F1 b hbB hb.1 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> rw [h4, h6] at e'
      · rw [e']
      · linarith
      · linarith
      · rw [add_left_cancel e']
    · exact absurd (e ▸ hz0 a haB ha.1) (hnz b hb.2 hbB)
    · exact absurd (e.symm ▸ hz0 b hbB hb.1) (hnz a ha.2 haB)
    · obtain ⟨i, hi, k, hk, rfl⟩ := hBint a ha.2 haB
      obtain ⟨i', hi', k', hk', rfl⟩ := hBint b hb.2 hbB
      have h1 : x i (k + 1) = x i' (k' + 1) := by
        rw [← φI i hi k hk, ← φI i' hi' k' hk']; exact_mod_cast e
      obtain ⟨rfl, rfl⟩ := X2 i hi k hk i' hi' k' hk' h1
      rfl
  · obtain ⟨i, hi, k, hk, rfl⟩ := hBint z hz hzB
    have h1 := φI i hi k hk
    have h3 := X3 i hi k hk
    rw [← h1, Int.cast_natCast] at h3
    by_cases h : 5 ≤ k ∧ k < 2 * w + 7
    · exact ⟨i, hi, by rw [h1]; exact X5 i hi k hk h.1 h.2⟩
    · rw [if_neg h] at h3; exact (disjoint_left.1 hRZ h3 hzZ).elim
  · have h1 : ((range r ×ˢ range (2 * w + 2)).image fun q => y q.1 (q.2 + 5 + 4)) ⊆
        (C \ B).filter fun x => (φ x : ZMod L) ∈ Z := fun z hz => by
      obtain ⟨⟨i, k⟩, hq, rfl⟩ := mem_image.1 hz
      obtain ⟨hi, hk⟩ := mem_product.1 hq
      have hi := mem_range.1 hi
      have hk := mem_range.1 hk
      simp only at hi hk ⊢
      have h3 := X3 i hi (k + 5) (by omega)
      rw [if_pos (by omega), ← φI i hi (k + 5) (by omega), Int.cast_natCast] at h3
      exact mem_filter.2 ⟨mem_sdiff.2 ⟨(hyC i hi _ (by omega)).1, hintB i hi (k + 5) (by omega)⟩, h3⟩
    refine le_trans (le_of_eq ?_) (card_le_card h1)
    rw [card_image_of_injOn, card_product, card_range, card_range]
    intro q hq q' hq' e
    simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at hq hq'
    have := hyinj _ hq.1 _ (by omega) _ hq'.1 _ (by omega) e
    exact Prod.ext this.1 (by omega)
  -- the balance
  have hT : ∀ i < r, y i (2 * w + 16) ∈ B := fun i hi =>
    (hB _).2 (Or.inr ⟨i, hi, 3, by omega, rfl⟩)
  have h3B : ∀ i < r, y i 3 ∈ B := fun i hi => (hB _).2 (Or.inr ⟨i, hi, 2, by omega, rfl⟩)
  have hpB : ∀ z ∈ B, z ≠ v → (∀ i < r, z ≠ y i (2 * w + 16)) → p z ∈ B := fun z hz hzv h => by
    by_contra h1
    obtain ⟨i, hi, k, hk, e⟩ := hBint _ (hin z (hBC hz) hzv) h1
    have h2 := hbare i hi (k + 4) (by omega) z (hBC hz) hzv e
    by_cases h3 : k + 1 < 2 * w + 12
    · exact hintB i hi (k + 1) h3 (by rw [show k + 1 + 4 = k + 4 + 1 by omega, ← h2]; exact hz)
    · exact h i hi (by rw [h2]; congr 1; omega)
  obtain ⟨Q₃, hQ₃⟩ : ∃ Q₃ : V → ℕ, (∀ i < r, Q₃ (y i (2 * w + 16)) = 0) ∧
      ∀ z, (∀ i < r, z ≠ y i (2 * w + 16)) → Q₃ z = Q z :=
    ⟨fun z => if ∃ i < r, z = y i (2 * w + 16) then 0 else Q z,
      fun i hi => if_pos ⟨i, hi, rfl⟩, fun z hz => if_neg fun ⟨i, hi, e⟩ => hz i hi e⟩
  obtain ⟨Δ, lab, lg, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11⟩ := port_classes K1 (P := P)
    (fun z hz => by have := K4 z hz; linarith) φ Q₃ F1 fun z hz hzv => by
      by_cases h : ∃ i < r, z = y i (2 * w + 16)
      · obtain ⟨i, hi, rfl⟩ := h
        left; rw [hQ₃.1 i hi, hp₃.1 i hi, K1.zero]; rfl
      · push_neg at h
        rw [hQ₃.2 z h, hp₃.2 z h]
        exact (hQ z (hBC hz) hzv).1 (hpB z hz hzv h)
  have D3' : ∀ d ∈ Δ, 2 * L₁ ∣ d := fun d hd => by
    obtain ⟨z, hz, -, rfl⟩ := (D1 d).1 hd
    have := Int.natAbs_dvd_natAbs.2 (K3 z hz).1
    simpa [Int.natAbs_mul] using this
  have hsd : C.erase v \ B.erase v = C \ B := by
    ext z; simp only [mem_sdiff, mem_erase, not_and]
    exact ⟨fun h => ⟨h.1.2, h.2 h.1.1⟩, fun h => ⟨⟨fun e => h.2 (e ▸ K1.root), h.1⟩, fun _ => h.2⟩⟩
  have hsplit : ∀ ψ : V → ℕ, (C.erase v).val.map ψ = (C \ B).val.map ψ + (B.erase v).val.map ψ :=
    fun ψ => by
      rw [val_map_sum, val_map_sum, val_map_sum, ← sum_sdiff (erase_subset_erase v hBC), hsd]
  refine ⟨Δ, lab, lg, D1, D2, fun d hd => ⟨(D3 d hd).1, (D3 d hd).2, D3' d hd⟩, D4,
    fun z hz hzv hpz => ?_, D6, D7, by rw [hsplit, D8], ?_, fun d hd z hz hzv e => ?_,
    fun d hd e => ?_⟩
  · have h : ∀ i < r, z ≠ y i (2 * w + 16) := fun i hi e => by
      rw [e, hch i hi (2 * w + 15) (by omega)] at hpz
      exact (hyC i hi _ (by omega)).2 hpz
    have h1 := (D5 z hz hzv).2
    rwa [hp₃.2 z h, hpz, K1.zero, sub_zero, hQ₃.2 z h] at h1
  · -- lengths
    have φZ : ∀ i < r, ∀ k < 2 * w + 13, (φ (y i (k + 4)) : ℤ) = x i (k + 1) := fun i hi k hk => by
      by_cases h : k < 2 * w + 12
      · exact φI i hi k h
      · obtain rfl : k = 2 * w + 12 := by omega
        rw [show 2 * w + 12 + 4 = 2 * w + 16 by omega, show 2 * w + 12 + 1 = 2 * w + 13 by omega,
          (X0 i hi).2]
        rcases F1 _ (hT i hi) (hyC i hi _ (by omega)).2 with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact h1
        · have := (K5' i hi).2.2.2.2.1; linarith
    have QZ : ∀ i < r, ∀ k < 2 * w + 13, (Q (y i (k + 4)) : ℤ) = x i k := fun i hi k hk => by
      obtain ⟨h1, h2⟩ := hQ (y i (k + 4)) (hyC i hi _ (by omega)).1 (hyC i hi _ (by omega)).2
      rw [hch i hi (k + 3) (by omega)] at h1 h2
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [(X0 i hi).1]
        rcases h1 (h3B i hi) with h | h
        · have := (K5' i hi).2.2.1
          have h' : (0 : ℤ) ≤ Q (y i (0 + 4)) := Int.natCast_nonneg _
          rw [h] at h'
          have h'' : (0 : ℤ) ≤ g (y i 3) := h'
          linarith
        · exact h
      · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [h2 (hintB i hi m (by omega))]
        exact φI i hi m (by omega)
    obtain ⟨T, hTdef⟩ : ∃ T, T = (range r).image fun i => y i (2 * w + 16) := ⟨_, rfl⟩
    have hTB : T ⊆ B.erase v := fun z hz => by
      rw [hTdef] at hz
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hz
      exact mem_erase.2 ⟨(hyC i (mem_range.1 hi) _ (by omega)).2, hT i (mem_range.1 hi)⟩
    have sT : ∀ ψ : V → ℕ, ∑ z ∈ T, ({ψ z} : Multiset ℕ) =
        ∑ i ∈ range r, {ψ (y i (2 * w + 16))} := fun ψ => by
      rw [hTdef, sum_image]
      exact fun i hi j hj e => (hyinj i (mem_range.1 hi) _ (by omega) j (mem_range.1 hj) _ (by omega) e).1
    have sI : ∀ ψ : V → ℕ, ∑ z ∈ C \ B, ({ψ z} : Multiset ℕ) =
        ∑ i ∈ range r, ∑ k ∈ range (2 * w + 12), {ψ (y i (k + 4))} := fun ψ => by
      rw [hCB, sum_image hJinj, hJ, sum_product]
    have key : ∑ i ∈ range r, ∑ k ∈ range (2 * w + 13),
        ({len s(φ (y i (k + 4)), Q (y i (k + 4)))} : Multiset ℕ) =
        ∑ i ∈ range r, (∑ k ∈ range (2 * w + 12), ({φ (y i (k + 4))} : Multiset ℕ) +
          {φ (y i (2 * w + 16))}) := by
      have h1 := sum_congr rfl fun i (hi : i ∈ range r) => X4 i (mem_range.1 hi)
      rw [sum_add_distrib, sum_add_distrib, hcls] at h1
      have h2 := congrArg (Multiset.mapAddMonoidHom Int.toNat) (add_right_cancel h1)
      rw [map_sum, map_sum] at h2
      refine Eq.trans (sum_congr rfl fun i hi => ?_) (h2.trans (sum_congr rfl fun i hi => ?_))
      · rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map, ← range_val, val_map_sum]
        refine sum_congr rfl fun k hk => congrArg _ ?_
        have h3 := φZ i (mem_range.1 hi) k (mem_range.1 hk)
        have h4 := QZ i (mem_range.1 hi) k (mem_range.1 hk)
        simp only [Function.comp_apply]
        rw [← h3, ← h4, ← len_cast, Int.toNat_natCast]
      · rw [Multiset.coe_mapAddMonoidHom, Multiset.map_add, Multiset.map_map, ← range_val,
          val_map_sum, Multiset.map_singleton]
        congr 1
        · refine sum_congr rfl fun k hk => congrArg _ ?_
          simp only [Function.comp_apply]
          rw [← φI i (mem_range.1 hi) k (mem_range.1 hk), Int.toNat_natCast]
        · have h3 := φZ i (mem_range.1 hi) (2 * w + 12) (by omega)
          rw [show 2 * w + 12 + 4 = 2 * w + 16 by omega, show 2 * w + 12 + 1 = 2 * w + 13 by omega,
            (X0 i (mem_range.1 hi)).2] at h3
          rw [← h3, Int.toNat_natCast]
    rw [hsplit, ← D9, val_map_sum, val_map_sum, val_map_sum, val_map_sum, ← sum_sdiff hTB,
      ← sum_sdiff (f := fun z => ({len s(φ z, Q₃ z)} : Multiset ℕ)) hTB, sT, sT, sI, sI]
    have h5 : ∑ z ∈ B.erase v \ T, ({len s(φ z, Q₃ z)} : Multiset ℕ) =
        ∑ z ∈ B.erase v \ T, {len s(φ z, Q z)} := sum_congr rfl fun z hz => by
      rw [hQ₃.2 z fun i hi e => (mem_sdiff.1 hz).2 (by
        rw [hTdef, e]; exact mem_image_of_mem _ (mem_range.2 hi))]
    have h6 : ∑ i ∈ range r, ({len s(φ (y i (2 * w + 16)), Q₃ (y i (2 * w + 16)))} : Multiset ℕ) =
        ∑ i ∈ range r, {φ (y i (2 * w + 16))} := sum_congr rfl fun i hi => by
      rw [hQ₃.1 i (mem_range.1 hi), len_mk]; congr 1; omega
    rw [h5, h6]
    simp only [sum_range_succ _ (2 * w + 12), sum_add_distrib] at key
    rw [show 2 * w + 12 + 4 = 2 * w + 16 by omega] at key
    rw [add_left_comm, key]
    abel
  · by_cases hzB : z ∈ B
    · exact D10 d hd z hzB hzv e
    · refine absurd ?_ (hnz z hz hzB)
      have h1 : L₁ ∣ d := (Dvd.intro_left 2 rfl).trans (D3' d hd)
      rcases e with e | e <;> rw [e]
      · exact h1
      · exact Nat.dvd_sub (by exact_mod_cast hLP) h1
  · obtain ⟨z, hz, hzv, h1, h2⟩ := D11 d hd e
    have h : ∀ i < r, z ≠ y i (2 * w + 16) := fun i hi e' => by
      rw [e', hp₃.1 i hi, K1.zero] at h2
      omega
    rw [hQ₃.2 z h, hp₃.2 z h] at h1
    rw [hp₃.2 z h] at h2
    exact ⟨z, hBC hz, hzv, hpB z hz hzv h, h1, h2⟩

theorem exists_modular {C : Finset V} {v : V} {p : V → V} (hv : v ∈ C)
    (hin : ∀ x ∈ C, x ≠ v → p x ∈ C) (κ : V → ℕ) (hκ : Set.InjOn κ C)
    (hdec : ∀ x ∈ C, x ≠ v → κ (p x) < κ x)
    {L M w r : ℕ} (hL : 0 < L) (hLM : L ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    (R Z : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hZ2 : ∀ z ∈ Z, 2 * z ∈ Z) (hZn : ∀ z ∈ Z, -z ∈ Z)
    (h0R : 0 ∉ R) (h0Z : 0 ∉ Z)
    (a : ℕ → ℕ) (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z)
    (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    (y : ℕ → ℕ → V) (hyC : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ v)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20,
      y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x ∈ C, x ≠ v → p x = y i k → x = y i (k + 1))
    (tag : V) (htag : ∀ i < r, ∀ k < 2 * w + 20, y i k ≠ tag)
    {P W s : ℕ} (hs : C.card ≤ s + r * (2 * w + 18)) (hPL : 4 * L ∣ P)
    (hW : L * (1000 * (s + 6 * r + 1)) ≤ W) (hWs : 16 * L * (256 * s + 1032) ≤ W)
    (hWP : 8 * W < P) (hU : (w + 9) * M + L * (400 * (r + 1)) + 2 * W ≤ P)
    (hc : 2 * W + L * (400 * (r + 1)) ≤ (w + 1) * M) :
    ∃ (g : V → ℤ) (B : Finset V) (φ : V → ℕ), B ⊆ C ∧ v ∈ B ∧ g v = 0 ∧ B.card ≤ s + 6 * r ∧
      (tag ∈ C → tag ≠ v → 0 < g tag) ∧
      (∀ x ∈ B, (2 * L : ℤ) ∣ g x ∧ |g x| ≤ 2 * W) ∧
      (∀ x ∈ B, x ≠ v → (0 < g x ∧ (φ x : ℤ) = g x) ∨ (g x < 0 ∧ (φ x : ℤ) = P + g x)) ∧
      (∀ x ∈ C, x ∉ B → (φ x : ZMod L) ∈ R ∪ Z ∧ 0 < φ x ∧ φ x < P) ∧
      Set.InjOn φ (C.erase v : Finset V) ∧
      (∀ x ∈ C, (∀ i < r, ∀ k < 2 * w + 20, x ≠ y i k) →
        x ∈ B ∧ (4 * L : ℤ) ∣ g x ∧ |g x| ≤ 4 * L * (256 * s + 1032)) ∧
      ∀ Q : V → ℕ, (∀ x ∈ C, x ≠ v → (p x ∈ B → (Q x : ℤ) = g (p x) ∨ (Q x : ℤ) = P + g (p x)) ∧
          (p x ∉ B → Q x = φ (p x))) →
        ∃ (Δ : Finset ℕ) (lab lg : ℕ → ℕ),
          (∀ d, d ∈ Δ ↔ ∃ x ∈ B, x ≠ v ∧ (g x).natAbs = d) ∧ Δ.card + 1 = B.card ∧
          (∀ d ∈ Δ, 0 < d ∧ 4 * d < P ∧ 2 * L ∣ d) ∧
          (∀ x ∈ B, x ≠ v → lab (g x).natAbs = φ x) ∧
          (∀ x ∈ B, x ≠ v → p x = v → lg (g x).natAbs = len s(φ x, Q x)) ∧
          (∀ d ∈ Δ, lab d = d ∨ lab d = P - d) ∧
          (∀ d ∈ Δ, lg d = d ∨ lg d = P - d ∨ lg d = P + d) ∧
          (C.erase v).val.map φ = (C \ B).val.map φ + Δ.val.map lab ∧
          ((C.erase v).val.map fun x => len s(φ x, Q x)) = (C \ B).val.map φ + Δ.val.map lg ∧
          (∀ d ∈ Δ, ∀ x ∈ C, x ≠ v → (φ x = d ∨ φ x = P - d) → φ x = lab d) ∧
          ∀ d ∈ Δ, lg d = P + d →
            ∃ x ∈ C, x ≠ v ∧ p x ∈ B ∧ (Q x : ℤ) = P + g (p x) ∧ (d : ℤ) < g (p x) := by
  classical
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : Finset V, ∀ x, x ∈ C₂ ↔ x ∈ C ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1) :=
    ⟨C.filter fun x => ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1), fun x => mem_filter⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂ : V → V, (∀ i < r, p₂ (y i (2 * w + 19)) = v) ∧
      ∀ x, (∀ i < r, x ≠ y i (2 * w + 19)) → p₂ x = p x :=
    ⟨fun x => if ∃ i < r, x = y i (2 * w + 19) then v else p x,
      fun i hi => if_pos ⟨i, hi, rfl⟩, fun x hx => if_neg fun ⟨i, hi, e⟩ => hx i hi e⟩
  have hout : ∀ x ∈ C, (∀ i < r, ∀ k < 2 * w + 20, x ≠ y i k) → x ∈ C₂ := fun x hx h =>
    (hC₂ x).2 ⟨hx, fun i hi k hk => h i hi (k + 1) (by omega)⟩
  obtain ⟨hv₂, hin₂, hdec₂⟩ := cut_sections hv hin κ hdec y hyC hbare hC₂ hp₂
  have hcard := card_cut y hyC hyinj hC₂ hs
  have hcZ : (C₂.card : ℤ) ≤ s := by exact_mod_cast hcard
  have hLZ : (0 : ℤ) < L := by exact_mod_cast hL
  obtain ⟨g₀, G1, G2, G3, G4⟩ := exists_scons' (p := p₂) hv₂ hin₂ κ (hκ.mono fun x hx => ((hC₂ x).1 hx).1) hdec₂ hL tag
  have G4' : ∀ x ∈ C₂, |g₀ x| ≤ 4 * L * (256 * s + 1032) := fun x hx => (G4 x hx).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by linarith) : (4 * L : ℤ) * (256 * C₂.card + 1032) ≤ 4 * L * (256 * s + 1032))
  have hWsZ : (16 * L * (256 * s + 1032) : ℤ) ≤ W := by exact_mod_cast hWs
  obtain ⟨g, B, φ, h1, h2, h3, h4, h5, h6, -, h7, h8, h9, -, -, h10⟩ := exists_modular_from hin hL (L₁ := L) (q := 1) (mul_one L).symm
    univ (mem_univ _) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hLM hM hw hw5 R Z hR hRZ hZ2 hZn
    (fun m h h' => by
      rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 h'] at h
      exact (mem_union.1 h).elim h0R h0Z) a ha hainj hcls y hyC hyinj hch hbare hC₂ hp₂ G1 G3 (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    (fun x hx => by have := G4' x hx; linarith) hs hPL hW hWP hU hc
  refine ⟨g, B, φ, h1, h2, h3, h4, fun h h' => ?_, h6, h7, h8, h9, fun x hx h => ?_, h10⟩
  · have := hout tag h fun i hi k hk e => htag i hi k hk e.symm
    rw [(h5 _ this).2]; exact G2 this h'
  · have := hout x hx h
    rw [(h5 _ this).2]; exact ⟨(h5 _ this).1, G3 x this, G4' x this⟩

end LargeTrees.ManyLeaves
