import LargeTrees.LongChains.Hubs.FrozenForest

/-!
# Class 4: labels for the frozen forest with two sides

Every frozen unit is low (`lw`) or high. `P`: contact sites, `Z`: hubs and other units with labels fixed in advance; both are low. No link joins two high units; links between two low units are allowed.
**`forest_lab2`**: `P` gets `1 .. |P|`, `Z` gets `Λ 3^a`, all others larger labels outside `Bad`. Differences along low-low links are different, and differences along low-high links are different.
Order: `P`, `Z`; low units with a high parent, sorted by parent; low units with a low parent, one after the other from the top (`pt_greedy`); high units by `blk_greedy`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {Θ : Type} [Fintype Θ]

/-- **Units placed one after the other, parents first.** Each new link gets a new length outside `S₀`. -/
theorem pt_greedy (par : Θ → Option Θ) (rk : Θ → ℕ) (hr : ∀ i j, par i = some j → rk j < rk i) (G : Θ → Prop) (k₁ : Θ → ℕ) (Bad S₀ : Finset ℕ) {F M : ℕ} (hM : Bad.card + 3*Fintype.card Θ + 2*S₀.card < M) :
    ∃ k : Θ → ℕ, (∀ i, ¬ G i → k i = k₁ i) ∧ (∀ i, G i → (F ≤ k i ∧ k i < F + M) ∧ k i ∉ Bad) ∧ (∀ i i', G i → G i' → k i = k i' → i = i') ∧ (∀ i j, G i → par i = some j → ((k i : ℤ) - k j).natAbs ∉ S₀) ∧
      ∀ i i' j j', G i → G i' → par i = some j → par i' = some j' → ((k i : ℤ) - k j).natAbs = ((k i' : ℤ) - k j').natAbs → i = i' := by
  suffices hs : ∀ s : Finset Θ, (∀ i ∈ s, G i) → ∃ k : Θ → ℕ, (∀ i, i ∉ s → k i = k₁ i) ∧ (∀ i ∈ s, (F ≤ k i ∧ k i < F + M) ∧ k i ∉ Bad) ∧ (∀ i ∈ s, ∀ i' ∈ s, k i = k i' → i = i') ∧ (∀ i ∈ s, ∀ j, (j ∈ s ∨ ¬ G j) → par i = some j → ((k i : ℤ) - k j).natAbs ∉ S₀) ∧
      ∀ i ∈ s, ∀ i' ∈ s, ∀ j j', (j ∈ s ∨ ¬ G j) → (j' ∈ s ∨ ¬ G j') → par i = some j → par i' = some j' → ((k i : ℤ) - k j).natAbs = ((k i' : ℤ) - k j').natAbs → i = i' by
    obtain ⟨k, a, b, c, d, e⟩ := hs (univ.filter G) fun i hi => (mem_filter.1 hi).2
    have m : ∀ {i}, i ∈ univ.filter G ↔ G i := fun {i} => by simp
    have o : ∀ j, j ∈ univ.filter G ∨ ¬ G j := fun j => by rw [m]; exact em _
    exact ⟨k, fun i hi => a i (mt m.1 hi), fun i hi => b i (m.2 hi), fun i i' hi hi' => c i (m.2 hi) i' (m.2 hi'), fun i j hi => d i (m.2 hi) j (o j), fun i i' j j' hi hi' => e i (m.2 hi) i' (m.2 hi') j j' (o j) (o j')⟩
  intro s
  refine induction_on_max_value rk s (fun _ => ⟨k₁, by simp, by simp, by simp, by simp, by simp⟩) fun u s hu hmax ih hG => ?_
  obtain ⟨k, a, b, c, d, e⟩ := ih fun i hi => hG i (mem_insert_of_mem hi)
  -- label of the parent, used lengths
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = (par u).elim 0 k := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = S₀ ∪ s.image fun i => ((k i : ℤ) - ((par i).elim 0 k : ℕ)).natAbs := ⟨_, rfl⟩
  have cs : s.card ≤ Fintype.card Θ := card_le_univ _
  have cU : U.card ≤ S₀.card + s.card := by rw [hU]; exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  obtain ⟨Bd, hBd⟩ : ∃ Bd : Finset ℕ, Bd = Bad ∪ (s.image k ∪ (U.image (fun l => w + l) ∪ U.image fun l => w - l)) := ⟨_, rfl⟩
  have cB : Bd.card < (Ico F (F+M)).card := by
    rw [hBd, Nat.card_Ico]
    have t1 := card_union_le Bad (s.image k ∪ (U.image (fun l => w + l) ∪ U.image fun l => w - l))
    have t2 := card_union_le (s.image k) (U.image (fun l => w + l) ∪ U.image fun l => w - l)
    have t3 := card_union_le (U.image fun l => w + l) (U.image fun l => w - l)
    have t4 : (s.image k).card ≤ s.card := card_image_le
    have t5 : (U.image fun l => w + l).card ≤ U.card := card_image_le
    have t6 : (U.image fun l => w - l).card ≤ U.card := card_image_le
    omega
  obtain ⟨v, hv, hv'⟩ := exists_mem_not_mem_of_card_lt_card cB
  rw [mem_Ico] at hv
  rw [hBd] at hv'; simp only [mem_union, not_or] at hv'
  obtain ⟨v1, v2, v3, v4⟩ := hv'
  have vU : ((v:ℤ) - w).natAbs ∉ U := fun h => by
    rcases le_total w v with g | g
    · exact v3 (mem_image.2 ⟨_, h, by omega⟩)
    · exact v4 (mem_image.2 ⟨_, h, by omega⟩)
  have ku : Function.update k u v u = v := Function.update_self ..
  have ko : ∀ i, i ≠ u → Function.update k u v i = k i := fun i hi => Function.update_of_ne hi ..
  have ks : ∀ i ∈ s, i ≠ u := fun i hi h => hu (h ▸ hi)
  have pj : ∀ {j}, (j ∈ insert u s ∨ ¬ G j) → ∀ i ∈ insert u s, par i = some j → j ≠ u ∧ (j ∈ s ∨ ¬ G j) := fun {j} hj i hi h => by
    have h1 : j ≠ u := fun h2 => by
      have h3 := hr i j h
      rcases mem_insert.1 hi with g | g
      · rw [g, h2] at h3; exact lt_irrefl _ h3
      · have := hmax i g; rw [h2] at h3; omega
    exact ⟨h1, hj.imp_left fun h2 => (mem_insert.1 h2).resolve_left h1⟩
  have lo : ∀ i ∈ s, ∀ j, par i = some j → ((k i : ℤ) - k j).natAbs ∈ U := fun i hi j h => by
    rw [hU]; exact mem_union_right _ (mem_image.2 ⟨i, hi, by rw [h]; rfl⟩)
  have wj : ∀ j, par u = some j → w = k j := fun j h => by rw [hw, h]; rfl
  refine ⟨Function.update k u v, fun i hi => ?_, fun i hi => ?_, fun i hi i' hi' h => ?_, fun i hi j hj h => ?_, fun i hi i' hi' j j' hj hj' h h' hh => ?_⟩
  · rw [mem_insert, not_or] at hi; rw [ko i hi.1]; exact a i hi.2
  · rcases mem_insert.1 hi with g | g
    · rw [g, ku]; exact ⟨hv, v1⟩
    · rw [ko i (ks i g)]; exact b i g
  · rcases mem_insert.1 hi with g | g <;> rcases mem_insert.1 hi' with g' | g'
    · rw [g, g']
    · rw [g, ku, ko i' (ks i' g')] at h; exact absurd (mem_image.2 ⟨i', g', h.symm⟩) v2
    · rw [g', ku, ko i (ks i g)] at h; exact absurd (mem_image.2 ⟨i, g, h⟩) v2
    · rw [ko i (ks i g), ko i' (ks i' g')] at h; exact c i g i' g' h
  · obtain ⟨h1, h2⟩ := pj hj i hi h
    rw [ko j h1]
    rcases mem_insert.1 hi with g | g
    · rw [g, ku]; rw [g] at h; rw [← wj j h]; exact fun h3 => vU (hU ▸ mem_union_left _ h3)
    · rw [ko i (ks i g)]; exact d i g j h2 h
  · obtain ⟨h1, h2⟩ := pj hj i hi h; obtain ⟨h1', h2'⟩ := pj hj' i' hi' h'
    rw [ko j h1, ko j' h1'] at hh
    rcases mem_insert.1 hi with g | g <;> rcases mem_insert.1 hi' with g' | g'
    · rw [g, g']
    · rw [g, ku, ko i' (ks i' g')] at hh; rw [g] at h; rw [← wj j h] at hh; exact absurd (hh ▸ lo i' g' j' h') vU
    · rw [g', ku, ko i (ks i g)] at hh; rw [g'] at h'; rw [← wj j' h'] at hh; exact absurd (hh ▸ lo i g j h) vU
    · rw [ko i (ks i g), ko i' (ks i' g')] at hh; exact e i g i' g' j j' h2 h2' h h' hh

theorem pow3_diff {a b c d : ℕ} (h1 : b < a) (h2 : d < c) (h : 3^a + 3^d = 3^c + 3^b) : a = c ∧ b = d := by
  have key : ∀ {a b c d : ℕ}, b < a → 3^a + 3^d = 3^c + 3^b → ¬ c < a := fun {a b c d} h1 h h3 => by
    have e1 : 3^(b+1) ≤ 3^a := Nat.pow_le_pow_right (by norm_num) h1
    have e2 : 3^(c+1) ≤ 3^a := Nat.pow_le_pow_right (by norm_num) h3
    have e3 : 0 < 3^d := by positivity
    have e4 : 0 < 3^a := by positivity
    rw [pow_succ] at e1 e2; omega
  have h3 : a = c := le_antisymm (not_lt.1 (key h1 h)) (not_lt.1 (key h2 h.symm))
  subst h3
  exact ⟨rfl, (Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num) : 2 ≤ 3) (Nat.add_left_cancel h)).symm⟩

/-- Largest label of a unit of `Z`. -/
def omZ (P Z : Θ → Prop) : ℕ := (2*(univ.filter P).card + 2)*3^(univ.filter Z).card

/-- **Labels fixed in advance.** -/
theorem pre_lab (par : Θ → Option Θ) (P Z : Θ → Prop) (hZ : ∀ i, Z i → ¬ P i) :
    ∃ (k₀ : Θ → ℕ) (lo ℓ : Option Θ → ℕ), (∀ i j, P i ∨ Z i → P j ∨ Z j → k₀ i = k₀ j → i = j) ∧ (∀ i, P i → 1 ≤ k₀ i ∧ k₀ i ≤ (univ.filter P).card) ∧ (∀ i, Z i → (univ.filter P).card < k₀ i ∧ k₀ i ≤ omZ P Z) ∧
      (∀ i, P i → lo (par i) ≤ k₀ i ∧ k₀ i < lo (par i) + ℓ (par i)) ∧ ∑ c, ℓ c ≤ (univ.filter P).card ∧
      ∀ i i' j j', P i ∨ Z i → P j ∨ Z j → P i' ∨ Z i' → P j' ∨ Z j' → i ≠ j → i' ≠ j' → ¬ (P i ∧ P j) → ¬ (P i' ∧ P j') → ((k₀ i : ℤ) - k₀ j).natAbs = ((k₀ i' : ℤ) - k₀ j').natAbs → (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  obtain ⟨kp, lo, ℓ, a1, a2, a3, a4⟩ := sort_lab (E := {i // P i}) (fun i => par i.1) ∅ 1
  have cP : Fintype.card {i // P i} = (univ.filter P).card := Fintype.card_subtype _
  simp only [card_empty, add_zero, cP] at a2 a4
  obtain ⟨n, hn⟩ : ∃ n, n = (univ.filter P).card := ⟨_, rfl⟩
  have eZ := Fintype.equivFinOfCardEq (show Fintype.card {i // Z i} = (univ.filter Z).card from Fintype.card_subtype _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 2*n+2 := ⟨_, rfl⟩
  have hom : omZ P Z = Λ*3^(univ.filter Z).card := by rw [omZ, hΛ, hn]
  rw [hom, ← hn]
  rw [← hn] at a2 a4
  obtain ⟨k₀, hk⟩ : ∃ k₀ : Θ → ℕ, k₀ = fun i => if h : P i then kp ⟨i, h⟩ else if h : Z i then Λ*3^(eZ ⟨i, h⟩).1 else 0 := ⟨_, rfl⟩
  have kP : ∀ i (h : P i), k₀ i = kp ⟨i, h⟩ := fun i h => by rw [hk]; exact dif_pos h
  have kZ : ∀ i (h : Z i), k₀ i = Λ*3^(eZ ⟨i, h⟩).1 := fun i h => by rw [hk]; dsimp only; rw [dif_neg (hZ i h), dif_pos h]
  have bP : ∀ i, P i → 1 ≤ k₀ i ∧ k₀ i ≤ n := fun i h => by rw [kP i h]; have := (a2 ⟨i, h⟩).1; omega
  have L0 : 0 < Λ := by omega
  have bZ : ∀ i, Z i → n < k₀ i ∧ k₀ i ≤ Λ*3^(univ.filter Z).card := fun i h => by
    rw [kZ i h]
    have h1 : Λ*1 ≤ Λ*3^(eZ ⟨i, h⟩).1 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by norm_num))
    exact ⟨by omega, Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (eZ ⟨i, h⟩).2.le)⟩
  have eq3 : ∀ {i j} (h : Z i) (h' : Z j), (eZ ⟨i, h⟩).1 = (eZ ⟨j, h'⟩).1 → i = j := fun {i j} h h' e => congrArg Subtype.val (eZ.injective (Fin.ext e))
  -- every link has one of two normal forms
  have key : ∀ i j, P i ∨ Z i → P j ∨ Z j → i ≠ j → ¬ (P i ∧ P j) →
      (∃ w z, ∃ h : Z z, P w ∧ ((k₀ i : ℤ) - k₀ j).natAbs + k₀ w = Λ*3^(eZ ⟨z, h⟩).1 ∧ ((i = w ∧ j = z) ∨ (i = z ∧ j = w))) ∨
      (∃ z z', ∃ (h : Z z) (h' : Z z'), (eZ ⟨z', h'⟩).1 < (eZ ⟨z, h⟩).1 ∧ ((k₀ i : ℤ) - k₀ j).natAbs + Λ*3^(eZ ⟨z', h'⟩).1 = Λ*3^(eZ ⟨z, h⟩).1 ∧ ((i = z' ∧ j = z) ∨ (i = z ∧ j = z'))) := fun i j hi hj hne hno => by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact absurd ⟨hi, hj⟩ hno
    · refine .inl ⟨i, j, hj, hi, ?_, .inl ⟨rfl, rfl⟩⟩
      have := bP i hi; have := bZ j hj; rw [← kZ j hj]; omega
    · refine .inl ⟨j, i, hi, hj, ?_, .inr ⟨rfl, rfl⟩⟩
      have := bP j hj; have := bZ i hi; rw [← kZ i hi]; omega
    · have mono : ∀ {a b : ℕ}, a < b → Λ*3^a < Λ*3^b := fun h => Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by norm_num) h) L0
      rcases lt_trichotomy (eZ ⟨i, hi⟩).1 (eZ ⟨j, hj⟩).1 with g | g | g
      · refine .inr ⟨j, i, hj, hi, g, ?_, .inl ⟨rfl, rfl⟩⟩
        have := mono g; rw [kZ i hi, kZ j hj]; omega
      · exact absurd (eq3 hi hj g) hne
      · refine .inr ⟨i, j, hi, hj, g, ?_, .inr ⟨rfl, rfl⟩⟩
        have := mono g; rw [kZ i hi, kZ j hj]; omega
  have cmp : ∀ {a b x y : ℕ}, x < Λ → y < Λ → Λ*a + x = Λ*b + y → a = b ∧ x = y := fun {a b x y} hx hy h => by
    have h1 : (Λ*a + x)/Λ = (Λ*b + y)/Λ := by rw [h]
    rw [Nat.mul_add_div L0, Nat.mul_add_div L0, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, add_zero, add_zero] at h1
    subst h1; exact ⟨rfl, by omega⟩
  refine ⟨k₀, lo, ℓ, fun i j hi hj h => ?_, bP, bZ, fun i h => ?_, a4, fun i i' j j' hi hj hi' hj' ne ne' no no' hh => ?_⟩
  · rcases hi with hi | hi <;> rcases hj with hj | hj
    · rw [kP i hi, kP j hj] at h; exact congrArg Subtype.val (a1 h)
    · have := bP i hi; have := bZ j hj; omega
    · have := bP j hj; have := bZ i hi; omega
    · rw [kZ i hi, kZ j hj] at h
      exact eq3 hi hj (Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.eq_of_mul_eq_mul_left L0 h))
  · rw [kP i h]; exact a3 ⟨i, h⟩
  · rcases key i j hi hj ne no with ⟨w, z, h, pw, e1, r⟩ | ⟨z, z', h, h', lt, e1, r⟩ <;> rcases key i' j' hi' hj' ne' no' with ⟨w₂, z₂, h₂, pw₂, e₂, r₂⟩ | ⟨z₂, z₂', h₂, h₂', lt₂, e₂, r₂⟩
    · have b1 := bP w pw; have b2 := bP w₂ pw₂
      rw [hh] at e1
      obtain ⟨c1, c2⟩ := cmp (a := 3^(eZ ⟨z, h⟩).1) (b := 3^(eZ ⟨z₂, h₂⟩).1) (x := k₀ w₂) (y := k₀ w) (by omega) (by omega) (by omega)
      have d1 : z = z₂ := eq3 h h₂ (Nat.pow_right_injective (by norm_num : 2 ≤ 3) c1)
      have d2 : w = w₂ := by rw [kP w pw, kP w₂ pw₂] at c2; exact (congrArg Subtype.val (a1 c2)).symm
      subst d1 d2
      rcases r with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rcases r₂ with ⟨s, s'⟩ | ⟨s, s'⟩ <;> rw [r, r', s, s'] <;> simp
    · exfalso
      have b1 := bP w pw
      rw [hh] at e1
      have e3 : Λ*(3^(eZ ⟨z, h⟩).1 + 3^(eZ ⟨z₂', h₂'⟩).1) + 0 = Λ*3^(eZ ⟨z₂, h₂⟩).1 + k₀ w := by rw [mul_add]; omega
      have := (cmp (by omega) (by omega) e3).2; omega
    · exfalso
      have b1 := bP w₂ pw₂
      rw [hh] at e1
      have e3 : Λ*(3^(eZ ⟨z₂, h₂⟩).1 + 3^(eZ ⟨z', h'⟩).1) + 0 = Λ*3^(eZ ⟨z, h⟩).1 + k₀ w₂ := by rw [mul_add]; omega
      have := (cmp (by omega) (by omega) e3).2; omega
    · rw [hh] at e1
      have e3 : Λ*(3^(eZ ⟨z, h⟩).1 + 3^(eZ ⟨z₂', h₂'⟩).1) = Λ*(3^(eZ ⟨z₂, h₂⟩).1 + 3^(eZ ⟨z', h'⟩).1) := by rw [mul_add, mul_add]; omega
      obtain ⟨c1, c2⟩ := pow3_diff lt lt₂ (Nat.eq_of_mul_eq_mul_left L0 e3)
      have d1 := eq3 h h₂ c1; have d2 := eq3 h' h₂' c2
      subst d1 d2
      rcases r with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rcases r₂ with ⟨s, s'⟩ | ⟨s, s'⟩ <;> rw [r, r', s, s'] <;> simp

/-- **Labels for the frozen forest.** -/
theorem forest_lab2 (par : Θ → Option Θ) (rk : Θ → ℕ) (hr : ∀ i j, par i = some j → rk j < rk i) (lw P Z : Θ → Prop) (hP : ∀ i, P i → lw i) (hZ : ∀ i, Z i → lw i ∧ ¬ P i)
    (h1 : ∀ i j, par i = some j → lw i ∨ lw j) (h2 : ∀ i j, par i = some j → P i ∨ Z i → ¬ lw j ∨ P j ∨ Z j) (h3 : ∀ i j, par i = some j → P i → ¬ P j) :
    ∃ k₀ : Θ → ℕ, (∀ i j, P i ∨ Z i → P j ∨ Z j → k₀ i = k₀ j → i = j) ∧ (∀ i, P i → 1 ≤ k₀ i ∧ k₀ i ≤ (univ.filter P).card) ∧ (∀ i, Z i → (univ.filter P).card < k₀ i ∧ k₀ i ≤ omZ P Z) ∧
      ∀ Bad : Finset ℕ, ∃ k : Θ → ℕ, (∀ i, P i ∨ Z i → k i = k₀ i) ∧ Function.Injective k ∧ (∀ i, ¬ (P i ∨ Z i) → omZ P Z < k i ∧ k i ∉ Bad) ∧ (∀ i, k i ≤ 50*(Fintype.card Θ + Bad.card + ((univ.filter Z).card + 1)*(omZ P Z + 1))) ∧
        (∀ i j, lw i → ¬ lw j → k i < k j) ∧ ∀ i i' j j', par i = some j → par i' = some j' → (lw i ∧ lw j ↔ lw i' ∧ lw j') → ((k i : ℤ) - k j).natAbs = ((k i' : ℤ) - k j').natAbs → i = i' := by
  obtain ⟨k₀, lo₀, ℓ₀, a1, a2, a3, a4, a5, a6⟩ := pre_lab par P Z fun i h => (hZ i h).2
  refine ⟨k₀, a1, a2, a3, fun Bad => ?_⟩
  obtain ⟨om, hom⟩ : ∃ om, om = omZ P Z := ⟨_, rfl⟩
  obtain ⟨nP, hnP⟩ : ∃ n, n = (univ.filter P).card := ⟨_, rfl⟩
  obtain ⟨nZ, hnZ⟩ : ∃ n, n = (univ.filter Z).card := ⟨_, rfl⟩
  have omP : nP ≤ om := by
    rw [hom, omZ, ← hnP]; have := Nat.mul_le_mul_left (2*nP+2) (Nat.one_le_pow (univ.filter Z).card 3 (by norm_num)); omega
  rw [← hom] at a3 ⊢; rw [← hnP] at a2 a3 a5; rw [← hnZ]
  let pre : Θ → Prop := fun i => P i ∨ Z i
  have preL : ∀ i, pre i → lw i := fun i h => h.elim (hP i) fun h => (hZ i h).1
  have preB : ∀ i, pre i → k₀ i ≤ om := fun i h => h.elim (fun h => (a2 i h).2.trans omP) fun h => (a3 i h).2
  -- low units with a high parent
  let E₁ : Θ → Prop := fun i => lw i ∧ ¬ pre i ∧ ∃ j, par i = some j ∧ ¬ lw j
  obtain ⟨kE, lo₁, ℓ₁, b1, b2, b3, b4⟩ := sort_lab (E := {i // E₁ i}) (fun i => par i.1) Bad (om+1)
  obtain ⟨n₁, hn₁⟩ : ∃ n, n = Fintype.card {i // E₁ i} := ⟨_, rfl⟩
  rw [← hn₁] at b2 b4
  obtain ⟨nT, hnT⟩ : ∃ n, n = Fintype.card Θ := ⟨_, rfl⟩
  have n1T : n₁ ≤ nT := by rw [hn₁, hnT]; exact Fintype.card_subtype_le _
  obtain ⟨T, hT⟩ : ∃ T, T = nT + Bad.card + (nZ + 1)*(om + 1) := ⟨_, rfl⟩
  have omT : om + 1 + nT + Bad.card ≤ T := by have := Nat.mul_le_mul_right (om+1) (Nat.le_add_left 1 nZ); omega
  rw [← hnT, ← hT]
  -- low units with a low parent
  let G : Θ → Prop := fun i => lw i ∧ ¬ pre i ∧ ¬ E₁ i
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Θ → ℕ, k₁ = fun i => if h : E₁ i then kE ⟨i, h⟩ else k₀ i := ⟨_, rfl⟩
  have k1E : ∀ i (h : E₁ i), k₁ i = kE ⟨i, h⟩ := fun i h => by rw [hk₁]; exact dif_pos h
  have k1P : ∀ i, pre i → k₁ i = k₀ i := fun i h => by rw [hk₁]; exact dif_neg fun h' => h'.2.1 h
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : Finset ℕ, S₀ = univ.image fun i => ((k₀ i : ℤ) - ((par i).elim 0 k₀ : ℕ)).natAbs := ⟨_, rfl⟩
  have cS : S₀.card ≤ nT := by rw [hS₀, hnT]; exact card_image_le.trans (card_univ).le
  obtain ⟨k₂, c1, c2, c3, c4, c5⟩ := pt_greedy par rk hr G k₁ Bad S₀ (F := T) (M := 6*T) (by rw [← hnT]; omega)
  have nG : ∀ {i}, lw i → ¬ G i → pre i ∨ E₁ i := fun {i} h h' => by
    by_contra h4; rw [not_or] at h4; exact h' ⟨h, h4.1, h4.2⟩
  have GP : ∀ {i}, pre i → ¬ G i := fun h h' => h'.2.1 h
  have GE : ∀ {i}, E₁ i → ¬ G i := fun h h' => h'.2.2 h
  have k2P : ∀ i, pre i → k₂ i = k₀ i := fun i h => (c1 i (GP h)).trans (k1P i h)
  have k2E : ∀ i (h : E₁ i), k₂ i = kE ⟨i, h⟩ := fun i h => (c1 i (GE h)).trans (k1E i h)
  have rE : ∀ i, E₁ i → (om + 1 ≤ k₂ i ∧ k₂ i < T) ∧ k₂ i ∉ Bad := fun i h => by
    rw [k2E i h]; have := b2 ⟨i, h⟩; exact ⟨⟨this.1.1, by have := this.1.2; omega⟩, this.2⟩
  have rP : ∀ i, pre i → k₂ i ≤ om := fun i h => by rw [k2P i h]; exact preB i h
  have rL : ∀ i, lw i → k₂ i < 7*T := fun i h => by
    by_cases g : G i
    · have := (c2 i g).1; omega
    · rcases nG h g with g | g
      · have := rP i g; omega
      · have := (rE i g).1; omega
  have injL : ∀ i j, lw i → lw j → k₂ i = k₂ j → i = j := fun i j hi hj h => by
    by_cases gi : G i <;> by_cases gj : G j
    · exact c3 i j gi gj h
    · have := (c2 i gi).1
      rcases nG hj gj with g | g
      · have := rP j g; omega
      · have := (rE j g).1; omega
    · have := (c2 j gj).1
      rcases nG hi gi with g | g
      · have := rP i g; omega
      · have := (rE i g).1; omega
    · rcases nG hi gi with g | g <;> rcases nG hj gj with g' | g'
      · rw [k2P i g, k2P j g'] at h; exact a1 i j g g' h
      · have := rP i g; have := (rE j g').1; omega
      · have := rP j g'; have := (rE i g).1; omega
      · rw [k2E i g, k2E j g'] at h; exact congrArg Subtype.val (b1 h)
  -- high units
  let nb : {i // ¬ lw i} → {i // lw i} → Prop := fun u e => par e.1 = some u.1 ∨ par u.1 = some e.1
  let zc : {i // ¬ lw i} → ℕ := fun u => if ∃ z, Z z ∧ par z = some u.1 then om + 1 else 0
  obtain ⟨q, p1, p2, p3⟩ := blk_greedy (ι := Fin 4) (fun e : {i // lw i} => k₂ e.1) nb (fun u => ![lo₀ (some u.1), lo₁ (some u.1), (par u.1).elim 0 k₂, 0]) (fun u => 1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u)
    (fun u => by show 1 ≤ 1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u; omega)
    (fun u e h => by
      rcases h with h | h
      · by_cases hp : P e.1
        · refine ⟨0, ?_⟩
          have g2 := a4 e.1 hp; rw [h, ← k2P e.1 (.inl hp)] at g2
          show lo₀ (some u.1) ≤ k₂ e.1 ∧ k₂ e.1 < lo₀ (some u.1) + (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u); omega
        by_cases hz : Z e.1
        · refine ⟨3, ?_⟩
          have g2 := rP e.1 (.inr hz)
          have g3 : zc u = om + 1 := if_pos ⟨e.1, hz, h⟩
          show 0 ≤ k₂ e.1 ∧ k₂ e.1 < 0 + (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u); omega
        · refine ⟨1, ?_⟩
          have g1 : E₁ e.1 := ⟨e.2, fun h => h.elim hp hz, u.1, h, u.2⟩
          have g2 := b3 ⟨e.1, g1⟩; dsimp only at g2; rw [h, ← k2E e.1 g1] at g2
          show lo₁ (some u.1) ≤ k₂ e.1 ∧ k₂ e.1 < lo₁ (some u.1) + (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u); omega
      · refine ⟨2, ?_⟩
        show (par u.1).elim 0 k₂ ≤ k₂ e.1 ∧ k₂ e.1 < (par u.1).elim 0 k₂ + (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u)
        rw [h]; show k₂ e.1 ≤ k₂ e.1 ∧ k₂ e.1 < k₂ e.1 + (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u); omega) Bad (F := 7*T) (M := 40*T) (by
      have key : ∀ ℓ : Option Θ → ℕ, ∑ u : {i // ¬ lw i}, ℓ (some u.1) ≤ ∑ c, ℓ c := fun ℓ => by
        rw [← sum_image (s := univ) (g := fun u : {i // ¬ lw i} => some u.1) (f := ℓ) fun u _ u' _ h => Subtype.ext (Option.some.inj h)]
        exact sum_le_sum_of_subset (subset_univ _)
      have s0 : ∑ u, zc u ≤ nZ*(om+1) := by
        show ∑ u : {i // ¬ lw i}, (if ∃ z, Z z ∧ par z = some u.1 then om + 1 else 0) ≤ _
        rw [← sum_filter, sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        have hch : ∀ u : {i // ¬ lw i}, ∃ z, (∃ z, Z z ∧ par z = some u.1) → Z z ∧ par z = some u.1 := fun u => by
          by_cases h : ∃ z, Z z ∧ par z = some u.1
          · obtain ⟨z, h⟩ := h; exact ⟨z, fun _ => h⟩
          · exact ⟨u.1, fun h' => absurd h' h⟩
        choose f hf using hch
        rw [hnZ]
        refine card_le_card_of_injOn f (fun u hu => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (hf u (mem_filter.1 (mem_coe.1 hu)).2).1⟩)) fun u hu u' hu' h => ?_
        have e1 := (hf u (mem_filter.1 (mem_coe.1 hu)).2).2; have e2 := (hf u' (mem_filter.1 (mem_coe.1 hu')).2).2
        rw [h, e2] at e1; exact (Subtype.ext (Option.some.inj e1)).symm
      have s1 : ∑ u : {i // ¬ lw i}, (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u) ≤ Fintype.card {i // ¬ lw i} + nP + (n₁ + Bad.card) + nZ*(om+1) := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
        have := key ℓ₀; have := key ℓ₁
        simp only [sum_const, card_univ, smul_eq_mul, mul_one]; omega
      have s2 : Fintype.card {i // ¬ lw i} + (nP + n₁) ≤ nT := by
        rw [hnP, hn₁, hnT, Fintype.card_subtype, Fintype.card_subtype, ← card_union_of_disjoint (disjoint_filter.2 fun i _ h h' => h'.2.1 (.inl h)), ← card_union_of_disjoint (disjoint_left.2 fun i h h' => by
          rcases mem_union.1 h' with h' | h'
          · exact (mem_filter.1 h).2 (hP i (mem_filter.1 h').2)
          · exact (mem_filter.1 h).2 (mem_filter.1 h').2.1)]
        exact card_le_univ _
      have s3 : (nZ+1)*(om+1) = nZ*(om+1) + (om+1) := by ring
      rw [Fintype.card_fin]
      have s4 : ∑ u : {i // ¬ lw i}, (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u) + 1 ≤ T := by omega
      show Bad.card + (2*4^2+1)*∑ u : {i // ¬ lw i}, (1 + ℓ₀ (some u.1) + ℓ₁ (some u.1) + zc u) < 40*T
      omega)
  obtain ⟨k, hk⟩ : ∃ k : Θ → ℕ, k = fun i => if h : lw i then k₂ i else q ⟨i, h⟩ := ⟨_, rfl⟩
  have kL : ∀ i, lw i → k i = k₂ i := fun i h => by rw [hk]; exact dif_pos h
  have kH : ∀ i (h : ¬ lw i), k i = q ⟨i, h⟩ := fun i h => by rw [hk]; exact dif_neg h
  have lt : ∀ i j, lw i → ¬ lw j → k i < k j := fun i j hi hj => by
    rw [kL i hi, kH j hj]; exact (rL i hi).trans_le (p1 _).1.1
  refine ⟨k, fun i hi => (kL i (preL i hi)).trans (k2P i hi), fun i j h => ?_, fun i hi => ?_, fun i => ?_, lt, fun i i' j j' h h' hs hh => ?_⟩
  · by_cases hi : lw i <;> by_cases hj : lw j
    · rw [kL i hi, kL j hj] at h; exact injL i j hi hj h
    · have := lt i j hi hj; omega
    · have := lt j i hj hi; omega
    · rw [kH i hi, kH j hj] at h; exact congrArg Subtype.val (p2 h)
  · by_cases h : lw i
    · rw [kL i h]
      by_cases g : G i
      · have := c2 i g; exact ⟨by omega, this.2⟩
      · have := rE i ((nG h g).resolve_left hi); exact ⟨by omega, this.2⟩
    · rw [kH i h]; have := p1 ⟨i, h⟩; exact ⟨by omega, this.2⟩
  · by_cases h : lw i
    · rw [kL i h]; have := rL i h; omega
    · rw [kH i h]; have := (p1 ⟨i, h⟩).1.2; omega
  by_cases hij : lw i ∧ lw j
  · -- two low ends
    have hij' := hs.1 hij
    rw [kL i hij.1, kL j hij.2, kL i' hij'.1, kL j' hij'.2] at hh
    have old : ∀ i j, par i = some j → lw i → lw j → ¬ G i → pre i ∧ pre j := fun i j h hi hj g => by
      have g1 : pre i := (nG hi g).resolve_right fun g => by
        obtain ⟨-, -, j', g2, g3⟩ := g
        rw [h] at g2; exact g3 (Option.some.inj g2 ▸ hj)
      exact ⟨g1, (h2 i j h g1).resolve_left (not_not.2 hj)⟩
    have sm : ∀ i j, par i = some j → pre i → pre j → ((k₂ i : ℤ) - k₂ j).natAbs ∈ S₀ := fun i j h hi hj => by
      rw [k2P i hi, k2P j hj, hS₀]; exact mem_image.2 ⟨i, mem_univ _, by rw [h]; rfl⟩
    by_cases g : G i <;> by_cases g' : G i'
    · exact c5 i i' j j' g g' h h' hh
    · obtain ⟨e1, e2⟩ := old i' j' h' hij'.1 hij'.2 g'
      exact absurd (hh ▸ sm i' j' h' e1 e2) (c4 i j g h)
    · obtain ⟨e1, e2⟩ := old i j h hij.1 hij.2 g
      exact absurd (hh ▸ sm i j h e1 e2) (c4 i' j' g' h')
    · obtain ⟨e1, e2⟩ := old i j h hij.1 hij.2 g; obtain ⟨e1', e2'⟩ := old i' j' h' hij'.1 hij'.2 g'
      rw [k2P i e1, k2P j e2, k2P i' e1', k2P j' e2'] at hh
      have r1 := hr i j h; have r2 := hr i' j' h'
      rcases a6 i i' j j' e1 e2 e1' e2' (fun e => by rw [e] at r1; omega) (fun e => by rw [e] at r2; omega) (fun e => h3 i j h e.1 e.2) (fun e => h3 i' j' h' e.1 e.2) hh with ⟨e, -⟩ | ⟨e, e'⟩
      · exact e
      · rw [e, e'] at r1; omega
  · -- a low and a high end
    have hij' := mt hs.2 hij
    have key : ∀ i j, par i = some j → ¬ (lw i ∧ lw j) → ∃ (u : {i // ¬ lw i}) (e : {i // lw i}), nb u e ∧ ((k i : ℤ) - k j).natAbs + k₂ e.1 = q u ∧ ((i = u.1 ∧ j = e.1) ∨ (i = e.1 ∧ j = u.1)) := fun i j h hno => by
      by_cases hi : lw i
      · have hj : ¬ lw j := fun hj => hno ⟨hi, hj⟩
        have := lt i j hi hj; rw [kL i hi, kH j hj] at this ⊢
        exact ⟨⟨j, hj⟩, ⟨i, hi⟩, .inl h, by dsimp only; omega, .inr ⟨rfl, rfl⟩⟩
      · have hj : lw j := (h1 i j h).resolve_left hi
        have := lt j i hj hi; rw [kL j hj, kH i hi] at this ⊢
        exact ⟨⟨i, hi⟩, ⟨j, hj⟩, .inr h, by dsimp only; omega, .inl ⟨rfl, rfl⟩⟩
    obtain ⟨u, e, n1, n2, n3⟩ := key i j h hij; obtain ⟨u', e', n1', n2', n3'⟩ := key i' j' h' hij'
    have hu : u = u' := p3 u u' e e' n1 n1' (show q u + k₂ e'.1 = q u' + k₂ e.1 by omega)
    subst hu
    have hee : e = e' := Subtype.ext (injL e.1 e'.1 e.2 e'.2 (by omega))
    subst hee
    rcases n3 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases n3' with ⟨r3, r4⟩ | ⟨r3, r4⟩
    · rw [r1, r3]
    · have := hr i j h; have := hr i' j' h'; rw [r1, r2] at *; rw [r3, r4] at *; omega
    · have := hr i j h; have := hr i' j' h'; rw [r1, r2] at *; rw [r3, r4] at *; omega
    · rw [r1, r3]

end LargeTrees.LongChains
