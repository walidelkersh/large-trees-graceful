import LargeTrees.LongChains.Hubs.FrozenForestTwoSides

/-!
# Class 4: numbers for the frozen units

`frz_num4`: a low unit gets the label `d i`, a high unit the label `H - d i` (`cenF`). `P` (contact sites) and `Z` (hubs) are low and get `4(N+1) + 8c₁(q₂ + k₀)`, known before the bad labels.
Other low units get `ρ + 8c₁(q₂ + k)` outside `BadL`, high units `d = σ + 8c₁(q₂ + K - k)` outside `BadH`. `w₀` (`hub`), if present, has the given small label `hl`.
Every link from a frozen unit upwards has the length `C x + r` or `H - (C x + r)`, `0 ≤ r < C = 8c₁`, and `(r, x)` determines the link. Links between two low units and links to the near end of the constants are short, all others are long.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {Θ : Type}

/-- `e` is the label at the upper end of the link above `i`, if that end is frozen or a constant. -/
def Upv (up : Θ → Option (ℤ ⊕ Θ)) (p : Θ → ℤ) (i : Θ) (e : ℤ) : Prop := up i = some (.inl e) ∨ ∃ j, up i = some (.inr j) ∧ e = p j

/-- Label of a frozen unit at depth `d`. -/
def cenF (H : ℕ) (lw : Θ → Prop) (d : Θ → ℕ) (i : Θ) : ℤ := if lw i then (d i : ℤ) else H - d i

theorem res_eq {C x y : ℕ} {r r' : ℤ} (h : (C:ℤ)*x + r = C*y + r') (h1 : r - r' < C) (h2 : r' - r < C) : x = y ∧ r = r' := by
  have key : x = y := by
    rcases lt_trichotomy x y with g | g | g
    · have := Nat.mul_le_mul_left C (Nat.succ_le_of_lt g); rw [Nat.mul_succ] at this
      have : (C:ℤ)*x + C ≤ C*y := by exact_mod_cast this
      omega
    · exact g
    · have := Nat.mul_le_mul_left C (Nat.succ_le_of_lt g); rw [Nat.mul_succ] at this
      have : (C:ℤ)*y + C ≤ C*x := by exact_mod_cast this
      omega
  subst key; exact ⟨rfl, by linarith⟩

/-- A residue with few bad labels. -/
theorem few_res (BadL : Finset ℕ) {C c₁ ρ₁ : ℕ} (hc : 0 < c₁) (hC : c₁ ≤ C) : ∃ ρ, ρ₁ ≤ ρ ∧ ρ < ρ₁ + c₁ ∧ ∃ Bk : Finset ℕ, (∀ k, ρ + C*k ∈ BadL → k ∈ Bk) ∧ c₁*Bk.card ≤ BadL.card := by
  obtain ⟨Bk, hBk⟩ : ∃ Bk : ℕ → Finset ℕ, Bk = fun ρ => (BadL.filter fun x => ∃ k, ρ + C*k = x).image fun x => (x - ρ)/C := ⟨_, rfl⟩
  have h1 : ∀ ρ k, ρ + C*k ∈ BadL → k ∈ Bk ρ := fun ρ k h => by
    rw [hBk]
    exact mem_image.2 ⟨_, mem_filter.2 ⟨h, k, rfl⟩, by rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]⟩
  have h2 : ∑ ρ ∈ Ico ρ₁ (ρ₁+c₁), (Bk ρ).card ≤ BadL.card := by
    refine (sum_le_sum fun ρ _ => (by rw [hBk]; exact card_image_le : (Bk ρ).card ≤ (BadL.filter fun x => ∃ k, ρ + C*k = x).card)).trans ?_
    rw [← card_biUnion fun ρ hρ ρ' hρ' hne => disjoint_left.2 fun x hx hx' => hne ?_]
    · exact card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
    · obtain ⟨-, k, e⟩ := mem_filter.1 hx; obtain ⟨-, k', e'⟩ := mem_filter.1 hx'
      have := mem_Ico.1 hρ; have := mem_Ico.1 hρ'
      have q1 : (C:ℤ)*k + (ρ:ℤ) = (C:ℤ)*k' + (ρ':ℤ) := by
        have q2 : C*k + ρ = C*k' + ρ' := by omega
        exact_mod_cast q2
      have g := res_eq q1 (by omega) (by omega)
      exact_mod_cast g.2
  by_contra hno
  push_neg at hno
  have h3 : ∀ ρ ∈ Ico ρ₁ (ρ₁+c₁), BadL.card + 1 ≤ c₁*(Bk ρ).card := fun ρ hρ => by
    have := mem_Ico.1 hρ; exact hno ρ this.1 this.2 (Bk ρ) (h1 ρ)
  have h4 := sum_le_sum h3
  rw [sum_const, Nat.card_Ico, smul_eq_mul, ← mul_sum] at h4
  have h5 := Nat.mul_le_mul_left c₁ h2
  have h6 : ρ₁ + c₁ - ρ₁ = c₁ := by omega
  rw [h6, Nat.mul_succ] at h4
  omega

/-- The link above `i` joins the unit `v` and the constant `c`; `hl` is the label of the unit `w₀` with `hub`. -/
def Att (up : Θ → Option (ℤ ⊕ Θ)) (hub : Θ → Prop) (hl : ℕ) (i v : Θ) (c : ℤ) : Prop :=
  (i = v ∧ (up i = some (.inl c) ∨ ∃ j, up i = some (.inr j) ∧ hub j ∧ c = hl)) ∨ (hub i ∧ c = hl ∧ up i = some (.inr v))

theorem att_inj {up : Θ → Option (ℤ ⊕ Θ)} {hub : Θ → Prop} {hl : ℕ} (rk : Θ → ℕ) (hr : ∀ i j, up i = some (.inr j) → rk j < rk i) (hu : ∀ i j, hub i → hub j → i = j) (hch : ∀ i j c, up i = some (.inl c) → hub j → c ≠ hl) {i i' v : Θ} {c : ℤ}
    (h : Att up hub hl i v c) (h' : Att up hub hl i' v c) : i = i' := by
  rcases h with ⟨rfl, d⟩ | ⟨d1, d2, d3⟩ <;> rcases h' with ⟨rfl, d'⟩ | ⟨d1', d2', d3'⟩
  · rfl
  · rcases d with d | ⟨j, d4, d5, d6⟩
    · exact absurd d2' (hch _ i' _ d d1')
    · have h4 := hu j i' d5 d1'
      subst h4
      have := hr _ _ d4; have := hr _ _ d3'; omega
  · rcases d' with d | ⟨j, d4, d5, d6⟩
    · exact absurd d2 (hch _ i _ d d1)
    · have h4 := hu j i d5 d1
      subst h4
      have := hr _ _ d4; have := hr _ _ d3; omega
  · exact hu i i' d1 d1'

set_option maxHeartbeats 2000000 in
theorem frz_num4 [Fintype Θ] {H N c₁ q₂ X₂ hl D : ℕ} (up : Θ → Option (ℤ ⊕ Θ)) (rk : Θ → ℕ) (hr : ∀ i j, up i = some (.inr j) → rk j < rk i) (hub lw P Z : Θ → Prop) (hu : ∀ i j, hub i → hub j → i = j) (hlN : hl ≤ N)
    (hcN : ∀ i c, up i = some (.inl c) → (-(N:ℤ) ≤ c ∧ c ≤ N) ∨ ((H:ℤ) - N ≤ c ∧ c ≤ H + N)) (hch : ∀ i j c, up i = some (.inl c) → hub j → c ≠ hl) (hhc : ∀ i c, hub i → up i ≠ some (.inl c))
    (hL : ∀ i, hub i → lw i) (hP : ∀ i, P i → lw i ∧ ¬ hub i) (hZ : ∀ i, Z i → lw i ∧ ¬ hub i ∧ ¬ P i)
    (h1 : ∀ i j, up i = some (.inr j) → ¬ hub i → ¬ hub j → lw i ∨ lw j) (h2 : ∀ i j, up i = some (.inr j) → ¬ hub j → P i ∨ Z i → ¬ lw j ∨ P j ∨ Z j) (h3 : ∀ i j, up i = some (.inr j) → P i → ¬ P j)
    (hc : 20*(N+1) ≤ c₁) (hX : X₂ + N + 2 ≤ 8*c₁*q₂) :
    ∃ k₀ : Θ → ℕ, (∀ i j, P i ∨ Z i → P j ∨ Z j → k₀ i = k₀ j → i = j) ∧ (∀ i, P i → 1 ≤ k₀ i ∧ k₀ i ≤ (univ.filter P).card) ∧ (∀ i, Z i → (univ.filter P).card < k₀ i ∧ k₀ i ≤ omZ P Z) ∧
      ∀ BadL BadH : Finset ℕ, 8*c₁*(q₂ + 50*(Fintype.card Θ + ((univ.filter Z).card + 1)*(omZ P Z + 1)) + 2) + 400*(BadL.card + BadH.card) ≤ D → 8*D + 8*N + 8 ≤ H →
        ∃ d κ : Θ → ℕ, (∀ i, hub i → d i = hl) ∧ (∀ i, P i ∨ Z i → d i = 4*(N+1) + 8*c₁*(q₂ + k₀ i)) ∧ (∀ i, ¬ hub i → lw i → ¬ (P i ∨ Z i) → d i ∉ BadL) ∧ (∀ i, ¬ lw i → d i ∉ BadH) ∧
          (∀ i, ¬ hub i → 1 ≤ κ i ∧ 8*c₁*(q₂ + κ i) ≤ d i) ∧ (∀ i j, (lw i ↔ lw j) → κ i = κ j → i = j) ∧ (∀ i, d i ≤ D) ∧ (∀ i j, i ≠ j → d i + 2 ≤ d j ∨ d j + 2 ≤ d i) ∧
          (∀ i i' e e', Upv up (cenF H lw d) i e → Upv up (cenF H lw d) i' e' → (e - cenF H lw d i).natAbs = (e' - cenF H lw d i').natAbs → i = i') ∧
          ∀ i e, Upv up (cenF H lw d) i e → 1 ≤ (e - cenF H lw d i).natAbs ∧ (e - cenF H lw d i).natAbs + X₂ ≤ H ∧
            (H ≤ (e - cenF H lw d i).natAbs + (2*D + N) ∨ (lw i ∧ ∃ j, up i = some (.inr j) ∧ lw j) ∨ ∃ c, up i = some (.inl c) ∧ (lw i ↔ c ≤ N)) := by
  obtain ⟨par, hpar⟩ : ∃ par : Θ → Option Θ, par = fun i => if hub i then none else (up i).elim none (Sum.elim (fun _ => none) fun j => if hub j then none else some j) := ⟨_, rfl⟩
  have par_i : ∀ i j, par i = some j ↔ up i = some (.inr j) ∧ ¬ hub i ∧ ¬ hub j := fun i j => by
    rw [hpar]; dsimp only
    by_cases h1 : hub i
    · simp [h1]
    rw [if_neg h1]
    rcases h2 : up i with _ | c | j'
    · simp
    · simp
    · by_cases h3 : hub j'
      · simp only [Option.elim, Sum.elim_inr, h3, if_true, Option.some.injEq, Sum.inr.injEq]
        constructor
        · intro h; cases h
        · rintro ⟨rfl, -, h⟩; exact absurd h3 h
      · simp only [Option.elim, Sum.elim_inr, h3, if_false, Option.some.injEq, Sum.inr.injEq]
        constructor
        · rintro rfl; exact ⟨rfl, h1, h3⟩
        · rintro ⟨rfl, -, -⟩; rfl
  obtain ⟨k₀, a1, a2, a3, a4⟩ := forest_lab2 par rk (fun i j h => hr i j ((par_i i j).1 h).1) lw P Z (fun i h => (hP i h).1) (fun i h => ⟨(hZ i h).1, (hZ i h).2.2⟩)
    (fun i j h => by obtain ⟨g1, g2, g3⟩ := (par_i i j).1 h; exact h1 i j g1 g2 g3) (fun i j h => by obtain ⟨g1, g2, g3⟩ := (par_i i j).1 h; exact h2 i j g1 g3) fun i j h => h3 i j ((par_i i j).1 h).1
  refine ⟨k₀, a1, a2, a3, fun BadL BadH hD hH => ?_⟩
  obtain ⟨u, hu1⟩ : ∃ u, u = N+1 := ⟨_, rfl⟩
  rw [← hu1] at hc
  obtain ⟨C, hC⟩ : ∃ C, C = 8*c₁ := ⟨_, rfl⟩
  rw [← hC] at hX hD ⊢
  obtain ⟨ρ, ρ1, ρ2, B₁, b1, b1c⟩ := few_res BadL (C := C) (c₁ := c₁) (ρ₁ := 10*u) (by omega) (by omega)
  obtain ⟨σ, σ1, σ2, B₂, b2, b2c⟩ := few_res BadH (C := C) (c₁ := c₁) (ρ₁ := c₁ + 20*u) (by omega) (by omega)
  obtain ⟨zz, hzz⟩ : ∃ zz, zz = ((univ.filter Z).card + 1)*(omZ P Z + 1) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 50*(Fintype.card Θ + (B₁.card + B₂.card) + zz) + 1 := ⟨_, rfl⟩
  obtain ⟨Bad, hBad⟩ : ∃ Bad : Finset ℕ, Bad = B₁.image (fun x => x - q₂) ∪ B₂.image fun x => q₂ + K - x := ⟨_, rfl⟩
  have cBad : Bad.card ≤ B₁.card + B₂.card := by rw [hBad]; exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  obtain ⟨k, c1, c2, c3, c4, c5, c6⟩ := a4 Bad
  rw [← hzz] at c4 hD
  have kK : ∀ i, k i < K := fun i => by have := c4 i; omega
  have k0 : ∀ i, 1 ≤ k i := fun i => by
    by_cases h : P i ∨ Z i
    · rw [c1 i h]; rcases h with h | h
      · exact (a2 i h).1
      · have := (a3 i h).1; omega
    · have := (c3 i h).1; omega
  obtain ⟨r, hrr⟩ : ∃ r : Θ → ℕ, r = fun i => if P i ∨ Z i then 4*u else ρ := ⟨_, rfl⟩
  have rP : ∀ i, P i ∨ Z i → r i = 4*u := fun i h => by rw [hrr]; exact if_pos h
  have rN : ∀ i, ¬ (P i ∨ Z i) → r i = ρ := fun i h => by rw [hrr]; exact if_neg h
  have rr : ∀ i, r i = 4*u ∨ r i = ρ := fun i => by by_cases h : P i ∨ Z i; exacts [.inl (rP i h), .inr (rN i h)]
  obtain ⟨d, hd⟩ : ∃ d : Θ → ℕ, d = fun i => if hub i then hl else if lw i then r i + C*(q₂ + k i) else σ + C*(q₂ + (K - k i)) := ⟨_, rfl⟩
  have dH : ∀ i, hub i → d i = hl := fun i h => by rw [hd]; exact if_pos h
  have dL : ∀ i, ¬ hub i → lw i → d i = r i + C*(q₂ + k i) := fun i h h' => by rw [hd]; dsimp only; rw [if_neg h, if_pos h']
  have nhub : ∀ i, ¬ lw i → ¬ hub i := fun i h h' => h (hL i h')
  have dU : ∀ i, ¬ lw i → d i = σ + C*(q₂ + (K - k i)) := fun i h => by rw [hd]; dsimp only; rw [if_neg (nhub i h), if_neg h]
  have eL : ∀ i, lw i → cenF H lw d i = d i := fun i h => if_pos h
  have eU : ∀ i, ¬ lw i → cenF H lw d i = H - d i := fun i h => if_neg h
  -- sizes
  have top : C*(q₂ + K) + C ≤ D := by
    have e1 : C*(q₂ + K) + C = C*(q₂ + 50*(Fintype.card Θ + zz) + 2) + 50*(8*(c₁*B₁.card) + 8*(c₁*B₂.card)) := by rw [hK, hC]; ring
    omega
  have mC : ∀ {x y : ℕ}, x ≤ y → C*x ≤ C*y := fun h => Nat.mul_le_mul_left C h
  have dn : ∀ i, ¬ hub i → C*q₂ + C + 3 ≤ d i ∧ d i ≤ D := fun i h => by
    by_cases g : lw i
    · have e1 := dL i h g; have e2 := mC (show q₂ + 1 ≤ q₂ + k i by have := k0 i; omega); have e3 := mC (show q₂ + k i ≤ q₂ + K by have := kK i; omega)
      rw [mul_add, mul_one] at e2; have := rr i; omega
    · have e1 := dU i g; have e2 := mC (show q₂ + 1 ≤ q₂ + (K - k i) by have := kK i; omega); have e3 := mC (show q₂ + (K - k i) ≤ q₂ + K by omega)
      rw [mul_add, mul_one] at e2; omega
  have qK : C*q₂ ≤ C*(q₂ + K) := mC (by omega)
  have dD : ∀ i, d i ≤ D := fun i => by
    by_cases h : hub i
    · rw [dH i h]; omega
    · exact (dn i h).2
  -- links between two units different from `w₀`
  obtain ⟨len, hlen⟩ : ∃ len : Θ → ℤ → ℕ, len = fun i e => (e - cenF H lw d i).natAbs := ⟨_, rfl⟩
  let IsA : Θ → ℤ → Prop := fun i e => ∃ j x, ∃ s : ℤ, par i = some j ∧ ((lw i ∧ lw j ∧ (len i e : ℤ) = C*(x:ℕ) + s ∧ x = ((k i : ℤ) - k j).natAbs ∧ (s = 0 ∨ s = (ρ:ℤ) - 4*u)) ∨
    (¬ (lw i ∧ lw j) ∧ (len i e : ℤ) = H - (C*(x:ℕ) + s) ∧ x + ((k i : ℤ) - k j).natAbs = 2*q₂ + K ∧ (s = 4*u + (σ:ℤ) ∨ s = (ρ:ℤ) + σ)))
  let IsB : Θ → ℤ → Prop := fun i e => ∃ v, ∃ c : ℤ, ¬ hub v ∧ (-(N:ℤ) ≤ c ∧ c ≤ N) ∧
    ((lw v ∧ Att up hub hl i v c ∧ (len i e : ℤ) = C*(q₂ + k v : ℕ) + (r v - c)) ∨ (¬ lw v ∧ Att up hub hl i v (H + c) ∧ (len i e : ℤ) = C*(q₂ + (K - k v) : ℕ) + (σ + c)) ∨
     (¬ lw v ∧ Att up hub hl i v c ∧ (len i e : ℤ) = H - (C*(q₂ + (K - k v) : ℕ) + (σ + c))) ∨ (lw v ∧ Att up hub hl i v (H + c) ∧ (len i e : ℤ) = H - (C*(q₂ + k v : ℕ) + (r v - c))))
  have cst : ∀ x : ℕ, ((C:ℤ)*(x:ℕ)) = ((C*x : ℕ) : ℤ) := fun x => by push_cast; rfl
  have splitC : ∀ x y : ℕ, x ≤ y → C*y = C*x + C*(y-x) := fun x y h => by rw [← mul_add]; congr 1; omega
  have kA : ∀ i j, par i = some j → IsA i (cenF H lw d j) := fun i j h => by
    obtain ⟨g1, g2, g3⟩ := (par_i i j).1 h
    have ne : k i ≠ k j := fun h4 => by have := hr i j g1; rw [c2 h4] at this; omega
    have ri := rr i; have rj := rr j
    by_cases hi : lw i <;> by_cases hj : lw j
    · -- two low ends
      have e1 := dL i g2 hi; have e2 := dL j g3 hj
      have ll : (len i (cenF H lw d j) : ℤ) = ((d j : ℤ) - d i).natAbs := by rw [hlen]; dsimp only; rw [eL i hi, eL j hj]
      by_cases pi : P i ∨ Z i
      · have pj : P j ∨ Z j := (h2 i j g1 g3 pi).resolve_left (not_not.2 hj)
        have r1 := rP i pi; have r2 := rP j pj
        refine ⟨j, _, 0, h, .inl ⟨hi, hj, ?_, rfl, .inl rfl⟩⟩
        rw [ll, cst]
        rcases lt_or_gt_of_ne ne with g | g
        · have := splitC (q₂ + k i) (q₂ + k j) (by omega); rw [show q₂ + k j - (q₂ + k i) = ((k i : ℤ) - k j).natAbs by omega] at this; omega
        · have := splitC (q₂ + k j) (q₂ + k i) (by omega); rw [show q₂ + k i - (q₂ + k j) = ((k i : ℤ) - k j).natAbs by omega] at this; omega
      · have r1 := rN i pi
        by_cases pj : P j ∨ Z j
        · have r2 := rP j pj
          have g : k j < k i := by
            have := (c3 i pi).1; rw [c1 j pj]
            rcases pj with pj | pj
            · have := (a2 j pj).2
              have : (univ.filter P).card ≤ omZ P Z := by unfold omZ; have := Nat.mul_le_mul_left (2*(univ.filter P).card+2) (Nat.one_le_pow (univ.filter Z).card 3 (by norm_num)); omega
              omega
            · have := (a3 j pj).2; omega
          refine ⟨j, _, _, h, .inl ⟨hi, hj, ?_, rfl, .inr rfl⟩⟩
          rw [ll, cst]
          have := splitC (q₂ + k j) (q₂ + k i) (by omega); rw [show q₂ + k i - (q₂ + k j) = ((k i : ℤ) - k j).natAbs by omega] at this; omega
        · have r2 := rN j pj
          refine ⟨j, _, 0, h, .inl ⟨hi, hj, ?_, rfl, .inl rfl⟩⟩
          rw [ll, cst]
          rcases lt_or_gt_of_ne ne with g | g
          · have := splitC (q₂ + k i) (q₂ + k j) (by omega); rw [show q₂ + k j - (q₂ + k i) = ((k i : ℤ) - k j).natAbs by omega] at this; omega
          · have := splitC (q₂ + k j) (q₂ + k i) (by omega); rw [show q₂ + k i - (q₂ + k j) = ((k i : ℤ) - k j).natAbs by omega] at this; omega
    · have e1 := dL i g2 hi; have e2 := dU j hj
      have ll : (len i (cenF H lw d j) : ℤ) = ((H : ℤ) - d j - d i).natAbs := by rw [hlen]; dsimp only; rw [eL i hi, eU j hj]
      have g := c5 i j hi hj; have := kK j
      have e3 : C*(q₂ + k i) + C*(q₂ + (K - k j)) = C*(2*q₂ + K - (k j - k i)) := by rw [← mul_add]; congr 1; omega
      have b3 := (dn i g2).2; have b4 := (dn j g3).2
      refine ⟨j, 2*q₂ + K - (k j - k i), r i + σ, h, .inr ⟨fun h => hj h.2, ?_, by omega, ?_⟩⟩
      · rw [ll, cst]; omega
      · rcases ri with ri | ri <;> rw [ri]
        exacts [.inl (by push_cast; ring), .inr rfl]
    · have e1 := dU i hi; have e2 := dL j g3 hj
      have ll : (len i (cenF H lw d j) : ℤ) = ((d j : ℤ) - (H - d i)).natAbs := by rw [hlen]; dsimp only; rw [eU i hi, eL j hj]
      have g := c5 j i hj hi; have := kK i
      have e3 : C*(q₂ + k j) + C*(q₂ + (K - k i)) = C*(2*q₂ + K - (k i - k j)) := by rw [← mul_add]; congr 1; omega
      have b3 := (dn i g2).2; have b4 := (dn j g3).2
      refine ⟨j, 2*q₂ + K - (k i - k j), r j + σ, h, .inr ⟨fun h => hi h.1, ?_, by omega, ?_⟩⟩
      · rw [ll, cst]; omega
      · rcases rj with rj | rj <;> rw [rj]
        exacts [.inl (by push_cast; ring), .inr rfl]
    · exact absurd (h1 i j g1 g2 g3) (not_or.2 ⟨hi, hj⟩)
  -- links to constants and to `w₀`
  have kB : ∀ i v (c : ℤ) e, ¬ hub v → ((-(N:ℤ) ≤ c ∧ c ≤ N) ∨ ((H:ℤ) - N ≤ c ∧ c ≤ H + N)) → Att up hub hl i v c → (len i e : ℤ) = (c - cenF H lw d v).natAbs → IsB i e := fun i v c e hv hc' at' hl' => by
    have b3 := dn v hv; have rv := rr v
    by_cases hw : lw v
    · have e1 := dL v hv hw
      rw [eL v hw] at hl'
      rcases hc' with g | g
      · exact ⟨v, c, hv, g, .inl ⟨hw, at', by rw [hl', cst]; omega⟩⟩
      · exact ⟨v, c - H, hv, by omega, .inr (.inr (.inr ⟨hw, by rwa [add_sub_cancel], by rw [hl', cst]; omega⟩))⟩
    · have e1 := dU v hw
      rw [eU v hw] at hl'
      rcases hc' with g | g
      · exact ⟨v, c, hv, g, .inr (.inr (.inl ⟨hw, at', by rw [hl', cst]; omega⟩))⟩
      · exact ⟨v, c - H, hv, by omega, .inr (.inl ⟨hw, by rwa [add_sub_cancel], by rw [hl', cst]; omega⟩)⟩
  have all : ∀ i e, Upv up (cenF H lw d) i e → IsA i e ∨ IsB i e := fun i e h => by
    have nl : (-(N:ℤ) ≤ hl ∧ (hl:ℤ) ≤ N) := by omega
    by_cases hi : hub i
    · rcases h with h | ⟨j, h, rfl⟩
      · exact absurd h (hhc i e hi)
      · have hj : ¬ hub j := fun hj => by have := hr i j h; rw [hu i j hi hj] at this; omega
        refine .inr (kB i j hl _ hj (.inl nl) (.inr ⟨hi, rfl, h⟩) ?_)
        rw [hlen]; dsimp only; rw [eL i (hL i hi), dH i hi]; omega
    · rcases h with h | ⟨j, h, rfl⟩
      · exact .inr (kB i i e e hi (hcN i e h) (.inl ⟨rfl, .inl h⟩) (by rw [hlen]))
      · by_cases hj : hub j
        · refine .inr (kB i i hl _ hi (.inl nl) (.inl ⟨rfl, .inr ⟨j, h, hj, rfl⟩⟩) ?_)
          rw [hlen]; dsimp only; rw [eL j (hL j hj), dH j hj]
        · exact .inl (kA i j ((par_i i j).2 ⟨h, hi, hj⟩))
  -- sizes of the coefficients
  have x1 : ∀ x : ℕ, x ≤ q₂ + K → (C:ℤ)*(x:ℕ) + C ≤ D := fun x h => by rw [cst]; have := mC h; omega
  have x2 : ∀ x : ℕ, x ≤ 2*q₂ + K → (C:ℤ)*(x:ℕ) + 2*C ≤ 2*D := fun x h => by
    rw [cst]; have := mC (show x ≤ (q₂ + K) + (q₂ + K) by omega); rw [mul_add C (q₂+K)] at this; omega
  have x3 : ∀ x : ℕ, q₂ ≤ x → (X₂:ℤ) + N + 2 ≤ (C:ℤ)*(x:ℕ) := fun x h => by rw [cst]; have := mC h; omega
  have x0 : ∀ x : ℕ, (0:ℤ) ≤ (C:ℤ)*(x:ℕ) := fun x => by rw [cst]; omega
  have kd : ∀ i j, ((k i : ℤ) - k j).natAbs < K := fun i j => by have := kK i; have := kK j; omega
  have cN : (C:ℤ) = 8*c₁ := by rw [hC]; push_cast; ring
  -- a link is determined by its length
  have cmp : ∀ i i' e e', Upv up (cenF H lw d) i e → Upv up (cenF H lw d) i' e' → len i e = len i' e' → i = i' := fun i i' e e' h h' hh => by
    have hh : (len i e : ℤ) = len i' e' := by exact_mod_cast hh
    rcases all i e h with ⟨j, x, s, g0, g⟩ | ⟨v, c, hv, hc', g⟩ <;> rcases all i' e' h' with ⟨j', x', s', g0', g'⟩ | ⟨v', c', hv', hc'', g'⟩
    · have d1 := kd i j; have d2 := kd i' j'
      rcases g with ⟨l1, l2, l3, l4, l5⟩ | ⟨l1, l3, l4, l5⟩ <;> rcases g' with ⟨m1, m2, m3, m4, m5⟩ | ⟨m1, m3, m4, m5⟩
      · obtain ⟨r1, -⟩ := res_eq (show (C:ℤ)*(x:ℕ) + s = C*(x':ℕ) + s' by linarith) (by omega) (by omega)
        exact c6 i i' j j' g0 g0' ⟨fun _ => ⟨m1, m2⟩, fun _ => ⟨l1, l2⟩⟩ (by omega)
      · have := x1 x (by omega); have := x2 x' (by omega); omega
      · have := x1 x' (by omega); have := x2 x (by omega); omega
      · obtain ⟨r1, -⟩ := res_eq (show (C:ℤ)*(x:ℕ) + s = C*(x':ℕ) + s' by linarith) (by omega) (by omega)
        exact c6 i i' j j' g0 g0' ⟨fun h => absurd h l1, fun h => absurd h m1⟩ (by omega)
    · exfalso
      have d1 := kd i j; have d2 := kK v'; have rv := rr v'
      have y1 := x1 (q₂ + k v') (by omega); have y2 := x1 (q₂ + (K - k v')) (by omega)
      rcases g with ⟨l1, l2, l3, l4, l5⟩ | ⟨l1, l3, l4, l5⟩
      · have y3 := x1 x (by omega)
        rcases g' with ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩
        · have := (res_eq (show (C:ℤ)*(x:ℕ) + s = C*(q₂ + k v' : ℕ) + (r v' - c') by linarith) (by omega) (by omega)).2; omega
        · have := (res_eq (show (C:ℤ)*(x:ℕ) + s = C*(q₂ + (K - k v') : ℕ) + (σ + c') by linarith) (by omega) (by omega)).2; omega
        · omega
        · omega
      · have y3 := x2 x (by omega)
        rcases g' with ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩
        · omega
        · omega
        · have := (res_eq (show (C:ℤ)*(x:ℕ) + s = C*(q₂ + (K - k v') : ℕ) + (σ + c') by linarith) (by omega) (by omega)).2; omega
        · have := (res_eq (show (C:ℤ)*(x:ℕ) + s = C*(q₂ + k v' : ℕ) + (r v' - c') by linarith) (by omega) (by omega)).2; omega
    · exfalso
      have d1 := kd i' j'; have d2 := kK v; have rv := rr v
      have y1 := x1 (q₂ + k v) (by omega); have y2 := x1 (q₂ + (K - k v)) (by omega)
      rcases g' with ⟨l1, l2, l3, l4, l5⟩ | ⟨l1, l3, l4, l5⟩
      · have y3 := x1 x' (by omega)
        rcases g with ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩
        · have := (res_eq (show (C:ℤ)*(x':ℕ) + s' = C*(q₂ + k v : ℕ) + (r v - c) by linarith) (by omega) (by omega)).2; omega
        · have := (res_eq (show (C:ℤ)*(x':ℕ) + s' = C*(q₂ + (K - k v) : ℕ) + (σ + c) by linarith) (by omega) (by omega)).2; omega
        · omega
        · omega
      · have y3 := x2 x' (by omega)
        rcases g with ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩ | ⟨-, -, m⟩
        · omega
        · omega
        · have := (res_eq (show (C:ℤ)*(x':ℕ) + s' = C*(q₂ + (K - k v) : ℕ) + (σ + c) by linarith) (by omega) (by omega)).2; omega
        · have := (res_eq (show (C:ℤ)*(x':ℕ) + s' = C*(q₂ + k v : ℕ) + (r v - c) by linarith) (by omega) (by omega)).2; omega
    · have d1 := kK v; have rv := rr v; have d2 := kK v'; have rv' := rr v'
      have y1 := x1 (q₂ + k v) (by omega); have y2 := x1 (q₂ + (K - k v)) (by omega); have y1' := x1 (q₂ + k v') (by omega); have y2' := x1 (q₂ + (K - k v')) (by omega)
      have fin : k v = k v' → c = c' → ∀ a : ℤ, Att up hub hl i v (a + c) → Att up hub hl i' v' (a + c') → i = i' := fun g1 g2 a a1 a2 => by
        have := c2 g1; subst this; subst g2; exact att_inj rk hr hu hch a1 a2
      rcases g with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ <;> rcases g' with ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩ | ⟨m1, m2, m3⟩
      · obtain ⟨r1, r2⟩ := res_eq (show (C:ℤ)*(q₂ + k v : ℕ) + (r v - c) = C*(q₂ + k v' : ℕ) + (r v' - c') by linarith) (by omega) (by omega)
        have e1 : k v = k v' := by omega
        have e2 : r v = r v' := by rw [c2 e1]
        exact fin e1 (by omega) 0 (by rwa [zero_add]) (by rwa [zero_add])
      · have := (res_eq (show (C:ℤ)*(q₂ + k v : ℕ) + (r v - c) = C*(q₂ + (K - k v') : ℕ) + (σ + c') by linarith) (by omega) (by omega)).2; omega
      · omega
      · omega
      · have := (res_eq (show (C:ℤ)*(q₂ + (K - k v) : ℕ) + (σ + c) = C*(q₂ + k v' : ℕ) + (r v' - c') by linarith) (by omega) (by omega)).2; omega
      · obtain ⟨r1, r2⟩ := res_eq (show (C:ℤ)*(q₂ + (K - k v) : ℕ) + (σ + c) = C*(q₂ + (K - k v') : ℕ) + (σ + c') by linarith) (by omega) (by omega)
        exact fin (by omega) (by omega) H l2 m2
      · omega
      · omega
      · omega
      · omega
      · obtain ⟨r1, r2⟩ := res_eq (show (C:ℤ)*(q₂ + (K - k v) : ℕ) + (σ + c) = C*(q₂ + (K - k v') : ℕ) + (σ + c') by linarith) (by omega) (by omega)
        exact fin (by omega) (by omega) 0 (by rwa [zero_add]) (by rwa [zero_add])
      · have := (res_eq (show (C:ℤ)*(q₂ + (K - k v) : ℕ) + (σ + c) = C*(q₂ + k v' : ℕ) + (r v' - c') by linarith) (by omega) (by omega)).2; omega
      · omega
      · omega
      · have := (res_eq (show (C:ℤ)*(q₂ + k v : ℕ) + (r v - c) = C*(q₂ + (K - k v') : ℕ) + (σ + c') by linarith) (by omega) (by omega)).2; omega
      · obtain ⟨r1, r2⟩ := res_eq (show (C:ℤ)*(q₂ + k v : ℕ) + (r v - c) = C*(q₂ + k v' : ℕ) + (r v' - c') by linarith) (by omega) (by omega)
        have e1 : k v = k v' := by omega
        have e2 : r v = r v' := by rw [c2 e1]
        exact fin e1 (by omega) H l2 m2
  refine ⟨d, fun i => if lw i then k i else K - k i, dH, fun i h => ?_, fun i g1 g2 g3 hb => ?_, fun i g hb => ?_, fun i h => ?_, fun i j h h' => ?_, dD, fun i j hne => ?_, fun i i' e e' h h' hh => cmp i i' e e' h h' (by rw [hlen]; exact hh), fun i e h => ?_⟩
  · have g : lw i ∧ ¬ hub i := h.elim (hP i) fun h => ⟨(hZ i h).1, (hZ i h).2.1⟩
    rw [dL i g.2 g.1, rP i h, c1 i h, hu1]
  · rw [dL i g1 g2, rN i g3] at hb
    refine (c3 i g3).2 (hBad ▸ mem_union_left _ (mem_image.2 ⟨_, b1 _ hb, by omega⟩))
  · rw [dU i g] at hb
    have g3 : ¬ (P i ∨ Z i) := fun h => g (h.elim (fun h => (hP i h).1) fun h => (hZ i h).1)
    refine (c3 i g3).2 (hBad ▸ mem_union_right _ (mem_image.2 ⟨_, b2 _ hb, ?_⟩))
    have := kK i; omega
  · dsimp only
    have := kK i; have := k0 i
    split_ifs with g
    · rw [dL i h g]; omega
    · rw [dU i g]; omega
  · dsimp only at h'
    have := kK i; have := kK j
    by_cases g : lw i
    · rw [if_pos g, if_pos (h.1 g)] at h'; exact c2 h'
    · rw [if_neg g, if_neg (mt h.2 g)] at h'; exact c2 (by omega)
  · -- labels are two apart
    have low : ∀ x y : ℕ, x < y → C*x + C ≤ C*y := fun x y h => by have := mC (Nat.succ_le_of_lt h); rwa [Nat.mul_succ] at this
    have kk : k i ≠ k j := fun h => hne (c2 h)
    have k3 := kK i; have k4 := kK j; have ri := rr i; have rj := rr j
    by_cases hi : hub i
    · have hj : ¬ hub j := fun hj => hne (hu i j hi hj)
      have := dn j hj; have := dH i hi; omega
    by_cases hj : hub j
    · have := dn i hi; have := dH j hj; omega
    by_cases gi : lw i <;> by_cases gj : lw j
    · have := dL i hi gi; have := dL j hj gj
      rcases lt_or_gt_of_ne kk with g | g
      · have := low (q₂ + k i) (q₂ + k j) (by omega); omega
      · have := low (q₂ + k j) (q₂ + k i) (by omega); omega
    · have := dL i hi gi; have := dU j gj
      rcases lt_trichotomy (q₂ + k i) (q₂ + (K - k j)) with g | g | g
      · have := low _ _ g; omega
      · rw [← g] at this; omega
      · have := low _ _ g; omega
    · have := dU i gi; have := dL j hj gj
      rcases lt_trichotomy (q₂ + k j) (q₂ + (K - k i)) with g | g | g
      · have := low _ _ g; omega
      · rw [g] at this; omega
      · have := low _ _ g; omega
    · have := dU i gi; have := dU j gj
      rcases lt_or_gt_of_ne kk with g | g
      · have := low (q₂ + (K - k j)) (q₂ + (K - k i)) (by omega); omega
      · have := low (q₂ + (K - k i)) (q₂ + (K - k j)) (by omega); omega
  · -- sizes of the lengths
    have ll : (e - cenF H lw d i).natAbs = len i e := by rw [hlen]
    rw [ll]
    rcases all i e h with ⟨j, x, s, g0, g⟩ | ⟨v, c, hv, hc', g⟩
    · have d1 := kd i j; obtain ⟨g1, g2, g3⟩ := (par_i i j).1 g0
      rcases g with ⟨l1, l2, l3, l4, l5⟩ | ⟨l1, l3, l4, l5⟩
      · have y1 := x1 x (by omega)
        have y2 : k i ≠ k j := fun h4 => by have := hr i j g1; rw [c2 h4] at this; omega
        have y3 : (C:ℤ)*(1:ℕ) ≤ (C:ℤ)*(x:ℕ) := by rw [cst, cst]; exact_mod_cast mC (show 1 ≤ x by omega)
        rw [Nat.cast_one, mul_one] at y3
        exact ⟨by omega, by omega, .inr (.inl ⟨l1, j, g1, l2⟩)⟩
      · have y1 := x2 x (by omega); have y2 := x3 x (by omega)
        exact ⟨by omega, by omega, .inl (by omega)⟩
    · have d1 := kK v; have rv := rr v
      have y1 := x1 (q₂ + k v) (by omega); have y2 := x1 (q₂ + (K - k v)) (by omega); have y3 := x3 (q₂ + k v) (by omega); have y4 := x3 (q₂ + (K - k v)) (by omega)
      rcases g with ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩ | ⟨l1, l2, l3⟩
      · refine ⟨by omega, by omega, ?_⟩
        rcases l2 with ⟨rfl, g | ⟨j, g, g', -⟩⟩ | ⟨g, -, g'⟩
        · exact .inr (.inr ⟨c, g, ⟨fun _ => hc'.2, fun _ => l1⟩⟩)
        · exact .inr (.inl ⟨l1, j, g, hL j g'⟩)
        · exact .inr (.inl ⟨hL i g, v, g', l1⟩)
      · refine ⟨by omega, by omega, ?_⟩
        rcases l2 with ⟨rfl, g | ⟨j, -, -, g⟩⟩ | ⟨-, g, -⟩
        · exact .inr (.inr ⟨H + c, g, ⟨fun h => absurd h l1, fun h => by omega⟩⟩)
        · omega
        · omega
      · exact ⟨by omega, by omega, .inl (by omega)⟩
      · exact ⟨by omega, by omega, .inl (by omega)⟩

end LargeTrees.LongChains
