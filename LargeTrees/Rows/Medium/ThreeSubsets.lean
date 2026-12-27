import LargeTrees.Rows.Medium.PatternTests

/-!
# Three random subsets

`trio`: a set `E` of copies, labels and lengths that keeps the paths and has long lists contains disjoint subsets `T 0` (for gadgets),
`T 1` (flexible core) and `T 2` (spares), all of small charge, such that the first still keeps paths and gadgets, the second has
completions for every object, and the third has many objects of every class.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

variable {C : Type} [Fintype C] {m : ℕ}

/-- Objects other than the long lengths. -/
def Eo (E : Finset (Md C m)) : Finset (Md C m) := E.filter fun s => ∀ d, s = ln d → 10 * d.val ≤ 9 * m
/-- Objects other than the lengths above `2m/5`. -/
def Es (E : Finset (Md C m)) : Finset (Md C m) := E.filter fun s => ∀ d, s = ln d → 5 * d.val ≤ 2 * m

omit [Fintype C] in
theorem Es_sub (E : Finset (Md C m)) : Es E ⊆ Eo E := fun s hs => by
  obtain ⟨h1, h2⟩ := mem_filter.1 hs
  exact mem_filter.2 ⟨h1, fun d hd => by have := h2 d hd; omega⟩
omit [Fintype C] in
theorem Eo_sub (E : Finset (Md C m)) : Eo E ⊆ E := filter_subset _ _

/-- Long lists in `E`. -/
structure LongLists (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (l : ℕ) (E : Finset (Md C m)) (g : ℝ) : Prop where
  dl : ∀ (a : Fin (m+1)) (b : Fin 2), (∃ c, u c = a) → g * m ≤ (((wd m).filter fun d => ln d ∈ Eo E ∧ lb (xo a d) ∈ Eo E ∧ d.val % 2 = b.val).card : ℝ)
  al : ∀ d d₂ : Fin (m+1), 5 * d.val ≤ m → 5 * d₂.val ≤ 2 * m → ln d ∈ E → ln d₂ ∈ E → g ≤ ∑ a, if lb (pl (u a) d) ∈ Eo E ∧ lb (mi (u a) d₂) ∈ Eo E then vt θ G l u a else 0
  core : ∀ s ∈ E, g * m ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
    ∀ z ∈ tri e, z ≠ s → z ∈ Es E).card : ℝ)
  typed : ∀ θ : Bool × Bool, g * (m:ℝ)^2 ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Es E ∧
    (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ)
  cls : ∀ j, g * m ≤ (((med u).grp (Es E) j).card : ℝ)

/-- Good disjoint subsets. -/
structure Trio (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (l r : ℕ) (lo hi Δ : ℤ) (E : Finset (Md C m)) (T : Fin 3 → Finset (Md C m))
    (β : Fin 3 → ℝ) (c' g₀ g₁ g₂ : ℝ) : Prop where
  dis : ∀ p q, p ≠ q → Disjoint (T p) (T q)
  row : ∀ s p, cg u (T p) s ≤ β p * m
  cnt : ∀ p, ((T p).card : ℝ) ≤ β p * m
  stp : ∀ x, ∀ j < 2*l+1, ∀ p, ∑ w ∈ T p, wc (ωs u θ G x j) (Fst u x) w ≤ β p
  lab : ∀ v p, ∑ w ∈ T p, wc (ω₀ θ G) (Flab u v) w ≤ β p
  len : ∀ v p, ∑ w ∈ T p, wc (ω₀ θ G) (Flen u v) w ≤ β p
  far : ∀ v p, ∑ w ∈ T p, wc (vt θ G l u) (Ffar u v) w ≤ β p
  k₀ : Keeps u θ (fun j => G (0+j)) l r lo hi Δ c' (nv (Eo E)) (nv (Eo E ∩ T 0))
  k₁ : Keeps u θ (fun j => G (l+j)) l r lo hi Δ c' (nv (Eo E)) (nv (Eo E ∩ T 0))
  dl : ∀ (a : Fin (m+1)) (b : Fin 2), (∃ c, u c = a) → g₀ * m ≤ (((wd m).filter fun d => ln d ∈ Eo E ∩ T 0 ∧ lb (xo a d) ∈ Eo E ∩ T 0 ∧ d.val % 2 = b.val).card : ℝ)
  al : ∀ d d₂ : Fin (m+1), 5 * d.val ≤ m → 5 * d₂.val ≤ 2 * m → ln d ∈ E → ln d₂ ∈ E → g₀ ≤ ∑ a, if lb (pl (u a) d) ∈ Eo E ∩ T 0 ∧ lb (mi (u a) d₂) ∈ Eo E ∩ T 0
    then vt θ G l u a else 0
  core : ∀ s ∈ E, g₁ * m ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ s ∈ tri e ∧
    ∀ z ∈ tri e, z ≠ s → z ∈ Es E ∩ T 1).card : ℝ)
  typed : ∀ θ : Bool × Bool, g₁ * (m:ℝ)^2 ≤ ((univ.filter fun e : Md C m × Md C m × Md C m => (med u).IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ Es E ∩ T 1 ∧
    (med u).cls e.1 = entry θ 0 ∧ (med u).cls e.2.1 = entry θ 1 ∧ (med u).cls e.2.2 = entry θ 2).card : ℝ)
  pool : ∀ j, g₂ * m ≤ (((med u).grp (Es E ∩ T 2) j).card : ℝ)

theorem and_prob {A : Type} [Fintype A] {p : Law A} {U V : A → Prop} {a b : ℝ} (h : prob p (fun x => ¬ U x) ≤ a) (h' : prob p (fun x => ¬ V x) ≤ b) :
    prob p (fun x => ¬ (U x ∧ V x)) ≤ a + b := by
  have h1 := Place.prob_union p (fun x => ¬ (U x ∧ V x)) (univ : Finset Bool) (fun j x => if j then ¬ U x else ¬ V x) fun x hx => by
    by_cases hU : U x
    · exact ⟨false, mem_univ _, fun hV => hx ⟨hU, hV⟩⟩
    · exact ⟨true, mem_univ _, hU⟩
  rw [Fintype.sum_bool] at h1
  simp only [if_true, Bool.false_eq_true, if_false] at h1
  linarith only [h, h', h1]

set_option maxHeartbeats 1000000 in
/-- **Three random subsets.** -/
theorem trio {B κ D g c₁ η : ℝ} {l : ℕ} {ν : Fin 3 → ℝ} (hB : 1 ≤ B) (hl : 3 ≤ l) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hD : 0 < D) (h0 : ∀ p, 0 ≤ ν p)
    (h1 : ∑ p, ν p ≤ 1) (hη : 0 < η) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (C : Type) [Fintype C] (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (p r : ℕ) (ε c₀ O : ℝ) (lo hi Δ : ℤ)
      (E : Finset (Md C m)), 1 ≤ m → (Fintype.card C : ℝ) ≤ B * m → 1 ≤ O → O ≤ D * ((m+1 : ℕ) : ℝ) * ((m+1 : ℕ) : ℝ)^(-κ) →
      (∀ a : Fin (m+1), ((univ.filter fun c => u c = a).card : ℝ) ≤ O) → Centres u θ G (2*l+1) p l r ε c₀ → 2*p ≤ l → 0 ≤ ε → ε ≤ D * ((m+1 : ℕ) : ℝ)^(-κ) →
      Keeps u θ (fun j => G (0+j)) l r lo hi Δ c₁ (nv (Eo E)) (nv (Eo E)) → Keeps u θ (fun j => G (l+j)) l r lo hi Δ c₁ (nv (Eo E)) (nv (Eo E)) → LongLists u θ G l E g →
      ∃ T, Trio u θ G l r lo hi Δ E T (fun p => ν p * (6*B+4) + η) (ν 0 ^ (2*l) * c₁ - η) (ν 0 ^ 2 * g - η) (ν 1 ^ 3 * g - η) (ν 2 * g - η) := by
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = 9*l*D + 4*D + 6*B + 2*l + 20 := ⟨_, rfl⟩
  have hlD : 0 ≤ 9*l*D := by positivity
  have hl0 : (3:ℝ) ≤ l := by exact_mod_cast hl
  have hD'0 : 0 < D' := by rw [hD']; linarith only [hlD, hD, hB, hl0]
  obtain ⟨m₁, h₁⟩ := sample_charge (κ:=κ) (D:=D') (η:=η) (ε₀:=1/15) hκ hD'0 hη (by norm_num) (l+2)
  obtain ⟨m₂, h₂⟩ := sample_large (κ:=κ) (D:=D') (η:=η) (ε₀:=1/15) hκ hD'0 hη (by norm_num) (l+2) (K:=2*l) (by omega)
  refine ⟨max m₁ m₂, fun m hm C _ u θ G p r ε c₀ O lo hi Δ E hm1 hC hO hOD hocc hc hp hε hεD hk₀ hk₁ hL => ?_⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm1
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m+1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hNm : N = m + 1 := by rw [hN]; push_cast; rfl
  have hN1 : 1 ≤ N := by rw [hNm]; linarith only [hm0]
  have hN0 : 0 < N := by linarith only [hN1]
  have hN2 : N ≤ 2 * m := by rw [hNm]; linarith only [hm1']
  have hMd : Fintype.card (Md C m) = (Fintype.card C + 2*m+1) + 1 := by simp [Md]; omega
  let φ : Md C m ≃ Fin ((Fintype.card C + 2*m+1) + 1) := Fintype.equivFinOfCardEq hMd
  have CH : ChargeOK φ h0 h1 D' (D' * ((m+1 : ℕ) : ℝ)^(l+2)) (D' * ((m+1 : ℕ) : ℝ)^(-κ)) η (1/15) := fun ι _ f a b c d =>
    h₁ m ((le_max_left _ _).trans hm) (Md C m) _ φ ν h0 h1 ι f a b c d
  have PA : PatOK φ h0 h1 D' (D' * ((m+1 : ℕ) : ℝ)^(l+2)) (D' * ((m+1 : ℕ) : ℝ)^(-κ)) η (1/15) (2*l) := fun ι E _ _ part S b a1 a2 a3 a4 a5 =>
    h₂ m ((le_max_right _ _).trans hm) (Md C m) _ φ ν h0 h1 ι E part S b a1 a2 a3 a4 a5
  rw [← hN] at CH PA hOD hεD
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = N^(-κ) := ⟨_, rfl⟩
  rw [← hρ] at CH PA hOD hεD
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  -- counts
  have cN (x : ℝ) (k : ℕ) (hk : k ≤ l+2) (hx : x ≤ D' * N^k) : x ≤ D' * N^(l+2) :=
    hx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN1 hk) hD'0.le)
  have c1 : (Fintype.card (Md C m) : ℝ) ≤ D' * N^(l+2) := cN _ 1 (by omega) (by
    rw [hMd, pow_one]; push_cast
    have : (B+2)*N ≤ D'*N := mul_le_mul_of_nonneg_right (by rw [hD']; linarith only [hlD, hD, hB, hl0]) hN0.le
    have h3 : B * m ≤ B * N := mul_le_mul_of_nonneg_left (by rw [hNm]; linarith only) (by linarith only [hB])
    linarith only [this, hC, hNm, h3])
  have c2 : (N : ℝ) ≤ D' * N^(l+2) := cN _ 1 (by omega) (by
    rw [pow_one]; exact le_mul_of_one_le_left hN0.le (by rw [hD']; linarith only [hlD, hD, hB, hl0]))
  have c3 : (6 : ℝ) ≤ D' * N^(l+2) := cN _ 0 (by omega) (by rw [pow_zero, hD']; linarith only [hlD, hD, hB, hl0])
  have c4 : 2 * N ≤ D' * N^(l+2) := cN _ 1 (by omega) (by
    rw [pow_one]; exact mul_le_mul_of_nonneg_right (by rw [hD']; linarith only [hlD, hD, hB, hl0]) hN0.le)
  have c5 : N^2 ≤ D' * N^(l+2) := cN _ 2 (by omega) (le_mul_of_one_le_left (by positivity) (by rw [hD']; linarith only [hlD, hD, hB, hl0]))
  have c6 : N^(l+1) ≤ D' * N^(l+2) := cN _ (l+1) (by omega) (le_mul_of_one_le_left (by positivity) (by rw [hD']; linarith only [hlD, hD, hB, hl0]))
  have c7 : N * (2*l+1) ≤ D' * N^(l+2) := cN _ 1 (by omega) (by
    rw [pow_one, mul_comm]; exact mul_le_mul_of_nonneg_right (by rw [hD']; linarith only [hlD, hD, hB, hl0]) hN0.le)
  -- influences
  have r0 : 1 / N ≤ ρ := by
    rw [hρ, one_div, ← rpow_neg_one]; exact rpow_le_rpow_of_exponent_le hN1 (by linarith only [hκ1])
  have r1 (x : ℝ) (hx : 0 ≤ x) (hx' : 2 * x ≤ D') : x / m ≤ D' * ρ := by
    calc x / m ≤ 2 * x * (1 / N) := by rw [mul_one_div, div_le_div_iff₀ hm0 hN0]; nlinarith only [mul_le_mul_of_nonneg_left hN2 hx]
      _ ≤ D' * ρ := mul_le_mul hx' r0 (by positivity) hD'0.le
  have r2 : 2 * O / m ≤ D' * ρ := by
    rw [div_le_iff₀ hm0]
    have h3 : D * N * ρ ≤ D * (2*m) * ρ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 hD.le) hρ0.le
    have h4 : 4*D*(ρ*m) ≤ D'*(ρ*m) := mul_le_mul_of_nonneg_right (by rw [hD']; linarith only [hlD, hD, hB, hl0]) (by positivity)
    linarith only [hOD, h3, h4]
  have r3 (k : ℝ) (hk : 0 ≤ k) (hk' : k * D ≤ D') : k * ε ≤ D' * ρ :=
    (mul_le_mul_of_nonneg_left hεD hk).trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hk' hρ0.le)
  have r4 : 2 * ε ≤ D' * ρ := r3 2 (by norm_num) (by rw [hD']; linarith only [hlD, hD, hB, hl0])
  have r5 : l * (9 * ε) ≤ D' * ρ := by
    have := r3 (9*l) (by positivity) (by rw [hD']; linarith only [hlD, hD, hB, hl0])
    linarith only [this]
  have d3 : 3 ≤ D' := by rw [hD']; linarith only [hlD, hD, hB, hl0]
  have hvt := hc.vt_facts (l:=l) (by omega)
  have hω₀ (c) : 0 ≤ ω₀ θ G c := by unfold ω₀; split; exact hc.nn c; exact le_rfl
  have hω₀' : ∑ c, ω₀ θ G c ≤ 1 := by unfold ω₀; rw [sum_ite_mem, univ_inter]; exact (hc.one 0 (by omega)).le
  have hstp (x : Fin (m+1)) (j : ℕ) (hj : j < 2*l+1) : ∑ c, ωs u θ G x j c ≤ 1 := by
    calc _ ≤ ∑ c, if c ∈ G j then θ c else 0 := sum_le_sum fun c _ => by
          unfold ωs
          by_cases h : c ∈ G j
          · rw [if_pos h]; split; exact le_rfl; exact hc.nn c
          · rw [if_neg h, if_neg fun h2 => h h2.1]
      _ = ∑ c ∈ G j, θ c := by rw [sum_ite_mem, univ_inter]
      _ ≤ 1 := (hc.one j hj).le
  -- the tests
  have t1 := test_row CH hB hm1 hC hO hocc c1 (by rw [hD']; linarith only [hlD, hD, hB, hl0]) r2
  have t2 := test_cnt CH hm1 hC (by linarith only [c3]) (by rw [hD']; linarith only [hlD, hD, hB, hl0]) (r1 1 zero_le_one (by linarith only [d3]))
  have t3 := test_wc CH (ι:=Fin (m+1) × Fin (2*l+1)) (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, ← hN]; push_cast; exact c7)
    (ω:=fun i => ωs u θ G i.1 i.2.val) (F:=fun i => Fst u i.1) (fun i c => by dsimp only; unfold ωs; split; exact hc.nn c; exact le_rfl)
    (fun i => hstp i.1 i.2.val i.2.2)
    (fun i c _ => step_card _ _) d3 (fun i w => (hc.step_point i.2.2 hε i.1 w).trans r4)
  have t4 := test_wc CH (ι:=Fin (m+1)) (by rw [Fintype.card_fin, ← hN]; exact c2) (ω:=fun _ => ω₀ θ G) (F:=fun v => Flab u v) (fun _ => hω₀) (fun _ => hω₀')
    (fun v c _ => lab_card v c) d3 (fun v w => (hc.lab_point (by omega) hε v w).1.trans r4)
  have t5 := test_wc CH (ι:=Fin (m+1)) (by rw [Fintype.card_fin, ← hN]; exact c2) (ω:=fun _ => ω₀ θ G) (F:=fun v => Flen u v) (fun _ => hω₀) (fun _ => hω₀')
    (fun v c _ => len_card v c) d3 (fun v w => (hc.lab_point (by omega) hε v w).2.trans r4)
  have t6 := test_wc CH (ι:=Fin (m+1)) (by rw [Fintype.card_fin, ← hN]; exact c2) (ω:=fun _ => vt θ G l u) (F:=fun v => Ffar u v) (fun _ => hvt.1) (fun _ => hvt.2.1)
    (fun v c h => far_card h v) d3 (fun v w => (hc.far_point (by omega) hε v w).trans r4)
  have t7 := test_keep PA hc (by omega) hp (by omega) hk₀ (by rw [← hN]; exact c6) d3 r5 hε
  have t8 := test_keep PA hc (by omega) hp (by omega) hk₁ (by rw [← hN]; exact c6) d3 r5 hε
  have t9 := test_dl PA (by omega) hm1 hL.dl (by rw [← hN]; exact c4) (by linarith only [d3]) (r1 2 zero_le_two (by rw [hD']; linarith only [hlD, hD, hB, hl0]))
  have t10 := test_al (Wd:=fun d => ln d ∈ E) PA (by omega) hc (by omega) hε hL.al (by rw [← hN]; exact c5) (by linarith only [d3]) r4
  have t11 := test_core PA (by omega) hB hm1 hC hO hocc hL.core c1 (by rw [hD']; linarith only [hlD, hD, hB, hl0]) r2
  have t12 := test_typed PA (by omega) hB hm1 hC hL.typed (by linarith only [c3]) (by rw [hD']; linarith only [hlD, hD, hB, hl0])
    (r1 (2*B) (by linarith only [hB]) (by rw [hD']; linarith only [hlD, hD, hB, hl0]))
  have t13 := test_pool CH hm1 hC c3 (by rw [hD']; linarith only [hlD, hD, hB, hl0]) (r1 1 zero_le_one (by linarith only [d3])) hL.cls
  have all := and_prob t1 (and_prob t2 (and_prob t3 (and_prob t4 (and_prob t5 (and_prob t6 (and_prob t7 (and_prob t8 (and_prob t9 (and_prob t10
    (and_prob t11 (and_prob t12 t13)))))))))))
  obtain ⟨y, _, hy⟩ := positive_outcome (lt_of_le_of_lt all (by norm_num))
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := not_not.1 hy
  have b1 (p) : ν p * (6*B) + η ≤ ν p * (6*B+4) + η := by linarith only [h0 p]
  have b2 (p) : ν p * (B+4) + η ≤ ν p * (6*B+4) + η := by
    have := mul_nonneg (h0 p) (show 0 ≤ B by linarith only [hB]); linarith only [this]
  have b3 (p) : ν p * 3 + η ≤ ν p * (6*B+4) + η := by
    have := mul_nonneg (h0 p) (show 0 ≤ B by linarith only [hB]); linarith only [this, h0 p]
  exact ⟨marked φ y,
    { dis := fun p q h => marked_disj φ y h
      row := fun s p => (a1 s p).trans (mul_le_mul_of_nonneg_right (b1 p) hm0.le)
      cnt := fun p => (a2 p).trans (mul_le_mul_of_nonneg_right (b2 p) hm0.le)
      stp := fun x j hj p => (a3 (x, ⟨j, hj⟩) p).trans (b3 p)
      lab := fun v p => (a4 v p).trans (b3 p)
      len := fun v p => (a5 v p).trans (b3 p)
      far := fun v p => (a6 v p).trans (b3 p)
      k₀ := a7
      k₁ := a8
      dl := a9
      al := a10
      core := a11
      typed := a12
      pool := fun j => a13 j 2 }⟩

end LargeTrees.Rows
