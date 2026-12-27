import LargeTrees.Place.FamilyNumbers

/-!
# Colours from loads

`Fam.Sums`: inequalities between the ideal loads of a family, without colours. `graceful_of_sums` chooses the
probabilities of the colours from the loads: contacts of large hubs get their loads plus `θ`, and lengths that are
not needed are reserved.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

/-- Share of the lengths `d` that is used. -/
def goal (m : ℕ) (q τ : ℝ) (d : ℕ) : ℝ := 1 - q*(1 + τ*(1 - 2*d/m))

theorem goal_ge {m : ℕ} {q τ : ℝ} (hq : 0 ≤ q) (hτ : 0 ≤ τ) {d : ℕ} (hd : d ≤ m) :
    1 - q - q*τ ≤ goal m q τ d ∧ goal m q τ d ≤ 1 - q + q*τ := by
  have h1 : (0:ℝ) ≤ 2*d/m ∧ (2*d/m : ℝ) ≤ 2 := by
    constructor
    · positivity
    · rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, Nat.cast_zero, div_zero]; norm_num
      · rw [div_le_iff₀ (by exact_mod_cast h)]
        have : (d:ℝ) ≤ m := by exact_mod_cast hd
        linarith only [this]
  have h2 := mul_nonneg hq hτ
  unfold goal
  constructor <;> nlinarith only [h1.1, h1.2, h2]

namespace Fam
variable {m H n w : ℕ} {I ι : Type} [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι} [Fintype I] (hw : 0 < w)

/-- Load of the label `x` by contacts of the hub `j`. -/
def LQ (F : Fam m H n w I ι) (j : Fin H) (x : ℕ) : ℝ :=
  F.LV (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = some j) x

/-- Total demand for the length `d`. -/
def dem (F : Fam m H n w I ι) (d : ℕ) : ℝ :=
  F.LD hw F.free d + ∑ j, F.LQ j (d + F.C.a j) + (if F.C.dep = true then F.C.q else 0) + (H+1)*F.C.θ

/-- Conditions on loads. -/
structure Sums (F : Fam m H n w I ι) (J : ℕ) (R : Finset (Fin (m+1)))
    (nb : Fin (m+1) → Fin (m+1)) (τ K ρ₁ η γ : ℝ) : Prop where
  tot : ∑ i, ∑ U, F.φ i U ≤ 2*m
  lA : ∀ x : Fin (m+1), x.val ≠ 0 → F.LV (fun v => v ∈ F.Λ.image F.par) x ≤ F.C.q
  lN : ∀ x : Fin (m+1), x.val ≠ 0 → F.LV (fun v => v ∉ F.Λ.image F.par) x + (H+1)*F.C.θ ≤ 1 - 2*F.C.q
  lT : ∃ M : Fin H → ℕ → ℝ, (∀ j x, F.LQ j x + F.C.θ ≤ M j (x/F.C.B)) ∧
    ∀ b, ∑ j, M j b ≤ (1 - 2*F.C.q)*(1 - 2*F.C.q - F.C.q*(τ + K*τ^2))
  up : ∀ d, 1 ≤ d → d ≤ m → F.dem hw d ≤ if m < d + J then 1 else goal m F.C.q τ d + F.C.q*(K*τ^2)
  lI : ∀ k, ∑ i ∈ univ.filter (fun i => F.κ i = k), ∑ U, F.φ i U ≤ 1
  start : (F.Y₀.card : ℝ) ≤ ρ₁/4*J
  leaves : (F.Λ.card : ℝ) ≤ F.C.q*m + ρ₁/2*m
  free : ((F.Λᶜ \ F.Y₀).card : ℝ) ≤ ∑ i, ∑ U, F.φ i U*(F.Z i).card + ρ₁/4*m
  anch : F.C.q*m ≤
    ∑ i, ∑ U, F.φ i U*((F.Z i).filter fun u => u ∈ F.Λ.image F.par).card + ρ₁/4*J
  len : ∀ k, J ≤ k → k ≤ m → ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k),
    (if m < d + J then 1 else max (F.dem hw d) (goal m F.C.q τ d - F.C.q*(K*τ^2))) ≤
    ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), F.LD hw F.new d + ρ₁/8*k
  top : ((((Icc 1 m).filter fun d => m < d + J) \ lengths F.G F.Y₀ F.f₀).card : ℝ) ≤
    ∑ d ∈ (Icc 1 m).filter (fun d => m < d + J), F.LD hw F.new d + η/2*m
  rep : ∀ d, d ≤ m → m < d + J → d ∉ lengths F.G F.Y₀ F.f₀ → γ*m ≤ ((R.filter fun r =>
    ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ F.Y₀.image F.f₀ ∧ distLabel x (F.f₀ r) = d).card : ℝ)
  ord : ∀ T : Finset I, Set.InjOn F.κ ↑T → ∀ Q ⊆ R, ∀ v ∈ F.Λᶜ \ (F.Y₀ ∪ T.biUnion F.Z ∪ Q.image nb),
    (previous F.G (F.Y₀ ∪ T.biUnion F.Z ∪ Q.image nb) v).card ≤ 2
  parity : (∃ v ∈ F.Λᶜ, Even (F.G.degree v) ∧ v ∉ F.Y₀ ∧ (∀ i, v ∉ F.Z i) ∧ v ∉ R.image nb) ∨
      ((∀ v ∈ F.Λᶜ, Even (F.G.degree v) → v ∈ F.Y₀) ∧
        (∑ v ∈ F.Λᶜ.filter (fun v => Even (F.G.degree v)), (F.f₀ v).val) % 2 = 0)

omit [Fintype ι] [DecidableEq ι] in
theorem LV_nn (hφ : ∀ i U, 0 ≤ F.φ i U) (T : Fin (m+1) → Prop) (x : ℕ) : 0 ≤ F.LV T x :=
  sum_nonneg fun i _ => sum_nonneg fun U _ => mul_nonneg (hφ i U) (sum_nonneg fun _ _ => win_nn _ _ _ _)

omit [Fintype ι] [DecidableEq ι] in
theorem LD_nn (hφ : ∀ i U, 0 ≤ F.φ i U) (S : I → Finset (Sym2 (Fin (m+1)))) (d : ℕ) : 0 ≤ F.LD hw S d :=
  sum_nonneg fun i _ => sum_nonneg fun U _ => mul_nonneg (hφ i U) (sum_nonneg fun _ _ => prob_nn _ _)

omit [Fintype ι] [DecidableEq ι] in
/-- Labels of other vertices by type. -/
theorem LV_split (x : ℕ) : F.LV (fun v => v ∉ F.Λ.image F.par) x =
    F.LV (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = none) x + ∑ j, F.LQ j x := by
  unfold LQ LV
  rw [sum_comm (s:=(univ : Finset (Fin H))), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s:=(univ : Finset (Fin H))), ← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  rw [← mul_sum, ← mul_add]
  congr 1
  simp only [sum_filter]
  rw [sum_comm (s:=(univ : Finset (Fin H))), ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ F.Λ.image F.par
  · simp only [h, not_true_eq_false, false_and, if_false, sum_const_zero, add_zero]
  · rcases Option.eq_none_or_eq_some (F.ct v) with h1 | ⟨j, h1⟩
    · simp only [h, h1, not_false_eq_true, true_and, if_true, reduceCtorEq, if_false, sum_const_zero, add_zero]
    · simp only [h, h1, not_false_eq_true, true_and, if_true, reduceCtorEq, if_false, zero_add,
        Option.some.injEq, sum_ite_eq, mem_univ]

/-- Other colours. -/
def recol (F : Fam m H n w I ι) (C : Colours m H) : Fam m H n w I ι := {F with C := C}

variable {J : ℕ} {R : Finset (Fin (m+1))} {nb : Fin (m+1) → Fin (m+1)} {τ K ρ₁ η γ : ℝ}

omit [Fintype ι] in
/-- **Colours for given loads.** -/
theorem exists_colours (hF : ∀ i U, 0 ≤ F.φ i U) (hS : F.Sums hw J R nb τ K ρ₁ η γ) (hτ : 0 ≤ τ)
    (hK : 0 ≤ K) (hτ1 : τ + K*τ^2 ≤ 1) (hq : F.C.q*(1 + τ + K*τ^2) ≤ 1/4) :
    ∃ C : Colours m H, C.B = F.C.B ∧ C.a = F.C.a ∧ C.q = F.C.q ∧ C.θ = F.C.θ ∧ C.dep = F.C.dep ∧
      (∀ d : ℕ, 1 ≤ d → d + J ≤ m → |C.pd d - F.C.q*(1 + τ*(1 - 2*d/m))| ≤ F.C.q*(K*τ^2)) ∧
      (F.recol C).Numbers hw J R nb ρ₁ η γ := by
  obtain ⟨M, hM1, hM2⟩ := hS.lT
  have q0 := F.C.q0
  have th0 := F.C.th0
  have hQ (j x) : 0 ≤ F.LQ j x := LV_nn hF _ _
  have hKq : 0 ≤ F.C.q*(K*τ^2) := by positivity
  have hq2 : F.C.q ≤ 1/4 := F.C.q1
  have eq1 : F.C.q*(1 + τ + K*τ^2) = F.C.q + F.C.q*τ + F.C.q*(K*τ^2) := by ring
  have eq2 : F.C.q*(τ + K*τ^2) = F.C.q*τ + F.C.q*(K*τ^2) := by ring
  have hqτ : 0 ≤ F.C.q*τ := by positivity
  have h1q : F.C.q*τ + F.C.q*(K*τ^2) ≤ F.C.q := by rw [← eq2]; exact mul_le_of_le_one_right q0.le hτ1
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (1 - 2*F.C.q)*(1 - 2*F.C.q - F.C.q*(τ + K*τ^2)) := ⟨_, rfl⟩
  have hs1 : 0 < 1 - 2*F.C.q := by linarith only [hq2]
  have hs2 : 0 < 1 - 2*F.C.q - F.C.q*(τ + K*τ^2) := by linarith only [hq2, eq1, eq2, hq]
  have hσ0 : 0 < σ := by rw [hσ]; exact mul_pos hs1 hs2
  let pd (d : ℕ) : ℝ := if d = 0 ∨ m < d + J then 0 else
    1 - max (F.dem hw d) (goal m F.C.q τ d - F.C.q*(K*τ^2))
  have pd1 (d) : 0 ≤ pd d ∧ pd d ≤ F.C.q*(1 + τ + K*τ^2) ∧ (1 ≤ d → d ≤ m → F.dem hw d ≤ 1 - pd d) ∧
      (1 ≤ d → d + J ≤ m → |pd d - F.C.q*(1 + τ*(1 - 2*d/m))| ≤ F.C.q*(K*τ^2)) ∧
      (1 ≤ d → 1 - pd d ≤ if m < d + J then 1 else max (F.dem hw d) (goal m F.C.q τ d - F.C.q*(K*τ^2))) := by
    dsimp only [pd]
    by_cases h : d = 0 ∨ m < d + J
    · rw [if_pos h]
      refine ⟨le_rfl, by positivity, fun h1 h2 => ?_, fun h1 h2 => by omega, fun h1 => ?_⟩
      · have h3 := hS.up d h1 h2
        rw [if_pos (h.resolve_left (by omega))] at h3
        rwa [sub_zero]
      · rw [if_pos (h.resolve_left (by omega)), sub_zero]
    · rw [if_neg h]
      push_neg at h
      have h1 := hS.up d (by omega) (by omega)
      rw [if_neg (by omega)] at h1
      obtain ⟨h2, h3⟩ := goal_ge q0.le hτ (show d ≤ m by omega)
      have h6 := le_max_right (F.dem hw d) (goal m F.C.q τ d - F.C.q*(K*τ^2))
      have h7 : max (F.dem hw d) (goal m F.C.q τ d - F.C.q*(K*τ^2)) ≤ goal m F.C.q τ d + F.C.q*(K*τ^2) :=
        max_le h1 (by linarith only [hKq])
      refine ⟨by linarith only [h7, h3, h1q], by linarith only [eq1, h6, h2], fun _ _ => ?_, fun _ _ => ?_, fun _ => ?_⟩
      · rw [sub_sub_cancel]; exact le_max_left _ _
      · unfold goal at h6 h7
        unfold goal
        rw [abs_le]; constructor <;> linarith only [h6, h7]
      · rw [sub_sub_cancel, if_neg (by omega)]
  let C : Colours m H :=
    { B := F.C.B, a := F.C.a, q := F.C.q, θ := F.C.θ, pd := pd, dep := F.C.dep
      β := fun j b => M j b/σ
      t := fun j x => F.LQ j x + F.C.θ
      B0 := F.C.B0, q0 := F.C.q0, q1 := F.C.q1, th0 := F.C.th0, thq := F.C.thq
      pd0 := fun d => (pd1 d).1
      pd1 := fun d => (pd1 d).2.1.trans hq
      bnn := fun j b => by
        have h1 := hM1 j (b*F.C.B)
        rw [Nat.mul_div_cancel _ F.C.B0] at h1
        have h2 := hQ j (b*F.C.B)
        exact div_nonneg (by linarith only [h1, h2, th0]) hσ0.le
      bsum := fun b => by
        rw [← sum_div, div_le_one hσ0, hσ]; exact hM2 b
      t0 := fun j x => by have := hQ j x; linarith only [this]
      t1 := fun j x => by
        have h1 := hM1 j x
        have h2 : σ ≤ (1-2*F.C.q)*(1-F.C.q-pd (x - F.C.a j)) := by
          rw [hσ]
          refine mul_le_mul_of_nonneg_left ?_ hs1.le
          have := (pd1 (x - F.C.a j)).2.1
          linarith only [this, eq1, eq2]
        have h3 : 0 ≤ M j (x/F.C.B)/σ := div_nonneg (by linarith only [h1, hQ j x, th0]) hσ0.le
        refine h1.trans ?_
        calc M j (x/F.C.B) = M j (x/F.C.B)/σ*σ := (div_mul_cancel₀ _ hσ0.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 h3 }
  have sH (f : Fin H → ℝ) : ∑ j, (f j + F.C.θ) = ∑ j, f j + H*F.C.θ := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨C, rfl, rfl, rfl, rfl, rfl, fun d h1 h2 => (pd1 d).2.2.2.1 h1 h2, ?_⟩
  refine ⟨hS.tot, hS.lA, fun x hx => ?_, fun j x => ?_, fun d hd => ?_, hS.lI, hS.start, hS.leaves, hS.free, hS.anch,
    fun k hk hk' => ?_, hS.top, hS.rep, hS.ord, hS.parity⟩
  · have h1 := hS.lN x hx
    rw [LV_split] at h1
    have h2 : ∑ j, (if C.elig j x then C.t j x else 0) ≤ ∑ j, F.LQ j x + H*F.C.θ := by
      rw [← sH]
      refine sum_le_sum fun j _ => ?_
      split
      · exact le_rfl
      · have := hQ j x; linarith only [this, th0]
    have h3 : C.rO x = 1 - 2*F.C.q - ∑ j, (if C.elig j x then C.t j x else 0) := rfl
    have h4 : 0 ≤ F.LV (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = none) x := LV_nn hF _ _
    show F.LV (fun v => v ∉ F.Λ.image F.par ∧ F.ct v = none) x ≤ C.rO x ∧ F.C.θ ≤ C.rO x
    rw [h3]
    constructor <;> linarith only [h1, h2, h4, th0]
  · show F.LQ j x ≤ F.LQ j x + F.C.θ
    linarith only [th0]
  · have h1 := (pd1 d).2.2.1 (by omega) (Nat.lt_succ_iff.1 d.isLt)
    have h2 : ∑ z : Fin H × Fin (m+1), (if C.elig z.1 z.2 ∧ C.low z.1 z.2 = d then C.t z.1 z.2 else 0) ≤
        ∑ j, F.LQ j (d + F.C.a j) + H*F.C.θ := by
      rw [← sH, Fintype.sum_prod_type]
      refine sum_le_sum fun j _ => ?_
      by_cases h3 : ∃ x : Fin (m+1), C.elig j x ∧ C.low j x = d
      · obtain ⟨x, hx1, hx2⟩ := h3
        have val {y : Fin (m+1)} (h4 : C.elig j y) (h5 : C.low j y = d) : y.val = d.val + F.C.a j := by
          have h6 : y.val - F.C.a j = d.val := congrArg Fin.val h5
          have h7 : F.C.a j < y.val % F.C.B := h4
          have h8 := Nat.mod_le y.val F.C.B
          omega
        rw [sum_eq_single x]
        · rw [if_pos ⟨hx1, hx2⟩]
          show F.LQ j x.val + F.C.θ ≤ _
          rw [val hx1 hx2]
        · intro y _ hy
          exact if_neg fun h4 => hy (Fin.ext ((val h4.1 h4.2).trans (val hx1 hx2).symm))
        · exact fun h4 => absurd (mem_univ _) h4
      · refine (sum_eq_zero fun x _ => if_neg fun h4 => h3 ⟨x, h4⟩).le.trans ?_
        have := hQ j (d + F.C.a j); linarith only [this, th0]
    have h3 : C.rD d = 1 - pd d - (if F.C.dep = true then F.C.q else 0) -
      ∑ z : Fin H × Fin (m+1), (if C.elig z.1 z.2 ∧ C.low z.1 z.2 = d then C.t z.1 z.2 else 0) := rfl
    have h4 : 0 ≤ F.LD hw F.free d := LD_nn hw hF _ _
    show F.LD hw F.free d ≤ C.rD d ∧ F.C.θ ≤ C.rD d
    rw [h3]
    unfold dem at h1
    constructor <;> linarith only [h1, h2, h4, th0]
  · refine le_trans (sum_le_sum fun d hd => ?_) (hS.len k hk hk')
    exact (pd1 d).2.2.2.2 (mem_Icc.1 (mem_filter.1 hd).1).1

omit [Fintype ι] [DecidableEq ι] [Fintype I] in
theorem Fit.recol {r : ℕ} (h : F.Fit r) {C : Colours m H} (h1 : C.B = F.C.B) (h2 : C.a = F.C.a)
    (h3 : C.dep = F.C.dep) : (F.recol C).Fit r := by
  obtain ⟨C₀, G, Λ, par, Y₀, f₀, Z, P, φ, κ, step, ct⟩ := F
  obtain ⟨B, a, q, θ, pd, β, t, dep, _, _, _, _, _, _, _, _, _, _, _⟩ := C
  obtain ⟨B', a', q', θ', pd', β', t', dep', _, _, _, _, _, _, _, _, _, _, _⟩ := C₀
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  exact ⟨h.base, h.sub₀, h.zero, h.par₀, h.sub, h.out, h.rk, h.stp, h.one, h.fit, h.awayL, h.awayD, h.gap, h.sep, h.nn⟩

omit [Fintype ι] in
theorem Spread.recol {K₀ K₁ K₂ K' ν : ℝ} (h : F.Spread K₀ K₁ K₂ K' ν) {C : Colours m H} (h2 : C.a = F.C.a)
    (h3 : C.dep = F.C.dep) : (F.recol C).Spread K₀ K₁ K₂ K' ν := by
  obtain ⟨C₀, G, Λ, par, Y₀, f₀, Z, P, φ, κ, step, ct⟩ := F
  obtain ⟨B, a, q, θ, pd, β, t, dep, _, _, _, _, _, _, _, _, _, _, _⟩ := C
  obtain ⟨B', a', q', θ', pd', β', t', dep', _, _, _, _, _, _, _, _, _, _, _⟩ := C₀
  dsimp only at h2 h3
  subst h2 h3
  exact ⟨h.phi, h.card, h.dup, h.win, h.con⟩

end Fam

/-- **Load inequalities suffice.** -/
theorem graceful_of_sums {q K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/8) (hK : 0 ≤ K) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 →
    ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ (H r A : ℕ) (K₀ K₁ K₂ K' : ℝ), 1 ≤ r → 0 < K₀ → 0 < K₁ →
    0 < K₂ → 0 < K' → ∃ B₀ : ℕ, ∀ B ≥ B₀, 0 < B → ∀ θ : ℝ, 0 < θ → ∃ ν : ℝ, 0 < ν ∧
    ∃ w₀ m₀ : ℕ, ∀ w ≥ w₀, ∀ hw : 0 < w, ∀ m ≥ m₀, 1 ≤ m → ∀ J : ℕ, ξ*m ≤ J → 4*J ≤ m →
    ∀ (n : ℕ) (I ι : Type) [Fintype I] [Fintype ι] [DecidableEq ι] (F : Fam m H n w I ι),
    F.C.B = B → F.C.q = q → F.C.θ = θ → (∀ j, F.C.a j ≤ A) →
    F.Fit r → F.Spread K₀ K₁ K₂ K' ν → ∀ (R : Finset (Fin (m+1))) (nb : Fin (m+1) → Fin (m+1)),
    Ready F.G F.Λ F.Y₀ F.Z R nb → Pendant F.G F.Λ F.par → F.G.IsTree →
    F.Sums hw J R nb τ K ρ₁ η γ → Graceful F.G := by
  obtain ⟨τ₀, h0, h1⟩ := graceful_of_fam hq (hq1.trans (by norm_num)) hK
  refine ⟨min τ₀ (1/(1+K)), lt_min h0 (by positivity), fun τ ht hτ => ?_⟩
  obtain ⟨ρ₁, hρ₁, h2⟩ := h1 τ ht (hτ.trans (min_le_left _ _))
  have ht1 : τ + K*τ^2 ≤ 1 := by
    have h3 : τ*(1+K) ≤ 1 := (le_div_iff₀ (by positivity)).1 (hτ.trans (min_le_right _ _))
    have h4 : 0 ≤ K*τ := by positivity
    have h5 : τ ≤ 1 := by linarith only [h3, h4]
    have h6 : K*τ^2 ≤ K*τ := by
      refine mul_le_mul_of_nonneg_left ?_ hK
      rw [sq]; exact mul_le_of_le_one_right ht.le h5
    linarith only [h3, h6]
  refine ⟨ρ₁, hρ₁, fun ξ hξ hξ1 γ hγ => ?_⟩
  obtain ⟨η, hη, h3⟩ := h2 ξ hξ hξ1 γ hγ
  refine ⟨η, hη, fun H r A K₀ K₁ K₂ K' hr hK₀ hK₁ hK₂ hK' => ?_⟩
  obtain ⟨B₀, h4⟩ := h3 H r A K₀ K₁ K₂ K' hr hK₀ hK₁ hK₂ hK'
  refine ⟨B₀, fun B hB hB0 θ hθ => ?_⟩
  obtain ⟨ν, hν, w₀, m₀, h5⟩ := h4 B hB hB0 θ hθ
  refine ⟨ν, hν, w₀, m₀, fun w hww hw m hm hm1 J hJ hJ4 n I ι _ _ _ F hFB hFq hFθ hFA hfit hs R nb hR hΛ hT hS => ?_⟩
  obtain ⟨C, c1, c2, c3, c4, c5, c6, c7⟩ := Fam.exists_colours hw hfit.nn hS ht.le hK ht1 (by
    rw [hFq]
    have : 1 + τ + K*τ^2 ≤ 2 := by linarith only [ht1]
    calc q*(1 + τ + K*τ^2) ≤ 1/8*2 := mul_le_mul hq1 this (by positivity) (by norm_num)
      _ = 1/4 := by norm_num)
  refine h5 w hww hw m hm hm1 J hJ hJ4 n I ι (F.recol C) (c1.trans hFB) (c3.trans hFq) (c4.trans hFθ) (fun j => ?_)
    (fun d h6 h7 => ?_) (hfit.recol c1 c2 c5) (hs.recol c2 c5) R nb ?_ hΛ hT c7
  · show C.a j ≤ A
    rw [c2]; exact hFA j
  · have := c6 d h6 h7
    rwa [hFq] at this
  · exact ⟨hR.inj, fun r hr => ⟨(hR.mem r hr).1, (hR.mem r hr).2.1, (hR.mem r hr).2.2.1, (hR.mem r hr).2.2.2.1,
      fun e => (hR.mem r hr).2.2.2.2 _⟩, fun r hr u h8 h9 => ⟨(hR.only r hr u h8 h9).1, fun e => (hR.only r hr u h8 h9).2 _⟩,
      hR.sep⟩

end LargeTrees.Place
