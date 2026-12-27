import LargeTrees.Place.LocalEvents
import LargeTrees.Rows.ColourConcentration

/-!
# Three random disjoint subsets

`sample`: colour every object of a finite set independently; many weighted pattern counts are then all close to their means.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree RandomTree.Colour LargeTrees.Round
open scoped Classical

/-- Colour `p` with probability `ν p`, and no colour otherwise. -/
def marks (ν : Fin 3 → ℝ) (h0 : ∀ p, 0 ≤ ν p) (h1 : ∑ p, ν p ≤ 1) : Law (Option (Fin 3)) where
  mass a := a.elim (1 - ∑ p, ν p) ν
  pos a := by cases a; exact sub_nonneg.2 h1; exact h0 _
  total := by rw [Fintype.sum_option]; simp

theorem mem_drawn {m : ℕ} {𝒜 : Type} (sel : 𝒜 → Fin 3 → Prop) (y : Fin (m+1) → 𝒜) (v : Nm m) : v ∈ drawn sel y ↔ sel (y v.2) v.1 := by
  unfold drawn; simp only [mem_filter, mem_univ, true_and]

theorem pr_eq {m : ℕ} {𝒜 : Type} [Fintype 𝒜] (P : Fin (m+1) → Law 𝒜) (sel : 𝒜 → Fin 3 → Prop) (v : Nm m) :
    pr P sel v = ∑ a, (P v.2).mass a * (if sel a v.1 then (1:ℝ) else 0) := sum_congr rfl fun a _ => by congr

section
variable {V : Type} [Fintype V] {M : ℕ} (φ : V ≃ Fin (M+1))

/-- Objects of colour `p`. -/
def marked (y : Fin (M+1) → Option (Fin 3)) (p : Fin 3) : Finset V := univ.filter fun v => y (φ v) = some p

theorem marked_disj (y : Fin (M+1) → Option (Fin 3)) {p q : Fin 3} (h : p ≠ q) : Disjoint (marked φ y p) (marked φ y q) :=
  disjoint_left.2 fun _ h1 h2 => h (Option.some.inj ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))

theorem sample {ν : Fin 3 → ℝ} (h0 : ∀ p, 0 ≤ ν p) (h1 : ∑ p, ν p ≤ 1) {ι E : Type} [Fintype ι] [Fintype E] (part : ι → Fin 3)
    (S : ι → E → Finset V) (b : ι → E → ℝ) {ρ D η : ℝ} {K : ℕ} (hρ : 0 < ρ) (hD : 0 < D) (hK0 : 0 < K) (hb : ∀ i e, 0 ≤ b i e)
    (hK : ∀ i e, (S i e).card ≤ K) (hbD : ∀ i, ∑ e, b i e ≤ D) (hi : ∀ i v, ∑ e, (if v ∈ S i e then b i e else 0) ≤ ρ) (hη : 0 ≤ η) :
    prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i,
      |∑ e, (if S i e ⊆ marked φ y (part i) then b i e else 0) - ∑ e, b i e * ν (part i) ^ (S i e).card| ≤ η) ≤
        Fintype.card ι * (2 * exp (-(η^2 / (6*ρ*K*D)))) := by
  let P : Fin (M+1) → Law (Option (Fin 3)) := fun _ => marks ν h0 h1
  let sel : Option (Fin 3) → Fin 3 → Prop := fun a p => a = some p
  let g (p : Fin 3) (v : V) : Nm M := (p, φ v)
  have hg (p) : Injective (g p) := fun v w h => φ.injective (Prod.ext_iff.1 h).2
  let S' (i : ι) (e : E) : Finset (Nm M) := (S i e).image (g (part i))
  have hpr (p : Fin 3) (x : Fin (M+1)) : pr P sel (p, x) = ν p := by
    rw [pr_eq, Fintype.sum_option]
    simp [marks, P, sel]
  have key := typical_sq P sel S' b hρ hD hK0 hb (fun i e _ v hv w hw hvw h => hvw (by
      obtain ⟨a, _, rfl⟩ := mem_image.1 hv
      obtain ⟨c, _, rfl⟩ := mem_image.1 hw
      exact Prod.ext rfl h)) (fun i e => card_image_le.trans (hK i e)) hbD (fun i v => by
      by_cases h : v.1 = part i
      · refine le_trans (le_of_eq (sum_congr rfl fun e _ => if_congr ?_ rfl rfl)) (hi i (φ.symm v.2))
        constructor
        · intro h2
          obtain ⟨a, ha, h3⟩ := mem_image.1 h2
          rw [← h3]; show φ.symm (φ a) ∈ _; rwa [φ.symm_apply_apply]
        · exact fun h2 => mem_image.2 ⟨_, h2, Prod.ext h.symm (φ.apply_symm_apply _)⟩
      · refine (le_of_eq (sum_eq_zero fun e _ => if_neg fun h2 => h ?_)).trans hρ.le
        obtain ⟨a, _, h3⟩ := mem_image.1 h2
        rw [← h3]) hη
  have h3 (y : Fin (M+1) → Option (Fin 3)) (i) : val (S' i) (b i) (drawn sel y) = ∑ e, if S i e ⊆ marked φ y (part i) then b i e else 0 :=
    sum_congr rfl fun e _ => if_congr (by
      constructor
      · intro h v hv
        exact mem_filter.2 ⟨mem_univ _, (mem_drawn sel y _).1 (h (mem_image_of_mem _ hv))⟩
      · intro h v hv
        obtain ⟨a, ha, rfl⟩ := mem_image.1 hv
        exact (mem_drawn sel y _).2 (mem_filter.1 (h ha)).2) rfl rfl
  have h4 (i) : avg (S' i) (b i) (pr P sel) = ∑ e, b i e * ν (part i) ^ (S i e).card :=
    sum_congr rfl fun e _ => by
      rw [prod_image fun v _ w _ h => hg _ h, prod_congr rfl fun v _ => hpr (part i) (φ v), prod_const]
  simp only [h3, h4] at key
  exact key

end

/-- Polynomials lose against `exp (-a m^κ)`. -/
theorem poly_exp {κ a D ε₀ : ℝ} (hκ : 0 < κ) (ha : 0 < a) (hD : 0 ≤ D) (hε : 0 < ε₀) (A : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, D * ((m+1 : ℕ) : ℝ)^A * (2 * exp (-(a * ((m+1 : ℕ) : ℝ)^κ))) ≤ ε₀ := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((A:ℝ)/κ)
  have h1 : Filter.Tendsto (fun x : ℝ => x^n * exp (-x)) Filter.atTop (nhds 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have h2 : Filter.Tendsto (fun m : ℕ => a * ((m+1 : ℕ) : ℝ)^κ) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop ha ((tendsto_rpow_atTop hκ).comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
  have h3 : (0:ℝ) < ε₀ * a^n / (2*D+1) := by positivity
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 ((h1.comp h2).eventually (gt_mem_nhds h3))
  refine ⟨m₀, fun m hm => ?_⟩
  have h4 := hm₀ m hm
  simp only [comp_apply] at h4
  have hN : (1:ℝ) ≤ ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hN0 : (0:ℝ) < ((m+1 : ℕ) : ℝ) := one_pos.trans_le hN
  have h5 : ((m+1 : ℕ) : ℝ)^A ≤ (((m+1 : ℕ) : ℝ)^κ)^n := by
    rw [← rpow_natCast, ← rpow_natCast, ← rpow_mul hN0.le]
    exact rpow_le_rpow_of_exponent_le hN (by rw [mul_comm]; exact (div_le_iff₀ hκ).1 hn)
  rw [mul_pow, lt_div_iff₀ (by positivity)] at h4
  set X := (((m+1 : ℕ) : ℝ)^κ)^n
  set Y := exp (-(a * ((m+1 : ℕ) : ℝ)^κ))
  have hY : 0 < Y := exp_pos _
  have hX : 0 ≤ X := by positivity
  have h6 : D * ((m+1 : ℕ) : ℝ)^A * (2 * Y) ≤ (2*D+1) * (X * Y) := by
    have a1 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hD (by positivity : 0 ≤ 2*Y))
    have a2 : 0 ≤ X * Y := by positivity
    calc _ = D * (2*Y) * ((m+1 : ℕ) : ℝ)^A := by ring
      _ ≤ D * (2*Y) * X := a1
      _ ≤ _ := by linarith only [a2]
  refine h6.trans (le_of_mul_le_mul_left (?_ : a^n * ((2*D+1) * (X*Y)) ≤ a^n * ε₀) (by positivity))
  linarith only [h4]

section
variable {V : Type} [Fintype V] {M : ℕ} (φ : V ≃ Fin (M+1))

/-- **Polynomially many tests.** -/
theorem sample_large {κ D η ε₀ : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hη : 0 < η) (hε : 0 < ε₀) (A : ℕ) {K : ℕ} (hK0 : 0 < K) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (V : Type) [Fintype V] (M : ℕ) (φ : V ≃ Fin (M+1)) (ν : Fin 3 → ℝ) (h0 : ∀ p, 0 ≤ ν p) (h1 : ∑ p, ν p ≤ 1)
      (ι E : Type) [Fintype ι] [Fintype E] (part : ι → Fin 3) (S : ι → E → Finset V) (b : ι → E → ℝ), (Fintype.card ι : ℝ) ≤ D * ((m+1 : ℕ) : ℝ)^A →
      (∀ i e, 0 ≤ b i e) → (∀ i e, (S i e).card ≤ K) → (∀ i, ∑ e, b i e ≤ D) →
      (∀ i v, ∑ e, (if v ∈ S i e then b i e else 0) ≤ D * ((m+1 : ℕ) : ℝ)^(-κ)) →
      prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i,
        |∑ e, (if S i e ⊆ marked φ y (part i) then b i e else 0) - ∑ e, b i e * ν (part i) ^ (S i e).card| ≤ η) ≤ ε₀ := by
  have hK : (0:ℝ) < K := Nat.cast_pos.2 hK0
  obtain ⟨m₀, h⟩ := poly_exp (a:=η^2/(6*D*K*D)) (D:=D) hκ (by positivity) hD.le hε A
  refine ⟨m₀, fun m hm V _ M φ ν h0 h1 ι E _ _ part S b hι hb hS hbD hi => ?_⟩
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ) := by positivity
  have hNκ : (0:ℝ) < ((m+1 : ℕ) : ℝ)^(-κ) := by positivity
  refine (sample φ h0 h1 part S b (ρ:=D * ((m+1 : ℕ) : ℝ)^(-κ)) (D:=D) (by positivity) hD hK0 hb hS hbD hi hη.le).trans (le_trans ?_ (h m hm))
  have h2 : η^2 / (6*(D * ((m+1 : ℕ) : ℝ)^(-κ))*K*D) = η^2/(6*D*K*D) * ((m+1 : ℕ) : ℝ)^κ := by
    rw [rpow_neg hN.le]; field_simp
  rw [h2]
  exact mul_le_mul_of_nonneg_right hι (by positivity)

/-- Tests with one object. -/
theorem sample_charge {κ D η ε₀ : ℝ} (hκ : 0 < κ) (hD : 0 < D) (hη : 0 < η) (hε : 0 < ε₀) (A : ℕ) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (V : Type) [Fintype V] (M : ℕ) (φ : V ≃ Fin (M+1)) (ν : Fin 3 → ℝ) (h0 : ∀ p, 0 ≤ ν p) (h1 : ∑ p, ν p ≤ 1)
      (ι : Type) [Fintype ι] (f : ι → V → ℝ), (Fintype.card ι : ℝ) ≤ D * ((m+1 : ℕ) : ℝ)^A → (∀ i v, 0 ≤ f i v) → (∀ i, ∑ v, f i v ≤ D) →
      (∀ i v, f i v ≤ D * ((m+1 : ℕ) : ℝ)^(-κ)) →
      prob (product fun _ : Fin (M+1) => marks ν h0 h1) (fun y => ¬ ∀ i (p : Fin 3),
        |∑ v ∈ marked φ y p, f i v - ν p * ∑ v, f i v| ≤ η) ≤ ε₀ := by
  obtain ⟨m₀, h⟩ := sample_large (D:=3*D) hκ (by positivity) hη hε A (K:=1) one_pos
  refine ⟨m₀, fun m hm V _ M φ ν h0 h1 ι _ f hι hf hfD hi => ?_⟩
  have hN : (0:ℝ) < ((m+1 : ℕ) : ℝ)^(-κ) := by positivity
  have key := h m hm V M φ ν h0 h1 (ι × Fin 3) V (fun i => i.2) (fun _ v => {v}) (fun i v => f i.1 v)
    (by rw [Fintype.card_prod, Fintype.card_fin]; push_cast at hι ⊢; linarith only [hι]) (fun i v => hf _ _) (fun _ _ => (card_singleton _).le)
    (fun i => (hfD _).trans (by linarith only [hD])) (fun i v => by
      simp only [mem_singleton, sum_ite_eq, mem_univ, if_true]
      exact (hi _ _).trans (mul_le_mul_of_nonneg_right (by linarith only [hD]) hN.le))
  refine le_trans ?_ key
  simp only [Place.prob_eq]
  refine RandomTree.Colour.mono _ fun y => ?_
  split
  next h2 =>
    rw [if_pos]
    intro h3
    refine h2 fun i p => ?_
    have h4 := h3 (i, p)
    simp only [singleton_subset_iff, card_singleton, pow_one, sum_ite_mem, univ_inter] at h4
    rwa [← sum_mul, mul_comm] at h4
  next => split <;> norm_num

end

end LargeTrees.Rows
