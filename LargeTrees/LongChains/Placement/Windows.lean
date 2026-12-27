import LargeTrees.LongChains.Placement.AllScales
import LargeTrees.LongChains.Rows.EarlyScales

/-!
# Classes 3/4: placement on all scales with counts in windows

**`place_scalesF`**: families of sizes `U, 2U, 4U, …` on the same trials; with high probability in every family all but `ε b` rows of each class are placed. In addition: for finitely many functionals `F i` of a row and its outcome, with values in `[0, r]`, the placed rows collect at least the expected amount up to `ε b`.
Used for the number of long lengths covered in a window near the end.
-/

namespace LargeTrees.LongChains
open Finset Real RandomTree.Colour RandomTree.Rounding
open scoped Classical

section sys
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {P : I → Law A} {n r : ℕ} {C p₀ z b : ℝ} (D : Sys P n r C p₀ z b)
namespace Sys

theorem sum_ed_real (F : D.R → D.Ω → ℝ) : ∑ e : D.Ed, D.wt e * F e.1.1 e.1.2 = ∑ ρ, mean (D.ℓ ρ) fun ω => ch (D.Use ρ ω) * F ρ ω := by
  unfold wt mean
  rw [← sum_product', univ_product_univ]
  rw [show (∑ e : D.Ed, (D.ℓ e.1.1).mass e.1.2 * F e.1.1 e.1.2) = ∑ a ∈ univ.filter (fun a : D.R × D.Ω => D.Use a.1 a.2), (D.ℓ a.1).mass a.2 * F a.1 a.2 from
    (sum_subtype _ (fun a => by simp) fun a : D.R × D.Ω => (D.ℓ a.1).mass a.2 * F a.1 a.2).symm, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : D.Use a.1 a.2
  · rw [if_pos h]; beta_reduce; rw [ch_of h, one_mul]
  · rw [if_neg h]; beta_reduce; rw [ch_not h, zero_mul, mul_zero]

/-- Expected value collected by the usable outcomes. -/
theorem target_real (hb : 0 < b) (hC : 0 ≤ C) {F : D.R → D.Ω → ℝ} (h1 : ∀ ρ ω, F ρ ω ≤ r) :
    ∑ ρ, mean (D.ℓ ρ) (F ρ) - r*(r*(2*C + r^3*C + r^5*C)) ≤ ∑ e : D.Ed, D.wt e * F e.1.1 e.1.2 := by
  rw [D.sum_ed_real F, sub_le_iff_le_add, ← sub_le_iff_le_add', ← sum_sub_distrib]
  have k (ρ : D.R) : mean (D.ℓ ρ) (F ρ) - mean (D.ℓ ρ) (fun ω => ch (D.Use ρ ω) * F ρ ω) ≤ r*((2*C + r^3*C + r^5*C)/b) := by
    have k1 := D.unuse hb hC ρ
    have k2 : mean (D.ℓ ρ) (F ρ) ≤ mean (D.ℓ ρ) (fun ω => ch (D.Use ρ ω) * F ρ ω) + r * pr (D.ℓ ρ) fun ω => ¬ D.Use ρ ω := by
      unfold pr
      rw [← mul, ← add]
      refine mono _ fun ω => ?_
      by_cases h : D.Use ρ ω
      · rw [ch_of h, ch_not (not_not.2 h), one_mul, mul_zero, add_zero]
      · rw [ch_not h, ch_of h, zero_mul, zero_add, mul_one]; exact h1 ρ ω
    have k3 := mul_le_mul_of_nonneg_left k1 (Nat.cast_nonneg r : (0:ℝ) ≤ r)
    linarith
  refine (sum_le_sum fun ρ _ => k ρ).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  refine (mul_le_mul_of_nonneg_right D.cR (by positivity)).trans_eq ?_
  field_simp; ring

/-- Placed rows with their outcomes, class counts and collected values. -/
def PlacedF (y : I → A) {n' : ℕ} (F : Fin n' → D.R → D.Ω → ℝ) (e : ℝ) : Prop :=
  ∃ (M : Finset D.R) (f : D.R → D.Ω), (∀ ρ ∈ M, Valid D.sl D.bd ρ (f ρ) ∧ ∀ q x, D.sl ρ q (f ρ) = some x → D.av x y) ∧
    (∀ ρ ∈ M, ∀ ρ' ∈ M, ρ ≠ ρ' → ∀ q q' x, D.sl ρ q (f ρ) = some x → D.sl ρ' q' (f ρ') ≠ some x) ∧ (∀ j, ((univ.filter fun ρ => D.cls ρ = j ∧ ρ ∉ M).card : ℝ) ≤ e) ∧
    ∀ i, ∑ ρ, mean (D.ℓ ρ) (F i ρ) - e ≤ ∑ ρ ∈ M, F i ρ (f ρ)

theorem placedF_of (hb : 0 < b) (hC : 0 ≤ C) {ε : ℝ} (hQ : (r+1)*(r*(2*C + r^3*C + r^5*C)) ≤ ε/2*b) {y : I → A} {M : Finset D.Ed} (m1 : Matching D.tok M) (m2 : ∀ e ∈ M, ∀ v ∈ D.tok e, D.avl v y ≠ 0)
    (m3 : ∀ i, |(∑ e ∈ M, ch (D.cls e.1.1 = i)) - ∑ e : D.Ed, D.wt e * ch (D.cls e.1.1 = i)| ≤ ε/2*b) {n' : ℕ} {F : Fin n' → D.R → D.Ω → ℝ} (h1 : ∀ i ρ ω, F i ρ ω ≤ r)
    (m4 : ∀ i, |(∑ e ∈ M, F i e.1.1 e.1.2) - ∑ e : D.Ed, D.wt e * F i e.1.1 e.1.2| ≤ ε/2*b) : D.PlacedF y F (ε*b) := by
  have hK : 0 ≤ r*(2*C + r^3*C + r^5*C) := by positivity
  have hQ' : r*(2*C + r^3*C + r^5*C) ≤ ε/2*b := le_trans (le_mul_of_one_le_left hK (by linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)])) hQ
  have m5 : ∀ e ∈ M, ∀ e' ∈ M, e.1.1 = e'.1.1 → e = e' := fun e he e' he' h => Classical.byContradiction fun h' =>
    disjoint_left.1 (m1 e he e' he' h') (D.row_tok.2 rfl) (D.row_tok.2 h.symm)
  have hΩ : ∀ ρ : D.R, Nonempty D.Ω := fun ρ => Classical.byContradiction fun h => by
    haveI := not_nonempty_iff.1 h
    have := (D.ℓ ρ).total; simp at this
  let f : D.R → D.Ω := fun ρ => if h : ∃ e ∈ M, e.1.1 = ρ then h.choose.1.2 else (hΩ ρ).some
  have hf : ∀ e ∈ M, e.1 = (e.1.1, f e.1.1) := fun e he => by
    have h3 : ∃ e' ∈ M, e'.1.1 = e.1.1 := ⟨e, he, rfl⟩
    have h4 := m5 _ h3.choose_spec.1 e he h3.choose_spec.2
    refine Prod.ext rfl ?_
    show e.1.2 = f e.1.1
    simp only [f, dif_pos h3]; rw [h4]
  refine ⟨M.image fun e => e.1.1, f, fun ρ hρ => ?_, fun ρ hρ ρ' hρ' hne q q' x hx hx' => ?_, fun i => ?_, fun i => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hρ
    have h := hf e he
    have hu := e.2.1; rw [h] at hu
    refine ⟨hu, fun q x hx => Classical.byContradiction fun h' => m2 e he (.inr x) (D.slot_tok.2 (by rw [h]; exact mem_sls.2 ⟨q, hx⟩)) ?_⟩
    show ch _ / _ = 0
    rw [ch_not h', zero_div]
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hρ; obtain ⟨e', he', rfl⟩ := mem_image.1 hρ'
    exact disjoint_left.1 (m1 e he e' he' fun h1 => hne (by rw [h1]))
      (D.slot_tok.2 (by rw [hf e he]; exact mem_sls.2 ⟨q, hx⟩)) (D.slot_tok.2 (by rw [hf e' he']; exact mem_sls.2 ⟨q', hx'⟩))
  · have h3 := (abs_le.1 (m3 i)).1
    have h4 : ∑ e ∈ M, ch (D.cls e.1.1 = i) = ((M.filter fun e => D.cls e.1.1 = i).card : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      exact sum_congr rfl fun e _ => by unfold ch; split_ifs <;> simp
    have h5 : (M.filter fun e => D.cls e.1.1 = i).card ≤ (univ.filter fun ρ => D.cls ρ = i ∧ ρ ∈ M.image fun e => e.1.1).card :=
      card_le_card_of_injOn (fun e => e.1.1) (fun e he => mem_coe.2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 (mem_coe.1 he)).2, mem_image_of_mem _ (mem_filter.1 (mem_coe.1 he)).1⟩))
        fun e he e' he' h => m5 e (mem_filter.1 (mem_coe.1 he)).1 e' (mem_filter.1 (mem_coe.1 he')).1 h
    have h6 : (univ.filter fun ρ => D.cls ρ = i ∧ ρ ∈ M.image fun e => e.1.1).card + (univ.filter fun ρ => D.cls ρ = i ∧ ρ ∉ M.image fun e => e.1.1).card = (univ.filter fun ρ => D.cls ρ = i).card := by
      rw [← filter_filter, ← filter_filter]; exact filter_card_add_filter_neg_card_eq_card _
    have h5' := (Nat.cast_le (α := ℝ)).2 h5
    have h6' := congrArg (Nat.cast (R := ℝ)) h6
    rw [Nat.cast_add] at h6'
    have h7 := D.target hb hC i
    rw [h4] at h3; linarith
  · have hs : ∑ ρ ∈ M.image (fun e : D.Ed => e.1.1), F i ρ (f ρ) = ∑ e ∈ M, F i e.1.1 e.1.2 :=
      (sum_image fun e he e' he' h => m5 e he e' he' h).trans (sum_congr rfl fun e he => by rw [show f e.1.1 = e.1.2 from (congrArg Prod.snd (hf e he)).symm])
    rw [hs]
    have h3 := (abs_le.1 (m4 i)).1
    have h7 := D.target_real hb hC (h1 i)
    have h8 : r*(r*(2*C + r^3*C + r^5*C)) ≤ (r+1)*(r*(2*C + r^3*C + r^5*C)) := mul_le_mul_of_nonneg_right (by linarith) hK
    linarith

end Sys
end sys

/-- **Placing the rows on all scales, with collected values.** -/
theorem place_scalesF (n r : ℕ) {C p₀ ε η : ℝ} (hC : 0 ≤ C) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hε : 0 < ε) (hη : 0 < η) : ∃ z : ℝ, 0 < z ∧ ∃ U₀ : ℕ, ∀ U ≥ U₀, ∀ (m : ℕ) {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (P : I → Law A) (D : ∀ j : ℕ, Sys P n r C p₀ z ((2^j*U : ℕ) : ℝ)) (F : ∀ j, Fin n → (D j).R → (D j).Ω → ℝ), (∀ j i ρ ω, 0 ≤ F j i ρ ω) → (∀ j i ρ ω, F j i ρ ω ≤ r) →
    prob (product P) (fun y => ∃ j < m, ¬ (D j).PlacedF y (F j) (ε*(2^j*U : ℕ))) ≤ η := by
  obtain ⟨q, q0, H⟩ := early (K := (r+1)*(r+1)) (ε := ε/2) (R := r+1) (p := 1/p₀) (B := r+1) (r := r+1) (n := n+n) (Nat.le_add_left 1 r) (by positivity) (half_pos hε) (by positivity) ((one_le_div hp).2 hp1) (by positivity)
  obtain ⟨U₀, H⟩ := H η hη
  have q2 := half_pos q0
  obtain ⟨U₁, h1⟩ := exists_nat_ge ((r^3*C + r*C)/(q/2))
  obtain ⟨U₂, h2⟩ := exists_nat_ge (2*((r+1)*(r*(2*C + r^3*C + r^5*C)))/ε)
  refine ⟨q/2, q2, max (max U₀ U₁) (max U₂ 1), fun U hU m I A _ _ _ P D F f0 f1 => ?_⟩
  have u0 : U₀ ≤ U := (le_max_left _ _).trans ((le_max_left _ _).trans hU)
  have u1 : (U₁:ℝ) ≤ U := Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_left _ _).trans hU))
  have u2 : (U₂:ℝ) ≤ U := Nat.cast_le.2 ((le_max_left _ _).trans ((le_max_right _ _).trans hU))
  have u3 : 1 ≤ U := (le_max_right _ _).trans ((le_max_right _ _).trans hU)
  have hbU (j : ℕ) : (U:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := Nat.cast_le.2 (Nat.le_mul_of_pos_left U (by positivity))
  have hb (j : ℕ) : (1:ℝ) ≤ ((2^j*U : ℕ) : ℝ) := (by exact_mod_cast u3 : (1:ℝ) ≤ U).trans (hbU j)
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  refine (prob_mono _ fun y hy => ?_).trans (H U u0 m P (fun j => (D j).R ⊕ (D j).X) (fun j => (D j).Ed) (fun _ => Fin n ⊕ Fin n) (fun j => (D j).tok) (fun j => (D j).wt)
    (fun j => Sum.elim (fun i e => ch ((D j).cls e.1.1 = i)) fun i e => F j i e.1.1 e.1.2)
    (fun j => (D j).tr) (fun j => (D j).avl) fun j _ => ⟨(D j).avail hp hp1, fun u v huv => ((D j).link_le (hb j) hC q2.le huv).trans ?_, fun i e => ?_, fun i => ?_, by simp⟩)
  · obtain ⟨j, hj, h⟩ := hy
    refine ⟨j, hj, fun ⟨M, m1, m2, m3⟩ => h ((D j).placedF_of (by linarith [hb j]) hC ?_ m1 m2 (fun i => m3 (.inl i)) (f1 j) fun i => m3 (.inr i))⟩
    have := (h2.trans u2).trans (hbU j)
    rw [div_le_iff₀ hε] at this; linarith
  · have h3 : (r^3*C + r*C)/((2^j*U : ℕ) : ℝ) ≤ q/2 := by
      rw [div_le_iff₀ (by linarith [hb j])]
      have := (h1.trans u1).trans (hbU j)
      rw [div_le_iff₀ q2] at this; linarith
    linarith
  · rcases i with i | i
    · exact ⟨ch_nn _, (ch_le _).trans (by linarith)⟩
    · exact ⟨f0 j i _ _, (f1 j i _ _).trans (by linarith)⟩
  · have key (G : (D j).R → (D j).Ω → ℝ) (g0 : ∀ ρ ω, 0 ≤ G ρ ω) (g1 : ∀ ρ ω, G ρ ω ≤ r+1) : ∑ e : (D j).Ed, (D j).wt e * G e.1.1 e.1.2 ≤ (r+1)*(r+1)*(2^j*U : ℕ) := by
      rw [(D j).sum_ed_real G]
      refine (sum_le_sum fun ρ _ => (mono _ (g := fun _ => (r:ℝ)+1) fun ω => (mul_le_of_le_one_left (g0 ρ ω) (ch_le _)).trans (g1 ρ ω)).trans_eq (constant ((D j).ℓ ρ) _)).trans ?_
      rw [sum_const, nsmul_eq_mul, card_univ]
      have := (D j).cR; have := hb j
      nlinarith
    rcases i with i | i
    · exact key (fun ρ _ => ch ((D j).cls ρ = i)) (fun _ _ => ch_nn _) fun _ _ => (ch_le _).trans (by linarith)
    · exact key (F j i) (f0 j i) fun ρ ω => (f1 j i ρ ω).trans (by linarith)

end LargeTrees.LongChains
