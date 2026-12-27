import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Algebra.BigOperators.Field
import LargeTrees.Rows.Complete

/-!
# Rows: correcting a nearly perfect fractional tiling

`Fractional solution` in `completion.tex`, in dual form. By separation (`box_solve`, as in Dumas's
and `Completion/Dual`) small load errors can be corrected on ordinary rows once every
potential with small values on rows is close to one that vanishes on all rows (`stable`). The only
input about switches is a bound on the spread of a potential inside each class (`spread_of`).
-/

noncomputable section

namespace LargeTrees.Rows
open Finset RandomTree.Rounding
open scoped Classical

/-- Solve a linear system inside a box, given the dual inequality. -/
theorem box_solve {I E : Type} [Fintype I] [Fintype E] (A : E → I → ℝ) (y : I → ℝ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ p : I → ℝ, ∑ i, y i * p i ≤ r * ∑ e, |∑ i, A e i * p i|) :
    ∃ x : E → ℝ, (∀ e, |x e| ≤ r) ∧ ∀ i, ∑ e, x e * A e i = y i := by
  let L : (E → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun x i => ∑ e, x e * A e i
      map_add' := fun x z => by
        funext i; simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun t x => by
        funext i; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply] }
  have hc : Convex ℝ (L '' Set.Icc (fun _ => -r) (fun _ => r)) := (convex_Icc _ _).linear_image L
  have hs : IsClosed (L '' Set.Icc (fun _ => -r) (fun _ => r)) :=
    (isCompact_Icc.image L.continuous_of_finiteDimensional).isClosed
  have hy : y ∈ L '' Set.Icc (fun _ => -r) (fun _ => r) := Classical.byContradiction fun hy => by
    obtain ⟨f, b, hf, hb⟩ := geometric_hahn_banach_closed_point hc hs hy
    let p : I → ℝ := fun i => f fun j => if i = j then 1 else 0
    have hfp (x : I → ℝ) : f x = ∑ i, x i * p i := by
      simpa only [smul_eq_mul] using LinearMap.pi_apply_eq_sum_univ f.toLinearMap x
    let g : E → ℝ := fun e => ∑ i, A e i * p i
    let x : E → ℝ := fun e => if 0 ≤ g e then r else -r
    have hx : x ∈ Set.Icc (fun _ : E => -r) (fun _ => r) := by
      constructor <;> intro e <;> simp only [x] <;> split <;> linarith
    have h1 := (hf _ ⟨x, hx, rfl⟩).trans hb
    rw [hfp, hfp] at h1
    have h2 : ∑ i, L x i * p i = r * ∑ e, |g e| := by
      show ∑ i, (∑ e, x e * A e i) * p i = _
      simp only [sum_mul]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      have h3 : ∑ i, x e * A e i * p i = x e * g e := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => mul_assoc _ _ _
      rw [h3]
      simp only [x]
      split
      next h4 => rw [abs_of_nonneg h4]
      next h4 => rw [abs_of_neg (lt_of_not_ge h4)]; ring
    rw [h2] at h1
    exact absurd (h p) (not_le.2 h1)
  obtain ⟨x, hx, he⟩ := hy
  exact ⟨x, fun e => abs_le.2 ⟨hx.1 e, hx.2 e⟩, fun i => congrFun he i⟩

variable {S : Type} [DecidableEq S] {O : Obj S}

/-- Value of a potential on a row. -/
def tot (p : S → ℝ) (e : S × S × S) : ℝ := p e.1 + p e.2.1 + p e.2.2

theorem Obj.IsRow.sum_tri {e : S × S × S} (h : O.IsRow e.1 e.2.1 e.2.2) (p : S → ℝ) :
    ∑ s ∈ tri e, p s = tot p e := by
  show (Multiset.map p (tri (e.1, e.2.1, e.2.2)).val).sum = _
  rw [h.val.1]
  simp [tot, add_assoc]

/-- Correct load errors `≤ δ` on the objects of `I` by changing rows of `R` by at most `r`. -/
theorem correct [Fintype S] {I : Finset S} {R : Finset (S × S × S)} {w : S × S × S → ℝ}
    {r δ T : ℝ} (hR : ∀ e ∈ R, O.IsRow e.1 e.2.1 e.2.2 ∧ tri e ⊆ I) (hr : 0 ≤ r)
    (hw : ∀ e ∈ R, r ≤ w e) (hδ : ∀ s ∈ I, |1 - load tri w s| ≤ δ)
    (hT : ∀ i : Fin 3, ∑ s ∈ I.filter (fun s => O.part s = i), (1 - load tri w s) = T)
    (hst : ∀ p : S → ℝ, ∃ α : Fin 3 → ℝ, α 0 + α 1 + α 2 = 0 ∧
      δ * ∑ s ∈ I, |p s - α (O.part s)| ≤ r * ∑ e ∈ R, |tot p e|) :
    ∃ w' : S × S × S → ℝ, (∀ e ∉ R, w' e = w e) ∧ (∀ e ∈ R, 0 ≤ w' e ∧ w' e ≤ w e + r) ∧
      (∀ s ∈ I, load tri w' s = 1) ∧ ∀ s ∉ I, load tri w' s = load tri w s := by
  let y : S → ℝ := fun s => 1 - load tri w s
  obtain ⟨x, hx, he⟩ := box_solve (I:=↥I) (E:=↥R) (fun e s => inc tri s.val e.val)
    (fun s => y s.val) hr (fun p => by
      let P : S → ℝ := fun s => if h : s ∈ I then p ⟨s, h⟩ else 0
      have hP (s : ↥I) : p s = P s.val := by simp [P]
      have h1 (e : ↥R) : ∑ s : ↥I, inc tri s.val e.val * p s = tot P e.val := by
        simp only [hP]
        rw [sum_coe_sort I (fun s => inc tri s e.val * P s), ← (hR _ e.2).1.sum_tri P,
          ← sum_subset (hR _ e.2).2 fun s _ hs => by simp [inc, hs]]
        exact sum_congr rfl fun s hs => by simp [inc, hs]
      simp only [h1]
      simp only [hP]
      rw [sum_coe_sort I (fun s => y s * P s), sum_coe_sort R (fun e => |tot P e|)]
      obtain ⟨α, hα, hb⟩ := hst P
      have h2 : ∑ s ∈ I, y s * α (O.part s) = 0 := by
        rw [← sum_fiberwise I O.part]
        have h3 (i : Fin 3) : ∑ s ∈ I.filter (fun s => O.part s = i), y s * α (O.part s) =
            T * α i := by
          rw [← hT i, sum_mul]
          exact sum_congr rfl fun s hs => by rw [(mem_filter.1 hs).2]
        rw [sum_congr rfl fun i _ => h3 i, ← mul_sum, Fin.sum_univ_three, hα, mul_zero]
      calc ∑ s ∈ I, y s * P s = ∑ s ∈ I, y s * (P s - α (O.part s)) := by
            simp only [mul_sub, sum_sub_distrib, h2, sub_zero]
        _ ≤ ∑ s ∈ I, δ * |P s - α (O.part s)| := sum_le_sum fun s hs => by
            refine (le_abs_self _).trans ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hδ s hs) (abs_nonneg _)
        _ ≤ _ := by rwa [← mul_sum])
  let z : S × S × S → ℝ := fun e => if h : e ∈ R then x ⟨e, h⟩ else 0
  have hload (s : S) : load tri (fun e => w e + z e) s =
      load tri w s + ∑ e : ↥R, x e * inc tri s e.val := by
    unfold load
    simp only [add_mul, sum_add_distrib]
    congr 1
    have h1 (e : ↥R) : x e * inc tri s e.val = z e.val * inc tri s e.val := by simp [z]
    rw [sum_congr rfl fun e _ => h1 e, sum_coe_sort R (fun e => z e * inc tri s e)]
    exact (sum_subset (subset_univ R) fun e _ h => by simp [z, h]).symm
  refine ⟨fun e => w e + z e, fun e h => by simp [z, h], fun e h => ?_, fun s hs => ?_,
    fun s hs => ?_⟩
  · have h1 := abs_le.1 (hx ⟨e, h⟩)
    have h2 := hw e h
    simp only [z, dif_pos h]
    constructor <;> linarith
  · rw [hload, he ⟨s, hs⟩]
    show _ + (1 - load tri w s) = 1
    ring
  · rw [hload, sum_eq_zero fun e _ => ?_, add_zero]
    have : s ∉ tri e.val := fun h => hs ((hR _ e.2).2 h)
    simp [inc, this]

/-- Sums over a map with bounded fibres. -/
theorem sum_fibre {K Z : Type} {A : Finset K} {B : Finset Z} {f : K → Z} {F : Z → ℝ} {D : ℝ}
    (hf : ∀ k ∈ A, f k ∈ B) (hF : ∀ z ∈ B, 0 ≤ F z)
    (hD : ∀ z ∈ B, ∀ A' ⊆ A, (∀ k ∈ A', f k = z) → (A'.card : ℝ) ≤ D) :
    ∑ k ∈ A, F (f k) ≤ D * ∑ z ∈ B, F z := by
  rw [← sum_fiberwise_of_maps_to hf, mul_sum]
  refine sum_le_sum fun z hz => ?_
  rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hD z hz _ (filter_subset _ _) fun k hk =>
    (mem_filter.1 hk).2) (hF z hz)

/-- Spread of a potential on `G` from `g` tests for every pair. -/
theorem spread_of {K : Type} {A : Finset K} {st : K → S × S} {G : Finset S} {p : S → ℝ}
    {cost : K → ℝ} {g X : ℝ} (hg : 0 < g)
    (hcount : ∀ s ∈ G, ∀ t ∈ G, s ≠ t → ∃ A' ⊆ A, (∀ k ∈ A', st k = (s, t)) ∧ g ≤ (A'.card : ℝ))
    (hcost : ∀ k ∈ A, |p (st k).1 - p (st k).2| ≤ cost k) (hsum : ∑ k ∈ A, cost k ≤ X) :
    ∑ s ∈ G, ∑ t ∈ G, |p s - p t| ≤ X / g := by
  rw [le_div_iff₀ hg, mul_comm, ← sum_product', mul_sum]
  refine le_trans ?_ hsum
  have h0 (k : K) (hk : k ∈ A) : 0 ≤ cost k := (abs_nonneg _).trans (hcost k hk)
  calc ∑ z ∈ G ×ˢ G, g * |p z.1 - p z.2|
      ≤ ∑ z ∈ G ×ˢ G, ∑ k ∈ A.filter (fun k => st k = z), cost k := sum_le_sum fun z hz => by
        obtain ⟨hs, ht⟩ := mem_product.1 hz
        by_cases hne : z.1 = z.2
        · rw [hne, sub_self, abs_zero, mul_zero]
          exact sum_nonneg fun k hk => h0 k (mem_filter.1 hk).1
        · obtain ⟨A', hA', hst, hgA⟩ := hcount _ hs _ ht hne
          have h2 : A' ⊆ A.filter fun k => st k = z := fun k hk =>
            mem_filter.2 ⟨hA' hk, hst k hk⟩
          refine (mul_le_mul_of_nonneg_right (hgA.trans (Nat.cast_le.2 (card_le_card h2)))
            (abs_nonneg _)).trans ?_
          rw [← nsmul_eq_mul]
          exact card_nsmul_le_sum _ _ _ fun k hk => by
            have h1 := hcost k (mem_filter.1 hk).1
            rwa [(mem_filter.1 hk).2] at h1
    _ ≤ ∑ k ∈ A, cost k := by
        rw [← sum_biUnion fun z _ z' _ hne => disjoint_left.2 fun k hk hk' =>
          hne ((mem_filter.1 hk).2.symm.trans (mem_filter.1 hk').2)]
        exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.2 fun z _ => filter_subset _ _)
          fun k hk _ => h0 k hk

/-- Enough rows of one type inside `R`, with bounded degrees. -/
structure Obj.Rich (O : Obj S) (I : Finset S) (R : Finset (S × S × S)) (c C n : ℝ)
    (θ : Bool × Bool) (Z : Finset (S × S × S)) : Prop where
  sub : Z ⊆ R
  cls : ∀ e ∈ Z, e.1 ∈ O.grp I (entry θ 0) ∧ e.2.1 ∈ O.grp I (entry θ 1) ∧
    e.2.2 ∈ O.grp I (entry θ 2)
  many : c * n^2 ≤ Z.card
  deg₀ : ∀ s, ∀ Z' ⊆ Z, (∀ e ∈ Z', e.1 = s) → (Z'.card : ℝ) ≤ C * n
  deg₁ : ∀ s, ∀ Z' ⊆ Z, (∀ e ∈ Z', e.2.1 = s) → (Z'.card : ℝ) ≤ C * n
  deg₂ : ∀ s, ∀ Z' ⊆ Z, (∀ e ∈ Z', e.2.2 = s) → (Z'.card : ℝ) ≤ C * n

omit [DecidableEq S] in
/-- **Stability.** A potential with small total value on rows and small spread in every class is
close to a potential that vanishes on all rows. -/
theorem stable {I : Finset S} {R : Finset (S × S × S)} {p : S → ℝ} {c C n V : ℝ} (hc : 0 < c)
    (hC : 0 ≤ C) (hn : 0 < n) (hV : ∑ e ∈ R, |tot p e| ≤ V) (hI : (I.card : ℝ) ≤ C * n)
    (hcls : ∀ j, c * n ≤ ((O.grp I j).card : ℝ))
    (hspr : ∀ j, ∑ s ∈ O.grp I j, ∑ t ∈ O.grp I j, |p s - p t| ≤ C * V)
    (hrich : ∀ θ, ∃ Z, O.Rich I R c C n θ Z) :
    ∃ α : Fin 3 → ℝ, α 0 + α 1 + α 2 = 0 ∧
      ∑ s ∈ I, |p s - α (O.part s)| ≤ (6*C/c + 3*C*(1 + 3*C^2/c)/c) * V / n := by
  have hV0 : 0 ≤ V := (sum_nonneg fun e _ => abs_nonneg _).trans hV
  let avg : Cls → ℝ := fun j => (∑ t ∈ O.grp I j, p t) / (O.grp I j).card
  have hcn : 0 < c * n := mul_pos hc hn
  have hS (j : Cls) : ∑ s ∈ O.grp I j, |p s - avg j| ≤ C * V / (c * n) := by
    have hN : (0:ℝ) < (O.grp I j).card := hcn.trans_le (hcls j)
    have h1 (s : S) : |p s - avg j| ≤ (∑ t ∈ O.grp I j, |p s - p t|) / (O.grp I j).card := by
      have h3 : |p s - avg j| * (O.grp I j).card = |(p s - avg j) * (O.grp I j).card| := by
        rw [abs_mul, abs_of_pos hN]
      rw [le_div_iff₀ hN, h3]
      have h2 : (p s - avg j) * (O.grp I j).card = ∑ t ∈ O.grp I j, (p s - p t) := by
        rw [sub_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
        simp only [avg]
        rw [div_mul_cancel₀ _ hN.ne']
        ring
      rw [h2]
      exact abs_sum_le_sum_abs _ _
    refine (sum_le_sum fun s _ => h1 s).trans ?_
    rw [← sum_div]
    exact div_le_div₀ (mul_nonneg hC hV0) (hspr j) hcn (hcls j)
  let M : ℝ := (1 + 3*C^2/c) * V / (c * n^2)
  have hμ (θ : Bool × Bool) :
      |avg (entry θ 0) + avg (entry θ 1) + avg (entry θ 2)| ≤ M := by
    obtain ⟨Z, hZ⟩ := hrich θ
    have hcn2 : 0 < c * n^2 := by positivity
    rw [le_div_iff₀ hcn2, mul_comm]
    refine (mul_le_mul_of_nonneg_right hZ.many (abs_nonneg _)).trans ?_
    have h1 : (Z.card : ℝ) * |avg (entry θ 0) + avg (entry θ 1) + avg (entry θ 2)| ≤
        ∑ e ∈ Z, (|tot p e| + |p e.1 - avg (entry θ 0)| + |p e.2.1 - avg (entry θ 1)| +
          |p e.2.2 - avg (entry θ 2)|) := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun e _ => ?_
      have h2 : avg (entry θ 0) + avg (entry θ 1) + avg (entry θ 2) = tot p e +
          -(p e.1 - avg (entry θ 0)) + -(p e.2.1 - avg (entry θ 1)) +
          -(p e.2.2 - avg (entry θ 2)) := by unfold tot; ring
      rw [h2]
      refine (abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add
        ((abs_add _ _).trans (add_le_add le_rfl ?_)) ?_)) ?_) <;> rw [abs_neg]
    refine h1.trans ?_
    simp only [sum_add_distrib]
    have h3 : ∑ e ∈ Z, |tot p e| ≤ V :=
      (sum_le_sum_of_subset_of_nonneg hZ.sub fun e _ _ => abs_nonneg _).trans hV
    have hf (i : Fin 3) (f : S × S × S → S) (hf : ∀ e ∈ Z, f e ∈ O.grp I (entry θ i))
        (hd : ∀ s, ∀ Z' ⊆ Z, (∀ e ∈ Z', f e = s) → (Z'.card : ℝ) ≤ C * n) :
        ∑ e ∈ Z, |p (f e) - avg (entry θ i)| ≤ C^2 / c * V := by
      refine (sum_fibre (F:=fun s => |p s - avg (entry θ i)|) hf (fun _ _ => abs_nonneg _)
        fun s _ => hd s).trans ?_
      refine (mul_le_mul_of_nonneg_left (hS _) (mul_nonneg hC hn.le)).trans (le_of_eq ?_)
      field_simp
      ring
    have h4 := hf 0 (fun e => e.1) (fun e he => (hZ.cls e he).1) hZ.deg₀
    have h5 := hf 1 (fun e => e.2.1) (fun e he => (hZ.cls e he).2.1) hZ.deg₁
    have h6 := hf 2 (fun e => e.2.2) (fun e he => (hZ.cls e he).2.2) hZ.deg₂
    have h7 : (1 + 3*C^2/c) * V = V + C^2/c*V + C^2/c*V + C^2/c*V := by ring
    rw [h7]
    exact add_le_add (add_le_add (add_le_add h3 h4) h5) h6
  let α : Fin 3 → ℝ := ![avg (0, false), avg (1, false), -(avg (0, false) + avg (1, false))]
  have e1 : |avg (0, false) + avg (1, false) + avg (2, false)| ≤ M := hμ (false, false)
  have e2 : |avg (0, true) + avg (1, true) + avg (2, false)| ≤ M := hμ (true, true)
  have e3 : |avg (0, true) + avg (1, false) + avg (2, true)| ≤ M := hμ (true, false)
  have e4 : |avg (0, false) + avg (1, true) + avg (2, true)| ≤ M := hμ (false, true)
  have hM : 0 ≤ M := (abs_nonneg _).trans e1
  have hdev (j : Cls) : |avg j - α j.1| ≤ 3 * M := by
    rw [abs_le] at e1 e2 e3 e4
    have d0 (b : Bool) : |avg (0, b) - avg (0, false)| ≤ 3 * M := by
      cases b <;> rw [abs_le] <;> constructor <;>
        linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, hM]
    have d1 (b : Bool) : |avg (1, b) - avg (1, false)| ≤ 3 * M := by
      cases b <;> rw [abs_le] <;> constructor <;>
        linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, hM]
    have d2 (b : Bool) : |avg (2, b) - -(avg (0, false) + avg (1, false))| ≤ 3 * M := by
      cases b <;> rw [abs_le] <;> constructor <;>
        linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, hM]
    obtain ⟨i, b⟩ := j
    fin_cases i
    exacts [d0 b, d1 b, d2 b]
  refine ⟨α, add_neg_cancel (avg (0, false) + avg (1, false)), ?_⟩
  rw [← sum_fiberwise I O.cls]
  have h1 (j : Cls) : ∑ s ∈ I.filter (fun s => O.cls s = j), |p s - α (O.part s)| ≤
      C * V / (c * n) + (O.grp I j).card * (3 * M) := by
    calc ∑ s ∈ I.filter (fun s => O.cls s = j), |p s - α (O.part s)|
        ≤ ∑ s ∈ O.grp I j, (|p s - avg j| + 3 * M) := sum_le_sum fun s hs => by
          have h2 : O.part s = j.1 := congrArg Prod.fst (mem_filter.1 hs).2
          rw [h2, ← sub_add_sub_cancel (p s) (avg j) (α j.1)]
          exact (abs_add _ _).trans (add_le_add le_rfl (hdev j))
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          exact add_le_add (hS j) le_rfl
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← Nat.cast_sum, card_grp, sum_const, nsmul_eq_mul]
  have h2 : ((univ : Finset Cls).card : ℝ) = 6 := by simp [Cls]
  rw [h2]
  have h3 := mul_le_mul_of_nonneg_right hI (show 0 ≤ 3 * M by positivity)
  refine (add_le_add le_rfl h3).trans (le_of_eq ?_)
  simp only [M]
  field_simp
  ring

end LargeTrees.Rows
