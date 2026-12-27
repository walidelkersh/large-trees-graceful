import LargeTrees.Place.Copies
import LargeTrees.Place.Steered
import LargeTrees.Rows.SmallEdits

/-!
# From a nearly complete labelling to a graceful one, for medium piles

`MStage`: a labelling of all but few vertices outside the distinguished leaves `Λ`, which places every parent of `Λ`, uses all long lengths, and
leaves the drawn labels and lengths `G₀` up to few edits. `MStage.label`: the greedy step with small charges, and the completion.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune LargeTrees.Rows Function
open scoped Classical

variable {m J : ℕ} {G : SimpleGraph (Fin (m+1))} {Λ Y : Finset (Fin (m+1))} {par f g : Fin (m+1) → Fin (m+1)} {G₀ : Finset (Nm m)}
  {C : Type} [Fintype C] {u : C → Fin (m+1)} {ι : {v // v ∈ Λ} → C} {Uc : C → Prop} {ρ ν ρ₁ c : ℝ}

/-- The state before the greedy step. -/
structure MStage (G : SimpleGraph (Fin (m+1))) (Λ : Finset (Fin (m+1))) (par : Fin (m+1) → Fin (m+1)) (J : ℕ) (G₀ : Finset (Nm m))
    (Y : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) (u : C → Fin (m+1)) (ι : {v // v ∈ Λ} → C) (Uc : C → Prop) (ρ ν ρ₁ : ℝ) : Prop where
  hung : Hung G Λ par
  valid : Valid G Y f
  sub : Y ⊆ Λᶜ
  parY : ∀ v ∈ Λ, par v ∈ Y
  zero : ∃ v ∈ Y, (f v).val = 0
  nz : ∀ v ∈ Λ, (f (par v)).val ≠ 0
  kept : Kept ι Uc
  pos : ∀ v, u (ι v) = f (par v)
  rej : ((univ.filter Uc).card : ℝ) ≤ ν * m
  ord : Orderable G Y Λᶜ 3
  free : ((Λᶜ \ Y).card : ℝ) ≤ ρ₁ * m
  long : ∀ d, 1 ≤ d → d ≤ m → m < d + J → d ∈ lengths G Y f
  disc : Disc u J ρ (rest G Yᶜ f) (Vd (rest G Yᶜ f) G₀)
  parity : (∃ v ∈ Λᶜ \ Y, Even (G.degree v)) ∨
    ((∀ v ∈ Λᶜ, Even (G.degree v) → v ∈ Y) ∧ (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (f v).val) % 2 = 0)

/-- Lists for the greedy step. -/
def Lsts (m : ℕ) (c : ℝ) (G₀ : Finset (Nm m)) : Prop := ∀ b, b < 2 → ∀ C : Finset (Fin (m+1)), C.card ≤ 3 → c*m ≤
  ((univ.filter fun x : Fin (m+1) => x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m ∧ (ob 1 x.val : Nm m) ∈ G₀ ∧
    (∀ y ∈ C, (ob 2 (distLabel x y) : Nm m) ∈ G₀) ∧ Set.InjOn (distLabel x) ↑C).card : ℝ)

theorem dl_pos {x y : Fin (m+1)} {C : Finset (Fin (m+1))} (hx : x ∉ C) (hy : y ∈ C) : 1 ≤ distLabel x y := by
  have h1 : x.val ≠ y.val := fun h => hx (Fin.ext h ▸ hy)
  unfold distLabel; omega

/-- The edits of the current labelling, by kind. -/
theorem vd_lb {y : Fin (m+1)} (h : (ob 1 y.val : Nm m) ∈ G₀) (hy : y ∈ Y.image f) : ((1 : Fin 3), y) ∈ Vd (rest G Yᶜ f) G₀ := by
  rw [ob_fin] at h
  refine mem_Vd1.2 fun h1 => ?_
  have h2 := rest_lb.1 (h1.2 h)
  rw [compl_compl] at h2
  exact h2 hy

theorem vd_ln {d : ℕ} (hd : d ≤ m) (h : (ob 2 d : Nm m) ∈ G₀) (hd' : d ∈ lengths G Y f) : (ob 2 d : Nm m) ∈ Vd (rest G Yᶜ f) G₀ := by
  have h3 : (ob 2 d : Nm m) = (2, (⟨d, Nat.lt_succ_of_le hd⟩ : Fin (m+1))) := ob_fin 2 ⟨d, Nat.lt_succ_of_le hd⟩
  rw [h3] at h ⊢
  refine mem_Vd2.2 fun h1 => ?_
  have h2 := (rest_ln.1 (h1.2 h)).2
  rw [compl_compl] at h2
  exact h2 hd'

theorem MStage.enough (h : MStage G Λ par J G₀ Y f u ι Uc ρ ν ρ₁) (hs : Lsts m c G₀) (hsm : 7*ρ + 19*ρ₁ + 3/m ≤ c/2) (hm : 1 ≤ m) (hJ : J ≤ m)
    (b : ℕ) (hb : b < 2) (S : Finset (Fin (m+1))) (hS : S.card ≤ 3) :
    (expense G Y Λᶜ 3 : ℝ) + c/2*m ≤ (candidates ((mids G₀ Y f).filter fun x => x.val % 2 = b) (lens G G₀ Y f) S).card := by
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  let L := univ.filter fun x : Fin (m+1) => x.val % 2 = b ∧ m ≤ 4*x.val ∧ 4*x.val ≤ 3*m ∧ (ob 1 x.val : Nm m) ∈ G₀ ∧
    (∀ y ∈ S, (ob 2 (distLabel x y) : Nm m) ∈ G₀) ∧ Set.InjOn (distLabel x) ↑S
  let V := Vd (rest G Yᶜ f) G₀
  let B₁ := (univ : Finset (Fin (m+1))).filter fun x => ((1 : Fin 3), x) ∈ V
  let D₂ := (Icc 1 m).filter fun d => (ob 2 d : Nm m) ∈ V
  have h1 : L ⊆ candidates ((mids G₀ Y f).filter fun x => x.val % 2 = b) (lens G G₀ Y f) S ∪ ((B₁ ∪ S) ∪ blocked S D₂) := by
    intro x hx
    obtain ⟨_, x1, x2, x3, x4, x5, x6⟩ := mem_filter.1 hx
    rw [mem_union, mem_union, mem_union]
    by_cases k1 : x ∈ B₁
    · exact Or.inr (Or.inl (Or.inl k1))
    by_cases k0 : x ∈ S
    · exact Or.inr (Or.inl (Or.inr k0))
    by_cases k2 : x ∈ blocked S D₂
    · exact Or.inr (Or.inr k2)
    left
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, x4, x2, x3⟩, fun hh => ?_⟩, x1⟩, fun y hy => mem_sdiff.2 ⟨mem_filter.2
      ⟨mem_Icc.2 ⟨dl_pos k0 hy, dist_le x y⟩, x5 y hy⟩, fun hh => ?_⟩, x6⟩
    · exact k1 (mem_filter.2 ⟨mem_univ _, vd_lb x4 hh⟩)
    · exact k2 (mem_biUnion.2 ⟨y, hy, mem_biUnion.2 ⟨_, mem_filter.2 ⟨mem_Icc.2 ⟨dl_pos k0 hy, dist_le x y⟩, vd_ln (dist_le x y) (x5 y hy) hh⟩,
        mem_filter.2 ⟨mem_univ _, rfl⟩⟩⟩)
  have hV : (V.card : ℝ) ≤ ρ * m := by
    have h2 := h.disc.few m hJ le_rfl
    rwa [filter_true_of_mem fun v _ => ?_] at h2
    unfold dp
    have := v.2.isLt
    split <;> omega
  have b1 : B₁.card ≤ V.card := card_le_card_of_injOn (fun x => ((1 : Fin 3), x)) (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2)
    fun x _ y _ h => (Prod.ext_iff.1 h).2
  have b2 : D₂.card ≤ V.card := card_le_card_of_injOn (fun d => (ob 2 d : Nm m)) (fun x hx => mem_coe.2 (mem_filter.1 (mem_coe.1 hx)).2)
    fun x hx y hy h => ob_inj (mem_Icc.1 (mem_filter.1 (mem_coe.1 hx)).1).2 (mem_Icc.1 (mem_filter.1 (mem_coe.1 hy)).1).2 h
  have h2 : L.card ≤ (candidates ((mids G₀ Y f).filter fun x => x.val % 2 = b) (lens G G₀ Y f) S).card + (V.card + 3 + 6 * V.card) := by
    refine (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add b1 hS)) ((blocked_count _ _).trans ?_))) _))
    exact Nat.mul_le_mul (by omega) b2
  have h3 := hs b hb S hS
  have h4 := new_edges h.sub h.ord
  have h5 : expense G Y Λᶜ 3 ≤ 19*(Λᶜ \ Y).card := by unfold expense; omega
  have h8 := h.free
  have h9 : (L.card : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.2 h2
  push_cast at h9
  have h10 : ((expense G Y Λᶜ 3 : ℕ) : ℝ) ≤ 19*((Λᶜ \ Y).card : ℝ) := by exact_mod_cast h5
  have h11 := mul_le_mul_of_nonneg_right hsm (by linarith only [hm0] : (0:ℝ) ≤ m)
  have h12 : (7*ρ + 19*ρ₁ + 3/m) * m = 7*(ρ*m) + 19*(ρ₁*m) + 3 := by field_simp; ring
  rw [h12] at h11
  have h13 : c*m ≤ (L.card : ℝ) := h3
  linarith only [h13, h9, h8, h10, h11, hV]

/-- Parities of the new labels that make the total even. -/
theorem MStage.parities (h : MStage G Λ par J G₀ Y f u ι Uc ρ ν ρ₁) : ∃ π : Fin (m+1) → ℕ, (∀ v, π v < 2) ∧
    ∀ g : Fin (m+1) → Fin (m+1), Set.EqOn g f ↑Y → (∀ v ∈ Λᶜ \ Y, (g v).val % 2 = π v) →
      (∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val) % 2 = 0 := by
  have split (g : Fin (m+1) → Fin (m+1)) (hg : Set.EqOn g f ↑Y) : ∑ v ∈ Λᶜ.filter (fun v => Even (G.degree v)), (g v).val =
      ∑ v ∈ (Λᶜ \ Y).filter (fun v => Even (G.degree v)), (g v).val + ∑ v ∈ Y.filter (fun v => Even (G.degree v)), (f v).val := by
    have e0 : (Λᶜ.filter fun v => Even (G.degree v)) \ (Y.filter fun v => Even (G.degree v)) = (Λᶜ \ Y).filter fun v => Even (G.degree v) := by
      ext v; simp only [mem_sdiff, mem_filter]; tauto
    rw [← sum_sdiff (filter_subset_filter (fun v => Even (G.degree v)) h.sub), e0]
    congr 1
    exact sum_congr rfl fun v hv => by rw [hg (mem_coe.2 (mem_filter.1 hv).1)]
  rcases h.parity with ⟨v₀, hv, hv'⟩ | ⟨h1, h2⟩
  · refine ⟨fun v => if v = v₀ then (∑ v ∈ Y.filter (fun v => Even (G.degree v)), (f v).val) % 2 else 0,
      fun v => by dsimp only; split <;> omega, fun g hg hπ => ?_⟩
    have h3 : v₀ ∈ (Λᶜ \ Y).filter (fun v => Even (G.degree v)) := mem_filter.2 ⟨hv, hv'⟩
    rw [split g hg, ← add_sum_erase _ _ h3]
    have h4 : (∑ v ∈ ((Λᶜ \ Y).filter (fun v => Even (G.degree v))).erase v₀, (g v).val) % 2 = 0 := by
      have h7 : ∑ v ∈ ((Λᶜ \ Y).filter (fun v => Even (G.degree v))).erase v₀, (g v).val % 2 = 0 := sum_eq_zero fun w hw => by
        obtain ⟨h5, h6⟩ := mem_erase.1 hw
        rw [hπ w (mem_filter.1 h6).1]
        exact if_neg h5
      rw [Finset.sum_nat_mod, h7]
    have h5 : (g v₀).val % 2 = (∑ v ∈ Y.filter (fun v => Even (G.degree v)), (f v).val) % 2 := (hπ v₀ hv).trans (if_pos rfl)
    omega
  · refine ⟨fun _ => 0, fun _ => by norm_num, fun g hg _ => ?_⟩
    rw [← h2]
    congr 1
    refine sum_congr rfl fun v hv => ?_
    rw [hg (mem_coe.2 (h1 v (mem_filter.1 hv).1 (mem_filter.1 hv).2))]

/-- Summing over the lengths to a fixed label counts each length at most twice. -/
theorem sum_dist_le (z : Fin (m+1)) (F : Nm m → ℝ) (hF : ∀ v, 0 ≤ F v) : ∑ y : Fin (m+1), F (ob 2 (distLabel y z)) ≤ 2 * ∑ v, F v := by
  have e1 : ∑ y : Fin (m+1), F (ob 2 (distLabel y z)) = ∑ v, ∑ y : Fin (m+1), if (ob 2 (distLabel y z) : Nm m) = v then F v else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => by rw [sum_ite_eq, if_pos (mem_univ _)]
  rw [e1, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hF v)
  have e2 : (univ.filter fun y : Fin (m+1) => (ob 2 (distLabel y z) : Nm m) = v) ⊆ univ.filter fun y => distLabel y z = v.2.val := fun y hy =>
    mem_filter.2 ⟨mem_univ _, by rw [← (mem_filter.1 hy).2, ob_val (dist_le _ _)]⟩
  exact_mod_cast (card_le_card e2).trans (dist_two z _)

/-- Labels and lengths added by the greedy step. -/
def added (G : SimpleGraph (Fin (m+1))) (Λ Y : Finset (Fin (m+1))) (g : Fin (m+1) → Fin (m+1)) : Finset (Nm m) :=
  (Λᶜ \ Y).image (fun v => ((1 : Fin 3), g v)) ∪ (internal G Λᶜ \ internal G Y).image fun e => (ob 2 (partialLength g e) : Nm m)

theorem len_le (hg : Valid G Λᶜ g) {e} (he : e ∈ internal G Λᶜ) : partialLength g e ≤ m :=
  (mem_Icc.1 (lengths_sub hg (mem_image_of_mem _ he))).2

theorem added_card (h : Y ⊆ Λᶜ) (ho : Orderable G Y Λᶜ 3) : (added G Λ Y g).card ≤ 4*(Λᶜ \ Y).card := by
  have h1 : (internal G Λᶜ \ internal G Y).card ≤ 3*(Λᶜ \ Y).card := new_edges h ho
  have h2 : (added G Λ Y g).card ≤ (Λᶜ \ Y).card + (internal G Λᶜ \ internal G Y).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  omega

theorem added_deep (hg : Valid G Λᶜ g) (hmid : ∀ v ∈ Λᶜ \ Y, m ≤ 4*(g v).val ∧ 4*(g v).val ≤ 3*m) : ∀ v ∈ added G Λ Y g, m ≤ 4 * dp v := by
  intro v hv
  rcases mem_union.1 hv with hv | hv
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    have := hmid w hw
    rw [dp, if_neg (show ¬ (1 : Fin 3) = 2 by decide)]
    dsimp only
    omega
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    obtain ⟨he1, he2⟩ := mem_sdiff.1 he
    have he3 := len_le hg he1
    rw [dp, if_pos (show (ob 2 (partialLength g e) : Nm m).1 = 2 from rfl), ob_val he3]
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨a1, a2⟩ := mem_inter.1 he1
      obtain ⟨hi, hj⟩ := mk_mem_sym2_iff.1 a2
      have a3 : i ∉ Y ∨ j ∉ Y := by
        by_contra hh
        push_neg at hh
        exact he2 (mem_inter.2 ⟨a1, mk_mem_sym2_iff.2 hh⟩)
      show m ≤ 4 * (m - distLabel (g i) (g j))
      rcases a3 with a3 | a3
      · obtain ⟨b1, b2⟩ := hmid i (mem_sdiff.2 ⟨hi, a3⟩)
        have := mid_dist (y:=g j) b1 b2
        unfold distLabel at this ⊢
        omega
      · obtain ⟨b1, b2⟩ := hmid j (mem_sdiff.2 ⟨hj, a3⟩)
        have := mid_dist (y:=g i) b1 b2
        unfold distLabel at this ⊢
        omega

theorem sum_un {α : Type} [DecidableEq α] (s t : Finset α) (F : α → ℝ) (hF : ∀ v, 0 ≤ F v) : ∑ v ∈ s ∪ t, F v ≤ ∑ v ∈ s, F v + ∑ v ∈ t, F v := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ => hF v)

theorem added_tst (hg : Valid G Λᶜ g) (x : Fin 4 × Fin (m+1)) :
    tst u (added G Λ Y g) x ≤ charge G Y (fun y => wgt u x (1, y)) (fun d => wgt u x (ob 2 d)) Λᶜ g := by
  rw [tst_sum, added]
  refine (sum_un _ _ (fun v => wgt u x v) fun v => wgt_nonneg).trans (le_of_eq ?_)
  unfold charge
  congr 1
  · exact sum_image fun v hv w hw he => hg.inj (mem_coe.2 (mem_sdiff.1 hv).1) (mem_coe.2 (mem_sdiff.1 hw).1) (Prod.ext_iff.1 he).2
  · exact sum_image fun e he e' he' hh => hg.diff (mem_coe.2 (mem_sdiff.1 he).1) (mem_coe.2 (mem_sdiff.1 he').1)
      (ob_inj (len_le hg (mem_sdiff.1 he).1) (len_le hg (mem_sdiff.1 he').1) hh)

/-- New edits come from added objects. -/
theorem vd_added (h : Y ⊆ Λᶜ) (hg : Set.EqOn g f ↑Y) : Vd (rest G Λ g) G₀ ⊆ Vd (rest G Yᶜ f) G₀ ∪ added G Λ Y g := by
  rintro ⟨i, y⟩ hv
  have hi : i = 1 ∨ i = 2 := (show ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 by decide) i (mem_filter.1 hv).2.1
  rw [mem_union]
  rcases hi with rfl | rfl
  · by_cases h1 : y ∈ (Λᶜ \ Y).image g
    · right
      obtain ⟨w, hw, rfl⟩ := mem_image.1 h1
      exact mem_union_left _ (mem_image_of_mem (fun v => ((1 : Fin 3), g v)) hw)
    · left
      have h2 : ((1 : Fin 3), y) ∈ rest G Λ g ↔ ((1 : Fin 3), y) ∈ rest G Yᶜ f := by
        rw [rest_lb, rest_lb, compl_compl]
        refine not_congr ⟨fun h3 => ?_, fun h3 => ?_⟩
        · obtain ⟨w, hw, hw'⟩ := mem_image.1 h3
          by_cases hwY : w ∈ Y
          · exact mem_image.2 ⟨w, hwY, (hg (mem_coe.2 hwY)).symm.trans hw'⟩
          · exact absurd (mem_image.2 ⟨w, mem_sdiff.2 ⟨hw, hwY⟩, hw'⟩) h1
        · obtain ⟨w, hw, hw'⟩ := mem_image.1 h3
          exact mem_image.2 ⟨w, h hw, (hg (mem_coe.2 hw)).trans hw'⟩
      rw [mem_Vd1] at hv ⊢
      rwa [h2] at hv
  · by_cases h1 : y.val ∈ (internal G Λᶜ \ internal G Y).image (partialLength g)
    · right
      obtain ⟨e, he, he'⟩ := mem_image.1 h1
      refine mem_union_right _ (mem_image.2 ⟨e, he, ?_⟩)
      rw [he', ob_fin]
    · left
      have h2 : ((2 : Fin 3), y) ∈ rest G Λ g ↔ ((2 : Fin 3), y) ∈ rest G Yᶜ f := by
        rw [rest_ln, rest_ln, compl_compl]
        refine and_congr_right fun _ => not_congr ⟨fun h3 => ?_, fun h3 => ?_⟩
        · obtain ⟨e, he, he'⟩ := mem_image.1 h3
          by_cases heY : e ∈ internal G Y
          · exact mem_image.2 ⟨e, heY, (same_length G hg (mem_coe.2 heY)).symm.trans he'⟩
          · exact absurd (mem_image.2 ⟨e, mem_sdiff.2 ⟨he, heY⟩, he'⟩) h1
        · obtain ⟨e, he, he'⟩ := mem_image.1 h3
          exact mem_image.2 ⟨e, internal_mono G h he, (same_length G hg (mem_coe.2 he)).trans he'⟩
      rw [mem_Vd2] at hv ⊢
      rwa [h2] at hv

/-- The rest shrinks. -/
theorem rest_sub (h : Y ⊆ Λᶜ) (hg : Set.EqOn g f ↑Y) : rest G Λ g ⊆ rest G Yᶜ f := by
  rintro ⟨i, y⟩ hv
  have hi : i = 1 ∨ i = 2 := (show ∀ i : Fin 3, i ≠ 0 → i = 1 ∨ i = 2 by decide) i (by
    rintro rfl
    simp [rest] at hv)
  rcases hi with rfl | rfl
  · refine rest_lb.2 fun h1 => rest_lb.1 hv ?_
    rw [compl_compl] at h1
    obtain ⟨w, hw, hw'⟩ := mem_image.1 h1
    exact mem_image.2 ⟨w, h hw, (hg (mem_coe.2 hw)).trans hw'⟩
  · obtain ⟨h1, h2⟩ := rest_ln.1 hv
    refine rest_ln.2 ⟨h1, fun h3 => h2 ?_⟩
    rw [compl_compl] at h3
    obtain ⟨e, he, he'⟩ := mem_image.1 h3
    exact mem_image.2 ⟨e, internal_mono G h he, (same_length G hg (mem_coe.2 he)).trans he'⟩

/-- The greedy step, with the charges bounded. -/
theorem MStage.extend {O : ℝ} (h : MStage G Λ par J G₀ Y f u ι Uc ρ ν ρ₁) (hs : Lsts m c G₀)
    (hc : 0 < c) (hsm : 7*ρ + 19*ρ₁ + 3/m ≤ c/2) (hm : 1 ≤ m) (hJ : J ≤ m)
    (hO : ∀ a, ((univ.filter fun c => u c = a).card : ℝ) ≤ O) (hO0 : 0 < O) (hC : (Fintype.card C : ℝ) ≤ m)
    (hlog : 8 * O * Real.log ((4*(m+1) : ℕ) : ℝ) ≤ ρ * m) {π : Fin (m+1) → ℕ} (hπ : ∀ v, π v < 2) :
    ∃ g, Extension G Y Λᶜ f g (mids G₀ Y f) (lens G G₀ Y f) ∧ (∀ v ∈ Λᶜ \ Y, (g v).val % 2 = π v) ∧
      ∀ x : Fin 4 × Fin (m+1), charge G Y (fun y => wgt u x (1, y)) (fun d => wgt u x (ob 2 d)) Λᶜ g ≤ (ρ + 32*ρ₁/c) * m := by
  have hm0 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0:ℝ) < m := by linarith only [hm0]
  have hp : Disjoint (mids G₀ Y f) (Y.image f) := sdiff_disjoint
  have hd : Disjoint (lens G G₀ Y f) (lengths G Y f) := sdiff_disjoint
  have h1 (x : Fin 4 × Fin (m+1)) (v : Nm m) : wgt u x v ≤ 2*O := wgt_le hO x v
  have h2 (x : Fin 4 × Fin (m+1)) : ∑ y : Fin (m+1), wgt u x (1, y) ≤ 2*m := by
    have e1 := (wgt_total (u:=u) x).trans hC
    have e2 : ∑ y : Fin (m+1), wgt u x (1, y) ≤ ∑ v, wgt u x v := by
      rw [Fintype.sum_prod_type]
      exact single_le_sum (f:=fun i => ∑ y : Fin (m+1), wgt u x (i, y)) (fun i _ => sum_nonneg fun y _ => wgt_nonneg) (mem_univ _)
    linarith only [e1, e2, hm1]
  have h3 (x : Fin 4 × Fin (m+1)) (z : Fin (m+1)) : ∑ y : Fin (m+1), wgt u x (ob 2 (distLabel y z)) ≤ 2*m :=
    (sum_dist_le z (fun v => wgt u x v) fun v => wgt_nonneg).trans (by linarith only [(wgt_total (u:=u) x).trans hC])
  obtain ⟨g, hg, hgπ, hch⟩ := greedy_steer (X:=Fin 4 × Fin (m+1)) h.valid h.sub h.ord hp hd hπ (c:=c/2*m) (by positivity) (h.enough hs hsm hm hJ)
    (ω:=fun x y => wgt u x (1, y)) (ω':=fun x d => wgt u x (ob 2 d)) (fun _ _ => wgt_nonneg) (fun _ _ => wgt_nonneg) (β:=2*O) (Ω:=2*m) (by positivity)
    (fun x y => h1 _ _) (fun x d => h1 _ _) h2 h3
  refine ⟨g, hg, hgπ, fun x => (hch x).trans ?_⟩
  have e1 : (Fintype.card (Fin 4 × Fin (m+1)) : ℝ) = ((4*(m+1) : ℕ) : ℝ) := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rw [e1]
  have e2 : (((3 : ℕ) : ℝ) + 1) * (2*O) * Real.log ((4*(m+1) : ℕ) : ℝ) ≤ ρ*m := by
    have : (((3 : ℕ) : ℝ) + 1) * (2*O) = 8*O := by push_cast; ring
    rw [this]; exact hlog
  have e3 : (((3 : ℕ) : ℝ) + 1) * (2*m) / (c/2*m) = 16/c := by push_cast; field_simp; ring
  rw [e3]
  have e4 := mul_le_mul_of_nonneg_right h.free (by positivity : 0 ≤ 16/c)
  have e5 : 2 * (ρ₁*m*(16/c)) = 32*ρ₁/c*m := by ring
  refine (add_le_add e2 (mul_le_mul_of_nonneg_left e4 (by norm_num : (0:ℝ) ≤ 2))).trans (le_of_eq ?_)
  rw [e5, add_mul]

/-- **The end of the proof for medium piles.** -/
theorem MStage.label {O ρ' : ℝ} (ht : G.IsTree) (h : MStage G Λ par J G₀ Y f u ι Uc ρ ν ρ₁) (hs : Lsts m c G₀)
    (hρ : 0 ≤ ρ) (hρ₁ : 0 ≤ ρ₁) (hc : 0 < c) (hc1 : c ≤ 1) (hsm : 7*ρ + 19*ρ₁ + 3/m ≤ c/2) (hρ' : 5*ρ + 128*ρ₁/c ≤ ρ') (hm : 1 ≤ m) (hJ : J ≤ m)
    (hO : ∀ a, ((univ.filter fun c => u c = a).card : ℝ) ≤ O) (hO0 : 0 < O) (hC : (Fintype.card C : ℝ) ≤ m)
    (hlog : 8 * O * Real.log ((4*(m+1) : ℕ) : ℝ) ≤ ρ * m)
    (hrow : ∀ (C' : Type) [Fintype C'] (ι : C' → C) (Uc : C → Prop) (X : Finset (Nm m)), MEd u ι J ρ' ν G₀ X Uc →
      (ME X : Finset (Md C' m)).val ∈ (med fun c' => u (ι c')).T) : ∃ f', Valid G univ f' ∧ Set.EqOn f' f ↑Y := by
  have hm1 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨π, hπ, hπs⟩ := h.parities
  obtain ⟨g, hg, hgπ, hch⟩ := h.extend hs hc hsm hm hJ hO hO0 hC hlog hπ
  have hpar := hπs g hg.agree hgπ
  have hmid (v) (hv : v ∈ Λᶜ \ Y) : m ≤ 4*(g v).val ∧ 4*(g v).val ≤ 3*m :=
    (mem_filter.1 (mem_sdiff.1 (hg.pos v (mem_sdiff.1 hv).1 (mem_sdiff.1 hv).2)).1).2.2
  have hcst0 : 0 ≤ 32*ρ₁/c := by positivity
  have hcst1 : 4*ρ₁ ≤ 32*ρ₁/c := by
    rw [le_div_iff₀ hc]
    nlinarith only [mul_nonneg hρ₁ (sub_nonneg.2 hc1), hρ₁]
  have hV2 : ((added G Λ Y g).card : ℝ) ≤ (ρ + 32*ρ₁/c) * m := by
    have e1 : ((added G Λ Y g).card : ℝ) ≤ 4*((Λᶜ \ Y).card : ℝ) := by exact_mod_cast added_card h.sub h.ord
    have e2 := mul_le_mul_of_nonneg_right (by linarith only [hcst1, hρ] : 4*ρ₁ ≤ ρ + 32*ρ₁/c) hm1.le
    linarith only [e1, e2, h.free]
  have hD2 : Disc u J (4*(ρ + 32*ρ₁/c)) (rest G Yᶜ f) (added G Λ Y g) :=
    Disc.deep (added_deep hg.ok hmid) hV2 (fun x _ => (added_tst hg.ok x).trans (hch x)) (by positivity)
  have hD : Disc u J ρ' (rest G Λ g) (Vd (rest G Λ g) G₀) := (h.disc.union hD2).mono (rest_sub h.sub hg.agree) (vd_added h.sub hg.agree) (by
    have : 128*ρ₁/c = 4*(32*ρ₁/c) := by ring
    linarith only [hρ', this])
  have hu : (fun v => u (ι v)) = fun v : {v // v ∈ Λ} => g (par v) := funext fun v => by
    rw [h.pos v, hg.agree (mem_coe.2 (h.parY v v.2))]
  obtain ⟨z, hz, hz0⟩ := h.zero
  have hgz : (g z).val = 0 := by rw [hg.agree (mem_coe.2 hz)]; exact hz0
  have hb := rest_bal ht h.hung hg.ok hpar
  have key := hrow _ ι Uc (rest G Λ g) (MEd.of_disc hD h.kept (fun v => by rw [h.pos v]; exact Nat.one_le_iff_ne_zero.2 (h.nz v v.2))
    (fun y hy => Nat.one_le_iff_ne_zero.2 fun h0 => rest_lb.1 hy (mem_image.2 ⟨z, h.sub hz, Fin.ext (hgz.trans h0.symm)⟩))
    (fun d hd => by
      obtain ⟨h1, h2⟩ := rest_ln.1 hd
      refine ⟨h1, ?_⟩
      by_contra hh
      obtain ⟨e, he, he'⟩ := mem_image.1 (h.long d.val h1 (Nat.lt_succ_iff.1 d.isLt) (by omega))
      exact h2 (mem_image.2 ⟨e, internal_mono G h.sub he, (same_length G hg.agree (mem_coe.2 he)).trans he'⟩))
    h.rej (by rw [hu]; exact hb))
  rw [hu] at key
  obtain ⟨f', h1, h2⟩ := valid_of_copies h.hung hg.ok key
  exact ⟨f', h1, fun y hy => (h2 y (mem_compl.1 (h.sub (mem_coe.1 hy)))).trans (hg.agree hy)⟩

end LargeTrees.Place
