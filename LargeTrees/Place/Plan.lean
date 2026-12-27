import LargeTrees.Place.Loads
import LargeTrees.Place.RoundWithColours

/-!
# Loads suffice

`graceful_of_plan`: a fractional choice of placements over a fixed start, with token loads at most the
token probabilities and small shortfalls (`Loads`), makes the tree graceful.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m H : ℕ} (C : Colours m H)

theorem pr_window (i : Fin 3) (k : ℕ) : ∑ x ∈ univ.filter (fun x : Fin (m+1) => m ≤ x.val + k),
    pr C.P (Colours.sel H) (i, x) =
      ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), pr C.P (Colours.sel H) (ob i d) := by
  rw [← window_sum (m:=m) (fun d => pr C.P (Colours.sel H) (ob i d)) fun d => m ≤ d + k]
  simp only [ob_fin]
  symm
  refine sum_subset (fun x hx => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.2⟩) fun x hx hx' => ?_
  refine pr_zero C i x (Classical.byContradiction fun h => hx' (mem_filter.2 ⟨mem_univ _, ?_,
    (mem_filter.1 hx).2⟩))
  omega

theorem pr_label (i : Fin 3) (hi : i ≠ 2) : ∑ x ∈ univ.filter (fun x : Fin (m+1) => m ≤ x.val + m),
    pr C.P (Colours.sel H) (i, x) = C.q*m := by
  rw [pr_window, sum_congr rfl fun d hd => ?_, sum_const, nsmul_eq_mul, mul_comm]
  · congr 2
    rw [filter_true_of_mem fun d _ => Nat.le_add_left _ _, Nat.card_Icc, Nat.add_sub_cancel]
  · obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_filter.1 hd).1
    exact C.pr_eq.1 i hi d h1 h2

theorem pr_length (k : ℕ) : ∑ x ∈ univ.filter (fun x : Fin (m+1) => m ≤ x.val + k),
    pr C.P (Colours.sel H) (2, x) = ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), C.pd d := by
  rw [pr_window]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_filter.1 hd).1
  exact C.pr_eq.2 d h1 h2

/-- The counts of a typical colouring used by `of_round`. -/
def Counted (C : Colours m H) (Y₀ R : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)) (η : ℝ)
    (G₀ : Finset (Nm m)) : Prop :=
  (∀ i : Fin 3, ∀ k : Fin (m+1), |(((univ.filter fun x : Fin (m+1) => m ≤ x.val + k.val).filter
    fun x => ((i, x) : Nm m) ∈ G₀).card : ℝ) - ∑ x ∈ univ.filter (fun x : Fin (m+1) => m ≤ x.val + k.val),
      pr C.P (Colours.sel H) (i, x)| ≤ η*m) ∧
  ∀ d : Fin (m+1), |(((fits Y₀ R f₀ d.val).filter fun x => ((1, x) : Nm m) ∈ G₀).card : ℝ) -
    ∑ x ∈ fits Y₀ R f₀ d.val, pr C.P (Colours.sel H) (1, x)| ≤ η*m

theorem counted_likely {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀,
    ∀ (H : ℕ) (C : Colours m H) (Y₀ R : Finset (Fin (m+1))) (f₀ : Fin (m+1) → Fin (m+1)),
    prob (product C.P) (fun y => ¬ Counted C Y₀ R f₀ η (drawn (Colours.sel H) y)) ≤ ε := by
  obtain ⟨m₀, h1, h⟩ := count_events (D:=1) one_pos hη hε
  refine ⟨m₀, h1, fun m hm H C Y₀ R f₀ => ?_⟩
  have g0 : 1 ≤ m := h1.trans hm
  let A : (Fin 3 × Fin (m+1)) ⊕ Fin (m+1) → Finset (Fin (m+1)) := Sum.elim
    (fun k => univ.filter fun x => m ≤ x.val + k.2.val) (fun d => fits Y₀ R f₀ d.val)
  let ob' : (Fin 3 × Fin (m+1)) ⊕ Fin (m+1) → Fin (m+1) → Nm m := Sum.elim
    (fun k x => (k.1, x)) (fun _ x => (1, x))
  have key := h m hm (Col H) C.P ((Fin 3 × Fin (m+1)) ⊕ Fin (m+1)) (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      push_cast
      have h7 : (1:ℝ) ≤ m := by exact_mod_cast g0
      have h8 : (m:ℝ)^1 ≤ m^4 := pow_le_pow_right₀ h7 (by norm_num)
      linarith only [h7, h8]) A (fun k x y => ob' k x ∈ drawn (Colours.sel H) y) (fun _ x => {x})
    (fun k x y y' hy h7 => by
      have h7 := mem_drawn.1 h7
      refine mem_drawn.2 ?_
      have h8 : (ob' k x).2 = x := by rcases k with k | k <;> rfl
      rw [h8] at h7 ⊢
      rwa [← hy x (mem_singleton_self x)]) (fun k v => by
      have h7 : ((A k).filter fun a => v ∈ ({a} : Finset (Fin (m+1)))) ⊆ {v} := fun x hx =>
        mem_singleton.2 (mem_singleton.1 (mem_filter.1 hx).2).symm
      exact_mod_cast card_le_card h7)
  simp only [prob_mem] at key
  exact (prob_sub _ fun y hy => ⟨fun i k => by convert hy (.inl (i, k)),
    fun d => by convert hy (.inr d)⟩).trans key

/-- The counts in the form needed by `of_round`. -/
theorem Counted.use {C : Colours m H} {Y₀ R : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)} {η : ℝ}
    {G₀ : Finset (Nm m)} (h : Counted C Y₀ R f₀ η G₀) (hbase : ∀ o ∈ G₀, 1 ≤ o.2.val) :
    ((univ.filter fun x : Fin (m+1) => ((0, x) : Nm m) ∈ G₀).card : ℝ) ≤ C.q*m + η*m ∧
    C.q*m - η*m ≤ ((univ.filter fun x : Fin (m+1) => ((1, x) : Nm m) ∈ G₀).card : ℝ) ∧
    (∀ k ≤ m, ∑ d ∈ (Icc 1 m).filter (fun d => m ≤ d + k), C.pd d - η*m ≤
      (((Icc 1 m).filter fun d => m ≤ d + k ∧ (ob 2 d : Nm m) ∈ G₀).card : ℝ)) ∧
    (∀ d ≤ m, C.q*(fits Y₀ R f₀ d).card - η*m ≤
      (((fits Y₀ R f₀ d).filter fun x => ((1, x) : Nm m) ∈ G₀).card : ℝ)) := by
  have hall : (univ.filter fun x : Fin (m+1) => m ≤ x.val + (Fin.last m).val) = univ :=
    filter_true_of_mem fun x _ => Nat.le_add_left _ _
  refine ⟨?_, ?_, fun k hk => ?_, fun d hd => ?_⟩
  · have h1 := (abs_le.1 (h.1 0 (Fin.last m))).2
    have h2 := pr_label C 0 (by decide)
    rw [show (univ.filter fun x : Fin (m+1) => m ≤ x.val + (Fin.last m).val) =
      univ.filter fun x : Fin (m+1) => m ≤ x.val + m from rfl, h2] at h1
    rw [show (univ.filter fun x : Fin (m+1) => m ≤ x.val + m) = univ from hall] at h1
    linarith only [h1]
  · have h1 := (abs_le.1 (h.1 1 (Fin.last m))).1
    have h2 := pr_label C 1 (by decide)
    rw [show (univ.filter fun x : Fin (m+1) => m ≤ x.val + (Fin.last m).val) =
      univ.filter fun x : Fin (m+1) => m ≤ x.val + m from rfl, h2] at h1
    rw [show (univ.filter fun x : Fin (m+1) => m ≤ x.val + m) = univ from hall] at h1
    linarith only [h1]
  · have h1 := (abs_le.1 (h.1 2 ⟨k, Nat.lt_succ_of_le hk⟩)).1
    rw [pr_length C k] at h1
    have h2 : ((univ.filter fun x : Fin (m+1) => m ≤ x.val + k).filter
        fun x => ((2, x) : Nm m) ∈ G₀).card ≤
        ((Icc 1 m).filter fun d => m ≤ d + k ∧ (ob 2 d : Nm m) ∈ G₀).card :=
      card_le_card_of_injOn (fun x => x.val) (fun x hx => by
        obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hx)
        exact mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨hbase _ h4, Nat.lt_succ_iff.1 x.isLt⟩,
          (mem_filter.1 h3).2, by rw [ob_fin]; exact h4⟩)) fun x _ x' _ h => Fin.ext h
    have h3 := (Nat.cast_le (α:=ℝ)).2 h2
    linarith only [h1, h3]
  · have h1 := (abs_le.1 (h.2 ⟨d, Nat.lt_succ_of_le hd⟩)).1
    have h2 : ∑ x ∈ fits Y₀ R f₀ d, pr C.P (Colours.sel H) (1, x) = C.q*(fits Y₀ R f₀ d).card := by
      rw [sum_congr rfl fun x hx => ?_, sum_const, nsmul_eq_mul, mul_comm]
      rw [← ob_fin]
      exact C.pr_eq.1 1 (by decide) x.val (mem_filter.1 hx).2.1 (Nat.lt_succ_iff.1 x.isLt)
    dsimp only at h1
    rw [h2] at h1
    linarith only [h1]

/-- **Loads suffice.** -/
theorem graceful_of_plan {q K : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/4) (hK : 0 ≤ K) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, 0 < τ → τ ≤ τ₀ → ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1/4 →
    ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ (H B r : ℕ) (θ : ℝ), 1 ≤ r → 0 < B → 0 < θ →
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∀ J : ℕ, ξ*m ≤ J → 4*J ≤ m →
    ∀ C : Colours m H, C.B = B → C.q = q → C.θ = θ →
    (∀ d : ℕ, 1 ≤ d → d + J ≤ m → |C.pd d - q*(1 + τ*(1 - 2*d/m))| ≤ q*(K*τ^2)) →
    ∀ (G : SimpleGraph (Fin (m+1))) (Λ Y₀ R : Finset (Fin (m+1))) (par f₀ n : Fin (m+1) → Fin (m+1))
      (E ι : Type) [Fintype E] [Fintype ι] [DecidableEq ι] (s : E → Finset (Tok m H ι)) (w : E → ℝ)
      (Z : E → Finset (Fin (m+1))) (g : E → Fin (m+1) → Fin (m+1)),
    G.IsTree → Pendant G Λ par → Plan C s w r → (∀ u v, u ≠ v → link s w u v ≤ q₀) →
    Pieces C G Λ par Y₀ f₀ s Z g → Ready G Λ Y₀ Z R n → Loads C G Λ par Y₀ f₀ R n s w Z g J r ρ₁ η γ →
    Graceful G := by
  obtain ⟨τ₀, h0, h1⟩ := colour_round hq hq1 hK
  refine ⟨min τ₀ (1/(4*(K+1))), lt_min h0 (by positivity), fun τ ht hτ => ?_⟩
  obtain ⟨ρr, hρr, h2⟩ := h1 τ ht (hτ.trans (min_le_left _ _))
  have hτK : τ*(K+1) ≤ 1/4 := by
    have h3 := (le_div_iff₀ (by positivity)).1 (hτ.trans (min_le_right _ _))
    linarith only [h3]
  obtain ⟨c, hc⟩ : ∃ c, c = cs q := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; unfold cs; positivity
  have hc1 : c ≤ 4/5 := by
    rw [hc]; unfold cs
    have h3 : (q^2/2)^4 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith only [hq, hq1])
    linarith only [h3]
  obtain ⟨ρ, hρd⟩ : ∃ ρ, ρ = min ρr (c/8) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρd]; exact lt_min hρr (by positivity)
  have hρ1 : ρ ≤ ρr := by rw [hρd]; exact min_le_left _ _
  have hρ2 : 8*ρ ≤ c := by
    have : ρ ≤ c/8 := by rw [hρd]; exact min_le_right _ _
    linarith only [this]
  obtain ⟨ρ₁, hρ₁d⟩ : ∃ ρ₁, ρ₁ = ρ/(26+48/c) := ⟨_, rfl⟩
  have hρ₁ : 0 < ρ₁ := by rw [hρ₁d]; positivity
  have hρ₁e : 26*ρ₁ + 48*ρ₁/c ≤ ρ := by
    have : ρ₁*(26+48/c) = ρ := by rw [hρ₁d]; field_simp
    rw [← this]; exact le_of_eq (by ring)
  refine ⟨ρ₁, hρ₁, fun ξ hξ hξ1 γ hγ => ?_⟩
  obtain ⟨η, hηd⟩ : ∃ η, η = min (ρ₁*ξ/8) (q*γ/8) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηd]; exact lt_min (by positivity) (by positivity)
  have hη1 : 8*η ≤ ρ₁*ξ := by
    have : η ≤ ρ₁*ξ/8 := by rw [hηd]; exact min_le_left _ _
    linarith only [this]
  have hη2 : 8*η ≤ q*γ := by
    have : η ≤ q*γ/8 := by rw [hηd]; exact min_le_right _ _
    linarith only [this]
  refine ⟨η, hη, fun H B r θ hr hB hθ => ?_⟩
  obtain ⟨q₀, hq₀, m₁, _, h3⟩ := h2 ξ hξ (hξ1.trans (by norm_num)) H B r θ η (2*r) r hr hB hθ hη
    (by positivity) (by exact_mod_cast hr)
  obtain ⟨m₂, _, h4⟩ := supply_likely hq (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨m₃, _, h5⟩ := counted_likely hη (by norm_num : (0:ℝ) < 1/8)
  obtain ⟨m₄, h6⟩ := exists_nat_ge (12/c)
  refine ⟨q₀, hq₀, max 1 (max (max m₁ m₂) (max m₃ m₄)), le_max_left _ _, ?_⟩
  intro m hm J hJ hJ4 C hCB hCq hCθ hpd G Λ Y₀ R par f₀ n E ι _ _ _ s w Z g hT hΛ hP hlink hPc hR hL
  have g0 : 1 ≤ m := (le_max_left _ _).trans hm
  have g1 : m₁ ≤ m := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hm
  have g2 : m₂ ≤ m := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hm
  have g3 : m₃ ≤ m := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm
  have g4 : m₄ ≤ m := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hm
  have hm0 : (0:ℝ) < m := by exact_mod_cast g0
  have hηJ : 8*(η*m) ≤ ρ₁*J := by
    have h7 := mul_le_mul_of_nonneg_left hJ hρ₁.le
    have h8 := mul_le_mul_of_nonneg_right hη1 hm0.le
    linarith only [h7, h8]
  have hpd2 (d : ℕ) (h7 : 1 ≤ d) (h8 : d + J ≤ m) : q/2 ≤ C.pd d := by
    have h9 := (abs_le.1 (hpd d h7 h8)).1
    have h10 := (Rows.slope ht g0 (by omega : d ≤ m)).1
    have h11 : K*τ^2 ≤ K*τ := by
      have : τ^2 ≤ τ := by nlinarith only [ht, hτK, mul_nonneg ht.le hK]
      exact mul_le_mul_of_nonneg_left this hK
    have h12 : q*(τ*(1 - 2*d/m) - K*τ^2) ≥ q*(-(1/2)) :=
      mul_le_mul_of_nonneg_left (by linarith only [h10, h11, hτK]) hq.le
    linarith only [h9, h12]
  -- the rounded choice
  let O := Fin (m+1) ⊕ Fin 3
  let c' : O → E → ℝ := Sum.elim (fun k e => (upTo G Y₀ f₀ (Z e) (g e) k.val : ℝ))
    ![fun e => ((Z e).card : ℝ), fun e => (((Z e).filter fun u => u ∈ Λ.image par).card : ℝ),
      fun e => (((fresh G Y₀ f₀ (Z e) (g e)).filter fun d => m < d + J).card : ℝ)]
  have hc' (j e) : c' j e ∈ Set.Icc (0:ℝ) r := by
    have h7 := hL.size e
    rcases j with k | i
    · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 ((card_filter_le _ _).trans h7.2)⟩
    · fin_cases i
      · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 h7.1⟩
      · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 ((card_filter_le _ _).trans h7.1)⟩
      · exact ⟨Nat.cast_nonneg _, Nat.cast_le.2 ((card_filter_le _ _).trans h7.2)⟩
  obtain ⟨y, M, hy, hM, hav, hobj, hrow, hserv, hcnt⟩ := h3 m g1 J hJ (by omega) C hCB hCq hCθ hpd E ι
    O s w c' hP hlink (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega) hc' (fun j => by
      refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hc' j e).2 (hP.wnn e)).trans ?_
      rw [← sum_mul]
      have h7 := mul_le_mul_of_nonneg_right hL.total (Nat.cast_nonneg r : (0:ℝ) ≤ r)
      linarith only [h7]) (fun y => Served m (cs q) (drawn (Colours.sel H) y) ∧
        Counted C Y₀ R f₀ η (drawn (Colours.sel H) y))
    ((prob_and _ (h4 m g2 H C J hCq hJ4 hpd2) (h5 m g3 H C Y₀ R f₀)).trans (by norm_num))
  have hbase := base_ok hy
  obtain ⟨cA, cP, cD, cR⟩ := hcnt.use hbase
  have low (j : O) := (abs_le.1 (hobj j)).1
  refine of_round hT hΛ hPc hR hL hM hav rfl hbase hρ₁ hη.le hηJ (by rw [hCq]; exact hη2) hJ4 g0 hc0 hc1
    hρ2 hρ₁e ?_ ?_ ?_ ?_ (fun k hk => ?_) cA cP cD cR (hc ▸ hserv)
    fun X hX => hrow X (edits_mono hρ1 hX)
  · have h7 := (div_le_iff₀ hc0).1 (h6.trans (by exact_mod_cast g4 : (m₄:ℝ) ≤ m))
    linarith only [h7]
  · have h7 := low (.inr 0)
    linarith only [show (∑ e, w e*(Z e).card - η*m : ℝ) ≤ ∑ e ∈ M, ((Z e).card : ℝ) from by
      have h8 : -(η*m) ≤ (∑ e ∈ M, ((Z e).card : ℝ)) - ∑ e, w e*(Z e).card := h7
      linarith only [h8]]
  · have h8 : -(η*m) ≤ (∑ e ∈ M, (((Z e).filter fun u => u ∈ Λ.image par).card : ℝ)) -
      ∑ e, w e*((Z e).filter fun u => u ∈ Λ.image par).card := low (.inr 1)
    linarith only [h8]
  · have h8 : -(η*m) ≤ (∑ e ∈ M, (((fresh G Y₀ f₀ (Z e) (g e)).filter fun d => m < d + J).card : ℝ)) -
      ∑ e, w e*((fresh G Y₀ f₀ (Z e) (g e)).filter fun d => m < d + J).card := low (.inr 2)
    linarith only [h8]
  · have h8 : -(η*m) ≤ (∑ e ∈ M, (upTo G Y₀ f₀ (Z e) (g e) k : ℝ)) -
      ∑ e, w e*upTo G Y₀ f₀ (Z e) (g e) k := low (.inl ⟨k, Nat.lt_succ_of_le hk⟩)
    linarith only [h8]

end LargeTrees.Place
