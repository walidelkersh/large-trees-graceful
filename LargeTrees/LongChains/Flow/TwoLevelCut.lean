import Mathlib

/-!
# Classes 3/4: two-level cut condition

`ι`: long units, `cl i`: row of the unit, `v i`: demand. `E₁`: links inside rows, `E₂`: links between rows; `s e`, `t e`: the two units of a link. A set `T` is *crossed* by a link if exactly one end lies in `T`.
-/

namespace LargeTrees.LongChains
open Finset
open scoped Classical

private noncomputable def majRows {ι κ : Type} [Fintype ι] [Fintype κ]
    (cl : ι → κ) (T : Finset ι) : Finset κ :=
  univ.filter fun c => (univ.filter fun i => cl i = c ∧ i ∉ T).card < (T.filter (cl · = c)).card

private noncomputable def minorUnits {ι κ : Type} [Fintype ι] [Fintype κ]
    (cl : ι → κ) (T : Finset ι) : Finset ι :=
  univ.filter fun i => ¬ (i ∈ T ↔ cl i ∈ majRows cl T)

private noncomputable def minorCount {ι κ : Type} [Fintype ι] [Fintype κ]
    (cl : ι → κ) (T : Finset ι) : ℤ :=
  ∑ c : κ, min ((T.filter (cl · = c)).card : ℤ) ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ)

private lemma row_demand_le {ι κ : Type} [Fintype ι] [Fintype κ] (cl : ι → κ) (w : ι → ℤ)
    {N₁ Δ : ℤ} (hw : ∀ i, |w i| ≤ N₁) (T : Finset ι) (c : κ)
    (hc : ∑ i ∈ univ.filter (cl · = c), w i ≤ Δ) :
    ∑ i ∈ T.filter (cl · = c), w i ≤
      (if c ∈ majRows cl T then Δ else 0) +
        N₁ * min ((T.filter (cl · = c)).card : ℤ)
          ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) := by
  by_cases hcm : c ∈ majRows cl T
  · have hlt : (univ.filter fun i => cl i = c ∧ i ∉ T).card < (T.filter (cl · = c)).card := by
      rw [majRows, mem_filter] at hcm
      exact hcm.2
    have hmin : min ((T.filter (cl · = c)).card : ℤ)
          ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) =
        ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) :=
      min_eq_right (Nat.cast_le.2 hlt.le)
    have hsub : T.filter (cl · = c) ⊆ univ.filter (cl · = c) := fun i hi =>
      mem_filter.2 ⟨mem_univ i, (mem_filter.1 hi).2⟩
    have hsdiff : (univ.filter (cl · = c)) \ (T.filter (cl · = c)) =
        univ.filter fun i => cl i = c ∧ i ∉ T := by
      ext i
      simp only [mem_sdiff, mem_filter, mem_univ, true_and, not_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hi => h2 hi h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun hi _ => h2 hi⟩⟩
    have hsplit : (∑ i ∈ (univ.filter (cl · = c)) \ (T.filter (cl · = c)), w i) +
        ∑ i ∈ T.filter (cl · = c), w i = ∑ i ∈ univ.filter (cl · = c), w i :=
      Finset.sum_sdiff hsub
    rw [hsdiff] at hsplit
    have hout : -(N₁ * ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ)) ≤
        ∑ i ∈ univ.filter (fun i => cl i = c ∧ i ∉ T), w i := by
      calc -(N₁ * ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ))
          = ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) * (-N₁) := by ring
        _ = ∑ _ ∈ univ.filter (fun i => cl i = c ∧ i ∉ T), (-N₁) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ univ.filter (fun i => cl i = c ∧ i ∉ T), w i :=
            Finset.sum_le_sum fun i _ => (abs_le.1 (hw i)).1
    rw [if_pos hcm, hmin]
    linarith only [hc, hsplit, hout]
  · have hle : (T.filter (cl · = c)).card ≤ (univ.filter fun i => cl i = c ∧ i ∉ T).card :=
      not_lt.1 fun hlt => hcm (by rw [majRows, mem_filter]; exact ⟨mem_univ c, hlt⟩)
    have hmin : min ((T.filter (cl · = c)).card : ℤ)
          ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) =
        ((T.filter (cl · = c)).card : ℤ) :=
      min_eq_left (Nat.cast_le.2 hle)
    have hin : ∑ i ∈ T.filter (cl · = c), w i ≤ N₁ * ((T.filter (cl · = c)).card : ℤ) := by
      calc ∑ i ∈ T.filter (cl · = c), w i
          ≤ ∑ _ ∈ T.filter (cl · = c), N₁ := Finset.sum_le_sum fun i _ => (abs_le.1 (hw i)).2
        _ = ((T.filter (cl · = c)).card : ℤ) * N₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = N₁ * ((T.filter (cl · = c)).card : ℤ) := mul_comm _ _
    rw [if_neg hcm, hmin]
    linarith only [hin]

private lemma demand_le {ι κ : Type} [Fintype ι] [Fintype κ] (cl : ι → κ) (w : ι → ℤ)
    {N₁ Δ : ℤ} (hw : ∀ i, |w i| ≤ N₁) (hc : ∀ c, ∑ i ∈ univ.filter (cl · = c), w i ≤ Δ)
    (T : Finset ι) :
    ∑ i ∈ T, w i ≤ Δ * ((majRows cl T).card : ℤ) + N₁ * minorCount cl T := by
  have hfib : ∑ i ∈ T, w i = ∑ c : κ, ∑ i ∈ T.filter (cl · = c), w i := by
    refine (Finset.sum_fiberwise T cl w).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter]
  have hrow : ∑ c : κ, ∑ i ∈ T.filter (cl · = c), w i ≤
      ∑ c : κ, ((if c ∈ majRows cl T then Δ else 0) +
        N₁ * min ((T.filter (cl · = c)).card : ℤ)
          ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ)) :=
    Finset.sum_le_sum fun c _ => row_demand_le cl w hw T c (hc c)
  unfold minorCount
  rw [hfib]
  refine hrow.trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul, mul_comm ((majRows cl T).card : ℤ) Δ, ← Finset.mul_sum]

private lemma minorUnits_card {ι κ : Type} [Fintype ι] [Fintype κ] (cl : ι → κ) (T : Finset ι) :
    ((minorUnits cl T).card : ℤ) = minorCount cl T := by
  have hfib : (minorUnits cl T).card = ∑ c : κ, ((minorUnits cl T).filter (cl · = c)).card := by
    refine (Finset.card_eq_sum_card_fiberwise (f := cl) (s := minorUnits cl T) (t := univ)
      (fun _ _ => mem_univ _)).trans ?_
    refine Finset.sum_congr rfl fun c _ => congrArg Finset.card ?_
    ext i
    simp only [mem_filter]
  rw [hfib, Nat.cast_sum]
  unfold minorCount
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hcm : c ∈ majRows cl T
  · have hlt : (univ.filter fun i => cl i = c ∧ i ∉ T).card < (T.filter (cl · = c)).card := by
      rw [majRows, mem_filter] at hcm
      exact hcm.2
    have hset : (minorUnits cl T).filter (cl · = c) = univ.filter fun i => cl i = c ∧ i ∉ T := by
      ext i
      simp only [minorUnits, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hneq, hc⟩
        refine ⟨hc, fun hi => hneq ?_⟩
        rw [hc]
        exact iff_of_true hi hcm
      · rintro ⟨hc, hni⟩
        refine ⟨fun h => hni (h.2 ?_), hc⟩
        rwa [hc]
    rw [hset, min_eq_right (Nat.cast_le.2 hlt.le)]
  · have hle : (T.filter (cl · = c)).card ≤ (univ.filter fun i => cl i = c ∧ i ∉ T).card :=
      not_lt.1 fun hlt => hcm (by rw [majRows, mem_filter]; exact ⟨mem_univ c, hlt⟩)
    have hset : (minorUnits cl T).filter (cl · = c) = T.filter (cl · = c) := by
      ext i
      simp only [minorUnits, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hneq, hc⟩
        refine ⟨?_, hc⟩
        by_contra hni
        apply hneq
        rw [hc]
        exact iff_of_false hni hcm
      · rintro ⟨hi, hc⟩
        refine ⟨fun h => hcm ?_, hc⟩
        rw [← hc]
        exact h.1 hi
    rw [hset, min_eq_left (Nat.cast_le.2 hle)]

private lemma out_cross_le {ι κ E : Type} [Fintype ι] [Fintype κ]
    (cl : ι → κ) (s t : E → ι) (E₂ : Finset E) {B o : ℤ} (T : Finset ι)
    (out : B * ((majRows cl T).card : ℤ) ≤
      ((E₂.filter fun e => ¬ (cl (s e) ∈ majRows cl T ↔ cl (t e) ∈ majRows cl T)).card : ℤ))
    (deg : ∀ i, ((E₂.filter fun e => s e = i ∨ t e = i).card : ℤ) ≤ o) :
    B * ((majRows cl T).card : ℤ) ≤
      ((E₂.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) + o * minorCount cl T := by
  obtain ⟨E₂S, hE₂S⟩ : ∃ E₂S,
      E₂S = E₂.filter fun e => ¬ (cl (s e) ∈ majRows cl T ↔ cl (t e) ∈ majRows cl T) := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = E₂.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U,
      U = (minorUnits cl T).biUnion fun i => E₂.filter fun e => s e = i ∨ t e = i := ⟨_, rfl⟩
  have hsub : E₂S ⊆ X₂ ∪ U := by
    intro e he
    rw [hE₂S, mem_filter] at he
    by_cases hst : ¬ (s e ∈ T ↔ t e ∈ T)
    · rw [hX₂]
      exact mem_union_left _ (mem_filter.2 ⟨he.1, hst⟩)
    · have hiff : s e ∈ T ↔ t e ∈ T := not_not.1 hst
      rw [hU]
      refine mem_union_right _ (mem_biUnion.2 ?_)
      by_cases hs : s e ∈ minorUnits cl T
      · exact ⟨s e, hs, mem_filter.2 ⟨he.1, Or.inl rfl⟩⟩
      · have ht : t e ∈ minorUnits cl T := by
          by_contra hnt
          have h1 : s e ∈ T ↔ cl (s e) ∈ majRows cl T :=
            Classical.byContradiction fun hn => hs (by rw [minorUnits, mem_filter]; exact ⟨mem_univ _, hn⟩)
          have h2 : t e ∈ T ↔ cl (t e) ∈ majRows cl T :=
            Classical.byContradiction fun hn => hnt (by rw [minorUnits, mem_filter]; exact ⟨mem_univ _, hn⟩)
          exact he.2 (h1.symm.trans (hiff.trans h2))
        exact ⟨t e, ht, mem_filter.2 ⟨he.1, Or.inr rfl⟩⟩
  have hsub_int : (E₂S.card : ℤ) ≤ (X₂.card : ℤ) + (U.card : ℤ) :=
    (Nat.cast_le.2 ((Finset.card_le_card hsub).trans (Finset.card_union_le X₂ U))).trans_eq
      (Nat.cast_add _ _)
  have hU_nat : U.card ≤ ∑ i ∈ minorUnits cl T, (E₂.filter fun e => s e = i ∨ t e = i).card := by
    rw [hU]
    exact Finset.card_biUnion_le
  have hU_int : (U.card : ℤ) ≤ o * minorCount cl T := by
    calc (U.card : ℤ)
        ≤ ∑ i ∈ minorUnits cl T, ((E₂.filter fun e => s e = i ∨ t e = i).card : ℤ) :=
          (Nat.cast_le.2 hU_nat).trans_eq (Nat.cast_sum _ _)
      _ ≤ ∑ _ ∈ minorUnits cl T, o := Finset.sum_le_sum fun i _ => deg i
      _ = ((minorUnits cl T).card : ℤ) * o := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = o * minorCount cl T := by rw [minorUnits_card, mul_comm]
  rw [← hE₂S] at out
  rw [← hX₂]
  linarith only [out, hsub_int, hU_int]

private lemma inn_cross_le {ι κ E : Type} [Fintype ι] [Fintype κ]
    (cl : ι → κ) (s t : E → ι) (E₁ : Finset E) {lam : ℤ} (T : Finset ι)
    (inn : ∀ c : κ, lam * min ((T.filter (cl · = c)).card : ℤ)
        ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) ≤
      ((E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ)) :
    lam * minorCount cl T ≤ ((E₁.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) := by
  obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = E₁.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T) := ⟨_, rfl⟩
  have hsum : lam * minorCount cl T ≤
      ∑ c : κ, ((E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) := by
    unfold minorCount
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => inn c
  have hsub (c : κ) :
      (E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)) ⊆
        X₁.filter fun e => cl (s e) = c := by
    intro e he
    obtain ⟨he1, hsc, _, hcross⟩ := mem_filter.1 he
    rw [hX₁]
    exact mem_filter.2 ⟨mem_filter.2 ⟨he1, hcross⟩, hsc⟩
  have hfib : X₁.card = ∑ c : κ, (X₁.filter fun e => cl (s e) = c).card := by
    refine (Finset.card_eq_sum_card_fiberwise (f := fun e => cl (s e)) (s := X₁) (t := univ)
      (fun _ _ => mem_univ _)).trans ?_
    refine Finset.sum_congr rfl fun c _ => congrArg Finset.card ?_
    ext e
    simp only [mem_filter]
  have hcard_nat :
      ∑ c : κ, (E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card ≤
        X₁.card := by
    rw [hfib]
    exact Finset.sum_le_sum fun c _ => Finset.card_le_card (hsub c)
  have hcard_int :
      ∑ c : κ, ((E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) ≤
        (X₁.card : ℤ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.2 hcard_nat
  rw [← hX₁]
  exact hsum.trans hcard_int

private lemma cut_arith {Δ cap B lam o N₁ S μ x₁ x₂ : ℤ}
    (h0 : 0 ≤ cap) (hS : 0 ≤ S) (hμ : 0 ≤ μ)
    (h1 : N₁ + cap * o ≤ cap * lam) (h2 : Δ ≤ cap * B)
    (hout : B * S ≤ x₂ + o * μ) (hinn : lam * μ ≤ x₁) :
    Δ * S + N₁ * μ ≤ cap * (x₁ + x₂) := by
  have a1 : Δ * S ≤ cap * (B * S) :=
    (mul_le_mul_of_nonneg_right h2 hS).trans_eq (mul_assoc cap B S)
  have a2 : cap * (B * S) ≤ cap * x₂ + (cap * o) * μ :=
    (mul_le_mul_of_nonneg_left hout h0).trans_eq (by ring)
  have a3 : N₁ * μ + (cap * o) * μ ≤ cap * (lam * μ) := by
    calc N₁ * μ + (cap * o) * μ = (N₁ + cap * o) * μ := (add_mul N₁ (cap * o) μ).symm
      _ ≤ (cap * lam) * μ := mul_le_mul_of_nonneg_right h1 hμ
      _ = cap * (lam * μ) := mul_assoc cap lam μ
  have a4 : cap * (lam * μ) ≤ cap * x₁ :=
    mul_le_mul_of_nonneg_left hinn h0
  calc Δ * S + N₁ * μ ≤ cap * (B * S) + N₁ * μ := add_le_add_right a1 _
    _ ≤ (cap * x₂ + (cap * o) * μ) + N₁ * μ := add_le_add_right a2 _
    _ = cap * x₂ + (N₁ * μ + (cap * o) * μ) := by ring
    _ ≤ cap * x₂ + cap * (lam * μ) := add_le_add_left a3 _
    _ ≤ cap * x₂ + cap * x₁ := add_le_add_left a4 _
    _ = cap * (x₁ + x₂) := by ring

private lemma two_level_cut_half {ι κ E : Type} [Fintype ι] [Fintype κ]
    (cl : ι → κ) (s t : E → ι) (E₁ E₂ : Finset E) (hE : Disjoint E₁ E₂)
    (w : ι → ℤ) {N₁ Δ cap B lam o : ℤ} (h0 : 0 ≤ cap)
    (hw : ∀ i, |w i| ≤ N₁) (hc : ∀ c, ∑ i ∈ univ.filter (cl · = c), w i ≤ Δ)
    (T : Finset ι)
    (inn : ∀ c : κ, lam * min ((T.filter (cl · = c)).card : ℤ)
        ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) ≤
      ((E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ))
    (out : B * ((majRows cl T).card : ℤ) ≤
      ((E₂.filter fun e => ¬ (cl (s e) ∈ majRows cl T ↔ cl (t e) ∈ majRows cl T)).card : ℤ))
    (deg : ∀ i, ((E₂.filter fun e => s e = i ∨ t e = i).card : ℤ) ≤ o)
    (h1 : N₁ + cap * o ≤ cap * lam) (h2 : Δ ≤ cap * B) :
    ∑ i ∈ T, w i ≤ cap * (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) := by
  have hdem := demand_le cl w hw hc T
  have hout := out_cross_le cl s t E₂ T out deg
  have hinn := inn_cross_le cl s t E₁ T inn
  have hμ : 0 ≤ minorCount cl T := by
    rw [← minorUnits_card]
    exact Nat.cast_nonneg _
  have harith := cut_arith h0 (Nat.cast_nonneg ((majRows cl T).card) : (0 : ℤ) ≤ _) hμ h1 h2 hout hinn
  have hdisj : Disjoint (E₁.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T))
      (E₂.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)) :=
    Finset.disjoint_filter_filter hE
  have hcard_union : (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) =
      ((E₁.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) +
      ((E₂.filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  rw [hcard_union]
  exact hdem.trans harith

/-- **Two levels of links satisfy the cut condition.** -/
theorem two_level_cut {ι κ E : Type} [Fintype ι] [Fintype κ] (cl : ι → κ) (s t : E → ι) (E₁ E₂ : Finset E) (hE : Disjoint E₁ E₂) (v v' : ι → ℤ) {N₁ Δ cap B lam o : ℤ} (h0 : 0 ≤ cap)
    (hv : ∀ i, |v i| ≤ N₁) (hv' : ∀ i, |v' i| ≤ N₁) (hc : ∀ c, ∑ i ∈ univ.filter (cl · = c), v i ≤ Δ) (hc' : ∀ c, ∑ i ∈ univ.filter (cl · = c), v' i ≤ Δ)
    (inn : ∀ (T : Finset ι) (c : κ), lam * min ((T.filter (cl · = c)).card : ℤ) ((univ.filter fun i => cl i = c ∧ i ∉ T).card : ℤ) ≤
      ((E₁.filter fun e => cl (s e) = c ∧ cl (t e) = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ))
    (out : ∀ S : Finset κ, 2*S.card ≤ Fintype.card κ → B * S.card ≤ ((E₂.filter fun e => ¬ (cl (s e) ∈ S ↔ cl (t e) ∈ S)).card : ℤ))
    (deg : ∀ i, ((E₂.filter fun e => s e = i ∨ t e = i).card : ℤ) ≤ o) (h1 : N₁ + cap*o ≤ cap*lam) (h2 : Δ ≤ cap*B) (T : Finset ι) :
    ∑ i ∈ T, v i ≤ cap * (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) ∨ ∑ i ∈ Tᶜ, v' i ≤ cap * (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) := by
  by_cases hS : 2 * (majRows cl T).card ≤ Fintype.card κ
  · exact Or.inl (two_level_cut_half cl s t E₁ E₂ hE v h0 hv hc T (inn T) (out (majRows cl T) hS) deg h1 h2)
  · have hsub : majRows cl Tᶜ ⊆ (majRows cl T)ᶜ := by
      intro c hc_mem
      rw [majRows, mem_filter] at hc_mem
      have h1_set : (univ.filter fun i => cl i = c ∧ i ∉ Tᶜ) = T.filter (cl · = c) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, not_mem_compl]
        exact and_comm
      have h2_set : Tᶜ.filter (cl · = c) = univ.filter fun i => cl i = c ∧ i ∉ T := by
        ext i
        simp only [mem_filter, mem_compl, mem_univ, true_and]
        exact and_comm
      have hlt : (T.filter (cl · = c)).card < (univ.filter fun i => cl i = c ∧ i ∉ T).card := by
        have hlt0 := hc_mem.2
        rwa [h1_set, h2_set] at hlt0
      refine mem_compl.2 fun hcT => ?_
      rw [majRows, mem_filter] at hcT
      have hlt1 := hcT.2
      omega
    have hcard_c : (majRows cl Tᶜ).card ≤ ((majRows cl T)ᶜ).card := Finset.card_le_card hsub
    have hcompl_card : (majRows cl T).card + ((majRows cl T)ᶜ).card = Fintype.card κ :=
      Finset.card_add_card_compl (majRows cl T)
    have hSc : 2 * (majRows cl Tᶜ).card ≤ Fintype.card κ := by omega
    have hcross : (E₁ ∪ E₂).filter (fun e => ¬ (s e ∈ Tᶜ ↔ t e ∈ Tᶜ)) =
        (E₁ ∪ E₂).filter (fun e => ¬ (s e ∈ T ↔ t e ∈ T)) := by
      ext e
      simp only [mem_filter, mem_compl, not_iff_not]
    have key := two_level_cut_half cl s t E₁ E₂ hE v' h0 hv' hc' Tᶜ (inn Tᶜ)
      (out (majRows cl Tᶜ) hSc) deg h1 h2
    rw [hcross] at key
    exact Or.inr key

end LargeTrees.LongChains
