import LargeTrees.LongChains.Hubs.DegreeGap
import LargeTrees.LongChains.Tree.CutComponents

/-!
# Class 4: the roles of the units

Pure counting in a finite forest `ι` (the units of a tree with their parents). No graph, no labels.
`par i`: unit above `i` (`none`: on the start). `att i`: `i` hangs on the vertex `x` of the start. `Xs`: units of high degree. `res`: whole branches of `x`, kept greedy. `π`: parity. `H`: scale.

**`roles4`**: a cut, components, greedy units, sites with contacts, big hubs, a first site and enough light units for the tilt.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Roles of the units. `B`: contacts at a site; `T`: contacts in all; `M`: size of a component; `k`: number of hubs; `dz`: row neighbours of an ordinary cut unit; `Tl`: units that may be tilted. -/
structure Rls {ι : Type} [Fintype ι] (par : ι → Option ι) (att : ι → Prop) (Xs seed res : Finset ι) (π : ι → Bool) (x₁ : ι) (Δ M B T k : ℕ) (ω ω₂ c dz H : ℝ)
    (cut Na Cs Tl : Finset ι) (tp : ι → ι) (Ps Hs w₀ : ι → Prop) (Kc : Option ι → Finset ι) (κ : Bool) : Prop where
  -- the cut and its components
  seed : seed ⊆ cut
  cut_card : (cut.card : ℝ) ≤ ω₂*H
  tight : ∀ i ∉ cut, ∀ j ∈ cut, ∀ j' ∈ cut, (par i = some j ∨ par j = some i) → (par i = some j' ∨ par j' = some i) → j = j'
  att_cut : ∀ i ∉ cut, att i → ∀ j ∈ cut, par j ≠ some i
  tp_eq : ∀ i j, par i = some j → j ∉ cut → tp i = tp j
  comp : ∀ t, (univ.filter fun i => i ∉ cut ∧ i ∉ Na ∧ tp i = t).card ≤ M
  -- greedy units
  na_cut : ∀ i ∈ Na, i ∉ cut
  na_card : (Na.card : ℝ) ≤ ω*H
  na_kids : ∀ y ∈ Na, (univ.filter fun i => par i = some y ∧ i ∉ Na).card ≤ 1
  x₁_na : x₁ ∈ Na
  -- roles of cut units
  ps : ∀ y, Ps y → y ∈ Xs ∧ y ∈ cut ∧ π y = κ ∧ ¬ Hs y ∧ ¬ w₀ y
  hs : ∀ y, Hs y → y ∈ Xs ∧ y ∈ cut ∧ ¬ w₀ y
  ws : ∀ y, w₀ y → y ∈ Xs ∧ y ∈ cut ∧ π y = κ ∧ ∀ y', w₀ y' → y = y'
  first : (∀ y, ¬ w₀ y) ∧ (∃ i, att i) ∨ (∃ y, w₀ y) ∧ ∀ i, ¬ att i
  ps_nb : ∀ y, Ps y → ∀ i, (par i = some y ∨ par y = some i) → i ∈ cut ∨ i ∈ Na
  row_nb : ∀ y ∈ cut, ¬ Hs y → ¬ w₀ y → ((univ.filter fun i => (par i = some y ∨ par y = some i) ∧ i ∉ cut ∧ i ∉ Na).card : ℝ) ≤ dz*H + 1
  -- contacts
  cs : ∀ y ∈ Cs, Ps y ∨ Hs y
  ps_cs : ∀ y, Ps y → y ∈ Cs
  k_disj : ∀ s s' i, i ∈ Kc s → i ∈ Kc s' → s = s'
  k_na : ∀ s, ∀ i ∈ Kc s, i ∈ Na ∧ i ≠ x₁ ∧ ∀ y, par y = some i → y ∈ Na
  k_some : ∀ s, ∀ i ∈ Kc (some s), par i = some s
  k_none : ∀ i ∈ Kc none, att i ∨ ∃ y, w₀ y ∧ par i = some y
  k_ge : ∀ s ∈ insertNone Cs, B ≤ (Kc s).card
  k_sum : T ≤ ∑ s ∈ insertNone Cs, (Kc s).card
  k_le : ∑ s ∈ insertNone Cs, (Kc s).card ≤ 3*T + 3
  -- counts
  np : (univ.filter Ps).card*B ≤ 2*T + 2
  nh : (univ.filter Hs).card ≤ k
  -- units for the tilt
  tl : ∀ i ∈ Tl, i ∉ cut ∧ i ∉ Na ∧ (att i ∨ ∃ y ∈ Xs, par i = some y ∧ π y = κ)
  tl_top : ∀ i ∈ Tl, ∀ y, par y = some i → y ∉ Tl
  tl_kids : ∀ i ∈ Tl, (univ.filter fun y => par y = some i).card ≤ Δ
  tl_card : c/8*H ≤ Tl.card

private theorem erase_leaf_tight {ι : Type} {par : ι → Option ι} {old : Finset ι} {x : ι}
    (hl : ∀ y, par y ≠ some x)
    (ht : ∀ i ∉ old, ∀ j ∈ old, ∀ j' ∈ old, (par i = some j ∨ par j = some i) →
      (par i = some j' ∨ par j' = some i) → j = j') :
    ∀ i ∉ old.erase x, ∀ j ∈ old.erase x, ∀ j' ∈ old.erase x,
      (par i = some j ∨ par j = some i) → (par i = some j' ∨ par j' = some i) → j = j' := by
  classical
  intro i hi j hj j' hj' he he'
  by_cases h : i = x
  · subst i
    exact Option.some.inj ((he.resolve_right (hl j)).symm.trans (he'.resolve_right (hl j')))
  · exact ht i (fun hm => hi (mem_erase.2 ⟨h, hm⟩)) j (mem_of_mem_erase hj)
      j' (mem_of_mem_erase hj') he he'

private theorem card_erase_buffer {ι : Type} {old res : Finset ι} {x : ι} (tp : ι → ι)
    [Fintype ι] {M : ℕ}
    (hM : ∀ t, (univ.filter fun i => i ∉ old ∧ i ∉ res ∧ tp i = t).card ≤ M) :
    ∀ t, (univ.filter fun i => i ∉ old.erase x ∧ i ∉ res ∧ tp i = t).card ≤ M+1 := by
  classical
  intro t
  refine (card_le_card (t := insert x (univ.filter fun i => i ∉ old ∧ i ∉ res ∧ tp i = t))
    ?_).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (hM t) 1))
  intro i hi
  obtain ⟨hi, hres, ht⟩ := (mem_filter.1 hi).2
  by_cases he : i = x
  · exact he ▸ mem_insert_self _ _
  · exact mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, fun h => hi (mem_erase.2 ⟨he, h⟩), hres, ht⟩)

private theorem site_is_parent {ι : Type} {par : ι → Option ι} {att : ι → Prop}
    {tp : ι → ι} {i y : ι} (h : cSite par att tp i = some (some y)) :
    par (tp i) = some y := by
  unfold cSite at h
  split_ifs at h with ha
  · cases h
  · simpa using h

private theorem site_is_att {ι : Type} {par : ι → Option ι} {att : ι → Prop}
    {tp : ι → ι} {i : ι} (h : cSite par att tp i = some none) : att (tp i) := by
  unfold cSite at h
  split_ifs at h with ha
  · exact ha
  · cases e : par (tp i) <;> simp [e] at h

private theorem parent_is_site {ι : Type} {par : ι → Option ι} {att : ι → Prop}
    {tp : ι → ι} (ha : ∀ i, att i → par i = none) {i y : ι}
    (h : par (tp i) = some y) : cSite par att tp i = some (some y) := by
  unfold cSite
  rw [if_neg (fun h' => by rw [ha _ h'] at h; cases h), h]
  rfl

private theorem wt_children_bound {ι : Type} [Fintype ι] {par : ι → Option ι} {att : ι → Prop}
    {cut res : Finset ι} {tp : ι → ι} {M : ℕ}
    (hRes : ∀ i, i ∈ res ↔ tp i ∈ res)
    (hp : ∀ i j, par (tp i) = some j → j ∈ cut)
    (hd : Disjoint cut res)
    (he : ∀ i j, par i = some j → (i ∈ res ↔ j ∈ res))
    (hM : ∀ t, (univ.filter fun i => i ∉ cut ∧ i ∉ res ∧ tp i = t).card ≤ M)
    (y : ι) :
    cWt par att cut tp (some y) ≤ (univ.filter fun t => par t = some y).card*M := by
  classical
  unfold cWt
  refine (card_le_card (t := (univ.filter fun t => par t = some y).biUnion
    fun t => univ.filter fun i => i ∉ cut ∧ i ∉ res ∧ tp i = t) ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun t _ => hM t)
  intro i hi
  obtain ⟨hn, hs⟩ := (mem_filter.1 hi).2
  have hy := site_is_parent hs
  refine mem_biUnion.2 ⟨tp i, mem_filter.2 ⟨mem_univ _, hy⟩,
    mem_filter.2 ⟨mem_univ _, hn, ?_, rfl⟩⟩
  exact fun hi => disjoint_left.1 hd (hp i y hy) ((he _ _ hy).1 ((hRes i).1 hi))

private theorem small_contact_sum {α : Type} [DecidableEq α] (l : α → ℕ) (S : Finset α) (a : α)
    {T : ℕ} (h : T ≤ ∑ s ∈ S, l s) (hl : ∀ s, l s ≤ T) :
    ∃ R ⊆ S.erase a, T ≤ ∑ s ∈ insert a R, l s ∧ ∑ s ∈ insert a R, l s ≤ 3*T := by
  classical
  obtain ⟨P, hP, hp, hmin⟩ := pick_sites l S h
  have he (s : α) : min (l s) T = l s := min_eq_left (hl s)
  simp only [he] at hp hmin
  refine ⟨P.erase a, erase_subset_erase _ hP, hp.trans (sum_le_sum_of_subset ?_), ?_⟩
  · intro s hs
    by_cases heq : s = a
    · exact heq ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.2 ⟨heq, hs⟩)
  · have hsum : ∑ s ∈ P, l s ≤ 2*T := by
      rcases P.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
      · simp
      · have := hmin s hs
        have := hl s
        omega
    rw [sum_insert (not_mem_erase _ _)]
    have hrest := (sum_le_sum_of_subset (erase_subset a P) (f := l)).trans hsum
    have := hl a
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
/- The number of sites is capped by a second application of `pick_sites`. -/
/-- **Roles of the units.** C: units per `H`; `c`: units under `x` and `Xs` per `H`; `ω`: greedy units, `ω₂`: cut units, both per `H`; `θ₁ ≤ T/H`. `P k zt B`: what the labelling side needs for `k` hubs.

Idea (all tools are in `LongChains/Tree/CutComponents.lean` and `LongChains/Hubs/DegreeGap.lean`).
- `cut4` with `seed` and `res`, density `ω₂/(4C)`-like; its bound `M'`. Take `cut := cut'.erase x₁` (`x₁` is a leaf, so tightness and the components only gain `x₁`), `tp` from `top_ex` for the new cut; it also satisfies the two conditions for `cut'`. `M := M' + 1`.
- Weights `cWt par att cut tp : Option ι → ℕ` (`cWt_sum`). Under `y ∉ Xs` they are at most `M*ε₁*H`. `hub_order` with these weights: `Big s := δ*H < cWt s`, `Mid s := δ'*H < cWt s ∧ cWt s ≤ δ*H`; `ε₁ ≤ δs/M` makes every `Big (some y)` and `Mid (some y)` a unit of `Xs`.
- Light tops `cLight … Δ s`: a child of `x` or of a unit of `Xs` that is not in the cut is a top; at most `C*H/Δ` components have more than `Δ` units. So `s = none` and `s = some y`, `y ∈ Xs`, together have at least `c/2*H` light tops, and one parity `κ` (with `none` counted for both) has at least `c/4*H`.
- `s₀ := none` if `x` has the branches `res`, else `s₀ := some w` with `w ∈ Xs`, `π w = κ` and many light tops (few units in `Xs`, many light tops).
- `Q`: sites of parity `κ` (and `none`) with at least `B' := B + M + 1` light tops and `c/(16C)*cWt s ≤ cLight s`. `pick4` with `T + 1` contacts and `B'`. (`(K s).card = min (light tops) (T+1)`.)
- `Na := pick4's Na ∪ res ∪ {i ∉ cut | tp i = tp x₁}`; `na_deg` gives `na_kids`. `Kc none := (K s₀).erase x₁`, `Kc (some y) := (K (some y)).erase x₁` for `some y` in pick4's `P`, else `∅`. `Cs := {y | some y ∈ P}`, `Ps y := some y ∈ P ∧ ¬ Big (some y)`, `Hs y := Big (some y) ∧ some y ≠ s₀`, `w₀ y := some y = s₀`.
- `Tl`: light tops at `none` and at the units of `Xs` of parity `κ`, not in `Na`. A light top outside `res` has at most `Δ` units in its component and no child in the cut (`tight`, `att_cut`). -/
theorem roles4 {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ Δ K₁ : ℕ, 1 ≤ Δ ∧ ∀ {ω₂ : ℝ}, 0 < ω₂ → ∃ M : ℕ, 1 ≤ M ∧ ∀ {ω θ₁ q : ℝ}, 0 < ω → ω ≤ c/16 → 0 < θ₁ → 0 < q → ∀ {P : ℕ → ℝ → ℕ → Prop}, (∀ k, ∃ zt : ℝ, 0 < zt ∧ ∃ B, 1 ≤ B ∧ P k zt B) →
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∃ B₀ H₀ : ℕ, ∀ {ι : Type} [Fintype ι] {par : ι → Option ι} {rk : ι → ℕ}, (∀ i j, par i = some j → rk j < rk i) → ∀ {att : ι → Prop}, (∀ i, att i → par i = none) →
      ∀ {Xs seed res : Finset ι} (π : ι → Bool) {x₁ : ι} {H T : ℕ}, H₀ ≤ H → Xs ⊆ seed → Disjoint seed res → (∀ i j, par i = some j → (i ∈ res ↔ j ∈ res)) →
        ((B₀ ≤ (res.filter att).card) ∨ ∀ i, ¬ att i) → x₁ ∉ seed → x₁ ∉ res → (∀ y, par y ≠ some x₁) → par x₁ ≠ none →
        (Fintype.card ι : ℝ) ≤ C*H → (seed.card : ℝ) ≤ ε₁*H → (res.card : ℝ) ≤ ε₁*H → (∀ y ∉ Xs, ((univ.filter fun i => par i = some y).card : ℝ) ≤ ε₁*H) →
        c*H ≤ (univ.filter fun i => att i ∨ ∃ y ∈ Xs, par i = some y).card → θ₁*H ≤ T → (T:ℝ)*K₁ ≤ ω*H →
        ∃ (k : ℕ) (zt : ℝ) (B : ℕ), 0 < zt ∧ B ≤ B₀ ∧ P k zt B ∧ ∃ (cut Na Cs Tl : Finset ι) (tp : ι → ι) (Ps Hs w₀ : ι → Prop) (Kc : Option ι → Finset ι) (κ : Bool),
          Rls par att Xs seed res π x₁ Δ M B T k ω ω₂ c (q*zt) H cut Na Cs Tl tp Ps Hs w₀ Kc κ := by

  classical
  let ρ := c/(16*C)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨Δ, hΔ⟩ := exists_nat_ge (max (1:ℝ) (8*C/c))
  have hΔ1 : 1 ≤ Δ := by exact_mod_cast (le_max_left _ _).trans hΔ
  have hΔC : 8*C ≤ (Δ:ℝ)*c := (div_le_iff₀ hc).1 ((le_max_right _ _).trans hΔ)
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (4*(6*(Δ:ℝ)+4/ρ+4)+1)
  have hJ : 0 ≤ 6*(Δ:ℝ)+4/ρ+4 := by positivity
  have hK1 : (1:ℝ) ≤ K₁ := by linarith only [hK₁, hJ]
  refine ⟨Δ, K₁, hΔ1, fun {ω₂} hω₂ => ?_⟩
  let μ := min ω₂ (c/8)
  have hμ : 0 < μ := lt_min hω₂ (by positivity)
  have hμω : μ ≤ ω₂ := min_le_left _ _
  have hμc : μ ≤ c/8 := min_le_right _ _
  let β := μ/(4*(C+1))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβμ : β*(C+1) = μ/4 := by dsimp [β]; field_simp; ring
  obtain ⟨M', cut_exists⟩ := cut4 hβ
  let M := M'+1
  refine ⟨M, by omega, fun {ω θ₁ q} hω hωc hθ hq {P} hP => ?_⟩
  obtain ⟨δs, hδs, B₀, choose_hubs⟩ :=
    hub_order (P := fun k zt (_ : ℕ) B => 1 ≤ B ∧ P k zt B)
      (fun k => by
        obtain ⟨zt, hzt, B, hB, hP⟩ := hP k
        exact ⟨zt, hzt, 0, B, hB, hP⟩)
      C hq hθ (show 0 < ω/4 by positivity)
  let Bmax := B₀+M+1
  let ε₁ := min (μ/8) (min (ω/8) (min (δs/M) (c/(32*Bmax))))
  have hM0 : (0:ℝ) < M := Nat.cast_pos.2 (by omega)
  have hBmax0 : (0:ℝ) < Bmax := Nat.cast_pos.2 (by omega)
  have hε : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hεμ : ε₁ ≤ μ/8 := min_le_left _ _
  have hεω : ε₁ ≤ ω/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε₁*(M:ℝ) ≤ δs := (le_div_iff₀ hM0).1
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεB : ε₁*(Bmax:ℝ) ≤ c/32 := (le_div_iff₀ hBmax0).1 (by
    have he : ε₁ ≤ c/(32*(Bmax:ℝ)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    convert he using 1
    ring)
  let Bstart := Bmax+1
  obtain ⟨H₀, hH₀size⟩ := exists_nat_ge
    (1 + 6/μ + 4*(M:ℝ)/ω + 32*(Bmax:ℝ)/c + (Bmax:ℝ)/θ₁ + 16/c)
  refine ⟨ε₁, hε, Bstart, H₀, ?_⟩
  intro ι _ par rk hr att ha Xs seed res π x₁ H T hH₀ hXs hseedRes hRes hStart hxSeed hxRes hxLeaf hxPar
    hCard hSeed hResCard hSmall hSupply hTH hTω
  have hH' : (H₀:ℝ) ≤ H := by exact_mod_cast hH₀
  have hHlarge := hH₀size.trans hH'
  have ht1 : (0:ℝ) ≤ 6/μ := by positivity
  have ht2 : (0:ℝ) ≤ 4*(M:ℝ)/ω := by positivity
  have ht3 : (0:ℝ) ≤ 32*(Bmax:ℝ)/c := by positivity
  have ht4 : (0:ℝ) ≤ (Bmax:ℝ)/θ₁ := by positivity
  have ht5 : (0:ℝ) ≤ 16/c := by positivity
  have hH1 : (1:ℝ) ≤ H := by linarith only [hHlarge, ht1, ht2, ht3, ht4, ht5]
  have hH : (0:ℝ) < H := by linarith only [hH1]
  have hHμ : 6 ≤ μ*H := by
    have h := (div_le_iff₀ hμ).1 (show 6/μ ≤ (H:ℝ) by linarith only [hHlarge, ht2, ht3, ht4, ht5])
    simpa only [mul_comm] using h
  have hHω : (M:ℝ) ≤ ω/4*H := by
    have h := (div_le_iff₀ hω).1 (show 4*(M:ℝ)/ω ≤ (H:ℝ) by linarith only [hHlarge, ht1, ht3, ht4, ht5])
    linarith only [h]
  have hHB : (Bmax:ℝ) ≤ c/32*H := by
    have h := (div_le_iff₀ hc).1 (show 32*(Bmax:ℝ)/c ≤ (H:ℝ) by linarith only [hHlarge, ht1, ht2, ht4, ht5])
    linarith only [h]
  have hTB : Bmax ≤ T := by
    have h := (div_le_iff₀ hθ).1 (show (Bmax:ℝ)/θ₁ ≤ (H:ℝ) by linarith only [hHlarge, ht1, ht2, ht3, ht5])
    have h' : (Bmax:ℝ) ≤ (T:ℝ) := h.trans (by simpa only [mul_comm] using hTH)
    exact Nat.cast_le.1 h'
  have hHC : 1 ≤ c/16*H := by
    have h := (div_le_iff₀ hc).1 (show 16/c ≤ (H:ℝ) by linarith only [hHlarge, ht1, ht2, ht3, ht4])
    linarith only [h]
  have hTpos : 1 ≤ T := by
    exact Nat.one_le_iff_ne_zero.2 (fun h => by rw [h, Nat.cast_zero] at hTH; exact (not_lt_of_ge hTH) (mul_pos hθ hH))
  have hTc : (T:ℝ) ≤ c/16*H := by
    have h1 := mul_le_mul_of_nonneg_left hK1 (Nat.cast_nonneg (α := ℝ) T)
    have h2 := mul_le_mul_of_nonneg_right hωc hH.le
    linarith only [hTω, h1, h2]
  obtain ⟨old, hSeedOld, hOldRes, hOldCard, hTightOld, hAttOld, hCompOld⟩ :=
    cut_exists par rk hr att ha seed res hRes hseedRes
  let cut := old.erase x₁
  have hSub : cut ⊆ old := erase_subset _ _
  have hSeedCut : seed ⊆ cut := fun i hi => mem_erase.2 ⟨fun h => hxSeed (h ▸ hi), hSeedOld hi⟩
  have hXsCut : Xs ⊆ cut := hXs.trans hSeedCut
  have hCutRes : Disjoint cut res := hOldRes.mono_left hSub
  have hxCut : x₁ ∉ cut := not_mem_erase _ _
  have hTight := erase_leaf_tight (old := old) hxLeaf hTightOld
  have hAttCut : ∀ i ∉ cut, att i → ∀ j ∈ cut, par j ≠ some i := by
    intro i hi hait j hj
    have hne : i ≠ x₁ := fun he => hxPar (he ▸ ha i hait)
    exact hAttOld i (fun h => hi (mem_erase.2 ⟨hne, h⟩)) hait j (hSub hj)
  have hCutCard : (cut.card : ℝ) ≤ μ*H := by
    have h1 : (cut.card : ℝ) ≤ old.card := by exact_mod_cast card_le_card hSub
    have h2 := mul_le_mul_of_nonneg_right hεμ hH.le
    have h3 : β*(Fintype.card ι+1) ≤ β*((C+1)*H) := by
      apply mul_le_mul_of_nonneg_left _ hβ.le
      nlinarith only [hCard, hH1]
    rw [← mul_assoc, hβμ] at h3
    linarith only [h1, hOldCard, h2, h3, hSeed, hHμ]
  obtain ⟨tp, hTop, hTp⟩ := top_ex par rk hr cut
  have hTpPar := tp_par hr hTop hTp
  have hTpNot {i : ι} (hi : i ∉ cut) : tp i ∉ cut := tp_not hr hTop hTp hi
  have hResTp : ∀ i, i ∈ res ↔ tp i ∈ res :=
    tp_ind hr hTop hTp (P := fun i t => i ∈ res ↔ t ∈ res) (fun _ _ => Iff.rfl)
      (fun i j _ h _ ih => (hRes i j h).trans ih)
  have hComp : ∀ t, (univ.filter fun i => i ∉ cut ∧ i ∉ res ∧ tp i = t).card ≤ M := by
    apply card_erase_buffer tp
    exact hCompOld tp (fun i hi => hTop i (fun j hj => mem_erase.2
      ⟨fun he => hxLeaf i (he ▸ hj), hi j hj⟩)) (fun i j hij hj => hTp i j hij (fun h => hj (hSub h)))
  let wt := cWt par att cut tp
  let L := cLight par att cut res tp Δ
  let l (s : Option ι) := (L s).card
  have hWeight : ∑ s, (wt s : ℝ) ≤ C*H := by
    exact le_trans (by exact_mod_cast (cWt_sum (par := par) (att := att) (cut := cut) (tp := tp))) hCard
  obtain ⟨δ, δ', hdS, hd'δ, hdθ, hMid, zt, hzt, hdq, _, B, hB0, hB1, hPB⟩ :=
    choose_hubs (fun s => (wt s : ℝ)) hH (fun _ => Nat.cast_nonneg _) hWeight
  let Big (s : Option ι) := δ*(H:ℝ) < wt s
  let Mid (s : Option ι) := δ'*(H:ℝ) < wt s ∧ (wt s : ℝ) ≤ δ*(H:ℝ)
  letI : DecidablePred Mid := fun i => Classical.propDecidable (Mid i)
  let k := (univ.filter Big).card
  let B' := B+M+1
  have hBmax : B' ≤ Bmax := by dsimp only [B', Bmax]; omega
  have hBT : B' ≤ T+1 := (hBmax.trans hTB).trans (Nat.le_succ _)
  have hB'1 : 1 ≤ B' := by dsimp only [B']; omega
  have hLdata {s t} (h : t ∈ L s) :
      t ∉ cut ∧ tp t = t ∧ cSite par att tp t = some s ∧
        (t ∈ res ∨ (univ.filter fun i => i ∉ cut ∧ tp i = t).card ≤ Δ) :=
    (mem_filter.1 h).2
  have hBigXs (y : ι) (hy : Big (some y)) : y ∈ Xs := by
    apply Classical.byContradiction
    intro h
    have hw := wt_children_bound (att := att) hResTp hTpPar hCutRes hRes hComp y
    have hw' : (wt (some y):ℝ) ≤ ((univ.filter fun t => par t = some y).card : ℝ)*M := by
      exact_mod_cast hw
    have h1 := mul_le_mul_of_nonneg_right (hSmall y h) hM0.le
    have h2 := mul_le_mul_of_nonneg_right hεδ hH.le
    have h2' := mul_le_mul_of_nonneg_right hdS hH.le
    have h3 := mul_le_mul_of_nonneg_right hd'δ hH.le
    change δ*(H:ℝ) < wt (some y) at hy
    nlinarith only [hy, hw', h1, h2, h2', h3]
  have hNotBig (s : Option ι) (hs : ¬ Big s) : wt s ≤ T+1 := by
    have h1 : (wt s : ℝ) ≤ δ*H := le_of_not_gt hs
    have h2 := mul_le_mul_of_nonneg_right hdθ hH.le
    exact (Nat.cast_le.1 (h1.trans (h2.trans hTH))).trans (Nat.le_succ _)
  -- Light tops and the choice of parity.

  let component (t : ι) := univ.filter fun i => i ∉ cut ∧ tp i = t
  let largeTop := (univ : Finset ι).filter fun t => t ∉ cut ∧ tp t = t ∧ Δ < (component t).card
  have hCompDisj : ∀ t ∈ largeTop, ∀ t' ∈ largeTop, t ≠ t' →
      Disjoint (component t) (component t') := fun t _ t' _ h =>
    disjoint_left.2 fun i hi hi' => h (((mem_filter.1 hi).2.2).symm.trans (mem_filter.1 hi').2.2)
  have hLargeNat : largeTop.card*Δ ≤ Fintype.card ι := by
    have h : largeTop.card • Δ ≤ ∑ t ∈ largeTop, (component t).card :=
      card_nsmul_le_sum _ _ _ fun t ht => (mem_filter.1 ht).2.2.2.le
    rw [nsmul_eq_mul, ← card_biUnion hCompDisj] at h
    exact h.trans (card_le_univ _)
  have hLarge : (largeTop.card : ℝ) ≤ c/8*H := by
    have h1 : (largeTop.card:ℝ)*Δ ≤ C*H := (by exact_mod_cast hLargeNat : _ ≤ (Fintype.card ι : ℝ)).trans hCard
    have h2 := mul_le_mul_of_nonneg_right hΔC hH.le
    have h3 : (largeTop.card:ℝ)*(Δ:ℝ) ≤ (c/8*H)*(Δ:ℝ) := by
      nlinarith only [h1, h2]
    exact le_of_mul_le_mul_right h3 (Nat.cast_pos.2 hΔ1)
  let A := insert (none : Option ι) (Xs.image some)
  have hAcard : A.card ≤ Xs.card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)
  have hAData {y : ι} (hy : some y ∈ A) : y ∈ Xs := by
    obtain ⟨z, hz, he⟩ := mem_image.1 ((mem_insert.1 hy).resolve_left (by simp))
    exact Option.some.inj he ▸ hz
  let src := (univ : Finset ι).filter fun i => att i ∨ ∃ y ∈ Xs, par i = some y
  have hCover : src ⊆ cut ∪ largeTop ∪ A.biUnion L := by
    intro i hi
    by_cases hiC : i ∈ cut
    · exact mem_union_left _ (mem_union_left _ hiC)
    by_cases hiL : i ∈ largeTop
    · exact mem_union_left _ (mem_union_right _ hiL)
    rcases (mem_filter.1 hi).2 with hait | ⟨y, hy, hpar⟩
    · have ht : tp i = i := hTop i (fun j hj => by rw [ha i hait] at hj; cases hj)
      have hsize : (component i).card ≤ Δ := le_of_not_gt fun h =>
        hiL (mem_filter.2 ⟨mem_univ _, hiC, ht, h⟩)
      have hs : cSite par att tp i = some none := by
        unfold cSite
        rw [ht, if_pos hait]
      exact mem_union_right _ (mem_biUnion.2
        ⟨none, mem_insert_self _ _, mem_filter.2 ⟨mem_univ _, hiC, ht, hs, .inr hsize⟩⟩)
    · have ht : tp i = i := hTop i fun j hj => Option.some.inj (hpar.symm.trans hj) ▸ hXsCut hy
      have hsize : (component i).card ≤ Δ := le_of_not_gt fun h =>
        hiL (mem_filter.2 ⟨mem_univ _, hiC, ht, h⟩)
      have hs : cSite par att tp i = some (some y) := parent_is_site ha (ht.symm ▸ hpar)
      exact mem_union_right _ (mem_biUnion.2
        ⟨some y, mem_insert_of_mem (mem_image_of_mem _ hy),
          mem_filter.2 ⟨mem_univ _, hiC, ht, hs, .inr hsize⟩⟩)
  have hAllLight : c/2*H ≤ ((∑ s ∈ A, l s : ℕ) : ℝ) := by
    have hN : src.card ≤ cut.card+largeTop.card+∑ s ∈ A, l s :=
      (card_le_card hCover).trans ((card_union_le _ _).trans
        (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
    have hNR : (src.card:ℝ) ≤ (cut.card:ℝ)+(largeTop.card:ℝ)+((∑ s ∈ A, l s : ℕ) : ℝ) := by
      exact_mod_cast hN
    have hSize : c*H ≤ (src.card:ℝ) := hSupply
    have hm := mul_le_mul_of_nonneg_right hμc hH.le
    linarith only [hNR, hSize, hLarge, hm, hCutCard, mul_nonneg hc.le hH.le]
  let parity (κ : Bool) (s : Option ι) : Prop := s.elim True (fun y => π y = κ)
  let Ap (κ : Bool) := A.filter (parity κ)
  have hParitySplit : (∑ s ∈ A, l s) ≤ (∑ s ∈ Ap true, l s)+(∑ s ∈ Ap false, l s) := by
    rw [← sum_filter_add_sum_filter_not A (parity true) l]
    apply Nat.add_le_add_left
    apply sum_le_sum_of_subset
    intro s hs
    obtain ⟨hsa, hsp⟩ := mem_filter.1 hs
    refine mem_filter.2 ⟨hsa, ?_⟩
    cases s with
    | none => exact (hsp trivial).elim
    | some y =>
      change π y = false
      cases h : π y
      · rfl
      · exact (hsp h).elim
  obtain ⟨κ, hParity⟩ : ∃ κ, c/4*H ≤ ((∑ s ∈ Ap κ, l s : ℕ) : ℝ) := by
    have b : ((∑ s ∈ A, l s : ℕ) : ℝ) ≤ ((∑ s ∈ Ap true, l s : ℕ) : ℝ) +
        ((∑ s ∈ Ap false, l s : ℕ) : ℝ) := by exact_mod_cast hParitySplit
    by_cases h : c/4*H ≤ ((∑ s ∈ Ap true, l s : ℕ) : ℝ)
    · exact ⟨true, h⟩
    · exact ⟨false, by linarith only [b, hAllLight, lt_of_not_ge h]⟩
  have hSiteData {y : ι} (hy : some y ∈ Ap κ) : y ∈ Xs ∧ π y = κ :=
    ⟨hAData (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩
  have hSumSmall {R : Finset (Option ι)} (hRA : R ⊆ Ap κ)
      (hRB : ∀ s ∈ R, l s ≤ B') : ((∑ s ∈ R, l s : ℕ) : ℝ) ≤ c/16*H := by
    have h1 : (∑ s ∈ R, l s) ≤ (Xs.card+1)*Bmax := by
      refine (sum_le_sum (g := fun _ => B') hRB).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul ((card_le_card hRA).trans ((card_filter_le _ _).trans hAcard)) hBmax
    have hXR : (Xs.card : ℝ) ≤ ε₁*H := (by exact_mod_cast card_le_card hXs : _ ≤ (seed.card:ℝ)).trans hSeed
    have h2 := mul_le_mul_of_nonneg_right hXR hBmax0.le
    have h3 := mul_le_mul_of_nonneg_right hεB hH.le
    have h4 : ((∑ s ∈ R, l s : ℕ) : ℝ) ≤ ((Xs.card:ℝ)+1)*Bmax := by exact_mod_cast h1
    nlinarith only [h4, h2, h3, hHB]
  have hAttNo (h : ∀ i, ¬ att i) : l none = 0 := by
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hi => ?_)
    exact h (tp i) (site_is_att hi.2.2.1)
  obtain ⟨s₀, hsA, hsL, hsFirst⟩ :
      ∃ s₀ ∈ Ap κ, B' ≤ l s₀ ∧
        ((s₀ = none ∧ ∃ i, att i) ∨ (s₀ ≠ none ∧ ∀ i, ¬ att i)) := by
    rcases hStart with h | h
    · have hsub : res.filter att ⊆ L none := by
        intro i hi
        obtain ⟨hr, hait⟩ := mem_filter.1 hi
        have hiC := fun h => disjoint_left.1 hCutRes h hr
        have ht := hTop i (fun j hj => by rw [ha i hait] at hj; cases hj)
        have hs : cSite par att tp i = some none := by unfold cSite; rw [ht, if_pos hait]
        exact mem_filter.2 ⟨mem_univ _, hiC, ht, hs, .inl hr⟩
      have h0 : Bstart ≤ l none := h.trans (card_le_card hsub)
      have hpos : 0 < (res.filter att).card := by dsimp only [Bstart] at h; omega
      obtain ⟨i, hi⟩ := card_pos.1 hpos
      exact ⟨none, mem_filter.2 ⟨mem_insert_self _ _, trivial⟩,
        (hBmax.trans (Nat.le_succ _)).trans h0, .inl ⟨rfl, i, (mem_filter.1 hi).2⟩⟩
    · have hfind : ∃ s ∈ Ap κ, B' ≤ l s := by
        apply Classical.byContradiction
        intro hn
        have hLow := hSumSmall (R := Ap κ) (subset_refl _) (fun s hs =>
          (lt_of_not_ge (fun he => hn ⟨s, hs, he⟩)).le)
        nlinarith only [hLow, hParity, mul_pos hc hH]
      obtain ⟨s, hs, hB⟩ := hfind
      exact ⟨s, hs, hB, .inr ⟨fun he => by rw [he, hAttNo h] at hB; omega, h⟩⟩
  let Enough := (Ap κ).filter fun s => B' ≤ l s
  let Q := Enough.filter fun s => ρ*wt s ≤ (l s:ℝ)
  have hQA : Q ⊆ Ap κ := (filter_subset _ _).trans (filter_subset _ _)
  have hQB : ∀ s ∈ Q, B' ≤ l s := fun _ hs => (mem_filter.1 (mem_filter.1 hs).1).2
  have hQρ : ∀ s ∈ Q, ρ*(wt s:ℝ) ≤ l s := fun _ hs => (mem_filter.1 hs).2
  have hQ : T+1 ≤ ∑ s ∈ Q, l s := by
    let bad₁ := (Ap κ).filter fun s => ¬ B' ≤ l s
    let bad₂ := Enough.filter fun s => ¬ ρ*(wt s:ℝ) ≤ l s
    have h1 : ((∑ s ∈ bad₁, l s : ℕ) : ℝ) ≤ c/16*H :=
      hSumSmall (filter_subset _ _) (fun _ hs => (lt_of_not_ge (mem_filter.1 hs).2).le)
    have h2 : ((∑ s ∈ bad₂, l s : ℕ) : ℝ) ≤ c/16*H := by
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ s ∈ bad₂, ρ*(wt s:ℝ) := sum_le_sum fun s hs => (lt_of_not_ge (mem_filter.1 hs).2).le
        _ = ρ*(∑ s ∈ bad₂, (wt s:ℝ)) := (mul_sum _ _ _).symm
        _ ≤ ρ*(C*H) := mul_le_mul_of_nonneg_left
          ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun s _ _ => Nat.cast_nonneg _).trans hWeight) hρ.le
        _ = c/16*H := by dsimp [ρ]; field_simp; ring
    have he1 : (∑ s ∈ Enough, l s) + ∑ s ∈ bad₁, l s = ∑ s ∈ Ap κ, l s :=
      sum_filter_add_sum_filter_not _ _ _
    have he2 : (∑ s ∈ Q, l s) + ∑ s ∈ bad₂, l s = ∑ s ∈ Enough, l s :=
      sum_filter_add_sum_filter_not _ _ _
    have he1' : ((∑ s ∈ Enough, l s : ℕ) : ℝ) + ((∑ s ∈ bad₁, l s : ℕ) : ℝ) =
      ((∑ s ∈ Ap κ, l s : ℕ) : ℝ) := by exact_mod_cast he1
    have he2' : ((∑ s ∈ Q, l s : ℕ) : ℝ) + ((∑ s ∈ bad₂, l s : ℕ) : ℝ) =
      ((∑ s ∈ Enough, l s : ℕ) : ℝ) := by exact_mod_cast he2
    have h : (T:ℝ)+1 ≤ ((∑ s ∈ Q, l s : ℕ) : ℝ) := by
      linarith only [hTc, hHC, hParity, he1', he2', h1, h2]
    exact_mod_cast h
  obtain ⟨P₀, K, Na₀, hP₀, hs₀P, hK, hKl, hKt, hPn, hPρ, hNa₀Cut, hNa₀Tp, hKN,
    hMidN, hPN, hPNParent, hNCard⟩ := pick4 hr hTop hTp hRes hComp (D₀ := T+1)
      Big Mid Q s₀ hB'1 hBT hQ hQB hQρ hNotBig le_rfl
  obtain ⟨P₁, hP₁', hKLower, hKUpper⟩ :=
    small_contact_sum (fun s => (K s).card) (insert s₀ P₀) s₀ hKt
      (fun s => (hKl s).trans_le (min_le_right _ _))
  have hP₁ : P₁ ⊆ P₀ := by
    intro s hs
    obtain ⟨hne, hmem⟩ := mem_erase.1 (hP₁' hs)
    exact (mem_insert.1 hmem).resolve_left hne
  have hs₀P₁ : s₀ ∉ P₁ := fun h => hs₀P (hP₁ h)
  have hP₁A : P₁ ⊆ Ap κ := hP₁.trans (hP₀.trans hQA)
  have hPnone : none ∉ P₁ := by
    intro h
    rcases hsFirst with ⟨h0, _⟩ | ⟨_, ha⟩
    · exact hs₀P₁ (h0.symm ▸ h)
    · have h1 := hQB _ (hP₀ (hP₁ h))
      rw [hAttNo ha] at h1
      omega
  -- The final greedy set, contacts, and tilt counts.

  let NaX := (univ : Finset ι).filter fun i => i ∉ cut ∧ i ∉ res ∧ tp i = tp x₁
  let Na := Na₀ ∪ (res ∪ NaX)
  have hNaCut : ∀ i ∈ Na, i ∉ cut := by
    intro i hi
    rcases mem_union.1 hi with h | h
    · exact hNa₀Cut i h
    rcases mem_union.1 h with h | h
    · exact fun hc => disjoint_left.1 hCutRes hc h
    · exact (mem_filter.1 h).2.1
  have hTpTp := tp_tp hr hTop hTp
  have hNaTp (i : ι) (hi : i ∉ cut) : i ∈ Na ↔ tp i ∈ Na := by
    simp only [Na, NaX, mem_union, mem_filter, mem_univ, true_and, hi, hTpNot hi,
      hTpTp i, hNa₀Tp i hi, hResTp i]
  have hNaIncl : Na₀ ⊆ Na := subset_union_left
  have hResIncl : res ⊆ Na := fun i hi => mem_union_right _ (mem_union_left _ hi)
  have hxNa : x₁ ∈ Na := mem_union_right _ (mem_union_right _
    (mem_filter.2 ⟨mem_univ _, hxCut, hxRes, rfl⟩))
  have hNaCard : (Na.card:ℝ) ≤ ω*H := by
    have hA1 : ((P₀.card:ℝ)*M) ≤ 4*(T:ℝ) := by
      have h1 : P₀.card*M ≤ 2*(T+1) :=
        (Nat.mul_le_mul_left _ (show M ≤ B' by dsimp only [B']; omega)).trans hPn
      have h2 : (P₀.card:ℝ)*M ≤ 2*((T:ℝ)+1) := by exact_mod_cast h1
      have h3 : (1:ℝ) ≤ T := by exact_mod_cast hTpos
      linarith only [h2, h3]
    have hA2 : ((∑ s ∈ P₀.filter (fun s => ¬ Big s), wt s : ℕ):ℝ) ≤ (4/ρ)*(T:ℝ) := by
      have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hTpos
      have hp : ρ*((∑ s ∈ P₀.filter (fun s => ¬ Big s), wt s : ℕ):ℝ) ≤ 2*((T:ℝ)+1) := by
        exact_mod_cast hPρ
      have he : (4/ρ)*(T:ℝ)*ρ = 4*(T:ℝ) := by field_simp
      apply le_of_mul_le_mul_right _ hρ
      rw [he, mul_comm _ ρ]
      linarith only [hp, hT1]
    have hMidR : ((∑ s ∈ univ.filter Mid, wt s : ℕ):ℝ) ≤ ω/4*H := by
      rw [Nat.cast_sum]
      convert hMid using 1
      exact sum_congr (by ext s; simp only [mem_filter, Mid]) (fun _ _ => rfl)
    have hR : (res.card:ℝ) ≤ ω/8*H :=
      hResCard.trans (mul_le_mul_of_nonneg_right hεω hH.le)
    have hX : (NaX.card:ℝ) ≤ M := by exact_mod_cast hComp (tp x₁)
    have hRaw : Na.card ≤ Na₀.card+res.card+NaX.card :=
      (card_union_le _ _).trans (by have := card_union_le res NaX; omega)
    have hRawR : (Na.card:ℝ) ≤ (Na₀.card:ℝ)+res.card+NaX.card := by exact_mod_cast hRaw
    have hNat : (Na₀.card:ℝ) ≤ (res.card:ℝ) + 3*((T:ℝ)+1)*Δ +
        ((∑ s ∈ univ.filter Mid, wt s : ℕ):ℝ) +
        ((∑ s ∈ P₀.filter (fun s => ¬ Big s), wt s : ℕ):ℝ) + (P₀.card:ℝ)*M := by
      exact_mod_cast hNCard
    have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hTpos
    have hExtra := mul_le_mul_of_nonneg_right hT1 (Nat.cast_nonneg (α := ℝ) Δ)
    have hFour := mul_le_mul_of_nonneg_left hK₁ (Nat.cast_nonneg (α := ℝ) T)
    have hSlope : (6*(Δ:ℝ)+4/ρ+4)*(T:ℝ) ≤ ω/4*H := by
      nlinarith only [hFour, hTω, Nat.cast_nonneg (α := ℝ) T]
    linarith only [hRawR, hNat, hR, hX, hMidR, hHω, hA1, hA2, hExtra, hSlope]
  have hChildParent {i y j : ι} (hi : i ∉ cut) (hj : j ∈ cut)
      (hpar : par i = some j) (hy : par y = some i) : y ∉ cut := by
    intro hyC
    have he := hTight i hi y hyC j hj (.inr hy) (.inl hpar)
    have h1 := hr y i hy
    have h2 := hr i j hpar
    rw [he] at h1
    omega
  have hChildLight {i y : ι} {s : Option ι} (hi : i ∈ L s) (hy : par y = some i) : y ∉ cut := by
    obtain ⟨hiC, hti, hs, _⟩ := hLdata hi
    cases s with
    | none => exact fun hyC => hAttCut i hiC (hti ▸ site_is_att hs) y hyC hy
    | some j =>
      have hp := site_is_parent hs
      exact hChildParent hiC (hTpPar i j hp) (hti ▸ hp) hy
  have hChildSite {i y : ι} (h : par i = some y) (hy : y ∈ cut) :
      cSite par att tp i = some (some y) := by
    have ht := hTop i (fun j hj => Option.some.inj (h.symm.trans hj) ▸ hy)
    exact parent_is_site ha (ht.symm ▸ h)
  let Cs := (univ : Finset ι).filter fun y => some y ∈ P₁
  let Ps (y : ι) := some y ∈ P₁ ∧ ¬ Big (some y)
  let Hs (y : ι) := Big (some y) ∧ some y ≠ s₀
  letI : DecidablePred Ps := fun i => Classical.propDecidable (Ps i)
  letI : DecidablePred Hs := fun i => Classical.propDecidable (Hs i)
  let w₀ (y : ι) := some y = s₀
  have hWData (y : ι) (hy : w₀ y) : y ∈ Xs ∧ π y = κ :=
    hSiteData (show some y ∈ Ap κ from hy.symm ▸ hsA)
  have hFirst : (∀ y, ¬ w₀ y) ∧ (∃ i, att i) ∨ (∃ y, w₀ y) ∧ ∀ i, ¬ att i := by
    rcases hsFirst with ⟨h, ha'⟩ | ⟨h, ha'⟩
    · exact .inl ⟨fun y hy => Option.some_ne_none y (hy.trans h), ha'⟩
    · cases he : s₀ with
      | none => exact (h he).elim
      | some y => exact .inr ⟨⟨y, he.symm⟩, ha'⟩
  have hPsNb (y : ι) (hy : Ps y) (i : ι)
      (h : par i = some y ∨ par y = some i) : i ∈ cut ∨ i ∈ Na := by
    by_cases hi : i ∈ cut
    · exact .inl hi
    have hYP := hP₁ hy.1
    rcases h with hh | hh
    · exact .inr (hNaIncl (hPN _ hYP hy.2 i hi (hChildSite hh (hXsCut (hSiteData (hP₁A hy.1)).1))))
    · exact .inr (hNaIncl (hPNParent y hYP hy.2 i hi hh))
  have hRow (y : ι) (hy : y ∈ cut) (hn : ¬ Hs y) (hw : ¬ w₀ y) :
      ((univ.filter fun i => (par i = some y ∨ par y = some i) ∧ i ∉ cut ∧ i ∉ Na).card : ℝ)
        ≤ q*zt*H+1 := by
    let Ch := (univ : Finset ι).filter fun i => par i = some y ∧ i ∉ cut ∧ i ∉ Na
    let Anc := (univ : Finset ι).filter fun i => par y = some i
    have hAnc : Anc.card ≤ 1 := card_le_one.2 fun i hi j hj =>
      Option.some.inj ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2)
    have hCardRow : (univ.filter fun i => (par i = some y ∨ par y = some i) ∧ i ∉ cut ∧ i ∉ Na).card
        ≤ Ch.card+1 := by
      refine (card_le_card (t := Ch ∪ Anc) ?_).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left hAnc _))
      intro i hi
      obtain ⟨hc | hp, hiC, hiN⟩ := (mem_filter.1 hi).2
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hc, hiC, hiN⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hp⟩)
    have hCh : (Ch.card:ℝ) ≤ q*zt*H := by
      have hnb : ¬ Big (some y) := fun h => hn ⟨h, hw⟩
      by_cases hm : Mid (some y)
      · have he : Ch = ∅ := eq_empty_iff_forall_not_mem.2 fun i hi => by
          obtain ⟨hp, hiC, hiN⟩ := (mem_filter.1 hi).2
          exact hiN (hNaIncl (hMidN _ hm i hiC (hChildSite hp hy)))
        rw [he, card_empty, Nat.cast_zero]
        positivity
      · have hlt : (wt (some y):ℝ) ≤ δ'*(H:ℝ) :=
          le_of_not_gt fun h => hm ⟨h, le_of_not_gt hnb⟩
        have hw : Ch.card ≤ wt (some y) := card_le_card fun i hi => by
          obtain ⟨hp, hiC, _⟩ := (mem_filter.1 hi).2
          exact mem_filter.2 ⟨mem_univ _, hiC, hChildSite hp hy⟩
        exact (Nat.cast_le.2 hw).trans (hlt.trans (mul_le_mul_of_nonneg_right hdq hH.le))
    have hCardRow' : ((univ.filter fun i => (par i = some y ∨ par y = some i) ∧
        i ∉ cut ∧ i ∉ Na).card:ℝ) ≤ (Ch.card:ℝ)+1 := by exact_mod_cast hCardRow
    linarith only [hCardRow', hCh]
  let loc (s : Option ι) := s.elim s₀ some
  let Kc : Option ι → Finset ι
    | none => (K s₀).erase x₁
    | some y => if some y ∈ P₁ then (K (some y)).erase x₁ else ∅
  have hKcMem {s : Option ι} {i : ι} (hi : i ∈ Kc s) :
      i ≠ x₁ ∧ i ∈ K (loc s) ∧ loc s ∈ insert s₀ P₁ := by
    cases s with
    | none =>
      have h := mem_erase.1 hi
      exact ⟨h.1, h.2, mem_insert_self _ _⟩
    | some y =>
      by_cases h : some y ∈ P₁
      · simp only [Kc, if_pos h, mem_erase] at hi
        exact ⟨hi.1, hi.2, mem_insert_of_mem h⟩
      · simp [Kc, h] at hi
  have hLocInj {s s' : Option ι} (hss : s ∈ insertNone Cs) (hss' : s' ∈ insertNone Cs)
      (h : loc s = loc s') : s = s' := by
    cases s with
    | none =>
      cases s' with
      | none => rfl
      | some y =>
        have he : s₀ = some y := h
        exact (hs₀P₁ (he.symm ▸ (mem_filter.1 (some_mem_insertNone.1 hss')).2)).elim
    | some y =>
      cases s' with
      | none =>
        have he : some y = s₀ := h
        exact (hs₀P₁ (he ▸ (mem_filter.1 (some_mem_insertNone.1 hss)).2)).elim
      | some y' => exact h
  have hKcDom {s : Option ι} {i : ι} (hi : i ∈ Kc s) : s ∈ insertNone Cs := by
    cases s with
    | none => exact none_mem_insertNone
    | some y =>
      by_cases h : some y ∈ P₁
      · exact some_mem_insertNone.2 (mem_filter.2 ⟨mem_univ _, h⟩)
      · simp [Kc, h] at hi
  have hKNmem {s : Option ι} {i : ι} (hi : i ∈ Kc s) : i ∈ Na₀ := by
    obtain ⟨_, hK0, hs⟩ := hKcMem hi
    exact hKN _ (mem_insert.1 hs |>.elim (fun he => he.symm ▸ mem_insert_self _ _)
      (fun h => mem_insert_of_mem (hP₁ h))) _ hK0
  have hKcSet {s : Option ι} (hs : s ∈ insertNone Cs) : Kc s = (K (loc s)).erase x₁ := by
    cases s with
    | none => rfl
    | some y => exact if_pos ((mem_filter.1 (some_mem_insertNone.1 hs)).2)
  have hLocMem (s : Option ι) (hs : s ∈ insertNone Cs) : loc s ∈ insert s₀ P₁ := by
    cases s with
    | none => exact mem_insert_self _ _
    | some y => exact mem_insert_of_mem (mem_filter.1 (some_mem_insertNone.1 hs)).2
  have hLocSurj : (↑(insertNone Cs) : Set (Option ι)).SurjOn loc (insert s₀ P₁ : Finset (Option ι)) := by
    intro s hs
    rcases mem_insert.1 (mem_coe.1 hs) with rfl | h
    · exact ⟨none, mem_coe.2 none_mem_insertNone, rfl⟩
    cases s with
    | none => exact (hPnone h).elim
    | some y => exact ⟨some y, mem_coe.2 (some_mem_insertNone.2
        (mem_filter.2 ⟨mem_univ _, h⟩)), rfl⟩
  have hKcSum :
      (∑ s ∈ insertNone Cs, (Kc s).card) = ∑ s ∈ insert s₀ P₁, ((K s).erase x₁).card :=
    sum_nbij loc hLocMem
      (fun _ hs _ hs' h => hLocInj (mem_coe.1 hs) (mem_coe.1 hs') h) hLocSurj (fun _ hs => congrArg card (hKcSet hs))
  have hErased : (∑ s ∈ insert s₀ P₁, (K s).card) ≤
      (∑ s ∈ insert s₀ P₁, ((K s).erase x₁).card)+1 := by
    have h1 : ∀ s : Option ι, (K s).card = ((K s).erase x₁).card+(if x₁ ∈ K s then 1 else 0) := by
      intro s
      split_ifs with h
      · exact (card_erase_add_one h).symm
      · simp [erase_eq_of_not_mem h]
    have h2 : ((insert s₀ P₁).filter fun s => x₁ ∈ K s).card ≤ 1 :=
      card_le_one.2 fun s hs s' hs' =>
        Option.some.inj (((hLdata (hK s (mem_filter.1 hs).2)).2.2.1).symm.trans
          (hLdata (hK s' (mem_filter.1 hs').2)).2.2.1)
    simp_rw [h1]
    rw [sum_add_distrib, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
    exact Nat.add_le_add_left h2 _
  let AllTl := (Ap κ).biUnion L
  let Tl := AllTl \ Na
  have hTlData {i : ι} (hi : i ∈ Tl) : ∃ s ∈ Ap κ, i ∈ L s ∧ i ∉ Na := by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    obtain ⟨s, hs, ht⟩ := mem_biUnion.1 h1
    exact ⟨s, hs, ht, h2⟩
  have hTlCard : c/8*H ≤ (Tl.card:ℝ) := by
    have hDisj : ∀ s ∈ Ap κ, ∀ s' ∈ Ap κ, s ≠ s' → Disjoint (L s) (L s') :=
      fun s _ s' _ h => disjoint_left.2 fun i hi hi' => h (Option.some.inj
        ((hLdata hi).2.2.1.symm.trans (hLdata hi').2.2.1))
    have hExact : AllTl.card = ∑ s ∈ Ap κ, l s := card_biUnion hDisj
    have hN : AllTl.card ≤ Tl.card+Na.card := card_le_card_sdiff_add_card
    rw [hExact] at hN
    have hR : ((∑ s ∈ Ap κ, l s : ℕ):ℝ) ≤ (Tl.card:ℝ)+Na.card := by exact_mod_cast hN
    have hωR := mul_le_mul_of_nonneg_right hωc hH.le
    linarith only [hR, hParity, hNaCard, hωR, mul_nonneg hc.le hH.le]
  refine ⟨k, zt, B, hzt, hB0.trans (by dsimp only [Bstart, Bmax]; omega), hPB,
    cut, Na, Cs, Tl, tp, Ps, Hs, w₀, Kc, κ, ?_⟩
  refine
    { seed := hSeedCut
      cut_card := hCutCard.trans (mul_le_mul_of_nonneg_right hμω hH.le)
      tight := hTight
      att_cut := hAttCut
      tp_eq := hTp
      comp := fun t => (card_le_card fun i hi => by
        obtain ⟨hC, hn, ht⟩ := (mem_filter.1 hi).2
        exact mem_filter.2 ⟨mem_univ _, hC, fun h => hn (hResIncl h), ht⟩).trans (hComp t)
      na_cut := hNaCut
      na_card := hNaCard
      na_kids := fun _ hy => na_deg hTight hTp hNaCut hNaTp hy
      x₁_na := hxNa
      ps := ?_
      hs := ?_
      ws := ?_
      first := hFirst
      ps_nb := hPsNb
      row_nb := hRow
      cs := ?_
      ps_cs := fun _ h => mem_filter.2 ⟨mem_univ _, h.1⟩
      k_disj := ?_
      k_na := ?_
      k_some := ?_
      k_none := ?_
      k_ge := ?_
      k_sum := by
        rw [hKcSum]
        have h : T+1 ≤ ∑ s ∈ insert s₀ P₁, (K s).card := hKLower
        omega
      k_le := by
        rw [hKcSum]
        have h : (∑ s ∈ insert s₀ P₁, ((K s).erase x₁).card) ≤
            ∑ s ∈ insert s₀ P₁, (K s).card := sum_le_sum fun _ _ => card_erase_le
        exact h.trans (by simpa only [Nat.mul_add, Nat.mul_one] using hKUpper)
      np := ?_
      nh := ?_
      tl := ?_
      tl_top := ?_
      tl_kids := ?_
      tl_card := hTlCard }
  · intro y hy
    have hd := hSiteData (hP₁A hy.1)
    exact ⟨hd.1, hXsCut hd.1, hd.2, fun h => hy.2 h.1, fun hw => hs₀P₁ (hw ▸ hy.1)⟩
  · intro y hy
    have hd := hBigXs y hy.1
    exact ⟨hd, hXsCut hd, hy.2⟩
  · intro y hy
    have hd := hWData y hy
    exact ⟨hd.1, hXsCut hd.1, hd.2, fun y' hy' => Option.some.inj (hy.trans hy'.symm)⟩
  · intro y hy
    have hyP := (mem_filter.1 hy).2
    by_cases h : Big (some y)
    · exact .inr ⟨h, fun he => hs₀P₁ (he ▸ hyP)⟩
    · exact .inl ⟨hyP, h⟩
  · intro s s' i h h'
    obtain ⟨_, hi, _⟩ := hKcMem h
    obtain ⟨_, hi', _⟩ := hKcMem h'
    have he := Option.some.inj ((hLdata (hK _ hi)).2.2.1.symm.trans (hLdata (hK _ hi')).2.2.1)
    exact hLocInj (hKcDom h) (hKcDom h') he
  · intro s i hi
    obtain ⟨hxi, hKi, _⟩ := hKcMem hi
    have hN := hNaIncl (hKNmem hi)
    refine ⟨hN, hxi, fun y hy => ?_⟩
    have hyC := hChildLight (hK _ hKi) hy
    exact (hNaTp y hyC).2 ((hTp y i hy (hNaCut i hN)).symm ▸ (hNaTp i (hNaCut i hN)).1 hN)
  · intro y i hi
    obtain ⟨_, hKi, _⟩ := hKcMem (s := some y) (i := i) hi
    obtain ⟨_, ht, hs, _⟩ := hLdata (hK _ hKi)
    exact ht ▸ site_is_parent hs
  · intro i hi
    obtain ⟨_, hKi, _⟩ := hKcMem (s := none) (i := i) hi
    obtain ⟨_, ht, hs, _⟩ := hLdata (hK _ hKi)
    cases he : s₀ with
    | none => exact .inl (ht ▸ site_is_att (by simpa only [loc, Option.elim_none, he] using hs))
    | some y =>
      have hp : par (tp i) = some y :=
        site_is_parent (by simpa only [loc, Option.elim_none, he] using hs)
      exact .inr ⟨y, he.symm, ht ▸ hp⟩
  · intro s hs
    have hmin : B' ≤ (K (loc s)).card := by
      rw [hKl]
      apply le_min _ hBT
      cases s with
      | none => exact hsL
      | some y => exact hQB _ (hP₀ (hP₁ (mem_filter.1 (some_mem_insertNone.1 hs)).2))
    rw [hKcSet hs]
    by_cases h : x₁ ∈ K (loc s)
    · have he := card_erase_add_one h
      dsimp only [B'] at hmin
      omega
    · rw [erase_eq_of_not_mem h]
      exact (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans hmin)
  · have hPcard : (univ.filter Ps).card ≤ P₀.card :=
      card_le_card_of_injOn some (fun _ h => hP₁ ((mem_filter.1 h).2.1))
        (fun _ _ _ _ h => Option.some.inj h)
    have hB : B ≤ B' := by dsimp only [B']; omega
    exact (Nat.mul_le_mul hPcard hB).trans (by simpa only [Nat.mul_add, Nat.mul_one] using hPn)
  · exact card_le_card_of_injOn some (fun _ h => mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.1⟩)
      (fun _ _ _ _ h => Option.some.inj h)
  · intro i hi
    obtain ⟨s, hs, hL, hN⟩ := hTlData hi
    obtain ⟨hiC, ht, hsite, _⟩ := hLdata hL
    refine ⟨hiC, hN, ?_⟩
    cases s with
    | none => exact .inl (ht ▸ site_is_att hsite)
    | some y =>
      have hy := hSiteData hs
      exact .inr ⟨y, hy.1, ht ▸ site_is_parent hsite, hy.2⟩
  · intro i hi y hy hyTl
    obtain ⟨s, _, hL, _⟩ := hTlData hi
    obtain ⟨t, _, hL', _⟩ := hTlData hyTl
    have he : y = i := (hLdata hL').2.1.symm.trans
      ((hTp y i hy (hLdata hL).1).trans (hLdata hL).2.1)
    have hRank := hr y i hy
    rw [he] at hRank
    exact (Nat.lt_irrefl _ hRank).elim
  · intro i hi
    obtain ⟨s, _, hL, hN⟩ := hTlData hi
    obtain ⟨hiC, ht, _, hsize⟩ := hLdata hL
    refine (card_le_card (t := component i) ?_).trans
      (hsize.resolve_left (fun h => hN (hResIncl h)))
    intro y hy
    have hp := (mem_filter.1 hy).2
    exact mem_filter.2 ⟨mem_univ _, hChildLight hL hp, (hTp y i hp hiC).trans ht⟩

end LargeTrees.LongChains
