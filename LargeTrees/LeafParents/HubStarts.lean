import LargeTrees.LeafParents.HubStart

/-!
# Starts next to hubs for all large trees

`provider_one`: linearly many contacts of the small set `HD` give a `Provider`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct Filter
open scoped Classical

variable {𝒰 : Ultrafilter ℕ} {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))} {HD : ∀ j, Finset (Fin (M j+1))}

/-- Elements in small fibres. -/
theorem small_fibres {α β : Type} {K : Finset α} {s : α → β} {T : Finset β} {N : ℕ} (hs : ∀ k ∈ K, s k ∈ T) :
    K.card ≤ (K.filter fun k => N ≤ (K.filter fun k' => s k' = s k).card).card + N*T.card := by
  have h1 : (K.filter fun k => ¬ N ≤ (K.filter fun k' => s k' = s k).card).card ≤ N*T.card := by
    refine card_le_mul_card_image_of_maps_to (f:=s) (fun k hk => hs k (mem_filter.1 hk).1) N fun τ _ => ?_
    rcases ((K.filter fun k => ¬ N ≤ (K.filter fun k' => s k' = s k).card).filter fun k => s k = τ).eq_empty_or_nonempty with h | ⟨k, hk⟩
    · rw [h]; exact Nat.zero_le _
    · obtain ⟨h1, rfl⟩ := mem_filter.1 hk
      refine le_trans (card_le_card fun k' hk' => ?_) (not_le.1 (mem_filter.1 h1).2).le
      obtain ⟨h2, h3⟩ := mem_filter.1 hk'
      exact mem_filter.2 ⟨(mem_filter.1 h2).1, h3⟩
  have h2 := filter_card_add_filter_neg_card_eq_card (s:=K) fun k => N ≤ (K.filter fun k' => s k' = s k).card
  omega

set_option maxHeartbeats 1600000 in
theorem provider_one (h : Tame 𝒰 M G HD) {C : ∀ j, Finset (Fin (M j+1))} (hC : ∀ j, C j ⊆ Kon (G j) (HD j)) {η₂ : ℝ} (hη₂ : 0 < η₂)
    (hCη : ∀ᶠ j in 𝒰, η₂*M j ≤ (C j).card) {dep : Bool} {zz : ∀ j, Fin (M j+1)}
    (hz : dep = true → ∀ j, zz j ∈ HD j ∧ ∀ v ∈ C j, (G j).Adj v (zz j)) : Provider 𝒰 M G HD dep zz := by
  obtain ⟨L₁, c₁, c0, hsup⟩ := h.contacts hC hη₂ hCη
  have L0 : (0:ℝ) ≤ L₁ := Nat.cast_nonneg _
  refine ⟨1/300, by norm_num, Fin 24 × Fin 3, Bool, inferInstance, 2, 48, fun ρ ρ0 => ?_⟩
  obtain ⟨ρ', r0, r1, r2, r3⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ 1/4 ∧ ρ' ≤ c₁/4 ∧ ρ'*(2*(L₁+1)) ≤ ρ := by
    refine ⟨min (1/4) (min (c₁/4) (ρ/(2*(L₁+1)))), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ρ'/2, 2/ρ', by positivity, by nlinarith only [r3, r0, mul_nonneg r0.le L0], by positivity, fun ρS s0 => ?_⟩
  obtain ⟨ρ₂, t0, t1, t2, t3⟩ : ∃ ρ₂ : ℝ, 0 < ρ₂ ∧ ρ₂ ≤ ρS/8 ∧ ρ₂ ≤ c₁/16 ∧ ρ₂ ≤ ρ'/4 :=
    ⟨min (ρS/8) (min (c₁/16) (ρ'/4)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  refine ⟨ρ₂/400, by positivity, fun η η0 => ?_⟩
  obtain ⟨ζ, z0, z1, z2⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ η ∧ ζ ≤ ρ₂ := ⟨min η ρ₂, lt_min η0 t0, min_le_left _ _, min_le_right _ _⟩
  refine ⟨ζ/100000, by positivity, fun H₀ _ => ⟨18*24*(H₀+2), fun L hL r hr hLr w hw => ?_⟩⟩
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = 1000*(18*24*(H₀+2+1)) := ⟨_, rfl⟩
  filter_upwards [hsup, h.few (c₁/16/((N₀+1 : ℕ) : ℝ)) (by positivity), h.big ((3000*(H₀+1)+200*w+20000)/(ζ/100000))] with j
    ⟨X₁, rep₁, Ks, v, u, s, p1, p2, p3, p4, p5⟩ p6 p7 hub T hT hTc
  have ht := h.tree j
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = M j := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact h.mpos j
  rw [← hx] at p4 p6 p7 hTc
  obtain ⟨t, htx⟩ : ∃ t, t = ζ/100000*x := ⟨_, rfl⟩
  rw [div_le_iff₀ (by positivity), mul_comm x, ← htx] at p7
  rw [← htx] at hTc
  have H0' : (0:ℝ) ≤ H₀ := Nat.cast_nonneg _
  have w0' : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have T0 : 20000 ≤ t := by linarith only [p7, H0', w0']
  have tζ : 100000*t = ζ*x := by rw [htx]; ring
  have q1 := mul_le_mul_of_nonneg_right z1 x0.le
  have q2 := mul_le_mul_of_nonneg_right z2 x0.le
  have q3 := mul_le_mul_of_nonneg_right t1 x0.le
  have q4 := mul_le_mul_of_nonneg_right t2 x0.le
  have q5 := mul_le_mul_of_nonneg_right t3 x0.le
  have q6 := mul_le_mul_of_nonneg_right r1 x0.le
  have q7 := mul_le_mul_of_nonneg_right r2 x0.le
  have q8 := mul_le_mul_of_nonneg_right r3 x0.le
  have HDc : ((HD j).card : ℝ) ≤ t := le_trans (by exact_mod_cast card_le_card hT) hTc
  have HDn : (N₀+1)*((HD j).card : ℝ) ≤ c₁/16*x := by
    have h1 := mul_le_mul_of_nonneg_left p6 (show (0:ℝ) ≤ ((N₀+1 : ℕ) : ℝ) by positivity)
    have h2 : ((N₀+1 : ℕ) : ℝ)*(c₁/16/((N₀+1 : ℕ) : ℝ)*x) = c₁/16*x := by
      have h3 : ((N₀+1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [← mul_assoc, mul_div_cancel₀ _ h3]
    rw [h2] at h1; push_cast at h1; exact h1
  -- the separator
  obtain ⟨X, x1, xs, x2⟩ := exists_closed ht (T ∪ univ.image hub) (k:=T.card + H₀ + 1) (by omega)
    ((card_union_le _ _).trans (by have := (card_image_le (s:=univ) (f:=hub)).trans (card_fin H₀).le; omega)) (by
      have : ((9*(2*(T.card + H₀ + 1)+1) : ℕ) : ℝ) ≤ M j := by
        push_cast; rw [← hx]; linarith only [hTc, p7, H0', w0', tζ, q2, q5, q6, x0]
      exact_mod_cast this)
  have hTX := subset_union_left.trans x1
  have hHX := hT.trans hTX
  have hhX (i) : hub i ∈ X := x1 (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have Xc : (X.card : ℝ) ≤ 3*t := by
    have : (X.card : ℝ) ≤ 2*(T.card + H₀ + 1) := by exact_mod_cast x2
    linarith only [this, hTc, p7, H0', w0']
  -- rooms off the separator, heavy suppliers
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = Ks.filter fun k => ∀ y, y ∉ X₁ → rep₁ y = k → y ∉ X := ⟨_, rfl⟩
  have k1 : Ks.card ≤ K₁.card + X.card := by
    have h1 : Ks ⊆ K₁ ∪ X.image rep₁ := fun k hk => by
      by_cases h1 : ∀ y, y ∉ X₁ → rep₁ y = k → y ∉ X
      · exact mem_union_left _ (hK₁ ▸ mem_filter.2 ⟨hk, h1⟩)
      · push_neg at h1
        obtain ⟨y, _, rfl, h2⟩ := h1
        exact mem_union_right _ (mem_image_of_mem _ h2)
    exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have K₁s {k} (hk : k ∈ K₁) : k ∈ Ks ∧ ∀ y, y ∉ X₁ → rep₁ y = k → y ∉ X := by rw [hK₁] at hk; exact mem_filter.1 hk
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = K₁.filter fun k => N₀+1 ≤ (K₁.filter fun k' => s k' = s k).card := ⟨_, rfl⟩
  have k2 : K₁.card ≤ K₂.card + (N₀+1)*(HD j).card := by
    have h1 := small_fibres (N:=N₀+1) (K:=K₁) (s:=s) (T:=HD j) fun k hk => (p5 k (K₁s hk).1).2.2.2.1
    rw [hK₂]; convert h1
  have K₂s {k} (hk : k ∈ K₂) : k ∈ K₁ ∧ N₀+1 ≤ (K₁.filter fun k' => s k' = s k).card := by rw [hK₂] at hk; exact mem_filter.1 hk
  have K₂c : c₁*x - 3*t - c₁/16*x ≤ K₂.card := by
    have h1 : (Ks.card : ℝ) ≤ K₁.card + X.card := by exact_mod_cast k1
    have h2 : (K₁.card : ℝ) ≤ K₂.card + (N₀+1)*(HD j).card := by exact_mod_cast k2
    linarith only [h1, h2, p4, Xc, HDn]
  have ρt : 100000*t ≤ ρ₂*x := by rw [tζ]; exact q2
  obtain ⟨k₀, hk₀⟩ : K₂.Nonempty := by
    rw [← card_pos]
    have : (0:ℝ) < K₂.card := by linarith only [K₂c, ρt, q4, T0]
    exact_mod_cast this
  obtain ⟨Sp, hSp⟩ : ∃ Sp, Sp = K₂.image s := ⟨_, rfl⟩
  have SpHD : Sp ⊆ HD j := fun τ hτ => by
    rw [hSp] at hτ
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hτ
    exact (p5 k (K₁s (K₂s hk).1).1).2.2.2.1
  have hs₀ : s k₀ ∈ Sp := by rw [hSp]; exact mem_image_of_mem _ hk₀
  obtain ⟨k, hk⟩ : ∃ k, k = H₀ + 1 + Sp.card + X.card := ⟨_, rfl⟩
  have kc : (k : ℝ) ≤ 5*t := by
    have h1 : (Sp.card : ℝ) ≤ (HD j).card := by exact_mod_cast card_le_card SpHD
    rw [hk]; push_cast; linarith only [h1, HDc, Xc, p7, H0', w0']
  obtain ⟨f, σ, f1, f2, f3, f4, σ1, σ2, σ3, σ4⟩ := exists_lab ht (a:=24) (by norm_num) (X:=X) (Sp:=Sp) (s₀:=s k₀) (hub:=hub) (k:=k) hk.ge (by
    have : ((9*24*(2*k+1) : ℕ) : ℝ) ≤ M j := by
      push_cast; rw [← hx]; linarith only [kc, T0, ρt, q5, q6, x0]
    exact_mod_cast this)
  have Ac : ((18*24*k : ℕ) : ℝ) ≤ 2160*t := by push_cast; linarith only [kc]
  refine ⟨X, f, 18*24*k, Fin.cons (s k₀) hub, hTX, xs, f1, ?_, fun y hy => ⟨(f3 y hy).2, ?_⟩, ?_, fun i => ⟨i.succ, by simp⟩, ?_, ?_, ?_⟩
  · rw [← hx]; linarith only [Xc, tζ, q1, T0]
  · obtain ⟨c, hc⟩ := (f3 y hy).1
    exact ⟨12*c, by rw [hc]; ring⟩
  · rw [← hx]; linarith only [Ac, tζ, q1, T0]
  · refine Fin.cases ?_ fun i => ?_
    · rw [Fin.cons_zero]; exact ⟨hHX (SpHD hs₀), by rw [f2]; exact Nat.zero_le _⟩
    · rw [Fin.cons_succ]; exact ⟨hhX i, (f4 i).trans (Nat.mul_le_mul_left _ (by omega))⟩
  · intro hdep
    refine ⟨0, ?_⟩
    obtain ⟨z3, z4⟩ := hz hdep j
    have h1 := p5 k₀ (K₁s (K₂s hk₀).1).1
    have h2 : s k₀ = zz j := p2.uniq h1.2.1 (p1 h1.2.2.2.1) (p1 z3) h1.2.2.2.2.1 (z4 _ h1.1)
    rw [Fin.cons_zero, ← h2]; exact ⟨rfl, f2⟩
  intro V₀ good v1 v2 hgood hbad
  rw [← hx, ← htx] at hbad
  -- rooms off `V₀`
  obtain ⟨K₃, hK₃⟩ : ∃ K₃, K₃ = K₂.filter fun k => k ∉ V₀.image rep₁ := ⟨_, rfl⟩
  have K₃s {k} (hk : k ∈ K₃) : k ∈ K₂ ∧ k ∉ V₀.image rep₁ := by rw [hK₃] at hk; exact mem_filter.1 hk
  have V1 : (V₀.image rep₁).card ≤ 1 := card_image_le.trans v1
  have k3 : K₂.card ≤ K₃.card + 1 := by
    have h1 : K₂ ⊆ K₃ ∪ V₀.image rep₁ := fun k hk => by
      by_cases h1 : k ∈ V₀.image rep₁
      · exact mem_union_right _ h1
      · exact mem_union_left _ (hK₃ ▸ mem_filter.2 ⟨hk, h1⟩)
    exact (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_left V1 _))
  have K3 {k} (hk : k ∈ K₃) := p5 k (K₁s (K₂s (K₃s hk).1).1).1
  have rooms : RayRooms (G j) X X₁ rep₁ L₁ K₃ v u s :=
  { x1 := p2
    cut := p3
    v1 := fun k hk => ⟨(K3 hk).2.1, (K3 hk).2.2.1⟩
    s1 := fun k hk => ⟨p1 (K3 hk).2.2.2.1, hHX (K3 hk).2.2.2.1⟩
    vs := fun k hk => (K3 hk).2.2.2.2.1
    vu := fun k hk => (K3 hk).2.2.2.2.2.1
    u1 := fun k hk => (K3 hk).2.2.2.2.2.2
    off := fun k hk => (K₁s (K₂s (K₃s hk).1).1).2 }
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_sorted K₃ fun k => (f (s k)).val
  have rate := label_rate (S:=K₃) (s:=s) (lab:=fun y => (f y).val) (Sp:=Sp) (σ:=σ) (c:=18*24) (h:=H₀+2) (N:=N₀) (g:=g) g1 g3 g4
    (fun k hk => by rw [hSp]; exact mem_image_of_mem _ (K₃s hk).1) (fun τ hτ => by
      rw [hSp] at hτ
      obtain ⟨k, hk, rfl⟩ := mem_image.1 hτ
      have h1 := (K₂s hk).2
      have h2 : (K₁.filter fun k' => s k' = s k) ⊆ (K₃.filter fun k' => s k' = s k) ∪ V₀.image rep₁ := fun k' hk' => by
        obtain ⟨h2, h3⟩ := mem_filter.1 hk'
        by_cases h4 : k' ∈ V₀.image rep₁
        · exact mem_union_right _ h4
        · refine mem_union_left _ (mem_filter.2 ⟨hK₃ ▸ mem_filter.2 ⟨hK₂ ▸ mem_filter.2 ⟨h2, by rw [h3]; exact h1⟩, h4⟩, h3⟩)
      have h3 := (card_le_card h2).trans (card_union_le _ _)
      have h5 : N₀ ≤ (K₃.filter fun k' => s k' = s k).card := by omega
      convert h5) σ1 σ2 σ3 σ4 hs₀ f2 hN₀.ge
  -- numbers of rays and cells
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = ⌊ρ₂*x⌋₊ := ⟨_, rfl⟩
  have J1 : (Js : ℝ) ≤ ρ₂*x := by rw [hJs]; exact Nat.floor_le (by positivity)
  have J2 : ρ₂*x < Js + 1 := by rw [hJs]; exact Nat.lt_floor_add_one _
  obtain ⟨Kn, hKn⟩ : ∃ Kn, Kn = ⌊ρ'*x⌋₊ := ⟨_, rfl⟩
  have N1 : (Kn : ℝ) ≤ ρ'*x := by rw [hKn]; exact Nat.floor_le (by positivity)
  have N2 : ρ'*x < Kn + 1 := by rw [hKn]; exact Nat.lt_floor_add_one _
  have K₃c : c₁*x - 3*t - c₁/16*x - 1 ≤ K₃.card := by
    have h1 : (K₂.card : ℝ) ≤ K₃.card + 1 := by exact_mod_cast k3
    linarith only [h1, K₂c]
  have JK : Js ≤ K₃.card := by
    have : (Js : ℝ) ≤ K₃.card := by linarith only [J1, K₃c, q4, ρt, T0]
    exact_mod_cast this
  -- cells
  obtain ⟨K₄, hK₄⟩ : ∃ K₄, K₄ = K₃.filter fun k => good (s k) ∧ k ∉ (range Js).image g := ⟨_, rfl⟩
  have k4 : K₃.card ≤ K₄.card + Js + ∑ y ∈ X.filter (fun y => ¬ good y), (G j).degree y := by
    have h1 : K₃ ⊆ K₄ ∪ (range Js).image g ∪ K₃.filter fun k => ¬ good (s k) := fun k hk => by
      by_cases h1 : good (s k)
      · by_cases h2 : k ∈ (range Js).image g
        · exact mem_union_left _ (mem_union_right _ h2)
        · exact mem_union_left _ (mem_union_left _ (hK₄ ▸ mem_filter.2 ⟨hk, h1, h2⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hk, h1⟩)
    have h2 : (K₃.filter fun k => ¬ good (s k)).card ≤ ∑ y ∈ X.filter (fun y => ¬ good y), (G j).degree y := by
      refine le_trans (card_le_card_of_injOn (t:=(X.filter fun y => ¬ good y).biUnion fun y => (G j).neighborFinset y) v (fun k hk => ?_) fun k hk k' hk' he => ?_)
        (card_biUnion_le.trans (le_of_eq (sum_congr rfl fun y _ => card_neighborFinset_eq_degree _ _)))
      · obtain ⟨h3, h4⟩ := mem_filter.1 (mem_coe.1 hk)
        exact mem_coe.2 (mem_biUnion.2 ⟨s k, mem_filter.2 ⟨(rooms.s1 k h3).2, h4⟩, (mem_neighborFinset _ _ _).2 (rooms.vs k h3).symm⟩)
      · rw [← (rooms.v1 k (mem_filter.1 (mem_coe.1 hk)).1).2, he, (rooms.v1 k' (mem_filter.1 (mem_coe.1 hk')).1).2]
    have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have h4 := (card_image_le (s:=range Js) (f:=g)).trans (card_range Js).le
    omega
  have K₄s {k} (hk : k ∈ K₄) : k ∈ K₃ ∧ good (s k) ∧ k ∉ (range Js).image g := by rw [hK₄] at hk; exact mem_filter.1 hk
  have KnK : Kn ≤ K₄.card := by
    have h1 : (K₃.card : ℝ) ≤ K₄.card + Js + (∑ y ∈ X.filter (fun y => ¬ good y), (G j).degree y : ℕ) := by exact_mod_cast k4
    have : (Kn : ℝ) ≤ K₄.card := by linarith only [h1, hbad, N1, J1, K₃c, q4, q7, ρt, T0, mul_pos c0 x0]
    exact_mod_cast this
  obtain ⟨Kc, e1, e2⟩ := exists_subset_card_eq KnK
  refine start_one ht rooms xs f1 (A:=18*24*k) (fun y hy => ⟨(f3 y hy).2, (f3 y hy).1⟩) (hHX (SpHD hs₀)) f2 (Js:=Js) (g:=g) (Kc:=Kc)
    (fun i hi => g1 i (by omega)) (fun i hi i' hi' => g2 i (by omega) i' (by omega)) (fun i i' h1 h2 => g3 i i' h1 (by omega))
    (fun i hi => rate i (by omega)) (fun k hk => (K₄s (e1 hk)).1) (fun k hk i hi h1 => (K₄s (e1 hk)).2.2 (h1 ▸ mem_image_of_mem _ (mem_range.2 hi)))
    (fun k hk => (K₄s (e1 hk)).2.1) (fun y hy h1 => (K₃s (mem_rms.1 h1).2).2 (mem_image_of_mem _ hy)) hL hr hLr (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by positivity)
  · have : ((10000 : ℕ) : ℝ) ≤ Js := by push_cast; linarith only [J2, ρt, T0]
    exact_mod_cast this
  · have : ((2*(18*24*k) + 2*Js + 48 : ℕ) : ℝ) < M j := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul 2 Js, ← hx]
      push_cast at Ac ⊢
      linarith only [Ac, J1, ρt, q5, q6, T0, x0]
    exact_mod_cast this
  · rw [e2, ← hx]; linarith only [N2, ρt, q5, T0]
  · rw [e2, ← hx]; push_cast
    have h1 := mul_le_mul_of_nonneg_right (show (Kn:ℝ) + Js ≤ 2*(ρ'*x) by linarith only [N1, J1, q5, mul_pos r0 x0]) L0
    linarith only [h1, q8, mul_pos r0 x0]
  · rw [← hx]; push_cast; linarith only [Xc, J1, q3, ρt, T0]
  · rw [← hx, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    push_cast at Ac ⊢
    linarith only [Ac, p7, H0', tζ, q1, T0, w0']
  · rw [← hx]; linarith only [J2, ρt, T0]
  · rw [e2, ← hx, div_mul_eq_mul_div, le_div_iff₀ r0]; linarith only [N2, ρt, q5, T0]
  · have : (Kc.card : ℝ) ≤ M j := by rw [e2, ← hx]; linarith only [N1, q6, x0]
    exact_mod_cast this
  · rw [← hx, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
    push_cast at Ac ⊢
    linarith only [Ac, J1, ρt, q5, q6, T0, x0]
  · have : ((2*w : ℕ) : ℝ) ≤ M j := by push_cast; rw [← hx]; linarith only [p7, H0', w0', ρt, q5, q6, x0, T0]
    exact_mod_cast this
  · have : ((8*(18*24*k) : ℕ) : ℝ) < (7*Js : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      push_cast at Ac ⊢
      linarith only [Ac, J2, ρt, T0]
    exact_mod_cast this

end LargeTrees.Place
