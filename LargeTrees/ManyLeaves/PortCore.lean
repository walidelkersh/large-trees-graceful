import LargeTrees.ManyLeaves.PartialTree

/-!
# The port step with prescribed labels

**`port_core`**: first half of `graceful_of_port` on top of `exists_modular_from`. The reduced core `C₁` without its sections has
labels `g₀`; the result is a `State` on `C` and a list of the positions that are used.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

set_option maxHeartbeats 4000000 in
theorem port_core {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v)
    (u : Fin n) (C C₁ T : Finset (Fin n)) (p₁ : Fin n → Fin n) (tag : Fin n)
    (ξ : Fin n → ℕ) (hu : u ∈ C) (hu₁ : u ∉ C₁) (hv₁ : v ∈ C₁) (hC₁ : C₁ ⊆ C) (hcl : ∀ x, T₀.p x ∈ C)
    (hin : ∀ x ∈ C₁, x ≠ v → p₁ x ∈ C₁)
    {L L₁ q M w r : ℕ} (hL : 0 < L) (hLq : L = L₁ * q) (Dq : Finset (ZMod q)) (hq0 : 0 ∈ Dq)
    (hq2 : ∀ x, 2 * x ∈ Dq → x ∈ Dq) (hqn : ∀ x ∈ Dq, -x ∈ Dq) (hLM : L ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    (R Z : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hZ2 : ∀ z ∈ Z, 2 * z ∈ Z) (hZn : ∀ z ∈ Z, -z ∈ Z)
    (h₁ : ∀ m : ℕ, (m : ZMod L) ∈ R ∪ Z → ¬ L₁ ∣ m)
    (a : ℕ → ℕ) (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z)
    (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    (y : ℕ → ℕ → Fin n) (hyC : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C₁ ∧ y i k ≠ v)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20,
      y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → p₁ (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x ∈ C₁, x ≠ v → p₁ x = y i k → x = y i (k + 1))
    -- the labels of the core without sections
    {C₂ : Finset (Fin n)} {p₂ : Fin n → Fin n}
    (hC₂ : ∀ x, x ∈ C₂ ↔ x ∈ C₁ ∧ ∀ i < r, ∀ k < 2 * w + 18, x ≠ y i (k + 1))
    (hp₂ : (∀ i < r, p₂ (y i (2 * w + 19)) = v) ∧ ∀ x, (∀ i < r, x ≠ y i (2 * w + 19)) → p₂ x = p₁ x)
    {g₀ : Fin n → ℤ} (G1 : SCons C₂ v p₂ g₀) (G3 : ∀ x ∈ C₂, (4 * L₁ : ℤ) ∣ g₀ x)
    (G5 : ∀ i < r, (g₀ (y i 0) : ZMod q) ∈ Dq ∧ (g₀ (y i (2 * w + 19)) : ZMod q) ∈ Dq)
    {P W s t : ℕ} (G4 : ∀ x ∈ C₂, 4 * |g₀ x| ≤ W)
    -- the special vertices
    (ht0 : 0 < t) (h4t : 4 * t < P) (hLt : L₁ ∣ t) (htag : tag ∈ C₁ → tag ≠ v → tag ∈ C₂ ∧ g₀ tag = t)
    (hT : ∀ x ∈ T, x = tag ∧ x ∈ C₁ ∧ x ≠ v ∧ p₁ x = v)
    (X1 : ξ u = 0) (X2 : Set.InjOn ξ (C \ C₁ : Finset (Fin n)))
    (X3 : ∀ x ∈ C \ C₁, x ≠ u → tag ∈ C₁ ∧ tag ≠ v ∧ (ξ x = P + t ∨ (tag ∈ T ∧ ξ x + t = P)))
    (hpar : ∀ x ∈ C₁, x ≠ v → x ∉ T → (T₀.p x ∈ C₁ ∧ p₁ x = T₀.p x) ∨ (T₀.p x = u ∧ p₁ x = v) ∨
      (T₀.p x ∈ C \ C₁ ∧ T₀.p x ≠ u ∧ p₁ x = tag ∧ ξ (T₀.p x) = P + t))
    (hbal : ∀ φ : Fin n → ℕ, φ v = P → (tag ∈ C₁ → tag ≠ v → φ tag = t) → (∀ x ∈ C \ C₁, φ x = ξ x) →
      ∑ x ∈ C \ C₁ ∪ T, ({len s(φ x, φ (T₀.p x))} : Multiset ℕ) =
        {P} + ∑ x ∈ (C \ C₁).erase u, {φ x} + ∑ x ∈ T, {φ x})
    -- arithmetic
    (hs : C₁.card ≤ s + r * (2 * w + 18)) (hPL : 4 * L ∣ P)
    (hW : L * (1000 * (s + 6 * r + 1)) ≤ W)
    (hWP : 8 * W < P) (hU : (w + 9) * M + L * (400 * (r + 1)) + 2 * W ≤ P)
    (hc : 2 * W + L * (400 * (r + 1)) ≤ (w + 1) * M) :
    ∃ (φ : Fin n → ℕ) (Δ : Finset ℕ) (lab lg : ℕ → ℕ) (H : Multiset ℕ), State T₀.p u v C P φ Δ lab lg H ∧
      (∀ x ∈ C₂, x ≠ v → (0 < g₀ x ∧ (φ x : ℤ) = g₀ x) ∨ (g₀ x < 0 ∧ (φ x : ℤ) = P + g₀ x)) ∧
      (∀ x ∈ C \ C₁, φ x = ξ x) ∧ Δ.card ≤ s + 6 * r ∧
      (∀ d ∈ Δ, 0 < d ∧ 4 * d < P ∧ 2 * L₁ ∣ d ∧ (lg d = P + d → d < t) ∧
        ((∃ x ∈ C₂, x ≠ v ∧ (g₀ x).natAbs = d) ∨ ((d : ZMod q) ∈ Dq ∧ W ≤ 4 * d))) ∧
      (∀ x ∈ C₁, x ≠ v → x ∈ C₂ ∨ (∃ d : ℕ, (φ x = d ∨ φ x + d = P) ∧ 2 * L₁ ∣ d ∧ (d : ZMod q) ∈ Dq ∧ W ≤ 4 * d ∧ 4 * d < P) ∨
        ((φ x : ZMod L) ∈ R ∧ 0 < φ x ∧ φ x < P) ∨
        ((φ x : ZMod L) ∈ Z ∧ 0 < φ x ∧ φ x < P ∧ ∃ i < r, Occ w M (a i) (φ x))) ∧
      r * (2 * w + 2) ≤ (C₁.filter fun x => x ≠ v ∧ (φ x : ZMod L) ∈ Z).card := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨g, B, φ₁, hB₁, hvB, hgv, hBc, hg₀, hgB, hgn, hrep, hint, hinj₁, hocc, hcnt, hQ⟩ :=
    exists_modular_from hin hL hLq Dq hq0 hq2 hqn hLM hM hw hw5 R Z hR hRZ hZ2 hZn h₁ a ha hainj hcls
      y hyC hyinj hch hbare hC₂ hp₂ G1 G3 G5 G4 hs hPL hW hWP hU hc
  have hvC : v ∈ C := hC₁ hv₁
  have hLP : L₁ ∣ P := (dvd_trans ⟨4 * q, by rw [hLq]; ring⟩ hPL)
  have hPpos : 0 < P := by omega
  have htB : tag ∈ C₁ → tag ∈ B := fun h => by
    by_cases h' : tag = v
    · rw [h']; exact hvB
    · exact (hg₀ _ (htag h h').1).1
  have htg' : tag ∈ C₁ → tag ≠ v → (t : ℤ) = g tag := fun h h' => by
    rw [(hg₀ _ (htag h h').1).2, (htag h h').2]
  -- all labels
  obtain ⟨φ, φv, φ1, φX⟩ : ∃ φ : Fin n → ℕ, φ v = P ∧ (∀ x ∈ C₁, x ≠ v → φ x = φ₁ x) ∧
      ∀ x ∈ C \ C₁, φ x = ξ x := by
    refine ⟨fun x => if x = v then P else if x ∈ C₁ then φ₁ x else ξ x, if_pos rfl,
      fun x hx hxv => ?_, fun x hx => ?_⟩
    · simp only; rw [if_neg hxv, if_pos hx]
    · have h1 := (mem_sdiff.1 hx).2
      simp only; rw [if_neg fun e => h1 (by rw [e]; exact hv₁), if_neg h1]
  have huX : u ∈ C \ C₁ := mem_sdiff.2 ⟨hu, hu₁⟩
  have φu : φ u = 0 := by rw [φX u huX, X1]
  -- ranks of the reduced tree
  have base : ∀ x ∈ B, x ≠ v → L₁ ∣ φ₁ x ∧ 0 < φ₁ x ∧ φ₁ x < P ∧ 2 * φ₁ x ≠ P := fun x hx hxv => by
    obtain ⟨h1, h2⟩ := hgB x hx
    have h3 := abs_le.1 h2
    refine ⟨?_, ?_⟩
    · have h4 : (L₁ : ℤ) ∣ g x := (Dvd.intro_left 2 rfl).trans h1
      have h5 : (L₁ : ℤ) ∣ φ₁ x := by
        rcases hrep x hx hxv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        · exact h4
        · exact dvd_add (by exact_mod_cast hLP) h4
      exact_mod_cast h5
    · rcases hrep x hx hxv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  have inter : ∀ x ∈ C₁, x ∉ B → ¬ L₁ ∣ φ₁ x ∧ 0 < φ₁ x ∧ φ₁ x < P := fun x hx hxB => by
    obtain ⟨h1, h2, h3⟩ := hint x hx hxB
    exact ⟨h₁ _ h1, h2, h3⟩
  have rng : ∀ x ∈ C₁, x ≠ v → 0 < φ x ∧ φ x < P := fun x hx hxv => by
    rw [φ1 x hx hxv]
    by_cases h : x ∈ B
    · exact ⟨(base x h hxv).2.1, (base x h hxv).2.2.1⟩
    · exact (inter x hx h).2
  have xval : ∀ x ∈ C \ C₁, x ≠ u → φ x = P + t ∨ (tag ∈ T ∧ φ x + t = P) := fun x hx hxu => by
    rw [φX x hx]; exact (X3 x hx hxu).2.2
  have split3 : ∀ x ∈ C, x ≠ v → x ≠ u → x ∈ C₁ ∨ x ∈ C \ C₁ := fun x hx _ _ => by
    by_cases h : x ∈ C₁
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.2 ⟨hx, h⟩)
  -- `P - t` is not a rank of the reduced tree
  have hPt : tag ∈ T → ∀ x ∈ C₁, x ≠ v → φ x + t ≠ P := fun hTt x hx hxv e => by
    obtain ⟨-, h1, h2, -⟩ := hT tag hTt
    rw [φ1 x hx hxv] at e
    by_cases h : x ∈ B
    · have h3 := htg' h1 h2
      have h4 := abs_le.1 (hgB x h).2
      have h5 : φ₁ x ≠ φ₁ tag ∨ x = tag := by
        by_cases h6 : x = tag
        · exact Or.inr h6
        · exact Or.inl fun e' => h6 (hinj₁ (mem_erase.2 ⟨hxv, hx⟩) (mem_erase.2 ⟨h2, h1⟩) e')
      have h6 := hrep tag (htB h1) h2
      -- `|g x| = |g tag|` forces `x = tag`
      obtain ⟨Δ, lab, lg, D1, -, -, D4, -, D6, -, -, -, -, -⟩ := hQ
        (fun x => if p₁ x ∈ B then (if 0 ≤ g (p₁ x) then (g (p₁ x)).toNat else ((P : ℤ) + g (p₁ x)).toNat)
          else φ₁ (p₁ x)) (fun z hz hzv => ⟨fun h' => by
            simp only [if_pos h']
            have := abs_le.1 (hgB _ h').2
            split_ifs with h''
            · left; exact Int.toNat_of_nonneg h''
            · right; exact Int.toNat_of_nonneg (by omega), fun h' => if_neg h'⟩)
      have h7 := D4 x h hxv
      have h8 := D4 tag (htB h1) h2
      have h9 : (g x).natAbs = (g tag).natAbs := by
        rcases hrep x h hxv with ⟨h', h''⟩ | ⟨h', h''⟩ <;> omega
      rw [h9, h8] at h7
      rcases h6 with ⟨h', h''⟩ | ⟨h', h''⟩ <;> omega
    · exact (inter x hx h).1 ((Nat.dvd_add_left hLt).1 (e ▸ hLP))
  have hinj : Set.InjOn φ C := by
    have h1 : ∀ x ∈ C, ∀ z ∈ C, φ x = φ z → x ∈ C₁ → x ≠ v → x = z := fun x hx z hz e hx₁ hxv => by
      have h2 := rng x hx₁ hxv
      by_cases hzv : z = v
      · rw [hzv, φv] at e; omega
      by_cases hzu : z = u
      · rw [hzu, φu] at e; omega
      rcases split3 z hz hzv hzu with h3 | h3
      · rw [φ1 x hx₁ hxv, φ1 z h3 hzv] at e
        exact hinj₁ (mem_erase.2 ⟨hxv, hx₁⟩) (mem_erase.2 ⟨hzv, h3⟩) e
      · rcases xval z h3 hzu with h4 | ⟨h4, h5⟩
        · omega
        · exact absurd (e ▸ h5) (hPt h4 x hx₁ hxv)
    have h2 : ∀ x ∈ C \ C₁, φ x ≠ P := fun x hx e => by
      by_cases hxu : x = u
      · rw [hxu, φu] at e; omega
      · rcases xval x hx hxu with h4 | ⟨-, h5⟩ <;> omega
    intro x hx z hz e
    by_cases hx₁ : x ∈ C₁
    · by_cases hxv : x = v
      · by_cases hz₁ : z ∈ C₁
        · by_cases hzv : z = v
          · rw [hxv, hzv]
          · exact (h1 z hz x hx e.symm hz₁ hzv).symm
        · exact absurd (by rw [← e, hxv, φv]) (h2 z (mem_sdiff.2 ⟨hz, hz₁⟩))
      · exact h1 x hx z hz e hx₁ hxv
    · by_cases hz₁ : z ∈ C₁
      · by_cases hzv : z = v
        · exact absurd (by rw [e, hzv, φv]) (h2 x (mem_sdiff.2 ⟨hx, hx₁⟩))
        · exact (h1 z hz x hx e.symm hz₁ hzv).symm
      · have h3 := mem_sdiff.2 ⟨hx, hx₁⟩
        have h4 := mem_sdiff.2 ⟨hz, hz₁⟩
        rw [φX x h3, φX z h4] at e
        exact X2 h3 h4 e
  -- actual parent labels, `0` above a tag in `T`
  obtain ⟨Q₀, Q1, Q2⟩ : ∃ Q₀ : Fin n → ℕ, (∀ x ∈ T, Q₀ x = 0) ∧ ∀ x, x ∉ T → Q₀ x = φ (T₀.p x) :=
    ⟨fun x => if x ∈ T then 0 else φ (T₀.p x), fun x hx => if_pos hx, fun x hx => if_neg hx⟩
  obtain ⟨Δ, lab, lg, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11⟩ := hQ Q₀ fun x hx hxv => by
    by_cases hxT : x ∈ T
    · obtain ⟨-, -, -, h1⟩ := hT x hxT
      rw [h1]
      exact ⟨fun _ => Or.inl (by rw [Q1 x hxT, hgv]; rfl), fun h => absurd hvB h⟩
    rw [Q2 x hxT]
    rcases hpar x hx hxv hxT with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · rw [h2]
      by_cases h3 : T₀.p x = v
      · rw [h3, φv, hgv]
        exact ⟨fun _ => Or.inr (by rw [add_zero]), fun h => absurd hvB h⟩
      · rw [φ1 _ h1 h3]
        exact ⟨fun h => (hrep _ h h3).imp And.right And.right, fun _ => rfl⟩
    · rw [h2, h1, φu, hgv]
      exact ⟨fun _ => Or.inl rfl, fun h => absurd hvB h⟩
    · obtain ⟨h5, h6, -⟩ := X3 _ h1 h2
      rw [h3, φX _ h1, h4, ← htg' h5 h6]
      exact ⟨fun _ => Or.inr (by push_cast; rfl), fun h => absurd (htB h5) h⟩
  have tT : ∀ x ∈ T, (g x).natAbs = t ∧ φ x = t ∧ t ∈ Δ ∧ lab t = t ∧ lg t = t := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hT x hx
    have h5 := (htB (h1 ▸ h2))
    rw [← h1] at h5
    have h6 := htg' (h1 ▸ h2) (h1 ▸ h3)
    rw [← h1] at h6
    have h7 : (g x).natAbs = t := by omega
    have h8 : φ₁ x = t := by
      rcases hrep x h5 h3 with ⟨h', h''⟩ | ⟨h', h''⟩ <;> omega
    refine ⟨h7, by rw [φ1 x h2 h3, h8], (D1 t).2 ⟨x, h5, h3, h7⟩, ?_, ?_⟩
    · rw [← h7, D4 x h5 h3, h8, h7]
    · rw [← h7, D5 x h5 h3 h4, h8, Q1 x hx, len_mk]; omega
  have hTsub : ∀ x ∈ T, ∀ z ∈ T, x = z := fun x hx z hz => (hT x hx).1.trans (hT z hz).1.symm
  obtain ⟨Δ', hΔ'⟩ : ∃ Δ', Δ' = Δ \ T.image fun x => t := ⟨_, rfl⟩
  have hsubΔ : (T.image fun x => t) ⊆ Δ := fun d hd => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    exact (tT x hx).2.2.1
  have mΔ' : ∀ d ∈ Δ', d ∈ Δ ∧ (tag ∈ T → d ≠ t) := fun d hd => by
    rw [hΔ', mem_sdiff] at hd
    exact ⟨hd.1, fun h e => hd.2 (mem_image.2 ⟨tag, h, e.symm⟩)⟩
  have splitΔ : ∀ l : ℕ → ℕ, (∀ x ∈ T, l t = t) →
      Δ.val.map l = Δ'.val.map l + ∑ x ∈ T, {φ x} := fun l hl => by
    rw [val_map_sum, val_map_sum, ← sum_sdiff hsubΔ, ← hΔ',
      sum_image fun x hx z hz _ => hTsub x hx z hz]
    congr 1
    exact sum_congr rfl fun x hx => by rw [hl x hx, (tT x hx).2.1]
  rw [splitΔ lab fun x hx => (tT x hx).2.2.2.1] at D8
  rw [splitΔ lg fun x hx => (tT x hx).2.2.2.2] at D9
  have hbal' := hbal φ φv (fun h1 h2 => by
      have h3 := htg' h1 h2
      rw [φ1 tag h1 h2]
      rcases hrep tag (htB h1) h2 with ⟨h', h''⟩ | ⟨h', h''⟩ <;> omega) φX
  obtain ⟨H, hH⟩ : ∃ H : Multiset ℕ, H = (C₁ \ B).val.map φ₁ +
      ({P} + ∑ x ∈ (C \ C₁).erase u, {φ x} + ∑ x ∈ T, {φ x}) := ⟨_, rfl⟩
  have hT₁ : T ⊆ C₁.erase v := fun x hx => mem_erase.2 ⟨(hT x hx).2.2.1, (hT x hx).2.1⟩
  have b1 : (C.erase u).val.map φ = H + Δ'.val.map lab := by
    have e1 : C.erase u = C₁ ∪ (C \ C₁).erase u := by
      ext x; simp only [mem_erase, mem_union, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ C₁
        · exact Or.inl h3
        · exact Or.inr ⟨h1, h2, h3⟩
      · rintro (h1 | ⟨h1, h2, -⟩)
        · exact ⟨fun e => hu₁ (e ▸ h1), hC₁ h1⟩
        · exact ⟨h1, h2⟩
    rw [val_map_sum, e1, sum_union (disjoint_left.2 fun x h1 h2 =>
      (mem_sdiff.1 (mem_of_mem_erase h2)).2 h1), ← add_sum_erase _ _ hv₁, φv,
      sum_congr rfl fun x hx => by rw [φ1 x (mem_of_mem_erase hx) (ne_of_mem_erase hx)],
      ← val_map_sum, D8, hH]
    abel
  have b2 : ((C.erase v).val.map fun x => len s(φ x, φ (T₀.p x))) = H + Δ'.val.map lg := by
    have e1 : C.erase v = (C₁.erase v \ T) ∪ (C \ C₁ ∪ T) := by
      ext x; simp only [mem_erase, mem_union, mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : x ∈ C₁
        · by_cases h4 : x ∈ T
          · exact Or.inr (Or.inr h4)
          · exact Or.inl ⟨⟨h1, h3⟩, h4⟩
        · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · rintro (⟨⟨h1, h2⟩, -⟩ | ⟨h1, h2⟩ | h1)
        · exact ⟨h1, hC₁ h2⟩
        · exact ⟨fun e => h2 (e ▸ hv₁), h1⟩
        · exact ⟨(hT x h1).2.2.1, hC₁ (hT x h1).2.1⟩
    have e2 : ∑ x ∈ C₁.erase v \ T, ({len s(φ x, φ (T₀.p x))} : Multiset ℕ) =
        (C₁ \ B).val.map φ₁ + Δ'.val.map lg := by
      rw [val_map_sum, ← sum_sdiff hT₁] at D9
      have e3 : ∑ x ∈ T, ({len s(φ₁ x, Q₀ x)} : Multiset ℕ) = ∑ x ∈ T, {φ x} :=
        sum_congr rfl fun x hx => by
          rw [Q1 x hx, ← φ1 x (hT x hx).2.1 (hT x hx).2.2.1, len_mk]; congr 1; omega
      rw [e3, ← add_assoc] at D9
      rw [← add_right_cancel D9]
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hx
      rw [Q2 x h2, φ1 x (mem_of_mem_erase h1) (ne_of_mem_erase h1)]
    rw [val_map_sum, e1, sum_union, e2, hbal', hH]
    · abel
    · refine disjoint_left.2 fun x h1 h2 => ?_
      rw [mem_sdiff, mem_erase] at h1
      rcases mem_union.1 h2 with h | h
      · exact (mem_sdiff.1 h).2 h1.1.2
      · exact h1.2 h
  have hΔc : Δ'.card ≤ Δ.card := card_le_card (by rw [hΔ']; exact sdiff_subset)
  have hspill : ∀ d ∈ Δ', lg d = P + d → d < t := fun d hd e => by
    obtain ⟨x, hx, hxv, h1, h2, h3⟩ := D11 d (mΔ' d hd).1 e
    have h0 : 0 < d := (D3 d (mΔ' d hd).1).1
    by_cases hxT : x ∈ T
    · rw [Q1 x hxT] at h2; push_cast at h2; omega
    rw [Q2 x hxT] at h2
    rcases hpar x hx hxv hxT with ⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5, h6, -⟩
    · by_cases h6 : T₀.p x = v
      · rw [h6, φv] at h2; omega
      · have := (rng _ h4 h6).2; omega
    · rw [h4, φu] at h2; push_cast at h2; omega
    · obtain ⟨h7, h8, -⟩ := X3 _ h4 h5
      rw [h6, ← htg' h7 h8] at h3
      omega
  have cases4 : ∀ x ∈ C, (x ∈ C₁ ∧ x ≠ v) ∨ φ x = P ∨ φ x = 0 ∨ φ x = P + t ∨
      (tag ∈ T ∧ φ x + t = P) := fun x hx => by
    by_cases h1 : x = v
    · exact Or.inr (Or.inl (h1 ▸ φv))
    by_cases h2 : x = u
    · exact Or.inr (Or.inr (Or.inl (h2 ▸ φu)))
    rcases split3 x hx h1 h2 with h3 | h3
    · exact Or.inl ⟨h3, h1⟩
    · exact Or.inr (Or.inr (Or.inr (xval x h3 h2)))
  refine ⟨φ, Δ', lab, lg, H, ⟨hu, hvC, hcl, φu, φv, hinj, fun d hd => ⟨(D3 d (mΔ' d hd).1).1, by have := (D3 d (mΔ' d hd).1).2.1; omega⟩,
    fun d hd => D6 d (mΔ' d hd).1, fun d hd => D7 d (mΔ' d hd).1, b1, b2, fun d hd x hx e => ?_, fun d hd e x hx e' => ?_, fun x hx e => ?_⟩,
    fun x hx hxv => ?_, φX, by omega, fun d hd => ?_, fun x hx hxv => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := mΔ' d hd
    obtain ⟨h3, h4, -⟩ := D3 d h1
    rcases cases4 x hx with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
    · rw [φ1 x h5 h6] at e ⊢; exact D10 d h1 x h5 h6 e
    · omega
    · omega
    · omega
    · have := h2 h5; omega
  · have h0 := hspill d hd e
    have h3 := (D3 d (mΔ' d hd).1).1
    rcases cases4 x hx with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
    · have := (rng x h5 h6).2; omega
    all_goals omega
  · rcases cases4 x hx with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
    · rw [φ1 x h5 h6] at e
      by_cases h7 : x ∈ B
      · exact (base x h7 h6).2.2.2 e
      · refine (inter x h5 h7).1 ?_
        obtain ⟨m, hm⟩ := hPL
        exact ⟨2 * q * m, by
          have : 2 * φ₁ x = 2 * (L₁ * (2 * q * m)) := by rw [e, hm, hLq]; ring
          omega⟩
    all_goals omega
  · have h1 := ((hC₂ x).1 hx).1
    rw [φ1 x h1 hxv, ← (hg₀ x hx).2]
    exact hrep x (hg₀ x hx).1 hxv
  · obtain ⟨h1, h2⟩ := mΔ' d hd
    obtain ⟨h3, h4, h5⟩ := D3 d h1
    refine ⟨h3, h4, h5, hspill d hd, ?_⟩
    obtain ⟨x, hx, hxv, h6⟩ := (D1 d).1 h1
    by_cases h7 : x ∈ C₂
    · exact Or.inl ⟨x, h7, hxv, by rw [← (hg₀ x h7).2, h6]⟩
    · obtain ⟨h8, h9⟩ := hgn x hx h7
      have h12 : ((g x).natAbs : ℤ) = |g x| := Int.natCast_natAbs _
      refine Or.inr ⟨?_, by omega⟩
      rcases Int.natAbs_eq (g x) with h | h <;> rw [h6] at h
      · rw [h] at h8; exact_mod_cast h8
      · have := hqn _ h8
        rw [h] at this; push_cast at this; rwa [neg_neg] at this
  · by_cases h7 : x ∈ C₂
    · exact Or.inl h7
    rw [φ1 x hx hxv]
    by_cases hxB : x ∈ B
    · obtain ⟨h8, h9⟩ := hgn x hxB h7
      have h12 : ((g x).natAbs : ℤ) = |g x| := Int.natCast_natAbs _
      obtain ⟨h10, h11⟩ := hgB x hxB
      obtain ⟨d, hd⟩ : ∃ d, d = (g x).natAbs := ⟨_, rfl⟩
      refine Or.inr (Or.inl ⟨d, ?_, ?_, ?_, by omega, by omega⟩)
      · rcases hrep x hxB hxv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega
      · have := Int.natAbs_dvd_natAbs.2 h10
        rw [hd]; simpa [Int.natAbs_mul] using this
      · rcases Int.natAbs_eq (g x) with h | h <;> rw [← hd] at h <;> rw [h] at h8
        · exact_mod_cast h8
        · have := hqn _ h8
          push_cast at this; rwa [neg_neg] at this
    · obtain ⟨h1, h2, h3⟩ := hint x hx hxB
      rcases mem_union.1 h1 with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h, h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, h2, h3, hocc x hx hxB h⟩))
  · refine hcnt.trans (card_le_card fun x hx => ?_)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
    have h5 : x ≠ v := fun e => h4 (e ▸ hvB)
    exact mem_filter.2 ⟨h3, h5, by rw [φ1 x h3 h5]; exact h2⟩

end LargeTrees.ManyLeaves
