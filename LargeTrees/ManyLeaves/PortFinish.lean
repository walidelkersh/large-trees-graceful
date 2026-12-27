import LargeTrees.ManyLeaves.Modular
import LargeTrees.ManyLeaves.TwoSites

/-!
# Two anchors: from a reduced tree to a graceful labelling

`graceful_of_port` treats all port cases of `ports.tex` at once. The core `C` consists of a reduced
rooted tree `(C₁, p₁)` and at most three special vertices, `u` among them, with labels `xl t` in terms
of the tag label `t`. `T` is `{tag}` when the edge above the tag is not an edge of the tree, else `∅`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

set_option maxHeartbeats 4000000 in
theorem graceful_of_port {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v)
    (u : Fin n) (huv : u ≠ v) (C C₁ T : Finset (Fin n)) (p₁ : Fin n → Fin n) (tag : Fin n)
    (xl : ℕ → Fin n → ℕ) (hu : u ∈ C) (hu₁ : u ∉ C₁) (hv₁ : v ∈ C₁) (hC₁ : C₁ ⊆ C)
    (hcl : ∀ x, T₀.p x ∈ C) (heven : ∀ x ∈ C, x ≠ u → x ≠ v → Even (demand T₀.p C x))
    (hXc : (C \ C₁).card ≤ 3)
    (hin : ∀ x ∈ C₁, x ≠ v → p₁ x ∈ C₁) (κ : Fin n → ℕ) (hκ : Set.InjOn κ C₁)
    (hdec : ∀ x ∈ C₁, x ≠ v → κ (p₁ x) < κ x)
    {L M w r : ℕ} (hL : 0 < L) (hLM : L ∣ M) (hM : Odd M) (hw : Even w) (hw5 : 5 ≤ w)
    (R Z : Finset (ZMod L))
    (hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
      Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R)
    (hRZ : Disjoint R Z) (hRn : ∀ z ∈ R, -z ∈ R) (hZ2 : ∀ z ∈ Z, 2 * z ∈ Z)
    (hZn : ∀ z ∈ Z, -z ∈ Z) (h0R : 0 ∉ R) (h0Z : 0 ∉ Z)
    (a : ℕ → ℕ) (ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z)
    (hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i')
    (hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ)))
    (y : ℕ → ℕ → Fin n) (hyC : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C₁ ∧ y i k ≠ v)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20,
      y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → p₁ (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x ∈ C₁, x ≠ v → p₁ x = y i k → x = y i (k + 1))
    (hyd : ∀ i < r, ∀ k < 2 * w + 20, demand T₀.p C (y i k) = 0)
    (htag : ∀ i < r, ∀ k < 2 * w + 20, y i k ≠ tag)
    -- the special vertices
    (hT : ∀ x ∈ T, x = tag ∧ x ∈ C₁ ∧ x ≠ v ∧ p₁ x = v)
    {P W s : ℕ}
    (hX : ∀ t, 0 < t → 4 * t < P → xl t u = 0 ∧ Set.InjOn (xl t) (C \ C₁ : Finset (Fin n)) ∧
      ∀ x ∈ C \ C₁, x ≠ u → tag ∈ C₁ ∧ tag ≠ v ∧
        (xl t x = P + t ∨ (tag ∈ T ∧ xl t x + t = P)))
    (hpar : ∀ x ∈ C₁, x ≠ v → x ∉ T → (T₀.p x ∈ C₁ ∧ p₁ x = T₀.p x) ∨ (T₀.p x = u ∧ p₁ x = v) ∨
      (T₀.p x ∈ C \ C₁ ∧ T₀.p x ≠ u ∧ p₁ x = tag ∧ ∀ t, xl t (T₀.p x) = P + t))
    (hbal : ∀ t, 0 < t → 4 * t < P → ∀ φ : Fin n → ℕ, φ v = P →
      (tag ∈ C₁ → tag ≠ v → φ tag = t) → (∀ x ∈ C \ C₁, φ x = xl t x) →
      ∑ x ∈ C \ C₁ ∪ T, ({len s(φ x, φ (T₀.p x))} : Multiset ℕ) =
        {P} + ∑ x ∈ (C \ C₁).erase u, {φ x} + ∑ x ∈ T, {φ x})
    -- arithmetic
    (hs : C₁.card ≤ s + r * (2 * w + 18)) (hPL : 4 * L ∣ P)
    (hW : L * (1000 * (s + 6 * r + 1)) ≤ W) (hWs : 16 * L * (256 * s + 1032) ≤ W)
    (hWP : 8 * W < P) (hU : (w + 9) * M + L * (400 * (r + 1)) + 2 * W ≤ P)
    (hc : 2 * W + L * (400 * (r + 1)) ≤ (w + 1) * M) (hPn : P + 2 * W < n)
    {J : ℕ} (hJ : 1 ≤ J)
    (havg : ∑ x ∈ C.erase u, demand T₀.p C x + J * (2 * (s + 6 * r) + 1) ≤ J * demand T₀.p C v)
    (hdv : 2 * (s + 6 * r) + 1 ≤ demand T₀.p C v)
    (hslack : ∑ x ∈ C.erase u, demand T₀.p C x + 20 * (J + 1) ^ 3 *
      (4 * L * (256 * s + 1032) + (3 * (s + 6 * r) + 4) + L) ≤
        (L - R.card - Z.card) * (P / L)) : Graceful G := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  obtain ⟨g, B, φ₁, hB₁, hvB, hgv, hBc, htg, hgB, hrep, hint, hinj₁, hsite, hQ⟩ :=
    exists_modular hv₁ hin κ hκ hdec hL hLM hM hw hw5 R Z hR hRZ hZ2 hZn h0R h0Z a ha hainj hcls
      y hyC hyinj hch hbare tag htag hs hPL hW hWs hWP hU hc
  have hvC : v ∈ C := hC₁ hv₁
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = 4 * L * (256 * s + 1032) := ⟨_, rfl⟩
  have hB₀W : 4 * B₀ ≤ W := by
    rw [hB₀]; refine le_trans (le_of_eq ?_) hWs; ring
  have hB₀L : 4 * L ≤ B₀ := by
    rw [hB₀]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hB₀Z : ((4 * L * (256 * s + 1032) : ℕ) : ℤ) = B₀ := by rw [hB₀]
  push_cast at hB₀Z
  rw [hB₀Z] at hsite
  have hLP : L ∣ P := (Dvd.intro_left 4 rfl).trans hPL
  have hPpos : 0 < P := by omega
  -- the tag label
  have htagS : tag ∈ C₁ → tag ∈ B ∧ (4 * L : ℤ) ∣ g tag ∧ |g tag| ≤ B₀ := fun h =>
    hsite tag h fun i hi k hk e => htag i hi k hk e.symm
  obtain ⟨t, ht0, htL, htB, htg'⟩ : ∃ t : ℕ, 0 < t ∧ 4 * L ∣ t ∧ t ≤ B₀ ∧
      (tag ∈ C₁ → tag ≠ v → (t : ℤ) = g tag) := by
    by_cases h : tag ∈ C₁ ∧ tag ≠ v
    · have h1 := htg h.1 h.2
      obtain ⟨-, h2, h3⟩ := htagS h.1
      have h4 : ((g tag).toNat : ℤ) = g tag := Int.toNat_of_nonneg h1.le
      refine ⟨(g tag).toNat, by omega, ?_, ?_, fun _ _ => h4⟩
      · rw [← h4] at h2; exact_mod_cast h2
      · have := (abs_le.1 h3).2; omega
    · exact ⟨4 * L, by omega, dvd_rfl, hB₀L, fun a b => absurd ⟨a, b⟩ h⟩
  have h4t : 4 * t < P := by omega
  have hLt : L ∣ t := (Dvd.intro_left 4 rfl).trans htL
  obtain ⟨X1, X2, X3⟩ := hX t ht0 h4t
  -- all labels
  obtain ⟨φ, φv, φ1, φX⟩ : ∃ φ : Fin n → ℕ, φ v = P ∧ (∀ x ∈ C₁, x ≠ v → φ x = φ₁ x) ∧
      ∀ x ∈ C \ C₁, φ x = xl t x := by
    refine ⟨fun x => if x = v then P else if x ∈ C₁ then φ₁ x else xl t x, if_pos rfl,
      fun x hx hxv => ?_, fun x hx => ?_⟩
    · simp only; rw [if_neg hxv, if_pos hx]
    · have h1 := (mem_sdiff.1 hx).2
      simp only; rw [if_neg fun e => h1 (by rw [e]; exact hv₁), if_neg h1]
  have huX : u ∈ C \ C₁ := mem_sdiff.2 ⟨hu, hu₁⟩
  have φu : φ u = 0 := by rw [φX u huX, X1]
  -- ranks of the reduced tree
  have base : ∀ x ∈ B, x ≠ v → L ∣ φ₁ x ∧ 0 < φ₁ x ∧ φ₁ x < P ∧ 2 * φ₁ x ≠ P := fun x hx hxv => by
    obtain ⟨h1, h2⟩ := hgB x hx
    have h3 := abs_le.1 h2
    refine ⟨?_, ?_⟩
    · have h4 : (L : ℤ) ∣ g x := (Dvd.intro_left 2 rfl).trans h1
      have h5 : (L : ℤ) ∣ φ₁ x := by
        rcases hrep x hx hxv with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
        · exact h4
        · exact dvd_add (by exact_mod_cast hLP) h4
      exact_mod_cast h5
    · rcases hrep x hx hxv with ⟨h, h'⟩ | ⟨h, h'⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  have inter : ∀ x ∈ C₁, x ∉ B → ¬ L ∣ φ₁ x ∧ 0 < φ₁ x ∧ φ₁ x < P := fun x hx hxB => by
    obtain ⟨h1, h2, h3⟩ := hint x hx hxB
    refine ⟨fun h => ?_, h2, h3⟩
    rw [(ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 h] at h1
    exact (mem_union.1 h1).elim h0R h0Z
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
      have h6 := hrep tag (htagS h1).1 h2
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
      have h8 := D4 tag (htagS h1).1 h2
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
      rw [h3, φX _ h1, h4 t, ← htg' h5 h6]
      exact ⟨fun _ => Or.inr (by push_cast; rfl), fun h => absurd (htagS h5).1 h⟩
  have tT : ∀ x ∈ T, (g x).natAbs = t ∧ φ x = t ∧ t ∈ Δ ∧ lab t = t ∧ lg t = t := fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hT x hx
    have h5 := (htagS (h1 ▸ h2)).1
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
  have hbal' := hbal t ht0 h4t φ φv (fun h1 h2 => by
      have h3 := htg' h1 h2
      rw [φ1 tag h1 h2]
      rcases hrep tag (htagS h1).1 h2 with ⟨h', h''⟩ | ⟨h', h''⟩ <;> omega) φX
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
  -- repair at `v`
  have hΔc : Δ'.card ≤ Δ.card := card_le_card (by rw [hΔ']; exact sdiff_subset)
  have hdlt : ∀ d ∈ Δ, d ≤ 2 * W := fun d hd => by
    obtain ⟨x, hx, -, rfl⟩ := (D1 d).1 hd
    have := abs_le.1 (hgB x hx).2; omega
  have hspill : ∀ d ∈ Δ', lg d = P + d → d ≠ t := fun d hd e hdt => by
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
  obtain ⟨E, hE⟩ : ∃ E, E = univ.filter fun x => x ∉ C ∧ T₀.p x = v := ⟨_, rfl⟩
  have hEc : E.card = demand T₀.p C v := by rw [hE]; rfl
  have mE : ∀ x ∈ E, x ∉ C ∧ T₀.p x = v := fun x hx => by rw [hE] at hx; exact (mem_filter.1 hx).2
  obtain ⟨E', hE'E, φ', f1, f2, f3, f4, f5, f6⟩ := exists_fix T₀.p C hu hvC (fun x _ _ => hcl x) φ
    (even_iff_two_dvd.2 ((Dvd.intro (2 * L) (by ring)).trans hPL)) hPpos φv hinj Δ' lab lg H
    (fun d hd => ⟨(D3 d (mΔ' d hd).1).1, by have := (D3 d (mΔ' d hd).1).2.1; omega⟩)
    (fun d hd => D6 d (mΔ' d hd).1) (fun d hd => D7 d (mΔ' d hd).1) b1 b2
    (fun d hd x hx e => by
      obtain ⟨h1, h2⟩ := mΔ' d hd
      obtain ⟨h3, h4, -⟩ := D3 d h1
      rcases cases4 x hx with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
      · rw [φ1 x h5 h6] at e ⊢; exact D10 d h1 x h5 h6 e
      · omega
      · omega
      · omega
      · have := h2 h5; omega)
    (fun d hd e x hx e' => by
      have h0 := hspill d hd e
      have h3 := (D3 d (mΔ' d hd).1).1
      rcases cases4 x hx with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
      · have := (rng x h5 h6).2; omega
      all_goals omega)
    (fun x hx e => by
      rcases cases4 x hx with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
      · rw [φ1 x h5 h6] at e
        by_cases h7 : x ∈ B
        · exact (base x h7 h6).2.2.2 e
        · refine (inter x h5 h7).1 ?_
          obtain ⟨m, hm⟩ := hPL
          exact ⟨2 * m, by
            have : 2 * φ₁ x = 2 * (L * (2 * m)) := by rw [e, hm]; ring
            omega⟩
      all_goals omega)
    E mE (by omega)
  have hE'C : ∀ x ∈ E', x ∉ C := fun x hx => (mE x (hE'E hx)).1
  -- demands after the repair
  have dem1 : ∀ x ∈ C, x ≠ v → demand T₀.p (C ∪ E') x = demand T₀.p C x := fun x hx hxv => by
    unfold demand; congr 1
    refine filter_congr fun z _ => ?_
    rw [mem_union, not_or]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun h' => hxv (h.2.symm.trans (mE z (hE'E h')).2)⟩, h.2⟩⟩
  have dem2 : ∀ x ∈ E', demand T₀.p (C ∪ E') x = 0 := fun x hx =>
    card_eq_zero.2 (filter_eq_empty_iff.2 fun z _ h => hE'C x hx (h.2 ▸ hcl z))
  have dem3 : demand T₀.p (C ∪ E') v = E.card - E'.card := by
    rw [← card_sdiff hE'E]; unfold demand; congr 1
    ext z
    rw [mem_filter, mem_sdiff, hE, mem_filter, mem_union, not_or]
    simp only [mem_univ, true_and]; tauto
  have sumle : ∑ x ∈ (C ∪ E').erase u, demand T₀.p (C ∪ E') x ≤ ∑ x ∈ C.erase u, demand T₀.p C x := by
    refine le_trans (sum_le_sum_of_ne_zero fun x hx h0 => ?_)
      (sum_le_sum (f := demand T₀.p (C ∪ E')) fun x hx => ?_)
    · rw [mem_erase, mem_union] at hx
      rcases hx.2 with h | h
      · exact mem_erase.2 ⟨hx.1, h⟩
      · exact absurd (dem2 x h) h0
    · by_cases hxv : x = v
      · rw [hxv, dem3, ← hEc]; exact Nat.sub_le _ _
      · rw [dem1 x (mem_of_mem_erase hx) hxv]
  have hΔB : 2 * Δ'.card + 1 ≤ 2 * (s + 6 * r) + 1 := by omega
  have hφ'v : φ' v = P := by rw [f1 v hvC, φv]
  have hWL : L ≤ B₀ := by omega
  -- residues used by the packing
  obtain ⟨Fs, hFs⟩ : ∃ Fs, Fs = (univ \ (R ∪ Z)).image ZMod.val := ⟨_, rfl⟩
  have mFs : ∀ m : ℕ, m % L ∈ Fs ↔ (m : ZMod L) ∉ R ∪ Z := fun m => by
    rw [hFs, mem_image]
    constructor
    · rintro ⟨z, hz, e⟩ h
      refine (mem_sdiff.1 hz).2 ?_
      rw [← ZMod.val_natCast] at e
      rwa [ZMod.val_injective L e]
    · exact fun h => ⟨m, mem_sdiff.2 ⟨mem_univ _, h⟩, ZMod.val_natCast _ _⟩
  have cFs : L - R.card - Z.card ≤ Fs.card := by
    rw [hFs, card_image_of_injective _ (ZMod.val_injective L), card_sdiff (subset_univ _),
      card_univ, ZMod.card]
    have := card_union_le R Z; omega
  have hC'u : u ∈ C ∪ E' := mem_union_left _ hu
  refine graceful_of_pack T₀ u (C ∪ E') hC'u (mem_union_left _ hvC)
    (fun x => mem_union_left _ (hcl x)) φ' (by rw [f1 u hu, φu]) hφ'v f2 (fun x hx => ?_) f3
    (fun x hx hxu => ?_) (B := B₀) (S := 3 * (s + 6 * r) + 4) (J := J) Fs hL hLP hWL hJ
    (fun m hm => ?_) (fun m hm => ?_) ?_ (fun x hx hxu h0 => ?_) ?_ ?_
  · rcases mem_union.1 hx with h | h
    · rw [f1 x h]
      rcases cases4 x h with ⟨h5, h6⟩ | h5 | h5 | h5 | ⟨h5, h6⟩
      · have := (rng x h5 h6).2; omega
      all_goals omega
    · rcases f6 x h with h1 | ⟨d, hd, -, h1⟩
      · omega
      · have := hdlt d (mΔ' d hd).1; omega
  · rcases mem_union.1 hx with h | h
    · by_cases hxv : x = v
      · rw [hxv, dem3]; exact f5
      · rw [dem1 x h hxv]; exact heven x h hxu hxv
    · rw [dem2 x h]; exact Even.zero
  · rw [hFs] at hm
    obtain ⟨z, -, rfl⟩ := mem_image.1 hm
    exact ZMod.val_lt z
  · have hmL : m < L := by
      rw [hFs] at hm
      obtain ⟨z, -, rfl⟩ := mem_image.1 hm
      exact ZMod.val_lt z
    rw [mFs]
    rw [← Nat.mod_eq_of_lt hmL, mFs] at hm
    rw [Nat.cast_sub hmL.le, ZMod.natCast_self, zero_sub]
    intro h
    refine hm ?_
    rcases mem_union.1 h with h | h
    · exact mem_union_left _ (neg_neg (m : ZMod L) ▸ hRn _ h)
    · exact mem_union_right _ (neg_neg (m : ZMod L) ▸ hZn _ h)
  · have h1 : ((C ∪ E').filter fun x => φ' x % L ∈ Fs) ⊆ B ∪ (C \ C₁ ∪ E') := fun x hx => by
      obtain ⟨h2, h3⟩ := mem_filter.1 hx
      by_cases h4 : x ∈ E'
      · exact mem_union_right _ (mem_union_right _ h4)
      have h5 : x ∈ C := (mem_union.1 h2).resolve_right h4
      by_cases h6 : x ∈ C₁
      · by_cases h7 : x ∈ B
        · exact mem_union_left _ h7
        · have h8 : x ≠ v := fun e => h7 (e ▸ hvB)
          rw [f1 x h5, φ1 x h6 h8, mFs] at h3
          exact absurd (hint x h6 h7).1 h3
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.2 ⟨h5, h6⟩))
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    omega
  · rcases mem_union.1 hx with h | h
    · rw [f1 x h]
      by_cases hxv : x = v
      · rw [hxv, φv]; exact ⟨hLP, Or.inr ⟨by omega, by omega⟩⟩
      rcases split3 x h hxv hxu with h1 | h1
      · rw [dem1 x h hxv] at h0
        obtain ⟨h2, -, h3⟩ := hsite x h1 fun i hi k hk e => h0 (by rw [e]; exact hyd i hi k hk)
        have h4 := abs_le.1 h3
        rw [φ1 x h1 hxv]
        refine ⟨(base x h2 hxv).1, ?_⟩
        rcases hrep x h2 hxv with ⟨h', h''⟩ | ⟨h', h''⟩
        · left; omega
        · right; constructor <;> omega
      · rcases xval x h1 hxu with h2 | ⟨-, h2⟩
        · rw [h2]; exact ⟨dvd_add hLP hLt, Or.inr ⟨by omega, by omega⟩⟩
        · exact ⟨(Nat.dvd_add_left hLt).1 (h2 ▸ hLP), Or.inr ⟨by omega, by omega⟩⟩
    · exact absurd (dem2 x h) h0
  · have h1 : demand T₀.p (C ∪ E') v ≤ ∑ x ∈ ((C ∪ E').erase u).filter (fun x => ¬ φ' x ≤ B₀),
        demand T₀.p (C ∪ E') x :=
      single_le_sum (f := demand T₀.p (C ∪ E')) (fun _ _ => Nat.zero_le _) (mem_filter.2
        ⟨mem_erase.2 ⟨huv.symm, mem_union_left _ hvC⟩, by rw [hφ'v]; omega⟩)
    have h2 := Nat.mul_le_mul_left J h1
    have h3 : J * demand T₀.p C v ≤ J * demand T₀.p (C ∪ E') v + J * (2 * (s + 6 * r) + 1) := by
      rw [← Nat.mul_add]; refine Nat.mul_le_mul_left J ?_
      rw [dem3, hEc]; omega
    have h4 := (sum_le_sum_of_subset (filter_subset (fun x => φ' x ≤ B₀) ((C ∪ E').erase u))
      (f := demand T₀.p (C ∪ E'))).trans sumle
    omega
  · rw [hB₀]
    exact (Nat.add_le_add_right sumle _).trans (hslack.trans (Nat.mul_le_mul_right _ cFs))

end LargeTrees.ManyLeaves
