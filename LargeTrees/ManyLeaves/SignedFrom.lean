import LargeTrees.ManyLeaves.Modular

/-!
# Class 2, large sites: `signed_from` on a vertex set

**`exists_scons_from`**: a signed consistent labelling of `(C, p)` with prescribed labels on a set `A` of children of the root.
`D ⊆ A`: prescribed vertices without children; they need distinct labels only. No new label is `± r`, `r ∈ Res`.
`s ≥ card C` is free: the missing vertices are added as children of the root and dropped again, so the range for the
prescribed labels can be made as long as needed.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

theorem exists_scons_from {C : Finset V} {z : V} {p : V → V} (hz : z ∈ C) (hin : ∀ v ∈ C, v ≠ z → p v ∈ C) (κ : V → ℕ)
    (hκ : Set.InjOn κ C) (hdec : ∀ v ∈ C, v ≠ z → κ (p v) < κ v) {Λ s : ℕ} (hΛ : 0 < Λ) (hs : C.card ≤ s) (y₀ : ℤ → ℤ)
    (Cl : ℤ → Prop) (hC0 : Cl 0)
    (hy₀ : ∀ q y, Cl q → (4 * Λ : ℤ) ∣ y - y₀ q → 4 ∣ y ∧ Cl y ∧ Cl (q - y) ∧ Cl (q - 2 * y))
    (hC2 : ∀ x, Cl (2 * x) → Cl x) (A D : Finset V) (Res : Finset ℤ) (hA : ∀ v ∈ A, v ∈ C ∧ v ≠ z ∧ p v = z)
    (hD : ∀ v ∈ D, v ∈ A ∧ ∀ w ∈ C, w ≠ z → p w ≠ v) (f₀ : V → ℤ) (hDi : ∀ v ∈ D, ∀ w ∈ D, |f₀ v| = |f₀ w| → v = w)
    (h0 : ∀ v ∈ A, f₀ v ≠ 0 ∧ (v ∉ D → 4 ∣ f₀ v) ∧ |f₀ v| ≤ Λ * (256 * (s + Res.card) + 1032) ∧ Cl (f₀ v))
    (hres : ∀ v ∈ A, v ∉ D → ∀ r ∈ Res, |f₀ v| ≠ 2 * |r| ∧ |f₀ v| ≠ 4 * |r|)
    (hsep : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → ¬(v ∈ D ∧ w ∈ D) → ∀ i j : Fin 3, (2 : ℤ) ^ (i : ℕ) * |f₀ v| ≠ 2 ^ (j : ℕ) * |f₀ w|) :
    ∃ g : V → ℤ, SCons C z p g ∧ (∀ v ∈ A, g v = f₀ v) ∧
      (∀ v ∈ C, |g v| ≤ Λ * (256 * (s + Res.card) + 1032) ∧ Cl (g v)) ∧ ∀ v ∈ C, v ≠ z → v ∉ A → ∀ r ∈ Res, |g v| ≠ |r| := by
  obtain ⟨s', idx, hs1, hs2, hmono⟩ := BoundedSkeleton.enum z C κ hκ
  have hidx : ∀ v ∈ C, ∀ w ∈ C, idx v = idx w → v = w := fun v hv w hw e => by
    rw [← (hs2 v hv).2, ← (hs2 w hw).2, e]
  have hidxz : idx z = 0 := by
    by_contra h0
    obtain ⟨h0C, h0i⟩ := hs1 0 (card_pos.2 ⟨z, hz⟩)
    have hne : s' 0 ≠ z := fun h => h0 (by rw [← h, h0i])
    have := hmono _ (hin _ h0C hne) _ h0C (hdec _ h0C hne)
    omega
  have hs0 : ∀ v, 1 ≤ v → v < C.card → s' v ≠ z := fun v h1 h2 h => by
    have := (hs1 v h2).2
    rw [h, hidxz] at this; omega
  have hIco : ∀ v ∈ C, v ≠ z → idx v ∈ Ico 1 C.card := fun v hv hvz =>
    mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 fun h => hvz (hidx v hv z hz (h.trans hidxz.symm)), (hs2 v hv).1⟩
  have hIco' : ∀ v ∈ C, v ≠ z → idx v ∈ Ico 1 s := fun v hv hvz => by
    have := mem_Ico.1 (hIco v hv hvz); exact mem_Ico.2 ⟨this.1, this.2.trans_le hs⟩
  obtain ⟨par, hpar⟩ : ∃ par : ℕ → ℕ, ∀ v, par v = if v < C.card then idx (p (s' v)) else 0 := ⟨_, fun _ => rfl⟩
  have hparA : ∀ v ∈ A, par (idx v) = 0 := fun v hv => by
    obtain ⟨h1, -, h3⟩ := hA v hv
    rw [hpar, if_pos (hs2 v h1).1, (hs2 v h1).2, h3, hidxz]
  have mA : ∀ i, i ∈ A.image idx → ∃ v ∈ A, idx v = i ∧ s' i = v := fun i hi => by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
    exact ⟨v, hv, rfl, (hs2 v (hA v hv).1).2⟩
  have mD : ∀ v ∈ A, (idx v ∈ D.image idx ↔ v ∈ D) := fun v hv => ⟨fun h => by
    obtain ⟨w, hw, e⟩ := mem_image.1 h
    exact hidx w (hA w (hD w hw).1).1 v (hA v hv).1 e ▸ hw, mem_image_of_mem _⟩
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := signed_from ⟨A.image idx, D.image idx, fun i => f₀ (s' i), Λ, y₀, Cl, Res⟩ s par
    (fun v h1 h2 => by
      rw [hpar]
      split_ifs with h
      · obtain ⟨hvC, hvi⟩ := hs1 v h
        have := hmono _ (hin _ hvC (hs0 v h1 h)) _ hvC (hdec _ hvC (hs0 v h1 h))
        rwa [hvi] at this
      · exact h1) hΛ hC0 hy₀ hC2
    (fun i hi => by
      obtain ⟨v, hv, rfl, -⟩ := mA i hi
      exact ⟨mem_Ico.1 (hIco' v (hA v hv).1 (hA v hv).2.1), hparA v hv⟩)
    (fun i hi => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
      refine ⟨mem_image_of_mem _ (hD v hv).1, fun w h1 h2 e => ?_⟩
      simp only [hpar] at e
      split_ifs at e with h
      · obtain ⟨hwC, -⟩ := hs1 w h
        exact (hD v hv).2 _ hwC (hs0 w h1 h) (hidx _ (hin _ hwC (hs0 w h1 h)) v (hA v (hD v hv).1).1 e)
      · have := mem_Ico.1 (hIco v (hA v (hD v hv).1).1 (hA v (hD v hv).1).2.1); omega)
    (fun i hi i' hi' => by
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hi'
      simp only [(hs2 v (hA v (hD v hv).1).1).2, (hs2 w (hA w (hD w hw).1).1).2]
      exact fun h => by rw [hDi v hv w hw h])
    (fun i hi => by
      obtain ⟨v, hv, rfl, e⟩ := mA i hi; simp only [e, mD v hv]; exact h0 v hv)
    (fun i hi => by
      obtain ⟨v, hv, rfl, e⟩ := mA i hi; simp only [e, mD v hv]; exact hres v hv)
    (fun i hi i' hi' hne hDD a b => by
      obtain ⟨v, hv, e1, e⟩ := mA i hi
      obtain ⟨v', hv', e1', e'⟩ := mA i' hi'
      simp only [← e1, ← e1', mD v hv, mD v' hv'] at hDD
      simp only [e, e']
      exact hsep v hv v' hv' (fun h => hne (by rw [← e1, ← e1', h])) hDD a b)
  dsimp only at f2 f3 f5 f6
  -- all labels and lengths, then only those of `C`
  have hsub : A.image idx ⊆ Ico 1 s := fun i hi => by
    obtain ⟨v, hv, rfl, -⟩ := mA i hi; exact hIco' v (hA v hv).1 (hA v hv).2.1
  have b1 : ∑ i ∈ Ico 1 s, ({(f i).natAbs} : Multiset ℕ) = ∑ i ∈ Ico 1 s, {(f i - f (par i)).natAbs} := by
    rw [val_map_sum, val_map_sum] at f5
    rw [← sum_sdiff hsub, ← sum_sdiff hsub (f := fun i => ({(f i - f (par i)).natAbs} : Multiset ℕ)), f5]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨v, hv, rfl, -⟩ := mA i hi
    rw [hparA v hv, f1, sub_zero]
  have hc1 : 1 ≤ C.card := card_pos.2 ⟨z, hz⟩
  have b2 : ∑ i ∈ Ico 1 C.card, ({(f i).natAbs} : Multiset ℕ) = ∑ i ∈ Ico 1 C.card, {(f i - f (par i)).natAbs} := by
    rw [← sum_Ico_consecutive _ hc1 hs, ← sum_Ico_consecutive (fun i => ({(f i - f (par i)).natAbs} : Multiset ℕ)) hc1 hs] at b1
    have : ∑ i ∈ Ico C.card s, ({(f i).natAbs} : Multiset ℕ) = ∑ i ∈ Ico C.card s, {(f i - f (par i)).natAbs} :=
      sum_congr rfl fun i hi => by
        rw [hpar, if_neg (not_lt.2 (mem_Ico.1 hi).1), f1, sub_zero]
    rw [this] at b1
    exact add_right_cancel b1
  have himg : (C.erase z).image idx = Ico 1 C.card := by
    ext i
    simp only [mem_image, mem_erase]
    constructor
    · rintro ⟨v, ⟨hvz, hvC⟩, rfl⟩
      exact hIco v hvC hvz
    · intro hi
      obtain ⟨h1, h2⟩ := mem_Ico.1 hi
      exact ⟨s' i, ⟨hs0 i h1 h2, (hs1 i h2).1⟩, (hs1 i h2).2⟩
  have hinj : Set.InjOn idx (C.erase z : Finset V) := fun v hv w hw h => hidx v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) h
  refine ⟨fun v => f (idx v), ⟨hz, by simp [hidxz, f1], fun v hv hvz => (f3 _ (hIco' v hv hvz)).1, fun v hv w hw e => ?_, ?_⟩,
    fun v hv => ?_, fun v hv => ?_, fun v hv hvz hvA r hr => f6 _ (hIco' v hv hvz) (fun h => hvA (by
      obtain ⟨w, hw, e⟩ := mem_image.1 h; exact hidx w (hA w hw).1 v hv e ▸ hw)) r hr⟩
  · by_cases hvz : v = z <;> by_cases hwz : w = z
    · rw [hvz, hwz]
    · rw [hvz, hidxz, f1, abs_zero] at e
      exact absurd (abs_eq_zero.1 e.symm) (f3 _ (hIco' w hw hwz)).1
    · rw [hwz, hidxz, f1, abs_zero] at e
      exact absurd (abs_eq_zero.1 e) (f3 _ (hIco' v hv hvz)).1
    · exact hidx v hv w hw (f4 _ (hIco' v hv hvz) _ (hIco' w hw hwz) e)
  · rw [← himg, sum_image hinj, sum_image hinj, ← val_map_sum, ← val_map_sum] at b2
    have := congrArg (Multiset.map fun n : ℕ => (n : ℤ)) b2
    rw [Multiset.map_map, Multiset.map_map] at this
    refine (Multiset.map_congr rfl fun v _ => ?_).trans (this.trans (Multiset.map_congr rfl fun v hv => ?_))
    · simp only [Function.comp_apply, Int.natCast_natAbs]
    · have hvC := mem_of_mem_erase (mem_def.2 hv)
      simp only [Function.comp_apply, Int.natCast_natAbs]
      rw [hpar, if_pos (hs2 v hvC).1, (hs2 v hvC).2]
  · show f (idx v) = f₀ v
    rw [f2 _ (mem_image_of_mem _ hv), (hs2 v (hA v hv).1).2]
  · by_cases hvz : v = z
    · simp only [hvz, hidxz, f1, abs_zero]
      exact ⟨by positivity, hC0⟩
    · exact (f3 _ (hIco' v hv hvz)).2

end LargeTrees.ManyLeaves
