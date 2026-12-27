import LargeTrees.ManyLeaves.Indexed

/-!
# Orbit selection for the indexed sections (`degree.tex`)

A set `A` of representatives `0 < a < M/2`, closed under `a ↦ min (2a) (M - 2a)`, gives sections whose
ranks and lengths agree in total (`cls_balance`). `exists_orbits` finds such a set of almost any
prescribed size avoiding a symmetric, doubling-closed set `X` of residues modulo `L`.
-/

open Finset

namespace LargeTrees.ManyLeaves

theorem cls_balance (w M : ℕ) (hM : Odd M) (A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a ∧ 2 * a < M)
    (hcl : ∀ a ∈ A, (if 4 * a < M then 2 * a else M - 2 * a) ∈ A) :
    ∑ a ∈ A, cls w M (2 * (a : ℤ)) = ∑ a ∈ A, cls w M (a : ℤ) := by
  obtain ⟨m, rfl⟩ := hM
  have hinj : Set.InjOn (fun a => if 4 * a < 2 * m + 1 then 2 * a else 2 * m + 1 - 2 * a) A := by
    intro a ha b hb h
    have := hA a ha
    have := hA b hb
    simp only at h
    split_ifs at h <;> omega
  have him : A.image (fun a => if 4 * a < 2 * m + 1 then 2 * a else 2 * m + 1 - 2 * a) = A :=
    eq_of_subset_of_card_le (image_subset_iff.2 hcl) (card_image_of_injOn hinj).ge
  conv_rhs => rw [← him, sum_image hinj]
  refine sum_congr rfl fun a ha => ?_
  have := hA a ha
  split_ifs with h
  · push_cast; rfl
  · rw [Nat.cast_sub (by omega), ← cls_refl]; push_cast; rfl

/-- Each residue modulo `D` has `M / D` lifts below `M`. -/
theorem card_lifts {D M : ℕ} (hD : 0 < D) (hDM : D ∣ M) (S : Finset (ZMod D)) :
    #{z ∈ range M | ((z : ℕ) : ZMod D) ∈ S} = M / D * #S := by
  have : NeZero D := ⟨hD.ne'⟩
  rw [card_eq_sum_card_fiberwise (s := {z ∈ range M | ((z : ℕ) : ZMod D) ∈ S})
    (f := fun z : ℕ => (z : ZMod D)) (t := S) (fun z hz => (mem_filter.1 hz).2),
    sum_const_nat (m := M / D), mul_comm]
  intro s hs
  have h := Nat.count_modEq_card M hD s.val
  rw [Nat.count_eq_card_filter_range, Nat.mod_eq_zero_of_dvd hDM, if_neg (Nat.not_lt_zero _),
    add_zero] at h
  rw [← h, filter_filter]
  congr 1
  refine filter_congr fun z _ => ?_
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hs, h⟩⟩

/-- Representatives `0 < a < M / 2` of the residues in `S`. -/
def reps (M : ℕ) {D : ℕ} (S : Finset (ZMod D)) : Finset ℕ :=
  {a ∈ range M | 0 < a ∧ 2 * a < M ∧ (a : ZMod D) ∈ S}

theorem mem_reps {M D : ℕ} {S : Finset (ZMod D)} {a : ℕ} :
    a ∈ reps M S ↔ 0 < a ∧ 2 * a < M ∧ (a : ZMod D) ∈ S := by
  simp only [reps, mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

theorem cast_sub_dvd {D M a : ℕ} (hDM : D ∣ M) (ha : a ≤ M) : ((M - a : ℕ) : ZMod D) = -a := by
  rw [Nat.cast_sub ha, (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 hDM, zero_sub]

/-- `a ↦ M - a` pairs the nonzero lifts of a symmetric set. -/
theorem two_mul_card_reps {D M : ℕ} (hD : 0 < D) (hDM : D ∣ M) (hM : Odd M) (S : Finset (ZMod D))
    (hS : ∀ x ∈ S, -x ∈ S) :
    2 * #(reps M S) + (if (0 : ZMod D) ∈ S then 1 else 0) = M / D * #S := by
  obtain ⟨m, hm⟩ := hM
  have hhi : #((reps M S).image (M - ·)) = #(reps M S) :=
    card_image_of_injOn fun a ha b hb h => by
      have := mem_reps.1 ha
      have := mem_reps.1 hb
      omega
  have hdisj : Disjoint (reps M S) ((reps M S).image (M - ·)) := by
    refine disjoint_left.2 fun a ha hb => ?_
    obtain ⟨b, hb', rfl⟩ := mem_image.1 hb
    have := mem_reps.1 ha
    have := mem_reps.1 hb'
    omega
  have h0 : #(if (0 : ZMod D) ∈ S then {0} else ∅ : Finset ℕ) =
      if (0 : ZMod D) ∈ S then 1 else 0 := by split_ifs <;> rfl
  rw [← card_lifts hD hDM, ← h0, two_mul]
  nth_rw 2 [← hhi]
  rw [← card_union_of_disjoint hdisj, ← card_union_of_disjoint]
  · congr 1
    ext z
    simp only [mem_union, mem_image, mem_filter, mem_range, mem_reps]
    constructor
    · rintro ((h | ⟨a, ⟨h1, h2, h3⟩, rfl⟩) | h)
      · exact ⟨by omega, h.2.2⟩
      · exact ⟨by omega, by rw [cast_sub_dvd hDM (by omega)]; exact hS _ h3⟩
      · split_ifs at h with h0
        · rw [mem_singleton.1 h]; exact ⟨by omega, by simpa using h0⟩
        · simp at h
    · rintro ⟨h1, h2⟩
      rcases Nat.eq_zero_or_pos z with rfl | hz
      · right; rw [if_pos (by simpa using h2)]; simp
      · left
        by_cases h : 2 * z < M
        · exact Or.inl ⟨hz, h, h2⟩
        · exact Or.inr ⟨M - z, ⟨by omega, by omega, by
            rw [cast_sub_dvd hDM (by omega)]; exact hS _ h2⟩, by omega⟩
  · refine disjoint_left.2 fun a ha hb => ?_
    have ha0 : a = 0 := by split_ifs at hb <;> simp_all
    subst ha0
    rcases mem_union.1 ha with h | h
    · exact absurd (mem_reps.1 h).1 (lt_irrefl _)
    · obtain ⟨b, hb, h⟩ := mem_image.1 h
      have := mem_reps.1 hb
      omega

/-- `y = ± 2 ^ i x`. -/
def Orb {H : ℕ} (x y : ZMod H) : Prop := ∃ i : ℕ, y = 2 ^ i * x ∨ y = -(2 ^ i * x)

theorem Orb.trans {H : ℕ} {x y z : ZMod H} (h : Orb x y) (h' : Orb y z) : Orb x z := by
  obtain ⟨i, rfl | rfl⟩ := h <;> obtain ⟨j, rfl | rfl⟩ := h' <;> refine ⟨j + i, ?_⟩
  · left; ring
  · right; ring
  · right; ring
  · left; ring

open Classical in
/-- An orbit has at most `p * (M / H)` representatives. -/
theorem card_orb_le {H M p : ℕ} (hH : 0 < H) (hHM : H ∣ M) (hM : Odd M) (hp : 0 < p)
    (hpH : (2 : ZMod H) ^ p = 1) (x : ZMod H) (G : Finset ℕ) (hG : ∀ a ∈ G, 0 < a ∧ 2 * a < M) :
    #{b ∈ G | Orb x ((b : ℕ) : ZMod H)} ≤ p * (M / H) := by
  set S : Finset (ZMod H) :=
    (range p).image (fun i => 2 ^ i * x) ∪ (range p).image fun i => -(2 ^ i * x) with hSdef
  have hS : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    simp only [hSdef, mem_union, mem_image] at hy ⊢
    rcases hy with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact Or.inr ⟨i, hi, rfl⟩
    · exact Or.inl ⟨i, hi, (neg_neg _).symm⟩
  have hsub : ({b ∈ G | Orb x ((b : ℕ) : ZMod H)} : Finset ℕ) ⊆ reps M S := by
    intro b hb
    obtain ⟨hb, i, h⟩ := mem_filter.1 hb
    refine mem_reps.2 ⟨(hG b hb).1, (hG b hb).2, ?_⟩
    rw [pow_eq_pow_mod i hpH] at h
    simp only [hSdef, mem_union, mem_image]
    exact h.imp (fun h => ⟨i % p, mem_range.2 (Nat.mod_lt _ hp), h.symm⟩)
      fun h => ⟨i % p, mem_range.2 (Nat.mod_lt _ hp), h.symm⟩
  have hc : #S ≤ 2 * p := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := range p) (f := fun i => 2 ^ i * x)
    have h2 := card_image_le (s := range p) (f := fun i => -(2 ^ i * x))
    rw [card_range] at h1 h2
    omega
  have h1 := card_le_card hsub
  have h2 := two_mul_card_reps hH hHM hM S hS
  have h3 := Nat.mul_le_mul_left (M / H) hc
  have h4 : M / H * (2 * p) = 2 * (p * (M / H)) := by ring
  omega

theorem exists_orbits {L H M p : ℕ} (hL : 0 < L) (hLH : L ∣ H) (hHM : H ∣ M) (hM : Odd M) (hM0 : 0 < M)
    (hp : 0 < p) (hpH : (2 : ZMod H) ^ p = 1) (X : Finset (ZMod L)) (h0 : (0 : ZMod L) ∈ X)
    (h2 : ∀ x ∈ X, 2 * x ∈ X) (hn : ∀ x ∈ X, -x ∈ X) (r₀ : ℕ)
    (hr₀ : 2 * r₀ ≤ M / L * (L - X.card)) :
    ∃ A : Finset ℕ, (∀ a ∈ A, 0 < a ∧ 2 * a < M ∧ (a : ZMod L) ∉ X) ∧
      (∀ a ∈ A, (if 4 * a < M then 2 * a else M - 2 * a) ∈ A) ∧
      A.card ≤ r₀ ∧ r₀ ≤ A.card + p * (M / H) := by
  classical
  have : NeZero L := ⟨hL.ne'⟩
  have hH : 0 < H := Nat.pos_of_dvd_of_pos hHM hM0
  have hn' : ∀ x, -x ∈ X → x ∈ X := fun x hx => neg_neg x ▸ hn _ hx
  -- `2` is invertible modulo `L`, so `X` is also closed under halving
  have hpL : (2 : ZMod L) ^ p = 1 := by
    have := congrArg (ZMod.castHom hLH (ZMod L)) hpH
    rwa [map_pow, map_ofNat, map_one] at this
  have hpow : ∀ i : ℕ, ∀ x ∈ X, 2 ^ i * x ∈ X := fun i => by
    induction i with
    | zero => simp
    | succ i ih => exact fun x hx => by rw [pow_succ', mul_assoc]; exact h2 _ (ih x hx)
  have hhalf : ∀ x, 2 * x ∈ X → x ∈ X := fun x hx => by
    have := hpow (p - 1) _ hx
    rwa [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, hpL, one_mul] at this
  set G := reps M Xᶜ with hGdef
  have hG : ∀ a, a ∈ G ↔ 0 < a ∧ 2 * a < M ∧ (a : ZMod L) ∉ X := fun a => by
    rw [hGdef, mem_reps, mem_compl]
  have hGcard : r₀ ≤ #G := by
    have := two_mul_card_reps hL (hLH.trans hHM) hM Xᶜ fun x hx =>
      mem_compl.2 fun h => mem_compl.1 hx (hn' x h)
    rw [if_neg (by simpa using h0), card_compl, ZMod.card, ← hGdef] at this
    omega
  -- a largest union of orbits with at most `r₀` elements
  obtain ⟨A, hA, hmax⟩ := exists_max_image
    ({A ∈ G.powerset | (∀ a : ℕ, a ∈ A → ∀ b : ℕ, b ∈ G →
      Orb (a : ZMod H) (b : ZMod H) → b ∈ A) ∧ #A ≤ r₀}) card
    ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset] at hA hmax
  obtain ⟨hAG, hAcl, hAr⟩ := hA
  refine ⟨A, fun a ha => (hG a).1 (hAG ha), fun a ha => ?_, hAr, ?_⟩
  · obtain ⟨m, hm⟩ := hM
    obtain ⟨h1, h2', h3⟩ := (hG a).1 (hAG ha)
    refine hAcl a ha _ ((hG _).2 ?_) ⟨1, ?_⟩
    · split_ifs with h
      · exact ⟨by omega, by omega, fun h => h3 (hhalf _ (by simpa using h))⟩
      · refine ⟨by omega, by omega, fun h => h3 (hhalf _ (hn' _ ?_))⟩
        rw [cast_sub_dvd (hLH.trans hHM) h2'.le] at h
        simpa using h
    · split_ifs with h
      · left; push_cast; ring
      · right; rw [cast_sub_dvd hHM h2'.le]; push_cast; ring
  · by_contra! hlt
    obtain ⟨a, haG, haA⟩ := exists_mem_not_mem_of_card_lt_card (s := A) (t := G) (by omega)
    have hO := card_orb_le hH hHM hM hp hpH (a : ZMod H) G
      fun b hb => ⟨((hG b).1 hb).1, ((hG b).1 hb).2.1⟩
    have hU := card_union_le A {b ∈ G | Orb (a : ZMod H) ((b : ℕ) : ZMod H)}
    have hle := hmax (A ∪ {b ∈ G | Orb (a : ZMod H) ((b : ℕ) : ZMod H)})
      ⟨union_subset hAG (filter_subset _ _), fun c hc b hb hcb => ?_, by omega⟩
    · have haO : a ∈ ({b ∈ G | Orb (a : ZMod H) ((b : ℕ) : ZMod H)} : Finset ℕ) :=
        mem_filter.2 ⟨haG, 0, Or.inl (by simp)⟩
      have := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨subset_union_left (s₁ := A), fun h =>
        haA (h ▸ mem_union_right A haO)⟩)
      omega
    · rcases mem_union.1 hc with hc | hc
      · exact mem_union_left _ (hAcl c hc b hb hcb)
      · exact mem_union_right _ (mem_filter.2 ⟨hb, (mem_filter.1 hc).2.trans hcb⟩)

end LargeTrees.ManyLeaves
