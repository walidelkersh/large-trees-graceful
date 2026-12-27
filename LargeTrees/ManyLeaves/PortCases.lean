import LargeTrees.ManyLeaves.PortFinish

/-!
# The port cases (`ports.tex`, "Opening the two ports")

The tree is rooted at the second anchor `v`. `graceful_of_split` removes the first anchor `u` and at
most two further vertices `S`; `graceful_of_sections` goes through the cases: adjacent anchors,
distance at least three, distance two with a third neighbour of the middle vertex, distance two with an
arm at `u`.
-/

open Finset RandomTree LargeTrees.BoundedSkeleton

namespace LargeTrees.ManyLeaves

/-- Parameters of the two-anchor construction. -/
structure PortParams {L : ℕ} (n M w r P W s : ℕ) (R Z : Finset (ZMod L)) (a : ℕ → ℕ) : Prop where
  hL : 0 < L
  hLM : L ∣ M
  hM : Odd M
  hw : Even w
  hw5 : 5 ≤ w
  hR : ∀ V S : ZMod L, ∃ Y : ZMod L,
    Y ∈ R ∧ V + 2 * S - Y ∈ R ∧ V + 2 * S - 2 * Y ∈ R ∧ S - Y ∈ R ∧ V + S - Y ∈ R
  hRZ : Disjoint R Z
  hRn : ∀ z ∈ R, -z ∈ R
  hZ2 : ∀ z ∈ Z, 2 * z ∈ Z
  hZn : ∀ z ∈ Z, -z ∈ Z
  h0R : 0 ∉ R
  h0Z : 0 ∉ Z
  ha : ∀ i < r, 0 < a i ∧ 2 * a i < M ∧ (a i : ZMod L) ∈ Z
  hainj : ∀ i < r, ∀ i' < r, a i = a i' → i = i'
  hcls : ∑ i ∈ range r, cls w M (a i) = ∑ i ∈ range r, cls w M (2 * (a i : ℤ))
  hPL : 4 * L ∣ P
  hW : L * (1000 * (s + 6 * r + 1)) ≤ W
  hWs : 16 * L * (256 * s + 1032) ≤ W
  hWP : 8 * W < P
  hU : (w + 9) * M + L * (400 * (r + 1)) + 2 * W ≤ P
  hc : 2 * W + L * (400 * (r + 1)) ≤ (w + 1) * M
  hPn : P + 2 * W < n

theorem exists_key {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v) :
    ∃ κ : Fin n → ℕ, Function.Injective κ ∧ ∀ x, x ≠ v → κ (T₀.p x) < κ x := by
  refine ⟨fun x => n * Prune.rank G v x + x.val, fun x z e => ?_, fun x hx => ?_⟩
  · have e' : n * Prune.rank G v x + x.val = n * Prune.rank G v z + z.val := e
    have := congrArg (· % n) e'
    simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt z.isLt] at this
    exact Fin.ext this
  · have h1 := Nat.mul_le_mul_left n (Nat.succ_le_of_lt (T₀.decrease x hx))
    have h2 := (T₀.p x).isLt
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at h1
    show n * Prune.rank G v (T₀.p x) + (T₀.p x).val < n * Prune.rank G v x + x.val
    omega

set_option maxHeartbeats 1000000 in
theorem graceful_of_split {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v)
    (u : Fin n) (huv : u ≠ v) (C S T : Finset (Fin n)) (tag : Fin n) (xl : ℕ → Fin n → ℕ)
    (hu : u ∈ C) (hv : v ∈ C) (hcl : ∀ x, T₀.p x ∈ C)
    (heven : ∀ x ∈ C, x ≠ u → x ≠ v → Even (demand T₀.p C x))
    (hSC : S ⊆ C) (huS : u ∉ S) (hvS : v ∉ S) (hSc : S.card ≤ 2)
    (htag : tag ∈ C ∧ tag ≠ u ∧ tag ∉ S) (htagv : tag = v → S = ∅ ∧ T = ∅)
    (hT : ∀ x ∈ T, x = tag) (hord : ∀ x ∈ S, tag ∈ T ∨ tag = T₀.p x)
    {L M w r P W s : ℕ} {R Z : Finset (ZMod L)} {a : ℕ → ℕ} (h : PortParams n M w r P W s R Z a)
    (y : ℕ → ℕ → Fin n)
    (hy : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ≠ u ∧ y i k ∉ S ∧ y i k ≠ tag ∧ y i k ≠ v ∧
      demand T₀.p C (y i k) = 0)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20,
      y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → T₀.p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x, x ≠ v → T₀.p x = y i k → x = y i (k + 1))
    (hX : ∀ t, 0 < t → 4 * t < P → xl t u = 0 ∧ Set.InjOn (xl t) (insert u S : Finset (Fin n)) ∧
      ∀ x ∈ S, xl t x = P + t ∨ (tag ∈ T ∧ xl t x + t = P))
    (hpar : ∀ x ∈ C, x ≠ v → x ≠ u → x ∉ S → x ∉ T → T₀.p x ∈ S → ∀ t, xl t (T₀.p x) = P + t)
    (hbal : ∀ t, 0 < t → 4 * t < P → ∀ φ : Fin n → ℕ, φ v = P → (tag ≠ v → φ tag = t) →
      (∀ x ∈ insert u S, φ x = xl t x) →
      ∑ x ∈ insert u S ∪ T, ({len s(φ x, φ (T₀.p x))} : Multiset ℕ) =
        {P} + ∑ x ∈ S, {φ x} + ∑ x ∈ T, {φ x})
    (hs : C.card ≤ s + r * (2 * w + 18)) {J : ℕ} (hJ : 1 ≤ J)
    (havg : ∑ x ∈ C.erase u, demand T₀.p C x + J * (2 * (s + 6 * r) + 1) ≤ J * demand T₀.p C v)
    (hdv : 2 * (s + 6 * r) + 1 ≤ demand T₀.p C v)
    (hslack : ∑ x ∈ C.erase u, demand T₀.p C x + 20 * (J + 1) ^ 3 *
      (4 * L * (256 * s + 1032) + (3 * (s + 6 * r) + 4) + L) ≤
        (L - R.card - Z.card) * (P / L)) : Graceful G := by
  classical
  obtain ⟨κ, hκ, hκp⟩ := exists_key T₀
  have hTv : ∀ x ∈ T, x ≠ v := fun x hx e => by
    have := (htagv ((hT x hx).symm.trans e)).2
    rw [this] at hx; exact not_mem_empty x hx
  have hins : insert u S ⊆ C := insert_subset hu hSC
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = C \ insert u S := ⟨_, rfl⟩
  have m₁ : ∀ x, x ∈ C₁ ↔ x ∈ C ∧ x ≠ u ∧ x ∉ S := fun x => by
    rw [hC₁, mem_sdiff, mem_insert, not_or]
  have hCC : C \ C₁ = insert u S := by rw [hC₁, sdiff_sdiff_eq_self hins]
  have hv₁ : v ∈ C₁ := (m₁ v).2 ⟨hv, huv.symm, hvS⟩
  have htag₁ : tag ∈ C₁ := (m₁ tag).2 htag
  obtain ⟨p₁, p1, p2, p3, p4⟩ : ∃ p₁ : Fin n → Fin n, (∀ x ∈ T, p₁ x = v) ∧
      (∀ x, x ∉ T → T₀.p x = u → p₁ x = v) ∧ (∀ x, x ∉ T → T₀.p x ∈ S → p₁ x = tag) ∧
      ∀ x, x ∉ T → T₀.p x ≠ u → T₀.p x ∉ S → p₁ x = T₀.p x := by
    refine ⟨fun x => if x ∈ T then v else if T₀.p x = u then v else if T₀.p x ∈ S then tag else T₀.p x,
      fun x hx => if_pos hx, fun x hx e => ?_, fun x hx e => ?_, fun x hx e e' => ?_⟩
    · simp only; rw [if_neg hx, if_pos e]
    · simp only; rw [if_neg hx, if_neg fun e' : T₀.p x = u => huS (e' ▸ e), if_pos e]
    · simp only; rw [if_neg hx, if_neg e, if_neg e']
  have yT : ∀ i < r, ∀ k < 2 * w + 20, y i k ∉ T := fun i hi k hk e =>
    (hy i hi k hk).2.2.2.1 (hT _ e)
  refine graceful_of_port T₀ u huv C C₁ T p₁ tag xl hu (fun e => ((m₁ u).1 e).2.1 rfl) hv₁
    (fun x hx => ((m₁ x).1 hx).1) hcl heven ?_ (fun x hx hxv => ?_)
    (fun x => if x = v then 0 else if x ∈ T then 1 else κ x + 2) (fun x hx z hz e => ?_)
    (fun x hx hxv => ?_) h.hL h.hLM h.hM h.hw h.hw5 R Z h.hR h.hRZ h.hRn h.hZ2 h.hZn h.h0R h.h0Z a
    h.ha h.hainj h.hcls y (fun i hi k hk => ?_) hyinj (fun i hi k hk => ?_)
    (fun i hi k hk x hx hxv e => ?_) (fun i hi k hk => (hy i hi k hk).2.2.2.2.2)
    (fun i hi k hk => (hy i hi k hk).2.2.2.1)
    (fun x hx => ⟨hT x hx, hT x hx ▸ htag₁, hTv x hx, p1 x hx⟩) (fun t h1 h2 => ?_)
    (fun x hx hxv hxT => ?_) (fun t h1 h2 φ f1 f2 f3 => ?_)
    ((card_le_card fun x hx => ((m₁ x).1 hx).1).trans hs) h.hPL h.hW h.hWs h.hWP h.hU h.hc h.hPn hJ
    havg hdv hslack
  · rw [hCC, card_insert_of_not_mem huS]; omega
  · by_cases hxT : x ∈ T
    · rw [p1 x hxT]; exact hv₁
    by_cases h1 : T₀.p x = u
    · rw [p2 x hxT h1]; exact hv₁
    by_cases h2 : T₀.p x ∈ S
    · rw [p3 x hxT h2]; exact htag₁
    · rw [p4 x hxT h1 h2]; exact (m₁ _).2 ⟨hcl x, h1, h2⟩
  · simp only at e
    by_cases h1 : x = v <;> by_cases h2 : z = v
    · rw [h1, h2]
    · rw [if_pos h1, if_neg h2] at e; split_ifs at e
    · rw [if_neg h1, if_pos h2] at e; split_ifs at e
    · rw [if_neg h1, if_neg h2] at e
      by_cases h3 : x ∈ T <;> by_cases h4 : z ∈ T
      · rw [hT x h3, hT z h4]
      · rw [if_pos h3, if_neg h4] at e; omega
      · rw [if_neg h3, if_pos h4] at e; omega
      · rw [if_neg h3, if_neg h4] at e; exact hκ (by omega)
  · simp only
    rw [if_neg hxv]
    by_cases hxT : x ∈ T
    · rw [p1 x hxT, if_pos rfl, if_pos hxT]; exact Nat.zero_lt_one
    rw [if_neg hxT]
    have hκx := hκp x hxv
    by_cases h1 : T₀.p x = u
    · rw [p2 x hxT h1, if_pos rfl]; omega
    by_cases h2 : T₀.p x ∈ S
    · rw [p3 x hxT h2]
      rcases hord _ h2 with h3 | h3
      · split_ifs <;> omega
      · have := hκp _ (fun e => hvS (e ▸ h2) : T₀.p x ≠ v)
        rw [← h3] at this
        split_ifs <;> omega
    · rw [p4 x hxT h1 h2]
      split_ifs <;> omega
  · obtain ⟨h1, h2, h3, -, h4, -⟩ := hy i hi k hk
    exact ⟨(m₁ _).2 ⟨h1, h2, h3⟩, h4⟩
  · obtain ⟨-, h2, h3, -, -, -⟩ := hy i hi k (by omega)
    rw [p4 _ (yT i hi _ hk) (by rw [hch i hi k hk]; exact h2) (by rw [hch i hi k hk]; exact h3),
      hch i hi k hk]
  · obtain ⟨-, -, -, h4, h5, -⟩ := hy i hi k (by omega)
    by_cases hxT : x ∈ T
    · rw [p1 x hxT] at e; exact absurd e.symm h5
    by_cases h1 : T₀.p x = u
    · rw [p2 x hxT h1] at e; exact absurd e.symm h5
    by_cases h2 : T₀.p x ∈ S
    · rw [p3 x hxT h2] at e; exact absurd e.symm h4
    · rw [p4 x hxT h1 h2] at e; exact hbare i hi k hk x hxv e
  · obtain ⟨a1, a2, a3⟩ := hX t h1 h2
    rw [hCC]
    refine ⟨a1, a2, fun x hx hxu => ?_⟩
    have hxS := (mem_insert.1 hx).resolve_left hxu
    exact ⟨htag₁, fun e => by rw [(htagv e).1] at hxS; exact not_mem_empty x hxS, a3 x hxS⟩
  · obtain ⟨h1, h2, h3⟩ := (m₁ x).1 hx
    by_cases h4 : T₀.p x = u
    · exact Or.inr (Or.inl ⟨h4, p2 x hxT h4⟩)
    by_cases h5 : T₀.p x ∈ S
    · refine Or.inr (Or.inr ⟨?_, h4, p3 x hxT h5, hpar x h1 hxv h2 h3 hxT h5⟩)
      rw [hCC]; exact mem_insert_of_mem h5
    · exact Or.inl ⟨(m₁ _).2 ⟨hcl x, h4, h5⟩, p4 x hxT h4 h5⟩
  · rw [hCC] at f3 ⊢
    rw [erase_insert huS]
    exact hbal t h1 h2 φ f1 (f2 htag₁) f3

set_option maxHeartbeats 1000000 in
theorem graceful_of_sections {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n} (T₀ : Prune.Rooted G v)
    (u : Fin n) (huv : u ≠ v) (C X : Finset (Fin n)) (hu : u ∈ C) (hv : v ∈ C)
    (hcl : ∀ x, T₀.p x ∈ C) (heven : ∀ x ∈ C, x ≠ u → x ≠ v → Even (demand T₀.p C x))
    (huX : u ∈ X) (hwX : T₀.p u ∈ X) (hzX : T₀.p (T₀.p u) ∈ X)
    (hcase : T₀.p u = v ∨ T₀.p (T₀.p u) ≠ v ∨ (∃ x ∈ C, x ∈ X ∧ x ≠ u ∧ T₀.p x = T₀.p u) ∨
      ((∀ x ∈ C, T₀.p x = T₀.p u → x = u) ∧
        ∃ x y₀, y₀ ∈ C ∧ x ∈ X ∧ y₀ ∈ X ∧ x ≠ v ∧ y₀ ≠ v ∧ T₀.p x = u ∧ T₀.p y₀ = x))
    {L M w r P W s : ℕ} {R Z : Finset (ZMod L)} {a : ℕ → ℕ} (h : PortParams n M w r P W s R Z a)
    (y : ℕ → ℕ → Fin n)
    (hy : ∀ i < r, ∀ k < 2 * w + 20, y i k ∈ C ∧ y i k ∉ X ∧ y i k ≠ v ∧ demand T₀.p C (y i k) = 0)
    (hyinj : ∀ i < r, ∀ k < 2 * w + 20, ∀ i' < r, ∀ k' < 2 * w + 20,
      y i k = y i' k' → i = i' ∧ k = k')
    (hch : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → T₀.p (y i (k + 1)) = y i k)
    (hbare : ∀ i < r, ∀ k, k + 1 < 2 * w + 20 → ∀ x, x ≠ v → T₀.p x = y i k → x = y i (k + 1))
    (hs : C.card ≤ s + r * (2 * w + 18)) {J : ℕ} (hJ : 1 ≤ J)
    (havg : ∑ x ∈ C.erase u, demand T₀.p C x + J * (2 * (s + 6 * r) + 1) ≤ J * demand T₀.p C v)
    (hdv : 2 * (s + 6 * r) + 1 ≤ demand T₀.p C v)
    (hslack : ∑ x ∈ C.erase u, demand T₀.p C x + 20 * (J + 1) ^ 3 *
      (4 * L * (256 * s + 1032) + (3 * (s + 6 * r) + 4) + L) ≤
        (L - R.card - Z.card) * (P / L)) : Graceful G := by
  classical
  obtain ⟨κ, hκ, hκp⟩ := exists_key T₀
  have yX : ∀ x ∈ X, ∀ i < r, ∀ k < 2 * w + 20, y i k ≠ x := fun x hx i hi k hk e =>
    (hy i hi k hk).2.1 (e ▸ hx)
  have nep : ∀ x, x ≠ v → T₀.p x ≠ x := fun x hx e => by
    have := hκp x hx; rw [e] at this; omega
  have nepp : ∀ x, x ≠ v → T₀.p x ≠ v → T₀.p (T₀.p x) ≠ x := fun x hx hx' e => by
    have h1 := hκp x hx
    have h2 := hκp _ hx'
    rw [e] at h2; omega
  by_cases hA : T₀.p u = v
  · -- adjacent anchors
    refine graceful_of_split T₀ u huv C ∅ ∅ v (fun _ _ => 0) hu hv hcl heven (empty_subset _)
      (not_mem_empty _) (not_mem_empty _) (by simp) ⟨hv, huv.symm, not_mem_empty _⟩
      (fun _ => ⟨rfl, rfl⟩) (by simp) (by simp) h y (fun i hi k hk => ?_) hyinj hch hbare
      (fun t _ _ => ⟨rfl, by simp, by simp⟩) (by simp) (fun t _ _ φ f1 _ f3 => ?_) hs hJ havg hdv hslack
    · obtain ⟨h1, h2, h3, h4⟩ := hy i hi k hk
      exact ⟨h1, yX u huX i hi k hk, not_mem_empty _, h3, h3, h4⟩
    · have f4 : φ u = 0 := f3 u (mem_insert_self _ _)
      simp only [LawfulSingleton.insert_empty_eq, union_empty, sum_singleton, sum_empty, add_zero]
      rw [hA, f1, f4, len_mk]; congr 1; omega
  have hw_u : T₀.p u ≠ u := nep u huv
  have hz_u : T₀.p (T₀.p u) ≠ u := nepp u huv hA
  have hz_w : T₀.p (T₀.p u) ≠ T₀.p u := nep _ hA
  have hS1 : ∀ x ∈ ({T₀.p u} : Finset (Fin n)), x = T₀.p u := fun x hx => mem_singleton.1 hx
  by_cases hB : T₀.p (T₀.p u) ≠ v
  · -- distance at least three
    refine graceful_of_split T₀ u huv C {T₀.p u} ∅ (T₀.p (T₀.p u))
      (fun t x => if x = u then 0 else P + t) hu hv hcl heven
      (singleton_subset_iff.2 (hcl u)) (fun e => hw_u (mem_singleton.1 e).symm)
      (fun e => hA (mem_singleton.1 e).symm) (by simp)
      ⟨hcl _, hz_u, fun e => hz_w (mem_singleton.1 e)⟩ (fun e => absurd e hB) (by simp)
      (fun x hx => Or.inr (by rw [hS1 x hx])) h y (fun i hi k hk => ?_) hyinj hch hbare
      (fun t h1 h2 => ⟨if_pos rfl, ?_, fun x hx => Or.inl ?_⟩) (fun x _ hxv _ _ _ hp t => ?_)
      (fun t h1 h2 φ f1 f2 f3 => ?_) hs hJ havg hdv hslack
    · obtain ⟨h1, h2, h3, h4⟩ := hy i hi k hk
      exact ⟨h1, yX u huX i hi k hk, fun e => yX _ hwX i hi k hk (mem_singleton.1 e),
        yX _ hzX i hi k hk, h3, h4⟩
    · intro x hx z hz e
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
      simp only at e
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · rw [hx, hz]
      · rw [if_pos hx, if_neg (by rw [hz]; exact hw_u)] at e; omega
      · rw [if_neg (by rw [hx]; exact hw_u), if_pos hz] at e; omega
      · rw [hx, hz]
    · simp only; rw [hS1 x hx, if_neg hw_u]
    · simp only; rw [hS1 _ hp, if_neg hw_u]
    · have e1 : φ u = 0 := (f3 u (mem_insert_self _ _)).trans (if_pos rfl)
      have e2 : φ (T₀.p u) = P + t :=
        (f3 _ (mem_insert_of_mem (mem_singleton_self _))).trans (if_neg hw_u)
      have e3 := f2 hB
      rw [union_empty, sum_insert (fun e => hw_u (mem_singleton.1 e).symm), sum_singleton,
        sum_singleton, sum_empty, add_zero, e1, e2, e3, len_mk, len_mk, add_comm]
      congr 2 <;> omega
  rw [not_not] at hB
  have hcase' := (hcase.resolve_left hA).resolve_left (not_not.2 hB)
  rcases hcase' with ⟨x, hxC, hxX, hxu, hpx⟩ | ⟨hbw, x, y₀, hyC, hxX, hyX, hxv, hyv, hpx, hpy⟩
  · -- distance two, `x` a third neighbour of the middle vertex
    have hxv : x ≠ v := fun e => by rw [e, T₀.top] at hpx; exact hA hpx.symm
    have hxw : x ≠ T₀.p u := fun e => nep x hxv (hpx.trans e.symm)
    refine graceful_of_split T₀ u huv C {T₀.p u} {x} x
      (fun t z => if z = u then 0 else P + t) hu hv hcl heven
      (singleton_subset_iff.2 (hcl u)) (fun e => hw_u (mem_singleton.1 e).symm)
      (fun e => hA (mem_singleton.1 e).symm) (by simp)
      ⟨hxC, hxu, fun e => hxw (mem_singleton.1 e)⟩ (fun e => absurd e hxv) (by simp)
      (fun _ _ => Or.inl (mem_singleton_self _)) h y (fun i hi k hk => ?_) hyinj hch hbare
      (fun t h1 h2 => ⟨if_pos rfl, ?_, fun z hz => Or.inl ?_⟩) (fun z _ _ _ _ _ hp t => ?_)
      (fun t h1 h2 φ f1 f2 f3 => ?_) hs hJ havg hdv hslack
    · obtain ⟨h1, h2, h3, h4⟩ := hy i hi k hk
      exact ⟨h1, yX u huX i hi k hk, fun e => yX _ hwX i hi k hk (mem_singleton.1 e),
        yX _ hxX i hi k hk, h3, h4⟩
    · intro x hx z hz e
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hz
      simp only at e
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · rw [hx, hz]
      · rw [if_pos hx, if_neg (by rw [hz]; exact hw_u)] at e; omega
      · rw [if_neg (by rw [hx]; exact hw_u), if_pos hz] at e; omega
      · rw [hx, hz]
    · simp only; rw [hS1 z hz, if_neg hw_u]
    · simp only; rw [hS1 _ hp, if_neg hw_u]
    · have e1 : φ u = 0 := (f3 u (mem_insert_self _ _)).trans (if_pos rfl)
      have e2 : φ (T₀.p u) = P + t :=
        (f3 _ (mem_insert_of_mem (mem_singleton_self _))).trans (if_neg hw_u)
      have e3 := f2 hxv
      rw [sum_union, sum_insert (fun e => hw_u (mem_singleton.1 e).symm)]
      · simp only [sum_singleton]
        rw [hpx, hB, e1, e2, e3, f1, len_mk, len_mk, len_mk,
          show 0 - (P + t) + (P + t - 0) = P + t by omega, show P + t - P + (P - (P + t)) = t by omega,
          show t - (P + t) + (P + t - t) = P by omega]
        abel
      · rw [disjoint_singleton_right, mem_insert, mem_singleton, not_or]; exact ⟨hxu, hxw⟩
  · -- distance two, bare middle vertex, arm `u, x, y₀`
    have hxC : x ∈ C := hpy ▸ hcl y₀
    have hxu : x ≠ u := fun e => nep x hxv (by rw [hpx, e])
    have hyx : y₀ ≠ x := fun e => nep y₀ hyv (hpy.trans e.symm)
    have hyu : y₀ ≠ u := fun e => nepp y₀ hyv (by rw [hpy]; exact hxv) (by rw [hpy, hpx, e])
    have hxw : x ≠ T₀.p u := fun e => hz_u (by rw [← e, hpx])
    have hyw : y₀ ≠ T₀.p u := fun e => hxv (by rw [← hpy, e, hB])
    have mS : ∀ z, z ∈ ({T₀.p u, x} : Finset (Fin n)) ↔ z = T₀.p u ∨ z = x := fun z => by simp
    refine graceful_of_split T₀ u huv C {T₀.p u, x} {y₀} y₀
      (fun t z => if z = u then 0 else if z = x then P + t else P - t) hu hv hcl heven
      (fun z hz => by rcases (mS z).1 hz with e | e <;> rw [e]; exacts [hcl u, hxC])
      (fun e => by rcases (mS u).1 e with e | e; exacts [hw_u e.symm, hxu e.symm])
      (fun e => by rcases (mS v).1 e with e | e; exacts [hA e.symm, hxv e.symm]) card_le_two
      ⟨hyC, hyu, fun e => by rcases (mS y₀).1 e with e | e; exacts [hyw e, hyx e]⟩
      (fun e => absurd e hyv) (by simp)
      (fun _ _ => Or.inl (mem_singleton_self _)) h y (fun i hi k hk => ?_) hyinj hch hbare
      (fun t h1 h2 => ⟨if_pos rfl, ?_, fun z hz => ?_⟩) (fun z hzC _ hzu _ _ hp t => ?_)
      (fun t h1 h2 φ f1 f2 f3 => ?_) hs hJ havg hdv hslack
    · obtain ⟨h1, h2, h3, h4⟩ := hy i hi k hk
      exact ⟨h1, yX u huX i hi k hk, fun e => by
        rcases (mS _).1 e with e | e; exacts [yX _ hwX i hi k hk e, yX _ hxX i hi k hk e],
        yX _ hyX i hi k hk, h3, h4⟩
    · intro a ha b hb e
      rw [mem_coe, mem_insert, mS] at ha hb
      simp only at e
      rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] at e ⊢ <;>
        simp only [if_true, if_neg hw_u, if_neg hxu, if_neg hxw.symm] at e <;> omega
    · rcases (mS z).1 hz with e | e
      · refine Or.inr ⟨mem_singleton_self _, ?_⟩
        simp only; rw [e, if_neg hw_u, if_neg hxw.symm]; omega
      · left; simp [e, hxu]
    · rcases (mS _).1 hp with e | e
      · exact absurd (hbw z hzC e) hzu
      · simp [e, hxu]
    · have e1 : φ u = 0 := (f3 u (mem_insert_self _ _)).trans (if_pos rfl)
      have e2 : φ (T₀.p u) = P - t := by
        rw [f3 _ (mem_insert_of_mem ((mS _).2 (Or.inl rfl)))]
        simp only; rw [if_neg hw_u, if_neg hxw.symm]
      have e4 : φ x = P + t := by
        rw [f3 _ (mem_insert_of_mem ((mS _).2 (Or.inr rfl)))]
        simp [hxu]
      have e3 := f2 hyv
      rw [sum_union, sum_insert, sum_pair hxw.symm, sum_pair hxw.symm]
      · simp only [sum_singleton]
        rw [hpy, hpx, hB, e1, e2, e3, e4, f1, len_mk, len_mk, len_mk, len_mk,
          show 0 - (P - t) + (P - t - 0) = P - t by omega, show P - t - P + (P - (P - t)) = t by omega,
          show P + t - 0 + (0 - (P + t)) = P + t by omega, show t - (P + t) + (P + t - t) = P by omega]
        abel
      · rw [mS, not_or]; exact ⟨hw_u.symm, hxu.symm⟩
      · rw [disjoint_singleton_right, mem_insert, mS, not_or, not_or]; exact ⟨hyu, hyw, hyx⟩

end LargeTrees.ManyLeaves
