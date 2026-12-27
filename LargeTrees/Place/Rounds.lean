import LargeTrees.Place.SealedGrowth

/-!
# Rounds of generators

In round `h` generators are added until their piles sum to `N h`; their labels lie in the window `O h`. The next generator always has the largest free pile,
so the closure takes no more than the generators (`St.pick`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune Function
open scoped Classical

variable {m : ℕ} {G : SimpleGraph (Fin (m+1))} {A : Finset (Fin (m+1))} {π : Fin (m+1) → ℕ} {Md : Fin (m+1) → Finset (Fin (m+1))}

/-- State: `g` generators with total pile `Σ`, all free piles at most `P`. -/
structure St (G : SimpleGraph (Fin (m+1))) (A : Finset (Fin (m+1))) (π : Fin (m+1) → ℕ) (g S P : ℕ) (X : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) : Prop where
  sealed : Sealed G X
  ne : X.Nonempty
  valid : Valid G X f
  edges : 2*X.card ≤ (internal G X).card + 2*g
  mass : ∑ v ∈ A ∩ X, π v + P * (2*g - X.card) ≤ 2*S
  top : ∀ v ∈ A, v ∉ X → π v ≤ P

variable {g S P : ℕ} {X : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)}

theorem St.pick (ht : G.IsTree) (h : St G A π g S P X f) (hA : ∃ v ∈ A, v ∉ X) {O : Finset (Fin (m+1))} (hO : 10*g + 1 ≤ O.card) (hMd : ∀ v, 2 ≤ G.degree v → 10*(g+1) + 1 ≤ (Md v).card) :
    ∃ w X' f', w ∈ A ∧ w ∉ X ∧ w ∈ X' ∧ X ⊆ X' ∧ St G A π (g+1) (S + π w) (π w) X' f' ∧ (∀ v ∈ X, f' v = f v) ∧ f' w ∈ O ∧ ∀ v ∈ X', v ∉ X → v ≠ w → f' v ∈ Md v := by
  obtain ⟨v, hv, hvX⟩ := hA
  obtain ⟨w, hw, hmax⟩ := exists_max_image (A \ X) π ⟨v, mem_sdiff.2 ⟨hv, hvX⟩⟩
  obtain ⟨hwA, hwX⟩ := mem_sdiff.1 hw
  obtain ⟨X', f', k1, k2, k3, k4, k5, k6, k7, k8⟩ := grow_one ht h.sealed h.ne h.valid h.edges hwX hO hMd
  refine ⟨w, X', f', hwA, hwX, k2, k1, ⟨k3, h.ne.mono k1, k4, k5, ?_, fun u hu hu' => hmax u (mem_sdiff.2 ⟨hu, fun h1 => hu' (k1 h1)⟩)⟩, k6, k7, k8⟩
  have h1 : ∑ u ∈ A ∩ X', π u ≤ ∑ u ∈ A ∩ X, π u + (X'.card - X.card) * π w := by
    have h2 : A ∩ X' = (A ∩ X) ∪ (A ∩ (X' \ X)) := by
      ext u
      simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨h3, h4⟩; by_cases h5 : u ∈ X; exact .inl ⟨h3, h5⟩; exact .inr ⟨h3, h4, h5⟩
      · rintro (⟨h3, h4⟩ | ⟨h3, h4, _⟩); exact ⟨h3, k1 h4⟩; exact ⟨h3, h4⟩
    rw [h2, sum_union (disjoint_left.2 fun u h3 h4 => (mem_sdiff.1 (mem_inter.1 h4).2).2 (mem_inter.1 h3).2)]
    refine Nat.add_le_add_left ((sum_le_card_nsmul _ _ (π w) fun u hu => ?_).trans ?_) _
    · obtain ⟨h3, h4⟩ := mem_inter.1 hu
      exact hmax u (mem_sdiff.2 ⟨h3, (mem_sdiff.1 h4).2⟩)
    · rw [smul_eq_mul, ← card_sdiff k1]
      exact Nat.mul_le_mul_right _ (card_le_card inter_subset_right)
  have h2 := gen_card ht k5
  have h3 := gen_card ht h.edges
  have h4 := card_le_card k1
  have h5 := h.mass
  have h6 : π w * (2*g - X.card) ≤ P * (2*g - X.card) := Nat.mul_le_mul_right _ (h.top w hwA hwX)
  have h7 : (X'.card - X.card) * π w + π w * (2*(g+1) - X'.card) = π w * (2*g - X.card) + 2 * π w := by
    rw [mul_comm, ← mul_add, show X'.card - X.card + (2*(g+1) - X'.card) = (2*g - X.card) + 2 by omega]; ring
  omega

/-- **One round.** -/
theorem St.round (ht : G.IsTree) {X₀ : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)} {g₀ S₀ P₀ l₁ N gm Pm : ℕ} {O : Finset (Fin (m+1))} (h₀ : St G A π g₀ S₀ P₀ X₀ f₀)
    (hl : 1 ≤ l₁) (hπ : ∀ v ∈ A, l₁ ≤ π v ∧ π v ≤ Pm) (hN : N ≤ l₁ * (gm - g₀ - 1)) (hg : g₀ + 1 ≤ gm) (hA : 2*(S₀ + N) < ∑ v ∈ A, π v) (hO : 10*gm + 1 ≤ O.card) (hMd : ∀ v, 2 ≤ G.degree v → 10*(gm+1) + 1 ≤ (Md v).card) :
    ∃ X f B P, X₀ ⊆ X ∧ (∀ v ∈ X₀, f v = f₀ v) ∧ B ⊆ A ∩ X ∧ Disjoint B X₀ ∧ (∀ v ∈ B, f v ∈ O) ∧ (∀ v ∈ X, v ∉ X₀ → v ∉ B → f v ∈ Md v) ∧
      St G A π (g₀ + B.card) (S₀ + ∑ v ∈ B, π v) P X f ∧ N ≤ ∑ v ∈ B, π v ∧ ∑ v ∈ B, π v ≤ N + Pm ∧ g₀ + B.card ≤ gm := by
  suffices ∀ (n : ℕ) (X : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) (B : Finset (Fin (m+1))) (P : ℕ), N - ∑ v ∈ B, π v = n → X₀ ⊆ X → (∀ v ∈ X₀, f v = f₀ v) → B ⊆ A ∩ X → Disjoint B X₀ →
      (∀ v ∈ B, f v ∈ O) → (∀ v ∈ X, v ∉ X₀ → v ∉ B → f v ∈ Md v) → St G A π (g₀ + B.card) (S₀ + ∑ v ∈ B, π v) P X f → ∑ v ∈ B, π v ≤ N + Pm → g₀ + B.card ≤ gm →
      ∃ X f B P, X₀ ⊆ X ∧ (∀ v ∈ X₀, f v = f₀ v) ∧ B ⊆ A ∩ X ∧ Disjoint B X₀ ∧ (∀ v ∈ B, f v ∈ O) ∧ (∀ v ∈ X, v ∉ X₀ → v ∉ B → f v ∈ Md v) ∧
        St G A π (g₀ + B.card) (S₀ + ∑ v ∈ B, π v) P X f ∧ N ≤ ∑ v ∈ B, π v ∧ ∑ v ∈ B, π v ≤ N + Pm ∧ g₀ + B.card ≤ gm from
    this _ X₀ f₀ ∅ P₀ rfl Subset.rfl (fun _ _ => rfl) (empty_subset _) (disjoint_empty_left _) (fun v hv => absurd hv (not_mem_empty v)) (fun v h1 h2 => absurd h1 h2)
      (by rw [card_empty, sum_empty]; exact h₀) (by rw [sum_empty]; exact Nat.zero_le _) (by rw [card_empty]; omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X f B P hn h1 h2 h3 h4 h5 h6 h7 h8 h9
    by_cases hd : N ≤ ∑ v ∈ B, π v
    · exact ⟨X, f, B, P, h1, h2, h3, h4, h5, h6, h7, hd, h8, h9⟩
    have hB : l₁ * B.card ≤ ∑ v ∈ B, π v := by
      rw [mul_comm]; exact card_nsmul_le_sum B π l₁ fun v hv => (hπ v (mem_inter.1 (h3 hv)).1).1
    have hBc : B.card < gm - g₀ - 1 := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hB (lt_of_lt_of_le (Nat.lt_of_not_le hd) hN))
    have hfree : ∃ v ∈ A, v ∉ X := by
      refine Classical.byContradiction fun h10 => ?_
      push_neg at h10
      have h11 := h7.mass
      rw [inter_eq_left.2 h10] at h11
      omega
    obtain ⟨w, X', f', k1, k2, k3, k4, k5, k6, k7, k8⟩ := h7.pick ht hfree (O:=O) (Md:=Md) (by omega) fun v hv => by have := hMd v hv; omega
    have hwB : w ∉ B := fun h => k2 (mem_inter.1 (h3 h)).2
    have hw := hπ w k1
    have hsum : ∑ v ∈ insert w B, π v = ∑ v ∈ B, π v + π w := by rw [sum_insert hwB, add_comm]
    have hcard : (insert w B).card = B.card + 1 := card_insert_of_not_mem hwB
    refine ih (N - ∑ v ∈ insert w B, π v) (by omega) X' f' (insert w B) (π w) rfl (h1.trans k4) (fun v hv => by rw [k6 v (h1 hv), h2 v hv]) ?_ ?_ ?_ ?_ ?_ (by omega) (by omega)
    · exact insert_subset (mem_inter.2 ⟨k1, k3⟩) fun v hv => mem_inter.2 ⟨(mem_inter.1 (h3 hv)).1, k4 (mem_inter.1 (h3 hv)).2⟩
    · exact disjoint_insert_left.2 ⟨fun h => k2 (h1 h), h4⟩
    · intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · exact k7
      · rw [k6 v (mem_inter.1 (h3 hv)).2]; exact h5 v hv
    · intro v hv hv0 hvB
      rw [mem_insert, not_or] at hvB
      by_cases hvX : v ∈ X
      · rw [k6 v hvX]; exact h6 v hvX hv0 hvB.2
      · exact k8 v hv hvX hvB.1
    · rw [hsum, hcard, ← add_assoc, ← add_assoc]; exact k5

/-- **All rounds**, from a given state. `gm h` bounds the number of generators after `h` rounds. -/
theorem rounds (ht : G.IsTree) {l₁ Pm : ℕ} (hl : 1 ≤ l₁) (hπ : ∀ v ∈ A, l₁ ≤ π v ∧ π v ≤ Pm) {X₀ : Finset (Fin (m+1))} {f₀ : Fin (m+1) → Fin (m+1)} {g₀ S₀ P₀ : ℕ} (h₀ : St G A π g₀ S₀ P₀ X₀ f₀)
    (k : ℕ) {N gm : ℕ → ℕ} {O : ℕ → Finset (Fin (m+1))}
    (hg0 : g₀ ≤ gm 0) (hg : ∀ h < k, N h + l₁ ≤ l₁ * (gm (h+1) - gm h)) (hO : ∀ h < k, 10 * gm (h+1) + 1 ≤ (O h).card) (hMd : ∀ h ≤ k, ∀ v, 2 ≤ G.degree v → 10*(gm h + 1) + 1 ≤ (Md v).card)
    (hA : 2 * (S₀ + ∑ h ∈ range k, (N h + Pm)) < ∑ v ∈ A, π v) :
    ∃ X f g S P, ∃ B : ℕ → Finset (Fin (m+1)), St G A π g S P X f ∧ g ≤ gm k ∧ S ≤ S₀ + ∑ h ∈ range k, (N h + Pm) ∧ X₀ ⊆ X ∧ (∀ v ∈ X₀, f v = f₀ v) ∧
      (∀ h < k, B h ⊆ A ∩ X ∧ N h ≤ ∑ v ∈ B h, π v ∧ (∀ v ∈ B h, f v ∈ O h) ∧ Disjoint (B h) X₀) ∧ (∀ h < k, ∀ h' < k, h ≠ h' → Disjoint (B h) (B h')) ∧
      ∀ v ∈ X, v ∉ X₀ → (∀ h < k, v ∉ B h) → f v ∈ Md v := by
  induction k with
  | zero =>
    refine ⟨X₀, f₀, g₀, S₀, P₀, fun _ => ∅, h₀, hg0, ?_, Subset.rfl, fun _ _ => rfl, fun h hh => absurd hh (Nat.not_lt_zero _), fun h hh => absurd hh (Nat.not_lt_zero _), fun v hv hv' => absurd hv hv'⟩
    rw [range_zero, sum_empty, add_zero]
  | succ k ih =>
    rw [sum_range_succ] at hA
    obtain ⟨X₁, f₁, g₁, S₁, P₁, B₀, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih (fun h hh => hg h (by omega)) (fun h hh => hO h (by omega)) (fun h hh => hMd h (by omega)) (by omega)
    have b1 := hg k (Nat.lt_succ_self k)
    have b2 : gm k + 1 ≤ gm (k+1) := by
      have h1 : gm (k+1) - gm k ≠ 0 := fun h1 => by rw [h1, mul_zero] at b1; omega
      omega
    have b3 : N k ≤ l₁ * (gm (k+1) - g₁ - 1) := by
      have h1 : l₁ * (gm (k+1) - gm k) = l₁ * (gm (k+1) - gm k - 1) + l₁ := by
        obtain ⟨d, hd⟩ : ∃ d, gm (k+1) - gm k = d + 1 := ⟨gm (k+1) - gm k - 1, by omega⟩
        rw [hd, Nat.add_sub_cancel]; ring
      have h2 : l₁ * (gm (k+1) - gm k - 1) ≤ l₁ * (gm (k+1) - g₁ - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    obtain ⟨X, f, B, P, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := a1.round (Md:=Md) (N:=N k) (gm:=gm (k+1)) (O:=O k) ht hl hπ b3 (by omega) (by omega) (hO k (Nat.lt_succ_self k)) (hMd (k+1) le_rfl)
    have hold {h} (hh : h < k) : update B₀ k B h = B₀ h := update_of_ne (by omega) _ _
    have hBX {h} (hh : h < k) {v} (hv : v ∈ B₀ h) : v ∈ X₁ := (mem_inter.1 ((a6 h hh).1 hv)).2
    refine ⟨X, f, _, _, P, update B₀ k B, c7, c10, by rw [sum_range_succ]; omega, a4.trans c1, fun v hv => by rw [c2 v (a4 hv)]; exact a5 v hv, fun h hh => ?_, fun h hh h' hh' hne => ?_, fun v hv hv0 hvB => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl
      · rw [hold hh]
        obtain ⟨d1, d2, d3, d4⟩ := a6 h hh
        exact ⟨fun v hv => mem_inter.2 ⟨(mem_inter.1 (d1 hv)).1, c1 (hBX hh hv)⟩, d2, fun v hv => by rw [c2 v (hBX hh hv)]; exact d3 v hv, d4⟩
      · rw [update_self]
        exact ⟨c3, c8, c5, disjoint_left.2 fun v h1 h2 => disjoint_left.1 c4 h1 (a4 h2)⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh with hh | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hh' with hh' | rfl
      · rw [hold hh, hold hh']; exact a7 h hh h' hh' hne
      · rw [hold hh, update_self]; exact disjoint_left.2 fun v h1 h2 => disjoint_left.1 c4 h2 (hBX hh h1)
      · rw [hold hh', update_self]; exact disjoint_left.2 fun v h1 h2 => disjoint_left.1 c4 h1 (hBX hh' h2)
      · exact absurd rfl hne
    · have hvB' : v ∉ B := by have := hvB k (Nat.lt_succ_self k); rwa [update_self] at this
      by_cases hvX : v ∈ X₁
      · rw [c2 v hvX]
        exact a8 v hvX hv0 fun h hh => by have := hvB h (by omega); rwa [hold hh] at this
      · exact c6 v hv hvX hvB'

/-- **The initial state**: a path `u, w, x` and a further vertex `v`, with labels `0, m, e, m - e`. -/
theorem init_state (ht : G.IsTree) {Pm e : ℕ} (hπ : ∀ v ∈ A, π v ≤ Pm) (he : 1 ≤ e) (hm : 3*e < m) {u w x v : Fin (m+1)} (uw : G.Adj u w) (wx : G.Adj w x) (hux : u ≠ x)
    (hvu : v ≠ u) (hvw : v ≠ w) (hvx : v ≠ x) (nu : ¬ G.Adj v u) (hMd : ∀ v, 2 ≤ G.degree v → 31 ≤ (Md v).card) :
    ∃ X f, St G A π 3 (3*Pm) Pm X f ∧ {u, w, x, v} ⊆ X ∧ (f u).val = 0 ∧ (f w).val = m ∧ (f x).val = e ∧ (f v).val = m - e ∧
      ∀ y ∈ X, y ≠ u → y ≠ w → y ≠ x → y ≠ v → f y ∈ Md y := by
  have huw := uw.ne
  have hwx := wx.ne
  -- the labelling of the four vertices
  let f₀ : Fin (m+1) → Fin (m+1) := fun y => if y = u then 0 else if y = w then ⟨m, by omega⟩ else if y = x then ⟨e, by omega⟩ else ⟨m - e, by omega⟩
  have fu : f₀ u = 0 := if_pos rfl
  have fw : f₀ w = ⟨m, by omega⟩ := (if_neg huw.symm).trans (if_pos rfl)
  have fx : f₀ x = ⟨e, by omega⟩ := (if_neg hux.symm).trans ((if_neg hwx.symm).trans (if_pos rfl))
  have fv : f₀ v = ⟨m - e, by omega⟩ := (if_neg hvu).trans ((if_neg hvw).trans (if_neg hvx))
  let T : Finset (Fin (m+1)) := {u, w, x}
  have hvT : v ∉ T := by simp [T, hvu, hvw, hvx]
  have cT : T.card = 3 := by
    rw [card_insert_of_not_mem (by simp [huw, hux]), card_insert_of_not_mem (by simpa using hwx), card_singleton]
  have hin : ({s(u, w), s(w, x)} : Finset (Sym2 (Fin (m+1)))) ⊆ internal G T := by
    intro a ha
    rcases mem_insert.1 ha with rfl | ha
    · exact mem_inter.2 ⟨by simpa using uw, by simp [T]⟩
    · rw [mem_singleton.1 ha]; exact mem_inter.2 ⟨by simpa using wx, by simp [T]⟩
  have c2 : ({s(u, w), s(w, x)} : Finset (Sym2 (Fin (m+1)))).card = 2 := card_pair (by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw h1
    · exact hux h1)
  have iT : (internal G T).card = 2 := le_antisymm (by have := internal_le (X:=T) ht ⟨u, by simp [T]⟩; omega) (c2.ge.trans (card_le_card hin))
  have eT : internal G T = {s(u, w), s(w, x)} := (eq_of_subset_of_card_le hin (by rw [iT, c2])).symm
  have sT : Sealed G T := fun y hy => by
    have h1 := internal_le (X:=insert y T) ht (insert_nonempty _ _)
    rw [internal_add hy, card_insert_of_not_mem hy] at h1
    omega
  -- the four labels are valid
  have hU : T ∪ {v} = insert v T := by rw [union_comm]; rfl
  have pv : previous G T v ⊆ {w, x} := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_inter.1 hy
    have h2 : G.Adj v y := by simpa using h2
    rcases mem_insert.1 h1 with rfl | h1
    · exact absurd h2 nu
    rcases mem_insert.1 h1 with rfl | h1
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem h1
  have hval : Valid G (T ∪ {v}) f₀ := by
    rw [hU]
    constructor
    · have key : ∀ y ∈ insert v T, (y = u ∧ (f₀ y).val = 0) ∨ (y = w ∧ (f₀ y).val = m) ∨ (y = x ∧ (f₀ y).val = e) ∨ (y = v ∧ (f₀ y).val = m - e) := fun y hy => by
        rcases mem_insert.1 hy with rfl | hy
        · exact .inr (.inr (.inr ⟨rfl, by rw [fv]⟩))
        rcases mem_insert.1 hy with rfl | hy
        · exact .inl ⟨rfl, by rw [fu]; rfl⟩
        rcases mem_insert.1 hy with rfl | hy
        · exact .inr (.inl ⟨rfl, by rw [fw]⟩)
        · rw [mem_singleton.1 hy]; exact .inr (.inr (.inl ⟨rfl, by rw [fx]⟩))
      intro a ha b hb hab
      have hab := congrArg Fin.val hab
      rcases key a ha with ⟨ha, h1⟩ | ⟨ha, h1⟩ | ⟨ha, h1⟩ | ⟨ha, h1⟩ <;> rcases key b hb with ⟨hb, h2⟩ | ⟨hb, h2⟩ | ⟨hb, h2⟩ | ⟨hb, h2⟩ <;>
        first | exact ha.trans hb.symm | (exfalso; omega)
    · have key : ∀ a ∈ internal G (insert v T), (a = s(u, w) ∧ partialLength f₀ a = m) ∨ (a = s(w, x) ∧ partialLength f₀ a = m - e) ∨ (a = s(v, w) ∧ partialLength f₀ a = e) ∨ (a = s(v, x) ∧ partialLength f₀ a = m - 2*e) := fun a ha => by
        rcases old_or_new ha with ha | ⟨i, hi, rfl⟩
        · rw [eT] at ha
          rcases mem_insert.1 ha with rfl | ha
          · refine .inl ⟨rfl, ?_⟩
            show distLabel (f₀ u) (f₀ w) = m
            rw [fu, fw]; unfold distLabel; simp
          · rw [mem_singleton.1 ha]
            refine .inr (.inl ⟨rfl, ?_⟩)
            show distLabel (f₀ w) (f₀ x) = m - e
            rw [fw, fx]; unfold distLabel; dsimp only; omega
        · rcases mem_insert.1 (pv hi) with rfl | hi
          · refine .inr (.inr (.inl ⟨rfl, ?_⟩))
            show distLabel (f₀ v) (f₀ i) = e
            rw [fw, fv]; unfold distLabel; dsimp only; omega
          · rw [mem_singleton.1 hi]
            refine .inr (.inr (.inr ⟨rfl, ?_⟩))
            show distLabel (f₀ v) (f₀ x) = m - 2*e
            rw [fx, fv]; unfold distLabel; dsimp only; omega
      intro a ha b hb hab
      rcases key a ha with ⟨ha, h1⟩ | ⟨ha, h1⟩ | ⟨ha, h1⟩ | ⟨ha, h1⟩ <;> rcases key b hb with ⟨hb, h2⟩ | ⟨hb, h2⟩ | ⟨hb, h2⟩ | ⟨hb, h2⟩ <;> first | exact ha.trans hb.symm | (exfalso; omega)
  have c4 : (T ∪ {v}).card = 4 := by rw [hU, card_insert_of_not_mem hvT, cT]
  have hed : 2*(T ∪ {v}).card ≤ (internal G (T ∪ {v})).card + 2*3 := by
    rw [c4]
    have h1 : (internal G T).card ≤ (internal G (T ∪ {v})).card := card_le_card (internal_mono G subset_union_left)
    omega
  obtain ⟨X, f, k1, k2, k3, k4, k5, k6⟩ := win_close ht sT (g:=3) (Md:=Md) hMd _ {v} f₀ rfl (singleton_nonempty _) (disjoint_singleton_right.2 hvT) (by rw [card_singleton]; omega) hval hed
  have hm4 {y} (hy : y ∈ ({u, w, x, v} : Finset (Fin (m+1)))) : y ∈ T ∪ {v} := by
    simp only [T, mem_insert, mem_singleton, mem_union] at hy ⊢; tauto
  have h6 := gen_card ht k4
  refine ⟨X, f, ⟨k2, ⟨u, k1 (hm4 (by simp))⟩, k3, k4, ?_, fun y hy _ => hπ y hy⟩, fun y hy => k1 (hm4 hy), ?_, ?_, ?_, ?_, fun y hy y1 y2 y3 y4 => k6 y hy ?_⟩
  · have h7 : ∑ y ∈ A ∩ X, π y ≤ X.card * Pm := (sum_le_card_nsmul _ _ Pm fun y hy => hπ y (mem_inter.1 hy).1).trans (Nat.mul_le_mul_right _ (card_le_card inter_subset_right))
    have h8 : X.card * Pm + Pm * (2*3 - X.card) = Pm * 6 := by rw [mul_comm, ← mul_add]; congr 1; omega
    omega
  · rw [k5 u (hm4 (by simp)), fu]; rfl
  · rw [k5 w (hm4 (by simp)), fw]
  · rw [k5 x (hm4 (by simp)), fx]
  · rw [k5 v (hm4 (by simp)), fv]
  · simp only [T, mem_insert, mem_singleton, mem_union]; tauto

end LargeTrees.Place
