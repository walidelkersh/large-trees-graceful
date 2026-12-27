import LargeTrees.LeafParents.CommonPart

/-!
# Tools for the two starts

Sorted rays and the growth of supplier labels (`label_rate`), labels on a given sealed set (`exists_lab`), rooms as unions of
classes of a cut (`Rms`), and tilted pairs (`tilts_kon`, `tilts_leaf`).
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function LargeTrees.Struct Filter
open scoped Classical

theorem exists_sorted {α : Type} [Nonempty α] (S : Finset α) (key : α → ℕ) : ∃ g : ℕ → α, (∀ i < S.card, g i ∈ S) ∧
    (∀ i < S.card, ∀ j < S.card, g i = g j → i = j) ∧ (∀ i j, i ≤ j → j < S.card → key (g i) ≤ key (g j)) ∧
    ∀ a ∈ S, ∃ i < S.card, g i = a := by
  let φ : Fin S.card → α := fun i => (S.equivFin.symm i).1
  let σ := Tuple.sort fun i => key (φ i)
  let g : ℕ → α := fun i => if h : i < S.card then φ (σ ⟨i, h⟩) else Classical.arbitrary α
  have hg {i} (h : i < S.card) : g i = φ (σ ⟨i, h⟩) := by simp only [g]; rw [dif_pos h]
  refine ⟨g, fun i h => ?_, fun i hi j hj h => ?_, fun i j hij hj => ?_, fun a ha => ?_⟩
  · rw [hg h]; exact (S.equivFin.symm _).2
  · rw [hg hi, hg hj] at h
    have h1 := σ.injective (S.equivFin.symm.injective (Subtype.ext h))
    exact congrArg Fin.val h1
  · rw [hg (hij.trans_lt hj), hg hj]
    exact Tuple.monotone_sort (fun i => key (φ i)) (show (⟨i, _⟩ : Fin S.card) ≤ ⟨j, hj⟩ from hij)
  · refine ⟨(σ.symm (S.equivFin ⟨a, ha⟩)).val, (σ.symm _).isLt, ?_⟩
    rw [hg (σ.symm _).isLt]
    simp [φ]

/-- Every supplier has many rays, so labels grow slowly along the sorted rays. -/
theorem label_rate {α β : Type} {S : Finset α} {s : α → β} {lab : β → ℕ} {Sp : Finset β} {σ : ℕ → β} {c h N : ℕ} {g : ℕ → α}
    (g1 : ∀ i < S.card, g i ∈ S) (g3 : ∀ i j, i ≤ j → j < S.card → lab (s (g i)) ≤ lab (s (g j)))
    (g4 : ∀ a ∈ S, ∃ i < S.card, g i = a) (hs : ∀ k ∈ S, s k ∈ Sp) (hN : ∀ τ ∈ Sp, N ≤ (S.filter fun k => s k = τ).card)
    (σ1 : ∀ i < Sp.card, σ i ∈ Sp) (σ2 : ∀ i < Sp.card, ∀ j < Sp.card, σ i = σ j → i = j) (σ3 : ∀ a ∈ Sp, ∃ i < Sp.card, σ i = a)
    (hσ : ∀ i < Sp.card, lab (σ i) ≤ c*(h+i)) {s₀ : β} (hs₀ : s₀ ∈ Sp) (h0 : lab s₀ = 0) (hNc : 1000*(c*(h+1)) ≤ N) :
    ∀ y < S.card, 1000*lab (s (g y)) ≤ y := by
  intro y hy
  obtain ⟨x, hx⟩ : ∃ x, x = lab (s (g y)) := ⟨_, rfl⟩
  rw [← hx]
  rcases Nat.eq_zero_or_pos x with h1 | h1
  · omega
  let P := Sp.filter fun τ => lab τ < x
  have p1 : 1 ≤ P.card := card_pos.2 ⟨s₀, mem_filter.2 ⟨hs₀, by omega⟩⟩
  have p2 : P.card*N ≤ y := by
    have h2 : (S.filter fun k => s k ∈ P).card ≤ y := by
      have h3 : (S.filter fun k => s k ∈ P) ⊆ (range y).image g := fun k hk => by
        obtain ⟨h3, h4⟩ := mem_filter.1 hk
        obtain ⟨i, hi, rfl⟩ := g4 k h3
        refine mem_image_of_mem _ (mem_range.2 (not_le.1 fun h5 => ?_))
        have h6 := g3 y i h5 hi
        have h7 := (mem_filter.1 h4).2
        omega
      exact (card_le_card h3).trans (card_image_le.trans (card_range y).le)
    refine le_trans ?_ h2
    have h5 := card_eq_sum_card_fiberwise (f:=s) (s:=S.filter fun k => s k ∈ P) (t:=P) fun k hk => mem_coe.2 (mem_filter.1 (mem_coe.1 hk)).2
    rw [h5, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun τ hτ => (hN τ (mem_filter.1 hτ).1).trans (card_le_card fun k hk => ?_)
    obtain ⟨h3, h4⟩ := mem_filter.1 hk
    exact mem_filter.2 ⟨mem_filter.2 ⟨h3, by rw [h4]; exact hτ⟩, h4⟩
  have p3 : x ≤ c*(h+P.card) := by
    refine Classical.byContradiction fun h2 => ?_
    have h2 := not_le.1 h2
    obtain ⟨i, hi, h3⟩ := σ3 _ (hs _ (g1 y hy))
    have h4 := hσ i hi
    rw [h3, ← hx] at h4
    have h5 : P.card < i := by
      by_contra h5
      have := Nat.mul_le_mul_left c (Nat.add_le_add_left (not_lt.1 h5) h)
      omega
    have h6 : (range (P.card+1)).image σ ⊆ P := fun τ hτ => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hτ
      have ha := mem_range.1 ha
      have h7 := hσ a (by omega)
      have h8 := Nat.mul_le_mul_left c (Nat.add_le_add_left (show a ≤ P.card by omega) h)
      exact mem_filter.2 ⟨σ1 a (by omega), by omega⟩
    have h7 := card_le_card h6
    rw [card_image_of_injOn fun a ha b hb hab => σ2 a (by have := mem_range.1 (mem_coe.1 ha); omega) b
      (by have := mem_range.1 (mem_coe.1 hb); omega) hab, card_range] at h7
    omega
  have p4 : h + P.card ≤ (h+1)*P.card := by nlinarith only [p1]
  have p5 := Nat.mul_le_mul_left c p4
  have p6 := Nat.mul_le_mul_left P.card hNc
  nlinarith only [p2, p3, p5, p6]

variable {m a H₀ : ℕ} {G : SimpleGraph (Fin (m+1))} {X X₁ : Finset (Fin (m+1))} {rep₁ : Fin (m+1) → Fin (m+1)} {L₁ : ℕ}

theorem valid_mono {X' : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)} (h : Valid G X' f) (hX : X ⊆ X') : Valid G X f :=
  ⟨h.inj.mono (coe_subset.2 hX), h.diff.mono (coe_subset.2 (internal_mono G hX))⟩

/-- Sealed superset. -/
theorem exists_closed (ht : G.IsTree) (A : Finset (Fin (m+1))) {k : ℕ} (hk : 1 ≤ k) (hA : A.card ≤ k) (hm : 9*(2*k+1) ≤ m) :
    ∃ X, A ⊆ X ∧ Sealed G X ∧ X.card ≤ 2*k := by
  obtain ⟨g, _, _, _, g4⟩ := exists_sorted A fun _ => 0
  obtain ⟨X, f, h1, _, h3, _, _, h4⟩ := exists_sealed ht (a:=1) le_rfl g hk (by omega)
  refine ⟨X, fun v hv => ?_, h1, h3⟩
  obtain ⟨i, hi, rfl⟩ := g4 v hv
  exact (h4 i (by omega)).1

/-- Labels on a set: zero at `s₀`, then the hubs, then the suppliers `Sp`. -/
theorem exists_lab (ht : G.IsTree) (ha : 1 ≤ a) {Sp : Finset (Fin (m+1))} {s₀ : Fin (m+1)} {hub : Fin H₀ → Fin (m+1)}
    {k : ℕ} (hk : H₀ + 1 + Sp.card + X.card ≤ k) (hm : 9*a*(2*k+1) ≤ m) : ∃ (f : Fin (m+1) → Fin (m+1)) (σ : ℕ → Fin (m+1)), Valid G X f ∧
      (f s₀).val = 0 ∧ (∀ v ∈ X, a ∣ (f v).val ∧ (f v).val ≤ 18*a*k) ∧ (∀ i, (f (hub i)).val ≤ 18*a*(H₀+1)) ∧ (∀ i < Sp.card, σ i ∈ Sp) ∧
      (∀ i < Sp.card, ∀ j < Sp.card, σ i = σ j → i = j) ∧ (∀ v ∈ Sp, ∃ i < Sp.card, σ i = v) ∧
      ∀ i < Sp.card, (f (σ i)).val ≤ 18*a*(H₀+2+i) := by
  obtain ⟨σ, s1, s2, _, s4⟩ := exists_sorted Sp fun _ => 0
  obtain ⟨ξ, _, _, _, x4⟩ := exists_sorted X fun _ => 0
  let w : ℕ → Fin (m+1) := fun j => if j = 0 then s₀ else if h : j-1 < H₀ then hub ⟨j-1, h⟩ else
    if j-1-H₀ < Sp.card then σ (j-1-H₀) else ξ (j-1-H₀-Sp.card)
  obtain ⟨X', f, _, h2, _, h4, h5, h6⟩ := exists_sealed ht ha w (k:=k) (by omega) hm
  have hX : X ⊆ X' := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := x4 v hv
    have h7 := (h6 (1+H₀+Sp.card+i) (by omega)).1
    have h8 : w (1+H₀+Sp.card+i) = ξ i := by
      simp only [w]
      rw [if_neg (by omega), dif_neg (by omega), if_neg (by omega)]
      congr 1; omega
    rwa [h8] at h7
  refine ⟨f, σ, valid_mono h2 hX, ?_, fun v hv => h5 v (hX hv), fun i => ?_, s1, s2, s4, fun i hi => ?_⟩
  · have : w 0 = s₀ := if_pos rfl
    rw [this] at h4; exact h4
  · have h7 := (h6 (i.val+1) (by omega)).2
    have h8 : w (i.val+1) = hub i := by
      simp only [w]
      rw [if_neg (by omega), dif_pos (by omega)]
      congr 1
    rw [h8] at h7
    exact h7.trans (Nat.mul_le_mul_left _ (by omega))
  · have h7 := (h6 (H₀+1+i) (by omega)).2
    have h8 : w (H₀+1+i) = σ i := by
      simp only [w]
      rw [if_neg (by omega), dif_neg (by omega), if_pos (by omega)]
      congr 1; omega
    rw [h8] at h7
    exact h7.trans (Nat.mul_le_mul_left _ (by omega))

/-- Union of classes. -/
def Rms (X₁ : Finset (Fin (m+1))) (rep₁ : Fin (m+1) → Fin (m+1)) (Kr : Finset (Fin (m+1))) : Finset (Fin (m+1)) :=
  univ.filter fun v => v ∉ X₁ ∧ rep₁ v ∈ Kr

theorem mem_rms {Kr : Finset (Fin (m+1))} {v : Fin (m+1)} : v ∈ Rms X₁ rep₁ Kr ↔ v ∉ X₁ ∧ rep₁ v ∈ Kr := by
  unfold Rms; simp only [mem_filter, mem_univ, true_and]

theorem rms_card (hc : Cut G X₁ L₁ rep₁) (Kr : Finset (Fin (m+1))) : (Rms X₁ rep₁ Kr).card ≤ Kr.card*L₁ := by
  have h1 : Rms X₁ rep₁ Kr ⊆ Kr.biUnion fun k => univ.filter fun v => v ∉ X₁ ∧ rep₁ v = k := fun v hv => by
    obtain ⟨h1, h2⟩ := mem_rms.1 hv
    exact mem_biUnion.2 ⟨_, h2, mem_filter.2 ⟨mem_univ _, h1, rfl⟩⟩
  exact (card_le_card h1).trans (card_biUnion_le_card_mul _ _ _ fun k _ => hc.size k)

theorem rms_out (hc : Cut G X₁ L₁ rep₁) {Kr : Finset (Fin (m+1))} {u v : Fin (m+1)} (hv : v ∈ Rms X₁ rep₁ Kr) (h : G.Adj v u) :
    u ∈ X₁ ∨ (u ∈ Rms X₁ rep₁ Kr ∧ rep₁ u = rep₁ v) := by
  obtain ⟨h1, h2⟩ := mem_rms.1 hv
  by_cases h3 : u ∈ X₁
  · exact .inl h3
  · have h4 := hc.same v h1 u h3 h
    exact .inr ⟨mem_rms.2 ⟨h3, h4 ▸ h2⟩, h4.symm⟩

theorem prev_pair (ht : G.IsTree) {W : Finset (Fin (m+1))} {a b v : Fin (m+1)} (hab : G.Adj a b) (hW : W ⊆ {a, b}) (hv : v ∉ W) :
    (previous G W v).card ≤ 1 := by
  by_cases h : v ∈ ({a, b} : Finset (Fin (m+1)))
  · refine (card_le_card inter_subset_left).trans ?_
    have h1 : W ⊆ ({a, b} : Finset (Fin (m+1))).erase v := fun u hu => mem_erase.2 ⟨fun h2 => hv (h2 ▸ hu), hW hu⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem h, card_pair hab.ne] at h2
    exact h2
  · refine prev_mono (B:={a, b}) (fun u hu _ => hW hu) (Sub.prev ht ?_ h)
    unfold Struct.Sub
    rw [card_pair hab.ne]
    have : 0 < (internal G {a, b}).card := card_pos.2 ⟨s(a, b), Fam.mem_internal.2 ⟨hab, by simp, by simp⟩⟩
    omega

theorem Tiles.Good.up {H w L L' r A₀ J₀ s₀ hm : ℕ} {Cx Tx V : Type} {R : Tiles m Cx Tx V} {E : Env m H} (h : R.Good E w L r A₀ J₀ s₀ hm)
    (hL : L ≤ L') (hr : (L'+1)^2 ≤ r) : R.Good E w L' r A₀ J₀ s₀ hm := { h with size := fun τ => (h.size τ).trans hL, hL := hr }

theorem len_small {f : Fin (m+1) → Fin (m+1)} {A : ℕ} (h : ∀ y ∈ X, (f y).val ≤ A) : ∀ d ∈ lengths G X f, d ≤ A := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := mem_image.1 hd
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨_, h1, h2⟩ := Fam.mem_internal.1 he
    have h1 := h i h1
    have h2 := h j h2
    show ((f i).val - ((f j).val : ℤ)).natAbs ≤ A
    omega

section tilts
variable {𝒰 : Ultrafilter ℕ} {M : ℕ → ℕ} {G : ∀ j, SimpleGraph (Fin (M j+1))} {HD : ∀ j, Finset (Fin (M j+1))}

/-- Tilted pairs from many contacts. -/
theorem tilts_kon (h : Tame 𝒰 M G HD) {C : ∀ j, Finset (Fin (M j+1))} (hC : ∀ j, C j ⊆ Kon (G j) (HD j)) {η : ℝ} (hη : 0 < η)
    (hCη : ∀ᶠ j in 𝒰, η*M j ≤ (C j).card) : Tilts 𝒰 M G HD := by
  refine ⟨η/2, by positivity, η/8, by positivity, ?_⟩
  filter_upwards [hCη] with j h1 X hX xs hc
  obtain ⟨D, d1, μ, d2, d3, d4⟩ := private_nbrs (h.tree j) (C:=C j \ X) xs fun v hv => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨_, _, ⟨s, hs, h3⟩, h4⟩ := mem_filter.1 (hC j h1)
    exact ⟨h2, ⟨s, hX hs, h3⟩, h4⟩
  have d5 : ((C j).card : ℝ) ≤ D.card + 4*X.card := by
    have h1 := card_le_card_sdiff_add_card (s:=C j) (t:=X)
    exact_mod_cast (by omega : (C j).card ≤ D.card + 4*X.card)
  refine ⟨D, μ, by linarith only [h1, d5, hc], fun v hv => ⟨(mem_sdiff.1 (d1 hv)).2, d4 v hv⟩, d3, .inl fun v hv => ?_⟩
  obtain ⟨_, _, ⟨s, hs, h3⟩, _⟩ := mem_filter.1 (hC j (mem_sdiff.1 (d1 hv)).1)
  exact ⟨s, hX hs, h3⟩

/-- Tilted pairs from leaf parents when there are few contacts. -/
theorem tilts_leaf (h : Tame 𝒰 M G HD) (hK : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in 𝒰, ((Kon (G j) (HD j)).card : ℝ) ≤ ε*M j) {ε : ℝ} (hε : 0 < ε)
    (hLP : ∀ᶠ j in 𝒰, ε*M j ≤ (LP (G j)).card) : Tilts 𝒰 M G HD := by
  obtain ⟨δ, δ0, h1⟩ := h.kon hK (show 0 < ε/4 by positivity)
  refine ⟨ε/2, by positivity, min δ (ε/4), by positivity, ?_⟩
  filter_upwards [h1, hLP, h.lim 2] with j h1 h2 h3 X hX xs hc
  have m0 := (h.mpos j).le
  have h4 := (h1 X hX (hc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) m0))).1
  have h5 := hc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) m0)
  have h6 : ((LP (G j)).card : ℝ) ≤ (LP (G j) ∩ Far (G j) X).card + X.card + (Kon (G j) X).card := by exact_mod_cast lp_far (h.tree j) h3 X
  have hl (v) : ∃ l, v ∈ LP (G j) → (G j).Adj v l ∧ (G j).degree l = 1 := by
    by_cases h1 : v ∈ LP (G j)
    · obtain ⟨l, h2⟩ := (mem_filter.1 h1).2
      exact ⟨l, fun _ => h2⟩
    · exact ⟨v, fun h2 => (h1 h2).elim⟩
  choose lf hlf using hl
  have key {v} (hv : v ∈ LP (G j) ∩ Far (G j) X) := hlf v (mem_inter.1 hv).1
  have far {v} (hv : v ∈ LP (G j) ∩ Far (G j) X) := (mem_filter.1 (mem_inter.1 hv).2).2
  refine ⟨LP (G j) ∩ Far (G j) X, lf, by linarith only [h2, h4, h5, h6], fun v hv => ⟨(far hv).1, fun h7 => (far hv).2 _ h7 (key hv).1, (key hv).1,
    fun y hy h7 => ?_⟩, fun u hu v hv he => ?_, .inr fun v hv => ⟨(far hv).2, lp_deg (h.tree j) h3 (mem_inter.1 hv).1, (key hv).2⟩⟩
  · exact (far hv).1 (leaf_only (key hv).1 (key hv).2 h7 ▸ hy)
  · have h7 := (key hu).1
    rw [he] at h7
    exact leaf_only (key hv).1 (key hv).2 h7.symm
end tilts

end LargeTrees.Place
