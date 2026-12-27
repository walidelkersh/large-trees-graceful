import LargeTrees.LongChains.Class3.PacketBounds
import LargeTrees.LongChains.Class3.TreeCounts
import LargeTrees.LongChains.Tree.PacketForest

/-!
# Class 4: units around the big vertices

`Y`: big vertices outside the start `A`; `x`: first site, in `A`; `Sp`: ends of the spikes. `Phi4`: the vertices outside `A` that become units of their own: `Y`, `Sp`, and all neighbours of `Y`, of the parents of `Y` and of `x`.
**`phi4_card`**: there are `O(m)` of them. **`phi4_tail`**, **`tail4`**: the bare path that leaves the start avoids them. **`units4`**: the split into units.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem sum_deg_le (hG : G.IsTree) (Z : Finset (Fin n)) : ∑ w ∈ Z, G.degree w ≤ 2*m G + 2*Z.card := by
  refine (sum_le_sum_of_subset (subset_union_right (s₁ := skel G))).trans ?_
  rw [← skel_degree_sum hG, ← union_sdiff_self_eq_union, sum_union disjoint_sdiff]
  refine add_le_add_left ?_ _
  have h5 : ∀ w ∈ Z \ skel G, G.degree w = 2 := fun w hw => by_contra fun h => (mem_sdiff.1 hw).2 (mem_filter.2 ⟨mem_univ _, h⟩)
  rw [sum_const_nat h5, mul_comm]
  exact Nat.mul_le_mul_left _ (card_le_card sdiff_subset)

/-- Big vertices, their parents outside the start, and the first site. -/
def Zed4 {z : Fin n} (R : Prune.Rooted G z) (A Y : Finset (Fin n)) (x : Fin n) : Finset (Fin n) := insert x (Y ∪ (Y.image R.p).filter (· ∉ A))
def Phi4 {z : Fin n} (R : Prune.Rooted G z) (A Y Sp : Finset (Fin n)) (x : Fin n) : Finset (Fin n) := (Y ∪ Sp ∪ (Zed4 R A Y x).biUnion fun w => G.neighborFinset w).filter (· ∉ A)

theorem phi4_card (hG : G.IsTree) {z : Fin n} (R : Prune.Rooted G z) (A Y Sp : Finset (Fin n)) (x : Fin n) : (Phi4 R A Y Sp x).card ≤ 2*m G + 5*Y.card + Sp.card + 2 := by
  have h1 : (Zed4 R A Y x).card ≤ 2*Y.card + 1 := by
    refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans ?_) 1)
    have := (card_filter_le (Y.image R.p) (· ∉ A)).trans card_image_le; omega
  have h2 : ((Zed4 R A Y x).biUnion fun w => G.neighborFinset w).card ≤ 2*m G + 2*(Zed4 R A Y x).card :=
    (card_biUnion_le.trans (sum_le_sum fun w _ => (G.card_neighborFinset_eq_degree w).le)).trans (sum_deg_le hG _)
  have h3 := (card_filter_le (Y ∪ Sp ∪ (Zed4 R A Y x).biUnion fun w => G.neighborFinset w) (· ∉ A)).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  unfold Phi4; omega

theorem mem_phi4 {z : Fin n} {R : Prune.Rooted G z} {A Y Sp : Finset (Fin n)} {x v : Fin n} : v ∈ Phi4 R A Y Sp x ↔ (v ∈ Y ∨ v ∈ Sp ∨ G.Adj x v ∨ (∃ y ∈ Y, G.Adj y v) ∨ ∃ y ∈ Y, R.p y ∉ A ∧ G.Adj (R.p y) v) ∧ v ∉ A := by
  unfold Phi4 Zed4
  rw [mem_filter, mem_union, mem_union, mem_biUnion]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ((h | h) | ⟨w, h, h'⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · have h' := (G.mem_neighborFinset _ _).1 h'
      rcases mem_insert.1 h with rfl | h
      · exact .inr (.inr (.inl h'))
      rcases mem_union.1 h with h | h
      · exact .inr (.inr (.inr (.inl ⟨w, h, h'⟩)))
      · obtain ⟨h1, h2⟩ := mem_filter.1 h
        obtain ⟨y, h3, rfl⟩ := mem_image.1 h1
        exact .inr (.inr (.inr (.inr ⟨y, h3, h2, h'⟩)))
  · rintro (h | h | h | ⟨y, h, h'⟩ | ⟨y, h, h1, h'⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr ⟨x, mem_insert_self _ _, (G.mem_neighborFinset _ _).2 h⟩
    · exact .inr ⟨y, mem_insert_of_mem (mem_union_left _ h), (G.mem_neighborFinset _ _).2 h'⟩
    · exact .inr ⟨R.p y, mem_insert_of_mem (mem_union_right _ (mem_filter.2 ⟨mem_image_of_mem _ h, h1⟩)), (G.mem_neighborFinset _ _).2 h'⟩

/-! ### The bare path -/

section tail
variable {A : Finset (Fin n)} {a₀ : Fin n} {L : ℕ} {w : ℕ → Fin n} (w0 : w 0 = a₀) (inj : Set.InjOn w (Set.Iic L)) (path : ∀ k < L, G.Adj (w k) (w (k+1)) ∧ w (k+1) ∉ A ∧ G.degree (w (k+1)) = 2 ∧ G.degree (w k) = 2)
include inj path

theorem bare_nb {k : ℕ} (h1 : 1 ≤ k) (h2 : k < L) {u : Fin n} (hu : G.Adj (w k) u) : u = w (k-1) ∨ u = w (k+1) := by
  have h3 := (path (k-1) (by omega)).1
  rw [show k-1+1 = k by omega] at h3
  have h4 : ({w (k-1), w (k+1)} : Finset (Fin n)) = G.neighborFinset (w k) := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rw [G.mem_neighborFinset]
      rcases mem_insert.1 hv with rfl | hv
      · exact h3.symm
      · rw [mem_singleton.1 hv]; exact (path k h2).1
    · rw [G.card_neighborFinset_eq_degree, (path k h2).2.2.2, card_pair fun e => by have := inj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) e; omega]
  have h5 : u ∈ G.neighborFinset (w k) := (G.mem_neighborFinset _ _).2 hu
  rw [← h4] at h5; simpa using h5

include w0

/-- The path avoids `Phi4`. -/
theorem phi4_tail {z : Fin n} {R : Prune.Rooted G z} {Y Sp : Finset (Fin n)} {x : Fin n} (hzA : z ∈ A) (ha : a₀ ∈ A) (hYA : ∀ y ∈ Y, y ∉ A) (hY : ∀ y ∈ Y, 3 ≤ G.degree y) (hx : x ∈ A) (hx0 : x ≠ a₀) (hSp : ∀ s ∈ Sp, ∃ y ∈ A, y ≠ a₀ ∧ G.Adj y s) :
    ∀ k, 1 ≤ k → k + 2 < L → w k ∉ Phi4 R A Y Sp x := by
  intro k h1 h2 h
  have deg : ∀ k ≤ L, G.degree (w k) = 2 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact (path 0 (by omega)).2.2.2
    · have := (path (k-1) (by omega)).2.2.1; rwa [show k-1+1 = k by omega] at this
  have nY : ∀ k ≤ L, w k ∉ Y := fun k hk h => by have := hY _ h; rw [deg k hk] at this; omega
  have out : ∀ k, 1 ≤ k → k ≤ L → w k ∉ A := fun k h1 h2 => by have := (path (k-1) (by omega)).2.1; rwa [show k-1+1 = k by omega] at this
  have nA : ∀ k, 1 ≤ k → k < L → ∀ y ∈ A, y ≠ a₀ → ¬ G.Adj y (w k) := fun k h1 h2 y hy hne h => by
    rcases bare_nb inj path h1 h2 h.symm with rfl | rfl
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · exact hne w0
      · exact out (k-1) (by omega) (by omega) hy
    · exact out (k+1) (by omega) (by omega) hy
  rcases (mem_phi4.1 h).1 with h | h | h | ⟨y, h, h'⟩ | ⟨y, h, h3, h'⟩
  · exact nY k (by omega) h
  · obtain ⟨y, y1, y2, y3⟩ := hSp _ h; exact nA k h1 (by omega) y y1 y2 y3
  · exact nA k h1 (by omega) x hx hx0 h
  · rcases bare_nb inj path h1 (by omega) h'.symm with rfl | rfl
    · exact nY (k-1) (by omega) h
    · exact nY (k+1) (by omega) h
  · have key : ∀ j, 1 ≤ j → j < L → R.p y ≠ w j := fun j j1 j2 e => by
      have h4 := R.step y fun e => hYA y h (e ▸ hzA)
      rw [e] at h4
      rcases bare_nb inj path j1 j2 h4.symm with rfl | rfl
      · exact nY (j-1) (by omega) h
      · exact nY (j+1) (by omega) h
    rcases bare_nb inj path h1 (by omega) h'.symm with e | e
    · rcases Nat.eq_or_lt_of_le h1 with rfl | h4
      · exact h3 (by rw [e]; show w 0 ∈ A; rw [w0]; exact ha)
      · exact key (k-1) (by omega) (by omega) e
    · exact key (k+1) (by omega) (by omega) e

/-- Along the path the parents are the vertices before, and no run starts there. -/
theorem tail4 {z : Fin n} (R : Prune.Rooted G z) (hzA : z ∈ A) (hcl : ∀ v ∈ A, v ≠ z → R.p v ∈ A) (ha : a₀ ∈ A) (hoth : ∃ y ∈ A, y ≠ a₀) (hL : 0 < L) {Φ : Finset (Fin n)} {S : ℕ} (hS : S + 2 < L) (hΦ : ∀ k, 1 ≤ k → k ≤ S + 2 → w k ∉ Φ) :
    (∀ k < L, R.p (w (k+1)) = w k) ∧ (∀ k ≤ S, w (k+2) ∉ brk R A Φ) ∧ ∀ v ∉ A, G.Adj a₀ v → v = w 1 := by
  have p0 := path 0 hL
  rw [w0] at p0
  obtain ⟨u1, u2⟩ := unique_a0_child R hzA hcl ha p0.2.2.2 p0.2.1 p0.1 hoth
  have up : ∀ k < L, R.p (w (k+1)) = w k := fun k => by
    induction k with
    | zero => exact fun _ => u1.trans w0.symm
    | succ k ih =>
      intro hk
      refine (R.all (path (k+1) hk).1).resolve_left fun h => ?_
      have := inj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) ((ih (by omega)).symm.trans h); omega
  refine ⟨up, fun k hk hm => ?_, fun v hv hav => u2 v hv hav⟩
  obtain ⟨-, -, h1 | ⟨v, hvA, hne, hv⟩ | h3 | h4⟩ := mem_filter.1 hm
  · rw [up (k+1) (by omega)] at h1; exact (path k (by omega)).2.1 h1
  · rw [up (k+1) (by omega)] at hv
    have h5 := R.step v fun e => hvA (e ▸ hzA)
    rw [hv] at h5
    rcases bare_nb inj path (k := k+1) (by omega) (by omega) h5.symm with e | e
    · have e : v = w k := e
      have d1 := R.decrease v fun e => hvA (e ▸ hzA)
      have d2 := R.decrease (w (k+1)) fun e => (path k (by omega)).2.1 (e ▸ hzA)
      rw [hv] at d1; rw [up k (by omega), ← e] at d2; omega
    · exact hne e
  · exact hΦ (k+2) (by omega) (by omega) h3
  · rw [up (k+1) (by omega)] at h4; exact hΦ (k+1) (by omega) (by omega) h4
end tail

/-- **Units for Class 4.** `K`: vertices of the start with a neighbour outside. `x₀`: the long unit at the tip `a₀`, the only one there. -/
theorem units4 {T : ℕ} (hT : 1 ≤ T) : ∃ C₀ W₀ : ℕ, ∀ W ≥ W₀, ∀ {n : ℕ} {G : SimpleGraph (Fin n)}, G.IsTree → ∀ {z : Fin n} (R : Prune.Rooted G z) {A K Y Sp : Finset (Fin n)} {x a₀ : Fin n} {L : ℕ} {w : ℕ → Fin n}, z ∈ A → (∀ v ∈ A, v ≠ z → R.p v ∈ A) →
    (∀ v ∉ A, R.p v ∈ A → R.p v ∈ K) → a₀ ∈ A → x ∈ A → x ≠ a₀ → (∀ y ∈ Y, y ∉ A) → (∀ y ∈ Y, 3 ≤ G.degree y) → (∀ s ∈ Sp, ∃ y ∈ A, y ≠ a₀ ∧ G.Adj y s) → w 0 = a₀ → Set.InjOn w (Set.Iic L) →
    (∀ k < L, G.Adj (w k) (w (k+1)) ∧ w (k+1) ∉ A ∧ G.degree (w (k+1)) = 2 ∧ G.degree (w k) = 2) → T*(2*W+1) + 5 ≤ L →
    ∃ (X : Type) (_ : Fintype X) (U : USplit G A X),
      (∀ i, (U.C i).length = 1 ∨ (∃ d, 12 ≤ d ∧ 64*d ≤ W ∧ d % 8 = 4 ∧ (U.C i).length = 2*(2*d+1)) ∨ (T*(2*W+1) ≤ (U.C i).length ∧ (U.C i).length ≤ 3*(T*(2*W+1)))) ∧
      (∀ i, (U.C i).length ≠ 1 → ∃ y, U.up y = .inr i ∧ ∀ y', U.up y' = .inr i → y' = y) ∧
      (∀ v ∈ Phi4 R A Y Sp x, ∃ i, U.C i = [v]) ∧
      (univ.filter fun i => (U.C i).length < T*(2*W+1)).card ≤ C₀*(8*m G + 2*K.card + 15*Y.card + 3*Sp.card + 6) ∧
      (∀ i u, u ∈ U.C i → u ≠ U.e i false → u ≠ U.e i true → ∀ v ∉ A, G.Adj u v → v ∈ U.C i) ∧
      ∃ x₀, U.up x₀ = .inl a₀ ∧ U.e x₀ false = w 1 ∧ T*(2*W+1) ≤ (U.C x₀).length ∧ ∀ i, U.up i = .inl a₀ → i = x₀ := by
  obtain ⟨C₀, W₀, h⟩ := exists_units hT
  refine ⟨C₀, W₀, fun W hW {n G} hG {z} R {A K Y Sp x a₀ L w} hzA hcl hK ha hx hx0 hYA hY hSp w0 inj path hL => ?_⟩
  have hΦ := phi4_tail w0 inj path (R := R) hzA ha hYA hY hx hx0 hSp
  obtain ⟨t1, t2, t3⟩ := tail4 w0 inj path R hzA hcl ha ⟨x, hx, hx0⟩ (by omega) (Φ := Phi4 R A Y Sp x) (S := T*(2*W+1)) (by omega) fun k h1 h2 => hΦ k h1 (by omega)
  obtain ⟨X, fX, U, h1, h2, h3, h4, h5, h6⟩ := h W hW R (Phi4 R A Y Sp x) hzA
  obtain ⟨x₀, g1, g2, g3⟩ := h6 (fun k => w (k+1)) (path 0 (by omega)).2.1 (by show R.p (w 1) ∈ A; rw [t1 0 (by omega), w0]; exact ha) fun k hk => ⟨(path (k+1) (by omega)).2.1, t2 k hk, t1 (k+1) (by omega)⟩
  have g1 : U.up x₀ = .inl a₀ := g1.trans (congrArg _ ((t1 0 (by omega)).trans w0))
  refine ⟨X, fX, U, h1, h2, fun v hv => h3 v hv (mem_phi4.1 hv).2, h4.trans (Nat.mul_le_mul_left _ ?_), h5, x₀, g1, g2, g3, fun i hi => ?_⟩
  · have := brk_card hG R (Phi4 R A Y Sp x) hzA hK
    have := phi4_card hG R A Y Sp x; omega
  · have e1 : U.e i false = w 1 := t3 _ (U.out (U.first_mem i)) (U.lkA i a₀ hi).2
    exact by_contra fun hne => U.disj_C hne (U.first_mem i) (e1.trans g2.symm ▸ U.first_mem x₀)

end LargeTrees.LongChains
