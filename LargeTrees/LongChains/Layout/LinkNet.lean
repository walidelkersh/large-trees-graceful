import LargeTrees.LongChains.Flow.TwoLevelCut
import LargeTrees.LongChains.Layout.Design

/-!
# Classes 3/4: the net of link gadgets

Long units: `K` rows with `v` units in each half, and further (greedy) units `y`, each attached to one unit `φ y` of a row.
Links (`Nk`): `4 lam` copies of `double_expander` in every row, `a` parallel links from `y` to `φ y`, `nB` copies of `exists_expander` between the rows. `src`, `tgt`: ends.
**`net_cut`**: the cut condition. **`net_con`**: the net is connected.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Units in the rows. -/
abbrev Ru (K v : ℕ) : Type := Fin K × Fin v × Bool
abbrev Nk (K v lam a nB : ℕ) (A : Type) : Type := (Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((A × Fin a) ⊕ ((Fin nB × Fin 24) × Fin K)))
section
variable {K v lam a nB : ℕ} {A : Type} (σ : Fin 24 → Equiv.Perm (Fin v)) (τ : Fin 24 → Equiv.Perm (Fin K)) (φ : A → Ru K v) (ps : Fin nB × Fin 24 → Fin v)

def src : Nk K v lam a nB A → Ru K v ⊕ A
  | .inl (_, _, x) => .inl x
  | .inr (.inl (_, _, c, x)) => .inl (c, x, false)
  | .inr (.inr (.inl (y, _))) => .inr y
  | .inr (.inr (.inr (t, c))) => .inl (c, ps t, false)
def tgt : Nk K v lam a nB A → Ru K v ⊕ A
  | .inl (_, i, (c, x, β)) => .inl (c, σ i x, !β)
  | .inr (.inl (_, _, c, x)) => .inl (c, x, true)
  | .inr (.inr (.inl (y, _))) => .inl (φ y)
  | .inr (.inr (.inr (t, c))) => .inl (τ t.2 c, ps t, true)
variable {σ τ φ ps}

variable [Fintype A]

/-- Links that cross a cut. -/
def crs (σ : Fin 24 → Equiv.Perm (Fin v)) (τ : Fin 24 → Equiv.Perm (Fin K)) (φ : A → Ru K v) (ps : Fin nB × Fin 24 → Fin v) (lam a : ℕ) (T : Finset (Ru K v ⊕ A)) : ℕ := (univ.filter fun e : Nk K v lam a nB A => ¬ (src ps e ∈ T ↔ tgt σ τ φ ps e ∈ T)).card

set_option maxHeartbeats 1600000 in
/-- **Cut condition of the net.** -/
theorem net_cut (hσ : ∀ T : Finset (Fin v × Bool), min T.card Tᶜ.card ≤ 4 * ((univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card + (univ.filter fun p : Fin (24+0) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card))
    (hτ : ∀ S : Finset (Fin K), 2*S.card ≤ K → S.card ≤ (univ.filter fun p : Fin 24 × Fin K => p.2 ∈ S ∧ τ p.1 p.2 ∉ S).card) (hφ : Function.Injective φ) (hp : Function.Injective ps)
    (w w' : Ru K v ⊕ A → ℤ) {N₁ Δ cap : ℤ} (h0 : 0 ≤ cap) (hN : 0 ≤ N₁) (hw : ∀ i, |w i| ≤ N₁) (hw' : ∀ i, |w' i| ≤ N₁)
    (hc : ∀ c, ∑ x, w (.inl (c, x)) + ∑ y ∈ univ.filter (fun y => (φ y).1 = c), w (.inr y) ≤ Δ) (hc' : ∀ c, ∑ x, w' (.inl (c, x)) + ∑ y ∈ univ.filter (fun y => (φ y).1 = c), w' (.inr y) ≤ Δ)
    (h1 : 2*N₁ + cap*2 ≤ cap*lam) (h2 : Δ ≤ cap*nB) (h3 : N₁ ≤ cap*a) (T : Finset (Ru K v ⊕ A)) :
    ∑ i ∈ T, w i ≤ cap * crs σ τ φ ps lam a T ∨ ∑ i ∈ Tᶜ, w' i ≤ cap * crs σ τ φ ps lam a T := by
  -- weights with the attached units
  let wt : (Ru K v ⊕ A → ℤ) → Ru K v → ℤ := fun w u => w (.inl u) + ∑ y ∈ univ.filter (fun y => φ y = u), w (.inr y)
  have wt1 : ∀ w : Ru K v ⊕ A → ℤ, (∀ i, |w i| ≤ N₁) → ∀ u, |wt w u| ≤ 2*N₁ := fun w hw u => by
    have h4 : (univ.filter fun y => φ y = u).card ≤ 1 := card_le_one.2 fun y hy y' hy' => hφ ((mem_filter.1 hy).2.trans (mem_filter.1 hy').2.symm)
    have h5 : |∑ y ∈ univ.filter (fun y => φ y = u), w (.inr y)| ≤ N₁ := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ N₁ fun y _ => hw _).trans ?_)
      rw [nsmul_eq_mul]
      have : (((univ.filter fun y => φ y = u).card : ℕ) : ℤ) ≤ 1 := by exact_mod_cast h4
      exact (mul_le_mul_of_nonneg_right this hN).trans_eq (one_mul _)
    have := abs_add (w (.inl u)) (∑ y ∈ univ.filter (fun y => φ y = u), w (.inr y)); have := hw (.inl u)
    show |_ + _| ≤ _; linarith
  have wt2 : ∀ w : Ru K v ⊕ A → ℤ, ∀ c, ∑ u ∈ univ.filter (fun u : Ru K v => u.1 = c), wt w u = ∑ x, w (.inl (c, x)) + ∑ y ∈ univ.filter (fun y => (φ y).1 = c), w (.inr y) := fun w c => by
    have e1 : univ.filter (fun u : Ru K v => u.1 = c) = univ.image (fun x : Fin v × Bool => (c, x)) := by
      ext ⟨c', x⟩; simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq]
      exact ⟨fun h => ⟨x, h.symm, rfl⟩, fun ⟨_, h, _⟩ => h.symm⟩
    rw [sum_add_distrib]
    congr 1
    · rw [e1, sum_image fun x _ x' _ h => (Prod.mk.inj h).2]
    · rw [← sum_biUnion fun u _ u' _ hne => disjoint_left.2 fun y h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨u, h, h'⟩ => by rw [h']; exact h, fun h => ⟨_, h, rfl⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset A, M = univ.filter fun y => ¬ (.inr y ∈ T ↔ (.inl (φ y) : Ru K v ⊕ A) ∈ T) := ⟨_, rfl⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : Finset (Ru K v), T₀ = univ.filter fun u => .inl u ∈ T := ⟨_, rfl⟩
  have m0 : ∀ u, u ∈ T₀ ↔ .inl u ∈ T := fun u => by rw [hT₀]; simp
  -- moving the attached units to their rows
  have mv : ∀ w : Ru K v ⊕ A → ℤ, (∀ i, |w i| ≤ N₁) → ∀ (S : Finset (Ru K v ⊕ A)) (S₀ : Finset (Ru K v)), (∀ u, u ∈ S₀ ↔ .inl u ∈ S) → (∀ y, y ∈ M ↔ ¬ (.inr y ∈ S ↔ (.inl (φ y) : Ru K v ⊕ A) ∈ S)) →
      ∑ i ∈ S, w i ≤ ∑ u ∈ S₀, wt w u + N₁ * M.card := fun w hw S S₀ hS hM' => by
    have e1 : ∑ i ∈ S, w i = ∑ u ∈ S₀, w (.inl u) + ∑ y, if .inr y ∈ S then w (.inr y) else 0 := by
      rw [← sum_filter, ← sum_filter_add_sum_filter_not S (fun i => ∃ u, i = .inl u)]
      congr 1
      · rw [← sum_image (s := S₀) (g := Sum.inl) (f := w) fun x _ x' _ h => Sum.inl.inj h]
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp only [mem_filter, mem_image]
        constructor
        · rintro ⟨h, u, rfl⟩; exact ⟨u, (hS u).2 h, rfl⟩
        · rintro ⟨u, h, rfl⟩; exact ⟨(hS u).1 h, u, rfl⟩
      · rw [← sum_image (s := univ.filter fun y => .inr y ∈ S) (g := Sum.inr) (f := w) fun x _ x' _ h => Sum.inr.inj h]
        refine sum_congr ?_ fun _ _ => rfl
        ext i; simp only [mem_filter, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨h, h4⟩
          rcases i with u | y
          exacts [absurd ⟨u, rfl⟩ h4, ⟨y, h, rfl⟩]
        · rintro ⟨y, h, rfl⟩; exact ⟨h, by rintro ⟨u, h⟩; cases h⟩
    have e2 : ∑ u ∈ S₀, wt w u = ∑ u ∈ S₀, w (.inl u) + ∑ y, if .inl (φ y) ∈ S then w (.inr y) else 0 := by
      rw [sum_add_distrib, ← sum_filter]
      congr 1
      rw [← sum_biUnion fun u _ u' _ hne => disjoint_left.2 fun y h h' => hne ((mem_filter.1 h).2.symm.trans (mem_filter.1 h').2)]
      refine sum_congr ?_ fun _ _ => rfl
      ext y; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨u, h, h'⟩ => by rw [h']; exact (hS u).1 h, fun h => ⟨_, (hS _).2 h, rfl⟩⟩
    have e3 : ∑ y, (if .inr y ∈ S then w (.inr y) else 0) ≤ ∑ y, ((if .inl (φ y) ∈ S then w (.inr y) else 0) + if y ∈ M then N₁ else 0) := sum_le_sum fun y _ => by
      have h4 := abs_le.1 (hw (.inr y)); have h5 := hM' y
      by_cases g1 : .inr y ∈ S <;> by_cases g2 : (.inl (φ y) : Ru K v ⊕ A) ∈ S
      · rw [if_pos g1, if_pos g2, if_neg (by rw [h5]; tauto)]; linarith
      · rw [if_pos g1, if_neg g2, if_pos (by rw [h5]; tauto)]; linarith
      · rw [if_neg g1, if_pos g2, if_pos (by rw [h5]; tauto)]; linarith
      · rw [if_neg g1, if_neg g2, if_neg (by rw [h5]; tauto)]; linarith
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul] at e3
    rw [e1, e2]; linarith
  -- links between units of the rows
  let E₁ : Finset ((Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K))) := univ.filter fun e => ∀ p, e ≠ .inr (.inr p)
  let E₂ : Finset ((Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K))) := univ.filter fun e => ∃ p, e = .inr (.inr p)
  let s : (Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K)) → Ru K v := Sum.elim (fun e => e.2.2) (Sum.elim (fun e => (e.2.2.1, e.2.2.2, false)) fun e => (e.2, ps e.1, false))
  let t : (Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K)) → Ru K v := Sum.elim (fun e => (e.2.2.1, σ e.2.1 e.2.2.2.1, !e.2.2.2.2)) (Sum.elim (fun e => (e.2.2.1, e.2.2.2, true)) fun e => (τ e.1.2 e.2, ps e.1, true))
  have key := two_level_cut (fun u : Ru K v => u.1) s t E₁ E₂ (disjoint_left.2 fun e h h' => by obtain ⟨p, h'⟩ := (mem_filter.1 h').2; exact (mem_filter.1 h).2 p h') (wt w) (wt w') (N₁ := 2*N₁) (Δ := Δ) (cap := cap) (B := nB) (lam := lam) (o := 2) h0
    (wt1 w hw) (wt1 w' hw') (fun c => by convert (wt2 w c).trans_le (hc c)) (fun c => by convert (wt2 w' c).trans_le (hc' c)) (fun T c => ?_) (fun S hS => ?_) (fun i => ?_) h1 h2 T₀
  · -- all links together
    have cr : ((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T₀ ↔ t e ∈ T₀)).card + a * M.card ≤ crs σ τ φ ps lam a T := by
      let j : ((Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K))) ⊕ (A × Fin a) → Nk K v lam a nB A := Sum.elim (Sum.elim .inl (Sum.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inr e)))) fun e => .inr (.inr (.inl e))
      have hj : Function.Injective j := by
        rintro ((x | x | x) | x) ((y | y | y) | y) h <;> simp only [j, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h ⊢ <;> exact h
      have e1 : ((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T₀ ↔ t e ∈ T₀)).card + a * M.card = ((((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T₀ ↔ t e ∈ T₀)).disjSum (M ×ˢ (univ : Finset (Fin a)))).image j).card := by
        rw [card_image_of_injective _ hj, card_disjSum, card_product, card_univ, Fintype.card_fin, mul_comm a M.card]
      rw [e1]
      refine card_le_card fun e he => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_disjSum.1 hx with ⟨x, hx1, rfl⟩ | ⟨⟨y, k⟩, hx1, rfl⟩
      · have h4 := (mem_filter.1 hx1).2
        rw [m0, m0] at h4
        rcases x with x | x | x <;> exact h4
      · have h4 := (mem_product.1 hx1).1
        rw [hM] at h4; exact (mem_filter.1 h4).2
    have cr' : (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T₀ ↔ t e ∈ T₀)).card : ℤ) + a * M.card ≤ crs σ τ φ ps lam a T := by exact_mod_cast cr
    have c1 := mul_le_mul_of_nonneg_left cr' h0
    have c2 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℤ) ≤ M.card)
    rcases key with key | key
    · left
      have k1 : ∑ i ∈ T₀, wt w i ≤ cap * (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T₀ ↔ t e ∈ T₀)).card : ℤ) := by convert key
      have := mv w hw T T₀ m0 fun y => by rw [hM]; simp
      linarith
    · right
      have k1 : ∑ i ∈ T₀ᶜ, wt w' i ≤ cap * (((E₁ ∪ E₂).filter fun e => ¬ (s e ∈ T₀ ↔ t e ∈ T₀)).card : ℤ) := by convert key
      have := mv w' hw' Tᶜ T₀ᶜ (fun u => by rw [mem_compl, mem_compl, m0]) fun y => by rw [hM]; simp only [mem_filter, mem_univ, true_and, mem_compl]; tauto
      linarith
  · -- inside a row
    obtain ⟨S, hS⟩ : ∃ S : Finset (Fin v × Bool), S = univ.filter fun x => (c, x) ∈ T := ⟨_, rfl⟩
    have a1 : (T.filter (fun u : Ru K v => u.1 = c)).card = S.card := by
      rw [← card_image_of_injective S (f := fun x => ((c, x) : Ru K v)) fun x x' h => (Prod.mk.inj h).2]
      refine congrArg _ ?_
      ext ⟨c', x⟩; simp only [hS, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨h, h'⟩ => ⟨x, by rw [← h']; exact h, h'.symm, rfl⟩, fun ⟨x', h, h', h''⟩ => by subst h'; subst h''; exact ⟨h, rfl⟩⟩
    have a2 : (univ.filter fun u : Ru K v => u.1 = c ∧ u ∉ T).card = Sᶜ.card := by
      rw [← card_image_of_injective Sᶜ (f := fun x => ((c, x) : Ru K v)) fun x x' h => (Prod.mk.inj h).2]
      refine congrArg _ ?_
      ext ⟨c', x⟩; simp only [hS, mem_filter, mem_image, mem_univ, true_and, Prod.mk.injEq, mem_compl]
      exact ⟨fun ⟨h, h'⟩ => ⟨x, by rw [← h]; exact h', h.symm, rfl⟩, fun ⟨x', h, h', h''⟩ => by subst h'; subst h''; exact ⟨rfl, h⟩⟩
    have a3 := hσ S
    obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Finset (Fin 24 × Fin v × Bool), P₁ = univ.filter fun p => ¬ (p.2 ∈ S ↔ (σ p.1 p.2.1, !p.2.2) ∈ S) := ⟨_, rfl⟩
    obtain ⟨P₂, hP₂⟩ : ∃ P₂ : Finset (Fin 24 × Fin v), P₂ = univ.filter fun p => ¬ ((p.2, false) ∈ S ↔ (p.2, true) ∈ S) := ⟨_, rfl⟩
    have a4 : min S.card Sᶜ.card ≤ 4 * (P₁.card + P₂.card) := by rw [hP₁, hP₂]; exact a3
    have mS : ∀ x, x ∈ S ↔ (c, x) ∈ T := fun x => by rw [hS]; simp
    let j : Fin (4*lam) × ((Fin 24 × Fin v × Bool) ⊕ (Fin 24 × Fin v)) → (Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K)) := fun p => Sum.elim (fun x => .inl (p.1, x.1, (c, x.2))) (fun x => .inr (.inl (p.1, x.1, c, x.2))) p.2
    have hj : Function.Injective j := by
      rintro ⟨l, ⟨i, x⟩ | ⟨i, x⟩⟩ ⟨l', ⟨i', x'⟩ | ⟨i', x'⟩⟩ h <;> simp only [j, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, true_and] at h ⊢ <;> exact h
    have a5 : 4*lam*(P₁.card + P₂.card) ≤ (E₁.filter fun e => (s e).1 = c ∧ (t e).1 = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card := by
      rw [show 4*lam*(P₁.card + P₂.card) = (((univ : Finset (Fin (4*lam))) ×ˢ P₁.disjSum P₂).image j).card by rw [card_image_of_injective _ hj, card_product, card_disjSum, card_univ, Fintype.card_fin]]
      refine card_le_card fun e he => ?_
      obtain ⟨⟨l, x⟩, hx, rfl⟩ := mem_image.1 he
      rcases mem_disjSum.1 (mem_product.1 hx).2 with ⟨⟨i, x, β⟩, hx1, rfl⟩ | ⟨⟨i, x⟩, hx1, rfl⟩
      · rw [hP₁, mem_filter, mS, mS] at hx1
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun p h => by cases h⟩, rfl, rfl, hx1.2⟩
      · rw [hP₂, mem_filter, mS, mS] at hx1
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, fun p h => by cases h⟩, rfl, rfl, hx1.2⟩
    have a6 : lam * min S.card Sᶜ.card ≤ 4*lam*(P₁.card + P₂.card) := (Nat.mul_le_mul_left lam a4).trans_eq (by ring)
    have a7 : (lam:ℤ) * min ((T.filter (fun u : Ru K v => u.1 = c)).card : ℤ) ((univ.filter fun u : Ru K v => u.1 = c ∧ u ∉ T).card : ℤ) ≤ ((E₁.filter fun e => (s e).1 = c ∧ (t e).1 = c ∧ ¬ (s e ∈ T ↔ t e ∈ T)).card : ℤ) := by
      rw [a1, a2]; exact_mod_cast a6.trans a5
    convert a7
  · -- between the rows
    have a1 := hτ S (by rw [Fintype.card_fin] at hS; exact hS)
    obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 24 × Fin K), P = univ.filter fun p => p.2 ∈ S ∧ τ p.1 p.2 ∉ S := ⟨_, rfl⟩
    rw [← hP] at a1
    let j : Fin nB × (Fin 24 × Fin K) → (Fin (4*lam) × Fin 24 × Ru K v) ⊕ ((Fin (4*lam) × Fin 24 × Fin K × Fin v) ⊕ ((Fin nB × Fin 24) × Fin K)) := fun p => .inr (.inr ((p.1, p.2.1), p.2.2))
    have hj : Function.Injective j := by
      rintro ⟨b, i, c⟩ ⟨b', i', c'⟩ h
      simp only [j, Sum.inr.injEq, Prod.mk.injEq] at h ⊢
      exact ⟨h.1.1, h.1.2, h.2⟩
    have a2 : nB * P.card ≤ (E₂.filter fun e => ¬ ((s e).1 ∈ S ↔ (t e).1 ∈ S)).card := by
      rw [show nB * P.card = (((univ : Finset (Fin nB)) ×ˢ P).image j).card by rw [card_image_of_injective _ hj, card_product, card_univ, Fintype.card_fin]]
      refine card_le_card fun e he => ?_
      obtain ⟨⟨b, i, c⟩, hx, rfl⟩ := mem_image.1 he
      have hx := (mem_product.1 hx).2
      rw [hP] at hx
      have hx := (mem_filter.1 hx).2
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, _, rfl⟩, fun h => hx.2 (h.1 hx.1)⟩
    have a7 : (nB:ℤ) * S.card ≤ ((E₂.filter fun e => ¬ ((s e).1 ∈ S ↔ (t e).1 ∈ S)).card : ℤ) := by exact_mod_cast (Nat.mul_le_mul_left nB a1).trans a2
    convert a7
  · have a1 : (E₂.filter fun e => s e = i ∨ t e = i).card ≤ 1 + 1 := by
      rw [filter_or]
      refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
      · refine card_le_one.2 fun e he e' he' => ?_
        obtain ⟨h4, h5⟩ := mem_filter.1 he; obtain ⟨h4', h5'⟩ := mem_filter.1 he'
        obtain ⟨⟨p, c⟩, rfl⟩ := (mem_filter.1 h4).2; obtain ⟨⟨p', c'⟩, rfl⟩ := (mem_filter.1 h4').2
        have h6 : ((c, ps p, false) : Ru K v) = (c', ps p', false) := h5.trans h5'.symm
        simp only [Prod.mk.injEq, and_true] at h6
        rw [h6.1, hp h6.2]
      · refine card_le_one.2 fun e he e' he' => ?_
        obtain ⟨h4, h5⟩ := mem_filter.1 he; obtain ⟨h4', h5'⟩ := mem_filter.1 he'
        obtain ⟨⟨p, c⟩, rfl⟩ := (mem_filter.1 h4).2; obtain ⟨⟨p', c'⟩, rfl⟩ := (mem_filter.1 h4').2
        have h6 : ((τ p.2 c, ps p, true) : Ru K v) = (τ p'.2 c', ps p', true) := h5.trans h5'.symm
        simp only [Prod.mk.injEq, and_true] at h6
        obtain rfl := hp h6.2
        rw [(τ p.2).injective h6.1]
    have a7 : ((E₂.filter fun e => s e = i ∨ t e = i).card : ℤ) ≤ 2 := by exact_mod_cast a1
    convert a7

/-- **The net is connected.** -/
theorem net_con (hσ : ∀ T : Finset (Fin v × Bool), min T.card Tᶜ.card ≤ 4 * ((univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card + (univ.filter fun p : Fin (24+0) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card))
    (hτ : ∀ S : Finset (Fin K), 2*S.card ≤ K → S.card ≤ (univ.filter fun p : Fin 24 × Fin K => p.2 ∈ S ∧ τ p.1 p.2 ∉ S).card) (hφ : Function.Injective φ) (hp : Function.Injective ps)
    (h1 : 4 ≤ lam) (h2 : 1 ≤ nB) (h3 : 1 ≤ a) (T : Finset (Ru K v ⊕ A)) (hT : T.Nonempty) (hT' : Tᶜ.Nonempty) : 0 < crs σ τ φ ps lam a T := by
  by_contra h
  have h : crs σ τ φ ps lam a T = 0 := by omega
  have h4 : ∀ c, ∑ x : Fin v × Bool, (1:ℤ) + ∑ y ∈ univ.filter (fun y : A => (φ y).1 = c), (1:ℤ) ≤ 2*v + Fintype.card A := fun c => by
    rw [sum_const, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    have : (univ.filter fun y : A => (φ y).1 = c).card ≤ Fintype.card A := card_le_univ _
    push_cast; have : (((univ.filter fun y : A => (φ y).1 = c).card : ℕ) : ℤ) ≤ Fintype.card A := by exact_mod_cast this
    linarith
  have c1 : (1:ℤ) ≤ nB := by exact_mod_cast h2
  have c2 : (4:ℤ) ≤ lam := by exact_mod_cast h1
  have c3 : (1:ℤ) ≤ a := by exact_mod_cast h3
  have cp : (0:ℤ) ≤ 2*v + Fintype.card A := by positivity
  rcases net_cut (σ := σ) (τ := τ) (φ := φ) (ps := ps) (lam := lam) (a := a) hσ hτ hφ hp (fun _ => 1) (fun _ => 1) (N₁ := 1) (Δ := 2*v + Fintype.card A) (cap := 2*v + Fintype.card A + 1) (by linarith) zero_le_one (fun _ => by simp) (fun _ => by simp) h4 h4
    (by nlinarith) (by nlinarith) (by nlinarith) T with h5 | h5 <;> rw [h, sum_const, nsmul_eq_mul, mul_one] at h5
  · have := hT.card_pos; push_cast at h5; omega
  · have := hT'.card_pos; push_cast at h5; omega
/-! ### The net in a design -/

variable {X R Ix 𝔹 C E : Type} [Fintype X] {F : UF X} {K' : Fk C E} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ}

/-- Two copies of the net carry the links of the design; `ru`: the long units. -/
structure Dsg.Net (D : Dsg F R (Nk K v lam a nB A × Bool) Ix 𝔹 C) (σ : Fin 24 → Equiv.Perm (Fin v)) (τ : Fin 24 → Equiv.Perm (Fin K)) (φ : A → Ru K v) (ps : Fin nB × Fin 24 → Fin v) (ru : Ru K v ⊕ A → X) : Prop where
  inj : Function.Injective ru
  lg : ∀ x, D.lg x ↔ ∃ u, ru u = x
  c : ∀ e k, (D.ce (e, k)).1 = ru (src ps e)
  h : ∀ e k, (D.ho (.inr (e, k))).1 = ru (tgt σ τ φ ps e)

/-- One copy. -/
def Dsg.Λk (D : Dsg F R (Nk K v lam a nB A × Bool) Ix 𝔹 C) (k : Bool) : Finset D.G := univ.image fun e => .inr (e, k)

variable {D : Dsg F R (Nk K v lam a nB A × Bool) Ix 𝔹 C} {ru : Ru K v ⊕ A → X}

omit [Fintype X] in
theorem Dsg.Λk_disj : Disjoint (D.Λk true) (D.Λk false) := disjoint_left.2 fun γ h h' => by
  obtain ⟨e, -, rfl⟩ := mem_image.1 h; obtain ⟨e', -, h2⟩ := mem_image.1 h'; cases h2

omit [Fintype X] in
theorem Dsg.Net.crG (net : D.Net σ τ φ ps ru) (ok : D.Wk K' s c₀ m' ct kB) (k : Bool) (T : Finset X) :
    LongChains.crG (fun v : F.P => v.1) D.ctr (D.sd K') (D.Λk k) T = crs σ τ φ ps lam a (univ.filter fun u => ru u ∈ T) := by
  symm
  refine card_nbij (fun e => .inr (e, k)) (fun e he => ?_) (fun e _ e' _ h => ?_) fun γ hγ => ?_
  · have h1 := (mem_filter.1 he).2
    refine mem_filter.2 ⟨mem_image_of_mem _ (mem_univ _), true, ?_⟩
    rw [Dsg.sd_h (hd_r ok _)]
    show ¬ ((D.ce (e, k)).1 ∈ T ↔ (D.ho (.inr (e, k))).1 ∈ T)
    rw [net.c, net.h]; simpa using h1
  · exact congrArg Prod.fst (Sum.inr.inj h)
  · obtain ⟨h1, σ', h2⟩ := mem_filter.1 (mem_coe.1 hγ)
    obtain ⟨e, -, rfl⟩ := mem_image.1 h1
    rw [Dsg.sd_h (hd_r ok _)] at h2
    have h2 : ¬ ((D.ce (e, k)).1 ∈ T ↔ (D.ho (.inr (e, k))).1 ∈ T) := h2
    rw [net.c, net.h] at h2
    exact ⟨e, mem_coe.2 (mem_filter.2 ⟨mem_univ _, by simpa using h2⟩), rfl⟩

omit [Fintype X] in
theorem Dsg.Net.wide (net : D.Net σ τ φ ps ru) (ok : D.Wk K' s c₀ m' ct kB)
    (hσ : ∀ T : Finset (Fin v × Bool), min T.card Tᶜ.card ≤ 4 * ((univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card + (univ.filter fun p : Fin (24+0) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card))
    (hτ : ∀ S : Finset (Fin K), 2*S.card ≤ K → S.card ≤ (univ.filter fun p : Fin 24 × Fin K => p.2 ∈ S ∧ τ p.1 p.2 ∉ S).card) (hφ : Function.Injective φ) (hp : Function.Injective ps)
    (h1 : 4 ≤ lam) (h2 : 1 ≤ nB) (h3 : 1 ≤ a) (k : Bool) : Wide (fun v : F.P => v.1) (fun x => ¬ D.lg x) D.ctr (D.sd K') (D.Λk k) where
  ord γ hγ := by
    obtain ⟨⟨e⟩, -, rfl⟩ := mem_image.1 hγ
    · exact ⟨not_not.2 (ok.ce1 _).1, fun σ' => not_not.2 (ok.side_lg _ _)⟩
    · exact ⟨not_not.2 (ok.ce1 _).1, fun σ' => not_not.2 (ok.side_lg _ _)⟩
  con T hT hne hout := by
    rw [net.crG ok]
    refine net_con hσ hτ hφ hp h1 h2 h3 _ ?_ ?_
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨u, rfl⟩ := (net.lg x).1 (not_not.1 (hT x hx))
      exact ⟨u, mem_filter.2 ⟨mem_univ _, hx⟩⟩
    · obtain ⟨x, h4, h5⟩ := hout
      obtain ⟨u, rfl⟩ := (net.lg x).1 (not_not.1 h4)
      exact ⟨u, mem_compl.2 fun h => h5 (mem_filter.1 h).2⟩

/-- **Cut condition of a design.** `f`, `f'`: demands of the long units in both directions. -/
theorem Dsg.Net.cut (net : D.Net σ τ φ ps ru) (ok : D.Wk K' s c₀ m' ct kB)
    (hσ : ∀ T : Finset (Fin v × Bool), min T.card Tᶜ.card ≤ 4 * ((univ.filter fun p : Fin 24 × Fin v × Bool => ¬ (p.2 ∈ T ↔ (σ p.1 p.2.1, !p.2.2) ∈ T)).card + (univ.filter fun p : Fin (24+0) × Fin v => ¬ ((p.2, false) ∈ T ↔ (p.2, true) ∈ T)).card))
    (hτ : ∀ S : Finset (Fin K), 2*S.card ≤ K → S.card ≤ (univ.filter fun p : Fin 24 × Fin K => p.2 ∈ S ∧ τ p.1 p.2 ∉ S).card) (hφ : Function.Injective φ) (hp : Function.Injective ps)
    (f f' : X → ℤ) {N₁ Δ cap : ℤ} (h0 : 0 ≤ cap) (hN : 0 ≤ N₁) (hw : ∀ i, D.lg i → |f i| ≤ N₁) (hw' : ∀ i, D.lg i → |f' i| ≤ N₁)
    (hc : ∀ c, ∑ x, f (ru (.inl (c, x))) + ∑ y ∈ univ.filter (fun y => (φ y).1 = c), f (ru (.inr y)) ≤ Δ) (hc' : ∀ c, ∑ x, f' (ru (.inl (c, x))) + ∑ y ∈ univ.filter (fun y => (φ y).1 = c), f' (ru (.inr y)) ≤ Δ)
    (h1 : 2*N₁ + cap*2 ≤ cap*lam) (h2 : Δ ≤ cap*nB) (h3 : N₁ ≤ cap*a) (k : Bool) (T : Finset X) (hT : ∀ i ∈ T, ¬ ¬ D.lg i) :
    ∑ i ∈ T, f i ≤ cap * LongChains.crG (fun v : F.P => v.1) D.ctr (D.sd K') (D.Λk k) T ∨ ∑ i ∈ univ.filter (fun i => ¬ ¬ D.lg i ∧ i ∉ T), f' i ≤ cap * LongChains.crG (fun v : F.P => v.1) D.ctr (D.sd K') (D.Λk k) T := by
  have hl : ∀ u, D.lg (ru u) := fun u => (net.lg _).2 ⟨u, rfl⟩
  have key := net_cut (σ := σ) (τ := τ) (φ := φ) (ps := ps) (lam := lam) (a := a) hσ hτ hφ hp (fun u => f (ru u)) (fun u => f' (ru u)) h0 hN (fun u => hw _ (hl u)) (fun u => hw' _ (hl u)) hc hc' h1 h2 h3 (univ.filter fun u => ru u ∈ T)
  rw [net.crG ok]
  refine key.imp (fun h => ?_) fun h => ?_
  · refine le_trans (le_of_eq ?_) h
    rw [← sum_image (s := univ.filter fun u => ru u ∈ T) (g := ru) (f := f) fun x _ x' _ h => net.inj h]
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨u, rfl⟩ := (net.lg x).1 (not_not.1 (hT x hx)); exact ⟨u, hx, rfl⟩
    · rintro ⟨u, hx, rfl⟩; exact hx
  · refine le_trans (le_of_eq ?_) h
    rw [← sum_image (s := (univ.filter fun u => ru u ∈ T)ᶜ) (g := ru) (f := f') fun x _ x' _ h => net.inj h]
    refine sum_congr ?_ fun _ _ => rfl
    ext x; simp only [mem_image, mem_filter, mem_univ, true_and, mem_compl, not_not]
    constructor
    · rintro ⟨h4, h5⟩
      obtain ⟨u, rfl⟩ := (net.lg x).1 h4; exact ⟨u, h5, rfl⟩
    · rintro ⟨u, hx, rfl⟩; exact ⟨hl u, hx⟩
end
end LargeTrees.LongChains
