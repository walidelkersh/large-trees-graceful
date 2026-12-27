import LargeTrees.LongChains.Layout.LinkNet

/-!
# Class 3: explicit block allocation for `Dsg`

Given `Ru K v ⊕ A` injected into `X` (the long units), `φ : A → Ru K v` injective, `ps : Fin nB × Fin 24 → Fin v` injective, `σ`, `τ`, and injections placing:
- row short packets into opposite-half long units,
- non-row short packets into `2` slots per unit of `Gl ⊆ A`,
- spikes into `U₁` slots on `F.x₀` (`U₁` blocks starting past `U₁ + 12`),
- reserved edges into `1` slot per row long unit,
pairwise distinct blocks in `[2, Zb - 2]` are assigned to every `ho`, `ce` and `rp` (**`alloc_ok`**: `ho1`, `ho2`, `ce1`, `ce2`, `hc`, `rp1`, `rp2`, `rh`, `hm`, `hn`, `hx`, `lm`).
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

abbrev lamN : ℕ := 10000
abbrev aN : ℕ := 10000
abbrev nBN : ℕ := 10000

def ZbC (U₁ : ℕ) : ℕ := max (2 * U₁ + 2 * aN + 10) (576 * lamN + 2 * aN + 10)

theorem ZbC_ge (U₁ : ℕ) :
    4 ≤ ZbC U₁ ∧ U₁ + 12 ≤ 8 * ZbC U₁ ∧
    2 + 576 * lamN + 2 * aN + 6 < ZbC U₁ ∧
    U₁ + 2 + 2 * aN + U₁ + 2 < ZbC U₁ := by
  unfold ZbC lamN aN
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Tag for a block on a row unit `Ru K v`. -/
def ruBlk (z : ℕ) : ℕ := 2 + z

/-- Tag for a block on a non-row unit `A`. -/
def glBlk (U₁ z : ℕ) : ℕ := U₁ + 2 + z

/-- Encode `Bool` as `0` or `1`. -/
def b2n (b : Bool) : ℕ := if b then 1 else 0

theorem b2n_lt (b : Bool) : b2n b < 2 := by cases b <;> simp [b2n]
theorem b2n_inj {a b : Bool} (h : b2n a = b2n b) : a = b := by
  cases a <;> cases b <;> simp [b2n] at h ⊢

/-- Encode `Fin (4 * lamN) × Fin 24 × Bool` into `< 192 * lamN`. -/
def enc1 (l : Fin (4 * lamN)) (i : Fin 24) (k : Bool) : ℕ :=
  (l.1 * 24 + i.1) * 2 + b2n k

theorem enc1_lt (l : Fin (4 * lamN)) (i : Fin 24) (k : Bool) : enc1 l i k < 192 * lamN := by
  have := l.2; have := i.2; have := b2n_lt k; unfold enc1; omega

theorem enc1_inj {l l' : Fin (4 * lamN)} {i i' : Fin 24} {k k' : Bool}
    (h : enc1 l i k = enc1 l' i' k') : l = l' ∧ i = i' ∧ k = k' := by
  have := l.2; have := l'.2; have := i.2; have := i'.2; have := b2n_lt k; have := b2n_lt k'
  unfold enc1 at h
  have hk : k = k' := b2n_inj (by omega)
  have hi : i = i' := Fin.ext (by omega)
  have hl : l = l' := Fin.ext (by omega)
  exact ⟨hl, hi, hk⟩

/-- Encode `Fin aN × Bool` into `< 2 * aN`. -/
def encA (j : Fin aN) (k : Bool) : ℕ := j.1 * 2 + b2n k

theorem encA_lt (j : Fin aN) (k : Bool) : encA j k < 2 * aN := by
  have := j.2; have := b2n_lt k; unfold encA; omega

theorem encA_inj {j j' : Fin aN} {k k' : Bool} (h : encA j k = encA j' k') : j = j' ∧ k = k' := by
  have := j.2; have := j'.2; have := b2n_lt k; have := b2n_lt k'
  unfold encA at h
  exact ⟨Fin.ext (by omega), b2n_inj (by omega)⟩

/-- Link centre block allocation on `Ru K v ⊕ A`. -/
def allocCe {X A : Type} {K v nB : ℕ} (U₁ : ℕ)
    (ps : Fin nB × Fin 24 → Fin v)
    (ru : Ru K v ⊕ A → X) : Nk K v lamN aN nB A × Bool → X × ℕ
  | (.inl (l, i, x), k) => (ru (.inl x), ruBlk (enc1 l i k))
  | (.inr (.inl (l, i, c, x)), k) => (ru (.inl (c, x, false)), ruBlk (384 * lamN + enc1 l i k))
  | (.inr (.inr (.inl (y, j))), k) => (ru (.inr y), glBlk U₁ (encA j k))
  | (.inr (.inr (.inr (t, c))), k) => (ru (.inl (c, ps t, false)), ruBlk (576 * lamN + 2 * aN + b2n k))

/-- Link side block allocation on `Ru K v ⊕ A`. -/
def allocHoL {X A : Type} {K v nB : ℕ}
    (σ : Fin 24 → Equiv.Perm (Fin v)) (τ : Fin 24 → Equiv.Perm (Fin K))
    (φ : A → Ru K v) (ps : Fin nB × Fin 24 → Fin v)
    (ru : Ru K v ⊕ A → X) : Nk K v lamN aN nB A × Bool → X × ℕ
  | (.inl (l, i, (c, x, β)), k) => (ru (.inl (c, σ i x, !β)), ruBlk (192 * lamN + enc1 l i k))
  | (.inr (.inl (l, i, c, x)), k) => (ru (.inl (c, x, true)), ruBlk (384 * lamN + enc1 l i k))
  | (.inr (.inr (.inl (y, j))), k) => (ru (.inl (φ y)), ruBlk (576 * lamN + encA j k))
  | (.inr (.inr (.inr (t, c))), k) => (ru (.inl (τ t.2 c, ps t, true)), ruBlk (576 * lamN + 2 * aN + 2 + b2n k))

/-- Package of block-allocation properties needed by `Dsg.Ok` and `Dsg.Net`. -/
theorem alloc_ok {X A : Type} {K v U₁ m' s nB : ℕ} (hs : s ≤ U₁)
    {σ : Fin 24 → Equiv.Perm (Fin v)} {τ : Fin 24 → Equiv.Perm (Fin K)}
    {φ : A → Ru K v} {ps : Fin nB × Fin 24 → Fin v}
    (hφ : Function.Injective φ) (hp : Function.Injective ps)
    {ru : Ru K v ⊕ A → X} (hru : Function.Injective ru)
    {lg : X → Prop} (hlg : ∀ x, lg x ↔ ∃ u, ru u = x)
    {x₀ : X} (hx₀ : ∃ y₀ : A, ru (.inr y₀) = x₀)
    {base : X → Option (Fin K)} {hf : X → Bool}
    (hbr : ∀ c x β, base (ru (.inl (c, x, β))) = some c ∧ hf (ru (.inl (c, x, β))) = β)
    {rp : ℕ → X × ℕ} (hrp : ∀ k < m', ∃ u : Ru K v, rp k = (ru (.inl u), ruBlk (576 * lamN + 2 * aN + 4)))
    (hrpi : ∀ k < m', ∀ k' < m', rp k = rp k' → k = k')
    {Short : Type} (srow : Short → Option (Fin K × Bool))
    (hspos : Short → X × ℕ)
    (hs_row : ∀ w c β, srow w = some (c, β) → ∃ i : Fin v, hspos w = (ru (.inl (c, i, !β)), ruBlk (576 * lamN + 2 * aN + 5)))
    (hs_sk : ∀ w, srow w = none → (hspos w).1 = x₀ ∧ (∃ i < U₁, (hspos w).2 = glBlk U₁ (2 * aN + i)) ∨
      ∃ y : A, (hspos w).1 = ru (.inr y) ∧ (∃ j : Bool, (hspos w).2 = glBlk U₁ (2 * aN + U₁ + b2n j))) :
    let ce := allocCe U₁ ps ru
    let hoL := allocHoL σ τ φ ps ru
    (∀ l, lg (ce l).1 ∧ 2 ≤ (ce l).2 ∧ (ce l).2 + 1 < ZbC U₁ ∧ ((ce l).1 = x₀ → s + 12 ≤ 8 * (ce l).2)) ∧
    (∀ l l', ce l = ce l' → l = l') ∧
    (∀ l, lg (hoL l).1 ∧ 2 ≤ (hoL l).2 ∧ (hoL l).2 + 1 < ZbC U₁ ∧ ((hoL l).1 = x₀ → s + 12 ≤ 8 * (hoL l).2)) ∧
    (∀ l l', hoL l = hoL l' → l = l') ∧
    (∀ l l', hoL l ≠ ce l') ∧
    (∀ w, lg (hspos w).1 ∧ 2 ≤ (hspos w).2 ∧ (hspos w).2 + 1 < ZbC U₁ ∧ ((hspos w).1 = x₀ → s + 12 ≤ 8 * (hspos w).2)) ∧
    (∀ w l, hspos w ≠ ce l) ∧
    (∀ w l, hspos w ≠ hoL l) ∧
    (∀ k < m', lg (rp k).1 ∧ base (rp k).1 ≠ none ∧ 2 ≤ (rp k).2 ∧ (rp k).2 + 1 < ZbC U₁) ∧
    (∀ k < m', ∀ k' < m', rp k = rp k' → k = k') ∧
    (∀ k < m', ∀ w, hspos w ≠ rp k) ∧
    (∀ k < m', ∀ l, hoL l ≠ rp k) ∧
    (∀ k < m', ∀ l, ce l ≠ rp k) ∧
    (∀ e k, (ce (e, k)).1 = ru (src ps e) ∧ (hoL (e, k)).1 = ru (tgt σ τ φ ps e)) := by
  have hZ := ZbC_ge U₁
  dsimp only
  let ce := allocCe U₁ ps ru
  let hoL := allocHoL σ τ φ ps ru
  obtain ⟨y₀, hy₀⟩ := hx₀
  have ru_ne_x₀ : ∀ u : Ru K v, ru (.inl u) ≠ x₀ := fun u h => by
    rw [← hy₀] at h; cases hru h
  have ce_bd : ∀ l, lg (ce l).1 ∧ 2 ≤ (ce l).2 ∧ (ce l).2 + 1 < ZbC U₁ ∧ ((ce l).1 = x₀ → s + 12 ≤ 8 * (ce l).2) := by
    rintro ⟨⟨l, i, x⟩ | ⟨l, i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩, k⟩ <;> dsimp only [ce, allocCe]
    · have := enc1_lt l i k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
    · have := enc1_lt l i k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
    · have := encA_lt j k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold glBlk; omega, by unfold glBlk; omega, fun _ => by unfold glBlk; omega⟩
    · have := b2n_lt k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
  have ho_bd : ∀ l, lg (hoL l).1 ∧ 2 ≤ (hoL l).2 ∧ (hoL l).2 + 1 < ZbC U₁ ∧ ((hoL l).1 = x₀ → s + 12 ≤ 8 * (hoL l).2) := by
    rintro ⟨⟨l, i, c, x, β⟩ | ⟨l, i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩, k⟩ <;> dsimp only [hoL, allocHoL]
    · have := enc1_lt l i k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
    · have := enc1_lt l i k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
    · have := encA_lt j k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
    · have := b2n_lt k; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
  have ce_inj : ∀ l l', ce l = ce l' → l = l' := by
    rintro ⟨e, k⟩ ⟨e', k'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases e with ⟨l, i, x⟩ | ⟨l, i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩ <;>
      rcases e' with ⟨l', i', x'⟩ | ⟨l', i', c', x'⟩ | ⟨y', j'⟩ | ⟨t', c'⟩ <;>
      dsimp only [ce, allocCe, ruBlk, glBlk] at h1 h2
    · have u1 := Sum.inl.inj (hru h1); obtain ⟨rfl, rfl, rfl⟩ := enc1_inj (l := l) (l' := l') (i := i) (i' := i') (k := k) (k' := k') (by omega); subst u1; rfl
    · have := enc1_lt l i k; omega
    · cases hru h1
    · have := enc1_lt l i k; omega
    · have := enc1_lt l' i' k'; omega
    · have u1 := Prod.mk.inj (Sum.inl.inj (hru h1))
      have u2 := Prod.mk.inj u1.2
      obtain ⟨rfl, rfl, rfl⟩ := enc1_inj (l := l) (l' := l') (i := i) (i' := i') (k := k) (k' := k') (by omega)
      obtain rfl := u1.1; obtain rfl := u2.1; rfl
    · cases hru h1
    · have := enc1_lt l i k; omega
    · cases hru h1
    · cases hru h1
    · obtain rfl := Sum.inr.inj (hru h1); obtain ⟨rfl, rfl⟩ := encA_inj (j := j) (j' := j') (k := k) (k' := k') (by omega); rfl
    · cases hru h1
    · have := enc1_lt l' i' k'; omega
    · have := enc1_lt l' i' k'; omega
    · cases hru h1
    · have u1 := Prod.mk.inj (Sum.inl.inj (hru h1))
      have u2 := Prod.mk.inj u1.2
      obtain rfl := b2n_inj (a := k) (b := k') (by omega)
      obtain rfl := hp u2.1; obtain rfl := u1.1; rfl
  have ho_inj : ∀ l l', hoL l = hoL l' → l = l' := by
    rintro ⟨e, k⟩ ⟨e', k'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases e with ⟨l, i, c, x, β⟩ | ⟨l, i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩ <;>
      rcases e' with ⟨l', i', c', x', β'⟩ | ⟨l', i', c', x'⟩ | ⟨y', j'⟩ | ⟨t', c'⟩ <;>
      dsimp only [hoL, allocHoL, ruBlk] at h1 h2
    · have u1 := Prod.mk.inj (Sum.inl.inj (hru h1))
      have u2 := Prod.mk.inj u1.2
      obtain ⟨rfl, rfl, rfl⟩ := enc1_inj (l := l) (l' := l') (i := i) (i' := i') (k := k) (k' := k') (by omega)
      obtain rfl := u1.1; obtain rfl := (σ i).injective u2.1; obtain rfl := Bool.not_inj u2.2; rfl
    · have := enc1_lt l i k; omega
    · have := enc1_lt l i k; omega
    · have := enc1_lt l i k; omega
    · have := enc1_lt l' i' k'; omega
    · have u1 := Prod.mk.inj (Sum.inl.inj (hru h1))
      have u2 := Prod.mk.inj u1.2
      obtain ⟨rfl, rfl, rfl⟩ := enc1_inj (l := l) (l' := l') (i := i) (i' := i') (k := k) (k' := k') (by omega)
      obtain rfl := u1.1; obtain rfl := u2.1; rfl
    · have := enc1_lt l i k; omega
    · have := enc1_lt l i k; omega
    · have := enc1_lt l' i' k'; omega
    · have := enc1_lt l' i' k'; omega
    · obtain rfl := hφ (Sum.inl.inj (hru h1)); obtain ⟨rfl, rfl⟩ := encA_inj (j := j) (j' := j') (k := k) (k' := k') (by omega); rfl
    · have := encA_lt j k; omega
    · have := enc1_lt l' i' k'; omega
    · have := enc1_lt l' i' k'; omega
    · have := encA_lt j' k'; omega
    · have u1 := Prod.mk.inj (Sum.inl.inj (hru h1))
      have u2 := Prod.mk.inj u1.2
      obtain rfl := b2n_inj (a := k) (b := k') (by omega)
      obtain rfl := hp u2.1; obtain rfl := (τ t.2).injective u1.1; rfl
  have ho_ne_ce : ∀ l l', hoL l ≠ ce l' := by
    rintro ⟨e, k⟩ ⟨e', k'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases e with ⟨l, i, c, x, β⟩ | ⟨l, i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩ <;>
      rcases e' with ⟨l', i', x'⟩ | ⟨l', i', c', x'⟩ | ⟨y', j'⟩ | ⟨t', c'⟩ <;>
      dsimp only [hoL, ce, allocHoL, allocCe, ruBlk, glBlk] at h1 h2
    · have := enc1_lt l' i' k'; omega
    · have := enc1_lt l i k; omega
    · cases hru h1
    · have := enc1_lt l i k; omega
    · have := enc1_lt l' i' k'; omega
    · have u1 := Prod.mk.inj (Sum.inl.inj (hru h1))
      have u2 := Prod.mk.inj u1.2; cases u2.2
    · cases hru h1
    · have := enc1_lt l i k; omega
    · have := enc1_lt l' i' k'; omega
    · have := enc1_lt l' i' k'; omega
    · cases hru h1
    · have := encA_lt j k; omega
    · have := enc1_lt l' i' k'; omega
    · have := enc1_lt l' i' k'; omega
    · cases hru h1
    · have := b2n_lt k; have := b2n_lt k'; omega
  have hs_cases : ∀ w, (∃ u : Ru K v, (hspos w).1 = ru (.inl u) ∧ (hspos w).2 = ruBlk (576 * lamN + 2 * aN + 5)) ∨
      (∃ y : A, (hspos w).1 = ru (.inr y) ∧ (∃ z, 2 * aN ≤ z ∧ z < 2 * aN + U₁ + 2 ∧ (hspos w).2 = glBlk U₁ z)) := by
    intro w
    rcases hr : srow w with _ | ⟨c, β⟩
    · rcases hs_sk w hr with ⟨h1, i, hi, h2⟩ | ⟨y, h1, j, h2⟩
      · exact .inr ⟨y₀, h1.trans hy₀.symm, 2 * aN + i, by omega, by omega, h2⟩
      · have := b2n_lt j; exact .inr ⟨y, h1, 2 * aN + U₁ + b2n j, by omega, by omega, h2⟩
    · obtain ⟨i, h1⟩ := hs_row w c β hr
      exact .inl ⟨(c, i, !β), congrArg Prod.fst h1, congrArg Prod.snd h1⟩
  refine ⟨ce_bd, ce_inj, ho_bd, ho_inj, ho_ne_ce, ?_, ?_, ?_, ?_, hrpi, ?_, ?_, ?_, ?_⟩
  · intro w
    rcases hs_cases w with ⟨u, h1, h2⟩ | ⟨y, h1, z, hz1, hz2, h2⟩
    · rw [h1, h2]; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold ruBlk; omega, by unfold ruBlk; omega, fun h => absurd h (ru_ne_x₀ _)⟩
    · rw [h1, h2]; exact ⟨(hlg _).2 ⟨_, rfl⟩, by unfold glBlk; omega, by unfold glBlk; omega, fun _ => by unfold glBlk; omega⟩
  · intro w l h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hs_cases w with ⟨u, a1, a2⟩ | ⟨y, a1, z, hz1, hz2, a2⟩ <;>
      rcases l with ⟨⟨l, i, x⟩ | ⟨l, i, c, x⟩ | ⟨y', j⟩ | ⟨t, c⟩, k⟩ <;>
      dsimp only [ce, allocCe, ruBlk, glBlk] at h1 h2 <;> rw [a1] at h1 <;> rw [a2] at h2
    · have := enc1_lt l i k; unfold ruBlk at h2; omega
    · have := enc1_lt l i k; unfold ruBlk at h2; omega
    · cases hru h1
    · have := b2n_lt k; unfold ruBlk at h2; omega
    · cases hru h1
    · cases hru h1
    · have := encA_lt j k; unfold glBlk at h2; omega
    · cases hru h1
  · intro w l h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rcases hs_cases w with ⟨u, a1, a2⟩ | ⟨y, a1, z, hz1, hz2, a2⟩ <;>
      rcases l with ⟨⟨l, i, c, x, β⟩ | ⟨l, i, c, x⟩ | ⟨y', j⟩ | ⟨t, c⟩, k⟩ <;>
      dsimp only [hoL, allocHoL, ruBlk, glBlk] at h1 h2 <;> rw [a1] at h1 <;> rw [a2] at h2
    · have := enc1_lt l i k; unfold ruBlk at h2; omega
    · have := enc1_lt l i k; unfold ruBlk at h2; omega
    · have := encA_lt j k; unfold ruBlk at h2; omega
    · have := b2n_lt k; unfold ruBlk at h2; omega
    · cases hru h1
    · cases hru h1
    · cases hru h1
    · cases hru h1
  · intro k hk
    obtain ⟨⟨c, i, β⟩, h1⟩ := hrp k hk
    rw [h1]
    exact ⟨(hlg _).2 ⟨_, rfl⟩, by rw [(hbr c i β).1]; simp, by unfold ruBlk; omega, by unfold ruBlk; omega⟩
  · intro k hk w h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨u, h3⟩ := hrp k hk
    rw [h3] at h1 h2
    rcases hs_cases w with ⟨u', a1, a2⟩ | ⟨y, a1, -⟩
    · rw [a2] at h2; unfold ruBlk at h2; omega
    · rw [a1] at h1; cases hru h1
  · intro k hk l h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨u, h3⟩ := hrp k hk
    rw [h3] at h1 h2
    rcases l with ⟨⟨l, i, c, x, β⟩ | ⟨l, i, c, x⟩ | ⟨y', j⟩ | ⟨t, c⟩, k'⟩ <;>
      dsimp only [hoL, allocHoL, ruBlk] at h1 h2
    · have := enc1_lt l i k'; omega
    · have := enc1_lt l i k'; omega
    · have := encA_lt j k'; omega
    · have := b2n_lt k'; omega
  · intro k hk l h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨u, h3⟩ := hrp k hk
    rw [h3] at h1 h2
    rcases l with ⟨⟨l, i, x⟩ | ⟨l, i, c, x⟩ | ⟨y', j⟩ | ⟨t, c⟩, k'⟩ <;>
      dsimp only [ce, allocCe, ruBlk, glBlk] at h1 h2
    · have := enc1_lt l i k'; omega
    · have := enc1_lt l i k'; omega
    · cases hru h1
    · have := b2n_lt k'; omega
  · rintro (⟨l, i, x⟩ | ⟨l, i, c, x⟩ | ⟨y, j⟩ | ⟨t, c⟩) k <;> exact ⟨rfl, rfl⟩

end LargeTrees.LongChains
