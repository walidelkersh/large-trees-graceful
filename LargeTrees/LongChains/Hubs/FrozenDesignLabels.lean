import LargeTrees.LongChains.Hubs.FrozenLowHigh
import LargeTrees.LongChains.Hubs.FrozenSides
import LargeTrees.LongChains.Layout.Design

/-!
# Class 4: labels of the frozen units of a design

`Dsg.fup`: the constant, the frozen packet or the label of the spike above a frozen packet.
**`Dsg.Wk.frz4`**: `frz_sides`, `frz_num4`, `fst_low`, `low_dns`, `low_short` for a design. First the sides `lw`, the set `Z` and the labels of `P` (contact sites) and `Z` (hubs) are fixed; then, for any small sets of bad labels, all other frozen units get labels, and the forced part satisfies `FstD`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Λ Ix 𝔹 C E : Type} {F : UF X}

namespace Dsg
variable {D : Dsg F R Λ Ix 𝔹 C} {K : Fk C E} {s c₀ m' : ℕ} {ct : ℕ → ℤ} {kB : ℕ}

/-- Frozen packets. -/
abbrev Fz (D : Dsg F R Λ Ix 𝔹 C) : Type := {v : F.P // D.fz v.1}

/-- What is above a frozen packet: a constant, a frozen packet, or the label of a spike. -/
def fup (D : Dsg F R Λ Ix 𝔹 C) (s c₀ : ℕ) (x₁ : ℕ → ℕ) (θ : D.Fz) : Option (ℤ ⊕ D.Fz) :=
  if h : ∃ j : D.Fz, F.Par j.1 θ.1 then some (.inr h.choose)
  else if h : ∃ i, fok s c₀ (.g i none) ∧ F.Par (F.pk (D.su i) 0) θ.1 then some (.inl (x₁ h.choose))
  else if h : ∃ c, F.up θ.1.1 = some (.inl c) ∧ θ.1 = F.pk θ.1.1 0 then some (.inl h.choose) else none

theorem fup_r {x₁ : ℕ → ℕ} {θ j : D.Fz} : D.fup s c₀ x₁ θ = some (.inr j) ↔ F.Par j.1 θ.1 := by
  constructor
  · intro h
    unfold fup at h
    split_ifs at h with h1 h2 h3
    · cases h; exact h1.choose_spec
    all_goals cases h
  · intro h
    have h1 : ∃ j : D.Fz, F.Par j.1 θ.1 := ⟨j, h⟩
    unfold fup
    rw [dif_pos h1, show h1.choose = j from Subtype.ext (UF.par_uniq h1.choose_spec h)]

theorem fup_l {x₁ : ℕ → ℕ} {θ : D.Fz} {c : ℤ} (h : D.fup s c₀ x₁ θ = some (.inl c)) :
    (∃ i, fok s c₀ (.g i none) ∧ F.Par (F.pk (D.su i) 0) θ.1 ∧ c = x₁ i) ∨ (F.up θ.1.1 = some (.inl c) ∧ θ.1 = F.pk θ.1.1 0) := by
  unfold fup at h
  split_ifs at h with h1 h2 h3
  · cases h
  · cases h; exact .inl ⟨_, h2.choose_spec.1, h2.choose_spec.2, rfl⟩
  · cases h; exact .inr h3.choose_spec

namespace Wk
variable (ok : D.Wk K s c₀ m' ct kB)
include ok

theorem fup_su {x₁ : ℕ → ℕ} {θ : D.Fz} {i : ℕ} (hi : fok s c₀ (.g i none)) (h : F.Par (F.pk (D.su i) 0) θ.1) : D.fup s c₀ x₁ θ = some (.inl (x₁ i)) := by
  have h1 : ¬ ∃ j : D.Fz, F.Par j.1 θ.1 := fun ⟨j, h1⟩ => by
    have h2 : j.1 = F.pk (D.su i) 0 := UF.par_uniq h1 h
    have h3 : j.1.1 = D.su i := congrArg Sigma.fst h2
    exact (ok.fz1 _ j.2).2.2.2 ⟨i, hi, h3⟩
  have h2 : ∃ i, fok s c₀ (.g i none) ∧ F.Par (F.pk (D.su i) 0) θ.1 := ⟨i, hi, h⟩
  unfold fup
  rw [dif_neg h1, dif_pos h2]
  have h3 : D.su h2.choose = D.su i := congrArg Sigma.fst (UF.par_uniq h2.choose_spec.2 h)
  rw [ok.su2 _ h2.choose_spec.1.1 _ hi.1 h3]

omit ok in
theorem fup_c {x₁ : ℕ → ℕ} {θ : D.Fz} {x : X} {c : ℤ} (h : F.up x = some (.inl c)) (e : θ.1 = F.pk x 0) : D.fup s c₀ x₁ θ = some (.inl c) := by
  have no : ∀ u, ¬ F.Par u θ.1 := fun u hu => by
    rw [e] at hu
    rcases hu with ⟨x', k, h1, -, h3⟩ | ⟨x', y, h1, -, h3⟩
    · exact absurd (UF.pk_inj (F.pos _) h1 h3).2 (by omega)
    · obtain ⟨rfl, -⟩ := UF.pk_inj (F.pos _) (F.pos _) h3
      rw [h1] at h; cases h
  have ex : θ.1.1 = x := congrArg Sigma.fst e
  have h3 : ∃ c, F.up θ.1.1 = some (.inl c) ∧ θ.1 = F.pk θ.1.1 0 := ⟨c, by rw [ex]; exact h, by rw [ex]; exact e⟩
  unfold fup
  rw [dif_neg fun ⟨j, h1⟩ => no _ h1, dif_neg fun ⟨i, _, h1⟩ => no _ h1, dif_pos h3]
  exact congrArg (fun a : ℤ => (some (Sum.inl a) : Option (ℤ ⊕ D.Fz))) (Sum.inl.inj (Option.some.inj (h3.choose_spec.1.symm.trans ((congrArg F.up ex).trans h))))

set_option maxHeartbeats 1600000 in
/-- **Labels of the frozen units.** `P`: contact sites, `Hs`: units that become hubs, `w₀`: unit with the small label `hl`, `Xt`: units that are to be low if their depth `π` is even. -/
theorem frz4 [Fintype X] (hK : K.Ok 1200) {H N c₁ q₂ X₀ X₂ X₃ hl Dm y : ℕ} {x₁ : ℕ → ℕ} {η : ℝ}
    (hc : 1 ≤ c₀ ∧ c₀+1 ≤ s) (hH : 4*s + 8 ≤ H) (hct : ∀ i < s, (ct i - x₁ i).natAbs + (2*i+2) = H) (hx : ∀ i < s, X₀ ≤ x₁ i ∧ x₁ i + X₀ + 1 ≤ H)
    (gap : ∀ i < s, ∀ j < s, i < j → x₁ i + 2 ≤ x₁ j ∨ x₁ j + 2 ≤ x₁ i) (half : (∀ i < s, 2*x₁ i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x₁ i) (hy : X₀ ≤ y ∧ y + X₀ ≤ H) (hy' : ∀ i, fok s c₀ (.g i none) → y ≠ x₁ i ∧ y ≠ H - x₁ i ∧ y ≠ H - 1 - x₁ i)
    (hxN : ∀ i < s, x₁ i ≤ N ∨ (H ≤ x₁ i + N ∧ x₁ i ≤ H)) (hyN : y ≤ N ∨ H ≤ y + N) (hcon : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N)
    {π : X → ℕ} (hπ : ∀ x y, F.up x = some (.inr y) → π x % 2 = (π y + F.len y) % 2) {P Hs w₀ Xt : X → Prop} (hP : ∀ x, P x → F.len x = 1 ∧ π x % 2 = 0 ∧ ¬ Hs x) (hw : ∀ x, w₀ x → F.len x = 1 ∧ ¬ P x ∧ ¬ Hs x) (hw1 : ∀ x x', w₀ x → w₀ x' → x = x')
    (hwc : ∀ x c, w₀ x → F.up x ≠ some (.inl c)) (hws : ∀ x i, w₀ x → fok s c₀ (.g i none) → F.up x ≠ some (.inr (D.su i))) (h_l : s < hl ∧ hl + 2 ≤ X₀ ∧ hl ≤ N)
    (hc₁ : 20*(N+1) ≤ c₁) (hq₂ : X₂ + N + 2 ≤ 8*c₁*q₂) (hsX : 2*s < X₂) (hη : 0 ≤ η) (e1 : 10 ≤ η*X₂) (e2 : 20*((X₂:ℝ) + N) ≤ η/2*((8*c₁ : ℕ)*X₂)) (hX₃ : 2*Dm + N + 1 ≤ X₃) (hDH : 8*Dm + 8*N + 8 ≤ H) :
    ∃ (lw Z : D.Fz → Prop) (k₀ : D.Fz → ℕ), (∀ θ : D.Fz, Xt θ.1.1 → (π θ.1.1 + θ.1.2.1) % 2 = 0 → lw θ) ∧ (∀ θ : D.Fz, P θ.1.1 → lw θ ∧ ¬ Z θ) ∧ (∀ θ : D.Fz, Z θ → lw θ ∧ ¬ w₀ θ.1.1) ∧ (∀ θ : D.Fz, w₀ θ.1.1 → lw θ) ∧
      (∀ θ : D.Fz, Hs θ.1.1 → Z θ) ∧ (∀ θ : D.Fz, Z θ → Hs θ.1.1 ∨ ∃ ω : D.Fz, Hs ω.1.1 ∧ F.Par θ.1 ω.1) ∧
      (∀ i j : D.Fz, P i.1.1 ∨ Z i → P j.1.1 ∨ Z j → k₀ i = k₀ j → i = j) ∧ (∀ θ : D.Fz, P θ.1.1 → 1 ≤ k₀ θ ∧ k₀ θ ≤ (univ.filter fun θ : D.Fz => P θ.1.1).card) ∧
      (∀ θ, Z θ → (univ.filter fun θ : D.Fz => P θ.1.1).card < k₀ θ ∧ k₀ θ ≤ omZ (fun θ : D.Fz => P θ.1.1) Z) ∧
      ∀ BadL BadH : Finset ℕ, 8*c₁*(q₂ + 50*(Fintype.card D.Fz + ((univ.filter Z).card + 1)*(omZ (fun θ : D.Fz => P θ.1.1) Z + 1)) + 2) + 400*(BadL.card + BadH.card) ≤ Dm →
        ∃ (q₀ : F.P → ℕ) (o : ℕ) (Y₀ Y₁ Y₂ Z₂ : Finset ℕ) (y₂ : ℕ → ℕ) (d : D.Fz → ℕ), FstD H s X₀ X₂ X₃ Y₀ o y₂ Y₁ Y₂ Z₂ F.la F.lb (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .z) q₀ ∧ Y₁.card ≤ 3*s + 1 ∧
          ((∀ θ : D.Fz, ¬ w₀ θ.1.1) → ∀ w ∈ Y₁, ∃ i < s, w = x₁ i ∨ w = H - x₁ i ∨ w = H - 1 - x₁ i) ∧ (∀ h, X₂ ≤ h → (y₂ h : ℝ) ≤ η*h) ∧
          (Z₂.filter fun z => z + X₃ < H).card ≤ (univ.filter fun θ : D.Fz => Xt θ.1.1).card + 6*((univ.filter fun θ : D.Fz => P θ.1.1).card + (univ.filter fun θ : D.Fz => Hs θ.1.1).card) + 1 ∧
          q₀ (F.pk F.x₀ 0) = y ∧ (∀ γ, D.ctr γ ∈ (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .z) → ∃ σ, q₀ (D.sd K γ σ) + q₀ (D.ctr γ) = H ∧ q₀ (D.sd K γ !σ) + q₀ (D.ctr γ) + 1 = H) ∧
          ∀ θ : D.Fz, (q₀ θ.1 : ℤ) = cenF H lw d θ ∧ d θ ≤ Dm ∧ (w₀ θ.1.1 → d θ = hl) ∧ (P θ.1.1 ∨ Z θ → d θ = 4*(N+1) + 8*c₁*(q₂ + k₀ θ)) ∧ (¬ w₀ θ.1.1 → ¬ (P θ.1.1 ∨ Z θ) → lw θ → d θ ∉ BadL) ∧ (¬ lw θ → d θ ∉ BadH) ∧ (¬ w₀ θ.1.1 → X₂ + N + 2 ≤ d θ) := by
  have hNH : 2*N < H := by omega
  obtain ⟨rkF, upF, lwF, fr⟩ := Dsg.lfr ok hK hNH hcon hxN
  obtain ⟨q₁, o, Ys, f1, hYs, ht, mz, sq, hYs'⟩ := ok.lfz.fst' (X₂ := X₂) hc hH hct hx (by omega) gap half (by omega) hy'
  obtain ⟨up, hup⟩ : ∃ up, up = D.fup s c₀ x₁ := ⟨_, rfl⟩
  have upr : ∀ {i j : D.Fz}, up i = some (.inr j) ↔ F.Par j.1 i.1 := by rw [hup]; exact fup_r
  -- order and parity
  have hr : ∀ i j : D.Fz, up i = some (.inr j) → (F.rk j.1.1 * (∑ x, F.len x) + j.1.2.1) < F.rk i.1.1 * (∑ x, F.len x) + i.1.2.1 := fun i j h => UF.par_rk (upr.1 h)
  have hev : ∀ i j : D.Fz, up i = some (.inr j) → ((π i.1.1 + i.1.2.1) % 2 = 0 ↔ ¬ (π j.1.1 + j.1.2.1) % 2 = 0) := fun i j h => by
    rcases upr.1 h with ⟨x, k, h1, h2, h3⟩ | ⟨x, y, h1, h2, h3⟩
    · rw [h2, h3, UF.pk_snd h1, UF.pk_snd (by omega)]; show (π x + (k+1)) % 2 = 0 ↔ ¬ (π x + k) % 2 = 0; omega
    · have h4 := hπ _ _ h1; have h5 := F.pos x
      rw [h2, h3, UF.pk_snd (F.pos _)]
      unfold UF.lst
      rw [UF.pk_snd (UF.lst_lt x)]; show (π y + 0) % 2 = 0 ↔ ¬ (π x + (F.len x - 1)) % 2 = 0; omega
  have one : ∀ θ : D.Fz, F.len θ.1.1 = 1 → θ.1 = F.pk θ.1.1 0 := fun θ h => pk_one h rfl
  have hwu : ∀ i j : D.Fz, w₀ i.1.1 → w₀ j.1.1 → i = j := fun i j hi hj => by
    have h1 := one i (hw _ hi).1; have h2 := one j (hw _ hj).1
    exact Subtype.ext (h1.trans ((congrArg (fun x => F.pk x 0) (hw1 _ _ hi hj)).trans h2.symm))
  obtain ⟨lw, Z, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := frz_sides up _ hr N (fun θ : D.Fz => (π θ.1.1 + θ.1.2.1) % 2 = 0) (fun θ => Xt θ.1.1) (fun θ => P θ.1.1) (fun θ => Hs θ.1.1) (fun θ => w₀ θ.1.1) hev
    (fun i hi => by have h1 := hP _ hi; have h2 := i.1.2.2; show (π i.1.1 + i.1.2.1) % 2 = 0; omega) (fun i hi => (hP _ hi).2.2) (fun i hi => (hw _ hi).2) hwu
  have upl : ∀ i c, up i = some (.inl c) → (∃ k < s, c = x₁ k) ∨ ((c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N) := fun i c h => by
    rw [hup] at h
    rcases fup_l h with ⟨k, h1, -, h3⟩ | ⟨h1, -⟩
    exacts [.inl ⟨k, h1.1, h3⟩, .inr (hcon _ _ h1)]
  have hhc : ∀ i c, w₀ i.1.1 → up i ≠ some (.inl c) := fun i c hi h => by
    rw [hup] at h
    rcases fup_l h with ⟨k, h1, h2, -⟩ | ⟨h1, -⟩
    · rw [one i (hw _ hi).1] at h2
      rcases h2 with ⟨x', k', h3, -, h4⟩ | ⟨x', y', h3, h4, h5⟩
      · exact absurd (UF.pk_inj (F.pos _) h3 h4).2 (by omega)
      · obtain ⟨e, -⟩ := UF.pk_inj (F.pos _) (F.pos _) h5
        have e' : D.su k = x' := congrArg Sigma.fst h4
        exact hws _ k hi h1 (by rw [e, h3, e'])
    · exact hwc _ _ hi h1
  obtain ⟨k₀, b1, b2, b3, b4⟩ := frz_num4 (H := H) (N := N) (c₁ := c₁) (q₂ := q₂) (X₂ := X₂) (hl := hl) (D := Dm) up _ hr (fun θ => w₀ θ.1.1) lw (fun θ => P θ.1.1) Z hwu h_l.2.2
    (fun i c h => by
      rcases upl i c h with ⟨k, hk, rfl⟩ | h1
      · rcases hxN k hk with h2 | h2
        exacts [.inl (by omega), .inr (by omega)]
      · omega)
    (fun i j c h _ e => by
      rcases upl i c h with ⟨k, hk, rfl⟩ | h1
      · have := hx k hk; omega
      · omega) hhc a1 a2 a3 a6 a7 a8 hc₁ hq₂
  refine ⟨lw, Z, k₀, a9, fun θ h => ⟨(a2 θ h).1, fun h' => (a3 θ h').2.2 h⟩, fun θ h => ⟨(a3 θ h).1, (a3 θ h).2.1⟩, a1, a4, fun θ h => (a5 θ h).imp id fun ⟨ω, h1, h2⟩ => ⟨ω, h1, upr.1 h2⟩, b1, b2, b3, fun BadL BadH hB => ?_⟩
  obtain ⟨d, κ, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ := b4 BadL BadH hB hDH
  have dlo : ∀ θ : D.Fz, ¬ w₀ θ.1.1 → X₂ + N + 2 ≤ d θ := fun θ h => hq₂.trans ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (d5 θ h).2)
  -- links inside the forced part
  have mS := fr.mS
  have con : ∀ l, Ins F.la F.lb (univ.filter fun v : F.P => (D.lay K s c₀ m').st v = .z) l → Ins F.la F.lb (univ.filter fun v : F.P => D.Zs K s c₀ v) l ∨
      ∃ i, F.lb l = Wz D K (i, none) ∧ ((∃ j, F.la l = .inr (Wz D K (j, none)) ∧ up i = some (.inr j)) ∨ ∃ c : ℤ, (F.la l = .inl c ∨ ∃ u ∈ (univ.filter fun v : F.P => D.Zs K s c₀ v), F.la l = .inr u ∧ c = q₁ u) ∧ up i = some (.inl c)) := fun l hl => by
    have hB := (mem_filter.1 hl.2).2
    rcases e : F.la l with a | u
    · obtain ⟨y', h4, h5⟩ := UF.la_inl e
      rcases fr.con y' a h4 (h5 ▸ hB) with h6 | ⟨i, h6, -⟩
      · exact .inl ⟨fun u hu => (by rw [e] at hu; cases hu), mem_filter.2 ⟨mem_univ _, h5 ▸ h6⟩⟩
      · exact .inr ⟨i, h5.trans h6, .inr ⟨a, .inl rfl, by rw [hup]; exact fup_c h4 h6.symm⟩⟩
    · have hu := (mem_filter.1 (hl.1 u e)).2
      have hp := UF.la_inr.1 e
      rcases fr.par u (F.lb l) hp hu hB with ⟨h6, h7⟩ | ⟨i, j, h6, h7, -⟩ | ⟨i, k, hk, h6, h7, -⟩
      · exact .inl ⟨fun u' hu' => (by rw [e] at hu'; cases hu'; exact mem_filter.2 ⟨mem_univ _, h6⟩), mem_filter.2 ⟨mem_univ _, h7⟩⟩
      · exact .inr ⟨i, h6, .inl ⟨j, by rw [h7], upr.2 (by rw [h6, h7] at hp; exact hp)⟩⟩
      · refine .inr ⟨i, h6, .inr ⟨x₁ k, .inr ⟨u, mem_filter.2 ⟨mem_univ _, by rw [h7]; exact (ok.lfz.st1 (D.su k) 0 (ok.lfz.ne0 hk.1) (F.pos _)).2 ⟨k, hk, rfl⟩⟩, rfl, by rw [h7, sq k hk]⟩, ?_⟩⟩
        rw [hup]; exact ok.fup_su hk (by rw [h6, h7] at hp; exact hp)
  -- labels of the start
  obtain ⟨Y₀, Y₁, hY0, hY1, hY2, hY3, hyY⟩ : ∃ Y₀ Y₁ : Finset ℕ, Y₀.card ≤ 3 ∧ Y₁.card ≤ 3*s + 1 ∧ ((∀ θ : D.Fz, ¬ w₀ θ.1.1) → ∀ w ∈ Y₁, ∃ i < s, w = x₁ i ∨ w = H - x₁ i ∨ w = H - 1 - x₁ i) ∧ Ys ⊆ Y₁ ∧
      ((y ∈ Y₀ ∨ y ∈ Y₁) ∧ ∀ θ : D.Fz, w₀ θ.1.1 → hl ∈ Y₀ ∧ H - hl ∈ Y₀ ∧ H - 1 - hl ∈ Y₀) := by
    by_cases h : ∃ θ : D.Fz, w₀ θ.1.1
    · exact ⟨{hl, H - hl, H - 1 - hl}, insert y Ys, card_le_three, (card_insert_le _ _).trans (by omega), fun h1 => absurd h (not_exists.2 h1), subset_insert _ _, .inr (mem_insert_self _ _), fun _ _ => by simp⟩
    · exact ⟨{y}, Ys, (card_singleton _).trans_le (by norm_num), by omega, fun _ => hYs', Subset.rfl, .inl (mem_singleton_self _), fun θ h1 => absurd ⟨θ, h1⟩ h⟩
  have lab : ∀ w ∈ (univ.filter fun v : F.P => D.Zs K s c₀ v).image q₁, (w ≤ s ∧ (w % 2 = 1 → w = o)) ∨ H ≤ w + s ∨ w = y ∨ (w ∈ Ys ∧ X₀ ≤ w ∧ w + X₀ ≤ H) := fun w hw => by
    rcases f1.lab w hw with h | h | h | h | ⟨h, -⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr h)), absurd h (not_mem_empty _)]
  have near : ∀ w ∈ (univ.filter fun v : F.P => D.Zs K s c₀ v), (q₁ w ≤ N + 1 ∨ H ≤ q₁ w + (N + 1)) ∧ ((X₀ ≤ q₁ w ∧ q₁ w + X₀ ≤ H) ∨ q₁ w ≤ s ∨ H ≤ q₁ w + s) := fun w hw => by
    rcases lab _ (mem_image_of_mem q₁ hw) with h | h | h | h
    · omega
    · omega
    · rw [h]; omega
    · refine ⟨?_, .inl h.2⟩
      obtain ⟨i, hi, h1⟩ := hYs' _ h.1
      have := hxN i hi; have := hx i hi; omega
  have wl : ∀ θ : D.Fz, w₀ θ.1.1 → lw θ ∧ d θ = hl := fun θ h => ⟨a1 θ h, d1 θ h⟩
  obtain ⟨q₀, f, old, new⟩ := fst_low (X₂ := X₂) (X₃ := X₃) (Y₀ := Y₀) (Y := Y₁) f1.part f1.low (fun l hl => (f1.len l hl).resolve_right (not_mem_empty _))
    (fun w hw => by
      rcases lab w hw with h | h | rfl | h
      · exact .inl h
      · exact .inr (.inl h)
      · rcases hyY.1 with h | h
        exacts [.inr (.inr (.inl h)), .inr (.inr (.inr ⟨h, hy⟩))]
      · exact .inr (.inr (.inr ⟨hY3 h.1, h.2⟩))) hY0 mS fr.inj (fun x h => fr.dj x (mem_filter.1 h).2) up (fun l l' h => UF.lb_inj h) con (lw := lw) (p := d)
    (fun i w hw x e => by
      have h1 := near w hw; have h7 := d7 i
      by_cases hi : w₀ i.1.1
      · obtain ⟨h2, h3⟩ := wl i hi
        rcases frzL_cases H (decide (lw i)) (d i) x with h | h | ⟨-, h⟩ | ⟨h4, h⟩
        · omega
        · omega
        · omega
        · simp [h2] at h4
      · have := dlo i hi
        rcases frzL_cases H (decide (lw i)) (d i) x with h | h | ⟨-, h⟩ | ⟨-, h⟩ <;> omega)
    (fun i => by
      have h7 := d7 i
      by_cases hi : w₀ i.1.1
      · have := (wl i hi).2; omega
      · have := dlo i hi; omega) d8 d9 (fun i e h => ⟨(d10 i e h).1, (d10 i e h).2.1⟩) hsX (fun θ => ¬ w₀ θ.1.1) (fun i hi => by have := dlo i hi; have := d7 i; omega)
    (fun i hi x => by
      have hi := not_not.1 hi
      obtain ⟨h2, h3⟩ := wl i hi
      obtain ⟨g1, g2, g3⟩ := hyY.2 i hi
      rcases frzL_cases H (decide (lw i)) (d i) x with h | h | ⟨-, h⟩ | ⟨h4, h⟩
      · rw [h, h3]; exact g1
      · rw [h, h3]; exact g2
      · rw [h, h3]; exact g3
      · simp [h2] at h4)
  refine ⟨q₀, o, Y₀, Y₁, _, _, _, d, f, hY1, hY2, ?_, ?_, ?_, fun γ hγ => ?_, fun θ => ⟨(new θ).1, d7 θ, d1 θ, d2 θ, fun h1 h2 h3 => d3 θ h1 h3 h2, d4 θ, dlo θ⟩⟩
  · refine low_dns (N := N) (k := κ) (T := fun θ => ¬ w₀ θ.1.1) (hub := fun θ => w₀ θ.1.1) (C := 8*c₁) (K := 1) (fun i => by have := d7 i; omega) (fun i c h => ?_) (card_le_one.2 fun a ha b hb => hwu a b (mem_filter.1 ha).2 (mem_filter.1 hb).2)
      (fun i hi => ⟨(d5 i hi).1, (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)).trans (d5 i hi).2⟩) d6 (by omega) (by push_cast; linarith) e2 (by omega) hη
    rcases upl i c h with ⟨k, hk, rfl⟩ | h1
    · have := hx k hk; omega
    · omega
  · exact (low_short (N := N) (D := Dm) (by omega) fun i e h => (d10 i e h).2.2).trans a10
  · rw [old _ (mem_filter.2 ⟨mem_univ _, (ok.lfz.st0 0 (F.pos _)).2 (.inl rfl)⟩)]; exact ht
  · rcases fr.gd γ (mem_filter.1 hγ).2 with h | ⟨i, τ, h1, h2, h3⟩
    · obtain ⟨σ, h1, h2⟩ := mz γ (mem_filter.2 ⟨mem_univ _, h⟩)
      have k1 : ∀ σ, q₀ (D.sd K γ σ) = q₁ (D.sd K γ σ) := fun σ => old _ (mem_filter.2 ⟨mem_univ _, ok.lfz.gz γ h σ⟩)
      exact ⟨σ, by rw [k1, old _ (mem_filter.2 ⟨mem_univ _, h⟩)]; exact h1, by rw [k1, old _ (mem_filter.2 ⟨mem_univ _, h⟩)]; exact h2⟩
    · exact ⟨τ, by rw [h1, h2]; exact (new i).2.1, by rw [h1, h3]; exact (new i).2.2⟩

end Wk
end Dsg
end LargeTrees.LongChains
