import LargeTrees.LongChains.Layout.Roles

/-!
# Classes 3/4: row data of a layout

`Tlt`: tilted leaves `tl` (value 1), tilt blocks `tq` (three packets of value 2 in the block `zt`), height parity `dp` of the first packet of a unit. `Lay.bulk`: the row data `Z`; an edge starts at its tilted end, otherwise at the parent.
**`Lay.bulk_ok`**: `Bulk.Ok`. **`Lay.bulk_inj`**: no two edges join the same two variables. `Lay.bulk_dir`: every link inside a row is an edge.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {X R Γ Ix J E J₀ St : Type} {F : UF X} {q L : ℕ} {n : ℕ → ℕ} {mJ : ℕ} {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J}

/-- Tilts and height parities. -/
structure Tlt (X : Type) where
  zt : ℕ
  tl : X → Prop
  tq : X → Prop
  dp : X → ℕ

/-- Tilt of a packet. -/
def Tlt.k (T : Tlt X) (v : F.P) : ℕ := if T.tl v.1 then 1 else if T.tq v.1 ∧ (v.2.1 = 8*T.zt+1 ∨ v.2.1 = 8*T.zt+3 ∨ v.2.1 = 8*T.zt+5) then 2 else 0
/-- Height parity of a packet. -/
def Tlt.h (T : Tlt X) (v : F.P) : ℕ := (T.dp v.1 + v.2.1) % 2

/-- Conditions on tilts and parities. A tilted unit may hang on a packet outside the rows and may have children. -/
structure Tlt.Wk (T : Tlt X) (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (F : UF X) (ctr : Γ → F.P) (sd : Γ → Bool → F.P) : Prop where
  l1 : ∀ x, T.tl x → F.len x = 1 ∧ Y.base x ≠ none ∧ (∀ y, F.up y = some (.inr x) → ¬ T.tl y) ∧ ∃ γ, ctr γ = F.pk x 0
  q1 : ∀ x, T.tq x → 8*Y.Zb < F.len x ∧ Y.base x ≠ none ∧ Y.bk x T.zt = .pl
  z1 : 0 < T.zt ∧ T.zt + 1 < Y.Zb
  q2 : ∀ x, T.tq x → ∀ γ k, 8*T.zt ≤ k → k < 8*T.zt+8 → ctr γ ≠ F.pk x k
  up : ∀ x y, F.up x = some (.inr y) → T.dp x % 2 = (T.dp y + F.len y) % 2
  sd : ∀ γ c σ, Y.st (ctr γ) = .m c → T.h (sd γ σ) = T.h (ctr γ)

/-- Class 3: a tilted unit is a leaf below a packet of its row. -/
structure Tlt.Ok (T : Tlt X) (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (F : UF X) (ctr : Γ → F.P) (sd : Γ → Bool → F.P) : Prop extends T.Wk Y F ctr sd where
  l2 : ∀ x, T.tl x → (∃ y, F.up x = some (.inr y) ∧ Y.base y ≠ none) ∧ ∀ y, F.up y ≠ some (.inr x)

namespace Tlt.Wk
variable {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} (tk : T.Wk Y F ctr sd)
include tk

/-- The parity changes along every link. -/
theorem par {u v : F.P} (h : F.Par u v) : T.h u + T.h v = 1 := by
  rcases h with ⟨x, k, hk, rfl, rfl⟩ | ⟨x, y, hy, rfl, rfl⟩
  · unfold Tlt.h; rw [UF.pk_snd (by omega), UF.pk_snd hk]; show (T.dp x + k) % 2 + (T.dp x + (k+1)) % 2 = 1; omega
  · have h1 := tk.up _ _ hy
    have h2 := F.pos x
    unfold Tlt.h UF.lst; rw [UF.pk_snd (UF.lst_lt x), UF.pk_snd (F.pos y)]; show (T.dp x + (F.len x - 1)) % 2 + (T.dp y + 0) % 2 = 1; omega

omit tk in
theorem k_le (v : F.P) : T.k v ≤ 2 := by unfold Tlt.k; split_ifs <;> omega

theorem not_both {x : X} (h : T.tl x) (h' : T.tq x) : False := by
  have h1 : F.len x = 1 := (tk.l1 x h).1; have h2 : 8*Y.Zb < F.len x := (tk.q1 x h').1; have h3 := tk.z1; omega

omit tk in
theorem k_one {v : F.P} (h : T.k v = 1) : T.tl v.1 := by
  by_contra h1; unfold Tlt.k at h; rw [if_neg h1] at h; split_ifs at h; omega
omit tk in
theorem k_two {v : F.P} (h : T.k v = 2) : T.tq v.1 ∧ (v.2.1 = 8*T.zt+1 ∨ v.2.1 = 8*T.zt+3 ∨ v.2.1 = 8*T.zt+5) := by
  by_contra h1; unfold Tlt.k at h; rw [if_neg h1] at h; split_ifs at h; omega

/-- Linked packets are not both tilted. -/
theorem k_par {u v : F.P} (h : F.Par u v) : T.k u = 0 ∨ T.k v = 0 := by
  by_contra h2
  obtain ⟨h3, h4⟩ := not_or.1 h2
  have h1 : T.k u ≠ 1 := fun h1 => by
    have h2 := Tlt.Wk.k_one h1
    obtain ⟨h3, -, h5, -⟩ := tk.l1 _ h2
    rcases h with ⟨x, k, hk, rfl, rfl⟩ | ⟨x, y, hy, rfl, rfl⟩
    · have h3 : F.len x = 1 := h3; omega
    · refine h4 ?_
      unfold Tlt.k; rw [if_neg (show ¬ T.tl (F.pk y 0).1 from h5 _ hy), if_neg]
      rintro ⟨-, h9⟩; rw [UF.pk_snd (F.pos y)] at h9; omega
  have h5 : T.k u = 2 := by have := k_le (T := T) u; omega
  obtain ⟨h6, h7⟩ := Tlt.Wk.k_two h5
  have hz := tk.z1
  rcases h with ⟨x, k, hk, rfl, rfl⟩ | ⟨x, y, hy, rfl, rfl⟩
  · rw [UF.pk_snd (by omega)] at h7
    have h8 : T.k (F.pk x (k+1)) = 0 := by
      unfold Tlt.k; rw [if_neg (show ¬ T.tl (F.pk x (k+1)).1 from fun h => tk.not_both (x := x) h h6), if_neg]
      rintro ⟨-, h9⟩; rw [UF.pk_snd hk] at h9; omega
    exact h4 h8
  · have h8 := (tk.q1 _ h6).1
    have h8 : 8*Y.Zb < F.len x := h8
    unfold UF.lst at h7
    rw [UF.pk_snd (UF.lst_lt x)] at h7; omega
end Tlt.Wk

section
variable [Fintype X] {T : Tlt X} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} {hL : 0 < L} {B : Bun J E} {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB : ℕ}

/-- Main packet with the name `i` in the row `ρ`. -/
def Lay.pw (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (F : UF X) (jv : F.P → J₀) (ρ : R) (i : J₀) : F.P := Classical.epsilon fun v => Y.st v = .m ρ ∧ jv v = i

/-- First end of an edge: the tilted one, otherwise the parent. -/
def Lay.dir (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (T : Tlt X) (ctr : Γ → F.P) (jv : F.P → J₀) (sn : Ix → Bool → St) (q L : ℕ) (ρ : R) (x y : J₀ × Option Bool) : Prop :=
  T.k (Y.pw F jv ρ y.1) = 0 ∧ (T.k (Y.pw F jv ρ x.1) ≠ 0 ∨ ∃ u v, F.Par u v ∧ (Y.mrk ctr jv sn u : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl x.1, x.2) ∧ (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl y.1, y.2))

/-- **Row data of the layout.** -/
def Lay.bulk (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (T : Tlt X) (ctr : Γ → F.P) (jv : F.P → J₀) (sn : Ix → Bool → St) (q : ℕ) (hL : 0 < L) : Bulk R J₀ (EM J₀) St where
  D := rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L)
  β ρ i := Y.hf (Y.pw F jv ρ i).1
  h ρ i := T.h (Y.pw F jv ρ i)
  κ ρ i := T.k (Y.pw F jv ρ i)

/-- Names of main packets. -/
def Nam (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J) (F : UF X) (jv : F.P → J₀) : Prop := ∀ u v c, Y.st (F := F) u = .m c → Y.st v = .m c → jv u = jv v → u = v

omit [Fintype X] in
theorem pw_eq (hj : Nam Y F jv) {v : F.P} {c} (h : Y.st v = .m c) : Y.pw F jv c (jv v) = v :=
  have h1 := Classical.epsilon_spec (p := fun w => Y.st w = .m c ∧ jv w = jv v) ⟨v, h, rfl⟩
  hj _ _ _ h1.1 h h1.2

omit [Fintype X] in
/-- A marked main packet `u` with name `i`: half, parity and variable. -/
theorem mk_var (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (hj : Nam Y F jv) {u : F.P} {c i σ} (h : (Y.mrk ctr jv sn u : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl i, σ)) :
    (Y.hf (Y.pw F jv c i).1 ^^ decide (σ ≠ none)) = Y.hf u.1 ∧ T.h (Y.pw F jv c i) = T.h u ∧
      ((σ = none ∧ Y.st u = .m c ∧ Y.pw F jv c i = u) ∨ ∃ γ τ, σ = some τ ∧ Y.st u = .s γ τ c ∧ Y.pw F jv c i = ctr γ ∧ Y.st (ctr γ) = .m c ∧ u = sd γ τ) := by
  rcases mk_inl h with ⟨h1, rfl, rfl⟩ | ⟨γ, τ, h1, rfl, rfl⟩
  · rw [pw_eq hj h1]; exact ⟨by simp, rfl, .inl ⟨rfl, h1, rfl⟩⟩
  · obtain ⟨h2, h3, h4, -⟩ := ok.side_of_st h1
    rw [pw_eq hj h3]
    exact ⟨by rw [h4]; simp, by rw [h2]; exact (tk.sd γ c τ h3).symm, .inr ⟨γ, τ, rfl, h1, rfl, h3, h2⟩⟩

omit [Fintype X] in
/-- Linked main packets of a row. -/
theorem lk_var (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u) {u v : F.P} (h : F.Par u v) {c i j σ τ}
    (hu : (Y.mrk ctr jv sn u : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl i, σ)) (hv : (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl j, τ)) :
    i ≠ j ∧ (Y.hf (Y.pw F jv c i).1 ^^ decide (σ ≠ none)) = (Y.hf (Y.pw F jv c j).1 ^^ decide (τ ≠ none)) ∧ T.h (Y.pw F jv c i) + T.h (Y.pw F jv c j) = 1 ∧ (T.k (Y.pw F jv c i) = 0 ∨ T.k (Y.pw F jv c j) = 0) := by
  obtain ⟨a1, a2, a3⟩ := mk_var ok tk hj hu
  obtain ⟨b1, b2, b3⟩ := mk_var ok tk hj hv
  obtain ⟨-, h1, h2⟩ := ok.near h (ok.mk_base hu) (ok.mk_base hv)
  have h3 := tk.par h
  refine ⟨?_, by rw [a1, b1, h1], by rw [a2, b2]; exact h3, ?_⟩
  · rintro rfl
    rw [a2] at b2; omega
  · rcases a3 with ⟨-, -, a4⟩ | ⟨γ, σ', rfl, a4, a5, a6, a7⟩ <;> rcases b3 with ⟨-, b3, b4⟩ | ⟨γ', τ', rfl, b4, b5, b6, b7⟩
    · rw [a4, b4]; exact tk.k_par h
    · -- the neighbour `u` of a side is not tilted
      left; rw [a4]
      by_contra h4
      have h5 : T.k u ≠ 1 := fun h5 => by
        obtain ⟨h6, -, -, γ₁, h7⟩ := tk.l1 _ (Tlt.Wk.k_one h5)
        refine nbs γ' τ' u (.inl (b7 ▸ h)) γ₁ (h7.trans ((congrArg (F.pk u.1) (show 0 = u.2.1 by have := u.2.2; omega)).trans (UF.pk_self u)))
      have h6 : T.k u = 2 := by have := Tlt.Wk.k_le (T := T) u; omega
      obtain ⟨h7, h8⟩ := Tlt.Wk.k_two h6
      obtain ⟨h9, h10, h11⟩ := tk.q1 _ h7
      have hz := tk.z1
      obtain ⟨x, k, hk, h12⟩ := UF.pk_ex u
      rw [← h12, UF.pk_snd hk] at h8
      have h13 : F.len x = F.len u.1 := congrArg F.len (congrArg Sigma.fst h12)
      rw [← h12, UF.par_in (by omega)] at h
      obtain ⟨c1, c2, c3, -⟩ := ok.of_s (h ▸ b4 : Y.st (F.pk x (k+1)) = _)
      rw [UF.pk_snd (by omega)] at c3
      rw [show (F.pk x (k+1)).1 = x from rfl, show (k+1)/8 = T.zt by omega] at c3
      rw [← h12] at h11
      exact absurd (h11.symm.trans c3) (by simp)
    · right; rw [b4]
      by_contra h4
      have h5 : T.k v ≠ 1 := fun h5 => by
        obtain ⟨h6, -, -, γ₁, h7⟩ := tk.l1 _ (Tlt.Wk.k_one h5)
        refine nbs γ σ' v (.inr (a7 ▸ h)) γ₁ (h7.trans ((congrArg (F.pk v.1) (show 0 = v.2.1 by have := v.2.2; omega)).trans (UF.pk_self v)))
      have h6 : T.k v = 2 := by have := Tlt.Wk.k_le (T := T) v; omega
      obtain ⟨h7, h8⟩ := Tlt.Wk.k_two h6
      obtain ⟨h9, h10, h11⟩ := tk.q1 _ h7
      have hz := tk.z1
      obtain ⟨x, k, hk, h12⟩ := UF.pk_ex v
      rw [← h12, UF.pk_snd hk] at h8
      have h13 : F.len x = F.len v.1 := congrArg F.len (congrArg Sigma.fst h12)
      obtain ⟨k', rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
      rw [← h12, UF.par_mid (by omega)] at h
      obtain ⟨c1, c2, c3, -⟩ := ok.of_s (h ▸ a4 : Y.st (F.pk x k') = _)
      rw [UF.pk_snd (by omega)] at c3
      rw [show (F.pk x k').1 = x from rfl, show k'/8 = T.zt by omega] at c3
      rw [← h12] at h11
      exact absurd (h11.symm.trans c3) (by simp)
    · rw [a4, b4] at h2; cases h2

omit [Fintype X] in
/-- Every link inside a row is an edge. -/
theorem Lay.bulk_dir (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u) (ρ : R) (x y : J₀ × Option Bool) (l : F.Lk)
    (h : mlk F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) ρ x y l) : Y.dir T ctr jv sn q L ρ x y ∨ Y.dir T ctr jv sn q L ρ y x := by
  obtain ⟨u, v, h1, h2, h3⟩ := h
  have key : ∀ {x y : J₀ × Option Bool} {u v : F.P}, F.Par u v → (Y.mrk ctr jv sn u : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl x.1, x.2) → (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl y.1, y.2) →
      Y.dir T ctr jv sn q L ρ x y ∨ Y.dir T ctr jv sn q L ρ y x := fun {x y u v} h4 h2 h3 => by
    by_cases h5 : T.k (Y.pw F jv ρ y.1) = 0
    · exact .inl ⟨h5, .inr ⟨u, v, h4, h2, h3⟩⟩
    · exact .inr ⟨(lk_var ok tk hj nbs h4 h2 h3).2.2.2.resolve_right h5, .inl h5⟩
  rcases UF.jn_iff.1 h1 with ⟨h4, -⟩ | ⟨h4, -⟩
  · exact key h4 h2 h3
  · exact (key h4 h3 h2).symm

/-- **Local conditions of the row data.** -/
theorem Lay.bulk_ok (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u) : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).Ok where
  c2 := fun ρ i h => by
    have h : (rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (Y.dir T ctr jv sn q L) ρ).cla i = some 2 := h
    unfold rowM at h
    dsimp only at h
    split_ifs at h
    · exact absurd (Option.some.inj h) (by decide)
    · exact absurd (Option.some.inj h) (by decide)
  h1 := fun ρ i => by show (_ : ℕ) % 2 ≤ 1; omega
  k2 := fun ρ i => by have h : (Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).κ ρ i ≤ 2 := Tlt.Wk.k_le _; omega
  ed := fun ρ e i j σ τ h => by
    obtain ⟨rfl, ⟨l, u, v, h1, h2, h3⟩, h4⟩ := rowM_ed h
    rcases UF.jn_iff.1 h1 with ⟨h5, -⟩ | ⟨h5, -⟩
    · obtain ⟨a1, a2, a3, -⟩ := lk_var ok tk hj nbs h5 h2 h3
      exact ⟨a1, a2, a3, h4.1⟩
    · obtain ⟨a1, a2, a3, -⟩ := lk_var ok tk hj nbs h5 h3 h2
      exact ⟨a1.symm, a2.symm, (add_comm _ _).trans a3, h4.1⟩
  an := fun ρ s j h => by
    obtain ⟨l, u, v, h1, h2, h3⟩ := rowM_an h
    obtain ⟨i, e, w, a1, -, -, -⟩ := mk_inr h2
    obtain ⟨-, -, h4⟩ := mk_var ok tk hj h3
    show T.k (Y.pw F jv ρ j) = 0
    rcases h4 with ⟨-, h5, h6⟩ | ⟨_, _, h5, -⟩
    · rw [h6]
      obtain ⟨b1, b2, b3, b4⟩ := ok.of_t a1
      have hlen := ok.spl_lt b1 b2 b3 e
      have hs : 0 ≤ spl Y.n₁ e w := Nat.zero_le _
      have hz := tk.z1
      obtain ⟨k, hk⟩ : ∃ k, u.2.1 = k + 1 := ⟨u.2.1-1, by omega⟩
      have hv : v.1 = u.1 ∧ (v.2.1 = k ∨ v.2.1 = k+2) := by
        rcases UF.jn_iff.1 h1 with ⟨h7, -⟩ | ⟨h7, -⟩
        · rw [← UF.pk_self u, hk, UF.par_in (by omega)] at h7
          rw [h7]; exact ⟨rfl, .inr (UF.pk_snd (by omega))⟩
        · rw [← UF.pk_self u, hk, UF.par_mid (by omega)] at h7
          rw [h7]; exact ⟨rfl, .inl (UF.pk_snd (by omega))⟩
      unfold Tlt.k
      rw [if_neg, if_neg]
      · rintro ⟨-, h8⟩; omega
      · intro h8; have := (tk.l1 _ h8).1; rw [hv.1] at this; omega
    · cases h5

/-- **No two edges join the same two variables.** -/
theorem Lay.bulk_inj (ok : Y.Ok F ctr sd) (tk : T.Wk Y F ctr sd) (ga : Gads ctr sd) (hj : Nam Y F jv) (nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → ∀ γ', ctr γ' ≠ u) :
    ∀ ρ e e' i j σ τ i' j' σ' τ', e ≠ e' → ((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).ed e = some ((i, σ), (j, τ)) → ((Y.bulk T ctr jv sn q hL : Bulk R J₀ (EM J₀) St).D ρ).ed e' = some ((i', σ'), (j', τ')) → ¬ ((i = i' ∧ j = j') ∨ (i = j' ∧ j = i')) := by
  intro ρ e e' i j σ τ i' j' σ' τ' hne h h' hij
  obtain ⟨rfl, ⟨l, u, v, h1, h2, h3⟩, h4⟩ := rowM_ed h
  obtain ⟨rfl, ⟨l', u', v', h1', h2', h3'⟩, h4'⟩ := rowM_ed h'
  have nb : F.Nbr u v := by rcases UF.jn_iff.1 h1 with ⟨h, -⟩ | ⟨h, -⟩; exacts [.inl h, .inr h]
  have nb' : F.Nbr u' v' := by rcases UF.jn_iff.1 h1' with ⟨h, -⟩ | ⟨h, -⟩; exacts [.inl h, .inr h]
  have hh : ∀ {a b : F.P} {i j : J₀} {σ τ : Option Bool}, F.Nbr a b → (Y.mrk ctr jv sn a : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, σ) → (Y.mrk ctr jv sn b : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl j, τ) →
      (σ = none ∨ τ = none) ∧ (Y.hf (Y.pw F jv ρ i).1 ^^ decide (σ ≠ none)) = (Y.hf (Y.pw F jv ρ j).1 ^^ decide (τ ≠ none)) := by
    intro a b i j σ τ h5 h6 h7
    have key : ∀ {a b : F.P} {i j : J₀} {σ τ : Option Bool}, F.Par a b → (Y.mrk ctr jv sn a : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, σ) → (Y.mrk ctr jv sn b : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl j, τ) →
        (σ = none ∨ τ = none) ∧ (Y.hf (Y.pw F jv ρ i).1 ^^ decide (σ ≠ none)) = (Y.hf (Y.pw F jv ρ j).1 ^^ decide (τ ≠ none)) := by
      intro a b i j σ τ h5 h6 h7
      refine ⟨?_, (lk_var ok tk hj nbs h5 h6 h7).2.1⟩
      rcases mk_inl h6 with ⟨-, -, a3⟩ | ⟨γ, τ₁, a1, -, -⟩
      · exact .inl a3
      rcases mk_inl h7 with ⟨-, -, b3⟩ | ⟨γ', τ₂, b1, -, -⟩
      · exact .inr b3
      have h8 := (ok.near h5 (ok.mk_base h6) (ok.mk_base h7)).2.2
      rw [a1, b1] at h8; cases h8
    rcases h5 with h5 | h5
    · exact key h5 h6 h7
    · obtain ⟨a1, a2⟩ := key h5 h7 h6; exact ⟨a1.symm, a2.symm⟩
  -- the same two variables in the same order
  have main : ∀ {a b a' b' : F.P} {i j : J₀} {σ τ σ' τ' : Option Bool}, F.Nbr a b → F.Nbr a' b' → (Y.mrk ctr jv sn a : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, σ) → (Y.mrk ctr jv sn b : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl j, τ) →
      (Y.mrk ctr jv sn a' : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, σ') → (Y.mrk ctr jv sn b' : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl j, τ') → σ = σ' ∧ τ = τ' := by
    intro a b a' b' i j σ τ σ' τ' n1 n2 ha hb ha' hb'
    obtain ⟨c1, c2⟩ := hh n1 ha hb
    obtain ⟨c1', c2'⟩ := hh n2 ha' hb'
    -- two different sides of one gadget have no common neighbour
    have two : ∀ {γ : Γ} {τ₁ τ₂ : Bool} {w : F.P}, Y.st (sd γ τ₁) = .s γ τ₁ ρ → F.Nbr (sd γ τ₁) w → F.Nbr (sd γ τ₂) w → τ₁ = τ₂ := by
      intro γ τ₁ τ₂ w g1 g2 g3
      obtain ⟨d1, d2, d3, -⟩ := ok.of_s g1
      obtain ⟨d4, -, -, d5⟩ := ok.side _ _ _ _ d1 (by omega) d3
      have he := ok.e1 γ
      obtain ⟨z, hz⟩ : ∃ z, z = (sd γ τ₁).2.1/8 := ⟨_, rfl⟩
      obtain ⟨x, hx⟩ : ∃ x, x = (sd γ τ₁).1 := ⟨_, rfl⟩
      have hz' : z < Y.Zb := by omega
      simp only [← hz] at d5
      rw [← hx] at d4
      simp only [← hx] at d5
      have pos : ∀ τ₀ w, F.Nbr (sd γ τ₀) w → w.1 = x ∧ (w.2.1 + 1 = 8*z+(1+Y.ep γ+if τ₀ then 4 else 0) ∨ w.2.1 = 8*z+(1+Y.ep γ+if τ₀ then 4 else 0) + 1) := by
        intro τ₀ w hw
        rcases hw with hw | hw
        · rw [d5, UF.par_in (by split_ifs <;> omega)] at hw
          rw [hw]; exact ⟨rfl, .inr (UF.pk_snd (by split_ifs <;> omega))⟩
        · rw [d5, show 8*z+(1+Y.ep γ+if τ₀ then 4 else 0) = (8*z+(Y.ep γ+if τ₀ then 4 else 0)) + 1 by omega, UF.par_mid (by split_ifs <;> omega)] at hw
          rw [hw, UF.pk_snd (by split_ifs <;> omega)]; exact ⟨rfl, .inl (by omega)⟩
      have p1 := (pos _ _ g2).2; have p2 := (pos _ _ g3).2
      cases τ₁ <;> cases τ₂ <;> simp at p1 p2 ⊢ <;> omega
    rcases σ with _ | σ <;> rcases σ' with _ | σ' <;> rcases τ with _ | τ <;> rcases τ' with _ | τ' <;> simp at c1 c1' c2 c2' ⊢
    all_goals first
      | (exfalso; rw [c2] at c2'; simp at c2'; done)
      | skip
    · -- both second ends are sides
      obtain ⟨-, -, h5⟩ := mk_var ok tk hj ha
      obtain ⟨-, -, h6⟩ := mk_var ok tk hj hb
      obtain ⟨-, -, h5'⟩ := mk_var ok tk hj ha'
      obtain ⟨-, -, h6'⟩ := mk_var ok tk hj hb'
      rcases h5 with ⟨-, -, h5⟩ | ⟨_, _, h, -⟩
      swap; · cases h
      rcases h5' with ⟨-, -, h5'⟩ | ⟨_, _, h, -⟩
      swap; · cases h
      rcases h6 with ⟨h, -⟩ | ⟨γ, _, h7, h8, h9, h10, h11⟩
      · cases h
      rcases h6' with ⟨h, -⟩ | ⟨γ', _, h7', h8', h9', h10', h11'⟩
      · cases h
      cases h7; cases h7'
      obtain rfl := ga.inj (h9.symm.trans h9')
      obtain rfl := h5.symm.trans h5'
      subst h11; subst h11'
      exact two h8 (n1.symm) (n2.symm)
    · obtain ⟨-, -, h5⟩ := mk_var ok tk hj ha
      obtain ⟨-, -, h6⟩ := mk_var ok tk hj hb
      obtain ⟨-, -, h5'⟩ := mk_var ok tk hj ha'
      rcases h6 with ⟨h, -⟩ | ⟨γ, _, h7, h8, h9, h10, h11⟩
      · cases h
      rcases h5' with ⟨h, -⟩ | ⟨γ', _, h7', h8', h9', h10', h11'⟩
      · cases h
      rcases h5 with ⟨-, -, h5⟩ | ⟨_, _, h, -⟩
      swap; · cases h
      exact nbs γ _ a (by rw [← h11]; exact n1) γ' (h9'.symm.trans h5)
    · obtain ⟨-, -, h5⟩ := mk_var ok tk hj ha
      obtain ⟨-, -, h6⟩ := mk_var ok tk hj hb
      obtain ⟨-, -, h5'⟩ := mk_var ok tk hj ha'
      obtain ⟨-, -, h6'⟩ := mk_var ok tk hj hb'
      rcases h5 with ⟨h, -⟩ | ⟨γ, _, h7, h8, h9, h10, h11⟩
      · cases h
      rcases h6' with ⟨h, -⟩ | ⟨γ', _, h7', h8', h9', h10', h11'⟩
      · cases h
      rcases h6 with ⟨-, -, h6⟩ | ⟨_, _, h, -⟩
      swap; · cases h
      exact nbs γ _ b (by rw [← h11]; exact n1.symm) γ' (h9'.symm.trans h6)
    · obtain ⟨-, -, h5⟩ := mk_var ok tk hj ha
      obtain ⟨-, -, h6⟩ := mk_var ok tk hj hb
      obtain ⟨-, -, h5'⟩ := mk_var ok tk hj ha'
      obtain ⟨-, -, h6'⟩ := mk_var ok tk hj hb'
      rcases h5 with ⟨h, -⟩ | ⟨γ, _, h7, h8, h9, h10, h11⟩
      · cases h
      rcases h5' with ⟨h, -⟩ | ⟨γ', _, h7', h8', h9', h10', h11'⟩
      · cases h
      rcases h6 with ⟨-, -, h6⟩ | ⟨_, _, h, -⟩
      swap; · cases h
      rcases h6' with ⟨-, -, h6'⟩ | ⟨_, _, h, -⟩
      swap; · cases h
      cases h7; cases h7'
      obtain rfl := ga.inj (h9.symm.trans h9')
      obtain rfl := h6.symm.trans h6'
      subst h11; subst h11'
      exact two h8 n1 n2
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := main nb nb' h2 h3 h2' h3'; exact hne rfl
  · obtain ⟨rfl, rfl⟩ := main nb nb'.symm h2 h3 h3' h2'
    -- both orders: impossible
    obtain ⟨a1, a2⟩ := h4
    obtain ⟨b1, b2⟩ := h4'
    have hm := ok.marks (jv := jv) (sn := sn) (q := q) ga hL
    rcases a2 with a2 | ⟨w, w', p1, p2, p3⟩
    · exact a2 b1
    rcases b2 with b2 | ⟨w₁, w₁', p1', p2', p3'⟩
    · exact b2 a1
    have same : ∀ {a b : F.P} {i σ}, (Y.mrk ctr jv sn a : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, σ) → (Y.mrk ctr jv sn b : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (ρ, .inl i, σ) → a = b := by
      intro a b i σ g1 g2
      obtain ⟨-, -, g3⟩ := mk_var ok tk hj g1
      obtain ⟨-, -, g4⟩ := mk_var ok tk hj g2
      rcases g3 with ⟨rfl, -, g3⟩ | ⟨γ, τ, rfl, -, g3, -, g5⟩ <;> rcases g4 with ⟨g6, -, g4⟩ | ⟨γ', τ', g6, -, g4, -, g7⟩
      · exact g3.symm.trans g4
      · cases g6
      · cases g6
      · cases g6; rw [g5, g7, ga.inj (g3.symm.trans g4)]
    rw [same p2 p3', same p3 p2'] at p1
    exact UF.par_asymm p1 p1'
end
end LargeTrees.LongChains
