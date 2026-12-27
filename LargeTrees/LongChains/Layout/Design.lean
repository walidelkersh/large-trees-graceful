import LargeTrees.LongChains.Layout.Bundles
import LargeTrees.LongChains.Layout.PrelabelledHubs
import LargeTrees.LongChains.Layout.TiltedRows

/-!
# Classes 3/4: the design of a layout

`Dsg F`: every gadget has one block that carries its sides (`ho`), every link gadget one block that carries its centre (`ce`); long units are cut into blocks of 8 packets. Block 0 and the last block are plain, block 1 is the tilt block.
`Dsg.Ok`: conditions on units only (kinds of units, links between units, blocks used once). From them all conditions of `lay3` on places of packets follow: `Dsg.gads`, `Dsg.lok`, `Dsg.tok`, `Dsg.fo`, `Dsg.rl`, `Dsg.lfz`, `Dsg.lfr`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

/-- Recursion along a rank. -/
theorem rk_rec {α β : Type} (rk : α → ℕ) (par : α → Option α) (hp : ∀ a b, par a = some b → rk b < rk a) (f : α → Option β → β) : ∃ g : α → β, ∀ a, g a = f a ((par a).map g) := by
  let S : ℕ → α → β := fun n => Nat.rec (fun a => f a none) (fun _ g a => f a ((par a).map g)) n
  have h1 : ∀ n a, rk a < n → ∀ m, rk a < m → S n a = S m a := by
    intro n
    induction n with
    | zero => intro a h; omega
    | succ n ih =>
      intro a h m hm
      obtain ⟨m, rfl⟩ : ∃ m', m = m'+1 := ⟨m-1, by omega⟩
      show f a ((par a).map (S n)) = f a ((par a).map (S m))
      rcases h2 : par a with _ | b
      · rfl
      · have := hp a b h2
        exact congrArg (f a) (congrArg some (ih b (by omega) m (by omega)))
  refine ⟨fun a => S (rk a + 1) a, fun a => ?_⟩
  show f a ((par a).map (S (rk a))) = _
  rcases h2 : par a with _ | b
  · rfl
  · exact congrArg (f a) (congrArg some (h1 _ _ (hp a b h2) _ (Nat.lt_succ_self _)))

/-- Data of a layout: long units `lg`, rows `base`, halves `hf`, frozen units `fz`, spikes `su`, bundles `cu`, `pu`, main links `mn`, blocks `ho`, `ce`, `rp`, holes `zk`, tilts `tl`, `tq`, parities `dp`. -/
structure Dsg {X : Type} (F : UF X) (R Λ Ix 𝔹 C : Type) where
  Zb : ℕ
  n₁ : ℕ
  lg : X → Prop
  base : X → Option R
  hf : X → Bool
  fz : X → Prop
  su : ℕ → X
  cu : 𝔹 → C → X
  pu : 𝔹 → X
  mn : Λ → Prop
  ho : {v : F.P // ¬ lg v.1} ⊕ Λ → X × ℕ
  ce : Λ → X × ℕ
  rp : ℕ → X × ℕ
  zk : X → Option Ix
  tl : X → Prop
  tq : X → Prop
  dp : X → ℕ

namespace Dsg
variable {X R Λ Ix 𝔹 C E : Type} {F : UF X} (D : Dsg F R Λ Ix 𝔹 C) (K : Fk C E) (s c₀ m' : ℕ)

/-- Gadgets: one for every packet of a short unit, and the links. -/
abbrev G : Type := {v : F.P // ¬ D.lg v.1} ⊕ Λ

def ctr : D.G → F.P
  | .inl v => v.1
  | .inr l => F.pk (D.ce l).1 (8*(D.ce l).2+3)
/-- Main gadgets. -/
def mg : D.G → Prop
  | .inl v => D.base v.1.1 ≠ none
  | .inr l => D.mn l
/-- The sides are not in the path of a bundle. -/
def hd (γ : D.G) : Prop := ¬ ∃ r c, (D.ctr γ).1 = D.cu r c
def ep (γ : D.G) : ℕ := if D.mg γ then (D.dp (D.ctr γ).1 + (D.ctr γ).2.1 + D.dp (D.ho γ).1 + 1) % 2 else 0
def sd (γ : D.G) (σ : Bool) : F.P := if h : ∃ r c, (D.ctr γ).1 = D.cu r c then F.pk (D.pu h.choose) (8*D.Zb+1 + K.fl (h.choose_spec.choose, σ)) else
  F.pk (D.ho γ).1 (8*(D.ho γ).2 + (1 + D.ep γ + if σ then 4 else 0))
/-- Spikes that are forced. -/
def sk (x : X) : Prop := ∃ i, fok s c₀ (.g i none) ∧ x = D.su i
/-- Units with greedy ends. -/
def gk (x : X) : Prop := D.base x = none ∧ (D.lg x ∨ ¬ D.fz x ∧ ¬ D.sk s c₀ x ∧ ∀ r c, x ≠ D.cu r c)

/-- Forced packets of the start. -/
def Zs (v : F.P) : Prop := v = F.pk F.x₀ 0 ∨ (v.1 = F.x₀ ∧ 8 ≤ v.2.1 ∧ v.2.1 ≤ 8+s+2) ∨ ∃ γ, D.sk s c₀ (D.ctr γ).1 ∧ (v = D.ctr γ ∨ ∃ σ, v = D.sd K γ σ)
/-- Forced packets. -/
def Zp (v : F.P) : Prop := D.Zs K s c₀ v ∨ ∃ γ, D.fz (D.ctr γ).1 ∧ (v = D.ctr γ ∨ ∃ σ, v = D.sd K γ σ)

def bk (x : X) (z : ℕ) : Bk D.G := if h : ∃ γ, D.mg γ ∧ D.ho γ = (x, z) then .sd h.choose else
  if (∃ γ, ¬ D.mg γ ∧ D.hd γ ∧ D.ho γ = (x, z)) ∨ (∃ l, ¬ D.mn l ∧ D.ce l = (x, z)) then .gr else if h : ∃ k < m', D.rp k = (x, z) then .re h.choose else .pl

def sp (x : X) (k : ℕ) : Sts R D.G Ix 𝔹 K.J := if h : ∃ r c, x = D.cu r c then .b h.choose (.inl h.choose_spec.choose) none else
  if h : ∃ r, x = D.pu r ∧ 8*D.Zb+1 ≤ k ∧ k < 8*D.Zb+1+K.n then .b h.choose (K.loc ⟨k-(8*D.Zb+1), by have := h.choose_spec; omega⟩).1 (K.loc ⟨k-(8*D.Zb+1), by have := h.choose_spec; omega⟩).2 else
  if D.Zp K s c₀ (F.pk x k) then .z else .g

/-- The layout. -/
def lay : Lay X R D.G Ix 𝔹 K.J := ⟨D.Zb, D.n₁, D.base, D.hf, D.bk m', D.ep, D.zk, D.sp K s c₀⟩
def tlt : Tlt X := ⟨1, D.tl, D.tq, D.dp⟩

/-- Conditions on the units. `ct`: contacts of the spikes, `kB`: units carried by a greedy unit. A row unit may hang on a constant or on a frozen unit (a hub). -/
structure Wk (ct : ℕ → ℤ) (kB : ℕ) : Prop where
  z4 : 4 ≤ D.Zb ∧ s + 12 ≤ 8*D.Zb ∧ 0 < D.n₁
  ll : ∀ x, D.lg x → 8*D.Zb + 2*D.n₁ + 6 < F.len x ∧ 8*D.Zb + 2 + K.n < F.len x
  ls : ∀ x, ¬ D.lg x → F.len x ≤ 2
  x0 : D.lg F.x₀ ∧ D.base F.x₀ = none
  lnk : ∀ x y c c', F.up x = some (.inr y) → D.base x = some c → D.base y = some c' → c = c' ∧ D.hf x = D.hf y
  con : ∀ x c, F.up x = some (.inl c) → (∀ r c, x ≠ D.cu r c) ∧ (D.base x ≠ none → F.len x = 1 ∧ ∀ y, F.up y = some (.inr x) → ¬ D.fz y)
  fz1 : ∀ x, D.fz x → ¬ D.lg x ∧ D.base x = none ∧ (∀ r c, x ≠ D.cu r c) ∧ ¬ D.sk s c₀ x
  su1 : ∀ i < s, ¬ D.lg (D.su i) ∧ D.base (D.su i) = none ∧ F.len (D.su i) = 1 ∧ F.up (D.su i) = some (.inl (ct i)) ∧ ∀ r c, D.su i ≠ D.cu r c
  su2 : ∀ i < s, ∀ j < s, D.su i = D.su j → i = j
  cu1 : ∀ r c, ¬ D.lg (D.cu r c) ∧ F.len (D.cu r c) = 1 ∧ D.base (D.cu r c) = none
  cu2 : ∀ r r' c c', D.cu r c = D.cu r' c' → r = r' ∧ c = c'
  pu1 : ∀ r, D.lg (D.pu r) ∧ D.base (D.pu r) = none ∧ D.pu r ≠ F.x₀
  pu2 : ∀ r r', D.pu r = D.pu r' → r = r'
  be : ∀ r e, F.up (D.cu r (K.e1 e)) = some (.inr (D.cu r (K.e2 e))) ∨ F.up (D.cu r (K.e2 e)) = some (.inr (D.cu r (K.e1 e)))
  bu : ∀ r r' c c', F.up (D.cu r c) = some (.inr (D.cu r' c')) → r = r' ∧ ∃ e, (K.e1 e = c ∧ K.e2 e = c') ∨ (K.e1 e = c' ∧ K.e2 e = c)
  bg : ∀ x y, F.up x = some (.inr y) → ∀ r c, (x = D.cu r c → (∃ r' c', y = D.cu r' c') ∨ D.gk s c₀ y) ∧ (y = D.cu r c → (∃ r' c', x = D.cu r' c') ∨ D.gk s c₀ x)
  sm : ∀ x y, D.sk s c₀ y → F.up x = some (.inr y) → D.base x = none
  tight : ∀ x c w w', D.base x = some c → D.fz w → D.fz w' → (F.up x = some (.inr w) ∨ F.up w = some (.inr x)) → (F.up x = some (.inr w') ∨ F.up w' = some (.inr x)) → w = w'
  kid : ∀ y, D.gk s c₀ y → ∀ T : Finset X, (∀ x ∈ T, F.up x = some (.inr y) ∧ ¬ D.gk s c₀ x) → T.card ≤ kB
  ho1 : ∀ γ, D.hd γ → D.lg (D.ho γ).1 ∧ 2 ≤ (D.ho γ).2 ∧ (D.ho γ).2 + 1 < D.Zb ∧ ((D.ho γ).1 = F.x₀ → s + 12 ≤ 8*(D.ho γ).2)
  ho2 : ∀ γ γ', D.hd γ → D.hd γ' → D.ho γ = D.ho γ' → γ = γ'
  ce1 : ∀ l, D.lg (D.ce l).1 ∧ 2 ≤ (D.ce l).2 ∧ (D.ce l).2 + 1 < D.Zb ∧ ((D.ce l).1 = F.x₀ → s + 12 ≤ 8*(D.ce l).2)
  ce2 : ∀ l l', D.ce l = D.ce l' → l = l'
  hc : ∀ γ l, D.hd γ → D.ho γ ≠ D.ce l
  rp1 : ∀ k < m', D.lg (D.rp k).1 ∧ D.base (D.rp k).1 ≠ none ∧ 2 ≤ (D.rp k).2 ∧ (D.rp k).2 + 1 < D.Zb
  rp2 : ∀ k < m', ∀ k' < m', D.rp k = D.rp k' → k = k'
  rh : ∀ k < m', (∀ γ, D.hd γ → D.ho γ ≠ D.rp k) ∧ ∀ l, D.ce l ≠ D.rp k
  hm : ∀ v c, D.base v.1.1 = some c → D.base (D.ho (.inl v)).1 = some c ∧ D.hf (D.ho (.inl v)).1 = !D.hf v.1.1
  hn : ∀ v, D.base v.1.1 = none → D.hd (.inl v) → D.base (D.ho (.inl v)).1 = none
  hx : ∀ v, D.sk s c₀ v.1.1 → (D.ho (.inl v)).1 = F.x₀
  lm : ∀ l, D.mn l → ∃ c, D.base (D.ce l).1 = some c ∧ D.base (D.ho (.inr l)).1 = some c ∧ D.hf (D.ho (.inr l)).1 = !D.hf (D.ce l).1
  tl1 : ∀ x, D.tl x → F.len x = 1 ∧ D.base x ≠ none ∧ ∀ y, F.up y = some (.inr x) → ¬ D.tl y
  tq1 : ∀ x, D.tq x → D.lg x ∧ D.base x ≠ none
  dp1 : ∀ x y, F.up x = some (.inr y) → D.dp x % 2 = (D.dp y + F.len y) % 2
  zk1 : ∀ x i, D.zk x = some i → D.lg x
  zk2 : ∀ x x' i, D.zk x = some i → D.zk x' = some i → x = x'

/-- Class 3: no row unit hangs on a constant, tilted units are leaves below a unit of the row. -/
structure Ok (ct : ℕ → ℤ) (kB : ℕ) : Prop extends D.Wk K s c₀ m' ct kB where
  con3 : ∀ x c, F.up x = some (.inl c) → D.base x = none ∧ (D.lg x ∨ D.fz x ∨ D.sk s c₀ x)
  tl3 : ∀ x, D.tl x → F.len x = 1 ∧ D.base x ≠ none ∧ (∃ y, F.up x = some (.inr y) ∧ D.base y ≠ none) ∧ ∀ y, F.up y ≠ some (.inr x)
  con := fun x c h => ⟨fun r c' e => by
    rcases (con3 x c h).2 with h1 | h1 | ⟨i, h1, h2⟩
    exacts [(cu1 r c').1 (e ▸ h1), (fz1 x h1).2.2.1 r c' e, (su1 i h1.1).2.2.2.2 r c' (h2.symm.trans e)], fun h1 => absurd (con3 x c h).1 h1⟩
  tl1 := fun x h => ⟨(tl3 x h).1, (tl3 x h).2.1, fun y hy => absurd hy ((tl3 x h).2.2.2 y)⟩

variable {D K s c₀ m'} {ct : ℕ → ℤ} {kB : ℕ}

theorem pk_one {x : X} {v : F.P} (h : F.len x = 1) (hv : v.1 = x) : v = F.pk x 0 := by
  subst hv
  have h1 := v.2.2
  rw [← UF.pk_self v, show v.2.1 = 0 by omega]; rfl

theorem sd_h {γ : D.G} (h : D.hd γ) (σ : Bool) : D.sd K γ σ = F.pk (D.ho γ).1 (8*(D.ho γ).2 + (1 + D.ep γ + if σ then 4 else 0)) := dif_neg h
theorem ep_le (γ : D.G) : D.ep γ ≤ 1 := by unfold ep; split_ifs <;> omega
theorem ep_0 {γ : D.G} (h : ¬ D.mg γ) : D.ep γ = 0 := if_neg h
theorem hd_mg {γ : D.G} (ok : D.Wk K s c₀ m' ct kB) (h : D.mg γ) : D.hd γ := fun ⟨r, c, h1⟩ => by
  rcases γ with v | l
  · exact h (by rw [show v.1.1 = _ from h1]; exact (ok.cu1 r c).2.2)
  · exact (ok.cu1 r c).1 (h1 ▸ (ok.ce1 l).1)
theorem hd_r (ok : D.Wk K s c₀ m' ct kB) (l : Λ) : D.hd (.inr l) := fun ⟨r, c, h1⟩ => (ok.cu1 r c).1 (h1 ▸ (ok.ce1 l).1)

namespace Wk
variable (ok : D.Wk K s c₀ m' ct kB)
include ok

theorem sd_b {γ : D.G} {r : 𝔹} {c : C} (h : (D.ctr γ).1 = D.cu r c) (σ : Bool) : D.sd K γ σ = F.pk (D.pu r) (8*D.Zb+1 + K.fl (c, σ)) := by
  have h0 : ∃ r c, (D.ctr γ).1 = D.cu r c := ⟨r, c, h⟩
  have h1 := h0.choose_spec.choose_spec
  obtain ⟨h2, h3⟩ := ok.cu2 _ _ _ _ (h1.symm.trans h)
  unfold sd; rw [dif_pos h0]
  rw [h3, h2]

/-- Places in blocks. -/
theorem pl {x x' : X} (h : D.lg x) (h' : D.lg x') {z z' p p' : ℕ} (hz : z < D.Zb) (hz' : z' < D.Zb) (hp : p < 8) (hp' : p' < 8) (e : F.pk x (8*z+p) = F.pk x' (8*z'+p')) : (x, z) = (x', z') ∧ p = p' := by
  have h1 := (ok.ll x h).1; have h2 := (ok.ll x' h').1
  obtain ⟨rfl, h3⟩ := UF.pk_inj (by omega) (by omega) e
  have : z = z' := by omega
  subst this
  exact ⟨rfl, by omega⟩

omit ok in
theorem ctr_short (v : {v : F.P // ¬ D.lg v.1}) {x : X} (h : D.lg x) (k : ℕ) : D.ctr (.inl v) ≠ F.pk x k := fun e => v.2 (by rw [show v.1 = F.pk x k from e]; exact h)

theorem side_lg (γ : D.G) (σ : Bool) : D.lg (D.sd K γ σ).1 := by
  by_cases h : D.hd γ
  · rw [sd_h h]; exact (ok.ho1 γ h).1
  · obtain ⟨r, c, h⟩ := not_not.1 h; rw [ok.sd_b h]; exact (ok.pu1 r).1

/-- **Gadgets.** -/
theorem gads (hK : ∀ x y, K.fl x = K.fl y → x = y) (hf : ∀ x, K.fl x < K.n) : Gads D.ctr (D.sd K) where
  inj γ γ' e := by
    rcases γ with v | l <;> rcases γ' with v' | l'
    · exact congrArg _ (Subtype.ext e)
    · exact absurd e (Dsg.Wk.ctr_short v (ok.ce1 l').1 _)
    · exact absurd e.symm (Dsg.Wk.ctr_short v' (ok.ce1 l).1 _)
    · have h1 := ok.ce1 l; have h2 := ok.ce1 l'
      exact congrArg _ (ok.ce2 _ _ (ok.pl h1.1 h2.1 (by omega) (by omega) (by norm_num) (by norm_num) e).1)
  sinj γ σ γ' σ' e := by
    have key : ∀ {γ γ' : D.G} {σ σ'}, D.hd γ → ¬ D.hd γ' → D.sd K γ σ ≠ D.sd K γ' σ' := fun {γ γ' σ σ'} h h' e => by
      obtain ⟨r, c, h'⟩ := not_not.1 h'
      rw [sd_h h, ok.sd_b h'] at e
      have h1 := ok.ho1 γ h; have h2 := (ok.ll _ h1.1).1; have h3 := (ok.ll _ (ok.pu1 r).1).2; have h4 := hf (c, σ'); have h5 := ep_le γ
      have := (UF.pk_inj (by split_ifs <;> omega) (by omega) e).2
      split_ifs at this <;> omega
    by_cases h : D.hd γ <;> by_cases h' : D.hd γ'
    · rw [sd_h h, sd_h h'] at e
      have h1 := ok.ho1 γ h; have h2 := ok.ho1 γ' h'; have h3 := ep_le γ; have h4 := ep_le γ'
      obtain ⟨h5, h6⟩ := ok.pl h1.1 h2.1 (by omega) (by omega) (by split_ifs <;> omega) (by split_ifs <;> omega) e
      obtain rfl := ok.ho2 _ _ h h' h5
      refine ⟨rfl, ?_⟩
      rcases σ <;> rcases σ' <;> simp at h6 ⊢
    · exact absurd e (key h h')
    · exact absurd e.symm (key h' h)
    · obtain ⟨r, c, h⟩ := not_not.1 h; obtain ⟨r', c', h'⟩ := not_not.1 h'
      rw [ok.sd_b h, ok.sd_b h'] at e
      have h1 := (ok.ll _ (ok.pu1 r).1).2; have h2 := (ok.ll _ (ok.pu1 r').1).2; have h3 := hf (c, σ); have h4 := hf (c', σ')
      obtain ⟨h5, h6⟩ := UF.pk_inj (by omega) (by omega) e
      obtain rfl := ok.pu2 _ _ h5
      have h7 := hK _ _ (show K.fl (c, σ) = K.fl (c', σ') by omega)
      simp only [Prod.mk.injEq] at h7
      obtain ⟨rfl, rfl⟩ := h7
      refine ⟨?_, rfl⟩
      rcases γ with v | l
      · rcases γ' with v' | l'
        · refine congrArg _ (Subtype.ext ?_)
          have k1 : v.1.1 = D.cu r c := h
          have k2 : v'.1.1 = D.cu r c := h'
          rw [pk_one (ok.cu1 r c).2.1 k1, pk_one (ok.cu1 r c).2.1 k2]
        · exact absurd ⟨r, c, h'⟩ (hd_r ok l')
      · exact absurd ⟨r, c, h⟩ (hd_r ok l)
  cs γ γ' σ e := by
    rcases γ with v | l
    · exact v.2 (by rw [show v.1 = _ from e]; exact ok.side_lg _ _)
    · have h1 := ok.ce1 l; have h2 := (ok.ll _ h1.1).1
      by_cases h : D.hd γ'
      · rw [sd_h h] at e
        have h3 := ok.ho1 γ' h; have h4 := ep_le γ'
        exact ok.hc _ _ h (ok.pl h1.1 h3.1 (by omega) (by omega) (by norm_num) (by split_ifs <;> omega) e).1.symm
      · obtain ⟨r, c, h⟩ := not_not.1 h
        rw [ok.sd_b h] at e
        have h3 := (ok.ll _ (ok.pu1 r).1).2; have h4 := hf (c, σ)
        have := (UF.pk_inj (by omega) (by omega) e).2; omega

/-! ### Statuses -/

theorem no_cu {x : X} (h : D.lg x) : ¬ ∃ r c, x = D.cu r c := fun ⟨r, c, e⟩ => (ok.cu1 r c).1 (e ▸ h)

theorem bk_sd {γ : D.G} (h : D.mg γ) {x : X} {z : ℕ} (e : D.ho γ = (x, z)) : D.bk m' x z = .sd γ := by
  have h1 : ∃ γ, D.mg γ ∧ D.ho γ = (x, z) := ⟨γ, h, e⟩
  unfold bk; rw [dif_pos h1]
  exact congrArg _ (ok.ho2 _ _ (hd_mg ok h1.choose_spec.1) (hd_mg ok h) (h1.choose_spec.2.trans e.symm))
omit ok in
theorem bk_of {x : X} {z : ℕ} {γ : D.G} (h : D.bk m' x z = .sd γ) : D.mg γ ∧ D.ho γ = (x, z) := by
  unfold bk at h
  split_ifs at h with h1
  cases h; exact h1.choose_spec
theorem bk_gr {x : X} {z : ℕ} (h : (∃ γ, ¬ D.mg γ ∧ D.hd γ ∧ D.ho γ = (x, z)) ∨ ∃ l, ¬ D.mn l ∧ D.ce l = (x, z)) : D.bk m' x z = .gr := by
  unfold bk; rw [dif_neg, if_pos h]
  rintro ⟨γ, h1, h2⟩
  rcases h with ⟨γ', h3, h4, h5⟩ | ⟨l, -, h5⟩
  · obtain rfl := ok.ho2 _ _ (hd_mg ok h1) h4 (h2.trans h5.symm); exact h3 h1
  · exact ok.hc _ _ (hd_mg ok h1) (h2.trans h5.symm)
theorem bk_re {k : ℕ} (hk : k < m') : D.bk m' (D.rp k).1 (D.rp k).2 = .re k := by
  have h1 : ∃ k' < m', D.rp k' = ((D.rp k).1, (D.rp k).2) := ⟨k, hk, rfl⟩
  unfold bk; rw [dif_neg, if_neg, dif_pos h1]
  · exact congrArg _ (ok.rp2 _ h1.choose_spec.1 _ hk h1.choose_spec.2)
  · rintro (⟨γ, -, h2, h3⟩ | ⟨l, -, h3⟩)
    exacts [(ok.rh k hk).1 _ h2 h3, (ok.rh k hk).2 _ h3]
  · rintro ⟨γ, h2, h3⟩; exact (ok.rh k hk).1 _ (hd_mg ok h2) h3
omit ok in
theorem bk_re' {x : X} {z k : ℕ} (h : D.bk m' x z = .re k) : k < m' ∧ D.rp k = (x, z) := by
  unfold bk at h
  split_ifs at h with h1 h2 h3
  cases h; exact h3.choose_spec
/-- Blocks without entries are plain. -/
theorem bk_pl {x : X} {z : ℕ} (h1 : ∀ γ, D.hd γ → D.ho γ ≠ (x, z)) (h2 : ∀ l, ¬ D.mn l → D.ce l ≠ (x, z)) (h3 : ∀ k < m', D.rp k ≠ (x, z)) : D.bk m' x z = .pl := by
  unfold bk; rw [dif_neg fun ⟨γ, h, e⟩ => h1 γ (hd_mg ok h) e, if_neg, dif_neg fun ⟨k, h, e⟩ => h3 k h e]
  rintro (⟨γ, -, h, e⟩ | ⟨l, h, e⟩)
  exacts [h1 γ h e, h2 l h e]
theorem bk_edge {x : X} {z : ℕ} (h : z < 2 ∨ D.Zb ≤ z + 1) : D.bk m' x z = .pl := ok.bk_pl
  (fun γ h1 e => by have := ok.ho1 γ h1; rw [e] at this; obtain ⟨-, h2, h3, -⟩ := this; dsimp only at h2 h3; omega)
  (fun l _ e => by have := ok.ce1 l; rw [e] at this; obtain ⟨-, h2, h3, -⟩ := this; dsimp only at h2 h3; omega)
  fun k hk e => by have := ok.rp1 k hk; rw [e] at this; obtain ⟨-, -, h2, h3⟩ := this; dsimp only at h2 h3; omega

/-- Statuses outside the rows. -/
theorem sp_cu {r c} (k : ℕ) : D.sp K s c₀ (D.cu r c) k = .b r (.inl c) none := by
  have h : ∃ r' c', D.cu r c = D.cu r' c' := ⟨r, c, rfl⟩
  unfold sp; rw [dif_pos h]
  obtain ⟨h1, h2⟩ := ok.cu2 _ _ _ _ h.choose_spec.choose_spec
  rw [← h2, ← h1]
theorem sp_pu {r} (p : Fin K.n) : D.sp K s c₀ (D.pu r) (8*D.Zb+1+p) = .b r (K.loc p).1 (K.loc p).2 := by
  have h : ∃ r', D.pu r = D.pu r' ∧ 8*D.Zb+1 ≤ 8*D.Zb+1+p.1 ∧ 8*D.Zb+1+p.1 < 8*D.Zb+1+K.n := ⟨r, rfl, by omega, by omega⟩
  unfold sp; rw [dif_neg (ok.no_cu (ok.pu1 r).1), dif_pos h]
  have h1 := ok.pu2 _ _ h.choose_spec.1
  have h2 : (⟨8*D.Zb+1+p.1-(8*D.Zb+1), by omega⟩ : Fin K.n) = p := Fin.ext (by show 8*D.Zb+1+p.1-(8*D.Zb+1) = p.1; omega)
  rw [h2, ← h1]
omit ok in
theorem sp_o {x : X} {k : ℕ} (h1 : ¬ ∃ r c, x = D.cu r c) (h2 : ∀ r, x = D.pu r → 8*D.Zb+1 ≤ k → ¬ k < 8*D.Zb+1+K.n) : D.sp K s c₀ x k = if D.Zp K s c₀ (F.pk x k) then .z else .g := by
  unfold sp; rw [dif_neg h1, dif_neg fun ⟨r, a, b, c⟩ => h2 r a b c]
theorem sp_b {x : X} {k : ℕ} {r i σ} (h : D.sp K s c₀ x k = .b r i σ) : (∃ c, x = D.cu r c ∧ i = .inl c ∧ σ = none) ∨ ∃ p : Fin K.n, x = D.pu r ∧ k = 8*D.Zb+1+p ∧ i = (K.loc p).1 ∧ σ = (K.loc p).2 := by
  by_cases h1 : ∃ r c, x = D.cu r c
  · obtain ⟨r', c, rfl⟩ := h1
    rw [ok.sp_cu] at h; cases h; exact .inl ⟨c, rfl, rfl, rfl⟩
  by_cases h2 : ∃ r, x = D.pu r ∧ 8*D.Zb+1 ≤ k ∧ k < 8*D.Zb+1+K.n
  · obtain ⟨r', rfl, h3, h4⟩ := h2
    obtain ⟨p, rfl⟩ : ∃ p : Fin K.n, k = 8*D.Zb+1+p := ⟨⟨k-(8*D.Zb+1), by omega⟩, by show k = 8*D.Zb+1+(k-(8*D.Zb+1)); omega⟩
    rw [ok.sp_pu] at h; cases h; exact .inr ⟨p, rfl, rfl, rfl, rfl⟩
  · rw [Dsg.Wk.sp_o h1 fun r a b c => h2 ⟨r, a, b, c⟩] at h; split_ifs at h
omit ok in
theorem sp_r (x : X) (k : ℕ) : D.sp K s c₀ x k = .g ∨ D.sp K s c₀ x k = .z ∨ ∃ r j σ, D.sp K s c₀ x k = .b r j σ := by
  unfold sp; split_ifs
  exacts [.inr (.inr ⟨_, _, _, rfl⟩), .inr (.inr ⟨_, _, _, rfl⟩), .inr (.inl rfl), .inl rfl]

theorem ho_mg {γ : D.G} (h : D.mg γ) {c : R} (hb : D.base (D.ho γ).1 = some c) : D.base (D.ctr γ).1 = some c ∧ D.hf (D.ho γ).1 = !D.hf (D.ctr γ).1 := by
  rcases γ with v | l
  · obtain ⟨c', h1⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨h2, h3⟩ := ok.hm v c' h1
    cases h2.symm.trans hb; exact ⟨h1, h3⟩
  · obtain ⟨c', h1, h2, h3⟩ := ok.lm l h
    cases h2.symm.trans hb; exact ⟨h1, h3⟩

omit ok in
theorem sa_b {x : X} {c : R} (hb : D.base x = some c) {z p : ℕ} (hz : z < D.Zb) (hp : p < 8) : (D.lay K s c₀ m').sa x (8*z+p) = (D.lay K s c₀ m').bs c (D.bk m' x z) p := by
  rw [Lay.sa_blk (Y := D.lay K s c₀ m') hb (show 8*z+p < 8*D.Zb by omega), show (8*z+p)/8 = z by omega, show (8*z+p)%8 = p by omega]; rfl

/-- Centres of main gadgets are main packets. -/
theorem ctr_m {γ : D.G} (h : D.mg γ) {c : R} (hb : D.base (D.ctr γ).1 = some c) : (D.lay K s c₀ m').st (D.ctr γ) = .m c := by
  have h4 := ok.z4
  rcases γ with v | l
  · have h1 : v.1.2.1 < 8 := by have := v.1.2.2; have := ok.ls _ v.2; omega
    exact Lay.end0 (Y := D.lay K s c₀ m') hb (by show 0 < D.Zb; omega) (ok.bk_edge (.inl (by norm_num))) h1
  · have h1 := ok.ce1 l; have h2 := (ok.ll _ h1.1).1
    show (D.lay K s c₀ m').st (F.pk _ _) = _
    rw [Lay.st_pk (by omega), Dsg.Wk.sa_b (x := (D.ce l).1) hb (by omega) (by norm_num)]
    rw [show D.bk m' (D.ce l).1 (D.ce l).2 = .pl from ok.bk_pl (fun γ h3 => ok.hc γ l h3) (fun l' h3 e => h3 (ok.ce2 _ _ e ▸ h)) fun k hk e => (ok.rh k hk).2 l e.symm]
    rfl

/-! ### Forced packets -/

/-- Gadgets with a forced centre. -/
theorem zg {γ : D.G} (h : D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1) : ¬ D.lg (D.ctr γ).1 ∧ ¬ D.mg γ ∧ D.hd γ ∧ D.base (D.ho γ).1 = none := by
  have h1 : ¬ D.lg (D.ctr γ).1 ∧ D.base (D.ctr γ).1 = none ∧ D.hd γ := by
    rcases h with ⟨i, h1, h2⟩ | h
    · have h3 := ok.su1 i h1.1
      unfold hd; rw [h2]; exact ⟨h3.1, h3.2.1, fun ⟨r, c, e⟩ => h3.2.2.2.2 r c e⟩
    · have h3 := ok.fz1 _ h; exact ⟨h3.1, h3.2.1, fun ⟨r, c, e⟩ => h3.2.2.1 r c e⟩
  obtain ⟨h1, h2, h3⟩ := h1
  rcases γ with v | l
  · exact ⟨h1, fun h4 => h4 h2, h3, ok.hn v h2 h3⟩
  · exact absurd (ok.ce1 l).1 h1

omit ok in
theorem sd_n {γ : D.G} (h : ¬ D.mg γ) (h' : D.hd γ) (σ : Bool) : D.sd K γ σ = F.pk (D.ho γ).1 (8*(D.ho γ).2 + (1 + if σ then 4 else 0)) := by rw [sd_h h', ep_0 h]

theorem zx_lg {P : D.G → Prop} (hP : ∀ γ, P γ → D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1) {x : X} (h : D.lg x) {k : ℕ} (hk : k < F.len x) :
    (∃ γ, P γ ∧ (F.pk x k = D.ctr γ ∨ ∃ σ, F.pk x k = D.sd K γ σ)) ↔ ∃ γ, P γ ∧ ∃ σ : Bool, (D.ho γ).1 = x ∧ k = 8*(D.ho γ).2 + (1 + if σ then 4 else 0) := by
  constructor
  · rintro ⟨γ, h1, h2 | ⟨σ, h2⟩⟩
    · exact absurd h (by rw [show x = (D.ctr γ).1 from congrArg Sigma.fst h2]; exact (ok.zg (hP γ h1)).1)
    · obtain ⟨-, h3, h4, -⟩ := ok.zg (hP γ h1)
      rw [Dsg.Wk.sd_n h3 h4] at h2
      have h5 := ok.ho1 γ h4; have h6 := (ok.ll _ h5.1).1
      obtain ⟨h7, h8⟩ := UF.pk_inj hk (by split_ifs <;> omega) h2
      exact ⟨γ, h1, σ, h7.symm, h8⟩
  · rintro ⟨γ, h1, σ, rfl, rfl⟩
    obtain ⟨-, h3, h4, -⟩ := ok.zg (hP γ h1)
    exact ⟨γ, h1, .inr ⟨σ, (Dsg.Wk.sd_n h3 h4 σ).symm⟩⟩

theorem zx_sh {P : D.G → Prop} {x : X} (h : ¬ D.lg x) {k : ℕ} :
    (∃ γ, P γ ∧ (F.pk x k = D.ctr γ ∨ ∃ σ, F.pk x k = D.sd K γ σ)) ↔ P (.inl ⟨F.pk x k, h⟩) := by
  constructor
  · rintro ⟨γ, h1, h2 | ⟨σ, h2⟩⟩
    · rcases γ with v | l
      · rwa [show (⟨F.pk x k, h⟩ : {v : F.P // ¬ D.lg v.1}) = v from Subtype.ext h2]
      · exact absurd (ok.ce1 l).1 (by rw [← show x = (D.ce l).1 from congrArg Sigma.fst h2]; exact h)
    · exact absurd (ok.side_lg γ σ) (by rw [← h2]; exact h)
  · exact fun h1 => ⟨_, h1, .inl rfl⟩

theorem zs_lg {x : X} (h : D.lg x) {k : ℕ} (hk : k < F.len x) : D.Zs K s c₀ (F.pk x k) ↔ (x = F.x₀ ∧ (k = 0 ∨ 8 ≤ k ∧ k ≤ 8+s+2)) ∨ ∃ γ, D.sk s c₀ (D.ctr γ).1 ∧ ∃ σ : Bool, (D.ho γ).1 = x ∧ k = 8*(D.ho γ).2 + (1 + if σ then 4 else 0) := by
  unfold Zs; rw [ok.zx_lg (fun γ h => .inl h) h hk, UF.pk_snd hk]
  constructor
  · rintro (h1 | h1 | h1)
    · obtain ⟨h2, h3⟩ := UF.pk_inj hk (F.pos _) h1; exact .inl ⟨h2, .inl h3⟩
    · exact .inl ⟨h1.1, .inr h1.2⟩
    · exact .inr h1
  · rintro (⟨rfl, rfl | h1⟩ | h1)
    exacts [.inl rfl, .inr (.inl ⟨rfl, h1⟩), .inr (.inr h1)]
theorem zs_sh {x : X} (h : ¬ D.lg x) {k : ℕ} : D.Zs K s c₀ (F.pk x k) ↔ D.sk s c₀ x := by
  unfold Zs; rw [ok.zx_sh h]
  have h0 : x ≠ F.x₀ := fun e => h (e ▸ ok.x0.1)
  constructor
  · rintro (h1 | h1 | h1)
    exacts [absurd (congrArg Sigma.fst h1) h0, absurd h1.1 h0, h1]
  · exact fun h1 => .inr (.inr h1)
theorem zp_lg {x : X} (h : D.lg x) {k : ℕ} (hk : k < F.len x) : D.Zp K s c₀ (F.pk x k) ↔ (x = F.x₀ ∧ (k = 0 ∨ 8 ≤ k ∧ k ≤ 8+s+2)) ∨ ∃ γ, (D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1) ∧ ∃ σ : Bool, (D.ho γ).1 = x ∧ k = 8*(D.ho γ).2 + (1 + if σ then 4 else 0) := by
  unfold Zp; rw [ok.zs_lg h hk, ok.zx_lg (fun γ h => .inr h) h hk, or_assoc]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro (⟨γ, h1, h2⟩ | ⟨γ, h1, h2⟩)
    exacts [⟨γ, .inl h1, h2⟩, ⟨γ, .inr h1, h2⟩]
  · rintro ⟨γ, h1 | h1, h2⟩
    exacts [.inl ⟨γ, h1, h2⟩, .inr ⟨γ, h1, h2⟩]
theorem zp_sh {x : X} (h : ¬ D.lg x) {k : ℕ} : D.Zp K s c₀ (F.pk x k) ↔ D.sk s c₀ x ∨ D.fz x := by
  unfold Zp; rw [ok.zs_sh h, ok.zx_sh h]; rfl

/-- Forced packets of a long unit lie in the first blocks. -/
theorem zp_lt {x : X} (h : D.lg x) {k : ℕ} (hk : k < F.len x) (hz : D.Zp K s c₀ (F.pk x k)) : k + 1 < 8*D.Zb := by
  have := ok.z4
  rcases (ok.zp_lg h hk).1 hz with ⟨-, h1⟩ | ⟨γ, h1, σ, -, rfl⟩
  · omega
  · have := ok.ho1 γ (ok.zg h1).2.2.1; split_ifs <;> omega

/-- Children of a row unit that hangs on a constant are not forced. -/
theorem con_z {x y : X} {c : ℤ} {r : R} (h : F.up x = some (.inl c)) (hb : D.base x = some r) (hy : F.up y = some (.inr x)) : (D.lay K s c₀ m').st (F.pk y 0) ≠ .z := fun hz => by
  have h1 := ((ok.con x c h).2 (by rw [hb]; simp)).2 y hy
  rcases hby : D.base y with _ | c'
  · rw [Lay.st_pk (F.pos y), Lay.sa_none (Y := D.lay K s c₀ m') hby 0] at hz
    have h2 : D.Zp K s c₀ (F.pk y 0) := by
      have hz : D.sp K s c₀ y 0 = .z := hz
      unfold sp at hz; split_ifs at hz with _ _ h3; exact h3
    by_cases hl : D.lg y
    · rcases (ok.zp_lg hl (F.pos y)).1 h2 with ⟨h3, -⟩ | ⟨γ, -, σ, -, h3⟩
      · rw [(F.top y).2 h3] at hy; cases hy
      · omega
    · rcases (ok.zp_sh hl).1 h2 with ⟨i, h3, rfl⟩ | h3
      · rw [(ok.su1 i h3.1).2.2.2.1] at hy; cases hy
      · exact h1 h3
  · have h3 : (D.lay K s c₀ m').st (F.pk y 0) = .m c' := by
      have h4 : (F.pk y 0).2.1 < 8 := by rw [UF.pk_snd (F.pos y)]; norm_num
      exact Lay.end0 (Y := D.lay K s c₀ m') hby (by have := ok.z4; show 0 < D.Zb; omega) (ok.bk_edge (.inl (by norm_num))) h4
    rw [h3] at hz; cases hz

/-- **Conditions `Lay.Ok`.** -/
theorem lok : (D.lay K s c₀ m').Ok F D.ctr (D.sd K) where
  Z2 := by have := ok.z4; show 2 ≤ D.Zb; omega
  n1 := ok.z4.2.2
  b0 x := ok.bk_edge (.inl (by norm_num))
  bl x := ok.bk_edge (.inr (by show D.Zb ≤ D.Zb-1+1; omega))
  e1 := ep_le
  len x c h := by
    by_cases h1 : D.lg x
    · have := ok.ll x h1; exact .inr ⟨by show 8*D.Zb < _; omega, fun _ => this.1⟩
    · refine .inl ⟨(ok.ls x h1).trans (by norm_num), ?_⟩
      by_contra h2
      obtain ⟨i, h2⟩ := Option.ne_none_iff_exists'.1 h2
      exact h1 (ok.zk1 x i h2)
  lnk := ok.lnk
  con x c r h hb := ⟨((ok.con x c h).2 (by rw [show D.base x = some r from hb]; simp)).1, fun _ hy => ok.con_z h hb hy⟩
  sp x k _ := Dsg.Wk.sp_r x k
  side x z γ c h hz hB := by
    obtain ⟨h1, h2⟩ := Dsg.Wk.bk_of hB
    have h3 := ok.ho1 γ (hd_mg ok h1)
    have hx : (D.ho γ).1 = x := by rw [h2]
    have hz' : (D.ho γ).2 = z := by rw [h2]
    obtain ⟨h4, h5⟩ := ok.ho_mg h1 (c := c) (by rw [hx]; exact h)
    refine ⟨by have := (ok.ll _ h3.1).1; rw [hx] at this; show 8*D.Zb < _; omega, ok.ctr_m h1 h4, by rw [← hx]; exact h5, fun σ => ?_⟩
    rw [sd_h (hd_mg ok h1), hx, hz']; rfl
  zki := ok.zk2

omit ok in
theorem st_n {x : X} (h : D.base x = none) {k : ℕ} (hk : k < F.len x) : (D.lay K s c₀ m').st (F.pk x k) = D.sp K s c₀ x k := by
  rw [Lay.st_pk hk]; exact Lay.sa_none (Y := D.lay K s c₀ m') h k

/-- Statuses inside the blocks of a long unit outside the rows. -/
theorem st_l {x : X} (h : D.lg x) (hb : D.base x = none) {k : ℕ} (hk : k < F.len x) (hk' : k ≤ 8*D.Zb) : (D.lay K s c₀ m').st (F.pk x k) = if D.Zp K s c₀ (F.pk x k) then .z else .g := by
  rw [Dsg.Wk.st_n hb hk, Dsg.Wk.sp_o (ok.no_cu h) fun r _ h1 => by omega]

/-- Blocks of gadgets outside the rows. -/
theorem st_ho {γ : D.G} (h1 : ¬ D.mg γ) (h2 : D.hd γ) {p : ℕ} (hp : p < 8) :
    (D.lay K s c₀ m').st (F.pk (D.ho γ).1 (8*(D.ho γ).2+p)) = if (D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1) ∧ (p = 1 ∨ p = 5) then .z else .g := by
  have h3 := ok.ho1 γ h2; have h4 := (ok.ll _ h3.1).1
  rcases hb : D.base (D.ho γ).1 with _ | c
  · rw [ok.st_l h3.1 hb (by omega) (by omega)]
    refine if_congr ?_ rfl rfl
    rw [ok.zp_lg h3.1 (by omega)]
    constructor
    · rintro (⟨h5, h6⟩ | ⟨γ', h5, σ, h6, h7⟩)
      · have := h3.2.2.2 h5; omega
      · have h8 := ok.ho1 γ' (ok.zg h5).2.2.1
        obtain rfl := ok.ho2 γ γ' h2 (ok.zg h5).2.2.1 (Prod.ext h6.symm (by split_ifs at h7 <;> omega))
        exact ⟨h5, by split_ifs at h7 <;> omega⟩
    · rintro ⟨h5, h6⟩
      refine .inr ⟨γ, h5, decide (p = 5), rfl, ?_⟩
      rcases h6 with rfl | rfl <;> simp
  · rw [Lay.st_pk (by omega), Dsg.Wk.sa_b hb (by omega) hp, ok.bk_gr (.inl ⟨γ, h1, h2, rfl⟩), if_neg]
    · rfl
    · rintro ⟨h5, -⟩; rw [(ok.zg h5).2.2.2] at hb; cases hb
/-- Centres of links outside the rows are greedy. -/
theorem st_ce {l : Λ} (h1 : ¬ D.mn l) : (D.lay K s c₀ m').st (D.ctr (.inr l)) = .g := by
  have h3 := ok.ce1 l; have h4 := (ok.ll _ h3.1).1
  show (D.lay K s c₀ m').st (F.pk (D.ce l).1 (8*(D.ce l).2+3)) = _
  rcases hb : D.base (D.ce l).1 with _ | c
  · rw [ok.st_l h3.1 hb (by omega) (by omega), if_neg]
    rw [ok.zp_lg h3.1 (by omega)]
    rintro (⟨h5, h6⟩ | ⟨γ', h5, σ, h6, h7⟩)
    · have := h3.2.2.2 h5; omega
    · split_ifs at h7 <;> omega
  · rw [Lay.st_pk (by omega), Dsg.Wk.sa_b hb (by omega) (by norm_num), ok.bk_gr (.inr ⟨l, h1, rfl⟩)]; rfl

/-! ### Ends of the units -/

omit ok in
theorem kinds (x : X) : (∃ c, D.base x = some c) ∨ D.gk s c₀ x ∨ (D.sk s c₀ x ∨ D.fz x) ∨ ∃ r c, x = D.cu r c := by
  rcases h : D.base x with _ | c
  · by_cases h1 : D.fz x
    · exact .inr (.inr (.inl (.inr h1)))
    by_cases h2 : D.sk s c₀ x
    · exact .inr (.inr (.inl (.inl h2)))
    by_cases h3 : ∃ r c, x = D.cu r c
    · exact .inr (.inr (.inr h3))
    · push_neg at h3; exact .inr (.inl ⟨h, .inr ⟨h1, h2, h3⟩⟩)
  · exact .inl ⟨c, rfl⟩
theorem sk_n {x : X} (h : D.sk s c₀ x ∨ D.fz x) : ¬ D.lg x ∧ D.base x = none ∧ ¬ ∃ r c, x = D.cu r c := by
  rcases h with ⟨i, h1, rfl⟩ | h
  · have h3 := ok.su1 i h1.1; exact ⟨h3.1, h3.2.1, fun ⟨r, c, e⟩ => h3.2.2.2.2 r c e⟩
  · have h3 := ok.fz1 _ h; exact ⟨h3.1, h3.2.1, fun ⟨r, c, e⟩ => h3.2.2.1 r c e⟩
theorem st_sz {x : X} (h : D.sk s c₀ x ∨ D.fz x) {k : ℕ} (hk : k < F.len x) : (D.lay K s c₀ m').st (F.pk x k) = .z := by
  obtain ⟨h1, h2, h3⟩ := ok.sk_n h
  rw [Dsg.Wk.st_n h2 hk, Dsg.Wk.sp_o h3 fun r e => absurd (ok.pu1 r).1 (e ▸ h1), if_pos ((ok.zp_sh h1).2 h)]
theorem st_cu (r : 𝔹) (c : C) {k : ℕ} (hk : k < F.len (D.cu r c)) : (D.lay K s c₀ m').st (F.pk (D.cu r c) k) = .b r (.inl c) none := by
  rw [Dsg.Wk.st_n (ok.cu1 r c).2.2 hk, ok.sp_cu]
/-- Short greedy units. -/
theorem st_gs {x : X} (h : D.gk s c₀ x) (h' : ¬ D.lg x) {k : ℕ} (hk : k < F.len x) : (D.lay K s c₀ m').st (F.pk x k) = .g := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4, h5⟩ := h2.resolve_left h'
  rw [Dsg.Wk.st_n h1 hk, Dsg.Wk.sp_o (fun ⟨r, c, e⟩ => h5 r c e) fun r e => absurd (ok.pu1 r).1 (e ▸ h'), if_neg fun h => ((ok.zp_sh h').1 h).elim h4 h3]
theorem st_gl {x : X} (h : D.gk s c₀ x) : (D.lay K s c₀ m').st (F.lst x) = .g := by
  by_cases h' : D.lg x
  · have h1 := ok.ll x h'
    unfold UF.lst
    rw [Dsg.Wk.st_n h.1 (UF.lst_lt x), Dsg.Wk.sp_o (ok.no_cu h') fun r _ _ => by omega, if_neg fun h2 => ?_]
    have := ok.zp_lt h' (UF.lst_lt x) h2; omega
  · exact ok.st_gs h h' (UF.lst_lt x)
theorem st_g0 {x : X} (h : D.gk s c₀ x) (h0 : x ≠ F.x₀) : (D.lay K s c₀ m').st (F.pk x 0) = .g := by
  by_cases h' : D.lg x
  · rw [ok.st_l h' h.1 (F.pos x) (Nat.zero_le _), if_neg]
    rw [ok.zp_lg h' (F.pos x)]
    rintro (⟨h5, -⟩ | ⟨γ', h5, σ, h6, h7⟩)
    exacts [h0 h5, by omega]
  · exact ok.st_gs h h' (F.pos x)
theorem st_mb {x : X} {c : R} (h : D.base x = some c) : (D.lay K s c₀ m').st (F.lst x) = .m c ∧ (D.lay K s c₀ m').st (F.pk x 0) = .m c := by
  constructor
  · unfold UF.lst; rw [Lay.st_pk (UF.lst_lt x)]; exact ok.lok.last h
  · rw [Lay.st_pk (F.pos x)]; exact ok.lok.first h

omit ok in
theorem bs_z {x : X} {k : ℕ} {c : R} (h : D.base x = some c) (hk : k < F.len x) : (D.lay K s c₀ m').st (F.pk x k) ≠ .z ∧ ∀ r i σ, (D.lay K s c₀ m').st (F.pk x k) ≠ .b r i σ := by
  rw [Lay.st_pk hk]
  by_cases h1 : k < 8*D.Zb
  · obtain ⟨z, p, hz, hp, rfl⟩ : ∃ z p, z < D.Zb ∧ p < 8 ∧ k = 8*z+p := ⟨k/8, k%8, by omega, by omega, by omega⟩
    rw [Dsg.Wk.sa_b h hz hp]
    rcases D.bk m' x z with _ | _ | j | γ
    · exact ⟨(by intro h; cases h), by intro _ _ _ h; cases h⟩
    · exact ⟨(by intro h; cases h), by intro _ _ _ h; cases h⟩
    · show (if p = 3 ∨ p = 4 then .r j else .g : Sts R D.G Ix 𝔹 K.J) ≠ _ ∧ ∀ r i σ, (if p = 3 ∨ p = 4 then .r j else .g : Sts R D.G Ix 𝔹 K.J) ≠ _
      split_ifs <;> exact ⟨(by intro h; cases h), by intro _ _ _ h; cases h⟩
    · show (if p = 1 + D.ep γ then .s γ false c else if p = 5 + D.ep γ then .s γ true c else .m c : Sts R D.G Ix 𝔹 K.J) ≠ _ ∧ ∀ r i σ, (if p = 1 + D.ep γ then .s γ false c else if p = 5 + D.ep γ then .s γ true c else .m c : Sts R D.G Ix 𝔹 K.J) ≠ _
      split_ifs <;> exact ⟨(by intro h; cases h), by intro _ _ _ h; cases h⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = 8*D.Zb+j := ⟨k-8*D.Zb, by omega⟩
    rw [show (D.lay K s c₀ m').sa x (8*D.Zb+j) = _ from Lay.sa_zone (Y := D.lay K s c₀ m') h j]
    rcases (D.lay K s c₀ m').zk x with _ | i
    · exact ⟨(by intro h; cases h), by intro _ _ _ h; cases h⟩
    · unfold Lay.zs; dsimp only
      split_ifs <;> exact ⟨(by intro h; cases h), by intro _ _ _ h; cases h⟩
omit ok in
theorem z_none {v : F.P} (h : (D.lay K s c₀ m').st v = .z) : D.base v.1 = none := by
  obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex v
  rcases hb : D.base x with _ | c
  exacts [hb, absurd h (Dsg.Wk.bs_z hb hk).1]
/-- **Forced packets.** -/
theorem st_z {v : F.P} : (D.lay K s c₀ m').st v = .z ↔ D.Zp K s c₀ v := by
  constructor
  · intro h
    have h1 := Dsg.Wk.z_none h
    obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex v
    rw [Dsg.Wk.st_n (x := x) h1 hk] at h; unfold sp at h; split_ifs at h with h2 h3 h4; exact h4
  · obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex v
    intro h
    by_cases h1 : D.lg x
    · have h2 : D.base x = none := by
        rcases (ok.zp_lg h1 hk).1 h with ⟨rfl, -⟩ | ⟨γ, h2, σ, rfl, -⟩
        exacts [ok.x0.2, (ok.zg h2).2.2.2]
      rw [ok.st_l h1 h2 hk (by have := ok.zp_lt h1 hk h; omega), if_pos h]
    · exact ok.st_sz ((ok.zp_sh h1).1 h) hk

/-! ### Neighbours of the sides -/

/-- Neighbours of a side are ordinary packets of the same unit. -/
theorem nbr_sd [Fintype X] (hK : K.Ok 1200) {γ : D.G} {σ : Bool} {u : F.P} (h : F.Nbr u (D.sd K γ σ)) :
    (D.hd γ ∧ ∃ p < 8, u = F.pk (D.ho γ).1 (8*(D.ho γ).2 + p) ∧ (p + 1 = 1 + D.ep γ + (if σ then 4 else 0) ∨ p = 1 + D.ep γ + (if σ then 4 else 0) + 1)) ∨
    ∃ r c k, (D.ctr γ).1 = D.cu r c ∧ u = F.pk (D.pu r) k ∧ (k + 1 = 8*D.Zb+1+K.fl (c, σ) ∨ k = 8*D.Zb+1+K.fl (c, σ) + 1) := by
  have mv : ∀ {x k}, k + 1 < F.len x → 0 < k → F.Nbr u (F.pk x k) → u = F.pk x (k-1) ∨ u = F.pk x (k+1) := fun {x k} hk h0 h => by
    rcases h with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
      exact .inl ((UF.par_mid (by omega)).1 h)
    · exact .inr ((UF.par_in hk).1 h)
  by_cases h1 : D.hd γ
  · have h2 := ok.ho1 γ h1; have h3 := (ok.ll _ h2.1).1; have h4 := ep_le γ
    rw [sd_h h1] at h
    refine .inl ⟨h1, ?_⟩
    rcases mv (by split_ifs <;> omega) (by omega) h with h5 | h5
    · exact ⟨1 + D.ep γ + (if σ then 4 else 0) - 1, by split_ifs <;> omega, h5.trans (congrArg _ (by omega)), .inl (by omega)⟩
    · exact ⟨1 + D.ep γ + (if σ then 4 else 0) + 1, by split_ifs <;> omega, h5.trans (congrArg _ (by omega)), .inr rfl⟩
  · obtain ⟨r, c, h1⟩ := not_not.1 h1
    have h3 := (ok.ll _ (ok.pu1 r).1).2; have h4 := hK.flt (c, σ)
    rw [ok.sd_b h1] at h
    refine .inr ⟨r, c, ?_⟩
    rcases mv (by omega) (by omega) h with h5 | h5
    exacts [⟨_, h1, h5, .inl (by omega)⟩, ⟨_, h1, h5, .inr rfl⟩]

/-- **Conditions `Lay.Fo`.** -/
theorem fo : (D.lay K s c₀ m').Fo F D.cu D.pu (fun _ => 8*D.Zb+1) where
  bc r c := ⟨(ok.cu1 r c).2.1, (ok.cu1 r c).2.2, ok.sp_cu 0⟩
  bp r := ⟨(ok.pu1 r).2.1, by omega, by have := (ok.ll _ (ok.pu1 r).1).2; omega, ok.sp_pu⟩
  bo x k r i σ _ _ h := by
    rcases ok.sp_b h with ⟨c, h1, -⟩ | ⟨p, h1, rfl, -⟩
    · exact .inl ⟨c, h1⟩
    · exact .inr ⟨h1, by omega, by omega⟩
  be := ok.be
  bu r c c' h := (ok.bu r r c c' h).2
  br r r' c c' h := (ok.bu r r' c c' h).1
  pj r r' h := .inl (ok.pu2 r r' h)

/-- Both ends of a link between a main and a forced packet: the forced one is the end of a frozen unit. -/
theorem fz_end {u z : F.P} {c : R} (hu : (D.lay K s c₀ m').st u = .m c) (hz : (D.lay K s c₀ m').st z = .z) (h : F.Nbr z u) :
    ∃ w, D.base u.1 = some c ∧ D.fz w ∧ ((F.up u.1 = some (.inr w) ∧ z = F.lst w) ∨ (F.up w = some (.inr u.1) ∧ z = F.pk w 0)) := by
  have h1 : D.base u.1 = some c := ok.lok.base_m hu
  have h2 := Dsg.Wk.z_none hz
  rcases h with (⟨x, k, hk, rfl, rfl⟩ | ⟨w, x, h3, rfl, rfl⟩) | h
  · exact absurd (h2.symm.trans h1) (by simp)
  · have h4 : D.sk s c₀ w ∨ D.fz w := by
      rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) w with ⟨c', h5⟩ | h5 | h5 | ⟨r, c', rfl⟩
      · exact absurd (h2.symm.trans h5) (by simp)
      · rw [ok.st_gl h5] at hz; cases hz
      · exact h5
      · rw [show F.lst (D.cu r c') = F.pk _ _ from rfl, ok.st_cu r c' (UF.lst_lt _)] at hz; cases hz
    rcases h4 with h4 | h4
    · exact absurd ((ok.sm x w h4 h3).symm.trans h1) (by simp)
    · exact ⟨w, h1, h4, .inl ⟨h3, rfl⟩⟩
  · rcases h with ⟨x, k, hk, rfl, rfl⟩ | ⟨x, w, h3, rfl, rfl⟩
    · exact absurd (h2.symm.trans h1) (by simp)
    · have h4 : D.sk s c₀ w ∨ D.fz w := by
        rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) w with ⟨c', h5⟩ | h5 | h5 | ⟨r, c', rfl⟩
        · exact absurd (h2.symm.trans h5) (by simp)
        · rw [ok.st_g0 h5 fun e => by rw [(F.top w).2 e] at h3; cases h3] at hz; cases hz
        · exact h5
        · rw [ok.st_cu r c' (F.pos _)] at hz; cases hz
      rcases h4 with ⟨i, h4, rfl⟩ | h4
      · rw [(ok.su1 i h4.1).2.2.2.1] at h3; cases h3
      · exact ⟨w, h1, h4, .inr ⟨h3, rfl⟩⟩

/-- Two forced packets linked inside a long unit belong to the start. -/
theorem zz_in {x : X} (h : D.lg x) {k : ℕ} (hk : k + 1 < F.len x) (h1 : D.Zp K s c₀ (F.pk x k)) (h2 : D.Zp K s c₀ (F.pk x (k+1))) : D.Zs K s c₀ (F.pk x k) ∧ D.Zs K s c₀ (F.pk x (k+1)) := by
  rw [ok.zp_lg h (by omega)] at h1
  rw [ok.zp_lg h hk] at h2
  rw [ok.zs_lg h (by omega), ok.zs_lg h hk]
  rcases h1 with h1 | ⟨γ, g1, σ, h1, h3⟩ <;> rcases h2 with h2 | ⟨γ', g2, σ', h2, h4⟩
  · exact ⟨.inl h1, .inl h2⟩
  · have := (ok.ho1 γ' (ok.zg g2).2.2.1).2.2.2 (h2.trans h1.1); split_ifs at h4 <;> omega
  · have := (ok.ho1 γ (ok.zg g1).2.2.1).2.2.2 (h1.trans h2.1); split_ifs at h3 <;> omega
  · split_ifs at h3 h4 <;> omega

theorem mg_of {γ : D.G} {c : R} (h : (D.lay K s c₀ m').st (D.ctr γ) = .m c) : D.mg γ := by
  refine by_contra fun h1 => ?_
  rcases γ with v | l
  · exact h1 fun e => by cases (ok.lok.base_m h).symm.trans e
  · rw [ok.st_ce h1] at h; cases h
theorem main_ho {γ : D.G} (h : D.mg γ) {c : R} (hb : D.base (D.ctr γ).1 = some c) : D.base (D.ho γ).1 = some c := by
  rcases γ with v | l
  · exact (ok.hm v c hb).1
  · obtain ⟨c', h1, h2, -⟩ := ok.lm l h
    cases h1.symm.trans hb; exact h2
/-- Centres that are not main. -/
theorem ctr_n {γ : D.G} (h : ¬ D.mg γ) : (D.lay K s c₀ m').st (D.ctr γ) = .g ∨ ((D.lay K s c₀ m').st (D.ctr γ) = .z ∧ (D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1)) ∨ ∃ r c, (D.ctr γ).1 = D.cu r c ∧ (D.lay K s c₀ m').st (D.ctr γ) = .b r (.inl c) none := by
  rcases γ with v | l
  · obtain ⟨⟨x, k⟩, hx⟩ := v
    have e : (⟨x, k⟩ : F.P) = F.pk x k.1 := (UF.pk_self _).symm
    show (D.lay K s c₀ m').st ⟨x, k⟩ = .g ∨ ((D.lay K s c₀ m').st ⟨x, k⟩ = .z ∧ (D.sk s c₀ x ∨ D.fz x)) ∨ ∃ r c, x = D.cu r c ∧ (D.lay K s c₀ m').st ⟨x, k⟩ = .b r (.inl c) none
    rw [e]
    rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) x with ⟨c, h1⟩ | h1 | h1 | ⟨r, c, rfl⟩
    · exact absurd (fun h2 => by cases h1.symm.trans h2) h
    · exact .inl (ok.st_gs h1 hx k.2)
    · exact .inr (.inl ⟨ok.st_sz h1 k.2, h1⟩)
    · exact .inr (.inr ⟨r, c, rfl, ok.st_cu r c k.2⟩)
  · exact .inl (ok.st_ce h)

/-! ### The forced part of the start -/

/-- Places of the sides of the spikes; the two spikes that are not used get free places behind the blocks. -/
def so (D : Dsg F R Λ Ix 𝔹 C) (c₀ : ℕ) (i : ℕ) (σ : Bool) : ℕ := if i + 1 = c₀ then 8*D.Zb + (if σ then 2 else 0) else if i = c₀ then 8*D.Zb + 4 + (if σ then 2 else 0) else
  if h : ¬ D.lg (D.su i) then 8*(D.ho (.inl ⟨F.pk (D.su i) 0, h⟩)).2 + (1 + if σ then 4 else 0) else 0

omit ok in
theorem so_ok {i : ℕ} (h : fok s c₀ (.g i none)) (h' : ¬ D.lg (D.su i)) (σ : Bool) : so D c₀ i σ = 8*(D.ho (.inl ⟨F.pk (D.su i) 0, h'⟩)).2 + (1 + if σ then 4 else 0) := by
  obtain ⟨-, h1, h2⟩ := h
  unfold so; rw [if_neg h1, if_neg h2, dif_pos h']

theorem hd_sk {i : ℕ} (h : fok s c₀ (.g i none)) (h' : ¬ D.lg (D.su i)) : D.hd (.inl ⟨F.pk (D.su i) 0, h'⟩) ∧ ¬ D.mg (.inl ⟨F.pk (D.su i) 0, h'⟩) ∧ (D.ho (.inl ⟨F.pk (D.su i) 0, h'⟩)).1 = F.x₀ :=
  have h1 := ok.zg (γ := .inl ⟨F.pk (D.su i) 0, h'⟩) (.inl ⟨i, h, rfl⟩)
  ⟨h1.2.2.1, h1.2.1, ok.hx ⟨F.pk (D.su i) 0, h'⟩ ⟨i, h, rfl⟩⟩

/-- A gadget with a forced centre at a spike. -/
theorem sk_ctr {γ : D.G} (h : D.sk s c₀ (D.ctr γ).1) : ∃ i, ∃ h' : ¬ D.lg (D.su i), fok s c₀ (.g i none) ∧ γ = .inl ⟨F.pk (D.su i) 0, h'⟩ := by
  obtain ⟨i, h1, h2⟩ := h
  have h3 := ok.su1 i h1.1
  refine ⟨i, h3.1, h1, ?_⟩
  rcases γ with v | l
  · exact congrArg _ (Subtype.ext (pk_one h3.2.2.1 h2))
  · exact absurd (ok.ce1 l).1 (by rw [show (D.ce l).1 = _ from h2]; exact h3.1)

/-- **Conditions `Lay.Fz`.** -/
theorem lfz : Lay.Fz F (D.Zs K s c₀) D.ctr (D.sd K) s c₀ 8 (so D c₀) D.su ct := by
  have z4 := ok.z4
  have hl := ok.ll _ ok.x0.1
  -- places of the spikes
  have key : ∀ i < s, ∀ σ, (i + 1 = c₀ ∧ so D c₀ i σ = 8*D.Zb + (if σ then 2 else 0)) ∨ (i + 1 ≠ c₀ ∧ i = c₀ ∧ so D c₀ i σ = 8*D.Zb + 4 + (if σ then 2 else 0)) ∨
      ∃ h' : ¬ D.lg (D.su i), fok s c₀ (.g i none) ∧ so D c₀ i σ = 8*(D.ho (.inl ⟨F.pk (D.su i) 0, h'⟩)).2 + (1 + if σ then 4 else 0) ∧
        s + 12 ≤ 8*(D.ho (.inl ⟨F.pk (D.su i) 0, h'⟩)).2 ∧ (D.ho (.inl ⟨F.pk (D.su i) 0, h'⟩)).2 + 1 < D.Zb := fun i hi σ => by
    by_cases h1 : i + 1 = c₀
    · exact .inl ⟨h1, if_pos h1⟩
    by_cases h2 : i = c₀
    · exact .inr (.inl ⟨h1, h2, by unfold so; rw [if_neg h1, if_pos h2]⟩)
    have h3 : fok s c₀ (.g i none) := ⟨hi, h1, h2⟩
    have h' := (ok.su1 i hi).1
    obtain ⟨h4, -, h5⟩ := ok.hd_sk h3 h'
    have h6 := ok.ho1 _ h4
    exact .inr (.inr ⟨h', h3, Dsg.Wk.so_ok h3 h' σ, h6.2.2.2 h5, h6.2.2.1⟩)
  refine ⟨⟨by norm_num, by omega⟩, fun i hi σ => ?_, fun i hi σ i' hi' σ' h1 h2 => ?_, fun k hk => ?_, fun x k hx hk => ?_, fun i hi => ?_, ok.su2, fun γ h => ?_⟩
  · rcases key i hi σ with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨h', -, h, h3, h4⟩ <;> rw [h] <;> split_ifs <;> omega
  · rcases key i hi σ with ⟨a1, h⟩ | ⟨a1, a2, h⟩ | ⟨h', a1, h, h3, h4⟩ <;> rcases key i' hi' σ' with ⟨b1, g⟩ | ⟨b1, b2, g⟩ | ⟨g', b1, g, g3, g4⟩ <;> rw [h, g] at h1 h2
    · refine ⟨by omega, ?_⟩
      rcases σ <;> rcases σ' <;> simp at h1 h2 ⊢
    · split_ifs at h1 h2 <;> omega
    · split_ifs at h1 h2 <;> omega
    · split_ifs at h1 h2 <;> omega
    · refine ⟨by omega, ?_⟩
      rcases σ <;> rcases σ' <;> simp at h1 h2 ⊢
    · split_ifs at h1 h2 <;> omega
    · split_ifs at h1 h2 <;> omega
    · split_ifs at h1 h2 <;> omega
    · have e1 := ok.hd_sk a1 h'; have e2 := ok.hd_sk b1 g'
      have e3 := ok.ho2 _ _ e1.1 e2.1 (Prod.ext (e1.2.2.trans e2.2.2.symm) (by split_ifs at h1 h2 <;> omega))
      have e4 : F.pk (D.su i) 0 = F.pk (D.su i') 0 := congrArg Subtype.val (Sum.inl.inj e3)
      refine ⟨ok.su2 i hi i' hi' (congrArg Sigma.fst e4), ?_⟩
      rw [← e3] at h1 h2
      rcases σ <;> rcases σ' <;> simp at h1 h2 ⊢
  · rw [ok.zs_lg ok.x0.1 hk]
    constructor
    · rintro (⟨-, h | h⟩ | ⟨γ, h1, σ, h2, h3⟩)
      · exact .inl h
      · exact .inr (.inl h)
      · obtain ⟨i, h', h4, rfl⟩ := ok.sk_ctr h1
        exact .inr (.inr ⟨i, σ, h4, h3.trans (Dsg.Wk.so_ok h4 h' σ).symm⟩)
    · rintro (h | h | ⟨i, σ, h, rfl⟩)
      · exact .inl ⟨rfl, .inl h⟩
      · exact .inl ⟨rfl, .inr h⟩
      · have h' := (ok.su1 i h.1).1
        exact .inr ⟨.inl ⟨F.pk (D.su i) 0, h'⟩, ⟨i, h, rfl⟩, σ, (ok.hd_sk h h').2.2, Dsg.Wk.so_ok h h' σ⟩
  · by_cases h : D.lg x
    · rw [ok.zs_lg h hk]
      constructor
      · rintro (⟨h1, -⟩ | ⟨γ, h1, σ, h2, h3⟩)
        · exact absurd h1 hx
        · obtain ⟨i, h', h4, rfl⟩ := ok.sk_ctr h1
          exact absurd (h2.symm.trans (ok.hd_sk h4 h').2.2) hx
      · rintro ⟨i, h1, rfl⟩; exact absurd h (ok.su1 i h1.1).1
    · exact ok.zs_sh h
  · have h1 := ok.su1 i hi; exact ⟨h1.2.2.1, h1.2.2.2.1⟩
  · have h1 : D.sk s c₀ (D.ctr γ).1 := by
      rcases γ with v | l
      · obtain ⟨⟨x, k⟩, hx⟩ := v
        have h : D.Zs K s c₀ ⟨x, k⟩ := h
        rw [show (⟨x, k⟩ : F.P) = F.pk x k.1 from (UF.pk_self _).symm] at h
        exact (ok.zs_sh hx).1 h
      · have h3 := ok.ce1 l; have h4 := (ok.ll _ h3.1).1
        have h : D.Zs K s c₀ (F.pk (D.ce l).1 (8*(D.ce l).2+3)) := h
        rcases (ok.zs_lg h3.1 (by omega)).1 h with ⟨h5, h6⟩ | ⟨γ', h5, σ, h6, h7⟩
        · have := h3.2.2.2 h5; omega
        · split_ifs at h7 <;> omega
    obtain ⟨i, h', h4, rfl⟩ := ok.sk_ctr h1
    obtain ⟨g1, g2, g3⟩ := ok.hd_sk h4 h'
    refine ⟨i, h4, rfl, true, ?_, ?_⟩
    · rw [Dsg.Wk.sd_n g2 g1, g3, Dsg.Wk.so_ok h4 h' true]
    · rw [Dsg.Wk.sd_n g2 g1, g3, Dsg.Wk.so_ok h4 h' false]; rfl

end Wk

/-- **Tilts and parities.** -/
theorem tokW {n : ℕ → ℕ} {mJ : ℕ} (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C) (ok : D.Wk K s c₀ m' ct kB) : D.tlt.Wk (D.lay K s c₀ m') F D.ctr (D.sd K) where
  l1 x h := by
    obtain ⟨h1, h2, h4⟩ := ok.tl1 x h
    refine ⟨h1, h2, h4, .inl ⟨F.pk x 0, fun h5 => ?_⟩, rfl⟩
    have := (ok.ll x h5).1; omega
  q1 x h := by
    obtain ⟨h1, h2⟩ := ok.tq1 x h
    exact ⟨by have := (ok.ll x h1).1; show 8*D.Zb < _; omega, h2, ok.bk_edge (.inl (by show 1 < 2; norm_num))⟩
  z1 := ⟨Nat.one_pos, by have := ok.z4; show 1 + 1 < D.Zb; omega⟩
  q2 x h γ k h1 h2 e := by
    obtain ⟨h3, h4⟩ := ok.tq1 x h
    have h1 : 8*1 ≤ k := h1
    have h2 : k < 8*1+8 := h2
    rcases γ with v | l
    · exact Dsg.Wk.ctr_short v h3 k e
    · have h5 := ok.ce1 l; have h6 := (ok.ll _ h5.1).1; have h7 := (ok.ll x h3).1
      have := (UF.pk_inj (by omega) (by have := ok.z4; omega) e).2; omega
  up := ok.dp1
  sd γ c σ h := by
    have h1 : D.mg γ := by
      refine by_contra fun h1 => ?_
      have h2 := ok.lok.base_m h
      rcases γ with v | l
      · exact h1 fun e => by cases h2.symm.trans e
      · have h5 := ok.ce1 l; have h6 := (ok.ll _ h5.1).1
        have h : (D.lay K s c₀ m').st (F.pk (D.ce l).1 (8*(D.ce l).2+3)) = _ := h
        rw [Lay.st_pk (by omega), Dsg.Wk.sa_b (x := (D.ce l).1) h2 (by omega) (by norm_num), ok.bk_gr (.inr ⟨l, h1, rfl⟩)] at h
        cases h
    have h2 := ok.ho1 γ (hd_mg ok h1); have h3 := (ok.ll _ h2.1).1; have h4 := ep_le γ
    rw [sd_h (hd_mg ok h1)]
    unfold Tlt.h; rw [UF.pk_snd (by split_ifs <;> omega)]
    show (D.dp (D.ho γ).1 + _) % 2 = (D.dp (D.ctr γ).1 + (D.ctr γ).2.1) % 2
    unfold ep at h4 ⊢; rw [if_pos h1] at h4 ⊢
    split_ifs <;> omega

theorem tok {n : ℕ → ℕ} {mJ : ℕ} (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C) (ok : D.Ok K s c₀ m' ct kB) : D.tlt.Ok (D.lay K s c₀ m') F D.ctr (D.sd K) where
  toWk := tokW D ok.toWk
  l2 x h := (ok.tl3 x h).2.2

/-- **Conditions `Lay.Rl`.** `x₁`: greedy leaf for the parity. -/
theorem rl [Fintype X] {n : ℕ → ℕ} {mJ : ℕ} (D : Dsg F R Λ Ix ((j : Fin mJ) × Fin (n j)) C) (ok : D.Wk K s c₀ m' ct kB) (hK : K.Ok 1200) {hh : Ix → X} {cr : Ix → R} (h1 : ∀ i, D.base (hh i) = some (cr i) ∧ D.zk (hh i) = some i)
    {x₁ y₁ : X} (l0 : ¬ D.lg x₁) (l1 : F.len x₁ = 1) (l2 : D.gk s c₀ x₁) (l3 : F.up x₁ = some (.inr y₁)) (l4 : ∀ y, F.up y ≠ some (.inr x₁)) :
    (D.lay K s c₀ m').Rl F D.ctr (D.sd K) K.bun (boV F K D.cu D.pu fun _ => 8*D.Zb+1) D.rp m' hh cr (.inl ⟨F.pk x₁ 0, l0⟩) kB := by
  have hf : ∀ x, K.fl x < K.n := hK.flt
  have hsing : ∀ x y, K.fl x = K.fl y → x = y := fun x y h => hK.gap x y (by omega) (by omega)
  -- statuses of the sides
  have sds : ∀ γ σ, ¬ D.mg γ → D.hd γ → (D.lay K s c₀ m').st (D.sd K γ σ) = if D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1 then .z else .g := fun γ σ h h' => by
    rw [Dsg.Wk.sd_n h h', ok.st_ho h h' (by split_ifs <;> omega)]
    exact if_congr ⟨fun h => h.1, fun h => ⟨h, by rcases σ <;> simp⟩⟩ rfl rfl
  have cuh : ∀ γ r c, (D.ctr γ).1 = D.cu r c → ∀ σ, (D.lay K s c₀ m').st (D.sd K γ σ) ≠ .z ∧ (D.lay K s c₀ m').st (D.sd K γ σ) ≠ .g := fun γ r c h σ => by
    have h2 := (ok.fo.st_bv hK (r := r) (i := .inl c) (σ := some σ) fun _ => rfl)
    rw [ok.sd_b h, show F.pk (D.pu r) (8*D.Zb+1+K.fl (c, σ)) = boV F K D.cu D.pu (fun _ => 8*D.Zb+1) r (.inl c) (some σ) from rfl, h2]
    exact ⟨(by intro h; cases h), by intro h; cases h⟩
  have mst : ∀ γ, D.mg γ → ∀ σ, ∃ c, (D.lay K s c₀ m').st (D.sd K γ σ) = .s γ σ c := fun γ h σ => by
    obtain ⟨c, hc⟩ : ∃ c, D.base (D.ctr γ).1 = some c := by
      rcases γ with v | l
      · exact Option.ne_none_iff_exists'.1 h
      · obtain ⟨c, h2, -⟩ := ok.lm l h; exact ⟨c, h2⟩
    have h2 := ok.main_ho h hc
    have h3 := ok.ho1 γ (hd_mg ok h); have h4 := (ok.ll _ h3.1).1; have h5 := ep_le γ
    refine ⟨c, ?_⟩
    rw [sd_h (hd_mg ok h), Lay.st_pk (by split_ifs <;> omega)]
    exact Lay.Ok.to_s (Y := D.lay K s c₀ m') h2 (show (D.ho γ).2 < D.Zb by omega) (ok.bk_sd h rfl) h5 σ
  refine
    { nb0 := fun u v h hb => ?_
      oz := fun u z z' ⟨c, hu⟩ hz hz' h h' => ?_
      nbz := fun γ σ u h hz c hc => ?_
      conb := fun y c h => ?_
      rq := fun x z k c hb hz h => ?_
      rq' := fun k hk => ?_
      hb := fun i => (h1 i).1
      hz := fun i => (h1 i).2
      bst := fun v r => exists_congr fun i => exists_congr fun σ => ok.fo.st_iff hK v r i σ
      cm := fun γ c h => ?_
      cg := fun γ h σ => ?_
      cz := fun γ h σ => ?_
      cb := fun γ r i σ h => ?_
      cx := fun γ => ?_
      mid := fun γ σ => ?_
      nbs := fun γ σ u h => ?_
      nbg := fun γ σ u h hg => ?_
      kid := fun x h => ?_
      g₀ := ok.st_gs l2 l0 (F.pos _)
      lf := ⟨x₁, y₁, by show F.pk x₁ 0 = F.pk x₁ (F.len x₁ - 1); rw [l1], rfl, l3, l4⟩ }
  · -- links outside the rows
    rcases h with ⟨x, k, hk, rfl, rfl⟩ | ⟨y, x, h2, rfl, rfl⟩
    · have hb : D.base x = none := by rcases hb with h | h <;> exact h
      by_cases hx : D.lg x
      · have hp := ok.z4
        by_cases g1 : (D.lay K s c₀ m').st (F.pk x k) = .g
        · exact .inl g1
        by_cases g2 : (D.lay K s c₀ m').st (F.pk x (k+1)) = .g
        · exact .inr (.inl g2)
        have e1 := Dsg.Wk.st_n (K := K) (s := s) (c₀ := c₀) (m' := m') hb (show k < F.len x by omega); have e2 := Dsg.Wk.st_n (K := K) (s := s) (c₀ := c₀) (m' := m') hb hk
        rcases Dsg.Wk.sp_r (D := D) (K := K) (s := s) (c₀ := c₀) x k with q1 | q1 | ⟨r, i, σ, q1⟩
        · exact absurd (e1.trans q1) g1
        · rcases Dsg.Wk.sp_r (D := D) (K := K) (s := s) (c₀ := c₀) x (k+1) with q2 | q2 | ⟨r, i, σ, q2⟩
          · exact absurd (e2.trans q2) g2
          · exact .inr (.inr (.inl ⟨e1.trans q1, e2.trans q2⟩))
          · have := ok.zp_lt hx (show k < F.len x by omega) (ok.st_z.1 (e1.trans q1))
            rcases ok.sp_b q2 with ⟨c, h3, -⟩ | ⟨p, -, h3, -⟩
            · exact absurd ⟨r, c, h3⟩ (ok.no_cu hx)
            · omega
        · rcases Dsg.Wk.sp_r (D := D) (K := K) (s := s) (c₀ := c₀) x (k+1) with q2 | q2 | ⟨r', i', σ', q2⟩
          · exact absurd (e2.trans q2) g2
          · have := ok.zp_lt hx hk (ok.st_z.1 (e2.trans q2))
            rcases ok.sp_b q1 with ⟨c, h3, -⟩ | ⟨p, -, h3, -⟩
            · exact absurd ⟨r, c, h3⟩ (ok.no_cu hx)
            · omega
          · rcases ok.sp_b q1 with ⟨c, h3, -⟩ | ⟨p, h3, -⟩
            · exact absurd ⟨r, c, h3⟩ (ok.no_cu hx)
            rcases ok.sp_b q2 with ⟨c, h4, -⟩ | ⟨p', h4, -⟩
            · exact absurd ⟨r', c, h4⟩ (ok.no_cu hx)
            obtain rfl := ok.pu2 _ _ (h3.symm.trans h4)
            exact .inr (.inr (.inr (.inl ⟨r, i, σ, i', σ', e1.trans q1, e2.trans q2⟩)))
      · rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) x with ⟨c, h3⟩ | h3 | h3 | ⟨r, c, rfl⟩
        · cases h3.symm.trans hb
        · exact .inl (ok.st_gs h3 hx (by omega))
        · exact .inr (.inr (.inl ⟨ok.st_sz h3 (by omega), ok.st_sz h3 hk⟩))
        · have := (ok.cu1 r c).2.1; omega
    · have hx0 : x ≠ F.x₀ := fun e => by rw [(F.top x).2 e] at h2; cases h2
      have cuv : ∀ {y : X} {r c}, y = D.cu r c → (D.lay K s c₀ m').st (F.lst y) = .b r (.inl c) none := fun {y r c} e => by subst e; exact ok.st_cu r c (UF.lst_lt _)
      have cuv0 : ∀ {y : X} {r c}, y = D.cu r c → (D.lay K s c₀ m').st (F.pk y 0) = .b r (.inl c) none := fun {y r c} e => by subst e; exact ok.st_cu r c (F.pos _)
      rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) y with ⟨c, hy⟩ | hy | hy | ⟨r, c, hy⟩
      · rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) x with ⟨c', hx⟩ | hx | hx | ⟨r, c', hx⟩
        · rcases hb with h | h
          · cases hy.symm.trans h
          · cases hx.symm.trans h
        · exact .inr (.inl (ok.st_g0 hx hx0))
        · exact .inr (.inr (.inr (.inr (.inr ⟨⟨c, (ok.st_mb hy).1⟩, ok.st_sz hx (F.pos _)⟩))))
        · rcases (ok.bg x y h2 r c').1 hx with ⟨r', c'', h3⟩ | h3
          · rw [h3] at hy; cases (ok.cu1 r' c'').2.2.symm.trans hy
          · cases h3.1.symm.trans hy
      · exact .inl (ok.st_gl hy)
      · rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) x with ⟨c', hx⟩ | hx | hx | ⟨r, c', hx⟩
        · exact .inr (.inr (.inr (.inr (.inl ⟨ok.st_sz hy (UF.lst_lt _), c', (ok.st_mb hx).2⟩))))
        · exact .inr (.inl (ok.st_g0 hx hx0))
        · exact .inr (.inr (.inl ⟨ok.st_sz hy (UF.lst_lt _), ok.st_sz hx (F.pos _)⟩))
        · rcases (ok.bg x y h2 r c').1 hx with ⟨r', c'', h3⟩ | h3
          · exact absurd ⟨r', c'', h3⟩ (ok.sk_n hy).2.2
          · exact .inl (ok.st_gl h3)
      · rcases (ok.bg x y h2 r c).2 hy with ⟨r', c', h3⟩ | h3
        · obtain ⟨rfl, -⟩ := ok.bu r' r c' c (by rw [← h3, ← hy]; exact h2)
          exact .inr (.inr (.inr (.inl ⟨_, _, _, _, _, cuv hy, cuv0 h3⟩)))
        · exact .inr (.inl (ok.st_g0 h3 hx0))
  · -- one frozen neighbour
    obtain ⟨w, a1, a2, a3⟩ := ok.fz_end hu hz h
    obtain ⟨w', b1, b2, b3⟩ := ok.fz_end hu hz' h'
    obtain rfl := ok.tight u.1 c w w' a1 a2 b2 (a3.imp And.left And.left) (b3.imp And.left And.left)
    rcases a3 with ⟨a3, rfl⟩ | ⟨a3, rfl⟩ <;> rcases b3 with ⟨b3, rfl⟩ | ⟨b3, rfl⟩
    · rfl
    · have := F.dec _ _ a3; have := F.dec _ _ b3; omega
    · have := F.dec _ _ a3; have := F.dec _ _ b3; omega
    · rfl
  · -- neighbours of forced sides
    have h1 := ok.lok.base_m hc
    have h2 := Dsg.Wk.z_none hz
    rcases ok.nbr_sd hK h with ⟨h3, p, -, h4, -⟩ | ⟨r, c', k, h3, h4, -⟩
    · rw [sd_h h3] at h2; rw [h4] at h1; cases h2.symm.trans h1
    · rw [ok.sd_b h3] at h2; rw [h4] at h1; cases h2.symm.trans h1
  · -- contacts
    rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) y with ⟨r, h2⟩ | h2 | h2 | ⟨r, c', h2⟩
    · exact .inr (.inr ⟨r, (ok.st_mb h2).2⟩)
    · exact .inl (ok.st_g0 h2 fun e => by rw [(F.top y).2 e] at h; cases h)
    · exact .inr (.inl (ok.st_sz h2 (F.pos _)))
    · exact absurd h2 ((ok.con y c h).1 r c')
  · obtain ⟨h2, h3⟩ := Dsg.Wk.bk_re' h
    have h4 := (ok.ll _ (ok.rp1 k h2).1).1
    rw [h3] at h4; dsimp only at h4
    exact ⟨by show 8*D.Zb < _; omega, h2, h3⟩
  · have h2 := ok.rp1 k hk
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h2.2.1
    exact ⟨c, hc, by show _ < D.Zb; omega, by have := (ok.ll _ h2.1).1; show 8*D.Zb < _; omega, ok.bk_re hk⟩
  · have h2 := ok.mg_of h
    have h3 := ok.ho1 γ (hd_mg ok h2)
    exact ⟨_, _, ok.main_ho h2 (ok.lok.base_m h), by show (D.ho γ).2 < D.Zb; omega, ok.bk_sd h2 rfl⟩
  · -- greedy centres
    have h2 : ¬ D.mg γ := fun h2 => by
      rcases γ with v | l
      · obtain ⟨c, h3⟩ := Option.ne_none_iff_exists'.1 h2
        rw [ok.ctr_m h2 h3] at h; cases h
      · obtain ⟨c, h3, -⟩ := ok.lm l h2
        rw [ok.ctr_m h2 h3] at h; cases h
    have h3 : D.hd γ := fun ⟨r, c, h3⟩ => by
      rcases ok.ctr_n h2 (m' := m') with h4 | ⟨h4, -⟩ | ⟨r, c, h5, h4⟩
      · obtain ⟨x, k, hk, e⟩ := UF.pk_ex (D.ctr γ)
        rw [← e] at h h3
        have h3 : x = D.cu r c := h3
        subst h3; rw [ok.st_cu r c hk] at h; cases h
      · rw [h4] at h; cases h
      · rw [h4] at h; cases h
    rw [sds γ σ h2 h3, if_neg]
    intro h4
    obtain ⟨x, k, hk, e⟩ := UF.pk_ex (D.ctr γ)
    rw [← e] at h h4
    rw [ok.st_sz (x := x) h4 hk] at h; cases h
  · -- forced centres
    have h2 : ¬ D.mg γ := fun h2 => by
      rcases γ with v | l
      · obtain ⟨c, h3⟩ := Option.ne_none_iff_exists'.1 h2
        rw [ok.ctr_m h2 h3] at h; cases h
      · obtain ⟨c, h3, -⟩ := ok.lm l h2
        rw [ok.ctr_m h2 h3] at h; cases h
    rcases ok.ctr_n h2 (m' := m') with h4 | ⟨-, h4⟩ | ⟨r, c, h5, h4⟩
    · rw [h4] at h; cases h
    · rw [sds γ σ h2 (ok.zg h4).2.2.1, if_pos h4]
    · rw [h4] at h; cases h
  · -- centres in bundles
    have h2 : ¬ D.mg γ := fun h2 => by
      rcases γ with v | l
      · obtain ⟨c, h3⟩ := Option.ne_none_iff_exists'.1 h2
        rw [ok.ctr_m h2 h3] at h; cases h
      · obtain ⟨c, h3, -⟩ := ok.lm l h2
        rw [ok.ctr_m h2 h3] at h; cases h
    rcases ok.ctr_n h2 (m' := m') with h4 | ⟨h4, -⟩ | ⟨r', c, h5, h4⟩
    · rw [h4] at h; cases h
    · rw [h4] at h; cases h
    · rw [h4] at h; cases h
      exact ⟨.inl c, (pk_one (ok.cu1 _ c).2.1 h5).symm, rfl, true, (ok.sd_b h5 true).symm, (ok.sd_b h5 false).symm⟩
  · -- no centre in a string, a hole or a reserved edge
    by_cases h2 : D.mg γ
    · obtain ⟨c, h3⟩ : ∃ c, D.base (D.ctr γ).1 = some c := by
        rcases γ with v | l
        · exact Option.ne_none_iff_exists'.1 h2
        · obtain ⟨c, h3, -⟩ := ok.lm l h2; exact ⟨c, h3⟩
      rw [ok.ctr_m h2 h3]
      exact ⟨(by intro _ _ _ _ h; cases h), (by intro h; cases h), by intro _ h; cases h⟩
    · rcases ok.ctr_n h2 (m' := m') with h4 | ⟨h4, -⟩ | ⟨r', c, -, h4⟩ <;> rw [h4] <;> exact ⟨(by intro _ _ _ _ h; cases h), (by intro h; cases h), by intro _ h; cases h⟩
  · by_cases h2 : D.hd γ
    · have h3 := ok.ho1 γ h2; have h4 := (ok.ll _ h3.1).1; have h5 := ep_le γ
      exact ⟨(D.ho γ).1, 8*(D.ho γ).2 + (D.ep γ + if σ then 4 else 0), by split_ifs <;> omega, by rw [sd_h h2]; exact congrArg _ (by omega)⟩
    · obtain ⟨r, c, h2⟩ := not_not.1 h2
      have h3 := (ok.ll _ (ok.pu1 r).1).2; have h4 := hf (c, σ)
      exact ⟨D.pu r, 8*D.Zb + K.fl (c, σ), by omega, by rw [ok.sd_b h2]; exact congrArg _ (by omega)⟩
  · -- neighbours of sides are neither centres nor sides
    rcases ok.nbr_sd hK h with ⟨h3, p, hp, rfl, h4⟩ | ⟨r, c, k, h3, rfl, h4⟩
    · have a1 := ok.ho1 γ h3; have a2 := (ok.ll _ a1.1).1; have a3 := ep_le γ
      refine ⟨fun γ' e => ?_, fun γ' σ' e => ?_, fun e => ?_⟩
      · rcases γ' with v | l
        · exact Dsg.Wk.ctr_short v a1.1 _ e
        · have b1 := ok.ce1 l
          exact ok.hc γ l h3 (ok.pl b1.1 a1.1 (by omega) (by omega) (by norm_num) hp e).1.symm
      · by_cases h5 : D.hd γ'
        · rw [sd_h h5] at e
          have b1 := ok.ho1 γ' h5; have b3 := ep_le γ'
          obtain ⟨e1, e2⟩ := ok.pl b1.1 a1.1 (by omega) (by omega) (by split_ifs <;> omega) hp e
          obtain rfl := ok.ho2 _ _ h5 h3 e1
          split_ifs at e2 h4 <;> omega
        · obtain ⟨r, c, h5⟩ := not_not.1 h5
          rw [ok.sd_b h5] at e
          have b1 := (ok.ll _ (ok.pu1 r).1).2; have b2 := hf (c, σ')
          have := (UF.pk_inj (by omega) (by omega) e).2; omega
      · have := (UF.pk_inj (by omega) (UF.lst_lt _) (e.trans rfl)).2
        have e3 : F.len (F.pk (D.ho γ).1 (8*(D.ho γ).2+p)).1 = F.len (D.ho γ).1 := rfl
        omega
    · have a1 := (ok.ll _ (ok.pu1 r).1).2; have a2 := hf (c, σ)
      refine ⟨fun γ' e => ?_, fun γ' σ' e => ?_, fun e => ?_⟩
      · rcases γ' with v | l
        · exact Dsg.Wk.ctr_short v (ok.pu1 r).1 _ e
        · have b1 := ok.ce1 l; have b2 := (ok.ll _ b1.1).1
          have := (UF.pk_inj (by omega) (by omega) e).2; omega
      · by_cases h5 : D.hd γ'
        · rw [sd_h h5] at e
          have b1 := ok.ho1 γ' h5; have b3 := ep_le γ'; have b2 := (ok.ll _ b1.1).1
          have := (UF.pk_inj (by split_ifs <;> omega) (by omega) e).2
          split_ifs at this <;> omega
        · obtain ⟨r', c', h5⟩ := not_not.1 h5
          rw [ok.sd_b h5] at e
          have b1 := (ok.ll _ (ok.pu1 r').1).2; have b2 := hf (c', σ')
          have e2 := (UF.pk_inj (by omega) (by omega) e).2
          have e3 := hK.gap (c', σ') (c, σ) (by omega) (by omega)
          rw [e3] at e2; omega
      · have := (UF.pk_inj (by omega) (UF.lst_lt _) (e.trans rfl)).2
        have e3 : F.len (F.pk (D.pu r) k).1 = F.len (D.pu r) := rfl
        omega
  · -- neighbours of greedy sides
    have h2 : D.hd γ := fun ⟨r, c, h2⟩ => (cuh γ r c h2 σ).2 hg
    have h3 : ¬ D.mg γ := fun h3 => by obtain ⟨c, h4⟩ := mst γ h3 σ; rw [h4] at hg; cases hg
    have h4 : ¬ (D.sk s c₀ (D.ctr γ).1 ∨ D.fz (D.ctr γ).1) := fun h4 => by rw [sds γ σ h3 h2, if_pos h4] at hg; cases hg
    rcases ok.nbr_sd hK h with ⟨-, p, hp, rfl, -⟩ | ⟨r, c, k, h5, -⟩
    · rw [ok.st_ho h3 h2 hp, if_neg fun h => h4 h.1]
    · exact absurd ⟨r, c, h5⟩ h2
  · -- units carried by a greedy unit
    have h2 : D.gk s c₀ x := by
      rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) x with ⟨c, h3⟩ | h3 | h3 | ⟨r, c, rfl⟩
      · rw [(ok.st_mb h3).1] at h; cases h
      · exact h3
      · rw [show F.lst x = F.pk x _ from rfl, ok.st_sz h3 (UF.lst_lt x)] at h; cases h
      · rw [show F.lst (D.cu r c) = F.pk _ _ from rfl, ok.st_cu r c (UF.lst_lt _)] at h; cases h
    exact ok.kid x h2 _ fun y hy => ⟨(mem_filter.1 hy).2.1, fun h3 =>
      (mem_filter.1 hy).2.2 (ok.st_g0 h3 fun e => by have h4 := (mem_filter.1 hy).2.1; rw [(F.top y).2 e] at h4; cases h4)⟩

/-- Frozen packets with their sides. -/
def Wz (D : Dsg F R Λ Ix 𝔹 C) (K : Fk C E) : {v : F.P // D.fz v.1} × Option Bool → F.P
  | (θ, none) => θ.1
  | (θ, some σ) => if h : ¬ D.lg θ.1.1 then D.sd K (.inl ⟨θ.1, h⟩) σ else θ.1

/-- **Conditions `Lay.Fr`.** `x`: labels of the spikes. -/
theorem lfr [Fintype X] (ok : D.Wk K s c₀ m' ct kB) (hK : K.Ok 1200) {H N : ℕ} {x : ℕ → ℕ} (hN : 2*N < H) (hc : ∀ x c, F.up x = some (.inl c) → (c < 0 ∨ (H:ℤ) ≤ c) ∧ -(N:ℤ) ≤ c ∧ c ≤ H + N) (hx : ∀ i < s, x i ≤ N ∨ (H ≤ x i + N ∧ x i ≤ H)) :
    ∃ rk up lw, (D.lay K s c₀ m').Fr F D.ctr (D.sd K) H N s c₀ D.su x (D.Zs K s c₀) (Wz D K) rk up lw := by
  have ga := ok.gads (fun x y h => hK.gap x y (by omega) (by omega)) hK.flt
  have wz : ∀ (θ : {v : F.P // D.fz v.1}) σ, ∃ h : ¬ D.lg θ.1.1, Wz D K (θ, some σ) = D.sd K (.inl ⟨θ.1, h⟩) σ := fun θ σ => ⟨(ok.fz1 _ θ.2).1, dif_pos (ok.fz1 _ θ.2).1⟩
  have wl : ∀ (θ : {v : F.P // D.fz v.1}) σ, D.lg (Wz D K (θ, some σ)).1 := fun θ σ => by obtain ⟨h, e⟩ := wz θ σ; rw [e]; exact ok.side_lg _ _
  -- parents
  obtain ⟨par, hpar⟩ : ∃ par : {v : F.P // D.fz v.1} → Option {v : F.P // D.fz v.1}, ∀ θ, (∀ j, par θ = some j → F.Par j.1 θ.1) ∧ (par θ = none → ∀ u, F.Par u θ.1 → ¬ D.fz u.1) := by
    refine ⟨fun θ => if h : ∃ j : {v : F.P // D.fz v.1}, F.Par j.1 θ.1 then some h.choose else none, fun θ => ⟨fun j h => ?_, fun h u h1 h2 => ?_⟩⟩
    · dsimp only at h; split_ifs at h with h1; cases h; exact h1.choose_spec
    · dsimp only at h; split_ifs at h with h3; exact h3 ⟨⟨u, h2⟩, h1⟩
  -- values at the roots
  obtain ⟨cv, hcv⟩ : ∃ cv : {v : F.P // D.fz v.1} → ℤ, ∀ θ, ((cv θ < 0 ∨ (H:ℤ) ≤ cv θ) ∧ -(N:ℤ) ≤ cv θ ∧ cv θ ≤ H + N ∨ (0 ≤ cv θ ∧ cv θ ≤ N) ∨ ((H:ℤ) ≤ cv θ + N ∧ cv θ ≤ H)) ∧ (∀ c, F.up θ.1.1 = some (.inl c) → cv θ = c) ∧ ∀ i < s, F.up θ.1.1 = some (.inr (D.su i)) → cv θ = x i := by
    have : ∀ θ : {v : F.P // D.fz v.1}, ∃ a : ℤ, ((a < 0 ∨ (H:ℤ) ≤ a) ∧ -(N:ℤ) ≤ a ∧ a ≤ H + N ∨ (0 ≤ a ∧ a ≤ N) ∨ ((H:ℤ) ≤ a + N ∧ a ≤ H)) ∧ (∀ c, F.up θ.1.1 = some (.inl c) → a = c) ∧ ∀ i < s, F.up θ.1.1 = some (.inr (D.su i)) → a = x i := fun θ => by
      rcases h : F.up θ.1.1 with _ | c | y
      · exact ⟨0, .inr (.inl ⟨le_rfl, by positivity⟩), (fun c h => by cases h), fun i _ h => by cases h⟩
      · exact ⟨c, .inl (hc _ _ h), (fun c h => by cases h; rfl), fun i _ h => by cases h⟩
      · by_cases h1 : ∃ i < s, y = D.su i
        · obtain ⟨i, h1, rfl⟩ := h1
          refine ⟨x i, ?_, (fun c h => by cases h), fun j hj h => ?_⟩
          · rcases hx i h1 with h2 | h2
            · exact .inr (.inl ⟨by positivity, by exact_mod_cast h2⟩)
            · exact .inr (.inr ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩)
          · rw [ok.su2 i h1 j hj (Sum.inr.inj (Option.some.inj h))]
        · exact ⟨0, .inr (.inl ⟨le_rfl, by positivity⟩), (fun c h => by cases h), fun i hi h => absurd ⟨i, hi, Sum.inr.inj (Option.some.inj h)⟩ h1⟩
    choose cv h using this
    exact ⟨cv, h⟩
  let rk : {v : F.P // D.fz v.1} → ℕ := fun θ => F.rk θ.1.1 * (∑ x, F.len x) + θ.1.2.1
  have hrk : ∀ a b, par a = some b → rk b < rk a := fun a b h => UF.par_rk ((hpar a).1 b h)
  obtain ⟨lw, hlw⟩ := rk_rec rk par hrk (β := Bool) fun θ o => match o with | none => decide ((N:ℤ) < cv θ) | some b => !b
  let up : {v : F.P // D.fz v.1} → ℤ ⊕ {v : F.P // D.fz v.1} := fun θ => match par θ with | none => .inl (if lw θ then cv θ - H else -cv θ) | some j => .inr j
  have up0 : ∀ θ, par θ = none → up θ = .inl (if lw θ then cv θ - H else -cv θ) ∧ lw θ = decide ((N:ℤ) < cv θ) := fun θ h => by
    refine ⟨by show (match par θ with | none => _ | some j => _) = _; rw [h], ?_⟩
    rw [hlw θ, h]; rfl
  have up1 : ∀ θ j, par θ = some j → up θ = .inr j ∧ lw θ = !lw j := fun θ j h => by
    refine ⟨by show (match par θ with | none => _ | some j => _) = _; rw [h], ?_⟩
    rw [hlw θ, h]; rfl
  have up2 : ∀ θ j, up θ = .inr j → par θ = some j := fun θ j h => by
    rcases h1 : par θ with _ | j'
    · rw [(up0 θ h1).1] at h; cases h
    · rw [(up1 θ j' h1).1] at h; cases h; rfl
  have zz : ∀ v, D.Zp K s c₀ v ↔ D.Zs K s c₀ v ∨ ∃ x, Wz D K x = v := fun v => by
    unfold Zp; refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨γ, h1, h2⟩
      rcases γ with w | l
      · rcases h2 with rfl | ⟨σ, rfl⟩
        · exact ⟨(⟨w.1, h1⟩, none), rfl⟩
        · exact ⟨(⟨w.1, h1⟩, some σ), (wz ⟨w.1, h1⟩ σ).choose_spec⟩
      · exact absurd (ok.ce1 l).1 (ok.fz1 _ h1).1
    · rintro ⟨⟨θ, o⟩, rfl⟩
      have h := (ok.fz1 _ θ.2).1
      rcases o with _ | σ
      · exact ⟨.inl ⟨θ.1, h⟩, θ.2, .inl rfl⟩
      · exact ⟨.inl ⟨θ.1, h⟩, θ.2, .inr ⟨σ, (wz θ σ).choose_spec⟩⟩
  have fzc : ∀ {x : X}, D.fz x → ¬ D.sk s c₀ x := fun h => (ok.fz1 _ h).2.2.2
  refine ⟨rk, up, lw,
    { st := fun v => ok.st_z.trans (zz v)
      dj := fun y h => ?_
      inj := ?_
      hr := fun i j h => ⟨hrk i j (up2 i j h), (up1 i j (up2 i j h)).2⟩
      hN := fun i c h => ?_
      par := fun u v h hu hv => ?_
      con := fun y c h hz => ?_
      gd := fun γ h => ?_
      ml := fun u v c h hu hv => ?_ }⟩
  · -- frozen gadgets are not part of the start
    obtain ⟨θ, _ | σ⟩ := y
    · have h1 := (ok.fz1 _ θ.2).1
      have h : D.Zs K s c₀ θ.1 := h
      rw [← UF.pk_self θ.1] at h
      exact fzc θ.2 ((ok.zs_sh h1).1 h)
    · obtain ⟨h1, e⟩ := wz θ σ
      rw [e] at h
      have g1 := ok.zg (γ := .inl ⟨θ.1, h1⟩) (.inr θ.2)
      have g2 := ok.ho1 _ g1.2.2.1; have g3 := (ok.ll _ g2.1).1
      rw [Dsg.Wk.sd_n g1.2.1 g1.2.2.1] at h
      rcases (ok.zs_lg g2.1 (by split_ifs <;> omega)).1 h with ⟨h5, h6⟩ | ⟨γ', h5, σ', h6, h7⟩
      · have := g2.2.2.2 h5; rcases h6 with h6 | h6 <;> split_ifs at h6 <;> omega
      · have h8 := (ok.zg (.inl h5)).2.2.1
        have h9 := ok.ho2 _ _ g1.2.2.1 h8 (Prod.ext h6.symm (by split_ifs at h7 <;> omega))
        rw [← h9] at h5; exact fzc θ.2 h5
  · rintro ⟨θ, _ | σ⟩ ⟨θ', _ | σ'⟩ e
    · rw [show θ = θ' from Subtype.ext e]
    · exact absurd (wl θ' σ') (by rw [← e]; exact (ok.fz1 _ θ.2).1)
    · exact absurd (wl θ σ) (by rw [e]; exact (ok.fz1 _ θ'.2).1)
    · obtain ⟨h1, e1⟩ := wz θ σ; obtain ⟨h2, e2⟩ := wz θ' σ'
      obtain ⟨h3, rfl⟩ := ga.sinj _ _ _ _ (e1.symm.trans (e.trans e2))
      have h5 := Sum.inl.inj h3
      have h4 : θ.1 = θ'.1 := Subtype.mk.inj h5
      rw [show θ = θ' from Subtype.ext h4]
  · rcases h1 : par i with _ | j
    · obtain ⟨h2, h3⟩ := up0 i h1
      rw [h2] at h
      have h4 := (hcv i).1
      by_cases h5 : (N:ℤ) < cv i
      · rw [h3, if_pos (by simpa using h5)] at h; cases h; omega
      · rw [h3, if_neg (by simpa using h5)] at h; cases h; omega
    · rw [(up1 i j h1).1] at h; cases h
  · -- links between forced packets
    have hu' := ok.st_z.1 hu; have hv' := ok.st_z.1 hv
    by_cases hf : D.fz v.1
    · by_cases hg : D.fz u.1
      · rcases h1 : par ⟨v, hf⟩ with _ | j
        · exact absurd hg ((hpar ⟨v, hf⟩).2 h1 u h)
        · have h2 := (hpar ⟨v, hf⟩).1 j h1
          exact .inr (.inl ⟨⟨v, hf⟩, j, rfl, UF.par_uniq h h2, (up1 _ _ h1).1⟩)
      · rcases h with ⟨y, k, hk, rfl, rfl⟩ | ⟨y, w, h2, rfl, rfl⟩
        · exact absurd hf hg
        · have h3 : D.sk s c₀ y := by
            rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) y with ⟨c, h5⟩ | h5 | h5 | ⟨r, c', rfl⟩
            · exact absurd hu (by rw [(ok.st_mb h5).1]; simp)
            · exact absurd hu (by rw [ok.st_gl h5]; simp)
            · exact h5.resolve_right hg
            · exact absurd hu (by rw [show F.lst (D.cu r c') = F.pk _ _ from rfl, ok.st_cu r c' (UF.lst_lt _)]; simp)
          obtain ⟨k, h4, rfl⟩ := h3
          have h5 : par ⟨F.pk w 0, hf⟩ = none := by
            rcases h1 : par ⟨F.pk w 0, hf⟩ with _ | j
            · rfl
            · have h2' := (hpar ⟨F.pk w 0, hf⟩).1 j h1
              have h6 := UF.par_uniq (.inr ⟨_, w, h2, rfl, rfl⟩) h2'
              exact absurd (by rw [show (F.lst (D.su k)).1 = j.1.1 from congrArg Sigma.fst h6]; exact j.2) hg
          refine .inr (.inr ⟨⟨F.pk w 0, hf⟩, k, h4, rfl, ?_, ?_⟩)
          · show F.pk _ (F.len (D.su k) - 1) = _; rw [(ok.su1 k h4.1).2.2.1]
          · rw [(up0 _ h5).1, (hcv ⟨F.pk w 0, hf⟩).2.2 k h4.1 h2]
    · refine .inl ?_
      rcases h with ⟨y, k, hk, rfl, rfl⟩ | ⟨y, w, h2, rfl, rfl⟩
      · by_cases h3 : D.lg y
        · exact ok.zz_in h3 hk hu' hv'
        · have h4 := ((ok.zp_sh h3).1 hu').resolve_right hf
          exact ⟨(ok.zs_sh h3).2 h4, (ok.zs_sh h3).2 h4⟩
      · exfalso
        have h3 : D.sk s c₀ w := by
          rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) w with ⟨c, h5⟩ | h5 | h5 | ⟨r, c', rfl⟩
          · exact absurd hv (by rw [(ok.st_mb h5).2]; simp)
          · exact absurd hv (by rw [ok.st_g0 h5 fun e => by rw [(F.top w).2 e] at h2; cases h2]; simp)
          · exact h5.resolve_right hf
          · exact absurd hv (by rw [ok.st_cu r c' (F.pos _)]; simp)
        obtain ⟨k, h4, rfl⟩ := h3
        rw [(ok.su1 k h4.1).2.2.2.1] at h2; cases h2
  · -- contacts
    rcases Dsg.Wk.kinds (D := D) (s := s) (c₀ := c₀) y with ⟨c', h5⟩ | h5 | h5 | ⟨r, c', rfl⟩
    · exact absurd hz (by rw [(ok.st_mb h5).2]; simp)
    · exact absurd hz (by rw [ok.st_g0 h5 fun e => by rw [(F.top y).2 e] at h; cases h]; simp)
    · rcases h5 with h5 | h5
      · exact .inl ((ok.zs_sh (ok.sk_n (.inl h5)).1).2 h5)
      · have h6 : par ⟨F.pk y 0, h5⟩ = none := by
          rcases h1 : par ⟨F.pk y 0, h5⟩ with _ | j
          · rfl
          · obtain ⟨l, h7, h8⟩ := UF.lk_of ((hpar ⟨F.pk y 0, h5⟩).1 j h1)
            rcases (hpar ⟨F.pk y 0, h5⟩).1 j h1 with ⟨y', k, hk, h9, h10⟩ | ⟨y', w, h9, h10, h11⟩
            · have := (UF.pk_inj (F.pos y) hk h10).2; omega
            · have h12 : y = w := congrArg Sigma.fst h11
              rw [← h12, h] at h9; cases h9
        exact .inr ⟨⟨F.pk y 0, h5⟩, rfl, by rw [(up0 _ h6).1, (hcv ⟨F.pk y 0, h5⟩).2.1 c h]⟩
    · exact absurd hz (by rw [ok.st_cu r c' (F.pos _)]; simp)
  · have h1 : ¬ D.mg γ := fun h1 => by
      rcases γ with v | l
      · obtain ⟨c, h3⟩ := Option.ne_none_iff_exists'.1 h1
        rw [ok.ctr_m h1 h3] at h; cases h
      · obtain ⟨c, h3, -⟩ := ok.lm l h1
        rw [ok.ctr_m h1 h3] at h; cases h
    rcases ok.ctr_n h1 (m' := m') with h4 | ⟨-, h4⟩ | ⟨r, c, h5, h4⟩
    · rw [h4] at h; cases h
    · rcases γ with v | l
      · rcases h4 with h4 | h4
        · exact .inl (.inr (.inr ⟨.inl v, h4, .inl rfl⟩))
        · exact .inr ⟨⟨v.1, h4⟩, true, rfl, (wz ⟨v.1, h4⟩ true).choose_spec.symm, (wz ⟨v.1, h4⟩ false).choose_spec.symm⟩
      · exact absurd (ok.ce1 l).1 (ok.sk_n h4).1
    · rw [h4] at h; cases h
  · obtain ⟨w, -, h2, h3⟩ := ok.fz_end hv hu h
    rcases h3 with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [⟨⟨F.lst w, h2⟩, rfl⟩, ⟨⟨F.pk w 0, h2⟩, rfl⟩]

end Dsg
end LargeTrees.LongChains
