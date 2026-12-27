import LargeTrees.Place.HubEnds
import LargeTrees.Start.Tiling

/-!
# Ends by periodic tilings

Every cell is a copy of a bounded shape. The tiles of `Shape.Tiling` get weight `1-6q`, single edges in the free class
`K-2` of labels weight `6q`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows LargeTrees.Start
open scoped Classical

theorem sum_if_le' {ι : Type} {M : ℝ} (hM : 0 ≤ M) (s : Finset ι) (Q : ι → Prop) {_ : DecidablePred Q}
    (hQ : ∀ i ∈ s, ∀ j ∈ s, Q i → Q j → i = j) : ∑ i ∈ s, (if Q i then M else 0) ≤ M := by
  by_cases h : ∃ i ∈ s, Q i
  · obtain ⟨i, hs, hi⟩ := h
    rw [sum_eq_single_of_mem i hs fun j hj hj' => if_neg fun h1 => hj' (hQ j hj i hs h1 hi), if_pos hi]
  · rw [sum_eq_zero fun i hs => if_neg fun h1 => h ⟨i, hs, h1⟩]; exact hM

theorem dig_mod {K x y : ℕ} (s : Bool) (h : x % (K*K) = y % (K*K)) : Shape.dig K s x = Shape.dig K s y := by
  unfold Shape.dig
  split
  · rw [← Nat.mod_mod_of_dvd x (Dvd.intro K rfl), h, Nat.mod_mod_of_dvd y (Dvd.intro K rfl)]
  · rw [← Nat.mod_mul_right_div_self, h, Nat.mod_mul_right_div_self]

/-- Labels of the single edge for the residue `ρ`. -/
def xs (K W ρ : ℕ) : ℕ := K*(((ρ + W - (K-2))/K + 2)%K) + (K-2)

theorem xs_dig {K W ρ : ℕ} (hK : 3 ≤ K) (hW : K*K ≤ W) : xs K W ρ < W ∧
    Shape.dig K true (xs K W ρ) = K-2 ∧ Shape.dig K false (ρ + W - xs K W ρ) = K-2 := by
  have hK0 : 0 < K := by omega
  obtain ⟨u, hu⟩ : ∃ u, u = (ρ + W - (K-2))/K := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (u + 2)%K := ⟨_, rfl⟩
  have h1 : xs K W ρ = K*a + (K-2) := by unfold xs; rw [← hu, ← ha]
  have ha1 : a < K := by rw [ha]; exact Nat.mod_lt _ hK0
  have h2 : K*(a+1) ≤ K*K := Nat.mul_le_mul_left _ ha1
  rw [Nat.mul_add, Nat.mul_one] at h2
  have h3 := Nat.div_add_mod (ρ + W - (K-2)) K
  have h4 := Nat.mod_lt (ρ + W - (K-2)) hK0
  rw [← hu] at h3
  have hua : a ≤ u := by
    have h5 : K-1 ≤ u := by
      rw [hu, Nat.le_div_iff_mul_le hK0, Nat.sub_mul, one_mul]; omega
    omega
  refine ⟨by omega, ?_, ?_⟩
  · show xs K W ρ % K = _
    rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · show (ρ + W - xs K W ρ)/K % K = _
    have h5 : ρ + W - xs K W ρ = K*(u - a) + (ρ + W - (K-2)) % K := by
      rw [h1, Nat.mul_sub]
      have := Nat.mul_le_mul_left K hua
      omega
    rw [h5, Nat.mul_add_div hK0, Nat.div_eq_of_lt h4, add_zero]
    have h6 := Nat.div_add_mod (u+2) K
    rw [← ha] at h6
    generalize (u+2)/K = v at h6
    have hv : 0 < v ∨ v = 0 := by omega
    rcases hv with hv | hv
    · obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v-1, by omega⟩
      rw [Nat.mul_add, Nat.mul_one] at h6
      rw [show u - a = K*v' + (K-2) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    · rw [hv, Nat.mul_zero] at h6; omega

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Common step. -/
def stZ (P : Shape V) (t : ℕ) : ℕ := P.W t*(P.c true*P.c false)

theorem st_dvd (P : Shape V) (t : ℕ) (β : Bool) : P.st t β ∣ stZ P t := by
  cases β
  · exact ⟨P.cc*P.c true, by unfold stZ Shape.W Shape.st; ring⟩
  · exact ⟨P.cc*P.c false, by unfold stZ Shape.W Shape.st; ring⟩

theorem st_add (P : Shape V) (t : ℕ) : P.st t true + P.st t false = P.W t := by
  unfold Shape.W Shape.st Shape.cc; ring

theorem st_le (P : Shape V) (t : ℕ) (β : Bool) : P.st t β ≤ P.W t := by
  have := st_add P t
  cases β <;> omega

theorem st_KK (P : Shape V) (t : ℕ) (β : Bool) : P.K*P.K ∣ P.st t β := ⟨P.c β*t, by unfold Shape.st; ring⟩

variable {m n H w : ℕ} {Cx : Type} [Fintype Cx] [DecidableEq Cx]

/-- First label of a slot. -/
def pII (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) : {τ // τ ∈ T} ⊕ Fin (P.W t) → V → ℕ :=
  Sum.elim (fun τ v => τ.1.2.2 v) fun ρ v => if P.cl v then xs P.K (P.W t) ρ else ρ + P.W t - xs P.K (P.W t) ρ

/-- Slots of a tile, its share, its edges and their sums. -/
def AII (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (e₀ : V × V) : {τ // τ ∈ T} ⊕ Fin (P.W t) → Finset V :=
  Sum.elim (fun τ => τ.1.2.1) fun _ => {e₀.1, e₀.2}
def aII (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (q : ℝ) : {τ // τ ∈ T} ⊕ Fin (P.W t) → ℝ :=
  Sum.elim (fun _ => 1-6*q) fun _ => 6*q
def FII (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (e₀ : V × V) (τ : {τ // τ ∈ T} ⊕ Fin (P.W t)) : Finset (V × V) :=
  P.Ed.filter fun f => f.1 ∈ AII P t T e₀ τ ∧ f.2 ∈ AII P t T e₀ τ
def sII (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (τ : {τ // τ ∈ T} ⊕ Fin (P.W t)) (f : V × V) : ℕ :=
  pII P t T τ f.1 + pII P t T τ f.2

def tII (q : ℝ) (Eh : ℕ → ℝ) (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (e₀ : V × V) (k₀ C : ℕ)
    (e : Cx → V → Fin (m+1)) : Tiles m Cx ({τ // τ ∈ T} ⊕ Fin (P.W t)) V where
  e := e
  Ed := P.Ed
  A := AII P t T e₀
  lf := Sum.elim (fun τ v => P.side τ.1 v) fun _ v => P.cl v
  p τ v := pII P t T τ v + k₀*P.st t (P.cl v)
  s _ v := P.st t (P.cl v)
  st _ := stZ P t
  g τ k := aII P t T q τ*Eh (P.W t*k + C)

/-- Conditions on the cells. -/
structure CellsII (E : Env m H) (P : Shape V) (t : ℕ) (T : Finset (Shape.Tile V)) (e₀ : V × V)
    (e : Cx → V → Fin (m+1)) (k₀ M : ℕ) : Prop where
  ht : 0 < t
  hT : P.Tiling t T
  e0 : e₀ ∈ P.Ed
  k3 : 3 ≤ P.K
  bd : ∀ τ ∈ T, ∀ v ∈ τ.2.1, τ.2.2 v ≤ M
  bW : 2*P.W t ≤ M
  inj : ∀ c, Injective (e c)
  sub : ∀ c v, e c v ∈ E.Λᶜ ∧ e c v ∉ E.Y₀ ∧ e c v ∉ E.PI
  sep : ∀ c c', c ≠ c' → ∀ v v', e c v ≠ e c' v' ∧ ¬ E.G.Adj (e c v) (e c' v')
  adj : ∀ c v v', E.G.Adj (e c v) (e c v') ↔ (v, v') ∈ P.Ed ∨ (v', v) ∈ P.Ed
  nb : ∀ c v, E.nbs (e c v) = ∅
  free : ∀ y ∈ E.Y₀, ∀ β x, (E.f₀ y).val = atd m β x → 2*x < m → x < k₀ ∨ Shape.dig P.K β x ≠ P.K - 2 ∧
    ∀ τ ∈ T, ∀ v ∈ τ.2.1, P.side τ v = β → ∀ k ≥ k₀, x ≠ τ.2.2 v + k*P.st t (P.cl v)
  kZ : stZ P t ≤ k₀

variable {E : Env m H} {P : Shape V} {t : ℕ} {T : Finset (Shape.Tile V)} {e₀ : V × V} {e : Cx → V → Fin (m+1)}
  {Eh : ℕ → ℝ} {q : ℝ} {A₀ J₀ C b l s₀ r k₀ M : ℕ}

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.W0 (h : CellsII E P t T e₀ e k₀ M) : 0 < P.W t := P.W0 h.ht

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.KW (h : CellsII E P t T e₀ e k₀ M) : P.K*P.K ≤ P.W t :=
  (Nat.le_of_dvd (Nat.mul_pos (P.cpos true) (Nat.mul_pos P.K0 (Nat.mul_pos P.K0 h.ht))) (st_KK P t true)).trans (st_le P t true)

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.st0 (h : CellsII E P t T e₀ e k₀ M) (β : Bool) : 0 < P.st t β :=
  Nat.mul_pos (P.cpos β) (Nat.mul_pos P.K0 (Nat.mul_pos P.K0 h.ht))

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.Z0 (h : CellsII E P t T e₀ e k₀ M) : 0 < stZ P t :=
  Nat.mul_pos h.W0 (Nat.mul_pos (P.cpos _) (P.cpos _))

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.pb (h : CellsII E P t T e₀ e k₀ M) (τ : {τ // τ ∈ T} ⊕ Fin (P.W t)) {v : V}
    (hv : v ∈ AII P t T e₀ τ) : pII P t T τ v ≤ M := by
  rcases τ with τ | ρ
  · exact h.bd _ τ.2 v hv
  · have h1 := h.bW
    have h2 := ρ.isLt
    have h3 := (xs_dig (ρ:=ρ.val) h.k3 h.KW).1
    show (if P.cl v then _ else _) ≤ M
    split <;> omega

omit [Fintype Cx] [DecidableEq Cx] in
theorem tII_g (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (τ : {τ // τ ∈ T} ⊕ Fin (P.W t)) (k : ℕ) :
    0 ≤ (tII (m:=m) q Eh P t T e₀ k₀ C e).g τ k ∧ (tII (m:=m) q Eh P t T e₀ k₀ C e).g τ k ≤ 1 ∧
      ((tII (m:=m) q Eh P t T e₀ k₀ C e).g τ k ≠ 0 → P.W t*k + C < 2^l*b) := by
  have h1 := hP.nn (P.W t*k + C)
  have h3 : Eh (P.W t*k + C) ≤ 1 := (hP.le _).trans (sub_le_self _ (prof_nn _ _ _))
  have key (a : ℝ) (a0 : 0 ≤ a) (a1 : a ≤ 1) : 0 ≤ a*Eh (P.W t*k + C) ∧ a*Eh (P.W t*k + C) ≤ 1 ∧
      (a*Eh (P.W t*k + C) ≠ 0 → P.W t*k + C < 2^l*b) :=
    ⟨mul_nonneg a0 h1, mul_le_one₀ a1 h1 h3, fun h7 => not_le.1 fun h8 => h7 (by rw [hP.zero _ h8, mul_zero])⟩
  rcases τ with τ | ρ
  · exact key (1-6*q) (by linarith only [q1]) (by linarith only [q0])
  · exact key (6*q) (by linarith only [q0]) q1

omit [Fintype Cx] [DecidableEq Cx] in
/-- **Structural conditions of the periodic ends.** -/
theorem CellsII.good (h : CellsII E P t T e₀ e k₀ M) (hw : 0 < w) (hP : Prof Eh b l)
    (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) (hJ : J₀ ≤ k₀*P.W t) {L : ℕ}
    (hL : Fintype.card V ≤ L) (hr : (L+1)^2 ≤ r) (hZr : stZ P t ≤ r)
    (hH : 2*(2^l*b) + A₀ + s₀ < m) : (tII q Eh P t T e₀ k₀ C e).Good E w L r A₀ J₀ s₀ (2^l*b) where
  hw := hw
  inj := h.inj
  sub := h.sub
  sep := h.sep
  adj := h.adj
  asym v v' h1 h2 := by
    have h3 := (P.bip _ h1).1
    have h4 := (P.bip _ h2).2
    exact Bool.false_ne_true (h4.symm.trans h3)
  opp τ f hf _ _ := by
    obtain ⟨h3, h4⟩ := P.bip _ hf
    rcases τ with τ | ρ
    · show P.side τ.1 f.1 ≠ P.side τ.1 f.2
      unfold Shape.side
      rw [h3, h4]
      cases τ.1.1 <;> decide
    · show P.cl f.1 ≠ P.cl f.2
      rw [h3, h4]; decide
  size τ := (card_le_univ _).trans hL
  hL := hr
  hst τ := ⟨h.Z0, hZr⟩
  hs τ v _ := h.st0 _
  one k v z hz z' hz' h1 h2 := by
    have h1 : z ∈ E.nbs (e k v) := mem_filter.2 ⟨hz, h1⟩
    rw [h.nb] at h1; exact (not_mem_empty _ h1).elim
  ct k τ v hv z hz h1 := by
    have h1 : z ∈ E.nbs (e k v) := mem_filter.2 ⟨hz, h1⟩
    rw [h.nb] at h1; exact (not_mem_empty _ h1).elim
  gap k v z hz h1 h2 := by
    have h1 : z ∈ E.nbs (e k v) := mem_filter.2 ⟨hz, h1⟩
    rw [h.nb] at h1; exact (not_mem_empty _ h1).elim
  di τ f hf _ _ := by
    obtain ⟨h3, h4⟩ := P.bip _ hf
    show J₀ ≤ pII P t T τ f.1 + k₀*P.st t (P.cl f.1) + (pII P t T τ f.2 + k₀*P.st t (P.cl f.2))
    rw [h3, h4]
    have := st_add P t
    rw [← this, Nat.mul_add] at hJ
    omega
  pr τ v _ _ := by
    show stZ P t ≤ pII P t T τ v + k₀*P.st t (P.cl v)
    have h1 := Nat.mul_le_mul_left k₀ (h.st0 (P.cl v))
    have h2 := h.kZ
    omega
  rng τ k hg v hv := by
    have h1 := (tII_g hP q0 q1 τ k).2.2 hg
    have h2 := h.pb τ hv
    show pII P t T τ v + k₀*P.st t (P.cl v) + P.st t (P.cl v)*k + stZ P t*w ≤ _
    have h3 := Nat.mul_le_mul_left k₀ (st_le P t (P.cl v))
    have h4 := Nat.mul_le_mul_right k (st_le P t (P.cl v))
    rw [mul_comm (stZ P t) w]
    omega
  hm := hH
  fl τ k hg v hv j hj z hz he := by
    have h1 := (tII_g hP q0 q1 τ k).2.2 hg
    have h2 := h.pb τ hv
    have h3 := Nat.mul_le_mul_left k₀ (st_le P t (P.cl v))
    have h4 := Nat.mul_le_mul_right k (st_le P t (P.cl v))
    have h5 : stZ P t*j ≤ w*stZ P t := by rw [mul_comm w]; exact Nat.mul_le_mul_left _ hj.le
    obtain ⟨x, hx⟩ : ∃ x, x = pII P t T τ v + k₀*P.st t (P.cl v) + P.st t (P.cl v)*k + stZ P t*j := ⟨_, rfl⟩
    have he : (E.f₀ z).val = atd m ((tII (m:=m) q Eh P t T e₀ k₀ C e).lf τ v) x := by rw [hx]; exact he
    have h0 : k₀ ≤ x := by
      have := Nat.le_mul_of_pos_right k₀ (h.st0 (P.cl v)); omega
    obtain ⟨h6, h7⟩ := (h.free z hz _ x he (by omega)).resolve_left (not_lt.2 h0)
    obtain ⟨z', hz'⟩ := st_dvd P t (P.cl v)
    have h8 : x = pII P t T τ v + (k₀ + k + z'*j)*P.st t (P.cl v) := by rw [hx, hz']; ring
    rcases τ with τ | ρ
    · exact h7 τ.1 τ.2 v hv rfl _ (by omega) h8
    · apply h6
      obtain ⟨z'', hz''⟩ := st_KK P t (P.cl v)
      have h9 : x % (P.K*P.K) = pII P t T (.inr ρ) v % (P.K*P.K) := by
        rw [h8, hz'', show (k₀ + k + z'*j)*(P.K*P.K*z'') = P.K*P.K*((k₀ + k + z'*j)*z'') by ring, Nat.add_mul_mod_self_left]
      rw [dig_mod _ h9]
      have h10 := xs_dig (ρ:=ρ.val) h.k3 h.KW
      show Shape.dig P.K (P.cl v) (if P.cl v then xs P.K (P.W t) ρ else ρ + P.W t - xs P.K (P.W t) ρ) = _
      cases P.cl v
      · exact h10.2.2
      · exact h10.2.1
  g0 τ k := (tII_g hP q0 q1 τ k).1

section lengths
variable {L hm : ℕ}

theorem aII_nn (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (τ) : 0 ≤ aII P t T q τ := by
  rcases τ with τ | ρ
  · show 0 ≤ 1 - 6*q; linarith only [q1]
  · show 0 ≤ 6*q; linarith only [q0]

theorem gII_nn (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (τ) (k : ℕ) : 0 ≤ aII P t T q τ*Eh (P.W t*k + C) :=
  mul_nonneg (aII_nn q0 q1 τ) (hP.nn _)

/-- Lengths of the cells. -/
theorem CellsII.LD_eq (h : CellsII E P t T e₀ e k₀ M) (hR : (tII q Eh P t T e₀ k₀ C e).Good E w L r A₀ J₀ s₀ hm)
    {d : ℕ} (hd : d ≤ m) :
    (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).LD hR.hw (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).new d =
      (∑ _k : Cx, ∑ τ, ∑ f ∈ FII P t T e₀ τ, A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C))
        (sII P t T τ f + k₀*P.W t) (P.W t) (stZ P t) (m-d))/Fintype.card Cx := by
  rw [hR.LD_eq hd]
  congr 1
  refine sum_congr rfl fun k _ => sum_congr rfl fun τ _ => ?_
  have h1 : ∑ v ∈ (tII (m:=m) q Eh P t T e₀ k₀ C e).A τ, ∑ y ∈ E.nbs ((tII (m:=m) q Eh P t T e₀ k₀ C e).e k v),
      A1 n w ((tII (m:=m) q Eh P t T e₀ k₀ C e).g τ) ((tII (m:=m) q Eh P t T e₀ k₀ C e).p τ v + (E.f₀ y).val)
        ((tII (m:=m) q Eh P t T e₀ k₀ C e).s τ v) ((tII (m:=m) q Eh P t T e₀ k₀ C e).st τ) (m-d) = 0 := by
    refine sum_eq_zero fun v _ => ?_
    rw [show E.nbs ((tII (m:=m) q Eh P t T e₀ k₀ C e).e k v) = ∅ from h.nb k v, sum_empty]
  rw [h1, add_zero]
  refine sum_congr ?_ fun f hf => ?_
  · unfold FII
    congr
  obtain ⟨h3, h4⟩ := P.bip _ (mem_filter.1 hf).1
  have e1 : (tII (m:=m) q Eh P t T e₀ k₀ C e).s τ f.1 + (tII (m:=m) q Eh P t T e₀ k₀ C e).s τ f.2 = P.W t := by
    show P.st t (P.cl f.1) + P.st t (P.cl f.2) = _
    rw [h3, h4, st_add]
  have e2 : (tII (m:=m) q Eh P t T e₀ k₀ C e).p τ f.1 + (tII (m:=m) q Eh P t T e₀ k₀ C e).p τ f.2 =
      sII P t T τ f + k₀*P.W t := by
    show pII P t T τ f.1 + k₀*P.st t (P.cl f.1) + (pII P t T τ f.2 + k₀*P.st t (P.cl f.2)) = _
    rw [h3, h4, ← st_add]; unfold sII; ring
  rw [e1, e2]; rfl

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.sM (h : CellsII E P t T e₀ e k₀ M) {τ} {f} (hf : f ∈ FII P t T e₀ τ) : sII P t T τ f ≤ 2*M := by
  obtain ⟨_, h1, h2⟩ := mem_filter.1 hf
  have h3 := h.pb τ h1
  have h4 := h.pb τ h2
  unfold sII; omega

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.Fr (h : CellsII E P t T e₀ e k₀ M) (ρ : Fin (P.W t)) : FII P t T e₀ (.inr ρ) = {e₀} := by
  refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨h.e0, mem_insert_self _ _,
    mem_insert_of_mem (mem_singleton_self _)⟩, fun f hf => ?_⟩
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hf
  have h2 : f.1 ∈ ({e₀.1, e₀.2} : Finset V) := h2
  have h3 : f.2 ∈ ({e₀.1, e₀.2} : Finset V) := h3
  rw [mem_insert, mem_singleton] at h2 h3
  obtain ⟨b1, b2⟩ := P.bip _ h1
  obtain ⟨b3, b4⟩ := P.bip _ h.e0
  refine Prod.ext (h2.resolve_right fun h4 => ?_) (h3.resolve_left fun h4 => ?_)
  · rw [h4, b4] at b1; exact Bool.false_ne_true b1
  · rw [h4, b3] at b2; exact Bool.false_ne_true b2.symm

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.sr (h : CellsII E P t T e₀ e k₀ M) (ρ : Fin (P.W t)) : sII P t T (.inr ρ) e₀ = ρ + P.W t := by
  obtain ⟨b3, b4⟩ := P.bip _ h.e0
  show (if P.cl e₀.1 then _ else _) + (if P.cl e₀.2 then _ else _) = _
  rw [if_pos b3, if_neg (by rw [b4]; exact Bool.false_ne_true)]
  have := (xs_dig (ρ:=ρ.val) h.k3 h.KW).1
  omega

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.inner_le (h : CellsII E P t T e₀ e k₀ M) (hw : 0 < w) (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1)
    (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) (x : ℕ) {τ} {f} (hf : f ∈ FII P t T e₀ τ) :
    A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t) (stZ P t) x ≤
      if x % P.W t = sII P t T τ f % P.W t then aII P t T q τ*Eh x else 0 := by
  have h1 := A2_le (n:=n) (g:=fun k => aII P t T q τ*Eh (P.W t*k + C)) (p:=sII P t T τ f + k₀*P.W t) (x:=x)
    (M:=aII P t T q τ*Eh x) hw h.W0 h.Z0 (Dvd.intro _ rfl)
    (mul_nonneg (aII_nn q0 q1 τ) (hP.nn x)) fun k _ i hi j hj h2 => by
      refine mul_le_mul_of_nonneg_left (hP.anti ?_) (aII_nn q0 q1 τ)
      have h3 := h.sM hf
      have h4 : stZ P t*i ≤ w*stZ P t := by rw [mul_comm w]; exact Nat.mul_le_mul_left _ hi.le
      have h5 : stZ P t*j ≤ w*stZ P t := by rw [mul_comm w]; exact Nat.mul_le_mul_left _ hj.le
      omega
  rwa [Nat.add_mul_mod_self_right] at h1

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.inner_ge (h : CellsII E P t T e₀ e k₀ M) (hw : 0 < w) (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1)
    (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) {x : ℕ} (hx : C ≤ x) (hxn : x < n) {τ} {f} (hf : f ∈ FII P t T e₀ τ)
    (hr : x % P.W t = sII P t T τ f % P.W t) : aII P t T q τ*Eh (x + (2*M + 2*(w*stZ P t))) ≤
    A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t) (stZ P t) x := by
  refine A2_ge hw h.Z0 (gII_nn hP q0 q1 τ) fun i hi j hj => ?_
  have h3 := h.sM hf
  have W0 := h.W0
  have h4 : stZ P t*i ≤ w*stZ P t := by rw [mul_comm w]; exact Nat.mul_le_mul_left _ hi.le
  have h5 : stZ P t*j ≤ w*stZ P t := by rw [mul_comm w]; exact Nat.mul_le_mul_left _ hj.le
  obtain ⟨z, hz⟩ : P.W t ∣ stZ P t := Dvd.intro _ rfl
  obtain ⟨u, hu⟩ : ∃ u, x = sII P t T τ f + P.W t*u := by
    have h6 : sII P t T τ f ≤ x := by omega
    obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' h6).1 hr.symm
    exact ⟨u, by omega⟩
  have h7 : k₀ + z*i + z*j ≤ u := by
    refine Nat.le_of_mul_le_mul_left (c:=P.W t) ?_ W0
    have e1 : P.W t*(k₀ + z*i + z*j) = k₀*P.W t + stZ P t*i + stZ P t*j := by rw [hz]; ring
    rw [e1]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h7
  have e2 : P.W t*(k₀ + z*i + z*j + k) = k₀*P.W t + stZ P t*i + stZ P t*j + P.W t*k := by rw [hz]; ring
  rw [e2] at hu
  refine ⟨k, ?_, by omega, ?_⟩
  · have : k ≤ P.W t*k := Nat.le_mul_of_pos_left _ W0
    omega
  · exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) (aII_nn q0 q1 τ)

omit [Fintype Cx] [DecidableEq Cx] in
/-- One edge for every deficit. -/
theorem CellsII.one_inl (h : CellsII E P t T e₀ e k₀ M) {N : ℝ} (hN : 0 ≤ N) (x : ℕ) :
    ∑ τ : {τ // τ ∈ T}, ∑ f ∈ FII P t T e₀ (.inl τ), (if x % P.W t = sII P t T (.inl τ) f % P.W t then N else 0) ≤ N := by
  rw [sum_sigma']
  refine sum_if_le' hN _ (fun z : (_ : {τ // τ ∈ T}) × (V × V) => x % P.W t = sII P t T (.inl z.1) z.2 % P.W t)
    fun z hz z' hz' h1 h2 => ?_
  obtain ⟨_, h3⟩ := mem_sigma.1 hz
  obtain ⟨_, h4⟩ := mem_sigma.1 hz'
  obtain ⟨h5, h6, h7⟩ := mem_filter.1 h3
  obtain ⟨h8, h9, h10⟩ := mem_filter.1 h4
  obtain ⟨⟨τ, hτ⟩, f⟩ := z
  obtain ⟨⟨τ', hτ'⟩, f'⟩ := z'
  obtain ⟨h11, h12⟩ := h.hT.len τ hτ τ' hτ' f h5 f' h8 h6 h7 h9 h10 (h1.symm.trans h2)
  subst h11; rw [show f = f' from h12]

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.one_inr (h : CellsII E P t T e₀ e k₀ M) {N : ℝ} (hN : 0 ≤ N) (x : ℕ) :
    ∑ ρ : Fin (P.W t), ∑ f ∈ FII P t T e₀ (.inr ρ), (if x % P.W t = sII P t T (.inr ρ) f % P.W t then N else 0) ≤ N := by
  refine le_trans (le_of_eq (sum_congr rfl fun ρ _ => ?_)) (sum_if_le hN
    (fun ρ : Fin (P.W t) => x % P.W t = ρ.val) fun i j h1 h2 => Fin.ext (h1.symm.trans h2))
  rw [h.Fr, sum_singleton, h.sr, Nat.add_mod_right, Nat.mod_eq_of_lt ρ.isLt]

omit [Fintype Cx] [DecidableEq Cx] in
theorem CellsII.sum_le (h : CellsII E P t T e₀ e k₀ M) (hw : 0 < w) (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1)
    (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t))) (x : ℕ) :
    ∑ τ, ∑ f ∈ FII P t T e₀ τ, A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t)
      (stZ P t) x ≤ Eh x := by
  have h0 : ∑ τ, ∑ f ∈ FII P t T e₀ τ, A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t)
      (stZ P t) x ≤ ∑ τ, ∑ f ∈ FII P t T e₀ τ, (if x % P.W t = sII P t T τ f % P.W t then aII P t T q τ*Eh x else 0) := by
    refine sum_le_sum fun τ _ => ?_
    refine sum_le_sum fun f hf => ?_
    exact h.inner_le hw hP q0 q1 hC x hf
  refine h0.trans ?_
  rw [Fintype.sum_sum_type]
  have q6 : 0 ≤ 1 - 6*q := by linarith only [q1]
  have q6' : 0 ≤ 6*q := by linarith only [q0]
  have b3 : (1-6*q)*Eh x + 6*q*Eh x = Eh x := by ring
  have e1 (τ) : aII P t T q (.inl τ) = 1-6*q := rfl
  have e2 (ρ) : aII P t T q (.inr ρ) = 6*q := rfl
  simp only [e1, e2]
  have b1 := h.one_inl (mul_nonneg q6 (hP.nn x)) x
  have b2 := h.one_inr (mul_nonneg q6' (hP.nn x)) x
  linarith only [b1, b2, b3]

/-- **Length load of the periodic ends.** -/
theorem CellsII.LD_le (h : CellsII E P t T e₀ e k₀ M) (hR : (tII q Eh P t T e₀ k₀ C e).Good E w L r A₀ J₀ s₀ hm)
    (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t)))
    (hN : 0 < Fintype.card Cx) {d : ℕ} (hd : d ≤ m) :
    (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).LD hR.hw (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).new d ≤ Eh (m-d) := by
  have hN' : (0:ℝ) < Fintype.card Cx := by exact_mod_cast hN
  rw [h.LD_eq hR hd, div_le_iff₀ hN']
  obtain ⟨x, hx⟩ : ∃ x, x = m - d := ⟨_, rfl⟩
  rw [← hx]
  refine (sum_le_card_nsmul univ _ (Eh x) fun k _ => ?_).trans (le_of_eq ((nsmul_eq_mul _ _).trans (mul_comm _ _)))
  exact h.sum_le hR.hw hP q0 q1 hC x
theorem CellsII.LD_ge (h : CellsII E P t T e₀ e k₀ M) (hR : (tII q Eh P t T e₀ k₀ C e).Good E w L r A₀ J₀ s₀ hm)
    (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : 6*q ≤ 1) (hC : C = k₀*P.W t + (2*M + 2*(w*stZ P t)))
    (hN : 0 < Fintype.card Cx) {d : ℕ} (hd : d + C ≤ m) (hdn : m - d < n) :
    Eh (m-d + (2*M + 2*(w*stZ P t))) ≤
      (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).LD hR.hw (E.fam w ((tII q Eh P t T e₀ k₀ C e).part n w)).new d := by
  have hN' : (0:ℝ) < Fintype.card Cx := by exact_mod_cast hN
  have W0 := h.W0
  rw [h.LD_eq hR (by omega), le_div_iff₀ hN']
  obtain ⟨x, hx⟩ : ∃ x, x = m - d := ⟨_, rfl⟩
  have hxC : C ≤ x := by omega
  rw [← hx] at hdn ⊢
  refine (le_of_eq ((mul_comm _ _).trans (nsmul_eq_mul _ _).symm)).trans (card_nsmul_le_sum univ _ _ fun k _ => ?_)
  have key {τ} {f} (hf : f ∈ FII P t T e₀ τ) (hr : x % P.W t = sII P t T τ f % P.W t) :
      aII P t T q τ*Eh (x + (2*M + 2*(w*stZ P t))) ≤ ∑ f ∈ FII P t T e₀ τ,
        A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t) (stZ P t) x :=
    (h.inner_ge hR.hw hP q0 q1 hC hxC hdn hf hr).trans
      (single_le_sum (f:=fun f => A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t)
        (stZ P t) x) (fun f _ => A2_nn (gII_nn hP q0 q1 τ)) hf)
  have nn (τ) : 0 ≤ ∑ f ∈ FII P t T e₀ τ,
      A2 n w (fun k => aII P t T q τ*Eh (P.W t*k + C)) (sII P t T τ f + k₀*P.W t) (P.W t) (stZ P t) x :=
    sum_nonneg fun f _ => A2_nn (gII_nn hP q0 q1 τ)
  obtain ⟨τ, hτ, f, hf, h1, h2, h3⟩ := h.hT.cov (x % P.W t) (Nat.mod_lt _ W0)
  have b1 := key (τ:=.inl ⟨τ, hτ⟩) (mem_filter.2 ⟨hf, h1, h2⟩) h3.symm
  have b2 := key (τ:=.inr ⟨x % P.W t, Nat.mod_lt _ W0⟩) (f:=e₀) (by rw [h.Fr]; exact mem_singleton_self _) (by
    rw [h.sr, Nat.add_mod_right]; exact (Nat.mod_mod _ _).symm)
  have b3 := add_le_add (single_le_sum (f:=fun τ : {τ // τ ∈ T} => ∑ f ∈ FII P t T e₀ (.inl τ),
      A2 n w (fun k => aII P t T q (.inl τ)*Eh (P.W t*k + C)) (sII P t T (.inl τ) f + k₀*P.W t) (P.W t) (stZ P t) x)
      (fun τ _ => nn _) (mem_univ ⟨τ, hτ⟩))
    (single_le_sum (f:=fun ρ : Fin (P.W t) => ∑ f ∈ FII P t T e₀ (.inr ρ),
      A2 n w (fun k => aII P t T q (.inr ρ)*Eh (P.W t*k + C)) (sII P t T (.inr ρ) f + k₀*P.W t) (P.W t) (stZ P t) x)
      (fun ρ _ => nn _) (mem_univ ⟨x % P.W t, Nat.mod_lt _ W0⟩))
  rw [Fintype.sum_sum_type]
  refine le_trans (le_of_eq ?_) ((add_le_add b1 b2).trans b3)
  show _ = (1-6*q)*_ + 6*q*_
  ring
end lengths

end LargeTrees.Place
