import LargeTrees.Place.TilesLoads

/-!
# Ends next to hubs

A cell is a contact `v` of a hub (right side) and a neighbour `u` of `v` (left side, labels `12` mod `24`). It is
placed as `v` alone or as a pair, both with step `48`. The pairs use every deficit exactly once by the edge `uv`;
contacts then have load `(1-6q) Eh` and inner edges `6q Eh`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

theorem sum_if_le {ι : Type} [Fintype ι] {M : ℝ} (hM : 0 ≤ M) (Q : ι → Prop) {_ : DecidablePred Q} (hQ : ∀ i j, Q i → Q j → i = j) :
    ∑ i, (if Q i then M else 0) ≤ M := by
  by_cases h : ∃ i, Q i
  · obtain ⟨i, hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ _) fun j _ hj => if_neg fun h1 => hj (hQ j i h1 hi), if_pos hi]
  · rw [sum_eq_zero fun i _ => if_neg fun h1 => h ⟨i, h1⟩]; exact hM

theorem A1_nn {n w p s e x : ℕ} {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) : 0 ≤ A1 n w g p s e x :=
  sum_nonneg fun _ _ => mul_nonneg (hg _) (win_nn _ _ _ _)

theorem A2_nn {n w p s e x : ℕ} {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k) : 0 ≤ A2 n w g p s e x :=
  sum_nonneg fun _ _ => mul_nonneg (hg _) (div_nonneg (sum_nonneg fun _ _ => win_nn _ _ _ _) (Nat.cast_nonneg _))

/-- Decreasing profile of the ends. -/
structure Prof (Eh : ℕ → ℝ) (b l : ℕ) : Prop where
  anti : Antitone Eh
  nn : ∀ h, 0 ≤ Eh h
  le : ∀ h, Eh h ≤ 1 - prof b l h
  zero : ∀ h, 2^l*b ≤ h → Eh h = 0

variable {m n H w : ℕ} {Cx : Type} [Fintype Cx] [DecidableEq Cx]

/-- The tiles; `true` is the child. -/
def tI (q : ℝ) (Eh : ℕ → ℝ) (J₀ c : ℕ) (e : Cx → Bool → Fin (m+1)) : Tiles m Cx (Fin 24 × Fin 3) Bool where
  e := e
  Ed := {(false, true)}
  A τ := if τ.2 = 0 then {false} else univ
  lf _ v := v
  p τ v := if v then (if τ.2 = 1 then 12 else 36) else J₀ + τ.1.val
  s _ _ := 24
  st _ := 48
  g τ k := if τ.2 = 0 then (1-6*q)*Eh (24*k+c) - 12*q*Eh (48*k+c) else 6*q*Eh (48*k+c)

/-- Conditions on the cells. -/
structure CellsI (E : Env m H) (e : Cx → Bool → Fin (m+1)) (y : Cx → Fin (m+1)) (A₀ J₀ : ℕ) : Prop where
  ne : ∀ c, e c false ≠ e c true
  sub : ∀ c v, e c v ∈ E.Λᶜ ∧ e c v ∉ E.Y₀ ∧ e c v ∉ E.PI
  sep : ∀ c c', c ≠ c' → ∀ v v', e c v ≠ e c' v' ∧ ¬ E.G.Adj (e c v) (e c' v')
  adj : ∀ c, E.G.Adj (e c false) (e c true)
  nb : ∀ c, E.nbs (e c false) = {y c} ∧ E.nbs (e c true) = ∅
  lab : ∀ c, (E.f₀ (y c)).val ≤ A₀
  gap : ∀ c, ¬ E.cov (e c false) (y c) → E.C.B ≤ (E.f₀ (y c)).val
  free : ∀ z ∈ E.Y₀, (E.f₀ z).val < J₀ → (E.f₀ z).val % 24 ≠ 12

variable {E : Env m H} {e : Cx → Bool → Fin (m+1)} {y : Cx → Fin (m+1)} {Eh : ℕ → ℝ} {q : ℝ} {A₀ J₀ c b l s₀ r : ℕ}

omit [Fintype Cx] [DecidableEq Cx] in
theorem tI_A {i : Fin 24} {j : Fin 3} (hj : j ≠ 0) : (tI (m:=m) q Eh J₀ c e).A (i, j) = univ := if_neg hj

omit [Fintype Cx] [DecidableEq Cx] in
theorem tI_A0 {i : Fin 24} : (tI (m:=m) q Eh J₀ c e).A (i, 0) = {false} := by
  show (if (i, (0 : Fin 3)).2 = 0 then ({false} : Finset Bool) else univ) = {false}
  exact if_pos rfl

omit [Fintype Cx] [DecidableEq Cx] in
theorem tI_g (hP : Prof Eh b l) (q0 : 0 ≤ q) (q1 : q ≤ 1/300) (τ : Fin 24 × Fin 3) (k : ℕ) :
    0 ≤ (tI (m:=m) q Eh J₀ c e).g τ k ∧ (tI (m:=m) q Eh J₀ c e).g τ k ≤ 1 ∧
      ((tI (m:=m) q Eh J₀ c e).g τ k ≠ 0 → 24*k + c < 2^l*b) := by
  have h1 := hP.nn (48*k+c)
  have h2 := hP.anti (show 24*k+c ≤ 48*k+c by omega)
  have h3 : Eh (24*k+c) ≤ 1 := (hP.le _).trans (sub_le_self _ (prof_nn _ _ _))
  have h4 : 0 ≤ q*(Eh (24*k+c) - Eh (48*k+c)) := mul_nonneg q0 (sub_nonneg.2 h2)
  have h5 : 0 ≤ q*Eh (48*k+c) := mul_nonneg q0 h1
  have h6 : q*Eh (24*k+c) ≤ 1/300*Eh (24*k+c) := mul_le_mul_of_nonneg_right q1 (h1.trans h2)
  have h0 : (tI (m:=m) q Eh J₀ c e).g τ k =
    if τ.2 = 0 then (1-6*q)*Eh (24*k+c) - 12*q*Eh (48*k+c) else 6*q*Eh (48*k+c) := rfl
  rw [h0]
  refine ⟨?_, ?_, fun h7 => not_le.1 fun h8 => h7 ?_⟩
  · split <;> nlinarith only [h1, h2, h4, h5, h6]
  · split <;> nlinarith only [h1, h2, h3, h4, h5, h6]
  · have h9 := hP.zero _ h8
    have h10 : Eh (48*k+c) = 0 := le_antisymm (h2.trans h9.le) h1
    rw [h9, h10]; split <;> ring

omit [Fintype Cx] [DecidableEq Cx] in
/-- **Structural conditions of the ends.** -/
theorem CellsI.good (h : CellsI E e y A₀ J₀) (hE : E.Good J₀ s₀) (hw : 0 < w) (hP : Prof Eh b l) (q0 : 0 ≤ q)
    (q1 : q ≤ 1/300) (hc : c = J₀ + 60 + 96*w + A₀) (hJ : 48 ≤ J₀) (hr : 48 ≤ r)
    (hH : 2*(2^l*b) + A₀ + s₀ + J₀ < m) : (tI q Eh J₀ c e).Good E w 2 r A₀ J₀ s₀ (2^l*b) where
  hw := hw
  inj k v v' he := by
    cases v <;> cases v'
    exacts [rfl, (h.ne k he).elim, (h.ne k he.symm).elim, rfl]
  sub := h.sub
  sep := h.sep
  adj k v v' := by
    show _ ↔ (v, v') ∈ ({(false, true)} : Finset _) ∨ (v', v) ∈ ({(false, true)} : Finset _)
    have h1 := h.adj k
    cases v <;> cases v'
    · simp
    · simpa using h1
    · simpa using h1.symm
    · simp
  asym v v' h1 := by
    have h1 := mem_singleton.1 h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    show _ ∉ ({(false, true)} : Finset _)
    simp
  opp τ f hf _ _ := by
    have h1 := mem_singleton.1 hf
    rw [h1]; exact Bool.false_ne_true
  size τ := (card_le_univ _).trans (by simp)
  hL := by omega
  hst τ := ⟨show 1 ≤ 48 by norm_num, hr⟩
  hs τ v _ := show 1 ≤ 24 by norm_num
  one k v z hz z' hz' h1 h2 := by
    have h1 : z ∈ E.nbs (e k v) := mem_filter.2 ⟨hz, h1⟩
    have h2 : z' ∈ E.nbs (e k v) := mem_filter.2 ⟨hz', h2⟩
    cases v
    · rw [(h.nb k).1, mem_singleton] at h1 h2; rw [h1, h2]
    · rw [(h.nb k).2] at h1; exact (not_mem_empty _ h1).elim
  ct k τ v hv z hz h1 := by
    have h1 : z ∈ E.nbs (e k v) := mem_filter.2 ⟨hz, h1⟩
    cases v
    · rw [(h.nb k).1, mem_singleton] at h1
      rw [h1]
      exact ⟨h.lab k, rfl, (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)⟩
    · rw [(h.nb k).2] at h1; exact (not_mem_empty _ h1).elim
  gap k v z hz h1 h2 := by
    have h1 : z ∈ E.nbs (e k v) := mem_filter.2 ⟨hz, h1⟩
    cases v
    · rw [(h.nb k).1, mem_singleton] at h1
      rw [h1] at h2 ⊢
      exact h.gap k h2
    · rw [(h.nb k).2] at h1; exact (not_mem_empty _ h1).elim
  di τ f hf _ _ := by
    rw [mem_singleton.1 hf]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  pr τ v _ hv := by
    have hv : v = false := hv
    rw [hv]
    exact hJ.trans (Nat.le_add_right _ _)
  rng τ k hg v _ := by
    have h1 := (tI_g hP q0 q1 τ k).2.2 hg
    have h2 := τ.1.isLt
    show (if v then (if τ.2 = 1 then 12 else 36) else J₀ + τ.1.val) + 24*k + 48*w ≤ _
    split
    · split <;> omega
    · omega
  hm := by omega
  fl τ k hg v _ j hj z hz he := by
    have h1 := (tI_g hP q0 q1 τ k).2.2 hg
    have h2 := τ.1.isLt
    have h3 := hE.lab z hz
    cases v
    · have he : (E.f₀ z).val = m - (J₀ + τ.1.val + 24*k + 48*j) := he
      omega
    · have he : (E.f₀ z).val = (if τ.2 = 1 then 12 else 36) + 24*k + 48*j := he
      have h4 := h.free z hz
      split at he <;> omega
  g0 τ k := (tI_g hP q0 q1 τ k).1

section loads
variable {L hm : ℕ}

theorem A1_three {n w p s e x : ℕ} {g g₁ F : ℕ → ℝ} (h : ∀ k, g k + g₁ k + g₁ k = F k) :
    A1 n w g p s e x + A1 n w g₁ p s e x + A1 n w g₁ p s e x = A1 n w F p s e x := by
  unfold A1
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [← h k]; ring

/-- Lengths of the cells. -/
theorem CellsI.LD_eq (h : CellsI E e y A₀ J₀) (hR : (tI q Eh J₀ c e).Good E w L r A₀ J₀ s₀ hm) {d : ℕ} (hd : d ≤ m) :
    (E.fam w ((tI q Eh J₀ c e).part n w)).LD hR.hw (E.fam w ((tI q Eh J₀ c e).part n w)).new d =
      (∑ k, ∑ i : Fin 24, (A1 n w (fun t => (1-6*q)*Eh (24*t+c)) (J₀+i.val+(E.f₀ (y k)).val) 24 48 (m-d) +
        (A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+12) 48 48 (m-d) +
          A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+36) 48 48 (m-d))))/Fintype.card Cx := by
  rw [hR.LD_eq hd]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_three]
  have hA (j : Fin 3) (hj : j ≠ 0) := tI_A (m:=m) (q:=q) (Eh:=Eh) (J₀:=J₀) (c:=c) (e:=e) (i:=i) hj
  have hA0 := tI_A0 (m:=m) (q:=q) (Eh:=Eh) (J₀:=J₀) (c:=c) (e:=e) (i:=i)
  have hF (j : Fin 3) (hj : j ≠ 0) {_ : DecidablePred fun f : Bool × Bool => f.1 ∈ (tI (m:=m) q Eh J₀ c e).A (i, j) ∧
      f.2 ∈ (tI (m:=m) q Eh J₀ c e).A (i, j)} : (tI (m:=m) q Eh J₀ c e).Ed.filter (fun f => f.1 ∈ (tI (m:=m) q Eh J₀ c e).A (i, j) ∧
      f.2 ∈ (tI (m:=m) q Eh J₀ c e).A (i, j)) = {(false, true)} := by
    exact filter_true_of_mem fun f _ => by rw [hA j hj]; exact ⟨mem_univ _, mem_univ _⟩
  have hF0 {_ : DecidablePred fun f : Bool × Bool => f.1 ∈ (tI (m:=m) q Eh J₀ c e).A (i, 0) ∧
      f.2 ∈ (tI (m:=m) q Eh J₀ c e).A (i, 0)} : (tI (m:=m) q Eh J₀ c e).Ed.filter (fun f => f.1 ∈ (tI (m:=m) q Eh J₀ c e).A (i, 0) ∧
      f.2 ∈ (tI (m:=m) q Eh J₀ c e).A (i, 0)) = ∅ := by
    refine filter_false_of_mem fun f hf => ?_
    rw [hA0, mem_singleton.1 hf]
    simp
  have n0 : E.nbs ((tI (m:=m) q Eh J₀ c e).e k false) = {y k} := (h.nb k).1
  have n1 : E.nbs ((tI (m:=m) q Eh J₀ c e).e k true) = ∅ := (h.nb k).2
  rw [hF 1 (by decide), hF 2 (by decide), hF0, hA 1 (by decide), hA 2 (by decide), hA0]
  simp only [sum_singleton, sum_empty, Fintype.sum_bool, n0, n1, zero_add]
  have e1 := A1_three (n:=n) (w:=w) (p:=J₀+i.val+(E.f₀ (y k)).val) (s:=24) (e:=48) (x:=m-d)
    (g:=(tI (m:=m) q Eh J₀ c e).g (i, 0)) (g₁:=fun t => 6*q*Eh (48*t+c)) (F:=fun t => (1-6*q)*Eh (24*t+c)) fun t => by
      show (1-6*q)*Eh (24*t+c) - 12*q*Eh (48*t+c) + _ + _ = _
      ring
  rw [← e1]
  have e2 : A2 n w ((tI (m:=m) q Eh J₀ c e).g (i, 1)) ((tI (m:=m) q Eh J₀ c e).p (i, 1) false + (tI (m:=m) q Eh J₀ c e).p (i, 1) true)
      ((tI (m:=m) q Eh J₀ c e).s (i, 1) false + (tI (m:=m) q Eh J₀ c e).s (i, 1) true) ((tI (m:=m) q Eh J₀ c e).st (i, 1)) (m-d) =
      A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+12) 48 48 (m-d) := rfl
  have e3 : A2 n w ((tI (m:=m) q Eh J₀ c e).g (i, 2)) ((tI (m:=m) q Eh J₀ c e).p (i, 2) false + (tI (m:=m) q Eh J₀ c e).p (i, 2) true)
      ((tI (m:=m) q Eh J₀ c e).s (i, 2) false + (tI (m:=m) q Eh J₀ c e).s (i, 2) true) ((tI (m:=m) q Eh J₀ c e).st (i, 2)) (m-d) =
      A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+36) 48 48 (m-d) := rfl
  rw [e2, e3]
  have e4 (j : Fin 3) (g : ℕ → ℝ) (hg : (tI (m:=m) q Eh J₀ c e).g (i, j) = g) :
      A1 n w ((tI (m:=m) q Eh J₀ c e).g (i, j)) ((tI (m:=m) q Eh J₀ c e).p (i, j) false + (E.f₀ (y k)).val)
      ((tI (m:=m) q Eh J₀ c e).s (i, j) false) ((tI (m:=m) q Eh J₀ c e).st (i, j)) (m-d) =
      A1 n w g (J₀+i.val+(E.f₀ (y k)).val) 24 48 (m-d) := by rw [hg]; rfl
  rw [e4 1 (fun t => 6*q*Eh (48*t+c)) rfl, e4 2 (fun t => 6*q*Eh (48*t+c)) rfl, e4 0 _ rfl]
  ring

/-- **Length load of the cells.** -/
theorem CellsI.LD_bd (h : CellsI E e y A₀ J₀) (hR : (tI q Eh J₀ c e).Good E w L r A₀ J₀ s₀ hm) (hP : Prof Eh b l)
    (q0 : 0 ≤ q) (q1 : q ≤ 1/300) (hc : c = J₀ + 60 + 96*w + A₀) (hN : 0 < Fintype.card Cx) (hmn : m < 24*n) {d : ℕ}
    (hd : d ≤ m) :
    (E.fam w ((tI q Eh J₀ c e).part n w)).LD hR.hw (E.fam w ((tI q Eh J₀ c e).part n w)).new d ≤ Eh (m-d) ∧
    (d + c ≤ m → Eh (m-d + (60 + 96*w + A₀)) ≤
      (E.fam w ((tI q Eh J₀ c e).part n w)).LD hR.hw (E.fam w ((tI q Eh J₀ c e).part n w)).new d) := by
  have hN' : (0:ℝ) < Fintype.card Cx := by exact_mod_cast hN
  have hw := hR.hw
  obtain ⟨x, hx⟩ : ∃ x, x = m - d := ⟨_, rfl⟩
  have q6 : 0 ≤ 1 - 6*q := by linarith only [q1]
  have q6' : 0 ≤ 6*q := by linarith only [q0]
  have eN (M : ℝ) : (∑ _k : Cx, M)/Fintype.card Cx = M := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hN'.ne']
  rw [h.LD_eq hR hd, ← hx]
  constructor
  · refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) hN'.le) (eN _).le
    have ha := h.lab k
    rw [sum_add_distrib]
    have b1 : ∑ i : Fin 24, A1 n w (fun t => (1-6*q)*Eh (24*t+c)) (J₀+i.val+(E.f₀ (y k)).val) 24 48 x ≤
        (1-6*q)*Eh x := by
      refine le_trans (sum_le_sum fun i _ => A1_le hw (by norm_num) (by norm_num) (by norm_num)
        (mul_nonneg q6 (hP.nn x)) fun t _ j hj h1 => ?_) (sum_if_le (mul_nonneg q6 (hP.nn x)) _ fun i i' h1 h2 => ?_)
      · have := i.isLt
        exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) q6
      · have := i.isLt; have := i'.isLt
        exact Fin.ext (by omega)
    have b2 : ∑ i : Fin 24, (A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+12) 48 48 x +
        A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+36) 48 48 x) ≤ 6*q*Eh x := by
      have M0 := mul_nonneg q6' (hP.nn x)
      have b3 (i : Fin 24) (a : ℕ) (ha : a ≤ 36) : A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+a) 48 48 x ≤
          if x % 48 = (J₀+i.val+a) % 48 then 6*q*Eh x else 0 :=
        A2_le hw (by norm_num) (by norm_num) (dvd_refl _) M0 fun t _ i' hi' j hj h1 => by
          have := i.isLt
          exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) q6'
      refine le_trans (sum_le_sum fun i _ => (add_le_add (b3 i 12 (by norm_num)) (b3 i 36 le_rfl)).trans ?_)
        (sum_if_le M0 (fun i : Fin 24 => x % 48 = (J₀+i.val+12) % 48 ∨ x % 48 = (J₀+i.val+36) % 48) fun i i' h1 h2 => ?_)
      · by_cases h1 : x % 48 = (J₀+i.val+12) % 48
        · rw [if_pos h1, if_neg (by omega), if_pos (Or.inl h1), add_zero]
        · rw [if_neg h1, zero_add]
          by_cases h2 : x % 48 = (J₀+i.val+36) % 48
          · rw [if_pos h2, if_pos (Or.inr h2)]
          · rw [if_neg h2, if_neg (not_or.2 ⟨h1, h2⟩)]
      · have := i.isLt; have := i'.isLt
        exact Fin.ext (by omega)
    linarith only [b1, b2]
  · intro hdc
    refine le_trans (eN _).ge (div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) hN'.le)
    have ha := h.lab k
    obtain ⟨M, hM⟩ : ∃ M, M = Eh (x + (60 + 96*w + A₀)) := ⟨_, rfl⟩
    rw [← hM, sum_add_distrib]
    have b1 : (1-6*q)*M ≤ ∑ i : Fin 24, A1 n w (fun t => (1-6*q)*Eh (24*t+c)) (J₀+i.val+(E.f₀ (y k)).val) 24 48 x := by
      let i : Fin 24 := ⟨(x - J₀ - (E.f₀ (y k)).val) % 24, Nat.mod_lt _ (by norm_num)⟩
      refine le_trans ?_ (single_le_sum (f:=fun i : Fin 24 => A1 n w (fun t => (1-6*q)*Eh (24*t+c))
        (J₀+i.val+(E.f₀ (y k)).val) 24 48 x) (fun i _ => A1_nn fun t => mul_nonneg q6 (hP.nn _)) (mem_univ i))
      refine A1_ge hw (by norm_num) (fun t => mul_nonneg q6 (hP.nn _)) fun j hj => ?_
      refine ⟨(x - J₀ - (E.f₀ (y k)).val)/24 - 2*j, ?_, ?_, ?_⟩
      · omega
      · show J₀ + (x - J₀ - (E.f₀ (y k)).val) % 24 + _ + 24*_ + 48*j = x
        omega
      · rw [hM]
        exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) q6
    have b2 : 6*q*M ≤ ∑ i : Fin 24, (A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+12) 48 48 x +
        A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+36) 48 48 x) := by
      have g0 (t : ℕ) : 0 ≤ 6*q*Eh (48*t+c) := mul_nonneg q6' (hP.nn _)
      let i : Fin 24 := ⟨(x - J₀ - 12) % 24, Nat.mod_lt _ (by norm_num)⟩
      refine le_trans ?_ (single_le_sum (f:=fun i : Fin 24 => A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+12) 48 48 x +
        A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+36) 48 48 x) (fun i _ => add_nonneg (A2_nn g0) (A2_nn g0)) (mem_univ i))
      have b3 (a : ℕ) (ha : a ≤ 36) (h1 : (x - J₀ - 12) % 48 = (x - J₀ - 12) % 24 + (a - 12)) (ha' : 12 ≤ a) :
          6*q*M ≤ A2 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val+a) 48 48 x := by
        refine A2_ge hw (by norm_num) g0 fun i' hi' j hj => ?_
        refine ⟨(x - J₀ - 12)/48 - i' - j, ?_, ?_, ?_⟩
        · omega
        · show J₀ + (x - J₀ - 12) % 24 + a + 48*_ + 48*i' + 48*j = x
          omega
        · rw [hM]
          exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) q6'
      by_cases h1 : (x - J₀ - 12) % 48 < 24
      · exact (b3 12 (by norm_num) (by omega) le_rfl).trans (le_add_of_nonneg_right (A2_nn g0))
      · exact (b3 36 le_rfl (by omega) (by norm_num)).trans (le_add_of_nonneg_left (A2_nn g0))
    linarith only [b1, b2]

omit [DecidableEq Cx] in
/-- Labels of the cells: contacts on the right, children on the left. -/
theorem CellsI.LV_bd (hR : (tI q Eh J₀ c e).Good E w L r A₀ J₀ s₀ hm) (hP : Prof Eh b l)
    (q0 : 0 ≤ q) (q1 : q ≤ 1/300) (hc : c = J₀ + 60 + 96*w + A₀) {x : ℕ}
    (hx : x ≤ m) (Q : Fin (m+1) → Prop) :
    (E.fam w ((tI q Eh J₀ c e).part n w)).LV Q x ≤
      (∑ k, ((if Q (e k false) then (1-6*q)*Eh (m-x) else 0) + (if Q (e k true) then 288*q*Eh x else 0)))/Fintype.card Cx := by
  have hw := hR.hw
  have q6 : 0 ≤ 1 - 6*q := by linarith only [q1]
  have q6' : 0 ≤ 6*q := by linarith only [q0]
  have g0 (t : ℕ) : 0 ≤ 6*q*Eh (48*t+c) := mul_nonneg q6' (hP.nn _)
  rw [hR.LV_eq Q hx]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  rw [Fintype.sum_prod_type]
  have key (i : Fin 24) : ∑ j : Fin 3, ∑ v ∈ ((tI q Eh J₀ c e).A (i, j)).filter (fun v => Q ((tI q Eh J₀ c e).e k v)),
      A1 n w ((tI (m:=m) q Eh J₀ c e).g (i, j)) ((tI (m:=m) q Eh J₀ c e).p (i, j) v) ((tI (m:=m) q Eh J₀ c e).s (i, j) v)
        ((tI (m:=m) q Eh J₀ c e).st (i, j)) (atd m ((tI (m:=m) q Eh J₀ c e).lf (i, j) v) x) =
      (if Q (e k false) then A1 n w (fun t => (1-6*q)*Eh (24*t+c)) (J₀+i.val) 24 48 (m-x) else 0) +
      (if Q (e k true) then A1 n w (fun t => 6*q*Eh (48*t+c)) 12 24 48 x + A1 n w (fun t => 6*q*Eh (48*t+c)) 36 24 48 x else 0) := by
    simp only [sum_filter]
    rw [Fin.sum_univ_three, tI_A0, tI_A (i:=i) (j:=1) (by decide), tI_A (i:=i) (j:=2) (by decide)]
    simp only [sum_singleton, Fintype.sum_bool]
    have e1 := A1_three (n:=n) (w:=w) (p:=J₀+i.val) (s:=24) (e:=48) (x:=m-x)
      (g:=(tI (m:=m) q Eh J₀ c e).g (i, 0)) (g₁:=fun t => 6*q*Eh (48*t+c)) (F:=fun t => (1-6*q)*Eh (24*t+c)) fun t => by
        show (1-6*q)*Eh (24*t+c) - 12*q*Eh (48*t+c) + _ + _ = _
        ring
    rw [← e1]
    show (if Q (e k false) then A1 n w ((tI (m:=m) q Eh J₀ c e).g (i, 0)) (J₀+i.val) 24 48 (m-x) else 0) +
      ((if Q (e k true) then A1 n w (fun t => 6*q*Eh (48*t+c)) 12 24 48 x else 0) +
        (if Q (e k false) then A1 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val) 24 48 (m-x) else 0)) +
      ((if Q (e k true) then A1 n w (fun t => 6*q*Eh (48*t+c)) 36 24 48 x else 0) +
        (if Q (e k false) then A1 n w (fun t => 6*q*Eh (48*t+c)) (J₀+i.val) 24 48 (m-x) else 0)) = _
    by_cases h1 : Q (e k false) <;> by_cases h2 : Q (e k true) <;> simp only [h1, h2, if_true, if_false] <;> ring
  rw [sum_congr rfl fun i _ => key i, sum_add_distrib]
  refine add_le_add ?_ ?_
  · split
    · have M0 := mul_nonneg q6 (hP.nn (m-x))
      refine le_trans (sum_le_sum fun i _ => A1_le hw (by norm_num) (by norm_num) (by norm_num) M0
        fun t _ j hj h1 => ?_) (sum_if_le M0 _ fun i i' h1 h2 => ?_)
      · have := i.isLt
        exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) q6
      · have := i.isLt; have := i'.isLt
        exact Fin.ext (by omega)
    · exact (sum_const_zero).le
  · split
    · have M0 := mul_nonneg q6' (hP.nn x)
      have b3 (a : ℕ) (ha : a ≤ 36) : A1 n w (fun t => 6*q*Eh (48*t+c)) a 24 48 x ≤ 6*q*Eh x := by
        refine (A1_le hw (by norm_num) (by norm_num) (by norm_num) M0 fun t _ j hj h1 => ?_).trans ?_
        · exact mul_le_mul_of_nonneg_left (hP.anti (by omega)) q6'
        · split
          exacts [le_rfl, M0]
      refine (sum_le_sum fun i _ => add_le_add (b3 12 (by norm_num)) (b3 36 le_rfl)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    · exact (sum_const_zero).le

omit [Fintype Cx] [DecidableEq Cx] in
theorem tI_sum (hP : Prof Eh b l) (q0 : 0 ≤ q) :
    ∑ τ, ∑ k ∈ range n, (tI (m:=m) q Eh J₀ c e).g τ k ≤ 2^l*b + 24 := by
  rw [Fintype.sum_prod_type]
  have h1 (i : Fin 24) : ∑ j : Fin 3, ∑ k ∈ range n, (tI (m:=m) q Eh J₀ c e).g (i, j) k ≤
      ((2^l*b)/24 + 1 : ℕ) := by
    rw [sum_comm]
    have h2 (k) : ∑ j : Fin 3, (tI (m:=m) q Eh J₀ c e).g (i, j) k = (1-6*q)*Eh (24*k+c) := by
      rw [Fin.sum_univ_three]
      show (1-6*q)*Eh (24*k+c) - 12*q*Eh (48*k+c) + 6*q*Eh (48*k+c) + 6*q*Eh (48*k+c) = _
      ring
    rw [sum_congr rfl fun k _ => h2 k]
    have h3 : ∑ k ∈ range n, (1-6*q)*Eh (24*k+c) ≤ ∑ k ∈ range n, (if k < 2^l*b/24 + 1 then (1:ℝ) else 0) := by
      refine sum_le_sum fun k _ => ?_
      split
      · have h4 : Eh (24*k+c) ≤ 1 := (hP.le _).trans (sub_le_self _ (prof_nn _ _ _))
        have h5 := mul_nonneg q0 (hP.nn (24*k+c))
        linarith only [h4, h5]
      next h4 => rw [hP.zero _ (by omega), mul_zero]
    refine h3.trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have h4 : (range n).filter (fun k => k < 2^l*b/24 + 1) ⊆ range (2^l*b/24 + 1) := fun k hk =>
      mem_range.2 (mem_filter.1 hk).2
    have h5 := card_le_card h4
    rw [card_range] at h5
    exact_mod_cast h5
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : 24*(2^l*b/24 + 1) ≤ 2^l*b + 24 := by omega
  exact_mod_cast h2
end loads
end LargeTrees.Place
