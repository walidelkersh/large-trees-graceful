import LargeTrees.Rows.CoreStep
import LargeTrees.Rows.SteerWith

/-!
# The core placement

`Rules.place`: `T` vertices are placed one after another. A completion site takes a uniform position if the rules accept it; otherwise, and at every other
vertex, a random option is taken. At the end the positions are typical (`H z < 1`, where `H` is a conditional failure probability), few copies are
rejected, and every linear relation between objects and tracked positions is met by few copies.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function RandomTree.Colour
open scoped Classical

variable {m T : ℕ}

/-- Rules of a placement in `T` steps. `new`: tag, sign and constant of the objects made in a step. -/
structure Rules (m T : ℕ) where
  inv : ℕ → (Fin T → Fin (m+1)) → Prop
  co : Fin T → Prop
  acc : Fin T → (Fin T → Fin (m+1)) → Fin (m+1) → Prop
  opt : Fin T → (Fin T → Fin (m+1)) → Finset (Fin (m+1))
  new : Fin T → (Fin T → Fin (m+1)) → Finset (Fin 4 × ℤ × ℤ)

/-- The rules never get stuck. -/
structure Rules.Ok (R : Rules m T) (c₁ : ℝ) (K : ℕ) (r : Fin T → ℝ) : Prop where
  acc_co : ∀ j g z, R.acc j g z → R.co j
  acc_inv : ∀ (j : Fin T) g z, R.inv j.val g → R.acc j g z → R.inv (j.val+1) (update g j z)
  opt_inv : ∀ (j : Fin T) g b, R.inv j.val g → b ∈ R.opt j g → R.inv (j.val+1) (update g j b)
  opt_card : ∀ (j : Fin T) g, R.inv j.val g → c₁ ≤ (R.opt j g).card
  rej : ∀ (j : Fin T) g, R.inv j.val g → R.co j → ∑ z, ind (¬ R.acc j g z) ≤ r j
  new_card : ∀ (j : Fin T) g, R.inv j.val g → (R.new j g).card ≤ K
  new_ne : ∀ (j : Fin T) g, R.inv j.val g → ∀ n ∈ R.new j g, n.2.1 ≠ 0
  loc : ∀ (j : Fin T) g g', (∀ i : Fin T, i.val < j.val → g i = g' i) → R.new j g = R.new j g'

variable {R : Rules m T} {c₁ : ℝ} {K n₀ : ℕ} {r : Fin T → ℝ}

/-- Tracked position of step `j`. -/
def Rules.trk (R : Rules m T) (g z : Fin T → Fin (m+1)) (j : Fin T) : Fin (m+1) := if R.co j then z j else g j

/-- Step `j` meets the relation `object + be * position = t` with an object made before step `i`, except with its own label in the trivial way. -/
def Rules.hit (R : Rules m T) (V₀ : Finset (Fin 4 × ℤ)) (g z : Fin T → Fin (m+1)) (i : ℕ) (tag : Fin 4) (be t : ℤ) (j : Fin T) : Prop :=
  (∃ o ∈ V₀, o.1 = tag ∧ o.2 + be * ((R.trk g z j).val:ℤ) = t) ∨
    ∃ j' : Fin T, j'.val < i ∧ ∃ n ∈ R.new j' g, n.1 = tag ∧ ¬ (j' = j ∧ g j = R.trk g z j ∧ n.2.1 + be = 0) ∧ nval n (g j') + be * ((R.trk g z j).val:ℤ) = t

/-- State of the placement: labels, positions, objects and charges. -/
structure CSt (m T : ℕ) (X : Type) where
  g : Fin T → Fin (m+1)
  z : Fin T → Fin (m+1)
  V : Finset (Fin 4 × ℤ)
  ch : X → ℝ

variable {Q 𝒴 : Type} {Be Ts : Finset ℤ}

/-- Tests. -/
abbrev Tt (Q 𝒴 : Type) (Be Ts : Finset ℤ) := Unit ⊕ (Q × 𝒴) ⊕ (Q × Fin 4 × Be × Ts)

/-- New charges in a step. -/
def Rules.dch (R : Rules m T) (w : Q → Fin T → ℝ) (S : 𝒴 → Finset (Fin (m+1))) (wr : Fin T → ℝ) (s : CSt m T (Tt Q 𝒴 Be Ts)) (j : Fin T)
    (x : Fin (m+1) × Fin (m+1)) : Tt Q 𝒴 Be Ts → ℝ
  | .inl _ => wr j * ind (R.co j ∧ labz (R.acc j s.g) x ≠ x.1)
  | .inr (.inl q) => w q.1 j * ind (trkz (R.co j) x ∈ S q.2)
  | .inr (.inr q) => inc (w q.1) (R.trk s.g s.z) j (R.new j s.g) s.V q.2.1 q.2.2.1 q.2.2.2 (labz (R.acc j s.g) x) (trkz (R.co j) x)

/-- The next state. -/
def Rules.nxt (R : Rules m T) (w : Q → Fin T → ℝ) (S : 𝒴 → Finset (Fin (m+1))) (wr : Fin T → ℝ) (s : CSt m T (Tt Q 𝒴 Be Ts)) (j : Fin T)
    (x : Fin (m+1) × Fin (m+1)) : CSt m T (Tt Q 𝒴 Be Ts) where
  g := update s.g j (labz (R.acc j s.g) x)
  z := update s.z j x.1
  V := s.V ∪ (R.new j s.g).image fun n => (n.1, nval n (labz (R.acc j s.g) x))
  ch q := s.ch q + R.dch w S wr s j x q

/-- What is known before step `i`. -/
structure CInv (R : Rules m T) (V₀ : Finset (Fin 4 × ℤ)) (K n₀ : ℕ) (w : Q → Fin T → ℝ) (S : 𝒴 → Finset (Fin (m+1))) (wr : Fin T → ℝ) (i : ℕ)
    (s : CSt m T (Tt Q 𝒴 Be Ts)) : Prop where
  inv : R.inv i s.g
  sub : V₀ ⊆ s.V
  obj : ∀ j : Fin T, j.val < i → ∀ n ∈ R.new j s.g, (n.1, nval n (s.g j)) ∈ s.V
  card : s.V.card ≤ n₀ + K * i
  rej : ∑ j, wr j * ind (j.val < i ∧ R.co j ∧ s.g j ≠ s.z j) ≤ s.ch (.inl ())
  occ : ∀ k y, ∑ j, w k j * ind (j.val < i ∧ R.trk s.g s.z j ∈ S y) ≤ s.ch (.inr (.inl (k, y)))
  tst : ∀ k tag (be : Be) (t : Ts), ∑ j, w k j * ind (j.val < i ∧ R.hit V₀ s.g s.z i tag be t j) ≤ s.ch (.inr (.inr (k, tag, be, t)))

theorem sum_step {w : Fin T → ℝ} (hw : ∀ i, 0 ≤ w i) (j : Fin T) {P P' N : Fin T → Prop} {q : Prop} (h1 : ∀ i, i.val < j.val → P' i → P i ∨ N i) (h2 : P' j → q) :
    ∑ i, w i * ind (i.val < j.val+1 ∧ P' i) ≤ ∑ i, w i * ind (i.val < j.val ∧ P i) + (∑ i, w i * ind (i.val < j.val ∧ N i) + w j * ind q) := by
  have h3 : w j * ind q = ∑ i, if i = j then w j * ind q else 0 := by rw [sum_ite_eq' univ j, if_pos (mem_univ _)]
  rw [h3, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases h4 : i = j
  · subst h4
    rw [if_pos rfl]
    have h5 := mul_le_mul_of_nonneg_left (ind_mono (p:=i.val < i.val+1 ∧ P' i) (q:=q) fun h => h2 h.2) (hw i)
    have h6 := mul_nonneg (hw i) (ind_nonneg (i.val < i.val ∧ P i))
    have h7 := mul_nonneg (hw i) (ind_nonneg (i.val < i.val ∧ N i))
    linarith only [h5, h6, h7]
  · rw [if_neg h4, add_zero, ← mul_add]
    refine mul_le_mul_of_nonneg_left ((ind_mono fun h => ?_).trans (ind_or _ _)) (hw i)
    have h5 : i.val < j.val := lt_of_le_of_ne (Nat.lt_succ_iff.1 h.1) fun h6 => h4 (Fin.ext h6)
    exact (h1 i h5 h.2).imp (fun h6 => ⟨h5, h6⟩) fun h6 => ⟨h5, h6⟩

theorem sum_step' {w : Fin T → ℝ} (hw : ∀ i, 0 ≤ w i) (j : Fin T) {P P' : Fin T → Prop} {q : Prop} (h1 : ∀ i, i.val < j.val → P' i → P i) (h2 : P' j → q) :
    ∑ i, w i * ind (i.val < j.val+1 ∧ P' i) ≤ ∑ i, w i * ind (i.val < j.val ∧ P i) + w j * ind q := by
  have h := sum_step hw j (P:=P) (N:=fun _ => False) (fun i h3 h4 => .inl (h1 i h3 h4)) h2
  rwa [sum_eq_zero (f:=fun i => w i * ind (i.val < j.val ∧ False)) fun i _ => by dsimp only; rw [ind_neg fun h => h.2, mul_zero], zero_add] at h

theorem trk_old {g z : Fin T → Fin (m+1)} {i j : Fin T} (h : i.val < j.val) (a b : Fin (m+1)) : R.trk (update g j a) (update z j b) i = R.trk g z i := by
  have h1 : i ≠ j := fun h2 => absurd (congrArg Fin.val h2) h.ne
  rw [Rules.trk, update_of_ne h1, update_of_ne h1]; rfl

theorem trk_new (hR : R.Ok c₁ K r) {g z g' : Fin T → Fin (m+1)} (j : Fin T) (x : Fin (m+1) × Fin (m+1)) :
    R.trk (update g j (labz (R.acc j g') x)) (update z j x.1) j = trkz (R.co j) x := by
  rw [Rules.trk, update_self, update_self, trkz]
  by_cases h : R.co j
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]; exact if_neg fun h1 => h (hR.acc_co _ _ _ h1)

variable {V₀ : Finset (Fin 4 × ℤ)} {w : Q → Fin T → ℝ} {S : 𝒴 → Finset (Fin (m+1))} {wr : Fin T → ℝ} {s : CSt m T (Tt Q 𝒴 Be Ts)}

/-- The invariant survives a step. -/
theorem CInv.step (hR : R.Ok c₁ K r) (hw : ∀ k j, 0 ≤ w k j) (hwr : ∀ j, 0 ≤ wr j) (j : Fin T) (h : CInv R V₀ K n₀ w S wr j.val s) {x : Fin (m+1) × Fin (m+1)}
    (hx : x.2 ∈ R.opt j s.g) : CInv R V₀ K n₀ w S wr (j.val+1) (R.nxt w S wr s j x) := by
  have hne {i : Fin T} (h1 : i.val < j.val) : i ≠ j := fun h2 => absurd (congrArg Fin.val h2) h1.ne
  have hold {i : Fin T} (h1 : i.val < j.val) (a) : update s.g j a i = s.g i := update_of_ne (hne h1) _ _
  have hnew {i : Fin T} (h1 : i.val ≤ j.val) (a) : R.new i (update s.g j a) = R.new i s.g :=
    hR.loc i _ _ fun i' h2 => hold (h2.trans_le h1) a
  refine ⟨?_, h.sub.trans subset_union_left, fun i hi n hn => ?_, ?_, ?_, fun k y => ?_, fun k tag be t => ?_⟩
  · show R.inv (j.val+1) (update s.g j (labz (R.acc j s.g) x))
    by_cases h1 : R.acc j s.g x.1
    · rw [labz, if_pos h1]; exact hR.acc_inv j _ _ h.inv h1
    · rw [labz, if_neg h1]; exact hR.opt_inv j _ _ h.inv hx
  · have h1 : n ∈ R.new i s.g := by
      have h2 := hn
      simp only [Rules.nxt] at h2
      rwa [hnew (Nat.lt_succ_iff.1 hi)] at h2
    show (n.1, nval n (update s.g j _ i)) ∈ _ ∪ _
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h2 | h2
    · rw [hold h2]; exact mem_union_left _ (h.obj i h2 n h1)
    · have h3 : i = j := Fin.ext h2
      subst h3
      rw [update_self]; exact mem_union_right _ (mem_image_of_mem _ h1)
  · show (s.V ∪ _).card ≤ _
    have h1 := (card_union_le s.V ((R.new j s.g).image fun n => (n.1, nval n (labz (R.acc j s.g) x)))).trans
      (Nat.add_le_add h.card (card_image_le.trans (hR.new_card j _ h.inv)))
    rw [mul_add, mul_one]; omega
  · refine (sum_step' hwr j (P:=fun i => R.co i ∧ s.g i ≠ s.z i) (q:=R.co j ∧ labz (R.acc j s.g) x ≠ x.1) (fun i h1 h2 => ?_) fun h2 => ?_).trans (add_le_add_right h.rej _)
    · simp only [Rules.nxt] at h2
      rwa [update_of_ne (hne h1), update_of_ne (hne h1)] at h2
    · simp only [Rules.nxt] at h2
      rwa [update_self, update_self] at h2
  · refine (sum_step' (hw k) j (P:=fun i => R.trk s.g s.z i ∈ S y) (q:=trkz (R.co j) x ∈ S y) (fun i h1 h2 => ?_) fun h2 => ?_).trans (add_le_add_right (h.occ k y) _)
    · simp only [Rules.nxt] at h2
      rwa [trk_old h1] at h2
    · simp only [Rules.nxt] at h2
      rwa [trk_new hR] at h2
  · refine (sum_step (hw k) j (P:=R.hit V₀ s.g s.z j.val tag be t)
      (N:=fun i => ∃ n ∈ R.new j s.g, n.1 = tag ∧ nval n (labz (R.acc j s.g) x) + be * ((R.trk s.g s.z i).val:ℤ) = t)
      (q:=(∃ o ∈ s.V, o.1 = tag ∧ o.2 + be * ((trkz (R.co j) x).val:ℤ) = t) ∨
        ∃ n ∈ R.new j s.g, n.1 = tag ∧ ¬ (labz (R.acc j s.g) x = trkz (R.co j) x ∧ n.2.1 + be = 0) ∧
          nval n (labz (R.acc j s.g) x) + be * ((trkz (R.co j) x).val:ℤ) = t)
      (fun i h1 h2 => ?_) fun h2 => ?_).trans (add_le_add_right (h.tst k tag be t) _)
    · simp only [Rules.nxt, Rules.hit] at h2
      rw [trk_old h1, hold h1] at h2
      rcases h2 with h2 | ⟨j', h3, n, h4, h5, h6, h7⟩
      · exact .inl (.inl h2)
      · rw [hnew (Nat.lt_succ_iff.1 h3)] at h4
        rcases (Nat.lt_succ_iff.1 h3).lt_or_eq with h8 | h8
        · rw [hold h8] at h7
          exact .inl (.inr ⟨j', h8, n, h4, h5, h6, h7⟩)
        · have h9 : j' = j := Fin.ext h8
          subst h9
          rw [update_self] at h7
          exact .inr ⟨n, h4, h5, h7⟩
    · simp only [Rules.nxt, Rules.hit] at h2
      rw [trk_new hR, update_self] at h2
      rcases h2 with ⟨o, h3, h4⟩ | ⟨j', h3, n, h4, h5, h6, h7⟩
      · exact .inl ⟨o, h.sub h3, h4⟩
      · rw [hnew (Nat.lt_succ_iff.1 h3)] at h4
        rcases (Nat.lt_succ_iff.1 h3).lt_or_eq with h8 | h8
        · rw [hold h8] at h7
          exact .inl ⟨_, h.obj j' h8 n h4, h5, h7⟩
        · have h9 : j' = j := Fin.ext h8
          subst h9
          rw [update_self] at h7
          exact .inr ⟨n, h4, h5, fun h10 => h6 ⟨rfl, h10⟩, h7⟩

/-! ### The open failure probability -/

/-- Mean of `H` when the first `i` positions are known. -/
def Fm (H : (Fin T → Fin (m+1)) → ℝ) (i : ℕ) (z : Fin T → Fin (m+1)) : ℝ :=
  mean (product fun _ : Fin T => unif m) fun y => H fun j => if j.val < i then z j else y j

theorem Fm_step (H : (Fin T → Fin (m+1)) → ℝ) (j : Fin T) (z : Fin T → Fin (m+1)) {O : Finset (Fin (m+1))} {hO : O.Nonempty} :
    mean (draw m O hO) (fun x => Fm H (j.val+1) (update z j x.1)) = Fm H j.val z := by
  rw [draw, Place.both_fst (unif m) (Place.unifOn O hO) fun a => Fm H (j.val+1) (update z j a)]
  unfold Fm
  rw [exchange]
  refine Eq.trans ?_ (resample (fun _ : Fin T => unif m) j _)
  congr 1
  funext y
  congr 1
  funext a
  congr 1
  funext i
  by_cases h : i = j
  · subst h
    rw [if_pos (Nat.lt_succ_self _), if_neg (lt_irrefl _), update_self, update_self]
  · have h1 : i.val < j.val + 1 ↔ i.val < j.val := ⟨fun h2 => lt_of_le_of_ne (Nat.lt_succ_iff.1 h2) fun h3 => h (Fin.ext h3), fun h2 => h2.trans (Nat.lt_succ_self _)⟩
    rw [update_of_ne h, update_of_ne h]
    exact if_congr h1 rfl rfl

theorem Fm_nonneg {H : (Fin T → Fin (m+1)) → ℝ} (hH : ∀ z, 0 ≤ H z) (i : ℕ) (z : Fin T → Fin (m+1)) : 0 ≤ Fm H i z :=
  sum_nonneg fun y _ => mul_nonneg ((product fun _ : Fin T => unif m).pos y) (hH _)

theorem Fm_zero (H : (Fin T → Fin (m+1)) → ℝ) (z : Fin T → Fin (m+1)) : Fm H 0 z = mean (product fun _ : Fin T => unif m) H := by
  unfold Fm; simp only [Nat.not_lt_zero, if_false]

theorem Fm_last (H : (Fin T → Fin (m+1)) → ℝ) (z : Fin T → Fin (m+1)) : Fm H T z = H z := by
  unfold Fm; simp only [Fin.is_lt, if_true]; exact constant _ _

/-! ### Bounds for one step -/

variable {W M : Q → ℝ} {Wr L : ℝ} [Fintype Q] [Fintype 𝒴]

/-- Bound for the weight at one position. -/
def Ob (c₁ : ℝ) (W M : Q → ℝ) (L : ℝ) (k : Q) : ℝ := W k * L + 2 * (M k * (1 / c₁))

/-- Largest charge of one step. -/
def coreMax (c₁ : ℝ) (K : ℕ) (W M : Q → ℝ) (Wr L : ℝ) : Tt Q 𝒴 Be Ts → ℝ
  | .inl _ => Wr
  | .inr (.inl q) => W q.1
  | .inr (.inr q) => W q.1 + K * Ob c₁ W M L q.1

/-- Mean charge of step `j`; `cw j`: number of options of the site `j`. -/
def coreMean (co : Fin T → Prop) (c₁ : ℝ) (cw : Fin T → ℝ) (K n₀ : ℕ) (r : Fin T → ℝ) (w : Q → Fin T → ℝ) (S : 𝒴 → Finset (Fin (m+1))) (wr : Fin T → ℝ) (M : Q → ℝ) (j : Fin T) : Tt Q 𝒴 Be Ts → ℝ
  | .inl _ => wr j * (r j / ((m+1 : ℕ) : ℝ))
  | .inr (.inl q) => w q.1 j * ((S q.2).card / (if co j then ((m+1 : ℕ) : ℝ) else cw j))
  | .inr (.inr q) => M q.1 * (K * (2/c₁)) + w q.1 j * (((n₀ + K*T : ℕ) : ℝ) * (2/c₁))

omit [Fintype Q] [Fintype 𝒴] in
theorem dch_nonneg (hw : ∀ k j, 0 ≤ w k j) (hwr : ∀ j, 0 ≤ wr j) (j : Fin T) (x : Fin (m+1) × Fin (m+1)) (q : Tt Q 𝒴 Be Ts) : 0 ≤ R.dch w S wr s j x q := by
  rcases q with _ | q | q
  · exact mul_nonneg (hwr j) (ind_nonneg _)
  · exact mul_nonneg (hw _ j) (ind_nonneg _)
  · exact inc_nonneg (hw _) _ _

omit [Fintype Q] [Fintype 𝒴] in
theorem dch_le (hw : ∀ k j, 0 ≤ w k j) (hwr : ∀ j, 0 ≤ wr j) (hW : ∀ k j, w k j ≤ W k) (hWr : ∀ j, wr j ≤ Wr) (hBe : (0:ℤ) ∉ Be) (hO0 : ∀ k, 0 ≤ Ob c₁ W M L k)
    (j : Fin T) (hO : ∀ k a, ∑ i, w k i * ind (i.val < j.val ∧ R.trk s.g s.z i = a) ≤ Ob c₁ W M L k) (hN : (R.new j s.g).card ≤ K)
    (x : Fin (m+1) × Fin (m+1)) (q : Tt Q 𝒴 Be Ts) : R.dch w S wr s j x q ≤ coreMax c₁ K W M Wr L q := by
  rcases q with _ | q | ⟨k, tag, be, t⟩
  · exact (mul_le_of_le_one_right (hwr j) (ind_le_one _)).trans (hWr j)
  · exact (mul_le_of_le_one_right (hw _ j) (ind_le_one _)).trans (hW _ j)
  · exact (inc_le (hw k) (fun h => hBe (h ▸ be.2)) (hO k) (hO0 k) _ _).trans
      (add_le_add (hW k j) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (hO0 k)))

omit [Fintype Q] [Fintype 𝒴] in
theorem dch_mean (hR : R.Ok c₁ K r) (hc : 0 < c₁) (hw : ∀ k j, 0 ≤ w k j) (hwr : ∀ j, 0 ≤ wr j) (hM : ∀ k, ∑ j, w k j ≤ M k) (hr : ∀ j, 0 ≤ r j) (hBe : (0:ℤ) ∉ Be)
    (j : Fin T) {cw : Fin T → ℝ} (hcw : 0 < cw j) (hcw' : cw j ≤ (R.opt j s.g).card) (h : CInv R V₀ K n₀ w S wr j.val s) {hO : (R.opt j s.g).Nonempty} (q : Tt Q 𝒴 Be Ts) :
    mean (draw m (R.opt j s.g) hO) (fun x => R.dch w S wr s j x q) ≤ coreMean R.co c₁ cw K n₀ r w S wr M j q := by
  have hQ := hR.opt_card j _ h.inv
  rcases q with _ | q | ⟨k, tag, be, t⟩
  · show mean _ (fun x => wr j * ind (R.co j ∧ labz (R.acc j s.g) x ≠ x.1)) ≤ wr j * (r j / _)
    rw [RandomTree.Colour.mul]
    refine mul_le_mul_of_nonneg_left ?_ (hwr j)
    by_cases h1 : R.co j
    · refine (RandomTree.Colour.mono _ (g:=fun x => ind (¬ R.acc j s.g x.1)) fun x => ind_mono fun h2 h3 => h2.2 (if_pos h3)).trans ?_
      rw [draw, Place.both_fst (unif m) (Place.unifOn _ hO) fun a => ind (¬ R.acc j s.g a), unif_ind]
      exact div_le_div_of_nonneg_right (hR.rej j _ h.inv h1) (by positivity)
    · refine (RandomTree.Colour.mono _ (g:=fun _ => 0) fun x => (ind_neg fun h2 => h1 h2.1).le).trans ?_
      rw [constant]
      exact div_nonneg (hr j) (by positivity)
  · show mean _ (fun x => w q.1 j * ind (trkz (R.co j) x ∈ S q.2)) ≤ w q.1 j * _
    rw [RandomTree.Colour.mul]
    exact mul_le_mul_of_nonneg_left (mean_trk' hcw hcw' _) (hw _ j)
  · refine (inc_mean (hw k) hc hQ (hR.acc_co j s.g) (fun h1 => hBe (h1 ▸ be.2)) (hR.new_ne j _ h.inv)).trans ?_
    have h2 := hR.new_card j _ h.inv
    have h3 : (0:ℝ) ≤ 2/c₁ := by positivity
    refine add_le_add (mul_le_mul (hM k) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h2) h3) (by positivity) ((sum_nonneg fun i _ => hw k i).trans (hM k)))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ h3) (hw k j))
    rw [← Nat.cast_add]
    refine Nat.cast_le.2 ((Nat.add_le_add h.card h2).trans ?_)
    have h4 : K * (j.val+1) ≤ K * T := Nat.mul_le_mul_left K j.2
    rw [mul_add, mul_one] at h4
    omega

omit [Fintype Q] [Fintype 𝒴] in
theorem coreMean_nonneg {cw : Fin T → ℝ} (hcw : ∀ j, 0 < cw j) (hc : 0 < c₁) (hw : ∀ k j, 0 ≤ w k j) (hwr : ∀ j, 0 ≤ wr j) (hM : ∀ k, ∑ j, w k j ≤ M k) (hr : ∀ j, 0 ≤ r j) (j : Fin T) (q : Tt Q 𝒴 Be Ts) :
    0 ≤ coreMean R.co c₁ cw K n₀ r w S wr M j q := by
  rcases q with _ | q | q
  · exact mul_nonneg (hwr j) (div_nonneg (hr j) (by positivity))
  · exact mul_nonneg (hw _ j) (div_nonneg (Nat.cast_nonneg _) (by split; positivity; exact (hcw j).le))
  · exact add_nonneg (mul_nonneg ((sum_nonneg fun i _ => hw q.1 i).trans (hM q.1)) (by positivity)) (mul_nonneg (hw _ j) (by positivity))

theorem sum_dite {f : Fin T → ℝ} (hf : ∀ j, 0 ≤ f j) {i : ℕ} (hi : i ≤ T) : ∑ j ∈ range i, (if h : j < T then f ⟨j, h⟩ else 0) ≤ ∑ j, f j := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hi) fun j _ _ => ?_).trans (le_of_eq ?_)
  · split
    · exact hf _
    · exact le_rfl
  · rw [sum_range]
    exact sum_congr rfl fun j _ => dif_pos j.2

/-- **Core placement.** -/
theorem Rules.place (hR : R.Ok c₁ K r) (hc : 0 < c₁) (hcm : c₁ ≤ ((m+1 : ℕ) : ℝ)) {cw : Fin T → ℝ} (hcw : ∀ j, c₁ ≤ cw j) (hcw' : ∀ (j : Fin T) g, R.inv j.val g → cw j ≤ (R.opt j g).card) {g₀ : Fin T → Fin (m+1)} (h₀ : R.inv 0 g₀) (hV : V₀.card ≤ n₀)
    (hw : ∀ k j, 0 ≤ w k j) (hW : ∀ k j, w k j ≤ W k) (hW0 : ∀ k, 0 < W k) (hM : ∀ k, ∑ j, w k j ≤ M k)
    (hS : ∀ a, ∃ y, S y = {a}) (hBe : (0:ℤ) ∉ Be) (hwr : ∀ j, 0 ≤ wr j) (hWr : ∀ j, wr j ≤ Wr) (hWr0 : 0 < Wr) (hr : ∀ j, 0 ≤ r j)
    {H : (Fin T → Fin (m+1)) → ℝ} (hH : ∀ z, 0 ≤ H z) (hH1 : mean (product fun _ : Fin T => unif m) H < 1/2)
    (hL : L = log (2 * Fintype.card (Tt Q 𝒴 Be Ts))) :
    ∃ g z : Fin T → Fin (m+1), R.inv T g ∧ H z < 1 ∧
      ∑ j, wr j * ind (R.co j ∧ g j ≠ z j) ≤ Wr * L + 2 * ∑ j, wr j * (r j / ((m+1 : ℕ) : ℝ)) ∧
      (∀ k y, ∑ j, w k j * ind (R.trk g z j ∈ S y) ≤ W k * L + 2 * ∑ j, w k j * ((S y).card / (if R.co j then ((m+1 : ℕ) : ℝ) else cw j))) ∧
      ∀ k tag, ∀ be ∈ Be, ∀ t ∈ Ts, ∑ j, w k j * ind (R.hit V₀ g z T tag be t j) ≤
        (W k + K * Ob c₁ W M L k) * L + 8 * (M k * (((n₀ + K*T : ℕ) : ℝ) / c₁)) := by
  have hM0 (k) : 0 ≤ M k := (sum_nonneg fun i _ => hw k i).trans (hM k)
  have hL0 : 0 ≤ L := by
    rw [hL]
    refine log_nonneg ?_
    have h1 : 0 < Fintype.card (Tt Q 𝒴 Be Ts) := Fintype.card_pos_iff.2 ⟨.inl ()⟩
    have h2 : (1:ℝ) ≤ Fintype.card (Tt Q 𝒴 Be Ts) := by exact_mod_cast h1
    linarith only [h2]
  have hO0 (k) : 0 ≤ Ob c₁ W M L k := add_nonneg (mul_nonneg (hW0 k).le hL0) (mul_nonneg two_pos.le (mul_nonneg (hM0 k) (by positivity)))
  have hg0 := fun j (q : Tt Q 𝒴 Be Ts) => coreMean_nonneg (R:=R) (K:=K) (n₀:=n₀) (S:=S) (fun j => hc.trans_le (hcw j)) hc hw hwr hM hr j q
  have hocc (k y) : ∑ j, coreMean R.co c₁ cw K n₀ r w S wr M j (.inr (.inl (k, y)) : Tt Q 𝒴 Be Ts) ≤ M k * ((S y).card / c₁) := by
    refine le_trans (b:=∑ j, w k j * ((S y).card / c₁)) (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hc ?_) (hw k j)) ?_
    · split
      · exact hcm
      · exact hcw _
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hM k) (by positivity)
  obtain ⟨s, hs, hF, hC⟩ := steer_with (X:=Tt Q 𝒴 Be Ts) (β:=coreMax c₁ K W M Wr L) (by
      rintro (_ | q | q)
      · exact hWr0
      · exact hW0 _
      · exact add_pos_of_pos_of_nonneg (hW0 _) (mul_nonneg (Nat.cast_nonneg _) (hO0 _)))
    (fun i q => if h : i < T then coreMean R.co c₁ cw K n₀ r w S wr M ⟨i, h⟩ q else 0) (fun s : CSt m T (Tt Q 𝒴 Be Ts) => s.ch) (fun i s => Fm H i s.z)
    (CInv R V₀ K n₀ w S wr) (s₀:=⟨g₀, g₀, V₀, fun _ => 0⟩) (T:=T)
    ⟨h₀, Subset.rfl, fun j hj => absurd hj (Nat.not_lt_zero _), by simpa using hV,
      (sum_eq_zero fun j _ => by rw [ind_neg fun h => absurd h.1 (Nat.not_lt_zero _), mul_zero]).le,
      fun k y => (sum_eq_zero fun j _ => by rw [ind_neg fun h => absurd h.1 (Nat.not_lt_zero _), mul_zero]).le,
      fun k tag be t => (sum_eq_zero fun j _ => by rw [ind_neg fun h => absurd h.1 (Nat.not_lt_zero _), mul_zero]).le⟩
    (fun _ => rfl) (by show Fm H 0 _ < 1/2; rw [Fm_zero]; exact hH1) (fun i _ s _ => Fm_nonneg hH i _) (by
      intro i hi s hs hch
      obtain ⟨j, rfl⟩ : ∃ j : Fin T, j.val = i := ⟨⟨i, hi⟩, rfl⟩
      have hO : (R.opt j s.g).Nonempty := card_pos.1 (by exact_mod_cast hc.trans_le (hR.opt_card j _ hs.inv))
      have hO1 (k a) : ∑ i, w k i * ind (i.val < j.val ∧ R.trk s.g s.z i = a) ≤ Ob c₁ W M L k := by
        obtain ⟨y, hy⟩ := hS a
        have h1 := hs.occ k y
        rw [hy] at h1
        simp only [mem_singleton] at h1
        refine h1.trans ((hch _).trans ?_)
        rw [← hL]
        refine add_le_add_left (mul_le_mul_of_nonneg_left ((sum_dite (fun j => hg0 j _) hi.le).trans ((hocc k y).trans (le_of_eq ?_))) two_pos.le) _
        rw [hy, card_singleton, Nat.cast_one]
      refine ⟨_, inferInstance, draw m (R.opt j s.g) hO, R.nxt w S wr s j, fun x hx => ⟨hs.step hR hw hwr j ?_, fun q => ⟨?_, ?_⟩⟩, fun q => ?_, ?_⟩
      · exact Place.unifOn_mem (h:=hO) (right_ne_zero_of_mul hx)
      · exact le_add_of_nonneg_right (dch_nonneg hw hwr j x q)
      · exact add_le_add_left (dch_le hw hwr hW hWr hBe hO0 j hO1 (hR.new_card j _ hs.inv) x q) _
      · dsimp only
        rw [dif_pos hi]
        refine le_trans (le_of_eq ?_) (dch_mean hR hc hw hwr hM hr hBe j (hc.trans_le (hcw j)) (hcw' j _ hs.inv) hs (hO:=hO) q)
        congr 1
        funext x
        exact add_sub_cancel_left _ _
      · exact (Fm_step H j s.z).le)
  have hC' (q : Tt Q 𝒴 Be Ts) : s.ch q ≤ coreMax c₁ K W M Wr L q * L + 2 * ∑ j, coreMean R.co c₁ cw K n₀ r w S wr M j q := by
    refine (hC q).trans (add_le_add (by rw [hL]) (mul_le_mul_of_nonneg_left (sum_dite (fun j => hg0 j q) le_rfl) two_pos.le))
  refine ⟨s.g, s.z, hs.inv, by rw [← Fm_last H s.z]; exact hF, ?_, fun k y => ?_, fun k tag be hbe t ht => ?_⟩
  · have h1 := hs.rej.trans (hC' _)
    simp only [Fin.is_lt, true_and] at h1
    exact h1
  · have h1 := (hs.occ k y).trans (hC' _)
    simp only [Fin.is_lt, true_and] at h1
    exact h1
  · have h1 := (hs.tst k tag ⟨be, hbe⟩ ⟨t, ht⟩).trans (hC' _)
    simp only [Fin.is_lt, true_and] at h1
    refine h1.trans (add_le_add_left ?_ _)
    have h2 : ∑ j, coreMean R.co c₁ cw K n₀ r w S wr M j (.inr (.inr (k, tag, ⟨be, hbe⟩, ⟨t, ht⟩)) : Tt Q 𝒴 Be Ts) ≤ T * (M k * (K * (2/c₁))) + M k * (((n₀ + K*T : ℕ) : ℝ) * (2/c₁)) := by
      show ∑ j, (M k * (K * (2/c₁)) + w k j * (((n₀ + K*T : ℕ) : ℝ) * (2/c₁))) ≤ _
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul]
      exact add_le_add_left (mul_le_mul_of_nonneg_right (hM k) (by positivity)) _
    have h3 : (T:ℝ) * (M k * (K * (2/c₁))) ≤ M k * (((n₀ + K*T : ℕ) : ℝ) * (2/c₁)) := by
      have h4 : (K:ℝ) * T ≤ ((n₀ + K*T : ℕ) : ℝ) := by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) n₀]
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (show 0 ≤ 2/c₁ by positivity)) (hM0 k)
      linarith only [h5]
    refine (mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _)) two_pos.le).trans (le_of_eq ?_)
    ring

end LargeTrees.Rows
