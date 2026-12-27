import LargeTrees.ManyLeaves.RefillGadget

/-!
# Class 2, large sites: the row system

A row is its low position `x`; its kind (refill, pair, surplus) is read off from `x`. `Cell`: the positions of a row.
**`cell_inj`**: rows away from the edges have disjoint cells.
-/

open Finset

namespace LargeTrees.ManyLeaves

/-- Offsets of the columns `col`: low columns are `x + oo`, high ones `P - x - oo`. -/
def oo (t s₁ s₂ ψ : ℤ) : Fin 14 → ℤ :=
  ![0, 0, -s₂, s₁, t - s₂, s₁ + t, -s₂ - t, s₁ - t, t, t + ψ, s₁, s₁ + ψ, s₁ + t, s₁ + t + ψ]

/-- Low columns. -/
def lo : Fin 14 → Bool := ![true, false, true, false, true, false, true, false, true, false, true, false, true, false]

/-- Residues of the offsets, in units of the shift. -/
def jj : Fin 14 → ℤ := ![0, 0, -2, 2, -1, 3, -3, 1, 1, -3, 2, -2, 3, -1]

theorem col_eq (P t s₁ s₂ ψ x : ℤ) (i : Fin 14) :
    col P t s₁ s₂ ψ x i = if lo i then x + oo t s₁ s₂ ψ i else P - x - oo t s₁ s₂ ψ i := by
  fin_cases i <;> simp [col, lo, oo] <;> ring

theorem jj_inj : ∀ i i', lo i = lo i' → jj i = jj i' → i = i' := by decide

theorem jj_le : ∀ i, |jj i| ≤ 3 := by decide

theorem jj_surj : ∀ b : Bool, ∀ j : ℤ, |j| ≤ 3 → ∃ i, lo i = b ∧ jj i = j := by
  intro b j hj
  rw [abs_le] at hj
  obtain ⟨h1, h2⟩ := hj
  cases b <;> interval_cases j <;> decide

theorem oo_res {q : ℕ} {t s₁ s₂ ψ : ℤ} {τ : ZMod q} (h1 : (t : ZMod q) = τ) (h2 : (s₁ : ZMod q) = 2 * τ)
    (h3 : (s₂ : ZMod q) = 2 * τ) (h4 : (ψ : ZMod q) = -4 * τ) (i : Fin 14) : ((oo t s₁ s₂ ψ i : ℤ) : ZMod q) = jj i * τ := by
  fin_cases i <;> simp [oo, jj, h1, h2, h3, h4] <;> ring

theorem oo_dvd {m t s₁ s₂ ψ : ℤ} (h1 : m ∣ t) (h2 : m ∣ s₁) (h3 : m ∣ s₂) (h4 : m ∣ ψ) (i : Fin 14) : m ∣ oo t s₁ s₂ ψ i := by
  obtain ⟨a, rfl⟩ := h1; obtain ⟨b, rfl⟩ := h2; obtain ⟨c, rfl⟩ := h3; obtain ⟨d, rfl⟩ := h4
  fin_cases i <;> simp only [oo, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  exacts [⟨0, by ring⟩, ⟨0, by ring⟩, ⟨-c, by ring⟩, ⟨b, by ring⟩, ⟨a - c, by ring⟩, ⟨b + a, by ring⟩, ⟨-c - a, by ring⟩,
    ⟨b - a, by ring⟩, ⟨a, by ring⟩, ⟨a + d, by ring⟩, ⟨b, by ring⟩, ⟨b + d, by ring⟩, ⟨b + a, by ring⟩, ⟨b + a + d, by ring⟩]

theorem oo_le {t s₁ s₂ ψ : ℤ} (h1 : 0 < t) (h2 : 0 < s₁) (h3 : 0 < s₂) (h4 : 0 < ψ) (i : Fin 14) :
    |oo t s₁ s₂ ψ i| ≤ t + s₁ + s₂ + ψ := by
  rw [abs_le]
  fin_cases i <;> simp only [oo, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> constructor <;> linarith

/-- Data of the row system. `Su x`: the row `x` of a section fiber is a surplus row (only its top cells are free); `Op x`: both ends
are free; `k x`: batch serving `x`;
`Far x`: `x` is away from the edges. -/
structure RowData (L₁ q : ℕ) where
  P : ℤ
  G : ℤ
  D1 : Finset (ZMod L₁)
  Z1 : Finset (ZMod L₁)
  D2 : Finset (ZMod q)
  τ : ZMod q → ZMod q
  Su : ℤ → Prop
  Op : ℤ → Prop
  k : ℤ → ℕ
  Far : ℤ → Prop
  t : ZMod q → ℕ → ℤ
  s₁ : ZMod q → ℕ → ℤ
  s₂ : ZMod q → ℕ → ℤ
  ψ : ZMod q → ℕ → ℤ
  σ : ℕ → ℤ
  s : ℕ → ℤ
  p : ℕ → ℤ

namespace RowData

variable {L₁ q : ℕ}

/-- Columns filled by the refill rows. -/
def RefC (D : RowData L₁ q) (c : ZMod q) : Prop := ∃ ρ ∈ D.D2, ∃ j : ℤ, |j| ≤ 3 ∧ c = ρ + j * D.τ ρ

/-- Column `i` of the refill row `x`. -/
def cl (D : RowData L₁ q) (x : ℤ) : Fin 14 → ℤ :=
  col D.P (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) x

/-- Top cell `i` of the surplus row `x`. -/
def tp (D : RowData L₁ q) (x : ℤ) (i : ℕ) : ℤ := D.P - D.s (D.k x) - x - i * D.p (D.k x)

/-- Kinds. -/
def Ref (D : RowData L₁ q) (x : ℤ) : Prop := (x : ZMod L₁) ∈ D.D1 ∧ (x : ZMod q) ∈ D.D2
def Pr (D : RowData L₁ q) (x : ℤ) : Prop :=
  ((x : ZMod L₁) ∈ D.D1 ∧ ¬ D.RefC x) ∨ ((x : ZMod L₁) ∈ D.Z1 ∧ ¬ D.Su x ∧ ((x : ZMod q) = 0 ∨ D.Op x))
def Sur (D : RowData L₁ q) (x : ℤ) : Prop := (x : ZMod L₁) ∈ D.Z1 ∧ (x : ZMod q) = 0 ∧ D.Su x

/-- `y` is a cell of the row `x`. -/
def Cell (D : RowData L₁ q) (x y : ℤ) : Prop :=
  (D.Ref x ∧ ∃ i, y = D.cl x i) ∨ (D.Pr x ∧ (y = x ∨ y = D.P - D.σ (D.k x) - x)) ∨ (D.Sur x ∧ (y = x ∨ ∃ i < q, y = D.tp x i))

structure Ok (D : RowData L₁ q) : Prop where
  hL : 0 < L₁
  hq : 0 < q
  dP : (4 * L₁ : ℤ) ∣ D.P
  dPq : (q : ℤ) ∣ D.P
  disj : Disjoint D.D1 D.Z1
  D1n : ∀ x ∈ D.D1, -x ∈ D.D1
  Z1n : ∀ x ∈ D.Z1, -x ∈ D.Z1
  D2n : ∀ x ∈ D.D2, -x ∈ D.D2
  τn : ∀ ρ, D.τ (-ρ) = D.τ ρ
  τ1 : ∀ ρ ∈ D.D2, ∀ j : ℤ, |j| ≤ 3 → j ≠ 0 → ρ + j * D.τ ρ ∉ D.D2
  τ2 : ∀ ρ ∈ D.D2, ∀ ρ' ∈ D.D2, ∀ j j' : ℤ, |j| ≤ 3 → |j'| ≤ 3 → ρ + j * D.τ ρ = ρ' + j' * D.τ ρ' → ρ = ρ' ∧ j = j'
  d7 : ∀ ρ ∈ D.D2, ∀ k, (4 * L₁ : ℤ) ∣ D.t ρ k ∧ (4 * L₁ : ℤ) ∣ D.s₁ ρ k ∧ (4 * L₁ : ℤ) ∣ D.s₂ ρ k ∧ (4 * L₁ : ℤ) ∣ D.ψ ρ k
  r7 : ∀ ρ ∈ D.D2, ∀ k, (D.t ρ k : ZMod q) = D.τ ρ ∧ (D.s₁ ρ k : ZMod q) = 2 * D.τ ρ ∧ (D.s₂ ρ k : ZMod q) = 2 * D.τ ρ ∧
    (D.ψ ρ k : ZMod q) = -4 * D.τ ρ
  p7 : ∀ ρ ∈ D.D2, ∀ k, 0 < D.t ρ k ∧ 0 < D.s₁ ρ k ∧ 0 < D.s₂ ρ k ∧ 0 < D.ψ ρ k ∧
    4 * (D.t ρ k + D.s₁ ρ k + D.s₂ ρ k + D.ψ ρ k) ≤ D.G
  d3 : ∀ k, (4 * L₁ : ℤ) ∣ D.σ k ∧ (4 * L₁ : ℤ) ∣ D.s k ∧ (4 * L₁ : ℤ) ∣ D.p k
  r3 : ∀ k, (D.σ k : ZMod q) = 0 ∧ (D.s k : ZMod q) = 1 ∧ (D.p k : ZMod q) = 1
  p3 : ∀ k, 0 < D.σ k ∧ 0 < D.s k ∧ 0 < D.p k ∧ 4 * (D.σ k + D.s k + q * D.p k) ≤ D.G
  far : ∀ x, D.Far x → D.G < x ∧ 2 * x + 2 * D.G < D.P
  kc : ∀ x x', D.Far x → |x' - x| ≤ D.G → D.k x' = D.k x
  os : ∀ x, D.Op x → ¬ D.Su x
  Oc : ∀ x x', D.Far x → |x' - x| ≤ D.G → 4 ∣ x' - x → (D.Op x' ↔ D.Op x)
  Sc : ∀ x x', D.Far x → |x' - x| ≤ D.G → 4 ∣ x' - x → (D.Su x' ↔ D.Su x)

variable {D : RowData L₁ q}

theorem Ok.cl_eq (x : ℤ) (i : Fin 14) : D.cl x i = if lo i then x + oo (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) i
    else D.P - x - oo (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) i := col_eq _ _ _ _ _ _ _

theorem Ok.top_le (h : D.Ok) (k : ℕ) {i : ℕ} (hi : i < q) : 0 < D.s k + i * D.p k ∧ 4 * (D.s k + i * D.p k) ≤ D.G := by
  obtain ⟨h1, h2, h3, h4⟩ := h.p3 k
  have h5 : (i : ℤ) * D.p k ≤ q * D.p k := mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) h3.le
  have h6 : (0 : ℤ) ≤ i * D.p k := by positivity
  constructor <;> linarith

/-- Every cell is near `x` (low) or near `P - x` (high), and determines `x` modulo `4 L₁`. -/
theorem Ok.cell_form (h : D.Ok) {x y : ℤ} (hx : D.Far x) (hy : D.Cell x y) : ∃ o : ℤ, 4 * |o| ≤ D.G ∧ (4 * L₁ : ℤ) ∣ o ∧
    ((y = x + o ∧ 2 * y < D.P) ∨ (y = D.P - x - o ∧ D.P < 2 * y)) := by
  obtain ⟨f1, f2⟩ := h.far x hx
  have key : ∀ o : ℤ, 4 * |o| ≤ D.G → 2 * (x + o) < D.P ∧ D.P < 2 * (D.P - x - o) := fun o ho => by
    have h1 := le_abs_self o; have h2 := neg_abs_le o; constructor <;> linarith [abs_nonneg o]
  have G0 : 0 ≤ D.G := by obtain ⟨a, b, c, d⟩ := h.p3 0; have : (0:ℤ) ≤ q * D.p 0 := by positivity
                          linarith
  rcases hy with ⟨hr, i, rfl⟩ | ⟨-, rfl | rfl⟩ | ⟨-, rfl | ⟨i, hi, rfl⟩⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := h.p7 _ hr.2 (D.k x)
    obtain ⟨b1, b2, b3, b4⟩ := h.d7 _ hr.2 (D.k x)
    have h1 : 4 * |oo (D.t x (D.k x)) (D.s₁ x (D.k x)) (D.s₂ x (D.k x)) (D.ψ x (D.k x)) i| ≤ D.G := by
      have := oo_le a1 a2 a3 a4 i; linarith
    refine ⟨_, h1, oo_dvd b1 b2 b3 b4 i, ?_⟩
    rw [Ok.cl_eq]
    split_ifs
    · exact Or.inl ⟨rfl, (key _ h1).1⟩
    · exact Or.inr ⟨rfl, (key _ h1).2⟩
  · exact ⟨0, by simpa using G0, dvd_zero _, Or.inl ⟨by ring, by linarith⟩⟩
  · obtain ⟨a1, a2, a3, a4⟩ := h.p3 (D.k x)
    have h1 : 4 * |D.σ (D.k x)| ≤ D.G := by rw [abs_of_pos a1]; have : (0:ℤ) ≤ q * D.p (D.k x) := by positivity
                                            linarith
    exact ⟨_, h1, (h.d3 _).1, Or.inr ⟨by ring, by have := (key _ h1).2; linarith⟩⟩
  · exact ⟨0, by simpa using G0, dvd_zero _, Or.inl ⟨by ring, by linarith⟩⟩
  · obtain ⟨a1, a2⟩ := h.top_le (D.k x) hi
    have h1 : 4 * |D.s (D.k x) + i * D.p (D.k x)| ≤ D.G := by rwa [abs_of_pos a1]
    exact ⟨_, h1, dvd_add (h.d3 _).2.1 ((h.d3 _).2.2.mul_left _), Or.inr ⟨by unfold tp; ring, by have := (key _ h1).2; unfold tp; linarith⟩⟩

theorem Ok.P0 (h : D.Ok) : (D.P : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h.dPq

/-- Residue of a refill cell modulo `q`, up to sign for the high ones. -/
theorem Ok.cl_res (h : D.Ok) {x : ℤ} (hx : D.Ref x) (i : Fin 14) :
    (if lo i then ((D.cl x i : ℤ) : ZMod q) else -((D.cl x i : ℤ) : ZMod q)) = x + jj i * D.τ x := by
  obtain ⟨a1, a2, a3, a4⟩ := h.r7 _ hx.2 (D.k x)
  rw [Ok.cl_eq]
  split_ifs <;> push_cast <;> rw [oo_res a1 a2 a3 a4]
  rw [h.P0]; ring

theorem Ok.tp_res (h : D.Ok) (x : ℤ) (i : ℕ) : -((D.tp x i : ℤ) : ZMod q) = x + 1 + i := by
  obtain ⟨-, a2, a3⟩ := h.r3 (D.k x)
  unfold tp; push_cast; rw [a2, a3, h.P0]; ring

/-- **Different rows have disjoint cells.** -/
theorem Ok.cell_inj (h : D.Ok) {x x' y : ℤ} (hx : D.Far x) (hx' : D.Far x') (hy : D.Cell x y) (hy' : D.Cell x' y) : x = x' := by
  obtain ⟨o, o1, o2, o3⟩ := h.cell_form hx hy
  obtain ⟨o', o1', o2', o3'⟩ := h.cell_form hx' hy'
  obtain ⟨d1, d2, d3⟩ : |x' - x| ≤ D.G ∧ (4 * L₁ : ℤ) ∣ x' - x ∧ ((2 * y < D.P ∧ ¬ D.P < 2 * y) ∨ (D.P < 2 * y ∧ ¬ 2 * y < D.P)) := by
    have b1 := abs_le.1 (show |o| ≤ D.G / 4 by omega)
    have b2 := abs_le.1 (show |o'| ≤ D.G / 4 by omega)
    rcases o3 with ⟨e, l⟩ | ⟨e, l⟩ <;> rcases o3' with ⟨e', l'⟩ | ⟨e', l'⟩
    · exact ⟨by rw [abs_le]; omega, by rw [show x' - x = o - o' by linarith]; exact dvd_sub o2 o2', Or.inl ⟨l, by linarith⟩⟩
    · linarith
    · linarith
    · exact ⟨by rw [abs_le]; omega, by rw [show x' - x = o - o' by linarith]; exact dvd_sub o2 o2', Or.inr ⟨l, by linarith⟩⟩
  have hk : D.k x' = D.k x := h.kc x x' hx d1
  have hS : D.Su x' ↔ D.Su x := h.Sc x x' hx d1 ((Dvd.intro _ rfl).trans d2)
  have hL : (x' : ZMod L₁) = x := by
    rw [← sub_eq_zero, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Dvd.intro_left _ rfl).trans d2)
  have hDZ : ∀ {z : ZMod L₁}, z ∈ D.D1 → z ∈ D.Z1 → False := fun a b => disjoint_left.1 h.disj a b
  have side : ∀ {x i}, D.Far x → D.Ref x → y = D.cl x i → (lo i = true ↔ 2 * y < D.P) := fun {x i} hx hr e => by
    obtain ⟨f1, f2⟩ := h.far x hx
    obtain ⟨a1, a2, a3, a4, a5⟩ := h.p7 _ hr.2 (D.k x)
    have b := abs_le.1 (oo_le a1 a2 a3 a4 i)
    rw [Ok.cl_eq] at e
    split_ifs at e with hl
    · simp only [hl, true_iff]; linarith [b.2]
    · simp only [hl]; constructor
      · intro h'; exact absurd h' (by simp)
      · intro h'; linarith [b.2]
  -- a refill cell in a pair row
  have rp : ∀ {x x' i}, D.Far x → D.Far x' → D.Ref x → y = D.cl x i → ¬ D.RefC x' →
      (y = x' ∨ y = D.P - D.σ (D.k x') - x') → False := fun {x x' i} hx hx' hr e hn h' => by
    have h1 := h.cl_res hr i
    rw [← e] at h1
    obtain ⟨f1, f2⟩ := h.far x' hx'
    obtain ⟨a1, a2, a3, a4⟩ := h.p3 (D.k x')
    have a5 : (0:ℤ) ≤ q * D.p (D.k x') := by positivity
    have h2 := side hx hr e
    refine hn ⟨x, hr.2, jj i, jj_le i, ?_⟩
    rcases h' with h' | h'
    · rw [if_pos (h2.2 (by linarith)), h'] at h1; exact h1
    · rw [if_neg (fun h3 => by have := h2.1 h3; linarith), h'] at h1
      push_cast at h1
      rw [h.P0, (h.r3 _).1] at h1
      rw [← h1]; ring
  rcases hy with ⟨hr, i, e⟩ | ⟨hr, e⟩ | ⟨hr, e⟩ <;> rcases hy' with ⟨hr', i', e'⟩ | ⟨hr', e'⟩ | ⟨hr', e'⟩
  · have s1 := side hx hr e
    have s2 := side hx' hr' e'
    have hl : lo i = lo i' := by rw [Bool.eq_iff_iff, s1, s2]
    have h1 := h.cl_res hr i
    have h2 := h.cl_res hr' i'
    rw [← e] at h1
    rw [← e', ← hl, h1] at h2
    obtain ⟨h3, h4⟩ := h.τ2 _ hr.2 _ hr'.2 _ _ (jj_le i) (jj_le i') h2
    have hi := jj_inj i i' hl h4
    subst hi
    rw [e, Ok.cl_eq, Ok.cl_eq, hk, h3] at e'
    split_ifs at e' <;> linarith
  · rcases hr' with hr' | hr'
    · exact (rp hx hx' hr e hr'.2 e').elim
    · exact (hDZ hr.1 (hL ▸ hr'.1)).elim
  · exact (hDZ hr.1 (hL ▸ hr'.1)).elim
  · rcases hr with hr | hr
    · exact (rp hx' hx hr' e' hr.2 e).elim
    · exact (hDZ hr'.1 (hL.symm ▸ hr.1)).elim
  · rw [hk] at e'
    obtain ⟨f1, f2⟩ := h.far x hx
    obtain ⟨f1', f2'⟩ := h.far x' hx'
    obtain ⟨a1, a2, a3, a4⟩ := h.p3 (D.k x)
    have a5 : (0:ℤ) ≤ q * D.p (D.k x) := by positivity
    rcases e with e | e <;> rcases e' with e' | e' <;> linarith
  · rcases hr with hr | hr
    · exact (hDZ hr.1 (hL ▸ hr'.1)).elim
    · exact absurd (hS.1 hr'.2.2) hr.2.1
  · exact (hDZ hr'.1 (hL.symm ▸ hr.1)).elim
  · rcases hr' with hr' | hr'
    · exact (hDZ hr'.1 (hL.symm ▸ hr.1)).elim
    · exact absurd (hS.2 hr.2.2) hr'.2.1
  · obtain ⟨f1, f2⟩ := h.far x hx
    obtain ⟨f1', f2'⟩ := h.far x' hx'
    rcases e with e | ⟨i, hi, e⟩ <;> rcases e' with e' | ⟨i', hi', e'⟩
    · linarith
    · have := h.top_le (D.k x') hi'; unfold tp at e'; linarith
    · have := h.top_le (D.k x) hi; unfold tp at e; linarith
    · have h1 := h.tp_res x i
      have h2 := h.tp_res x' i'
      rw [← e] at h1
      rw [← e', h1, hr.2.1, hr'.2.1] at h2
      have h3 : (i : ZMod q) = i' := by simpa using h2
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h3
      subst h3
      unfold tp at e e'
      rw [hk] at e'
      linarith

/-- **Every position of an occupied fiber is a cell**, or lies in a section class which is not free. `b` is the low copy of `y`. -/
theorem Ok.cover (h : D.Ok) {y b : ℤ} (hb : (b = y ∧ 2 * y < D.P) ∨ (b = D.P - y ∧ D.P < 2 * y))
    (hF : ∀ x, |x - b| ≤ D.G → D.Far x) (hy : (y : ZMod L₁) ∈ D.D1 ∪ D.Z1) :
    (∃ x, |x - b| ≤ D.G ∧ D.Cell x y) ∨ ((y : ZMod L₁) ∈ D.Z1 ∧ (y : ZMod q) ≠ 0 ∧ ¬ D.Op b ∧ (2 * y < D.P ∨ ¬ D.Su b)) := by
  have G0 : 0 ≤ D.G := by obtain ⟨a, b, c, d⟩ := h.p3 0; have : (0:ℤ) ≤ q * D.p 0 := by positivity
                          linarith
  have hFb : D.Far b := hF b (by simpa using G0)
  have hP₁ : (D.P : ZMod L₁) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ((Dvd.intro_left _ rfl).trans h.dP)
  have hfib : ((b : ZMod L₁) ∈ D.D1 ↔ (y : ZMod L₁) ∈ D.D1) ∧ ((b : ZMod L₁) ∈ D.Z1 ↔ (y : ZMod L₁) ∈ D.Z1) := by
    rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨Iff.rfl, Iff.rfl⟩
    · push_cast; rw [hP₁, zero_sub]
      exact ⟨⟨fun h' => by simpa using h.D1n _ h', h.D1n _⟩, ⟨fun h' => by simpa using h.Z1n _ h', h.Z1n _⟩⟩
  -- moving by an offset
  have mv : ∀ o : ℤ, 4 * |o| ≤ D.G → (4 * L₁ : ℤ) ∣ o → |b - o - b| ≤ D.G ∧ D.k (b - o) = D.k b ∧ (D.Su (b - o) ↔ D.Su b) ∧
      ((b - o : ℤ) : ZMod L₁) = b ∧ (D.Op (b - o) ↔ D.Op b) := fun o h1 h2 => by
    have h3 : |b - o - b| ≤ D.G := by rw [show b - o - b = -o by ring, abs_neg]; linarith [abs_nonneg o]
    have h4 : (4 : ℤ) ∣ b - o - b := by rw [show b - o - b = -o by ring]; exact (dvd_neg).2 ((Dvd.intro _ rfl).trans h2)
    refine ⟨h3, h.kc b _ hFb h3, h.Sc b _ hFb h3 h4, ?_, h.Oc b _ hFb h3 h4⟩
    · push_cast; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd o L₁).2 ((Dvd.intro_left _ rfl).trans h2), sub_zero]
  have pos5 : ∀ k, (0:ℤ) ≤ q * D.p k := fun k => mul_nonneg (Int.natCast_nonneg _) (h.p3 k).2.2.1.le
  -- a pair row
  have hpair : D.Pr b → (∃ x, |x - b| ≤ D.G ∧ D.Cell x y) := fun hp => by
    rcases hb with ⟨e, -⟩ | ⟨e, -⟩
    · exact ⟨b, by simpa using G0, Or.inr (Or.inl ⟨hp, Or.inl e.symm⟩)⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h.p3 (D.k b)
      obtain ⟨m1, m2, m3, m4, m5⟩ := mv (D.σ (D.k b)) (by rw [abs_of_pos a1]; linarith [pos5 (D.k b)]) (h.d3 _).1
      refine ⟨_, m1, Or.inr (Or.inl ⟨?_, Or.inr (by rw [m2, e]; ring)⟩)⟩
      have e2 : ((b - D.σ (D.k b) : ℤ) : ZMod q) = b := by push_cast; rw [(h.r3 _).1, sub_zero]
      unfold Pr; rw [m4, e2, m3, m5]; exact hp
  rcases mem_union.1 hy with hD | hZ
  · left
    by_cases hc : D.RefC b
    · obtain ⟨ρ, hρ, j, hj, e⟩ := hc
      obtain ⟨i, i1, i2⟩ : ∃ i, lo i = decide (2 * y < D.P) ∧ jj i = j := jj_surj _ j hj
      obtain ⟨a1, a2, a3, a4, a5⟩ := h.p7 ρ hρ (D.k b)
      obtain ⟨b1, b2, b3, b4⟩ := h.d7 ρ hρ (D.k b)
      obtain ⟨c1, c2, c3, c4⟩ := h.r7 ρ hρ (D.k b)
      obtain ⟨m1, m2, m3, m4, m5⟩ := mv (oo (D.t ρ (D.k b)) (D.s₁ ρ (D.k b)) (D.s₂ ρ (D.k b)) (D.ψ ρ (D.k b)) i)
        (by have := oo_le a1 a2 a3 a4 i; linarith) (oo_dvd b1 b2 b3 b4 i)
      have e2 : ((b - oo (D.t ρ (D.k b)) (D.s₁ ρ (D.k b)) (D.s₂ ρ (D.k b)) (D.ψ ρ (D.k b)) i : ℤ) : ZMod q) = ρ := by
        rw [Int.cast_sub, oo_res c1 c2 c3 c4, e, i2]; ring
      refine ⟨_, m1, Or.inl ⟨⟨by rw [m4]; exact hfib.1.2 hD, by rw [e2]; exact hρ⟩, i, ?_⟩⟩
      rw [Ok.cl_eq, e2, m2, i1]
      rcases hb with ⟨e, l⟩ | ⟨e, l⟩
      · rw [if_pos (by simpa using l), e]; ring
      · rw [if_neg (by simp only [decide_eq_true_eq]; linarith), e]; ring
    · exact hpair (Or.inl ⟨hfib.1.2 hD, hc⟩)
  · have hbZ := hfib.2.2 hZ
    have hb0 : (b : ZMod q) = 0 ↔ (y : ZMod q) = 0 := by
      rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · rfl
      · push_cast; rw [h.P0, zero_sub, neg_eq_zero]
    by_cases hS : D.Su b
    · rcases hb with ⟨e, l⟩ | ⟨e, l⟩
      · by_cases h0 : (y : ZMod q) = 0
        · exact Or.inl ⟨b, by simpa using G0, Or.inr (Or.inr ⟨⟨hbZ, hb0.2 h0, hS⟩, Or.inl e.symm⟩)⟩
        · exact Or.inr ⟨hZ, h0, fun h' => h.os b h' hS, Or.inl l⟩
      · left
        have : NeZero q := ⟨h.hq.ne'⟩
        have hi := ZMod.val_lt ((b : ZMod q) - 1)
        obtain ⟨t1, t2⟩ := h.top_le (D.k b) hi
        obtain ⟨m1, m2, m3, m4, m5⟩ := mv (D.s (D.k b) + ((b : ZMod q) - 1).val * D.p (D.k b)) (by rwa [abs_of_pos t1])
          (dvd_add (h.d3 _).2.1 ((h.d3 _).2.2.mul_left _))
        refine ⟨_, m1, Or.inr (Or.inr ⟨⟨by rw [m4]; exact hbZ, ?_, m3.2 hS⟩, Or.inr ⟨_, hi, ?_⟩⟩)⟩
        · push_cast; rw [(h.r3 _).2.1, (h.r3 _).2.2, ZMod.natCast_zmod_val]; ring
        · unfold tp; rw [m2, e]; ring
    · by_cases h0 : (y : ZMod q) = 0
      · exact Or.inl (hpair (Or.inr ⟨hbZ, hS, Or.inl (hb0.2 h0)⟩))
      · by_cases hO : D.Op b
        · exact Or.inl (hpair (Or.inr ⟨hbZ, hS, Or.inr hO⟩))
        · exact Or.inr ⟨hZ, h0, hO, Or.inr hS⟩

end RowData

end LargeTrees.ManyLeaves
