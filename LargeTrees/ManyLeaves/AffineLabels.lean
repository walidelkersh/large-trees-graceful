import LargeTrees.BoundedSkeleton.Allocation
import LargeTrees.ManyLeaves.Attach

/-!
# Class 2, large sites: the placed labels as affine forms

Sites: normal ones `N` (own variable), special ones `S` (batches; vectors `vec m` supported on `S`), converters `K` (common variable
`x₀`, constants `γ`), and the tag `Tg` (constant label). Minus the label of `m` is `vec m · x + γ m`. Labels, up to sign:
`inl m` (the site), `inr (inl m)` (site below a site), `inr (inr ⟨m, k⟩)` (step `k` of the walk of `m`, with constant `c m k` and
`kd m k ≤ 3` further labels: two offsets, then `x₀`). **`Fam.forms_eq`**, **`Fam.forms_neg`**: no two of them are equal or opposite.
-/

open Finset

namespace LargeTrees.ManyLeaves

variable {V : Type*} [DecidableEq V]

structure Fam (N S K Tg : Finset V) (z : V) (p o₁ o₂ : V → V) (κ : V → ℕ) (x₀ : V) (vec : V → V → ℤ) (γ : V → ℤ)
    (c : V → ℕ → ℤ) (kd : V → ℕ → ℕ) (Kn : V → ℕ) (D : ℤ) (w : V → ℤ) : Prop where
  dNS : Disjoint N S
  dNK : Disjoint N K
  dNT : Disjoint N Tg
  dSK : Disjoint S K
  dST : Disjoint S Tg
  dKT : Disjoint K Tg
  x0 : x₀ ∈ K
  vN : ∀ m ∈ N, vec m = Pi.single m 1
  vK : ∀ m ∈ K, vec m = Pi.single x₀ 1
  vT : ∀ m ∈ Tg, vec m = 0
  vS : ∀ m ∈ S, ∀ i, i ∉ S → vec m i = 0
  iS : ∀ m ∈ S, ∀ m' ∈ S, vec m = vec m' → m = m'
  r0 : ∀ m ∈ S, 0 < ∑ i ∈ S, w i * vec m i
  r2 : ∀ m ∈ S, ∀ m' ∈ S, ∑ i ∈ S, w i * vec m i ≠ 2 * ∑ i ∈ S, w i * vec m' i
  r3 : ∀ m ∈ S, ∀ m' ∈ S, ∑ i ∈ S, w i * vec m i ≠ 3 * ∑ i ∈ S, w i * vec m' i
  r23 : ∀ m ∈ S, ∀ m' ∈ S, 2 * ∑ i ∈ S, w i * vec m i ≠ 3 * ∑ i ∈ S, w i * vec m' i
  γN : ∀ m ∈ N, γ m = 0
  γS : ∀ m ∈ S, γ m = 0
  γx : γ x₀ = 0
  γi : ∀ x ∈ K, ∀ y ∈ K, D ∣ γ x - γ y → x = y
  γT : ∀ m ∈ Tg, γ m ≠ 0 ∧ D ∣ γ m
  T1 : ∀ m ∈ Tg, ∀ m' ∈ Tg, m = m'
  pS : ∀ m ∈ S, p m ∉ S
  pK : ∀ m ∈ K, p m ∉ K
  pT : ∀ m ∈ N ∪ S ∪ K ∪ Tg, p m ∈ N ∪ S ∪ K → κ (p m) < κ m
  oN : ∀ m ∈ N ∪ S, o₁ m = m ∧ o₂ m = m
  oK : ∀ m ∈ K, o₁ m ∈ N ∧ o₂ m = o₁ m
  oKi : ∀ m ∈ K, ∀ m' ∈ K, o₁ m = o₁ m' → m = m'
  oT : ∀ m ∈ Tg, o₁ m ∈ N ∧ o₂ m ∈ N ∧ o₁ m ≠ o₂ m
  k3 : ∀ m k, kd m k ≤ 3
  k0 : ∀ m k, kd m k = 0 → k = 0
  c0 : ∀ m ∈ N ∪ S ∪ K ∪ Tg, p m ∉ N ∪ S ∪ K → p m ≠ z → D ∣ c m 0 ∧ c m 0 ≠ 0
  ci : ∀ m ∈ N ∪ S ∪ K ∪ Tg, p m ∉ N ∪ S ∪ K → p m ≠ z → ∀ k < Kn m, ∀ k' < Kn m, kd m k = kd m k' → c m k = c m k' → k = k'
  cT : ∀ m ∈ Tg, p m ∉ N ∪ S ∪ K → p m ≠ z → ∀ k < Kn m, kd m k = 1 → c m k + γ m ≠ 0 ∧
    (p (o₁ m) ∉ N ∪ S ∪ K → p (o₁ m) ≠ z → c m k + γ m ≠ c (o₁ m) 0)
  cT0 : ∀ m ∈ Tg, p m ∉ N ∪ S ∪ K → p m ≠ z → c m 0 + 2 * γ m ≠ 0 ∧ c m 0 + γ m ≠ 0
  cB : ∀ m ∈ Tg, p m ∈ N ∪ S ∪ K → p (p m) ∉ N ∪ S ∪ K → p (p m) ≠ z → c (p m) 0 ≠ -γ m

/-- Vector of a walk step with `q` further labels. -/
def cv (vec : V → V → ℤ) (o₁ o₂ : V → V) (x₀ m : V) (q : ℕ) : V → ℤ :=
  vec m + (if 1 ≤ q then vec (o₁ m) else 0) + (if 2 ≤ q then vec (o₂ m) else 0) + if 3 ≤ q then vec x₀ else 0

/-- The vector of a label. -/
def fv (vec : V → V → ℤ) (p o₁ o₂ : V → V) (x₀ : V) (kd : V → ℕ → ℕ) : LIdx V → V → ℤ
  | .inl m => vec m
  | .inr (.inl m) => vec m - vec (p m)
  | .inr (.inr ⟨m, k⟩) => cv vec o₁ o₂ x₀ m (kd m k)

/-- Its constant. -/
def fc (p : V → V) (γ : V → ℤ) (c : V → ℕ → ℤ) : LIdx V → ℤ
  | .inl m => γ m
  | .inr (.inl m) => γ m - γ (p m)
  | .inr (.inr ⟨m, k⟩) => c m k + γ m

/-- The labels in question; `X` the sites, `Y = X ∪ Tg`. -/
def fam (X Y : Finset V) (z : V) (p : V → V) (Kn : V → ℕ) : Finset (LIdx V) :=
  Y.disjSum ((Y.filter fun m => p m ∈ X).disjSum ((Y.filter fun m => p m ∉ X ∧ p m ≠ z).sigma fun m => range (Kn m)))

theorem mem_fam {X Y : Finset V} {z : V} {p : V → V} {Kn : V → ℕ} {j : LIdx V} (h : j ∈ fam X Y z p Kn) :
    (∃ m ∈ Y, j = .inl m) ∨ (∃ m ∈ Y, p m ∈ X ∧ j = .inr (.inl m)) ∨
    ∃ m ∈ Y, p m ∉ X ∧ p m ≠ z ∧ ∃ k < Kn m, j = .inr (.inr ⟨m, k⟩) := by
  unfold fam at h
  rcases mem_disjSum.1 h with ⟨m, hm, rfl⟩ | ⟨j', h2, rfl⟩
  · exact Or.inl ⟨m, hm, rfl⟩
  · rcases mem_disjSum.1 h2 with ⟨m, hm, rfl⟩ | ⟨⟨m, k⟩, h3, rfl⟩
    · exact Or.inr (Or.inl ⟨m, (mem_filter.1 hm).1, (mem_filter.1 hm).2, rfl⟩)
    · rw [mem_sigma, mem_filter, mem_range] at h3
      exact Or.inr (Or.inr ⟨m, h3.1.1, h3.1.2.1, h3.1.2.2, k, h3.2, rfl⟩)

variable {N S K Tg : Finset V} {z : V} {p o₁ o₂ : V → V} {κ : V → ℕ} {x₀ : V} {vec : V → V → ℤ} {γ : V → ℤ}
    {c : V → ℕ → ℤ} {kd : V → ℕ → ℕ} {Kn : V → ℕ} {D : ℤ} {w : V → ℤ}

namespace Fam

/-- Three linear functionals: sum over `N`, coefficient of `x₀`, weights on `S`. -/
def tr (N S : Finset V) (x₀ : V) (w : V → ℤ) (f : V → ℤ) : ℤ × ℤ × ℤ := (∑ i ∈ N, f i, f x₀, ∑ i ∈ S, w i * f i)

omit [DecidableEq V] in
theorem tr_add (f g : V → ℤ) : tr N S x₀ w (f + g) = tr N S x₀ w f + tr N S x₀ w g := by
  simp only [tr, Pi.add_apply, sum_add_distrib, mul_add, Prod.mk_add_mk]

omit [DecidableEq V] in
theorem tr_sub (f g : V → ℤ) : tr N S x₀ w (f - g) = tr N S x₀ w f - tr N S x₀ w g := by
  simp only [tr, Pi.sub_apply, sum_sub_distrib, mul_sub, Prod.mk_sub_mk]

omit [DecidableEq V] in
theorem tr_neg (f : V → ℤ) : tr N S x₀ w (-f) = -tr N S x₀ w f := by
  simp only [tr, Pi.neg_apply, sum_neg_distrib, mul_neg, Prod.neg_mk]

omit [DecidableEq V] in
theorem tr_zero : tr N S x₀ w (0 : V → ℤ) = 0 := by simp [tr]

variable (H : Fam N S K Tg z p o₁ o₂ κ x₀ vec γ c kd Kn D w)
include H

theorem trN {m : V} (hm : m ∈ N) : tr N S x₀ w (vec m) = (1, 0, 0) := by
  have h1 : x₀ ≠ m := fun e => disjoint_left.1 H.dNK hm (e ▸ H.x0)
  have h2 : ∑ i ∈ S, w i * (Pi.single m (1 : ℤ) : V → ℤ) i = 0 := sum_eq_zero fun i hi => by
    have h3 : i ≠ m := by rintro rfl; exact disjoint_left.1 H.dNS hm hi
    rw [Pi.single_eq_of_ne h3, mul_zero]
  rw [H.vN m hm]; unfold tr
  rw [h2, Pi.single_eq_of_ne h1, sum_pi_single', if_pos hm]

theorem trK {m : V} (hm : m ∈ K) : tr N S x₀ w (vec m) = (0, 1, 0) := by
  have h2 : ∑ i ∈ S, w i * (Pi.single x₀ (1 : ℤ) : V → ℤ) i = 0 := sum_eq_zero fun i hi => by
    have h3 : i ≠ x₀ := by rintro rfl; exact disjoint_left.1 H.dSK hi H.x0
    rw [Pi.single_eq_of_ne h3, mul_zero]
  rw [H.vK m hm]; unfold tr
  rw [h2, Pi.single_eq_same, sum_pi_single', if_neg fun h => disjoint_left.1 H.dNK h H.x0]

theorem trT {m : V} (hm : m ∈ Tg) : tr N S x₀ w (vec m) = 0 := by rw [H.vT m hm, tr_zero]

theorem trS {m : V} (hm : m ∈ S) : tr N S x₀ w (vec m) = (0, 0, ∑ i ∈ S, w i * vec m i) := by
  unfold tr
  rw [H.vS m hm x₀ fun h => disjoint_left.1 H.dSK h H.x0,
    sum_eq_zero fun i hi => H.vS m hm i fun h => disjoint_left.1 H.dNS hi h]

omit H in
theorem cls4 {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) : m ∈ N ∨ m ∈ S ∨ m ∈ K ∨ m ∈ Tg := by
  simp only [mem_union] at hm; tauto

omit H in
theorem cls3 {m : V} (hm : m ∈ N ∪ S ∪ K) : m ∈ N ∨ m ∈ S ∨ m ∈ K := by
  simp only [mem_union] at hm; tauto

/-- Functionals of a walk step. -/
theorem tr_cv {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) {q : ℕ} (hq : q ≤ 3) :
    (m ∈ N ∧ tr N S x₀ w (cv vec o₁ o₂ x₀ m q) = (1 + if q = 0 then 0 else if q = 1 then 1 else 2, if q = 3 then 1 else 0, 0)) ∨
    (m ∈ S ∧ tr N S x₀ w (cv vec o₁ o₂ x₀ m q) = (0, if q = 3 then 1 else 0,
      (1 + if q = 0 then 0 else if q = 1 then 1 else 2) * ∑ i ∈ S, w i * vec m i)) ∨
    (m ∈ K ∧ tr N S x₀ w (cv vec o₁ o₂ x₀ m q) = (if q = 0 then 0 else if q = 1 then 1 else 2, 1 + if q = 3 then 1 else 0, 0)) ∨
    (m ∈ Tg ∧ tr N S x₀ w (cv vec o₁ o₂ x₀ m q) = (if q = 0 then 0 else if q = 1 then 1 else 2, if q = 3 then 1 else 0, 0)) := by
  have hx := H.trK H.x0
  rcases cls4 hm with h | h | h | h
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨e1, e2⟩ := H.oN m (mem_union_left _ h)
    have := H.trN h
    unfold cv; rw [e1, e2]
    interval_cases q <;> simp [tr_add, tr_zero, this, hx]
  · refine Or.inr (Or.inl ⟨h, ?_⟩)
    obtain ⟨e1, e2⟩ := H.oN m (mem_union_right _ h)
    have := H.trS h
    unfold cv; rw [e1, e2]
    interval_cases q <;> simp [tr_add, tr_zero, this, hx] <;> ring
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    obtain ⟨e1, e2⟩ := H.oK m h
    have h1 := H.trN e1
    have := H.trK h
    unfold cv; rw [e2]
    interval_cases q <;> simp [tr_add, tr_zero, this, hx, h1]
  · refine Or.inr (Or.inr (Or.inr ⟨h, ?_⟩))
    obtain ⟨e1, e2, -⟩ := H.oT m h
    have h1 := H.trN e1
    have h2 := H.trN e2
    have := H.trT h
    unfold cv
    interval_cases q <;> simp [tr_add, tr_zero, this, hx, h1, h2]

theorem injNS {m m' : V} (hm : m ∈ N ∪ S) (hm' : m' ∈ N ∪ S) (e : vec m = vec m') : m = m' := by
  have tn := fun {a} (h : a ∈ N) => H.trN h
  have h0 := congrArg (tr N S x₀ w) e
  rcases mem_union.1 hm with h | h <;> rcases mem_union.1 hm' with h' | h'
  · rw [H.vN m h, H.vN m' h'] at e
    by_contra hne
    have := congrFun e m
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this; exact one_ne_zero this
  · rw [H.trN h, H.trS h'] at h0; simp at h0
  · rw [H.trS h, H.trN h'] at h0; simp at h0
  · exact H.iS m h m' h' e

/-- Two sites with the same vector are equal, or both converters. -/
theorem inj3 {m m' : V} (hm : m ∈ N ∪ S ∪ K) (hm' : m' ∈ N ∪ S ∪ K) (e : vec m = vec m') : m = m' ∨ (m ∈ K ∧ m' ∈ K) := by
  have h0 := congrArg (tr N S x₀ w) e
  rcases mem_union.1 hm with h | h <;> rcases mem_union.1 hm' with h' | h'
  · exact Or.inl (H.injNS h h' e)
  · rw [H.trK h'] at h0
    rcases mem_union.1 h with h | h
    · rw [H.trN h] at h0; simp at h0
    · rw [H.trS h] at h0; simp at h0
  · rw [H.trK h] at h0
    rcases mem_union.1 h' with h' | h'
    · rw [H.trN h'] at h0; simp at h0
    · rw [H.trS h'] at h0; simp at h0
  · exact Or.inr ⟨h, h'⟩

/-- A difference of two sites determines both. -/
theorem diff_inj {a b a' b' : V} (ha : a ∈ N ∪ S ∪ K) (hb : b ∈ N ∪ S ∪ K) (ha' : a' ∈ N ∪ S ∪ K) (hb' : b' ∈ N ∪ S ∪ K)
    (hS : ¬(a ∈ S ∧ b ∈ S)) (hS' : ¬(a' ∈ S ∧ b' ∈ S)) (hK : ¬(a ∈ K ∧ b ∈ K)) (hK' : ¬(a' ∈ K ∧ b' ∈ K))
    (hne : a ≠ b) (e : vec a - vec b = vec a' - vec b') : vec a = vec a' ∧ vec b = vec b' := by
  have h0 := congrArg (tr N S x₀ w) e
  rw [tr_sub, tr_sub] at h0
  have zN : ∀ {m i}, m ∈ N → i ∉ N → vec m i = 0 := fun {m i} h h' => by
    rw [H.vN m h, Pi.single_eq_of_ne fun e => h' (by rw [e]; exact h)]
  have zK : ∀ {m i}, m ∈ K → i ≠ x₀ → vec m i = 0 := fun {m i} h h' => by rw [H.vK m h, Pi.single_eq_of_ne h']
  have fin : (∀ i, vec a i = vec a' i) → vec a = vec a' ∧ vec b = vec b' := fun h => by
    have h1 := funext h
    exact ⟨h1, by rw [h1] at e; exact sub_right_injective e⟩
  have fin' : (∀ i, vec b i = vec b' i) → vec a = vec a' ∧ vec b = vec b' := fun h => by
    have h1 := funext h
    exact ⟨by rw [h1] at e; exact sub_left_injective e, h1⟩
  have x0N : x₀ ∉ N := fun h => disjoint_left.1 H.dNK h H.x0
  have x0S : x₀ ∉ S := fun h => disjoint_left.1 H.dSK h H.x0
  have ev := fun i => congrFun e i
  simp only [Pi.sub_apply] at ev
  have pos := H.r0
  rcases cls3 ha with h1 | h1 | h1 <;> rcases cls3 hb with h2 | h2 | h2 <;>
    first | exact (hS ⟨h1, h2⟩).elim | exact (hK ⟨h1, h2⟩).elim | skip
  all_goals
    rcases cls3 ha' with h3 | h3 | h3 <;> rcases cls3 hb' with h4 | h4 | h4 <;>
    first | exact (hS' ⟨h3, h4⟩).elim | exact (hK' ⟨h3, h4⟩).elim | skip
  all_goals
    simp only [H.trN, H.trK, H.trS, h1, h2, h3, h4, Prod.mk_sub_mk, Prod.mk.injEq] at h0
    try have q1 := pos _ h1
    try have q2 := pos _ h2
    try have q3 := pos _ h3
    try have q4 := pos _ h4
    first | (exfalso; omega) | skip
  · -- all normal
    have h5 := ev a
    rw [H.vN a h1, H.vN b h2, H.vN a' h3, H.vN b' h4, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h5
    have h6 : a = a' := by
      by_contra h
      rw [Pi.single_eq_of_ne h] at h5
      by_cases h' : a = b'
      · rw [h', Pi.single_eq_same] at h5; omega
      · rw [Pi.single_eq_of_ne h'] at h5; omega
    exact fin fun i => by rw [h6]
  · refine fin fun i => ?_
    by_cases hi : i ∈ N
    · have := ev i
      rwa [H.vS b h2 i fun h => disjoint_left.1 H.dNS hi h, H.vS b' h4 i fun h => disjoint_left.1 H.dNS hi h, sub_zero, sub_zero] at this
    · rw [zN h1 hi, zN h3 hi]
  · refine fin fun i => ?_
    by_cases hi : i ∈ N
    · have := ev i
      have h5 : i ≠ x₀ := fun h => x0N (h ▸ hi)
      rwa [zK h2 h5, zK h4 h5, sub_zero, sub_zero] at this
    · rw [zN h1 hi, zN h3 hi]
  · refine fin fun i => ?_
    by_cases hi : i ∈ S
    · have := ev i
      have h5 : i ∉ N := fun h => disjoint_left.1 H.dNS h hi
      rwa [zN h2 h5, zN h4 h5, sub_zero, sub_zero] at this
    · rw [H.vS a h1 i hi, H.vS a' h3 i hi]
  · refine fin fun i => ?_
    by_cases hi : i ∈ S
    · have := ev i
      have h5 : i ≠ x₀ := fun h => x0S (h ▸ hi)
      rwa [zK h2 h5, zK h4 h5, sub_zero, sub_zero] at this
    · rw [H.vS a h1 i hi, H.vS a' h3 i hi]
  · exact fin fun i => by rw [H.vK a h1, H.vK a' h3]
  · exact fin fun i => by rw [H.vK a h1, H.vK a' h3]

omit [DecidableEq V] H in
theorem smul_inj {q : ℤ} (hq : q ≠ 0) {f g : V → ℤ} (h : ∀ i, q * f i = q * g i) : f = g :=
  funext fun i => mul_left_cancel₀ hq (h i)

/-- Walk steps with the same vector: same site and kind, except for the first offset of the tag. -/
theorem cv_inj {m m' : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) (hm' : m' ∈ N ∪ S ∪ K ∪ Tg) {q q' : ℕ} (hq : q ≤ 3) (hq' : q' ≤ 3)
    (e : cv vec o₁ o₂ x₀ m q = cv vec o₁ o₂ x₀ m' q') : (m = m' ∧ q = q') ∨ (m ∈ K ∧ m' ∈ K ∧ q = 0 ∧ q' = 0) ∨
      (m ∈ Tg ∧ m' = o₁ m ∧ q = 1 ∧ q' = 0) ∨ (m' ∈ Tg ∧ m = o₁ m' ∧ q' = 1 ∧ q = 0) := by
  have h0 := congrArg (tr N S x₀ w) e
  have two : ∀ {a a₁ a₂ : V}, a ∈ N → a₁ ∈ N → a₂ ∈ N → a₁ ≠ a₂ → vec a + vec a = vec a₁ + vec a₂ → False :=
    fun {a a₁ a₂} h h1 h2 hne e => by
      have := congrFun e a₁
      simp only [Pi.add_apply] at this
      rw [H.vN a h, H.vN a₁ h1, H.vN a₂ h2, Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      omega
  -- tag against normal or converter
  have tagc : ∀ {m m' : V} {q q' : ℕ}, m ∈ Tg → m' ∈ N ∪ S ∪ K → q ≤ 3 → q' ≤ 3 → cv vec o₁ o₂ x₀ m q = cv vec o₁ o₂ x₀ m' q' →
      m' = o₁ m ∧ q = 1 ∧ q' = 0 := fun {m m' q q'} h h' hq hq' e => by
    have h0 := congrArg (tr N S x₀ w) e
    obtain ⟨t1, t2, t3⟩ := H.oT m h
    have nT : ∀ {b}, b ∈ N ∪ S ∪ K → b ∉ Tg := fun {b} h h' => by
      rcases cls3 h with h | h | h
      · exact disjoint_left.1 H.dNT h h'
      · exact disjoint_left.1 H.dST h h'
      · exact disjoint_left.1 H.dKT h h'
    rcases H.tr_cv (mem_union_right _ h) hq with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, e1⟩
    · exact absurd h (nT (by simp [h1]))
    · exact absurd h (nT (by simp [h1]))
    · exact absurd h (nT (by simp [h1]))
    rcases H.tr_cv (mem_union_left _ h') hq' with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, -⟩
    · rw [e1, e2] at h0
      simp only [Prod.mk.injEq] at h0
      obtain ⟨o1, o2⟩ := H.oN m' (mem_union_left _ h2)
      obtain ⟨a1, a2, -⟩ := h0
      have : (q = 1 ∧ q' = 0) ∨ (q = 2 ∧ q' = 1) := by split_ifs at a1 a2 <;> omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨?_, rfl, rfl⟩
        simp only [cv, H.vT m h] at e
        norm_num at e
        exact H.injNS (mem_union_left _ h2) (mem_union_left _ t1) e.symm
      · exfalso
        simp only [cv, H.vT m h, o1] at e
        norm_num at e
        exact two h2 t1 t2 t3 e.symm
    · exfalso
      rw [e1, e2] at h0
      simp only [Prod.mk.injEq] at h0
      have := H.r0 m' h2
      obtain ⟨-, -, a3⟩ := h0
      split_ifs at a3 <;> omega
    · exfalso
      rw [e1, e2] at h0
      simp only [Prod.mk.injEq] at h0
      obtain ⟨o1, o2⟩ := H.oK m' h2
      obtain ⟨a1, a2, -⟩ := h0
      have : q = 3 ∧ q' = 2 := by split_ifs at a1 a2 <;> omega
      obtain ⟨rfl, rfl⟩ := this
      simp only [cv, H.vT m h, o2, H.vK m' h2, H.vK x₀ H.x0] at e
      norm_num at e
      refine two o1 t1 t2 t3 ?_
      have e' := e.symm
      rw [add_assoc, add_comm] at e'
      exact add_right_cancel e'
    · exact absurd h2 (nT h')
  by_cases hT : m ∈ Tg
  · by_cases hT' : m' ∈ Tg
    · have hmm := H.T1 m hT m' hT'
      subst hmm
      refine Or.inl ⟨rfl, ?_⟩
      have nn := H.tr_cv hm hq
      have nn' := H.tr_cv hm hq'
      have d1 : m ∉ N := fun h => disjoint_left.1 H.dNT h hT
      have d2 : m ∉ S := fun h => disjoint_left.1 H.dST h hT
      have d3 : m ∉ K := fun h => disjoint_left.1 H.dKT h hT
      simp only [d1, d2, d3, false_and, false_or] at nn nn'
      rw [nn.2, nn'.2] at h0
      simp only [Prod.mk.injEq] at h0
      obtain ⟨a1, a2, -⟩ := h0
      split_ifs at a1 a2 <;> omega
    · have h1 : m' ∈ N ∪ S ∪ K := (mem_union.1 hm').resolve_right hT'
      obtain ⟨b1, b2, b3⟩ := tagc hT h1 hq hq' e
      exact Or.inr (Or.inr (Or.inl ⟨hT, b1, b2, b3⟩))
  · have h1 : m ∈ N ∪ S ∪ K := (mem_union.1 hm).resolve_right hT
    by_cases hT' : m' ∈ Tg
    · obtain ⟨b1, b2, b3⟩ := tagc hT' h1 hq' hq e.symm
      exact Or.inr (Or.inr (Or.inr ⟨hT', b1, b2, b3⟩))
    have h1' : m' ∈ N ∪ S ∪ K := (mem_union.1 hm').resolve_right hT'
    -- same type and kind
    rcases H.tr_cv hm hq with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, -⟩ <;>
      rcases H.tr_cv hm' hq' with ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, e3⟩ | ⟨h3, -⟩ <;>
      first | exact absurd h2 hT | exact absurd h3 hT' | skip
    all_goals
      rw [e2, e3] at h0
      simp only [Prod.mk.injEq] at h0
      obtain ⟨a1, a2, a3⟩ := h0
    · have hqq : q = q' := by split_ifs at a1 a2 <;> omega
      subst hqq
      refine Or.inl ⟨H.injNS (mem_union_left _ h2) (mem_union_left _ h3) ?_, rfl⟩
      obtain ⟨o1, o2⟩ := H.oN m (mem_union_left _ h2)
      obtain ⟨o1', o2'⟩ := H.oN m' (mem_union_left _ h3)
      simp only [cv, o1, o2, o1', o2'] at e
      have ev := fun i => congrFun e i
      simp only [Pi.add_apply] at ev
      refine smul_inj (q := 1 + if q = 0 then 0 else if q = 1 then 1 else 2) (by split_ifs <;> norm_num) fun i => ?_
      have := ev i
      interval_cases q <;> norm_num at this ⊢ <;> linarith
    · exfalso; have := H.r0 m' h3; split_ifs at a1 a3 <;> omega
    · exfalso; split_ifs at a1 a2 <;> omega
    · exfalso; have := H.r0 m h2; split_ifs at a1 a3 <;> omega
    · have p1 := H.r0 m h2
      have p2 := H.r0 m' h3
      have p3 := H.r2 m h2 m' h3
      have p4 := H.r2 m' h3 m h2
      have p5 := H.r3 m h2 m' h3
      have p6 := H.r3 m' h3 m h2
      have p7 := H.r23 m h2 m' h3
      have p8 := H.r23 m' h3 m h2
      have hqq : q = q' := by split_ifs at a2 a3 <;> omega
      subst hqq
      refine Or.inl ⟨H.injNS (mem_union_right _ h2) (mem_union_right _ h3) ?_, rfl⟩
      obtain ⟨o1, o2⟩ := H.oN m (mem_union_right _ h2)
      obtain ⟨o1', o2'⟩ := H.oN m' (mem_union_right _ h3)
      simp only [cv, o1, o2, o1', o2'] at e
      have ev := fun i => congrFun e i
      simp only [Pi.add_apply] at ev
      refine smul_inj (q := 1 + if q = 0 then 0 else if q = 1 then 1 else 2) (by split_ifs <;> norm_num) fun i => ?_
      have := ev i
      interval_cases q <;> norm_num at this ⊢ <;> linarith
    · exfalso; have := H.r0 m h2; split_ifs at a3 <;> omega
    · exfalso; split_ifs at a1 a2 <;> omega
    · exfalso; have := H.r0 m' h3; split_ifs at a3 <;> omega
    · have hqq : q = q' := by split_ifs at a1 a2 <;> omega
      subst hqq
      by_cases h4 : q = 0
      · exact Or.inr (Or.inl ⟨h2, h3, h4, h4⟩)
      obtain ⟨o1, o2⟩ := H.oK m h2
      obtain ⟨o1', o2'⟩ := H.oK m' h3
      refine Or.inl ⟨H.oKi m h2 m' h3 (H.injNS (mem_union_left _ o1) (mem_union_left _ o1') ?_), rfl⟩
      simp only [cv, o2, o2', H.vK m h2, H.vK m' h3] at e
      have ev := fun i => congrFun e i
      simp only [Pi.add_apply] at ev
      refine smul_inj (q := if q = 1 then 1 else 2) (by split_ifs <;> norm_num) fun i => ?_
      have := ev i
      interval_cases q <;> norm_num at this h4 ⊢ <;> linarith

theorem ne_par {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) (hp : p m ∈ N ∪ S ∪ K) : m ≠ p m := fun e => by
  have := H.pT m hm hp; rw [← e] at this; exact lt_irrefl _ this

theorem nT {b : V} (h : b ∈ N ∪ S ∪ K) : b ∉ Tg := fun h' => by
  rcases cls3 h with h | h | h
  · exact disjoint_left.1 H.dNT h h'
  · exact disjoint_left.1 H.dST h h'
  · exact disjoint_left.1 H.dKT h h'

/-- Functionals of a site below a site: some functional is negative, or both are normal. -/
theorem tr_diff {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) (hp : p m ∈ N ∪ S ∪ K) :
    (tr N S x₀ w (vec m - vec (p m))).1 < 0 ∨ (tr N S x₀ w (vec m - vec (p m))).2.1 < 0 ∨
      (tr N S x₀ w (vec m - vec (p m))).2.2 < 0 ∨ (m ∈ N ∧ p m ∈ N) := by
  have pos := H.r0
  rw [tr_sub]
  rcases cls3 hp with h2 | h2 | h2 <;> rcases cls4 hm with h1 | h1 | h1 | h1 <;>
    first | exact absurd h2 (H.pS m h1) | exact absurd h2 (H.pK m h1) | skip
  all_goals simp only [H.trN, H.trK, H.trS, H.trT, h1, h2, Prod.mk_sub_mk, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
  all_goals first
    | exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨trivial, trivial⟩))
    | (have := pos _ h2; refine Or.inr (Or.inr (Or.inl ?_)); linarith)
    | (left; norm_num; done)
    | (right; left; norm_num)

/-- A walk step has nonnegative functionals. -/
theorem tr_cv_nn {m : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) {q : ℕ} (hq : q ≤ 3) : 0 ≤ (tr N S x₀ w (cv vec o₁ o₂ x₀ m q)).1 ∧
    0 ≤ (tr N S x₀ w (cv vec o₁ o₂ x₀ m q)).2.1 ∧ 0 ≤ (tr N S x₀ w (cv vec o₁ o₂ x₀ m q)).2.2 := by
  have pos := H.r0
  rcases H.tr_cv hm hq with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e]
  · refine ⟨?_, ?_, le_refl _⟩ <;> simp only <;> split_ifs <;> norm_num
  · refine ⟨le_refl _, ?_, ?_⟩
    · simp only; split_ifs <;> norm_num
    · exact mul_nonneg (by split_ifs <;> norm_num) (pos m h).le
  · refine ⟨?_, ?_, le_refl _⟩ <;> simp only <;> split_ifs <;> norm_num
  · refine ⟨?_, ?_, le_refl _⟩ <;> simp only <;> split_ifs <;> norm_num

/-- A step is never a site below a site. -/
theorem cv_ne_diff {m m' : V} (hm : m ∈ N ∪ S ∪ K ∪ Tg) (hm' : m' ∈ N ∪ S ∪ K ∪ Tg) (hp : p m' ∈ N ∪ S ∪ K) {q : ℕ} (hq : q ≤ 3)
    (e : cv vec o₁ o₂ x₀ m q = vec m' - vec (p m')) : False := by
  obtain ⟨n1, n2, n3⟩ := H.tr_cv_nn hm hq
  have h0 := H.tr_diff hm' hp
  rw [← e] at h0
  rcases h0 with h | h | h | ⟨h1, h2⟩
  · linarith
  · linarith
  · linarith
  · have h3 := congrFun e (p m')
    have h4 : ∀ i, 0 ≤ cv vec o₁ o₂ x₀ m q i ∨ i ∈ S := fun i => by
      by_cases hi : i ∈ S
      · exact Or.inr hi
      left
      have nn : ∀ {b}, b ∈ N ∪ S ∪ K ∪ Tg → 0 ≤ vec b i := fun {b} hb => by
        have h01 : ∀ a, (0 : ℤ) ≤ (Pi.single a 1 : V → ℤ) i := fun a => by
          by_cases h : i = a
          · rw [h, Pi.single_eq_same]; norm_num
          · rw [Pi.single_eq_of_ne h]
        rcases cls4 hb with h | h | h | h
        · rw [H.vN b h]; exact h01 _
        · rw [H.vS b h i hi]
        · rw [H.vK b h]; exact h01 _
        · rw [H.vT b h]; exact le_refl _
      have ho : o₁ m ∈ N ∪ S ∪ K ∪ Tg ∧ o₂ m ∈ N ∪ S ∪ K ∪ Tg := by
        rcases cls4 hm with h | h | h | h
        · rw [(H.oN m (mem_union_left _ h)).1, (H.oN m (mem_union_left _ h)).2]; exact ⟨hm, hm⟩
        · rw [(H.oN m (mem_union_right _ h)).1, (H.oN m (mem_union_right _ h)).2]; exact ⟨hm, hm⟩
        · rw [(H.oK m h).2]; have := (H.oK m h).1; simp [this]
        · have := H.oT m h; simp [this.1, this.2.1]
      have a1 := nn hm
      have a2 := nn ho.1
      have a3 := nn ho.2
      have a4 : 0 ≤ vec x₀ i := nn (by simp [H.x0])
      simp only [cv, Pi.add_apply]
      split_ifs <;> (try simp only [Pi.zero_apply]) <;> linarith
    rcases h4 (p m') with h5 | h5
    · rw [h3, Pi.sub_apply, H.vN _ h1, H.vN _ h2, Pi.single_eq_same,
        Pi.single_eq_of_ne (H.ne_par hm' hp).symm] at h5
      omega
    · exact disjoint_left.1 H.dNS h2 h5

omit [DecidableEq V] H in
theorem fv_inl {m : V} : fv vec p o₁ o₂ x₀ kd (.inl m) = cv vec o₁ o₂ x₀ m 0 := by simp [fv, cv]

/-- Constants at the start of a walk against site labels. -/
theorem start {m m' : V} (hm' : m' ∈ N ∪ S ∪ K ∪ Tg) (hp : p m' ∉ N ∪ S ∪ K) (hz : p m' ≠ z)
    (h : m = m' ∨ (m ∈ K ∧ m' ∈ K)) (e : γ m = c m' 0 + γ m') : False := by
  obtain ⟨d1, d2⟩ := H.c0 m' hm' hp hz
  have : m = m' := h.elim id fun h => H.γi m h.1 m' h.2 (by rw [show γ m - γ m' = c m' 0 by linarith]; exact d1)
  subst this; exact d2 (by linarith)

theorem forms_eq {j j' : LIdx V} (hj : j ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn) (hj' : j' ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn)
    (ha : fv vec p o₁ o₂ x₀ kd j = fv vec p o₁ o₂ x₀ kd j') (hb : fc p γ c j = fc p γ c j') : j = j' := by
  -- a site label against a step
  have key : ∀ {m m' k'}, m ∈ N ∪ S ∪ K ∪ Tg → m' ∈ N ∪ S ∪ K ∪ Tg → p m' ∉ N ∪ S ∪ K → p m' ≠ z → k' < Kn m' →
      cv vec o₁ o₂ x₀ m 0 = cv vec o₁ o₂ x₀ m' (kd m' k') → γ m = c m' k' + γ m' → False := fun {m m' k'} hm hm' hp hz hk e hb => by
    rcases H.cv_inj hm hm' (by norm_num) (H.k3 _ _) e with ⟨h1, h2⟩ | ⟨h1, h2, -, h3⟩ | ⟨-, -, h2, -⟩ | ⟨h1, h2, h3, -⟩
    · rw [H.k0 _ _ h2.symm] at hb
      exact H.start hm' hp hz (Or.inl h1) hb
    · rw [H.k0 _ _ h3] at hb
      exact H.start hm' hp hz (Or.inr ⟨h1, h2⟩) hb
    · exact absurd h2 (by norm_num)
    · rw [h2, H.γN _ (H.oT m' h1).1] at hb
      exact (H.cT m' h1 hp hz k' hk h3).1 hb.symm
  rcases mem_fam hj with ⟨m, hm, rfl⟩ | ⟨m, hm, hp, rfl⟩ | ⟨m, hm, hp, hpz, k, hk, rfl⟩ <;>
    rcases mem_fam hj' with ⟨m', hm', rfl⟩ | ⟨m', hm', hp', rfl⟩ | ⟨m', hm', hp', hpz', k', hk', rfl⟩ <;>
    simp only [fc] at hb
  · rw [fv_inl, fv_inl] at ha
    rcases H.cv_inj hm hm' (by norm_num) (by norm_num) ha with ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩
    · rw [h1]
    · rw [H.γi m h1 m' h2 (by rw [hb, sub_self]; exact dvd_zero _)]
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · rw [fv_inl] at ha; exact (H.cv_ne_diff hm hm' hp' (by norm_num) ha).elim
  · rw [fv_inl] at ha; exact (key hm hm' hp' hpz' hk' ha hb).elim
  · rw [fv_inl] at ha; exact (H.cv_ne_diff hm' hm hp (by norm_num) ha.symm).elim
  · -- two sites below sites
    simp only [fv] at ha
    have tagd : ∀ {m m'}, m ∈ Tg → p m ∈ N ∪ S ∪ K → m' ∈ N ∪ S ∪ K → p m' ∈ N ∪ S ∪ K → vec m - vec (p m) = vec m' - vec (p m') → False :=
      fun {m m'} h hp h' hp' e => by
        have h0 := congrArg (tr N S x₀ w) e
        rw [tr_sub, tr_sub, H.trT h] at h0
        have pos := H.r0
        rcases cls3 hp with h1 | h1 | h1 <;> rcases cls3 h' with h2 | h2 | h2 <;> rcases cls3 hp' with h3 | h3 | h3 <;>
          first | exact absurd h3 (H.pS m' h2) | exact absurd h3 (H.pK m' h2) | skip
        all_goals
          simp only [H.trN, H.trK, H.trS, h1, h2, h3, zero_sub, Prod.neg_mk, Prod.mk_sub_mk, Prod.mk.injEq] at h0
          try have q1 := pos _ h1
          try have q2 := pos _ h2
          try have q3 := pos _ h3
          omega
    by_cases hT : m ∈ Tg <;> by_cases hT' : m' ∈ Tg
    · rw [H.T1 m hT m' hT']
    · exact (tagd hT hp ((mem_union.1 hm').resolve_right hT') hp' ha).elim
    · exact (tagd hT' hp' ((mem_union.1 hm).resolve_right hT) hp ha.symm).elim
    have h1 := (mem_union.1 hm).resolve_right hT
    have h1' := (mem_union.1 hm').resolve_right hT'
    obtain ⟨e1, e2⟩ := H.diff_inj h1 hp h1' hp' (fun h => H.pS m h.1 h.2) (fun h => H.pS m' h.1 h.2) (fun h => H.pK m h.1 h.2)
      (fun h => H.pK m' h.1 h.2) (H.ne_par hm hp) ha
    rcases H.inj3 h1 h1' e1 with h | ⟨h, h'⟩
    · rw [h]
    · have h2 : p m = p m' := (H.inj3 hp hp' e2).elim id fun h3 => absurd h3.1 (H.pK m h)
      rw [h2] at hb
      rw [H.γi m h m' h' (by rw [show γ m - γ m' = 0 by linarith]; exact dvd_zero _)]
  · exact (H.cv_ne_diff hm' hm hp (H.k3 _ _) ha.symm).elim
  · rw [fv_inl] at ha; exact (key hm' hm hp hpz hk ha.symm hb.symm).elim
  · exact (H.cv_ne_diff hm hm' hp' (H.k3 _ _) ha).elim
  · simp only [fv] at ha
    have tg : ∀ {m m' k k'}, m ∈ Tg → p m ∉ N ∪ S ∪ K → p m ≠ z → k < Kn m → p m' ∉ N ∪ S ∪ K → p m' ≠ z → m' = o₁ m → kd m k = 1 →
        kd m' k' = 0 → c m k + γ m = c m' k' + γ m' → False := fun {m m' k k'} h hp hz hk hp' hz' e h1 h2 hb => by
      rw [H.k0 _ _ h2, e, H.γN _ (H.oT m h).1, add_zero] at hb
      rw [e] at hp' hz'
      exact (H.cT m h hp hz k hk h1).2 hp' hz' hb
    rcases H.cv_inj hm hm' (H.k3 _ _) (H.k3 _ _) ha with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · subst h1
      rw [H.ci m hm hp hpz k hk k' hk' h2 (by linarith)]
    · have h5 := H.k0 _ _ h3
      have h6 := H.k0 _ _ h4
      subst h5; subst h6
      have h7 := H.γi m h1 m' h2 (by
        rw [show γ m - γ m' = c m' 0 - c m 0 by linarith]
        exact dvd_sub (H.c0 m' hm' hp' hpz').1 (H.c0 m hm hp hpz).1)
      rw [h7]
    · exact (tg h1 hp hpz hk hp' hpz' h2 h3 h4 hb).elim
    · exact (tg h1 hp' hpz' hk' hp hpz h2 h3 h4 hb.symm).elim

theorem forms_neg {j j' : LIdx V} (hj : j ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn) (hj' : j' ∈ fam (N ∪ S ∪ K) (N ∪ S ∪ K ∪ Tg) z p Kn)
    (ha : fv vec p o₁ o₂ x₀ kd j = -fv vec p o₁ o₂ x₀ kd j') (hb : fc p γ c j = -fc p γ c j') : False := by
  -- two steps
  have zero : ∀ {m m' q q'}, m ∈ N ∪ S ∪ K ∪ Tg → m' ∈ N ∪ S ∪ K ∪ Tg → q ≤ 3 → q' ≤ 3 →
      cv vec o₁ o₂ x₀ m q = -cv vec o₁ o₂ x₀ m' q' → m ∈ Tg ∧ m' ∈ Tg ∧ q = 0 ∧ q' = 0 := fun {m m' q q'} hm hm' hq hq' e => by
    have h0 := congrArg (tr N S x₀ w) e
    rw [tr_neg] at h0
    have n := H.tr_cv_nn hm hq
    have n' := H.tr_cv_nn hm' hq'
    have z1 := congrArg (·.1) h0
    have z2 := congrArg (·.2.1) h0
    have z3 := congrArg (·.2.2) h0
    simp only [Prod.fst_neg, Prod.snd_neg] at z1 z2 z3
    have van : ∀ {m q}, m ∈ N ∪ S ∪ K ∪ Tg → q ≤ 3 → (tr N S x₀ w (cv vec o₁ o₂ x₀ m q)).1 = 0 → (tr N S x₀ w (cv vec o₁ o₂ x₀ m q)).2.1 = 0 →
        (tr N S x₀ w (cv vec o₁ o₂ x₀ m q)).2.2 = 0 → m ∈ Tg ∧ q = 0 := fun {m q} hm hq h1 h2 h3 => by
      rcases H.tr_cv hm hq with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> rw [e] at h1 h2 h3 <;> simp only at h1 h2 h3
      · exfalso; split_ifs at h1 <;> omega
      · exfalso; have := H.r0 m h; split_ifs at h3 <;> omega
      · exfalso; split_ifs at h2 <;> omega
      · exact ⟨h, by split_ifs at h1 h2 <;> omega⟩
    obtain ⟨a1, a2⟩ := van hm hq (by linarith [n.1, n'.1]) (by linarith [n.2.1, n'.2.1]) (by linarith [n.2.2, n'.2.2])
    obtain ⟨b1, b2⟩ := van hm' hq' (by linarith [n.1, n'.1]) (by linarith [n.2.1, n'.2.1]) (by linarith [n.2.2, n'.2.2])
    exact ⟨a1, b1, a2, b2⟩
  -- a step against a site below a site
  have mix : ∀ {m m' q}, m ∈ N ∪ S ∪ K ∪ Tg → q ≤ 3 → m' ∈ N ∪ S ∪ K ∪ Tg → p m' ∈ N ∪ S ∪ K → (q = 0 ∨ p m ∉ N ∪ S ∪ K) →
      cv vec o₁ o₂ x₀ m q = -(vec m' - vec (p m')) → m' ∈ Tg ∧ q = 0 ∧ (m = p m' ∨ (m ∈ K ∧ p m' ∈ K)) := fun {m m' q} hm hq hm' hp hq0 e => by
    by_cases hT : m' ∈ Tg
    · have hp' : p m' ∈ N ∪ S ∪ K ∪ Tg := mem_union_left _ hp
      rw [H.vT m' hT, zero_sub, neg_neg, show vec (p m') = cv vec o₁ o₂ x₀ (p m') 0 by simp [cv]] at e
      rcases H.cv_inj hm hp' hq (by norm_num) e with ⟨h1, h2⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, h2, h3, -⟩ | ⟨h1, -⟩
      · exact ⟨hT, h2, Or.inl h1⟩
      · exact ⟨hT, h3, Or.inr ⟨h1, h2⟩⟩
      · have h4 := H.T1 m h1 m' hT
        rcases hq0 with h5 | h5
        · exact absurd (h5.symm.trans h3) (by norm_num)
        · rw [h4] at h5; exact absurd hp h5
      · exact absurd h1 (H.nT hp)
    · exfalso
      have h1 := (mem_union.1 hm').resolve_right hT
      have h0 := congrArg (tr N S x₀ w) e
      rw [tr_neg, tr_sub] at h0
      obtain ⟨n1, n2, n3⟩ := H.tr_cv_nn hm hq
      have pos := H.r0
      rcases cls3 h1 with h2 | h2 | h2 <;> rcases cls3 hp with h3 | h3 | h3 <;>
        first | exact absurd h3 (H.pS m' h2) | exact absurd h3 (H.pK m' h2) | skip
      all_goals
        simp only [H.trN, H.trK, H.trS, h2, h3] at h0
        rw [h0] at n1 n2 n3
        simp only [Prod.mk_sub_mk, Prod.neg_mk] at n1 n2 n3
        try have q2 := pos _ h2
        try have q3 := pos _ h3
        first | (exfalso; omega) | skip
      have h4 := congrFun e m'
      have h5 := H.ne_par hm' hp
      rw [Pi.neg_apply, Pi.sub_apply, H.vN _ h2, H.vN _ h3, Pi.single_eq_same, Pi.single_eq_of_ne h5] at h4
      have h6 : tr N S x₀ w (cv vec o₁ o₂ x₀ m q) = 0 := by rw [h0]; simp
      rcases H.tr_cv hm hq with ⟨h, e'⟩ | ⟨h, e'⟩ | ⟨h, e'⟩ | ⟨h, e'⟩ <;> rw [e'] at h6 <;>
        simp only [Prod.mk_eq_zero] at h6 <;> obtain ⟨a1, a2, a3⟩ := h6
      · split_ifs at a1 <;> omega
      · have := pos m h; split_ifs at a3 <;> omega
      · split_ifs at a2 <;> omega
      · have : q = 0 := by split_ifs at a1 a2 <;> omega
        subst this
        simp [cv, H.vT m h] at h4
  -- constants for a site label or a first step
  have cm : ∀ {m m' : V} {a : ℤ}, m ∈ N ∪ S ∪ K → m' ∈ Tg → (m = p m' ∨ (m ∈ K ∧ p m' ∈ K)) → D ∣ a → a + γ m = -(γ m' - γ (p m')) →
      m = p m' ∧ a = -γ m' := fun {m m' a} hm hT h hd e => by
    have : m = p m' := h.elim id fun h => H.γi m h.1 _ h.2 (by
      rw [show γ m - γ (p m') = -(a + γ m') by linarith]; exact (dvd_neg).2 (dvd_add hd (H.γT m' hT).2))
    exact ⟨this, by rw [← this] at e; linarith⟩
  have site : ∀ {m m'}, m ∈ N ∪ S ∪ K ∪ Tg → m' ∈ N ∪ S ∪ K ∪ Tg → p m' ∈ N ∪ S ∪ K → cv vec o₁ o₂ x₀ m 0 = -(vec m' - vec (p m')) →
      γ m = -(γ m' - γ (p m')) → False := fun {m m'} hm hm' hp e hb => by
    obtain ⟨h1, -, h2⟩ := mix hm (by norm_num) hm' hp (Or.inl rfl) e
    have h3 : m ∈ N ∪ S ∪ K := h2.elim (fun h => h ▸ hp) fun h => mem_union_right _ h.1
    exact (H.γT m' h1).1 (by linarith [(cm h3 h1 h2 (dvd_zero D) (by rw [zero_add]; exact hb)).2])
  have stp : ∀ {m m' k}, m ∈ N ∪ S ∪ K ∪ Tg → p m ∉ N ∪ S ∪ K → p m ≠ z → m' ∈ N ∪ S ∪ K ∪ Tg → p m' ∈ N ∪ S ∪ K →
      cv vec o₁ o₂ x₀ m (kd m k) = -(vec m' - vec (p m')) → c m k + γ m = -(γ m' - γ (p m')) → False :=
      fun {m m' k} hm hpm hz hm' hp e hb => by
    obtain ⟨h1, h4, h2⟩ := mix hm (H.k3 _ _) hm' hp (Or.inr hpm) e
    have h3 : m ∈ N ∪ S ∪ K := h2.elim (fun h => h ▸ hp) fun h => mem_union_right _ h.1
    rw [H.k0 _ _ h4] at hb
    obtain ⟨h5, h6⟩ := cm h3 h1 h2 (H.c0 m hm hpm hz).1 hb
    rw [h5] at h6 hpm hz
    exact H.cB m' h1 hp hpm hz h6
  have two : ∀ {m m' k'}, m ∈ N ∪ S ∪ K ∪ Tg → m' ∈ N ∪ S ∪ K ∪ Tg → p m' ∉ N ∪ S ∪ K → p m' ≠ z →
      cv vec o₁ o₂ x₀ m 0 = -cv vec o₁ o₂ x₀ m' (kd m' k') → γ m = -(c m' k' + γ m') → False := fun {m m' k'} hm hm' hp hz e hb => by
    obtain ⟨h1, h2, -, h3⟩ := zero hm hm' (by norm_num) (H.k3 _ _) e
    rw [H.k0 _ _ h3, H.T1 m h1 m' h2] at hb
    exact (H.cT0 m' h2 hp hz).1 (by linarith)
  rcases mem_fam hj with ⟨m, hm, rfl⟩ | ⟨m, hm, hp, rfl⟩ | ⟨m, hm, hp, hpz, k, hk, rfl⟩ <;>
    rcases mem_fam hj' with ⟨m', hm', rfl⟩ | ⟨m', hm', hp', rfl⟩ | ⟨m', hm', hp', hpz', k', hk', rfl⟩ <;>
    simp only [fc] at hb
  · rw [fv_inl, fv_inl] at ha
    obtain ⟨h1, h2, -⟩ := zero hm hm' (by norm_num) (by norm_num) ha
    rw [H.T1 m h1 m' h2] at hb
    exact (H.γT m' h2).1 (by linarith)
  · rw [fv_inl] at ha; exact site hm hm' hp' ha hb
  · rw [fv_inl] at ha; exact two hm hm' hp' hpz' ha hb
  · rw [fv_inl] at ha; exact site hm' hm hp (by rw [← neg_eq_iff_eq_neg.2 ha]; rfl) (by linarith)
  · simp only [fv] at ha
    have tagd : ∀ {m m'}, m ∈ Tg → p m ∈ N ∪ S ∪ K → m' ∈ N ∪ S ∪ K → p m' ∈ N ∪ S ∪ K → vec m - vec (p m) = -(vec m' - vec (p m')) → False :=
      fun {m m'} h hp h' hp' e => by
        have h0 := congrArg (tr N S x₀ w) e
        rw [tr_neg, tr_sub, tr_sub, H.trT h] at h0
        have pos := H.r0
        rcases cls3 hp with h1 | h1 | h1 <;> rcases cls3 h' with h2 | h2 | h2 <;> rcases cls3 hp' with h3 | h3 | h3 <;>
          first | exact absurd h3 (H.pS m' h2) | exact absurd h3 (H.pK m' h2) | skip
        all_goals
          simp only [H.trN, H.trK, H.trS, h1, h2, h3, zero_sub, Prod.neg_mk, Prod.mk_sub_mk, Prod.mk.injEq] at h0
          try have q1 := pos _ h1
          try have q2 := pos _ h2
          try have q3 := pos _ h3
          omega
    by_cases hT : m ∈ Tg <;> by_cases hT' : m' ∈ Tg
    · have h1 := H.T1 m hT m' hT'
      subst h1
      have h0 := congrArg (tr N S x₀ w) ha
      rw [tr_neg, tr_sub, H.trT hT] at h0
      have pos := H.r0
      rcases cls3 hp with h1 | h1 | h1
      all_goals
        simp only [H.trN, H.trK, H.trS, h1, zero_sub, Prod.neg_mk, Prod.mk.injEq] at h0
        try have q1 := pos _ h1
        omega
    · exact tagd hT hp ((mem_union.1 hm').resolve_right hT') hp' ha
    · exact tagd hT' hp' ((mem_union.1 hm).resolve_right hT) hp (neg_eq_iff_eq_neg.2 ha).symm
    have h1 := (mem_union.1 hm).resolve_right hT
    have h1' := (mem_union.1 hm').resolve_right hT'
    rw [neg_sub] at ha
    obtain ⟨e1, e2⟩ := H.diff_inj h1 hp hp' h1' (fun h => H.pS m h.1 h.2) (fun h => H.pS m' h.2 h.1) (fun h => H.pK m h.1 h.2)
      (fun h => H.pK m' h.2 h.1) (H.ne_par hm hp) ha
    have fin : m = p m' → p m = m' → False := fun a b => by
      have h2 := H.pT m hm hp
      have h3 := H.pT m' hm' hp'
      rw [b] at h2; rw [← a] at h3; omega
    rcases H.inj3 h1 hp' e1 with h | ⟨h, h'⟩
    · rcases H.inj3 hp h1' e2 with h2 | ⟨h2, h2'⟩
      · exact fin h h2
      · refine fin h (H.γi _ h2 _ h2' ?_)
        rw [← h] at hb
        rw [show γ (p m) - γ m' = 0 by linarith]; exact dvd_zero _
    · have h2 : p m = m' := (H.inj3 hp h1' e2).elim id fun h3 => absurd h3.1 (H.pK m h)
      refine fin (H.γi _ h _ h' ?_) h2
      rw [h2] at hb
      rw [show γ m - γ (p m') = 0 by linarith]; exact dvd_zero _
  · simp only [fv] at ha hb
    exact stp hm' hp' hpz' hm hp (neg_eq_iff_eq_neg.2 ha).symm (by linarith)
  · rw [fv_inl] at ha
    exact two hm' hm hp hpz (neg_eq_iff_eq_neg.2 ha).symm (by linarith)
  · exact stp hm hp hpz hm' hp' ha hb
  · obtain ⟨h1, h2, h3, h4⟩ := zero hm hm' (H.k3 _ _) (H.k3 _ _) ha
    rw [H.k0 _ _ h3, H.k0 _ _ h4, H.T1 m h1 m' h2] at hb
    rw [H.T1 m h1 m' h2] at hp hpz
    exact (H.cT0 m' h2 hp hpz).2 (by linarith)

end Fam

end LargeTrees.ManyLeaves
