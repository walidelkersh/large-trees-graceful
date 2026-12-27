import LargeTrees.Rows.Absorbers

/-!
# Disjoint absorbers for all jobs

A job is a typed triple: a copy `tc T`, a label `tl T` and a length `td T`. Lengths `d₀` come from the window `[m/10, m/5]`,
the extra copy from the middle.
-/

noncomputable section

namespace LargeTrees.Rows
open Finset Real Function
open scoped Classical

variable {C J : Type} [Fintype C] [Fintype J] {m : ℕ} {u : C → Fin (m+1)} {θ : C → ℝ} {G : ℕ → Finset C} {p l r : ℕ}
  {ε c₀ c₁ c₂ τ cd ca β t₀ : ℝ} {X Y : Finset (Nm m)} {Uc : C → Prop} {lo hi Δ : ℤ}

def pl (a d : Fin (m+1)) : Fin (m+1) := ⟨min (a.val + d.val) m, by omega⟩
def mi (a d : Fin (m+1)) : Fin (m+1) := ⟨a.val - d.val, by omega⟩

/-- Outer label of a job. -/
def xo (a d : Fin (m+1)) : Fin (m+1) := if 2 * a.val ≤ m then pl a d else mi a d

/-- Window of the lengths `d₀`. -/
def wd (m : ℕ) : Finset (Fin (m+1)) := univ.filter fun d => m ≤ 10 * d.val ∧ 5 * d.val ≤ m

/-- Weights of the extra copy. -/
def vt (θ : C → ℝ) (G : ℕ → Finset C) (l : ℕ) (u : C → Fin (m+1)) (a : C) : ℝ :=
  if a ∈ G (2*l) ∧ 9 * m ≤ 20 * (u a).val ∧ 20 * (u a).val ≤ 11 * m then θ a else 0

omit [Fintype C] in
theorem vt_ne {a : C} (h : vt θ G l u a ≠ 0) : a ∈ G (2*l) ∧ 9 * m ≤ 20 * (u a).val ∧ 20 * (u a).val ≤ 11 * m :=
  Classical.byContradiction fun h2 => h (if_neg h2)

theorem xo_spec (a : Fin (m+1)) {d : Fin (m+1)} (hd : d ∈ wd m) : (a.val : ℤ) - (xo a d).val = d.val ∨ ((xo a d).val : ℤ) - a.val = d.val := by
  have h1 := (mem_filter.1 hd).2
  unfold xo
  split
  · right; simp only [pl]; omega
  · left; simp only [mi]; omega

theorem xo_inj (a : Fin (m+1)) : Set.InjOn (xo a) (wd m) := fun d hd d' hd' h => by
  have h1 := (mem_filter.1 (mem_coe.1 hd)).2
  have h2 := (mem_filter.1 (mem_coe.1 hd')).2
  have h3 := congrArg Fin.val h
  unfold xo at h3
  apply Fin.ext
  split at h3
  · simp only [pl] at h3; omega
  · simp only [mi] at h3; omega

omit [Fintype C] in
theorem pl_inj {a : C} (h : vt θ G l u a ≠ 0) : Set.InjOn (pl (u a)) (wd m) := fun d hd d' hd' h' => by
  have h1 := (mem_filter.1 (mem_coe.1 hd)).2
  have h2 := (mem_filter.1 (mem_coe.1 hd')).2
  have h3 := congrArg Fin.val h'
  have h4 := (vt_ne h).2
  simp only [pl] at h3
  exact Fin.ext (by omega)

/-- Allowed lengths of a job. -/
def dOk (Y X : Finset (Nm m)) (c d₂ : Fin (m+1)) : Finset (Fin (m+1)) :=
  (wd m).filter fun d => ((2 : Fin 3), d) ∈ Y \ X ∧ ((1 : Fin 3), xo c d) ∈ Y \ X ∧ d.val % 2 = d₂.val % 2

/-- Allowed extra copies. -/
def aOk (u : C → Fin (m+1)) (Y X : Finset (Nm m)) (Uc : C → Prop) (c d₂ d : Fin (m+1)) (a : C) : Prop :=
  ¬ Uc a ∧ ((1 : Fin 3), pl (u a) d) ∈ Y \ X ∧ ((1 : Fin 3), mi (u a) d₂) ∈ Y \ X ∧ xo c d ≠ pl (u a) d ∧ xo c d ≠ mi (u a) d₂

def avA (u : C → Fin (m+1)) (c y d₂ d : Fin (m+1)) (a : C) : Finset ℤ :=
  {2 * (y.val : ℤ), 2 * ((xo c d).val : ℤ), 2 * ((pl (u a) d).val : ℤ), 2 * ((mi (u a) d₂).val : ℤ), 2 * (d.val : ℤ)}

/-- Targets of the first path. -/
def fA (u : C → Fin (m+1)) (l : ℕ) (lo hi Δ : ℤ) (c y d₂ d : Fin (m+1)) (a : C) : Fin (l+1) → Fin (m+1) :=
  tgOf l lo hi Δ y (xo c d) (avA u c y d₂ d a)

def avB (u : C → Fin (m+1)) (l : ℕ) (lo hi Δ : ℤ) (c y d₂ d : Fin (m+1)) (a : C) : Finset ℤ :=
  avA u c y d₂ d a ∪ ((range l).image (fun i => 2 * (ez (fA u l lo hi Δ c y d₂ d a) i : ℤ)) ∪
    (range l).image fun i => abs ((ez (fA u l lo hi Δ c y d₂ d a) (i+1) : ℤ) - ez (fA u l lo hi Δ c y d₂ d a) i))

/-- Targets of the second path. -/
def fB (u : C → Fin (m+1)) (l : ℕ) (lo hi Δ : ℤ) (c y d₂ d : Fin (m+1)) (a : C) : Fin (l+1) → Fin (m+1) :=
  tgOf l lo hi Δ (mi (u a) d₂) (pl (u a) d) (avB u l lo hi Δ c y d₂ d a)

omit [Fintype C] in
theorem card_avA (c y d₂ d : Fin (m+1)) (a : C) : (avA u c y d₂ d a).card ≤ 5 := card_le_five

omit [Fintype C] in
theorem card_avB (c y d₂ d : Fin (m+1)) (a : C) : (avB u l lo hi Δ c y d₂ d a).card ≤ 2 * l + 10 := by
  have h1 := card_avA (u:=u) c y d₂ d a
  have h2 := card_image_le (s:=range l) (f:=fun i => 2 * (ez (fA u l lo hi Δ c y d₂ d a) i : ℤ))
  have h3 := card_image_le (s:=range l) (f:=fun i => abs ((ez (fA u l lo hi Δ c y d₂ d a) (i+1) : ℤ) - ez (fA u l lo hi Δ c y d₂ d a) i))
  rw [card_range] at h2 h3
  unfold avB
  refine (card_union_le _ _).trans ?_
  have h4 := card_union_le ((range l).image (fun i => 2 * (ez (fA u l lo hi Δ c y d₂ d a) i : ℤ)))
    ((range l).image fun i => abs ((ez (fA u l lo hi Δ c y d₂ d a) (i+1) : ℤ) - ez (fA u l lo hi Δ c y d₂ d a) i))
  omega

/-- What is known about the field of paths and the available objects. -/
structure Env (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (p l r : ℕ) (ε c₀ : ℝ) (lo hi Δ : ℤ) (As Y X : Finset (Nm m)) (Uc : C → Prop)
    (c₁ c₂ τ : ℝ) : Prop where
  cen : Centres u θ G (2*l+1) p l r ε c₀
  siz : Size m l r lo hi Δ
  lp : 2*p ≤ l
  t0 : 0 ≤ τ
  sub : Y ⊆ As
  k₀ : Keeps u θ (fun j => G (0+j)) l r lo hi Δ c₁ As Y
  k₁ : Keeps u θ (fun j => G (l+j)) l r lo hi Δ c₁ As Y
  tst : ∀ x, ((1 : Fin 3), x) ∈ Y \ X → StepTest u θ G (2*l+1) X Uc τ x
  c2 : 0 < c₂
  c12 : c₂ + l * (6*τ) ≤ c₁

/-- What is known about one job. -/
structure JobOk (u : C → Fin (m+1)) (θ : C → ℝ) (G : ℕ → Finset C) (l : ℕ) (As Y X : Finset (Nm m)) (Uc : C → Prop) (τ cd ca : ℝ)
    (c y d₂ : Fin (m+1)) : Prop where
  mem : ((1 : Fin 3), y) ∈ As
  par : d₂.val % 2 = (c.val + y.val) % 2
  short : 5 * d₂.val ≤ 2 * m
  tst : StepTest u θ G (2*l+1) X Uc τ y
  dlist : cd * ((m+1 : ℕ) : ℝ) ≤ (dOk Y X c d₂).card
  alist : ∀ d ∈ dOk Y X c d₂, ca ≤ ∑ a, if aOk u Y X Uc c d₂ d a then vt θ G l u a else 0

theorem aOk_facts {As : Finset (Nm m)} {c y d₂ d : Fin (m+1)} {a : C} (hE : Env u θ G p l r ε c₀ lo hi Δ As Y X Uc c₁ c₂ τ) (hm : 1 ≤ m)
    (hpar : d₂.val % 2 = (c.val + y.val) % 2) (hsh : 5 * d₂.val ≤ 2 * m)
    (hd : d ∈ dOk Y X c d₂) (ha : vt θ G l u a ≠ 0) :
    (((u a).val : ℤ) - (pl (u a) d).val = d.val ∨ ((pl (u a) d).val : ℤ) - (u a).val = d.val) ∧
    (((u a).val : ℤ) - (mi (u a) d₂).val = d₂.val ∨ ((mi (u a) d₂).val : ℤ) - (u a).val = d₂.val) ∧ pl (u a) d ≠ mi (u a) d₂ ∧
    (fA u l lo hi Δ c y d₂ d a 0 = y ∧ fA u l lo hi Δ c y d₂ d a (Fin.last l) = xo c d ∧
      Tg (insert 0 (avA u c y d₂ d a)) lo hi Δ (fA u l lo hi Δ c y d₂ d a)) ∧
    (fB u l lo hi Δ c y d₂ d a 0 = mi (u a) d₂ ∧ fB u l lo hi Δ c y d₂ d a (Fin.last l) = pl (u a) d ∧
      Tg (insert 0 (avB u l lo hi Δ c y d₂ d a)) lo hi Δ (fB u l lo hi Δ c y d₂ d a)) := by
  obtain ⟨hdw, _, _, hdp⟩ := mem_filter.1 hd
  have h1 := (mem_filter.1 hdw).2
  have h2 := (vt_ne ha).2
  have h3 := xo_spec c hdw
  have e1 : (pl (u a) d).val = (u a).val + d.val := by simp only [pl]; omega
  have e2 : (mi (u a) d₂).val = (u a).val - d₂.val := rfl
  have h4 := card_avA (u:=u) c y d₂ d a
  refine ⟨.inr (by omega), .inl (by omega), fun h => ?_, hE.siz.tgOf (by omega) (by omega), hE.siz.tgOf (by omega) (card_avB _ _ _ _ _)⟩
  have h5 := congrArg Fin.val h
  omega

end LargeTrees.Rows
