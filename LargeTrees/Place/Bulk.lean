import LargeTrees.Place.Join
import LargeTrees.Place.WeightedLoads

/-!
# The bulk

Each component `Z k` slides through all positions with the slowly growing weight; its distinguished parents also slide
alone with the remaining weight. Vertices of `D` are tilted by `T`, their partners by `T.partner`.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m n H w : ℕ} {I ι Kx : Type}

/-- Position of a vertex of the class `o` at the time `U`. -/
def sd (T : Tilt n) (o : Bool) (U : ℕ) : ℕ := if o then T.pos U else n - 1 - T.pos U

/-- New edges: inner edges and contacts. -/
theorem sum_new {M : Type} [AddCommMonoid M] [Fintype ι] [DecidableEq ι] {F : Fam m H n w I ι} {i : I}
    (hd : Disjoint (F.Z i) F.Y₀) (f : Sym2 (Fin (m+1)) → M) :
    ∑ a ∈ F.new i, f a =
      ∑ a ∈ internal F.G (F.Z i), f a + ∑ v ∈ F.Z i, ∑ y ∈ F.Y₀.filter (F.G.Adj v), f s(v, y) := by
  have hd {u} (h1 : u ∈ F.Z i) (h2 : u ∈ F.Y₀) : False := disjoint_left.1 hd h1 h2
  let P := (F.Z i ×ˢ F.Y₀).filter fun z => F.G.Adj z.1 z.2
  have h1 : F.new i = internal F.G (F.Z i) ∪ P.image fun z => s(z.1, z.2) := by
    ext a
    constructor
    · intro ha
      obtain ⟨v, hv, u, rfl, h2, h3⟩ := Fam.new_ends ha
      rcases h3 with h3 | h3
      · exact mem_union_left _ (Fam.mem_internal.2 ⟨h2, hv, h3⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(v, u), mem_filter.2 ⟨mem_product.2 ⟨hv, h3⟩, h2⟩, rfl⟩)
    · intro ha
      rcases mem_union.1 ha with ha | ha
      · induction a using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨h2, h3, h4⟩ := Fam.mem_internal.1 ha
          exact mem_sdiff.2 ⟨Fam.mem_internal.2 ⟨h2, mem_union_right _ h3, mem_union_right _ h4⟩,
            fun h5 => hd h3 (Fam.mem_internal.1 h5).2.1⟩
      · obtain ⟨⟨v, y⟩, h2, rfl⟩ := mem_image.1 ha
        obtain ⟨h2, h3⟩ := mem_filter.1 h2
        obtain ⟨h4, h5⟩ := mem_product.1 h2
        exact mem_sdiff.2 ⟨Fam.mem_internal.2 ⟨h3, mem_union_right _ h4, mem_union_left _ h5⟩,
          fun h6 => hd h4 (Fam.mem_internal.1 h6).2.1⟩
  rw [h1, sum_union, sum_image]
  · congr 1
    rw [sum_filter, sum_product]
    exact sum_congr rfl fun v _ => (sum_filter _ _).symm
  · rintro ⟨v, y⟩ h2 ⟨v', y'⟩ h3 h4
    have h2 := mem_product.1 (mem_filter.1 h2).1
    have h3 := mem_product.1 (mem_filter.1 h3).1
    rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact Prod.ext h5 h6
    · exact (hd h2.1 (by rw [show v = y' from h5]; exact h3.2)).elim
  · refine disjoint_left.2 fun a h2 h3 => ?_
    obtain ⟨⟨v, y⟩, h4, rfl⟩ := mem_image.1 h3
    exact hd (Fam.mem_internal.1 h2).2.2 (mem_product.1 (mem_filter.1 h4).1).2

/-- Conditions on the start. -/
structure Env.Good (E : Env m H) (J₀ s₀ : ℕ) : Prop where
  base : Valid E.G E.Y₀ E.f₀
  sub₀ : E.Y₀ ⊆ E.Λᶜ
  zero : ∃ v ∈ E.Y₀, (E.f₀ v).val = 0
  par₀ : ∀ v ∈ E.Λ, E.par v ∉ E.Y₀
  lab : ∀ y ∈ E.Y₀, (E.f₀ y).val < J₀ ∨ m < (E.f₀ y).val + J₀
  len : ∀ d ∈ lengths E.G E.Y₀ E.f₀, d ≤ s₀ ∨ m < d + J₀

/-- The contact at `y` is paid by the token of `v`. -/
def Env.cov (E : Env m H) (v y : Fin (m+1)) : Prop := y ∈ E.Y₀ ∧
  ((v ∈ E.Λ.image E.par ∧ E.C.dep = true ∧ (E.f₀ y).val = 0) ∨
    (v ∉ E.Λ.image E.par ∧ ∃ j, E.ct v = some j ∧ (E.f₀ y).val = E.C.a j))

/-- Components with classes, tilted pairs and weights. -/
structure Slab (m n : ℕ) (Kx : Type) where
  Z : Kx → Finset (Fin (m+1))
  cl : Fin (m+1) → Bool
  D : Finset (Fin (m+1))
  μ : Fin (m+1) → Fin (m+1)
  T : Tilt n
  s : ℕ
  b : ℕ
  l : ℕ
  J₁ : ℕ

namespace Slab
variable (S : Slab m n Kx)

def tl (v : Fin (m+1)) : Tilt n :=
  if v ∈ S.D then S.T else if v ∈ S.D.image S.μ then S.T.partner else Tilt.flat n

def tilts : Finset (Tilt n) := {S.T, S.T.partner, Tilt.flat n}

/-- Weight of the full component. -/
def full (U : ℕ) : ℝ := wgt S.tilts S.s S.b S.l U

/-- Weight of its distinguished parents alone. -/
def rest (U : ℕ) : ℝ := if S.J₁ ≤ min U (n-1-U) then 1 - S.full U else 0

def part (Q : Finset (Fin (m+1))) : Part m n (Kx × Bool) Kx where
  Z z := if z.2 then S.Z z.1 else S.Z z.1 ∩ Q
  P _ U v := sd (S.tl v) (S.cl v) U
  φ z U := (if z.2 then S.full U else S.rest U)/m
  κ := Prod.fst
  step _ := 1

/-- Structural conditions. -/
structure Good (E : Env m H) (w L A J₀ s₀ : ℕ) (e : ℝ) (ε₁ ε₂ : ℕ → ℝ) : Prop where
  hw : 0 < w
  hn : m + 2 = n + w
  sub : ∀ k, S.Z k ⊆ E.Λᶜ
  out : ∀ k, Disjoint (S.Z k) E.Y₀
  sep : ∀ k k', k ≠ k' → Disjoint (S.Z k) (S.Z k') ∧ ∀ u ∈ S.Z k, ∀ v ∈ S.Z k', ¬ E.G.Adj u v
  size : ∀ k, (S.Z k).card ≤ L
  bip : ∀ k, ∀ u ∈ S.Z k, ∀ v ∈ S.Z k, E.G.Adj u v → S.cl u ≠ S.cl v
  indep : ∀ k, ∀ u ∈ S.Z k ∩ E.PI, ∀ v ∈ S.Z k ∩ E.PI, ¬ E.G.Adj u v
  one : ∀ k, ∀ v ∈ S.Z k, ∀ y ∈ E.Y₀, ∀ y' ∈ E.Y₀, E.G.Adj v y → E.G.Adj v y' → y = y'
  ct : ∀ k, ∀ v ∈ S.Z k, ∀ y ∈ E.Y₀, E.G.Adj v y → (E.f₀ y).val ≤ A
  gap : ∀ k, ∀ v ∈ S.Z k, ∀ y ∈ E.Y₀, E.G.Adj v y → ¬ E.cov v y → E.C.B ≤ (E.f₀ y).val
  tD : ∀ v ∈ S.D, S.cl v = true ∧ v ∉ E.PI ∧ S.μ v ∉ S.D ∧ S.cl (S.μ v) = false ∧ S.μ v ∉ E.PI ∧
    ∀ k, v ∈ S.Z k ↔ S.μ v ∈ S.Z k
  inj : Set.InjOn S.μ S.D
  sl₁ : Slope S.T ε₁ e
  sl₂ : Slope S.T.partner ε₂ e
  he : e ≤ 1/100
  l0 : 0 < S.l
  c₁ : J₀ + A + s₀ + w + 3 ≤ S.J₁
  c₂ : S.J₁ + 2*A + 4*w + 20 ≤ S.b
  c₃ : 4*S.b ≤ n
  c₄ : s₀ + w ≤ S.s

variable {S} [Fintype Kx] [DecidableEq Kx] {E : Env m H} {L A J₀ s₀ : ℕ} {e : ℝ} {ε₁ ε₂ : ℕ → ℝ}

omit [Fintype Kx] [DecidableEq Kx] in
theorem full_nn (U : ℕ) : 0 ≤ S.full U := wgt_nn U
omit [Fintype Kx] [DecidableEq Kx] in
theorem full_le (U : ℕ) : S.full U ≤ 1 := wgt_le_one U
omit [Fintype Kx] [DecidableEq Kx] in
theorem rest_nn (U : ℕ) : 0 ≤ S.rest U := by
  unfold rest; split
  exacts [sub_nonneg.2 (full_le U), le_rfl]
omit [Fintype Kx] [DecidableEq Kx] in
theorem rest_le (U : ℕ) : S.rest U ≤ 1 := by
  unfold rest; split
  exacts [sub_le_self _ (full_nn U), zero_le_one]
omit [Fintype Kx] [DecidableEq Kx] in
theorem tl_mem (v : Fin (m+1)) : S.tl v ∈ S.tilts := by
  unfold tl tilts; split
  · simp
  · split <;> simp

/-- Slope of a vertex. -/
def sl (S : Slab m n Kx) (ε₁ ε₂ : ℕ → ℝ) (v : Fin (m+1)) : ℕ → ℝ :=
  if v ∈ S.D then ε₁ else if v ∈ S.D.image S.μ then ε₂ else fun _ => 0

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.slope (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (v : Fin (m+1)) : Slope (S.tl v) (S.sl ε₁ ε₂ v) e := by
  unfold tl sl; split
  · exact h.sl₁
  · split
    · exact h.sl₂
    · exact flat_slope ((abs_nonneg _).trans (h.sl₁.bound 0 (Nat.zero_le _)))

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.flat (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {v : Fin (m+1)} (hv : v ∈ E.PI) :
    S.tl v = Tilt.flat n ∧ S.sl ε₁ ε₂ v = fun _ => 0 := by
  have h1 : v ∉ S.D := fun h1 => (h.tD v h1).2.1 hv
  have h2 : v ∉ S.D.image S.μ := fun h2 => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h2
    exact (h.tD u hu).2.2.2.2.1 hv
  unfold tl sl
  exact ⟨by rw [if_neg h1, if_neg h2], by rw [if_neg h1, if_neg h2]⟩

omit [Fintype Kx] [DecidableEq Kx] in
theorem part_sub {z : Kx × Bool} {v : Fin (m+1)} (hv : v ∈ (S.part E.PI).Z z) :
    v ∈ S.Z z.1 ∧ (z.2 = false → v ∈ E.PI) := by
  rcases z with ⟨k, _ | _⟩
  · exact ⟨(mem_inter.1 hv).1, fun _ => (mem_inter.1 hv).2⟩
  · exact ⟨hv, fun h => by cases h⟩

theorem sd_lt (T : Tilt n) (o : Bool) {U : ℕ} (hU : U < n) : sd T o U < n := by
  have := T.pos_lt hU
  unfold sd; split <;> omega

omit [Fintype Kx] [DecidableEq Kx] in
/-- All labels of the bulk stay away from the ends. -/
theorem Good.away (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {z : Kx × Bool} {U : Fin n}
    (hφ : (S.part E.PI).φ z U ≠ 0) {v : Fin (m+1)} (hv : v ∈ (S.part E.PI).Z z) :
    S.J₁ ≤ sd (S.tl v) (S.cl v) U ∧ sd (S.tl v) (S.cl v) U + S.J₁ + 1 ≤ n := by
  obtain ⟨h1, h2⟩ := part_sub hv
  have hU := U.isLt
  have b1 := h.c₂
  have h3 : (if z.2 then S.full U else S.rest U) ≠ 0 := fun h3 => hφ (by
    show (if z.2 then S.full U else S.rest U)/(m:ℝ) = 0
    rw [h3, zero_div])
  rcases hz : z.2 with _ | _
  · rw [hz] at h3
    have h4 : S.J₁ ≤ min U.val (n-1-U) := by
      by_contra h4
      exact h3 (if_neg h4)
    rw [(h.flat (h2 hz)).1]
    unfold sd; rw [Tilt.flat_pos hU]
    split <;> omega
  · rw [hz] at h3
    have h4 : 2*S.b ≤ min U.val (n-1-U) := by
      by_contra h4
      have h5 := wgt_le (𝒯:=S.tilts) (s:=S.s) (b:=S.b) (l:=S.l) U
      rw [prof_zero (by omega)] at h5
      exact h3 (le_antisymm h5 (wgt_nn _))
    have h5 := (h.slope v).pos_rel h.he hU
    unfold sd; split <;> omega

omit [Fintype Kx] [DecidableEq Kx] in
/-- No inner edge of a component with positive weight is short. -/
theorem Good.long {U : ℕ} (hφ : S.full U ≠ 0) (u v : Fin (m+1)) :
    S.s < dst ((S.tl u).pos U + (S.tl v).pos U) (n-1) := by
  by_contra h1
  exact hφ (if_pos ⟨_, tl_mem u, _, tl_mem v, not_lt.1 h1⟩)

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.lb (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (z : Kx × Bool) (U : Fin n) (X : Fin (m+1) → Fin w)
    (v : Fin (m+1)) : ((E.fam w (S.part E.PI)).lb z U X v).val = sd (S.tl v) (S.cl v) U + (X v).val := by
  have h1 := sd_lt (S.tl v) (S.cl v) U.isLt
  have h2 := (X v).isLt
  have h3 := h.hn
  show (sd (S.tl v) (S.cl v) U + 1*(X v).val) % (m+1) = _
  rw [one_mul]
  exact Nat.mod_eq_of_lt (by omega)

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.disj (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (z : Kx × Bool) : Disjoint ((S.part E.PI).Z z) E.Y₀ :=
  disjoint_left.2 fun _ hv hy => disjoint_left.1 (h.out z.1) (part_sub hv).1 hy

omit [Fintype Kx] [DecidableEq Kx] in
/-- Length of an inner edge. -/
theorem Good.len_in (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {z : Kx × Bool} {U : Fin n} {X : Fin (m+1) → Fin w}
    {u v : Fin (m+1)} (hu : u ∈ (S.part E.PI).Z z) (hv : v ∈ (S.part E.PI).Z z) :
    (E.fam w (S.part E.PI)).len z U X s(u, v) =
      dst (sd (S.tl u) (S.cl u) U + (X u).val) (sd (S.tl v) (S.cl v) U + (X v).val) := by
  show distLabel (over E.f₀ ((S.part E.PI).Z z) ((E.fam w (S.part E.PI)).lb z U X) u)
    (over E.f₀ ((S.part E.PI).Z z) ((E.fam w (S.part E.PI)).lb z U X) v) = _
  unfold over
  rw [if_pos hu, if_pos hv]
  unfold distLabel dst
  rw [h.lb, h.lb]
  omega

omit [Fintype Kx] [DecidableEq Kx] in
/-- Length of a contact. -/
theorem Good.len_ct (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {z : Kx × Bool} {U : Fin n} {X : Fin (m+1) → Fin w}
    {v y : Fin (m+1)} (hv : v ∈ (S.part E.PI).Z z) (hy : y ∈ E.Y₀) :
    (E.fam w (S.part E.PI)).len z U X s(v, y) = dst (sd (S.tl v) (S.cl v) U + (X v).val) (E.f₀ y).val := by
  have h1 : y ∉ (S.part E.PI).Z z := fun h1 => disjoint_left.1 (h.disj z) h1 hy
  show distLabel (over E.f₀ ((S.part E.PI).Z z) ((E.fam w (S.part E.PI)).lb z U X) v)
    (over E.f₀ ((S.part E.PI).Z z) ((E.fam w (S.part E.PI)).lb z U X) y) = _
  unfold over
  rw [if_pos hv, if_neg h1]
  unfold distLabel dst
  rw [h.lb]
  omega

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.full_of_inner (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {z : Kx × Bool} {u v : Fin (m+1)}
    (hu : u ∈ (S.part E.PI).Z z) (hv : v ∈ (S.part E.PI).Z z) (ha : E.G.Adj u v) : z.2 = true := by
  rcases hz : z.2 with _ | _
  · have h1 := part_sub hu
    have h2 := part_sub hv
    exact (h.indep z.1 u (mem_inter.2 ⟨h1.1, h1.2 hz⟩) v (mem_inter.2 ⟨h2.1, h2.2 hz⟩) ha).elim
  · rfl

/-- **The bulk satisfies the structural conditions.** -/
theorem Good.fit (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hE : E.Good J₀ s₀) :
    (E.fam w (S.part E.PI)).Fit ((L+1)^2) where
  base := hE.base
  sub₀ := hE.sub₀
  zero := hE.zero
  par₀ := hE.par₀
  sub z v hv := h.sub z.1 (part_sub hv).1
  out := h.disj
  rk z := by
    have h1 : ((S.part E.PI).Z z).card ≤ L :=
      (card_le_card fun v hv => (part_sub hv).1).trans (h.size z.1)
    have h2 : ((E.fam w (S.part E.PI)).new z).card ≤ L*L + L := by
      have h3 := sum_new (F:=E.fam w (S.part E.PI)) (i:=z) (h.disj z) (fun _ => 1)
      rw [← card_eq_sum_ones, ← card_eq_sum_ones] at h3
      rw [h3]
      refine Nat.add_le_add ?_ ?_
      · have h4 : internal E.G ((S.part E.PI).Z z) ⊆
            ((S.part E.PI).Z z ×ˢ (S.part E.PI).Z z).image fun q => s(q.1, q.2) := by
          intro a ha
          induction a using Sym2.inductionOn with
          | _ u v =>
            obtain ⟨_, h5, h6⟩ := Fam.mem_internal.1 ha
            exact mem_image.2 ⟨(u, v), mem_product.2 ⟨h5, h6⟩, rfl⟩
        refine (card_le_card h4).trans (card_image_le.trans ?_)
        rw [card_product]
        exact Nat.mul_le_mul h1 h1
      · refine (sum_le_card_nsmul _ _ 1 fun v hv => ?_).trans (by rw [smul_eq_mul, mul_one]; exact h1)
        rw [← card_eq_sum_ones]
        refine card_le_one.2 fun y hy y' hy' => ?_
        have h5 := mem_filter.1 hy
        have h6 := mem_filter.1 hy'
        exact h.one z.1 v (part_sub hv).1 y h5.1 y' h6.1 h5.2 h6.2
    unfold Fam.atoms
    rw [card_disjSum]
    have h3 : ((E.fam w (S.part E.PI)).free z).card ≤ _ := card_le_card (filter_subset _ _)
    have h4 : (L+1)^2 = L*L + 2*L + 1 := by ring
    have h1 : ((E.fam w (S.part E.PI)).Z z).card ≤ L := h1
    omega
  stp z := ⟨le_rfl, by
    show 1 ≤ (L+1)^2
    exact Nat.one_le_pow _ _ (Nat.succ_pos L)⟩
  one z v hv y hy y' hy' := h.one z.1 v (part_sub hv).1 y hy y' hy'
  fit z U _ v _ := by
    have h1 := sd_lt (S.tl v) (S.cl v) U.isLt
    have h2 := h.hn
    show sd (S.tl v) (S.cl v) U + 1*w ≤ m + 1
    omega
  awayL z U hφ X v hv hy := by
    obtain ⟨y, hy, h1⟩ := mem_image.1 hy
    have h2 := h.away hφ hv
    have h3 : (E.f₀ y).val = ((E.fam w (S.part E.PI)).lb z U X v).val := congrArg Fin.val h1
    rw [h.lb] at h3
    have h4 := hE.lab y hy
    have := (X v).isLt; have := h.hn; have := h.c₁
    omega
  awayD z U hφ X a ha hl := by
    obtain ⟨v, hv, u, rfl, hadj, hu⟩ := Fam.new_ends ha
    have hn := h.hn
    have c1 := h.c₁
    have c4 := h.c₄
    have r1 := h.away hφ hv
    have x1 := (X v).isLt
    rcases hu with hu | hu
    · have r2 := h.away hφ hu
      have x2 := (X u).isLt
      rw [h.len_in hv hu] at hl
      have hz := h.full_of_inner hv hu hadj
      have h5 := Slab.Good.long (U:=U.val) (fun h5 => hφ (by
        show (if z.2 then S.full U else S.rest U)/(m:ℝ) = 0
        rw [hz, if_pos rfl, h5, zero_div])) v u
      have h6 := h.bip z.1 v (part_sub hv).1 u (part_sub hu).1 hadj
      have p1 := (S.tl v).pos_lt U.isLt
      have p2 := (S.tl u).pos_lt U.isLt
      have h7 := hE.len _ hl
      unfold dst at h5 h7
      unfold sd at r1 r2 h7
      cases hc : S.cl v <;> cases hc' : S.cl u <;> rw [hc, hc'] at h6 <;>
        simp only [hc, hc', if_true, Bool.false_eq_true, if_false] at r1 r2 h7
      · exact h6 rfl
      · omega
      · omega
      · exact h6 rfl
    · rw [h.len_ct hv hu] at hl
      have h5 := h.ct z.1 v (part_sub hv).1 u hu hadj
      have h7 := hE.len _ hl
      unfold dst at h7
      omega
  gap z U hφ X v hv y hy ha := by
    obtain ⟨h1, h2⟩ := mem_filter.1 ha
    have hadj := (Fam.mem_internal.1 (mem_sdiff.1 h1).1).1
    have h3 := h.gap z.1 v (part_sub hv).1 y hy hadj fun h3 => h2 ⟨v, hv, y, rfl, h3⟩
    have h4 := h.ct z.1 v (part_sub hv).1 y hy hadj
    have r1 := h.away hφ hv
    have c1 := h.c₁
    rw [h.lb, h.len_ct hv hy]
    intro h5
    have h6 : dst (sd (S.tl v) (S.cl v) U + (X v).val) (E.f₀ y).val + E.C.B ≤
        sd (S.tl v) (S.cl v) U + (X v).val := by unfold dst; omega
    have h7 := Nat.div_le_div_right (c:=E.C.B) h6
    rw [Nat.add_div_right _ E.C.B0] at h7
    have h5 : (sd (S.tl v) (S.cl v) U + (X v).val) / E.C.B =
      dst (sd (S.tl v) (S.cl v) U + (X v).val) (E.f₀ y).val / E.C.B := h5
    omega
  sep z z' hne := by
    have h1 := h.sep z.1 z'.1 hne
    exact ⟨disjoint_left.2 fun v hv hv' => disjoint_left.1 h1.1 (part_sub hv).1 (part_sub hv').1,
      fun u hu v hv => h1.2 u (part_sub hu).1 v (part_sub hv).1⟩
  nn z U := by
    refine div_nonneg ?_ (Nat.cast_nonneg _)
    split
    exacts [full_nn _, rest_nn _]

end Slab
end LargeTrees.Place
