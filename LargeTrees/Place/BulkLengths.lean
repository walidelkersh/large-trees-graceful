import LargeTrees.Place.BulkLabels

/-!
# The bulk: length loads

`Good.LD_le`, `Good.LD_ge`: the load of the length `d` is the weight at the depth `m - d` times the number of edges
corrected by the slopes (`tot`), plus the contacts of distinguished parents (`Nc`), which have full weight.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

variable {m n H w : ℕ} {Kx : Type}

/-- Disjoint events. -/
theorem prob_sum_le {B : Type} [Fintype B] (p : Law B) (f : B → ℕ) (D : Finset ℕ) :
    ∑ d ∈ D, prob p (fun X => f X = d) ≤ 1 := by
  simp only [prob_eq]
  rw [← sum_coe_sort D, ← mean_sum]
  refine (RandomTree.Colour.mono p fun x => ?_).trans (constant p 1).le
  rw [sum_coe_sort D (fun d => if f x = d then (1:ℝ) else 0), sum_ite_eq]
  split <;> norm_num

/-- Contacts of the start at `v`. -/
def Env.nbs (E : Env m H) (v : Fin (m+1)) : Finset (Fin (m+1)) := E.Y₀.filter (E.G.Adj v)

namespace Slab
variable (S : Slab m n Kx)

def lbl (w U : ℕ) (X : Fin (m+1) → Fin w) (v : Fin (m+1)) : Fin (m+1) :=
  ⟨(sd (S.tl v) (S.cl v) U + (X v).val) % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩

def elen (w U : ℕ) (X : Fin (m+1) → Fin w) (a : Sym2 (Fin (m+1))) : ℕ := partialLength (S.lbl w U X) a

/-- Weighted load of the length `d` by the inner edge `a`. -/
def ed (hw : 0 < w) (g : ℕ → ℝ) (a : Sym2 (Fin (m+1))) (d : ℕ) : ℝ :=
  ∑ U ∈ range n, g U * prob (offs (Fin (m+1)) w hw) fun X => S.elen w U X a = d

/-- Weighted load of the length `d` by a contact of `v` with the label `a`. -/
def ct (hw : 0 < w) (g : ℕ → ℝ) (v : Fin (m+1)) (a d : ℕ) : ℝ :=
  ∑ U ∈ range n, g U * cont hw (S.tl v) (S.cl v) a v d U

/-- Slopes: share of `v` in an inner edge, and contact. -/
def sv (ε₁ ε₂ : ℕ → ℝ) (v : Fin (m+1)) (d : ℕ) : ℝ :=
  (S.sl ε₁ ε₂ v ((n-d)/2) + S.sl ε₁ ε₂ v (n-(n-d)/2))/4
def sc (w : ℕ) (ε₁ ε₂ : ℕ → ℝ) (v : Fin (m+1)) (a d : ℕ) : ℝ :=
  if a + d < n then slC n w (S.sl ε₁ ε₂ v) (S.cl v) a d else 0

variable [Fintype Kx]

/-- Edges corrected by slopes, contacts of distinguished parents left out. -/
def tot (E : Env m H) (w : ℕ) (ε₁ ε₂ : ℕ → ℝ) (c : ℝ) (d : ℕ) : ℝ :=
  ∑ k, (∑ a ∈ internal E.G (S.Z k), (1 + ∑ v ∈ (S.Z k).filter (fun v => v ∈ a), S.sv ε₁ ε₂ v d + c) +
    ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, (1 + S.sc w ε₁ ε₂ v (E.f₀ y) d + c))

/-- Number of edges, contacts of distinguished parents left out. -/
def Mo (E : Env m H) : ℕ :=
  ∑ k, ((internal E.G (S.Z k)).card + ∑ v ∈ S.Z k \ E.PI, (E.nbs v).card)

/-- Number of contacts of distinguished parents. -/
def Nc (E : Env m H) : ℕ := ∑ k, ∑ v ∈ S.Z k ∩ E.PI, (E.nbs v).card

/-- Loads of the contacts of distinguished parents. -/
def pc (E : Env m H) (hw : 0 < w) (d : ℕ) : ℝ :=
  ∑ k, ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, (S.ct hw S.full v (E.f₀ y) d + S.ct hw S.rest v (E.f₀ y) d)

/-- Load at the forbidden times. -/
def lost (E : Env m H) (hw : 0 < w) (d : ℕ) : ℝ :=
  ∑ k, (∑ a ∈ internal E.G (S.Z k), ∑ U ∈ (range n).filter (Bad S.tilts S.s),
      prob (offs (Fin (m+1)) w hw) (fun X => S.elen w U X a = d) +
    ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, ∑ U ∈ (range n).filter (Bad S.tilts S.s),
      cont hw (S.tl v) (S.cl v) (E.f₀ y) v d U)

variable {S} [DecidableEq Kx] {E : Env m H} {L A J₀ s₀ : ℕ} {e : ℝ} {ε₁ ε₂ : ℕ → ℝ}

omit [DecidableEq Kx] in
theorem tot_add (c : ℝ) (d : ℕ) : S.tot E w ε₁ ε₂ c d = S.tot E w ε₁ ε₂ 0 d + S.Mo E*c := by
  unfold tot Mo
  push_cast
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [add_zero, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, add_mul, sum_mul]
  ring

omit [DecidableEq Kx] in
/-- Lost load in total. -/
theorem lost_sum (hw : 0 < w) (D : Finset ℕ) : ∑ d ∈ D, S.lost E hw d ≤ S.Mo E*(25*(4*S.s+4)) := by
  have hB : (((range n).filter (Bad S.tilts S.s)).card : ℝ) ≤ 25*(4*S.s+4) := by
    exact_mod_cast bad_card (𝒯:=S.tilts) (s:=S.s) ((card_le_three).trans (by norm_num))
  have h1 (f : ℕ → (Fin (m+1) → Fin w) → ℕ) : ∑ d ∈ D, ∑ U ∈ (range n).filter (Bad S.tilts S.s),
      prob (offs (Fin (m+1)) w hw) (fun X => f U X = d) ≤ 25*(4*S.s+4) := by
    rw [sum_comm]
    refine (sum_le_sum fun U _ => prob_sum_le _ (f U) D).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one]; exact hB
  unfold lost Mo
  push_cast
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [sum_add_distrib, add_mul]
  refine add_le_add ?_ ?_
  · rw [sum_comm]
    refine (sum_le_sum fun a _ => h1 fun U X => S.elen w U X a).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
  · rw [sum_comm, sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [sum_comm]
    refine (sum_le_sum fun y _ => h1 fun U X =>
      dst ((if S.cl v then (S.tl v).pos U else n - 1 - (S.tl v).pos U) + (X v).val) (E.f₀ y)).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.elen_eq (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {U : ℕ} (hU : U < n) (X : Fin (m+1) → Fin w)
    (u v : Fin (m+1)) : S.elen w U X s(u, v) =
      dst (sd (S.tl u) (S.cl u) U + (X u).val) (sd (S.tl v) (S.cl v) U + (X v).val) := by
  have h3 := h.hn
  have hv (v) : (S.lbl w U X v).val = sd (S.tl v) (S.cl v) U + (X v).val := by
    have h1 := sd_lt (S.tl v) (S.cl v) hU
    have h2 := (X v).isLt
    exact Nat.mod_eq_of_lt (by omega)
  show distLabel (S.lbl w U X u) (S.lbl w U X v) = _
  unfold distLabel dst
  rw [hv, hv]
  omega

/-- **Length loads of the bulk.** -/
theorem Good.LD_eq (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (d : ℕ) :
    (E.fam w (S.part E.PI)).LD h.hw (E.fam w (S.part E.PI)).new d =
      (∑ k, (∑ a ∈ internal E.G (S.Z k), S.ed h.hw S.full a d +
          ∑ v ∈ S.Z k, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d) +
        ∑ k, ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.rest v (E.f₀ y) d)/m := by
  have hz (z : Kx × Bool) (g : ℕ → ℝ) : ∑ U : Fin n, g U/m * ∑ a ∈ (E.fam w (S.part E.PI)).new z,
      prob (offs (Fin (m+1)) w h.hw) (fun X => (E.fam w (S.part E.PI)).len z U X a = d) =
      (∑ a ∈ internal E.G ((S.part E.PI).Z z), S.ed h.hw g a d +
        ∑ v ∈ (S.part E.PI).Z z, ∑ y ∈ E.nbs v, S.ct h.hw g v (E.f₀ y) d)/m := by
    simp only [mul_sum]
    rw [sum_comm, sum_new (F:=E.fam w (S.part E.PI)) (h.disj z), add_div, sum_div, sum_div]
    congr 1
    · refine sum_congr rfl fun a ha => ?_
      unfold ed
      rw [← Fin.sum_univ_eq_sum_range (fun U => g U * prob (offs (Fin (m+1)) w h.hw) fun X => S.elen w U X a = d) n,
        sum_div]
      refine sum_congr rfl fun U _ => ?_
      induction a using Sym2.inductionOn with
      | _ u v =>
        obtain ⟨_, hu, hv⟩ := Fam.mem_internal.1 ha
        have h1 (X) : (E.fam w (S.part E.PI)).len z U X s(u, v) = S.elen w U X s(u, v) := by
          rw [h.len_in hu hv, h.elen_eq U.isLt]
        simp only [h1]
        ring
    · refine sum_congr rfl fun v hv => ?_
      rw [sum_div]
      refine sum_congr rfl fun y hy => ?_
      unfold Slab.ct
      rw [← Fin.sum_univ_eq_sum_range (fun U => g U * cont h.hw (S.tl v) (S.cl v) (E.f₀ y) v d U) n, sum_div]
      refine sum_congr rfl fun U _ => ?_
      have h1 (X) : (E.fam w (S.part E.PI)).len z U X s(v, y) = _ := h.len_ct hv (mem_filter.1 hy).1
      simp only [h1]
      show g U/m * cont h.hw (S.tl v) (S.cl v) (E.f₀ y) v d U = _
      ring
  unfold Fam.LD
  rw [Fintype.sum_prod_type, add_div, sum_div, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_bool]
  refine congrArg₂ (· + ·) (hz (k, true) S.full) ((hz (k, false) S.rest).trans ?_)
  have h1 : internal E.G ((S.part E.PI).Z (k, false)) = ∅ := by
    refine eq_empty_of_forall_not_mem fun a ha => ?_
    induction a using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨h2, h3, h4⟩ := Fam.mem_internal.1 ha
      exact h.indep k u h3 v h4 h2
  rw [h1, sum_empty, zero_add]
  rfl

theorem pair_filter {A : Finset (Fin (m+1))} {u v : Fin (m+1)} (hu : u ∈ A) (hv : v ∈ A) (huv : u ≠ v)
    (g : Fin (m+1) → ℝ) : ∑ x ∈ A.filter (fun x => x ∈ s(u, v)), g x = g u + g v := by
  have h1 : A.filter (fun x => x ∈ s(u, v)) = {u, v} := by
    ext x
    rw [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
    exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
  rw [h1, sum_pair huv]

omit [Fintype Kx] [DecidableEq Kx] in
/-- An inner edge as a sliding pair. -/
theorem Good.edge (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {k : Kx} {a : Sym2 (Fin (m+1))} (ha : a ∈ internal E.G (S.Z k))
    (d : ℕ) : ∃ u v, u ≠ v ∧
      (∑ x ∈ (S.Z k).filter (fun x => x ∈ a), S.sv ε₁ ε₂ x d = slI n (S.sl ε₁ ε₂ u) (S.sl ε₁ ε₂ v) d) ∧
      ∀ U ∈ range n, prob (offs (Fin (m+1)) w h.hw) (fun X => S.elen w U X a = d) =
        inner h.hw (S.tl u) (S.tl v) u v d U := by
  have key {u v} (hu : u ∈ S.Z k) (hv : v ∈ S.Z k) (huv : u ≠ v) (cu : S.cl u = true) (cv : S.cl v = false) :
      (∑ x ∈ (S.Z k).filter (fun x => x ∈ s(u, v)), S.sv ε₁ ε₂ x d = slI n (S.sl ε₁ ε₂ u) (S.sl ε₁ ε₂ v) d) ∧
      ∀ U ∈ range n, prob (offs (Fin (m+1)) w h.hw) (fun X => S.elen w U X s(u, v) = d) =
        inner h.hw (S.tl u) (S.tl v) u v d U := by
    refine ⟨?_, fun U hU => ?_⟩
    · rw [pair_filter hu hv huv]
      unfold sv slI; ring
    · have h1 (X) := h.elen_eq (mem_range.1 hU) X u v
      simp only [h1]
      unfold Place.inner sd
      rw [cu, cv]
      rfl
  induction a using Sym2.inductionOn with
  | _ u v =>
    obtain ⟨h1, hu, hv⟩ := Fam.mem_internal.1 ha
    have h2 := h.bip k u hu v hv h1
    cases cu : S.cl u <;> cases cv : S.cl v <;> rw [cu, cv] at h2
    · exact (h2 rfl).elim
    · rw [Sym2.eq_swap]
      exact ⟨v, u, h1.ne.symm, key hv hu h1.ne.symm cv cu⟩
    · exact ⟨u, v, h1.ne, key hu hv h1.ne cu cv⟩
    · exact (h2 rfl).elim

/-- A contact at a time when the label is larger than the contact's. -/
theorem cont_win (hw : 0 < w) (T : Tilt n) (o : Bool) {a d U : ℕ} (v : Fin (m+1)) (hd : 1 ≤ d) (ha : a < sd T o U + 1) :
    cont hw T o a v d U = win 1 w (sd T o U) (a+d) := by
  show prob (offs (Fin (m+1)) w hw) (fun X => dst (sd T o U + (X v).val) a = d) = _
  rw [prob_offs hw v fun j => dst (sd T o U + j.val) a = d, win_one]
  split
  next h1 =>
    have h2 : (univ.filter fun j : Fin w => dst (sd T o U + j.val) a = d).card = 1 := by
      refine (congrArg card (?_ : _ = {(⟨a+d-sd T o U, by omega⟩ : Fin w)})).trans (card_singleton _)
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, dst]
      omega
    have h3 := congrArg (fun c : ℕ => (c:ℝ)/w) h2
    simp only [Nat.cast_one] at h3
    convert h3
  next h1 =>
    have h2 : (univ.filter fun j : Fin w => dst (sd T o U + j.val) a = d).card = 0 := by
      refine (congrArg card (?_ : _ = ∅)).trans card_empty
      refine eq_empty_of_forall_not_mem fun j hj => h1 ?_
      simp only [mem_filter, mem_univ, true_and, dst] at hj
      have := j.isLt
      omega
    have h3 := congrArg (fun c : ℕ => (c:ℝ)/w) h2
    simp only [Nat.cast_zero, zero_div] at h3
    convert h3

/-- Both weights of a distinguished parent. -/
def both (S : Slab m n Kx) (U : ℕ) : ℝ := S.full U + S.rest U

omit [Fintype Kx] [DecidableEq Kx] in
theorem both_eq (hb : S.J₁ ≤ 2*S.b) (U : ℕ) : S.both U = if S.J₁ ≤ min U (n-1-U) then 1 else 0 := by
  unfold both rest
  split
  · ring
  next h1 =>
    have h2 := wgt_le (𝒯:=S.tilts) (s:=S.s) (b:=S.b) (l:=S.l) U
    rw [prof_zero (by omega)] at h2
    rw [add_zero]
    exact le_antisymm h2 (wgt_nn _)

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.ct_both (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {k : Kx} {v y : Fin (m+1)} (hv : v ∈ S.Z k ∩ E.PI)
    (hy : y ∈ E.nbs v) {d : ℕ} (hd : 1 ≤ d) :
    S.ct h.hw S.full v (E.f₀ y) d + S.ct h.hw S.rest v (E.f₀ y) d =
      ∑ U ∈ range n, S.both U * win 1 w (sd (Tilt.flat n) (S.cl v) U) ((E.f₀ y).val + d) := by
  have hy := mem_filter.1 hy
  have hA := h.ct k v (mem_inter.1 hv).1 y hy.1 hy.2
  have c1 := h.c₁
  have c2 := h.c₂
  unfold Slab.ct
  rw [(h.flat (mem_inter.1 hv).2).1, ← sum_add_distrib]
  refine sum_congr rfl fun U hU => ?_
  rw [← add_mul]
  show S.both U * _ = _
  rw [both_eq (by omega)]
  split
  next h1 =>
    rw [cont_win h.hw _ _ _ hd]
    have := mem_range.1 hU
    unfold sd; rw [Tilt.flat_pos this]
    split <;> omega
  next h1 => rw [zero_mul, zero_mul]

omit [Fintype Kx] [DecidableEq Kx] in
theorem Good.ct_PI (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {k : Kx} {v y : Fin (m+1)} (hv : v ∈ S.Z k ∩ E.PI)
    (hy : y ∈ E.nbs v) {d : ℕ} (hd : 1 ≤ d) :
    S.ct h.hw S.full v (E.f₀ y) d + S.ct h.hw S.rest v (E.f₀ y) d ≤ 1 ∧
    (S.J₁ + w ≤ d → d + S.J₁ + A + w < n →
      1 ≤ S.ct h.hw S.full v (E.f₀ y) d + S.ct h.hw S.rest v (E.f₀ y) d) := by
  have hy' := mem_filter.1 hy
  have hA := h.ct k v (mem_inter.1 hv).1 y hy'.1 hy'.2
  have c2 := h.c₂
  have hw' : (0:ℝ) < w := by exact_mod_cast h.hw
  rw [h.ct_both hv hy hd]
  refine ⟨flat_le h.hw _ _ fun U => both_le U, fun h1 h2 => ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, x = (E.f₀ y).val + d := ⟨_, rfl⟩
  rw [← hx]
  have h3 : ∑ U ∈ range n, S.both U * win 1 w (sd (Tilt.flat n) (S.cl v) U) x =
      ∑ U ∈ range n, win 1 w (sd (Tilt.flat n) (S.cl v) U) x := by
    refine sum_congr rfl fun U hU => ?_
    have hU := mem_range.1 hU
    by_cases h4 : win 1 w (sd (Tilt.flat n) (S.cl v) U) x = 0
    · rw [h4, mul_zero]
    · rw [win_one] at h4
      have h5 := Classical.byContradiction fun h5 => h4 (if_neg h5)
      unfold sd at h5
      rw [Tilt.flat_pos hU] at h5
      rw [both_eq (by omega), if_pos, one_mul]
      cases hc : S.cl v <;> rw [hc] at h5
      · simp only [Bool.false_eq_true, if_false] at h5; omega
      · simp only [if_true] at h5; omega
  rw [h3]
  have gf (a) : ((Tilt.flat n).g a) = a := rfl
  cases hc : S.cl v
  · have h4 := label_right (T:=Tilt.flat n) (show x < n by omega) (show w ≤ x + 1 by omega)
    refine le_trans (le_of_eq ?_) (le_of_eq h4.symm)
    rw [gf, gf]; push_cast
    rw [add_sub_cancel_left, div_self hw'.ne']
  · have h4 := label_left (T:=Tilt.flat n) (show x < n by omega) (show w ≤ x + 1 by omega)
    refine le_trans (le_of_eq ?_) (le_of_eq h4.symm)
    rw [gf, gf, Nat.cast_sub (by omega), sub_sub_cancel, div_self hw'.ne']

/-- **Upper bound for the length loads.** -/
theorem Good.LD_le (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hwn : 1000*w^2 ≤ n) (hw3 : 100 ≤ w) {d : ℕ} (hd : 1 ≤ d)
    (hdm : d ≤ m) : (E.fam w (S.part E.PI)).LD h.hw (E.fam w (S.part E.PI)).new d ≤
      ((prof S.b S.l (m-d) + 3/S.l) * S.tot E w ε₁ ε₂ (40/w + 200*e^2) d + S.pc E h.hw d)/m := by
  have hb : 2*A + 4*w + 20 ≤ S.b := by have := h.c₂; omega
  have hp : 0 ≤ prof S.b S.l (m-d) + 3/S.l := add_nonneg (prof_nn _ _ _) (by positivity)
  have he0 : 0 ≤ e := (abs_nonneg _).trans (h.sl₁.bound 0 (Nat.zero_le _))
  rw [h.LD_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold tot pc
  rw [mul_sum]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h1 : ∑ a ∈ internal E.G (S.Z k), S.ed h.hw S.full a d ≤ (prof S.b S.l (m-d) + 3/S.l) *
      ∑ a ∈ internal E.G (S.Z k), (1 + ∑ v ∈ (S.Z k).filter (fun v => v ∈ a), S.sv ε₁ ε₂ v d + (40/w + 200*e^2)) := by
    rw [mul_sum]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨u, v, huv, h2, h3⟩ := h.edge ha d
    rw [h2]
    refine le_trans (le_of_eq (sum_congr rfl fun U hU => by rw [h3 U hU])) ?_
    exact inner_le h.hw (𝒯:=S.tilts) (s:=S.s) (h.slope u) (h.slope v) h.he hwn h.l0 hb h.c₃ h.hn hw3 huv hd hdm
  have h2 (v : Fin (m+1)) (hv : v ∈ S.Z k) (y : Fin (m+1)) (hy : y ∈ E.nbs v) :
      S.ct h.hw S.full v (E.f₀ y) d ≤ (prof S.b S.l (m-d) + 3/S.l) *
        (1 + S.sc w ε₁ ε₂ v (E.f₀ y) d + (40/w + 200*e^2)) := by
    have hy := mem_filter.1 hy
    have hA := h.ct k v hv y hy.1 hy.2
    refine (cont_le h.hw (𝒯:=S.tilts) (s:=S.s) (a:=(E.f₀ y).val) (h.slope v) h.he hwn h.l0 (by omega) h.c₃ h.hn hw3
      (S.cl v) v hdm).trans ?_
    by_cases h3 : (E.f₀ y).val + d < n
    · have h4 := (abs_le.1 (slC_abs (w:=w) (h.slope v) (S.cl v) h3)).1
      have h5 : 0 ≤ 1 + slC n w (S.sl ε₁ ε₂ v) (S.cl v) (E.f₀ y) d + (40/w + 200*e^2) := by
        linarith only [h4, h.he, err_nn (w:=w) (e:=e)]
      unfold sc; rw [if_pos h3]
      split
      exacts [le_rfl, mul_nonneg hp h5]
    · rw [if_neg fun h4 => h3 h4.1]
      unfold sc; rw [if_neg h3]
      exact mul_nonneg hp (by linarith only [err_nn (w:=w) (e:=e)])
  have h3 : ∑ v ∈ S.Z k, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d =
      ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d +
        ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d := by
    rw [← sum_sdiff (inter_subset_left : S.Z k ∩ E.PI ⊆ S.Z k), sdiff_inter_self_left]
  have h4 : ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d ≤ (prof S.b S.l (m-d) + 3/S.l) *
      ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, (1 + S.sc w ε₁ ε₂ v (E.f₀ y) d + (40/w + 200*e^2)) := by
    rw [mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [mul_sum]
    exact sum_le_sum fun y hy => h2 v (mem_sdiff.1 hv).1 y hy
  have h5 : ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d +
      ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.rest v (E.f₀ y) d ≤
        ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, (S.ct h.hw S.full v (E.f₀ y) d + S.ct h.hw S.rest v (E.f₀ y) d) := by
    simp only [sum_add_distrib]; exact le_rfl
  rw [h3, mul_add]
  linarith only [h1, h4, h5]

/-- **Lower bound for the length loads.** -/
theorem Good.LD_ge (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hwn : 1000*w^2 ≤ n) (hw3 : 100 ≤ w) {d : ℕ}
    (hd : 2^(S.l+2)*S.b ≤ d) (hdm : d ≤ m) :
    ((prof S.b S.l (m-d) - 3/S.l) * S.tot E w ε₁ ε₂ (-(40/w + 200*e^2)) d - S.lost E h.hw d + S.pc E h.hw d)/m ≤
      (E.fam w (S.part E.PI)).LD h.hw (E.fam w (S.part E.PI)).new d := by
  have hb : 2*A + 4*w + 20 ≤ S.b := by have := h.c₂; omega
  have hd4 : 4*S.b ≤ d := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) hd
    rw [pow_add]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hd1 : 1 ≤ d := by omega
  rw [h.LD_eq]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hN : S.pc E h.hw d = ∑ k, (∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d +
      ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.rest v (E.f₀ y) d) := by
    unfold pc; simp only [sum_add_distrib]
  rw [hN]
  unfold tot lost
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have h1 : (prof S.b S.l (m-d) - 3/S.l) *
      ∑ a ∈ internal E.G (S.Z k), (1 + ∑ v ∈ (S.Z k).filter (fun v => v ∈ a), S.sv ε₁ ε₂ v d + -(40/w + 200*e^2)) -
      ∑ a ∈ internal E.G (S.Z k), ∑ U ∈ (range n).filter (Bad S.tilts S.s),
        prob (offs (Fin (m+1)) w h.hw) (fun X => S.elen w U X a = d) ≤
      ∑ a ∈ internal E.G (S.Z k), S.ed h.hw S.full a d := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    obtain ⟨u, v, huv, h2, h3⟩ := h.edge ha d
    have h4 := inner_ge h.hw (𝒯:=S.tilts) (s:=S.s) (h.slope u) (h.slope v) h.he hwn h.l0 hb h.hn hw3 huv hd1 hdm
    have h5 : S.ed h.hw S.full a d = ∑ U ∈ range n, wgt S.tilts S.s S.b S.l U * inner h.hw (S.tl u) (S.tl v) u v d U :=
      sum_congr rfl fun U hU => by rw [h3 U hU]; rfl
    have h6 : ∑ U ∈ (range n).filter (Bad S.tilts S.s),
        prob (offs (Fin (m+1)) w h.hw) (fun X => S.elen w U X a = d) =
        ∑ U ∈ (range n).filter (Bad S.tilts S.s), inner h.hw (S.tl u) (S.tl v) u v d U :=
      sum_congr rfl fun U hU => h3 U (mem_filter.1 hU).1
    rw [h2, h5, h6, ← sub_eq_add_neg]
    exact h4
  have h2 : (prof S.b S.l (m-d) - 3/S.l) *
      ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, (1 + S.sc w ε₁ ε₂ v (E.f₀ y) d + -(40/w + 200*e^2)) -
      ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, ∑ U ∈ (range n).filter (Bad S.tilts S.s),
        cont h.hw (S.tl v) (S.cl v) (E.f₀ y) v d U ≤
      ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun v hv => ?_
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun y hy => ?_
    have hy := mem_filter.1 hy
    have hA := h.ct k v (mem_sdiff.1 hv).1 y hy.1 hy.2
    have h3 := cont_ge h.hw (𝒯:=S.tilts) (s:=S.s) (a:=(E.f₀ y).val) (h.slope v) h.he hwn h.l0 (by omega) h.c₃ h.hn hw3
      (S.cl v) v hdm hd
    rw [← sub_eq_add_neg]
    exact h3
  have h3 : ∑ v ∈ S.Z k, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d =
      ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d +
        ∑ v ∈ S.Z k ∩ E.PI, ∑ y ∈ E.nbs v, S.ct h.hw S.full v (E.f₀ y) d := by
    rw [← sum_sdiff (inter_subset_left : S.Z k ∩ E.PI ⊆ S.Z k), sdiff_inter_self_left]
  rw [h3, mul_add]
  linarith only [h1, h2]

omit [DecidableEq Kx] in
/-- Contacts of distinguished parents have full weight. -/
theorem Good.pc_bd (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) {d : ℕ} (hd : 1 ≤ d) :
    0 ≤ S.pc E h.hw d ∧ S.pc E h.hw d ≤ S.Nc E ∧
      (S.J₁ + w ≤ d → d + S.J₁ + A + w < n → (S.Nc E : ℝ) ≤ S.pc E h.hw d) := by
  have hN : (S.Nc E : ℝ) = ∑ k, ∑ v ∈ S.Z k ∩ E.PI, ∑ _y ∈ E.nbs v, (1:ℝ) := by
    unfold Nc; push_cast
    simp only [sum_const, nsmul_eq_mul, mul_one]
  rw [hN]
  unfold pc
  refine ⟨sum_nonneg fun k _ => sum_nonneg fun v hv => sum_nonneg fun y hy => ?_,
    sum_le_sum fun k _ => sum_le_sum fun v hv => sum_le_sum fun y hy => (h.ct_PI hv hy hd).1,
    fun h1 h2 => sum_le_sum fun k _ => sum_le_sum fun v hv => sum_le_sum fun y hy => (h.ct_PI hv hy hd).2 h1 h2⟩
  rw [h.ct_both hv hy hd]
  exact sum_nonneg fun U _ => mul_nonneg (add_nonneg (full_nn _) (rest_nn _)) (win_nn _ _ _ _)

end Slab
end LargeTrees.Place
