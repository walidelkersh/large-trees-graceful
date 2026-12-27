import LargeTrees.LongChains.Deficits.FreshPaths
import LargeTrees.LongChains.Rows.BlockPatternLoads
import LargeTrees.LongChains.Tilts.Marginals
import LargeTrees.Rows.Medium.Concentration

/-!
# Classes 3/4: random patterns of the main components

A component gets a random base `k`, a fair orientation, a noise for every tilted vertex and a free block for every global mark. Kinds of vertices:
`0` ordinary, `1` leaf (tilted inwards), `2` connector (tilted outwards), `3` global mark, `4`, `5` hub children with labels moved up or down (Class 4). This file computes the block of one vertex and the block
difference of one edge.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Function RandomTree.Colour
open scoped Classical

/-- Base weights: a symmetric probability vector on `0 .. 2N-2`. -/
structure BaseW (N : ℕ) (w : ℕ → ℝ) : Prop where
  nn : ∀ k, 0 ≤ w k
  one : ∑ k ∈ range (2*N-1), w k = 1
  sym : ∀ k ≤ 2*N-2, w (2*N-2-k) = w k
  top : w (2*N-1) = 0

/-- Which displacement a kind uses: `4` and `5` (tilted hub children) the even one. -/
def kc (κ : ℕ) : Bool := decide (3 < κ)
/-- Direction of the displacement of the depth. For the kinds `4`, `5` it depends on the side, so that the labels move up (`4`) or down (`5`). -/
def sgn (κ h : ℕ) : ℝ := if κ = 1 ∨ (3 < κ ∧ (κ+h) % 2 = 0) then 1 else -1

theorem abs_sgn (κ h : ℕ) : |sgn κ h| = 1 := by unfold sgn; split <;> norm_num
theorem sgn1 (h : ℕ) : sgn 1 h = 1 := if_pos (.inl rfl)
theorem sgn2 (h : ℕ) : sgn 2 h = -1 := if_neg (by omega)

/-- Depth block and block of a vertex of kind `κ` on side `h`, for base `k`, noise `e`, free block `x`. -/
def mdep (N m : ℕ) (θ : ℝ) (κ h k e : ℕ) : ℕ := if κ = 0 then (k+h)/2 else (tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m)).toNat
def mblk (N m : ℕ) (θ : ℝ) (κ h k e x : ℕ) : ℕ := if κ = 3 then min x (N-1) else if h = 0 then min (mdep N m θ κ h k e) (N-1) else N-1 - mdep N m θ κ h k e

theorem mblk_lt {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (θ : ℝ) (κ h k e x : ℕ) : mblk N m θ κ h k e x < N := by unfold mblk; split_ifs <;> omega

section law
variable {N : ℕ} {w : ℕ → ℝ}

def blaw (hw : BaseW N w) : Law (Fin (2*N-1)) where
  mass k := w k
  pos k := hw.nn k
  total := by rw [Fin.sum_univ_eq_sum_range w]; exact hw.one

theorem mean_blaw (hw : BaseW N w) (F : ℕ → ℝ) : mean (blaw hw) (fun k => F k) = ∑ k ∈ range (2*N-1), w k * F k := Fin.sum_univ_eq_sum_range (fun k => w k * F k) _

/-- Patterns of a component. -/
abbrev Pn (N m : ℕ) (V : Type) := (Fin (2*N-1) × Fin 2) × ((V → Fin (2*m+1)) × (V → Fin N))

variable {V : Type} [Fintype V] [DecidableEq V]

def mlaw (hw : BaseW N w) (hN : 0 < N) (m : ℕ) (V : Type) [Fintype V] [DecidableEq V] : Law (Pn N m V) :=
  Place.both (Place.both (blaw hw) (Place.unif 2 two_pos)) (Place.both (product fun _ => Place.unif (2*m+1) (Nat.succ_pos _)) (product fun _ => Place.unif N hN))

/-- Average over noise and free block. -/
def nav (N m : ℕ) (hN : 0 < N) (F : ℕ → ℕ → ℝ) : ℝ := mean (Place.unif (2*m+1) (Nat.succ_pos _)) fun e => mean (Place.unif N hN) fun x => F e x

theorem mean_side (hw : BaseW N w) (hN : 0 < N) (m : ℕ) (v : V) {h₀ : ℕ} (hh : h₀ ≤ 1) (F : ℕ → ℕ → ℕ → ℕ → ℝ) :
    mean (mlaw hw hN m V) (fun z => F ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v)) = ∑ k ∈ range (2*N-1), w k * ((nav N m hN (F 0 k) + nav N m hN (F 1 k))/2) := by
  unfold mlaw
  rw [Rows.mean_both, Rows.mean_both]
  have h1 : ∀ (k : Fin (2*N-1)) (σ : Fin 2), mean (Place.both (product fun _ : V => Place.unif (2*m+1) (Nat.succ_pos _)) (product fun _ : V => Place.unif N hN))
      (fun b => F ((h₀ + σ) % 2) k (b.1 v) (b.2 v)) = nav N m hN (F ((h₀ + σ) % 2) k) := fun k σ => by
    rw [Rows.mean_both]
    have h2 : ∀ a : V → Fin (2*m+1), mean (product fun _ : V => Place.unif N hN) (fun b => F ((h₀ + σ) % 2) k (a v) (b v)) = mean (Place.unif N hN) fun x => F ((h₀ + σ) % 2) k (a v) x := fun a =>
      mean_coord (fun _ : V => Place.unif N hN) v fun x => F ((h₀ + σ) % 2) k (a v) x
    simp only [h2]
    exact mean_coord (fun _ : V => Place.unif (2*m+1) (Nat.succ_pos _)) v fun e => mean (Place.unif N hN) fun x => F ((h₀ + σ) % 2) k e x
  simp only [h1]
  rw [← mean_blaw hw fun k => (nav N m hN (F 0 k) + nav N m hN (F 1 k))/2]
  refine congrArg _ (funext fun k => ?_)
  show ∑ σ : Fin 2, 1/((2:ℕ):ℝ) * nav N m hN (F ((h₀ + σ) % 2) k) = _
  rw [Fin.sum_univ_two]
  interval_cases h₀ <;> simp <;> ring

theorem nav_const (m : ℕ) (hN : 0 < N) (r : ℝ) : nav N m hN (fun _ _ => r) = r := by unfold nav; simp only [constant]
/-- Noise averages are counts. -/
theorem noise_card (m : ℕ) (Q : ℤ → Prop) [DecidablePred Q] : mean (Place.unif (2*m+1) (Nat.succ_pos _)) (fun e => ch (Q ((e:ℤ) - m))) = (((Icc (-(m:ℤ)) m).filter Q).card : ℝ) / (2*m+1) := by
  rw [mean_unif (Nat.succ_pos _) fun e => ch (Q ((e:ℤ) - m))]
  push_cast
  congr 1
  have h1 : ∀ e : ℕ, ch (Q ((e:ℤ) - m)) = if Q ((e:ℤ) - m) then (1:ℝ) else 0 := fun e => by unfold ch; congr
  simp only [h1]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine card_nbij' (fun e => (e:ℤ) - m) (fun z => (z + m).toNat) ?_ ?_ ?_ ?_
  · intro e he; simp only [mem_coe, mem_filter, mem_range, mem_Icc] at he ⊢; exact ⟨by omega, he.2⟩
  · intro z hz; simp only [mem_coe, mem_filter, mem_range, mem_Icc] at hz ⊢
    exact ⟨by omega, by rw [Int.toNat_of_nonneg (by omega), add_sub_cancel_right]; exact hz.2⟩
  · intro e _; simp
  · intro z hz; simp only [mem_coe, mem_filter, mem_Icc] at hz; beta_reduce; rw [Int.toNat_of_nonneg (by omega)]; ring

end law

/-- Sum over pairs `2i, 2i+1`. -/
theorem sum_two (F : ℕ → ℝ) : ∀ n, ∑ k ∈ range (2*n), F k = ∑ i ∈ range n, (F (2*i) + F (2*i+1))
  | 0 => by simp
  | n + 1 => by rw [show 2*(n+1) = 2*n+1+1 by ring, sum_range_succ, sum_range_succ, sum_two F n, sum_range_succ]; ring

theorem half_even {N : ℕ} {w : ℕ → ℝ} (hw : BaseW N w) (hN : 0 < N) {j : ℕ} (hj : j < N) : ∑ k ∈ range (2*N-1), w k * ch (k/2 = j) = w (2*j) + w (2*j+1) := by
  have h1 : ∑ k ∈ range (2*N-1), w k * ch (k/2 = j) = ∑ k ∈ range (2*N), w k * ch (k/2 = j) := by
    conv_rhs => rw [show 2*N = 2*N-1+1 by omega, sum_range_succ, hw.top, zero_mul, add_zero]
  rw [h1, sum_two, sum_eq_single j (fun i _ hi => by rw [ch_not (by omega), ch_not (by omega)]; ring) fun h => absurd (mem_range.2 hj) h, ch_of (by omega), ch_of (by omega)]; ring

theorem half_odd {N : ℕ} {w : ℕ → ℝ} (hw : BaseW N w) (hN : 0 < N) {j : ℕ} (hj : j < N) : ∑ k ∈ range (2*N-1), w k * ch (N-1-(k+1)/2 = j) = w (2*j) + w (2*j+1) := by
  rw [← half_even hw hN hj, ← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [show 2*N-1-1-k = 2*N-2-k by omega, hw.sym k (by omega), show N-1-(2*N-2-k+1)/2 = k/2 by omega]

section marg
variable {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {V : Type} [Fintype V] [DecidableEq V]

/-- Tilted depth blocks stay inside. -/
theorem tpos_mem (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {k h e : ℕ} (hk : w k ≠ 0) (hh : h ≤ 1) (he : e < 2*m+1) (κ : ℕ) :
    0 ≤ tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) ∧ tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) < N := by
  obtain ⟨h2, h3⟩ := hs.supp k hk
  obtain ⟨q, hq⟩ : ∃ q, q = (k+h)/2 := ⟨_, rfl⟩
  have q1 : 8*(m+1) ≤ q := by omega
  have q2 : q + 8*(m+1) ≤ N := by omega
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  have D := dsk_disp (c := kc κ) n0
  have d1 : |dsk (kc κ) N q| ≤ q := by have := D.lip q 0; rwa [D.zlo, sub_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg q : (0:ℝ) ≤ q)] at this
  have qN : (q:ℝ) ≤ N := by exact_mod_cast (by omega : q ≤ N)
  have d2 : |dsk (kc κ) N q| ≤ N - q := by
    have h4 := D.lip N q
    rwa [D.zhi, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 qN)] at h4
  obtain ⟨z, hz⟩ : ∃ z, z = sgn κ h*θ*dsk (kc κ) N q := ⟨_, rfl⟩
  have z0 : |z| = θ*|dsk (kc κ) N q| := by rw [hz, abs_mul, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]
  have z1 : |z| ≤ q/2 := by rw [z0]; nlinarith [abs_nonneg (dsk (kc κ) N q), (Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have z2 : |z| ≤ (N-q)/2 := by rw [z0]; nlinarith [abs_nonneg (dsk (kc κ) N q)]
  have f1 := Int.sub_one_lt_floor z
  have f2 := Int.floor_le z
  have r1 : (8*((m:ℝ)+1)) ≤ q := by exact_mod_cast q1
  have r2 : (q:ℝ) + 8*((m:ℝ)+1) ≤ N := by exact_mod_cast q2
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have a1 := (abs_le.1 z1).1
  have a2 := (abs_le.1 z2).2
  have g1 : (-(q:ℤ) + 3*m + 3 : ℤ) ≤ ⌊z⌋ := by
    have : ((-(q:ℤ) + 3*m + 3 - 1 : ℤ):ℝ) < ⌊z⌋ := by push_cast; linarith
    have := Int.cast_lt.1 this; omega
  have g2 : ⌊z⌋ ≤ ((N:ℤ) - q - 4*m - 4 : ℤ) := by
    have : ((⌊z⌋ : ℤ):ℝ) ≤ ((N:ℤ) - q - 4*m - 4 : ℤ) := by push_cast; linarith
    exact Int.cast_le.1 this
  unfold tpos; rw [← hq, ← hz]
  constructor <;> omega

/-- Label marginals. -/
theorem lab0 (hw : BaseW N w) (hN : 0 < N) (v : V) {h₀ : ℕ} (hh : h₀ ≤ 1) {j : ℕ} (hj : j < N) :
    mean (mlaw hw hN m V) (fun z => ch (mblk N m θ 0 ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v) = j)) = w (2*j) + w (2*j+1) := by
  rw [mean_side hw hN m v hh fun h k e x => ch (mblk N m θ 0 h k e x = j)]
  have h1 : ∀ k ∈ range (2*N-1), w k * ((nav N m hN (fun e x => ch (mblk N m θ 0 0 k e x = j)) + nav N m hN (fun e x => ch (mblk N m θ 0 1 k e x = j)))/2) =
      (w k * ch (k/2 = j) + w k * ch (N-1-(k+1)/2 = j))/2 := fun k hk => by
    rw [mem_range] at hk
    have e1 : ∀ e x, mblk N m θ 0 0 k e x = k/2 := fun e x => by simp only [mblk, mdep]; simp; omega
    have e2 : ∀ e x, mblk N m θ 0 1 k e x = N-1-(k+1)/2 := fun e x => by simp only [mblk, mdep]; simp
    simp only [e1, e2, nav_const]; ring
  rw [sum_congr rfl h1, ← sum_div, sum_add_distrib, half_even hw hN hj, half_odd hw hN hj]; ring

theorem labT (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) (v : V) {h₀ κ : ℕ} (hh : h₀ ≤ 1) (hκ : κ ≠ 0 ∧ κ ≠ 3) {j : ℕ} (hj : j < N) :
    mean (mlaw hw hN m V) (fun z => ch (mblk N m θ κ ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v) = j)) =
      (tcnt (kc κ) N m θ (sgn κ 0) 0 w j + tcnt (kc κ) N m θ (sgn κ 1) 1 w ((N-1-j : ℕ)))/2 := by
  rw [mean_side hw hN m v hh fun h k e x => ch (mblk N m θ κ h k e x = j)]
  have h2 : ∀ k ∈ range (2*N-1), w k * ((nav N m hN (fun e x => ch (mblk N m θ κ 0 k e x = j)) + nav N m hN (fun e x => ch (mblk N m θ κ 1 k e x = j)))/2) =
      (w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos (kc κ) N θ (sgn κ 0) ((k+0)/2) e = j).card : ℝ) / (2*m+1) +
        w k * (((Icc (-(m:ℤ)) m).filter fun e => tpos (kc κ) N θ (sgn κ 1) ((k+1)/2) e = ((N-1-j : ℕ):ℤ)).card : ℝ) / (2*m+1))/2 := fun k hk => by
    by_cases h3 : w k = 0
    · rw [h3]; ring
    have e1 : ∀ e < 2*m+1, ∀ x, ch (mblk N m θ κ 0 k e x = j) = ch (tpos (kc κ) N θ (sgn κ 0) ((k+0)/2) ((e:ℤ) - m) = j) := fun e he x => by
      have := tpos_mem hN h0 h1 hs h3 (zero_le_one) he κ
      unfold mblk mdep; rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]; congr 1; rw [eq_iff_iff]; omega
    have e2 : ∀ e < 2*m+1, ∀ x, ch (mblk N m θ κ 1 k e x = j) = ch (tpos (kc κ) N θ (sgn κ 1) ((k+1)/2) ((e:ℤ) - m) = ((N-1-j : ℕ):ℤ)) := fun e he x => by
      have := tpos_mem hN h0 h1 hs h3 le_rfl he κ
      unfold mblk mdep; rw [if_neg (by omega), if_neg one_ne_zero, if_neg (by omega)]; congr 1; rw [eq_iff_iff]; omega
    have n1 : nav N m hN (fun e x => ch (mblk N m θ κ 0 k e x = j)) = (((Icc (-(m:ℤ)) m).filter fun e => tpos (kc κ) N θ (sgn κ 0) ((k+0)/2) e = j).card : ℝ) / (2*m+1) := by
      rw [← noise_card m fun z => tpos (kc κ) N θ (sgn κ 0) ((k+0)/2) z = j]; unfold nav
      exact congrArg _ (funext fun e => by simp only [e1 e e.2, constant])
    have n2 : nav N m hN (fun e x => ch (mblk N m θ κ 1 k e x = j)) = (((Icc (-(m:ℤ)) m).filter fun e => tpos (kc κ) N θ (sgn κ 1) ((k+1)/2) e = ((N-1-j : ℕ):ℤ)).card : ℝ) / (2*m+1) := by
      rw [← noise_card m fun z => tpos (kc κ) N θ (sgn κ 1) ((k+1)/2) z = ((N-1-j : ℕ):ℤ)]; unfold nav
      exact congrArg _ (funext fun e => by simp only [e2 e e.2, constant])
    rw [n1, n2]; ring
  rw [sum_congr rfl h2, ← sum_div, sum_add_distrib, ← sum_div, ← sum_div]; rfl

/-! ### Edges

An edge joins an ordinary vertex to a vertex of any kind on the other side. -/

/-- Block difference of an edge whose second end has kind `κ` and side `h`. -/
def mdif (N m : ℕ) (θ : ℝ) (κ h k e x : ℕ) : ℕ := Nat.dist (mblk N m θ 0 (1-h) k e x) (mblk N m θ κ h k e x)

/-- Doubled at `0`, the block difference `D` corresponds to the deficit indices `N-1-D` and `N-1+D`. -/
theorem dbl_split {N D : ℕ} (K : ℤ) : dbl D * ch (((N:ℤ) - 1 - K).natAbs = D) = ch (K = (N:ℤ)-1-D) + ch (K = (N:ℤ)-1+D) := by
  by_cases h0 : D = 0
  · subst h0
    by_cases h : K = (N:ℤ)-1
    · rw [ch_of (by omega), ch_of (by omega), ch_of (by omega)]; norm_num [dbl]
    · rw [ch_not (by omega), ch_not (by omega), ch_not (by omega)]; ring
  · rw [dbl, if_neg h0, one_mul]
    by_cases h : K = (N:ℤ)-1-D
    · rw [ch_of (by omega), ch_of h, ch_not (by omega), add_zero]
    · by_cases h' : K = (N:ℤ)-1+D
      · rw [ch_of (by omega), ch_not h, ch_of h', zero_add]
      · rw [ch_not (by omega), ch_not h, ch_not h', add_zero]

theorem mblk0 (N m : ℕ) (θ : ℝ) {k : ℕ} (hk : k < 2*N-1) (e x : ℕ) : mblk N m θ 0 0 k e x = k/2 ∧ mblk N m θ 0 1 k e x = N-1-(k+1)/2 := by
  constructor
  · simp only [mblk, mdep]; simp; omega
  · simp only [mblk, mdep]; simp

theorem len0 (hw : BaseW N w) (hN : 0 < N) (v : V) {h₀ : ℕ} (hh : h₀ ≤ 1) {D : ℕ} (hD : D < N) :
    dbl D * mean (mlaw hw hN m V) (fun z => ch (mdif N m θ 0 ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v) = D)) = 2 * w (N-1-D) := by
  rw [mean_side hw hN m v hh fun h k e x => ch (mdif N m θ 0 h k e x = D), mul_sum]
  have h1 : ∀ k ∈ range (2*N-1), dbl D * (w k * ((nav N m hN (fun e x => ch (mdif N m θ 0 0 k e x = D)) + nav N m hN (fun e x => ch (mdif N m θ 0 1 k e x = D)))/2)) =
      w k * ch (k = N-1-D) + w k * ch (k = N-1+D) := fun k hk => by
    rw [mem_range] at hk
    have e1 : ∀ h ≤ 1, ∀ e x, ch (mdif N m θ 0 h k e x = D) = ch (((N:ℤ) - 1 - (k:ℤ)).natAbs = D) := fun h h2 e x => by
      have := mblk0 N m θ hk e x
      congr 1; rw [eq_iff_iff]; unfold mdif
      interval_cases h
      · rw [this.1, show 1 - 0 = 1 from rfl, this.2]; unfold Nat.dist; omega
      · rw [this.2, show 1 - 1 = 0 from rfl, this.1]; unfold Nat.dist; omega
    simp only [e1 0 zero_le_one, e1 1 le_rfl, nav_const]
    have e3 : ch ((k:ℤ) = (N:ℤ)-1-D) = ch (k = N-1-D) := by congr 1; rw [eq_iff_iff]; omega
    have e4 : ch ((k:ℤ) = (N:ℤ)-1+D) = ch (k = N-1+D) := by congr 1; rw [eq_iff_iff]; omega
    have := dbl_split (N := N) (D := D) (k:ℤ)
    rw [e3, e4] at this
    calc dbl D * (w k * ((ch (((N:ℤ) - 1 - (k:ℤ)).natAbs = D) + ch (((N:ℤ) - 1 - (k:ℤ)).natAbs = D))/2)) = w k * (dbl D * ch (((N:ℤ) - 1 - (k:ℤ)).natAbs = D)) := by ring
      _ = _ := by rw [this]; ring
  have pick : ∀ {i : ℕ}, i < 2*N-1 → ∑ k ∈ range (2*N-1), w k * ch (k = i) = w i := fun {i} hi => by
    rw [sum_eq_single i (fun k _ hk => by rw [ch_not hk, mul_zero]) fun h => absurd (mem_range.2 hi) h, ch_of rfl, mul_one]
  rw [sum_congr rfl h1, sum_add_distrib, pick (by omega), pick (by omega), ← hw.sym (N-1-D) (by omega), show 2*N-2-(N-1-D) = N-1+D by omega]; ring

theorem lenT (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) (v : V) {h₀ κ : ℕ} (hh : h₀ ≤ 1) (hκ : κ ≠ 0 ∧ κ ≠ 3) {D : ℕ} (hD : D < N) :
    dbl D * mean (mlaw hw hN m V) (fun z => ch (mdif N m θ κ ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v) = D)) =
      ((tdef (kc κ) N m θ (sgn κ 0) 0 w (N-1-D : ℕ) + tdef (kc κ) N m θ (sgn κ 0) 0 w (N-1+D : ℕ)) + (tdef (kc κ) N m θ (sgn κ 1) 1 w (N-1-D : ℕ) + tdef (kc κ) N m θ (sgn κ 1) 1 w (N-1+D : ℕ)))/2 := by
  rw [mean_side hw hN m v hh fun h k e x => ch (mdif N m θ κ h k e x = D), mul_sum]
  obtain ⟨cc, hcc⟩ : ∃ cc : ℕ → ℕ → ℕ → ℝ, cc = fun (h k K : ℕ) => (((Icc (-(m:ℤ)) m).filter fun e => tpos (kc κ) N θ (sgn κ h) ((k+h)/2) e + ((k+1-h)/2 : ℕ) = (K:ℤ)).card : ℝ) := ⟨_, rfl⟩
  have key : ∀ h ≤ 1, ∀ k ∈ range (2*N-1), w k ≠ 0 → dbl D * nav N m hN (fun e x => ch (mdif N m θ κ h k e x = D)) = (cc h k (N-1-D) + cc h k (N-1+D)) / (2*m+1) := fun h hh' k hk hwk => by
    rw [mem_range] at hk
    have e1 : ∀ e < 2*m+1, ∀ x, dbl D * ch (mdif N m θ κ h k e x = D) =
        ch (tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) + ((k+1-h)/2 : ℕ) = ((N-1-D : ℕ):ℤ)) + ch (tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) + ((k+1-h)/2 : ℕ) = ((N-1+D : ℕ):ℤ)) := fun e he x => by
      have hp := tpos_mem hN h0 h1 hs hwk hh' he κ
      have h2 := mblk0 N m θ hk e x
      obtain ⟨p, hp'⟩ : ∃ p, p = tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) := ⟨_, rfl⟩
      rw [← hp'] at hp ⊢
      have h3 : ch (mdif N m θ κ h k e x = D) = ch (((N:ℤ) - 1 - (p + ((k+1-h)/2 : ℕ))).natAbs = D) := by
        congr 1; rw [eq_iff_iff]
        have h4 : mblk N m θ κ h k e x = if h = 0 then min p.toNat (N-1) else N-1 - p.toNat := by
          rw [hp']; unfold mblk mdep; rw [if_neg (by omega), if_neg (by omega : κ ≠ 0)]
        unfold mdif; rw [h4]
        interval_cases h
        · rw [if_pos rfl, show 1 - 0 = 1 from rfl, h2.2]; unfold Nat.dist; omega
        · rw [if_neg one_ne_zero, show 1 - 1 = 0 from rfl, h2.1]; unfold Nat.dist; omega
      rw [h3, dbl_split]
      congr 2 <;> · rw [eq_iff_iff]; omega
    have h5 : dbl D * nav N m hN (fun e x => ch (mdif N m θ κ h k e x = D)) = mean (Place.unif (2*m+1) (Nat.succ_pos _)) fun e =>
        ch (tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) + ((k+1-h)/2 : ℕ) = ((N-1-D : ℕ):ℤ)) + ch (tpos (kc κ) N θ (sgn κ h) ((k+h)/2) ((e:ℤ) - m) + ((k+1-h)/2 : ℕ) = ((N-1+D : ℕ):ℤ)) := by
      unfold nav
      rw [← RandomTree.Colour.mul]
      refine congrArg _ (funext fun e => ?_)
      rw [← RandomTree.Colour.mul]
      simp only [e1 e e.2, constant]
    rw [h5, RandomTree.Colour.add, noise_card m fun z => tpos (kc κ) N θ (sgn κ h) ((k+h)/2) z + ((k+1-h)/2 : ℕ) = ((N-1-D : ℕ):ℤ),
      noise_card m fun z => tpos (kc κ) N θ (sgn κ h) ((k+h)/2) z + ((k+1-h)/2 : ℕ) = ((N-1+D : ℕ):ℤ), hcc, ← add_div]
  have h2 : ∀ k ∈ range (2*N-1), dbl D * (w k * ((nav N m hN (fun e x => ch (mdif N m θ κ 0 k e x = D)) + nav N m hN (fun e x => ch (mdif N m θ κ 1 k e x = D)))/2)) =
      ((w k * cc 0 k (N-1-D) / (2*m+1) + w k * cc 0 k (N-1+D) / (2*m+1)) + (w k * cc 1 k (N-1-D) / (2*m+1) + w k * cc 1 k (N-1+D) / (2*m+1)))/2 := fun k hk => by
    by_cases h3 : w k = 0
    · rw [h3]; ring
    have a0 := key 0 zero_le_one k hk h3
    have a1 := key 1 le_rfl k hk h3
    calc _ = w k * (dbl D * nav N m hN (fun e x => ch (mdif N m θ κ 0 k e x = D)) + dbl D * nav N m hN (fun e x => ch (mdif N m θ κ 1 k e x = D)))/2 := by ring
      _ = _ := by rw [a0, a1]; ring
  rw [sum_congr rfl h2, ← sum_div, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_div, ← sum_div, ← sum_div, ← sum_div, hcc]; rfl

end marg
end LargeTrees.LongChains
