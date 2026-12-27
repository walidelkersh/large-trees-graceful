import LargeTrees.LongChains.Colouring.ConflictThinning
import LargeTrees.LongChains.Rows.BlockPatternLoads
import LargeTrees.LongChains.Start.ZigzagBases
import LargeTrees.Rows.Pick

/-!
# Classes 3/4: zigzag filler paths

Paths whose interior vertices alternate between the two blocks of a base `k`, with arbitrary laws at both ends. Changing the weights of the bases
changes the lengths by interpolation.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Function RandomTree.Colour
open scoped Classical

/-- Bases sorted by the absolute block difference. -/
theorem sum_dist (g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) : ∑ k ∈ range (2*N-1), g (Nat.dist (zl k) (zr N k)) = g 0 + 2 * ∑ D ∈ range (N-1), g (D+1) := by
  have e : ∀ k ∈ range (2*N-1), g (Nat.dist (zl k) (zr N k)) = g (Nat.dist k (N-1)) := fun k hk => by
    rw [mem_range] at hk; congr 1; unfold zl zr Nat.dist; omega
  rw [sum_congr rfl e, show 2*N-1 = (N-1) + N by omega, sum_range_add, two_mul]
  have h1 : ∑ k ∈ range (N-1), g (Nat.dist k (N-1)) = ∑ D ∈ range (N-1), g (D+1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk; congr 1; unfold Nat.dist; omega
  have h2 : ∑ k ∈ range N, g (Nat.dist (N-1+k) (N-1)) = g 0 + ∑ D ∈ range (N-1), g (D+1) := by
    have h3 : ∀ k ∈ range N, g (Nat.dist (N-1+k) (N-1)) = g k := fun k _ => by congr 1; unfold Nat.dist; omega
    rw [sum_congr rfl h3]
    conv_lhs => rw [show N = N-1+1 by omega, sum_range_succ']
    ring
  rw [h1, h2]; ring

section laws
variable {u b : ℕ}

theorem range_div (hb : 0 < b) {i : ℕ} (hi : i < 20*u) : (range (20*(u*b))).filter (fun x => x / b = i) = blk b i := by
  ext x
  rw [mem_filter, mem_range, blk, mem_Ico]
  constructor
  · rintro ⟨-, rfl⟩
    exact ⟨Nat.div_mul_le_self x b, by rw [add_mul, one_mul]; have := Nat.div_add_mod' x b; have := Nat.mod_lt x hb; omega⟩
  · rintro ⟨h1, h2⟩
    have h3 : (i+1)*b ≤ 20*u*b := Nat.mul_le_mul_right b (by omega)
    exact ⟨by rw [← mul_assoc]; omega, Nat.div_eq_of_lt_le h1 h2⟩

/-- Uniform label in block `i < 20u` of `[0, 20ub)`. -/
def bl (hu : 0 < u) (hb : 0 < b) (i : ℕ) : Law (Fin (20*(u*b))) where
  mass x := if x.1 / b = min i (20*u-1) then 1/b else 0
  pos x := by split <;> positivity
  total := by
    have hb' : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    obtain ⟨j, hj⟩ : ∃ j, j = min i (20*u-1) := ⟨_, rfl⟩
    have hj' : j < 20*u := by omega
    rw [← hj, Fin.sum_univ_eq_sum_range (fun x => if x / b = j then 1/(b:ℝ) else 0), ← sum_filter]
    rw [range_div hb hj', sum_const, card_blk, nsmul_eq_mul]; field_simp

theorem mean_bl (hu : 0 < u) (hb : 0 < b) {i : ℕ} (hi : i < 20*u) (F : ℕ → ℝ) : mean (bl hu hb i) (fun a => F a) = mean (Place.unif b hb) fun r => F (i*b+r) := by
  have h1 : mean (bl hu hb i) (fun a => F a) = ∑ x ∈ range (20*(u*b)), if x / b = i then 1/b * F x else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun x => if x / b = i then 1/b * F x else 0)]
    refine sum_congr rfl fun x _ => ?_
    show (if x.1 / b = min i (20*u-1) then 1/(b:ℝ) else 0) * F x = _
    rw [min_eq_left (by omega), ite_mul, zero_mul]
  rw [h1, ← sum_filter, range_div hb hi, blk, sum_Ico_eq_sum_range, show (i+1)*b - i*b = b by rw [add_mul, one_mul, Nat.add_sub_cancel_left]]
  exact (Fin.sum_univ_eq_sum_range (fun r => 1/(b:ℝ) * F (i*b+r)) b).symm

/-- Every label is used at most twice by the blocks of all bases. -/
theorem sum_bl (hu : 0 < u) (hb : 0 < b) {F : ℕ → ℝ} (hF : ∀ x, 0 ≤ F x) (z : ℕ → ℕ) (hz : ∀ k ∈ range (2*(20*u)-1), z k < 20*u)
    (hs : ∀ f : ℕ → ℝ, ∑ k ∈ range (2*(20*u)-1), f (z k) = 2 * ∑ i ∈ range (20*u), f i - f (20*u-1)) :
    ∑ k ∈ range (2*(20*u)-1), mean (bl hu hb (z k)) (fun a => F a) ≤ 2/b * ∑ x ∈ range (20*(u*b)), F x := by
  have h1 : ∀ i, 0 ≤ mean (Place.unif b hb) fun r => F (i*b+r) := fun i => sum_nonneg fun r _ => mul_nonneg ((Place.unif b hb).pos r) (hF _)
  rw [sum_congr rfl fun k hk => mean_bl hu hb (hz k hk) F, hs fun i => mean (Place.unif b hb) fun r => F (i*b+r)]
  have h2 : ∑ i ∈ range (20*u), mean (Place.unif b hb) (fun r => F (i*b+r)) = 1/b * ∑ x ∈ range (20*(u*b)), F x := by
    have h3 : ∀ n, ∑ x ∈ range (n*b), F x = ∑ i ∈ range n, ∑ r ∈ range b, F (i*b+r) := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]
    rw [← mul_assoc, h3, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range (fun r => 1/(b:ℝ) * F (i*b+r))]; rfl
  rw [h2]; have := h1 (20*u-1)
  linarith [show 2/(b:ℝ) * ∑ x ∈ range (20*(u*b)), F x = 2*(1/b * ∑ x ∈ range (20*(u*b)), F x) by ring]

theorem mean_nn {A : Type} [Fintype A] (p : Law A) {f : A → ℝ} (h : ∀ a, 0 ≤ f a) : 0 ≤ mean p f := sum_nonneg fun a _ => mul_nonneg (p.pos a) (h a)

/-- At most two labels at a given distance. -/
theorem two_dist (M y d : ℕ) : ∑ x ∈ range M, ch (Nat.dist y x = d) ≤ 2 := by
  have h : ((range M).filter fun x => Nat.dist y x = d).card ≤ 2 := by
    refine (card_le_card (t := {y+d, y-d}) fun x hx => ?_).trans card_le_two
    have := (mem_filter.1 hx).2
    unfold Nat.dist at this
    rw [mem_insert, mem_singleton]; omega
  have h' : ∑ x ∈ range M, ch (Nat.dist y x = d) = ((range M).filter fun x => Nat.dist y x = d).card := by
    rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun x _ => by unfold ch; split <;> simp
  rw [h']; exact_mod_cast h

/-- Two consecutive interior vertices. -/
def Phi (hu : 0 < u) (hb : 0 < b) (i j d : ℕ) : ℝ := mean (bl hu hb i) fun a => mean (bl hu hb j) fun a' => ch (Nat.dist a a' = d)

theorem Phi_comm (hu : 0 < u) (hb : 0 < b) (i j d : ℕ) : Phi hu hb i j d = Phi hu hb j i d := by
  unfold Phi; rw [exchange]
  exact congrArg _ (funext fun a => congrArg _ (funext fun a' => by rw [Nat.dist_comm]))

theorem Phi_eq (hu : 0 < u) (hb : 0 < b) {i j d : ℕ} (hi : i < 20*u) (hj : j < 20*u) (hd : 1 ≤ d) : Phi hu hb i j d = dbl (Nat.dist i j) * tent b (Nat.dist i j) d / b^2 := by
  unfold Phi
  have h : ∀ a : Fin (20*(u*b)), mean (bl hu hb j) (fun a' => ch (Nat.dist a a' = d)) = mean (Place.unif b hb) fun r => ch (Nat.dist a (j*b+r) = d) := fun a =>
    mean_bl hu hb hj fun x => ch (Nat.dist a x = d)
  simp only [h]
  rw [mean_bl hu hb hi fun x => mean (Place.unif b hb) fun r => ch (Nat.dist x (j*b+r) = d)]
  exact mean_dist hb i j hd

/-- Zigzag path of base `k` with end laws `P₀`, `P₁`. -/
def zlaw (hu : 0 < u) (hb : 0 < b) (q : ℕ) (P₀ P₁ : Law (Fin (20*(u*b)))) (k : ℕ) (j : Fin (q+14)) : Law (Fin (20*(u*b))) :=
  if j.1 = 0 then P₀ else if j.1 = q+13 then P₁ else bl hu hb (if j.1 % 2 = 0 then zl k else zr (20*u) k)

variable (hu : 0 < u) (hb : 0 < b) (q : ℕ) (P₀ P₁ : Law (Fin (20*(u*b))))

/-- Label and length loads of one path. -/
def labZ (k x : ℕ) : ℝ := mean (product (zlaw hu hb q P₀ P₁ k)) fun ω => ∑ j, ch ((ω j : ℕ) = x)
def lenZ (k d : ℕ) : ℝ := mean (product (zlaw hu hb q P₀ P₁ k)) fun ω => ∑ e : Fin (q+13), ch (Nat.dist (ω e.castSucc) (ω e.succ) = d)

def E0 (k d : ℕ) : ℝ := mean P₀ fun a => mean (bl hu hb (zr (20*u) k)) fun a' => ch (Nat.dist a a' = d)
def E1 (k d : ℕ) : ℝ := mean P₁ fun a => mean (bl hu hb (if (q+12) % 2 = 0 then zl k else zr (20*u) k)) fun a' => ch (Nat.dist a a' = d)

theorem mean_edge {I A : Type} [Fintype A] [Fintype I] [DecidableEq I] (P : I → Law A) {i j : I} (hij : i ≠ j) (f : A → A → ℝ) :
    mean (product P) (fun ω => f (ω i) (ω j)) = mean (P i) fun a => mean (P j) fun a' => f a a' := by
  have h := Rows.mean_pair P hij (fun _ => 1) f (fun _ _ => rfl) fun _ _ => rfl
  simpa only [one_mul, constant] using h

theorem lenZ_eq (k d : ℕ) : lenZ hu hb q P₀ P₁ k d = E0 hu hb P₀ k d + E1 hu hb q P₁ k d + (q+11 : ℕ) * Phi hu hb (zl k) (zr (20*u) k) d := by
  unfold lenZ
  rw [mean_sum]
  have h : ∀ e : Fin (q+13), mean (product (zlaw hu hb q P₀ P₁ k)) (fun ω => ch (Nat.dist (ω e.castSucc) (ω e.succ) = d)) =
      mean (zlaw hu hb q P₀ P₁ k e.castSucc) fun a => mean (zlaw hu hb q P₀ P₁ k e.succ) fun a' => ch (Nat.dist a a' = d) := fun e =>
    mean_edge _ (fun h => by simp [Fin.ext_iff] at h) fun (a a' : Fin (20*(u*b))) => ch (Nat.dist a a' = d)
  rw [sum_congr rfl fun e _ => h e, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (mean (zlaw hu hb q P₀ P₁ k (Fin.castSucc 0)) fun a => mean (zlaw hu hb q P₀ P₁ k (Fin.succ 0)) fun a' => ch (Nat.dist a a' = d)) = E0 hu hb P₀ k d := by
    have e1 : zlaw hu hb q P₀ P₁ k (Fin.castSucc 0) = P₀ := if_pos rfl
    have e2 : zlaw hu hb q P₀ P₁ k (Fin.succ 0) = bl hu hb (zr (20*u) k) := by
      unfold zlaw; rw [if_neg (by simp), if_neg (by simp), if_neg (by simp)]
    rw [e1, e2]; rfl
  have h1 : (mean (zlaw hu hb q P₀ P₁ k (Fin.castSucc (Fin.succ (Fin.last (q+11))))) fun a => mean (zlaw hu hb q P₀ P₁ k (Fin.succ (Fin.succ (Fin.last (q+11))))) fun a' => ch (Nat.dist a a' = d)) =
      E1 hu hb q P₁ k d := by
    have e1 : zlaw hu hb q P₀ P₁ k (Fin.castSucc (Fin.succ (Fin.last (q+11)))) = bl hu hb (if (q+12) % 2 = 0 then zl k else zr (20*u) k) := by
      unfold zlaw; rw [if_neg (by simp), if_neg (by simp)]; simp
    have e2 : zlaw hu hb q P₀ P₁ k (Fin.succ (Fin.succ (Fin.last (q+11)))) = P₁ := by
      unfold zlaw; rw [if_neg (by simp), if_pos (by simp)]
    rw [e1, e2, exchange]; unfold E1
    exact congrArg _ (funext fun a => congrArg _ (funext fun a' => by rw [Nat.dist_comm]))
  have h2 : ∀ i : Fin (q+11), (mean (zlaw hu hb q P₀ P₁ k (Fin.castSucc (Fin.succ (Fin.castSucc i)))) fun a => mean (zlaw hu hb q P₀ P₁ k (Fin.succ (Fin.succ (Fin.castSucc i)))) fun a' => ch (Nat.dist a a' = d)) =
      Phi hu hb (zl k) (zr (20*u) k) d := fun i => by
    have hi := i.2
    have e1 : zlaw hu hb q P₀ P₁ k (Fin.castSucc (Fin.succ (Fin.castSucc i))) = bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k) := by
      unfold zlaw; rw [if_neg (by simp), if_neg (by simp; omega)]; simp
    have e2 : zlaw hu hb q P₀ P₁ k (Fin.succ (Fin.succ (Fin.castSucc i))) = bl hu hb (if (i.1+1+1) % 2 = 0 then zl k else zr (20*u) k) := by
      unfold zlaw; rw [if_neg (by simp), if_neg (by simp; omega)]; simp
    rw [e1, e2]
    rcases Nat.mod_two_eq_zero_or_one i.1 with h | h
    · rw [if_neg (by omega), if_pos (by omega)]; exact Phi_comm hu hb _ _ d
    · rw [if_pos (by omega), if_neg (by omega)]; rfl
  rw [h0, h1, sum_congr rfl fun i _ => h2 i, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem labZ_eq (k x : ℕ) : labZ hu hb q P₀ P₁ k x = mean P₀ (fun a => ch ((a:ℕ) = x)) + mean P₁ (fun a => ch ((a:ℕ) = x)) +
    ∑ i : Fin (q+12), mean (bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k)) fun a => ch ((a:ℕ) = x) := by
  unfold labZ
  rw [mean_sum, sum_congr rfl fun j _ => mean_coord (zlaw hu hb q P₀ P₁ k) j fun a => ch ((a:ℕ) = x), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have e0 : zlaw hu hb q P₀ P₁ k 0 = P₀ := if_pos rfl
  have e1 : zlaw hu hb q P₀ P₁ k (Fin.succ (Fin.last (q+12))) = P₁ := by unfold zlaw; rw [if_neg (by simp), if_pos (by simp)]
  have e2 : ∀ i : Fin (q+12), zlaw hu hb q P₀ P₁ k (Fin.succ (Fin.castSucc i)) = bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k) := fun i => by
    have hi := i.2
    unfold zlaw; rw [if_neg (by simp), if_neg (by simp; omega)]; simp
  rw [e0, e1, sum_congr rfl fun i _ => by rw [e2 i]]
  ring

/-! ### Bounds over all bases -/

theorem sum_E0 (d : ℕ) : ∑ k ∈ range (2*(20*u)-1), E0 hu hb P₀ k d ≤ 4/b := by
  unfold E0
  rw [← mean_sum]
  refine (mono P₀ fun a => (sum_bl hu hb (F := fun x => ch (Nat.dist a x = d)) (fun x => ch_nn _) (fun k => zr (20*u) k)
    (fun k hk => (z_diff (by rw [mem_range] at hk; omega)).2.1) fun f => sum_zr (by omega) f).trans (mul_le_mul_of_nonneg_left (two_dist _ _ d) (by positivity))).trans_eq ?_
  rw [constant]; ring

theorem sum_E1 (d : ℕ) : ∑ k ∈ range (2*(20*u)-1), E1 hu hb q P₁ k d ≤ 4/b := by
  unfold E1
  rw [← mean_sum]
  refine (mono P₁ fun a => (sum_bl hu hb (F := fun x => ch (Nat.dist a x = d)) (fun x => ch_nn _) (fun k => if (q+12) % 2 = 0 then zl k else zr (20*u) k)
    (fun k hk => ?_) fun f => ?_).trans (mul_le_mul_of_nonneg_left (two_dist _ _ d) (by positivity))).trans_eq ?_
  · have := z_diff (N := 20*u) (k := k) (by rw [mem_range] at hk; omega)
    split
    · exact this.1
    · exact this.2.1
  · split
    · exact sum_zl (by omega) f
    · exact sum_zr (by omega) f
  · rw [constant]; ring

theorem Phi_zero {i j : ℕ} (hi : i < 20*u) (hj : j < 20*u) : Phi hu hb i j 0 = ch (Nat.dist i j = 0) / b := by
  unfold Phi
  have h : ∀ a : Fin (20*(u*b)), mean (bl hu hb j) (fun a' => ch (Nat.dist a a' = 0)) = ch (j = a/b) / b := fun a => by
    rw [mean_bl hu hb hj fun x => ch (Nat.dist a x = 0), ← mean_lab hb j a]
    exact congrArg _ (funext fun r => by congr 1; rw [eq_iff_iff]; unfold Nat.dist; omega)
  simp only [h]
  rw [mean_bl hu hb hi fun x => ch (j = x/b) / b]
  have h2 : ∀ r : Fin b, ch (j = (i*b+r)/b) / (b:ℝ) = ch (Nat.dist i j = 0) / b := fun r => by
    have : (i*b+r)/b = i := by rw [mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt r.2, add_zero]
    rw [this]; congr 2; rw [eq_iff_iff]; unfold Nat.dist; omega
  simp only [h2, constant]

/-- Interior edges, weighted by the block difference. -/
theorem sum_Phi_h (h : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) : ∑ k ∈ range (2*(20*u)-1), h (Nat.dist (zl k) (zr (20*u) k)) * Phi hu hb (zl k) (zr (20*u) k) d =
    2/b^2 * ∑ D ∈ range (20*u), h D * tent b D d := by
  have e : ∀ k ∈ range (2*(20*u)-1), h (Nat.dist (zl k) (zr (20*u) k)) * Phi hu hb (zl k) (zr (20*u) k) d =
      (fun D => h D * (dbl D * tent b D d / b^2)) (Nat.dist (zl k) (zr (20*u) k)) := fun k hk => by
    have := z_diff (N := 20*u) (k := k) (by rw [mem_range] at hk; omega)
    rw [Phi_eq hu hb this.1 this.2.1 hd]
  rw [sum_congr rfl e, sum_dist (fun D => h D * (dbl D * tent b D d / b^2)) (by omega : 1 ≤ 20*u)]
  conv_rhs => rw [show 20*u = 20*u-1+1 by omega, sum_range_succ']
  have h1 : ∀ D, dbl (D+1) = 1 := fun D => if_neg (by omega)
  have h0 : dbl 0 = 2 := if_pos rfl
  simp only [h1, h0, one_mul, mul_add, mul_sum]
  rw [add_comm]
  congr 1
  · exact sum_congr rfl fun D _ => by ring
  · ring

theorem Phi_nn (i j d : ℕ) : 0 ≤ Phi hu hb i j d := mean_nn _ fun _ => mean_nn _ fun _ => ch_nn _

theorem sum_Phi (d : ℕ) : ∑ k ∈ range (2*(20*u)-1), Phi hu hb (zl k) (zr (20*u) k) d ≤ 2/b := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have e : ∀ k ∈ range (2*(20*u)-1), Phi hu hb (zl k) (zr (20*u) k) 0 = (fun D => ch (D = 0) / (b:ℝ)) (Nat.dist (zl k) (zr (20*u) k)) := fun k hk => by
      have := z_diff (N := 20*u) (k := k) (by rw [mem_range] at hk; omega)
      exact Phi_zero hu hb this.1 this.2.1
    rw [sum_congr rfl e, sum_dist (fun D => ch (D = 0) / (b:ℝ)) (by omega : 1 ≤ 20*u), sum_eq_zero fun D _ => by rw [ch_not (by omega), zero_div], ch_of rfl, mul_zero, add_zero]
    gcongr; norm_num
  · have h := sum_Phi_h hu hb (fun _ => 1) hd
    simp only [one_mul] at h
    have h2 := sum_tent (q := d/b) (Nat.mod_lt d hb) (20*u) fun _ => (1:ℝ)
    rw [mul_comm (d/b) b, Nat.div_add_mod] at h2
    simp only [one_mul] at h2
    have h3 : ∑ D ∈ range (20*u), (tent b D d : ℝ) ≤ b := by
      have h4 : ((d % b : ℕ) : ℝ) ≤ b := by exact_mod_cast (Nat.mod_lt d hb).le
      have h5 : (0:ℝ) ≤ (d % b : ℕ) := Nat.cast_nonneg _
      rw [h2]; split_ifs <;> linarith
    rw [h]
    calc 2/(b:ℝ)^2 * ∑ D ∈ range (20*u), (tent b D d : ℝ) ≤ 2/b^2 * b := by gcongr
      _ = _ := by field_simp; ring

/-- A signed combination of nonnegative terms. -/
theorem abs_comb {S : Finset ℕ} {δ F : ℕ → ℝ} {B C : ℝ} (hδ : ∀ k, |δ k| ≤ B) (hF : ∀ k, 0 ≤ F k) (hC : ∑ k ∈ S, F k ≤ C) : |∑ k ∈ S, δ k * F k| ≤ B * C := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hδ 0)
  calc |∑ k ∈ S, δ k * F k| ≤ ∑ k ∈ S, B * F k := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul, abs_of_nonneg (hF k)]; exact mul_le_mul_of_nonneg_right (hδ k) (hF k))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hC B0

/-- Ends in the middle give no long edges. -/
theorem end_zero {P : Law (Fin (20*(u*b)))} (hP : ∀ a, P.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (R : Law (Fin (20*(u*b)))) {d : ℕ} (hd : 16*(u*b) ≤ d) :
    mean P (fun a => mean R fun a' => ch (Nat.dist a a' = d)) = 0 := by
  refine sum_eq_zero fun a _ => ?_
  by_cases h : P.mass a = 0
  · rw [h, zero_mul]
  · have h1 := hP a h
    have h2 : ∀ a' : Fin (20*(u*b)), ch (Nat.dist a a' = d) = 0 := fun a' => ch_not fun h3 => by
      have := a'.2
      unfold Nat.dist at h3; omega
    simp only [h2, constant, mul_zero]

/-- **Zigzag correction.** Reweighting the bases gives any small block-linear change of the lengths `≥ 16ub`, with bounded side effects on labels and shorter lengths. -/
theorem _root_.LargeTrees.LongChains.zig_corr (hP₀ : ∀ a, P₀.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b)) (hP₁ : ∀ a, P₁.mass a ≠ 0 → 9*(u*b) ≤ a.1 ∧ a.1 ≤ 11*(u*b))
    {τ : ℕ → ℝ} {T : ℝ} (hτ : ∀ D, |τ D| ≤ T) (hN : τ (20*u) = 0) :
    ∃ δ : ℕ → ℝ, (∀ k, |δ k| ≤ T*b/(2*(q+11))) ∧ ∑ k ∈ range (2*(20*u)-1), δ k = 0 ∧ (∀ x, |∑ k ∈ range (2*(20*u)-1), δ k * labZ hu hb q P₀ P₁ k x| ≤ 2*T) ∧
      (∀ d, |∑ k ∈ range (2*(20*u)-1), δ k * lenZ hu hb q P₀ P₁ k d| ≤ 2*T) ∧
      ∀ D s, 16*u ≤ D → D < 20*u → s < b → ∑ k ∈ range (2*(20*u)-1), δ k * lenZ hu hb q P₀ P₁ k (D*b+s) = (τ D * (b-s) + τ (D+1) * s) / b := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have u0 : (1:ℝ) ≤ u := by exact_mod_cast hu
  have q0 : (0:ℝ) < 2*((q:ℝ)+11) := by positivity
  have T0 : 0 ≤ T := (abs_nonneg _).trans (hτ 0)
  obtain ⟨B, hB⟩ : ∃ B, B = T*b/(2*((q:ℝ)+11)) := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun D => τ D * (b/(2*((q:ℝ)+11))) := ⟨_, rfl⟩
  have hσB : ∀ D, |σ D| ≤ B := fun D => by
    rw [hσ, hB]; show |τ D * (b/(2*((q:ℝ)+11)))| ≤ _
    rw [abs_mul, abs_of_pos (by positivity : 0 < (b:ℝ)/(2*((q:ℝ)+11))), mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hτ D) (by positivity)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ D ∈ Ico (16*u) (20*u), σ D := ⟨_, rfl⟩
  have hSB : |S| ≤ 4*u*B := by
    rw [hS]
    calc |∑ D ∈ Ico (16*u) (20*u), σ D| ≤ ∑ D ∈ Ico (16*u) (20*u), B := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D _ => hσB D)
      _ = _ := by rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 20*u - 16*u = 4*u by omega]; push_cast; ring
  obtain ⟨c, hc⟩ : ∃ c, c = -2*S/(32*u-1) := ⟨_, rfl⟩
  have d0 : (0:ℝ) < 32*u-1 := by linarith
  have hcB : |c| ≤ B := by
    rw [hc, abs_div, abs_of_pos d0, div_le_iff₀ d0, abs_mul, show |(-2:ℝ)| = 2 by norm_num]
    nlinarith [mul_nonneg B0 (by linarith : (0:ℝ) ≤ u - 1)]
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun D => if D < 16*u then c else σ D := ⟨_, rfl⟩
  have hhB : ∀ D, |h D| ≤ B := fun D => by
    rw [hh]; show |if D < 16*u then c else σ D| ≤ B
    split
    · exact hcB
    · exact hσB D
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℝ, δ = fun k => h (Nat.dist (zl k) (zr (20*u) k)) := ⟨_, rfl⟩
  have hδB : ∀ k, |δ k| ≤ B := fun k => by rw [hδ]; exact hhB _
  have hsum : ∑ k ∈ range (2*(20*u)-1), δ k = 0 := by
    have h1 : ∑ D ∈ range (20*u), h D = 16*u*c + S := by
      rw [← sum_range_add_sum_Ico h (show 16*u ≤ 20*u by omega), hS, hh]
      congr 1
      · rw [sum_congr rfl fun D hD => if_pos (mem_range.1 hD), sum_const, card_range, nsmul_eq_mul]; push_cast; ring
      · exact sum_congr rfl fun D hD => if_neg (by have := (mem_Ico.1 hD).1; omega)
    have h2 : ∑ D ∈ range (20*u), h D = ∑ D ∈ range (20*u-1), h (D+1) + h 0 := by
      conv_lhs => rw [show 20*u = 20*u-1+1 by omega, sum_range_succ']
    have h3 : h 0 = c := by rw [hh]; exact if_pos (by omega)
    have h4 : ∑ k ∈ range (2*(20*u)-1), δ k = h 0 + 2 * ∑ D ∈ range (20*u-1), h (D+1) := by rw [hδ]; exact sum_dist h (by omega)
    have h5 : c*(32*u-1) = -2*S := by rw [hc]; field_simp
    rw [h4]; linarith
  refine ⟨δ, fun k => by rw [← hB]; exact hδB k, hsum, fun x => ?_, fun d => ?_, fun D s h1 h2 hs => ?_⟩
  · -- labels
    have e : ∑ k ∈ range (2*(20*u)-1), δ k * labZ hu hb q P₀ P₁ k x = ∑ i : Fin (q+12), ∑ k ∈ range (2*(20*u)-1), δ k * mean (bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k)) fun a => ch ((a:ℕ) = x) := by
      simp only [labZ_eq, mul_add, sum_add_distrib, ← sum_mul, hsum, zero_mul, zero_add, mul_sum]
      exact sum_comm
    have h1 : ∀ i : Fin (q+12), |∑ k ∈ range (2*(20*u)-1), δ k * mean (bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k)) fun a => ch ((a:ℕ) = x)| ≤ B * (2/b) := fun i => by
      refine abs_comb hδB (fun k => mean_nn _ fun _ => ch_nn _) ((sum_bl hu hb (F := fun y => ch (y = x)) (fun _ => ch_nn _) (fun k => if (i.1+1) % 2 = 0 then zl k else zr (20*u) k)
        (fun k hk => ?_) fun f => ?_).trans ?_)
      · have := z_diff (N := 20*u) (k := k) (by rw [mem_range] at hk; omega)
        split
        · exact this.1
        · exact this.2.1
      · split
        · exact sum_zl (by omega) f
        · exact sum_zr (by omega) f
      · have h2 : ∑ y ∈ range (20*(u*b)), ch (y = x) ≤ 1 := by
          have : ∀ y, ch (y = x) = if y = x then 1 else 0 := fun y => by unfold ch; congr
          simp only [this, sum_ite_eq']; split <;> norm_num
        calc 2/(b:ℝ) * ∑ y ∈ range (20*(u*b)), ch (y = x) ≤ 2/b * 1 := by gcongr
          _ = _ := mul_one _
    rw [e]
    calc |∑ i : Fin (q+12), ∑ k ∈ range (2*(20*u)-1), δ k * mean (bl hu hb (if (i.1+1) % 2 = 0 then zl k else zr (20*u) k)) fun a => ch ((a:ℕ) = x)|
        ≤ ∑ _i : Fin (q+12), B * (2/b) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h1 i)
      _ = T * ((q+12)/(q+11)) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hB]; push_cast; field_simp; ring
      _ ≤ T * 2 := by gcongr; rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
      _ = _ := by ring
  · -- all lengths
    simp only [lenZ_eq, mul_add, sum_add_distrib]
    have h1 := abs_comb hδB (fun k => mean_nn _ fun _ => mean_nn _ fun _ => ch_nn _) (sum_E0 hu hb P₀ d)
    have h2 := abs_comb hδB (fun k => mean_nn _ fun _ => mean_nn _ fun _ => ch_nn _) (sum_E1 hu hb q P₁ d)
    have h3 := abs_comb hδB (fun k => Phi_nn hu hb _ _ d) (sum_Phi hu hb d)
    have e : ∑ k ∈ range (2*(20*u)-1), δ k * (((q+11 : ℕ):ℝ) * Phi hu hb (zl k) (zr (20*u) k) d) = ((q:ℝ)+11) * ∑ k ∈ range (2*(20*u)-1), δ k * Phi hu hb (zl k) (zr (20*u) k) d := by
      rw [mul_sum]; push_cast; exact sum_congr rfl fun k _ => by ring
    rw [e]
    have h4 : |((q:ℝ)+11) * ∑ k ∈ range (2*(20*u)-1), δ k * Phi hu hb (zl k) (zr (20*u) k) d| ≤ ((q:ℝ)+11) * (B*(2/b)) := by
      rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : B*(4/b) + B*(4/b) + ((q:ℝ)+11)*(B*(2/b)) ≤ 2*T := by
      have : B*(4/b) + B*(4/b) + ((q:ℝ)+11)*(B*(2/b)) = T * (((q:ℝ)+15)/(q+11)) := by rw [hB]; field_simp; ring
      rw [this]
      calc T * (((q:ℝ)+15)/(q+11)) ≤ T * 2 := by gcongr; rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
        _ = _ := by ring
    exact ((abs_add _ _).trans (add_le_add ((abs_add _ _).trans (add_le_add h1 h2)) h4)).trans h5
  · -- long lengths
    have hd : 16*(u*b) ≤ D*b+s := by
      have : 16*u*b ≤ D*b := Nat.mul_le_mul_right b h1
      rw [mul_assoc] at this; omega
    have hd1 : 1 ≤ D*b+s := by have := Nat.mul_pos hu hb; omega
    have e0 : ∀ k, E0 hu hb P₀ k (D*b+s) = 0 := fun k => end_zero hP₀ _ hd
    have e1 : ∀ k, E1 hu hb q P₁ k (D*b+s) = 0 := fun k => end_zero hP₁ _ hd
    simp only [lenZ_eq, e0, e1, zero_add]
    have e : ∑ k ∈ range (2*(20*u)-1), δ k * (((q+11 : ℕ):ℝ) * Phi hu hb (zl k) (zr (20*u) k) (D*b+s)) =
        ((q:ℝ)+11) * ∑ k ∈ range (2*(20*u)-1), h (Nat.dist (zl k) (zr (20*u) k)) * Phi hu hb (zl k) (zr (20*u) k) (D*b+s) := by
      rw [mul_sum, hδ]; push_cast; exact sum_congr rfl fun k _ => by ring
    rw [e, sum_Phi_h hu hb h hd1, sum_tent hs, if_pos h2]
    have h3 : h D = σ D := by rw [hh]; exact if_neg (by omega)
    have h4 : (if D+1 < 20*u then h (D+1) * (s:ℝ) else 0) = σ (D+1) * s := by
      split
      · rw [hh]; congr 1; exact if_neg (by omega)
      · rw [hσ, show D+1 = 20*u by omega]; simp only [hN, zero_mul]
    rw [h3, h4, hσ]; field_simp; ring

end laws
end LargeTrees.LongChains
