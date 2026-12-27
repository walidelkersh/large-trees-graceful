import LargeTrees.LongChains.Boundary.Bundle
import LargeTrees.LongChains.Forks.Slopes

/-!
# Classes 3/4: the bundle of eight forks

`fkb l`: eight forks (`fork_gain`), and a path that runs down and up the slopes `slp 32, …, slp 0, …, slp 32` and dwells `24·2l` packets at each of them. Two flanks are at least `2l-1` packets apart.
**`fkb_ok`**; **`fkb_gain`**: lengths exceed half the labels by `1/20`; **`fkb_cen`**: the centres carry at most the fraction `1/(6l)` of the labels, so their density is as small as wanted.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

abbrev FkC := Fin 8 × (Fin 33 ⊕ (Fin 32 ⊕ Unit))
abbrev FkF := Fin 8 × (Fin 32 ⊕ (Fin 32 ⊕ Unit))

/-- Index of the slope of a centre. -/
def cix : FkC → ℕ
  | (_, .inl i) => i
  | (_, .inr (.inl i)) => i+1
  | (_, .inr (.inr _)) => 8
def csd : FkC → Bool
  | (_, .inl i) => decide (i.1 % 2 = 1)
  | (_, .inr (.inl i)) => decide ((i.1+1) % 2 = 1)
  | (_, .inr (.inr _)) => true
/-- Slot of a centre inside a block of the path. -/
def csl : FkC → ℕ
  | (φ, .inl _) => φ
  | (φ, .inr (.inl _)) => 8 + φ
  | (φ, .inr (.inr _)) => 16 + φ
/-- Second arm. -/
def armB (φ : Fin 8) (i : ℕ) (h : i ≤ 32) : FkC := if h0 : i = 0 then (φ, .inl 0) else (φ, .inr (.inl ⟨i-1, by omega⟩))
def fe1 : FkF → FkC
  | (φ, .inl i) => (φ, .inl i.castSucc)
  | (φ, .inr (.inl i)) => armB φ i i.2.le
  | (φ, .inr (.inr _)) => (φ, .inl 0)
def fe2 : FkF → FkC
  | (φ, .inl i) => (φ, .inl i.succ)
  | (φ, .inr (.inl i)) => (φ, .inr (.inl i))
  | (φ, .inr (.inr _)) => (φ, .inr (.inr ()))
/-- Slope index of a block. -/
def ixb (β : ℕ) : ℕ := if β < 33 then 32-β else β-33
def cw (x : FkC × Bool) : ℕ := (if x.2 then 33 + cix x.1 else 32 - cix x.1)*24 + csl x.1

def fkb (l : ℕ) : Fk FkC FkF where
  ac c := slp (cix c)
  sc := csd
  e1 := fe1
  e2 := fe2
  n := 66*(24*(2*l))
  ap p := slp (ixb (p/(24*(2*l))))
  fl x := cw x*(2*l) + if csd x.1 then 2 else 3

theorem cix_le (c : FkC) : cix c ≤ 32 := by rcases c with ⟨φ, i | i | i⟩ <;> simp only [cix] <;> omega
theorem csl_lt (c : FkC) : csl c < 24 := by rcases c with ⟨φ, i | i | i⟩ <;> simp only [csl] <;> omega

theorem cw_div (x : FkC × Bool) : cw x / 24 = if x.2 then 33 + cix x.1 else 32 - cix x.1 := by
  unfold cw; have := csl_lt x.1; omega

theorem ixb_cw (x : FkC × Bool) : ixb (cw x / 24) = cix x.1 := by
  rw [cw_div]; have := cix_le x.1; unfold ixb
  rcases x with ⟨c, _ | _⟩ <;> dsimp only at * <;> split_ifs <;> simp at * <;> omega

theorem cw_inj {x y : FkC × Bool} (h : cw x = cw y) : x = y := by
  have h1 : cix x.1 = cix y.1 := by rw [← ixb_cw, ← ixb_cw, h]
  have h2 := cw_div x; have h3 := cw_div y
  rw [h, h3] at h2
  have h4 : csl x.1 = csl y.1 := by
    unfold cw at h; rw [← h2] at h; omega
  have k1 := cix_le x.1; have k2 := cix_le y.1
  obtain ⟨c, σ⟩ := x; obtain ⟨c', σ'⟩ := y
  dsimp only at *
  have h5 : σ = σ' := by rcases σ <;> rcases σ' <;> simp at * <;> omega
  subst h5
  refine Prod.ext ?_ rfl
  rcases c with ⟨φ, i | i | i⟩ <;> rcases c' with ⟨φ', i' | i' | i'⟩ <;> simp only [cix, csl] at h1 h4 <;> dsimp only
  · rw [Fin.ext h1, Fin.ext h4]
  · omega
  · omega
  · omega
  · rw [show i = i' from Fin.ext (by omega), show φ = φ' from Fin.ext (by omega)]
  · omega
  · omega
  · omega
  · rw [show φ = φ' from Fin.ext (by omega)]

theorem armB_ix (φ : Fin 8) (i : ℕ) (h : i ≤ 32) : cix (armB φ i h) = i ∧ csd (armB φ i h) = decide (i % 2 = 1) := by
  unfold armB
  split_ifs with h0
  · subst h0; exact ⟨rfl, rfl⟩
  · constructor
    · show i - 1 + 1 = i; omega
    · show decide ((i-1+1) % 2 = 1) = _; rw [Nat.sub_add_cancel (by omega)]

variable {l : ℕ}

theorem fkb_div (hl : 3 ≤ l) (x : FkC × Bool) : (fkb l).fl x / (2*l) = cw x := by
  show (cw x*(2*l) + _) / (2*l) = _
  rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by split_ifs <;> omega), add_zero]

theorem flip_odd (n : ℕ) : decide ((n+1) % 2 = 1) = !decide (n % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have : (n+1) % 2 = 1 := by omega
    simp [h, this]
  · have : (n+1) % 2 = 0 := by omega
    simp [h, this]

/-- **The bundle is admissible.** -/
theorem fkb_ok (hl : 3 ≤ l) : (fkb l).Ok 1200 where
  ac1 c := ⟨le_trans (by norm_num) (slp_pos _).1, (slp_pos _).2⟩
  ap1 p := ⟨le_trans (by norm_num) (slp_pos _).1, (slp_pos _).2⟩
  flt x := by
    have h1 : cw x + 1 ≤ 66*24 := by unfold cw; have := csl_lt x.1; have := cix_le x.1; split_ifs <;> omega
    have h2 := Nat.mul_le_mul_right (2*l) h1
    show cw x*(2*l) + _ < 66*(24*(2*l))
    rw [Nat.succ_mul, mul_assoc] at h2
    split_ifs <;> omega
  gap x y h1 h2 := by
    refine cw_inj ?_
    change cw x*(2*l) + _ ≤ cw y*(2*l) + _ + 2 at h1
    change cw y*(2*l) + _ ≤ cw x*(2*l) + _ + 2 at h2
    rcases lt_trichotomy (cw x) (cw y) with h | h | h
    · have := Nat.mul_le_mul_right (2*l) (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this
      split_ifs at h1 h2 <;> omega
    · exact h
    · have := Nat.mul_le_mul_right (2*l) (Nat.succ_le_of_lt h); rw [Nat.succ_mul] at this
      split_ifs at h1 h2 <;> omega
  fs c σ := by
    show slp (ixb ((fkb l).fl (c, σ) / (24*(2*l)))) = slp (cix c)
    rw [mul_comm 24, ← Nat.div_div_eq_div_mul, fkb_div hl, ixb_cw]
  par c σ := by
    show decide ((cw (c, σ)*(2*l) + if csd c then 2 else 3) % 2 = 1) = !csd c
    have : cw (c, σ)*(2*l) % 2 = 0 := by rw [mul_left_comm]; exact Nat.mul_mod_right _ _
    cases csd c
    · have h : (cw (c, σ)*(2*l) + 3) % 2 = 1 := by omega
      simpa using h
    · have h : (cw (c, σ)*(2*l) + 2) % 2 = 0 := by omega
      simpa using h
  es e := by
    rcases e with ⟨φ, i | i | i⟩
    · show decide ((i.1+1) % 2 = 1) = !decide (i.1 % 2 = 1); exact flip_odd _
    · show decide ((i.1+1) % 2 = 1) = !csd (armB φ i i.2.le); rw [(armB_ix _ _ _).2]; exact flip_odd _
    · rfl
  einj e e' hne := by
    -- the second end determines the edge; the first end has a smaller index or is the centre
    have d2 : fe2 e = fe2 e' → e = e' := by
      rcases e with ⟨φ, i | i | i⟩ <;> rcases e' with ⟨φ', i' | i' | i'⟩ <;> intro h <;> simp only [fe2, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, Fin.succ_inj, and_true] at h
      · rw [h.1, h.2]
      · rw [h.1, h.2]
      · rw [h]
    have lev : ∀ e, cix (fe1 e) < cix (fe2 e) := fun e => by
      rcases e with ⟨φ, i | i | i⟩
      · show i.1 < i.1 + 1; omega
      · show cix (armB φ i i.2.le) < i.1 + 1; rw [(armB_ix _ _ _).1]; omega
      · show 0 < 8; norm_num
    rintro (⟨-, h⟩ | ⟨h1, h2⟩)
    · exact hne (d2 h)
    · have a1 := lev e; have a2 := lev e'
      change fe1 e = fe2 e' at h1; change fe2 e = fe1 e' at h2
      rw [h1, h2] at a1; omega

/-! ### Weights -/

theorem sum_blk (f : ℕ → ℝ) {B : ℕ} (hB : 0 < B) (k : ℕ) : ∑ p ∈ range (k*B), f (p/B) = B * ∑ β ∈ range k, f β := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    rw [sum_congr rfl fun r hr => by rw [mul_comm k B, Nat.mul_add_div hB, Nat.div_eq_of_lt (mem_range.1 hr), add_zero], sum_const, card_range, nsmul_eq_mul]

theorem sum_step (G : ℕ → ℕ → ℝ) (h0 : ∀ i, G i i = 0) {B : ℕ} (hB : 0 < B) (k : ℕ) : ∑ p ∈ range ((k+1)*B-1), G (p/B) ((p+1)/B) = ∑ β ∈ range k, G β (β+1) := by
  have inn (k : ℕ) : ∑ r ∈ range (B-1), G ((k*B+r)/B) ((k*B+r+1)/B) = 0 := sum_eq_zero fun r hr => by
    have := mem_range.1 hr
    rw [mul_comm k B, Nat.mul_add_div hB, add_assoc, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; exact h0 _
  induction k with
  | zero =>
    have := inn 0
    simpa only [zero_mul, zero_add, one_mul, range_zero, sum_empty] using this
  | succ k ih =>
    have e : (k+1+1)*B - 1 = ((k+1)*B - 1) + 1 + (B-1) := by have := Nat.le_mul_of_pos_left B (show 0 < k+1 from Nat.succ_pos k); rw [Nat.succ_mul (k+1)]; omega
    rw [e, sum_range_add, sum_range_succ, ih, sum_range_succ]
    have e2 : (k+1)*B - 1 + 1 = (k+1)*B := by have := Nat.le_mul_of_pos_left B (show 0 < k+1 from Nat.succ_pos k); omega
    rw [e2, inn, add_zero, Nat.mul_div_cancel _ hB]
    congr 2
    have : (k+1)*B - 1 = B*k + (B-1) := by rw [Nat.succ_mul, mul_comm k B]; omega
    rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega), add_zero]

/-- Balance of an edge between the slopes with the indices `i`, `j`. -/
def Fc (i j : ℕ) : ℝ := 1/((slp i : ℝ) + slp j) - (1/(slp i : ℝ) + 1/slp j)/4

theorem Fc_self (i : ℕ) : Fc i i = 0 := by
  have : (0:ℝ) < slp i := by exact_mod_cast (by norm_num : 0 < 6).trans_le (slp_pos i).1
  unfold Fc; field_simp; ring
theorem Fc_symm (i j : ℕ) : Fc i j = Fc j i := by unfold Fc; rw [add_comm (slp i : ℝ), add_comm (1/(slp i : ℝ))]

theorem sum_ixb (f : ℕ → ℝ) : ∑ β ∈ range 66, f (ixb β) = 2 * ∑ i ∈ range 33, f i := by
  rw [show 66 = 33 + 33 from rfl, sum_range_add, two_mul]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => by unfold ixb; rw [if_neg (by omega), Nat.add_sub_cancel_left])
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  unfold ixb; rw [if_pos (by omega)]; congr 1; omega

theorem sum_turn : ∑ β ∈ range 65, Fc (ixb β) (ixb (β+1)) = 2 * ∑ i ∈ range 32, Fc i (i+1) := by
  rw [show 65 = 32 + 1 + 32 from rfl, sum_range_add, sum_range_succ, two_mul]
  have h1 : Fc (ixb 32) (ixb (32+1)) = 0 := Fc_self 0
  rw [h1, add_zero]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i _ => by unfold ixb; rw [if_neg (by omega), if_neg (by omega)]; congr 1 <;> omega)
  rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  unfold ixb; rw [if_pos (by omega), if_pos (by omega), Fc_symm]; congr 1 <;> omega

/-- Weights of the path. -/
theorem path_lab (hl : 3 ≤ l) : ∑ p ∈ range (fkb l).n, 1/((fkb l).ap p : ℝ) = 96*l*∑ i ∈ range 33, 1/(slp i : ℝ) := by
  have h := sum_blk (fun β => 1/(slp (ixb β) : ℝ)) (B := 24*(2*l)) (by omega) 66
  refine h.trans ?_
  rw [sum_ixb fun i => 1/(slp i : ℝ)]; push_cast; ring

theorem path_len (hl : 3 ≤ l) : ∑ p ∈ range ((fkb l).n-1), 1/(((fkb l).ap p : ℝ) + (fkb l).ap (p+1)) = 2*∑ i ∈ range 32, Fc i (i+1) + (∑ p ∈ range (fkb l).n, 1/((fkb l).ap p : ℝ))/2 - 1/(2*slp 32) := by
  have hB : 0 < 24*(2*l) := by omega
  have h1 := sum_step (fun β β' => Fc (ixb β) (ixb β')) (fun i => Fc_self _) hB 65
  rw [sum_turn] at h1
  have hn : (fkb l).n = (65+1)*(24*(2*l)) := rfl
  have h2 : ∑ p ∈ range ((fkb l).n-1), 1/(((fkb l).ap p : ℝ) + (fkb l).ap (p+1)) = ∑ p ∈ range ((65+1)*(24*(2*l))-1), Fc (ixb (p/(24*(2*l)))) (ixb ((p+1)/(24*(2*l)))) +
      (∑ p ∈ range ((fkb l).n-1), 1/((fkb l).ap p : ℝ) + ∑ p ∈ range ((fkb l).n-1), 1/((fkb l).ap (p+1) : ℝ))/4 := by
    rw [hn, ← sum_add_distrib, sum_div, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    show 1/((slp (ixb (p/(24*(2*l)))) : ℝ) + slp (ixb ((p+1)/(24*(2*l))))) = Fc _ _ + (1/(slp (ixb (p/(24*(2*l)))) : ℝ) + 1/(slp (ixb ((p+1)/(24*(2*l)))) : ℝ))/4
    unfold Fc; ring
  have n1 : (fkb l).n = (fkb l).n - 1 + 1 := by rw [hn]; omega
  have h3 : ∑ p ∈ range (fkb l).n, 1/((fkb l).ap p : ℝ) = ∑ p ∈ range ((fkb l).n-1), 1/((fkb l).ap p : ℝ) + 1/slp 32 := by
    conv_lhs => rw [n1]
    rw [sum_range_succ]
    congr 3
    show slp (ixb (((65+1)*(24*(2*l))-1)/(24*(2*l)))) = slp 32
    have : (65+1)*(24*(2*l))-1 = 24*(2*l)*65 + (24*(2*l)-1) := by omega
    rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt (by omega)]; rfl
  have h4 : ∑ p ∈ range (fkb l).n, 1/((fkb l).ap p : ℝ) = ∑ p ∈ range ((fkb l).n-1), 1/((fkb l).ap (p+1) : ℝ) + 1/slp 32 := by
    conv_lhs => rw [n1]
    rw [sum_range_succ']
    congr 3
    show slp (ixb (0/(24*(2*l)))) = slp 32
    rw [Nat.zero_div]; rfl
  rw [h2, h1]
  have e : 1/(2*(slp 32 : ℝ)) = 1/slp 32/2 := by rw [one_div, one_div, mul_inv]; ring
  rw [e]; linarith

theorem cen_sum : ∑ c, 1/((fkb l).ac c : ℝ) = 8*(2*∑ i ∈ range 33, 1/(slp i : ℝ) - 1/slp 0 + 1/14) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ φ : Fin 8, ∑ k, 1/((fkb l).ac (φ, k) : ℝ) = 2*∑ i ∈ range 33, 1/(slp i : ℝ) - 1/slp 0 + 1/14 := fun φ => by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin 33, 1/((fkb l).ac (φ, .inl i) : ℝ) = ∑ i ∈ range 33, 1/(slp i : ℝ) := Fin.sum_univ_eq_sum_range (fun i => 1/(slp i : ℝ)) 33
    have h2 : ∑ i : Fin 32, 1/((fkb l).ac (φ, .inr (.inl i)) : ℝ) = ∑ i ∈ range 32, 1/(slp (i+1) : ℝ) := Fin.sum_univ_eq_sum_range (fun i => 1/(slp (i+1) : ℝ)) 32
    have h3 : ∑ i : Unit, 1/((fkb l).ac (φ, .inr (.inr i)) : ℝ) = 1/14 := by
      rw [Fintype.sum_unique]; show 1/((slp 8 : ℕ) : ℝ) = 1/14; rw [show slp 8 = 14 from rfl]; norm_num
    rw [h1, h2, h3, sum_range_succ' (fun i => 1/(slp i : ℝ)) 32]; ring
  rw [sum_congr rfl fun φ _ => h φ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem fork_len : ∑ e, 1/(((fkb l).ac ((fkb l).e1 e) : ℝ) + (fkb l).ac ((fkb l).e2 e)) = 8*(2*∑ i ∈ range 32, 1/((slp i : ℝ) + slp (i+1)) + 1/((slp 0 : ℝ) + 14)) := by
  rw [Fintype.sum_prod_type]
  have h : ∀ φ : Fin 8, ∑ k, 1/(((fkb l).ac ((fkb l).e1 (φ, k)) : ℝ) + (fkb l).ac ((fkb l).e2 (φ, k))) = 2*∑ i ∈ range 32, 1/((slp i : ℝ) + slp (i+1)) + 1/((slp 0 : ℝ) + 14) := fun φ => by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ i : Fin 32, 1/(((fkb l).ac ((fkb l).e1 (φ, .inl i)) : ℝ) + (fkb l).ac ((fkb l).e2 (φ, .inl i))) = ∑ i ∈ range 32, 1/((slp i : ℝ) + slp (i+1)) := Fin.sum_univ_eq_sum_range (fun i => 1/((slp i : ℝ) + slp (i+1))) 32
    have h2 : ∑ i : Fin 32, 1/(((fkb l).ac ((fkb l).e1 (φ, .inr (.inl i))) : ℝ) + (fkb l).ac ((fkb l).e2 (φ, .inr (.inl i)))) = ∑ i ∈ range 32, 1/((slp i : ℝ) + slp (i+1)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => 1/((slp i : ℝ) + slp (i+1))) 32]
      refine sum_congr rfl fun i _ => ?_
      show 1/((slp (cix (armB φ i i.2.le)) : ℝ) + slp (i.1+1)) = _
      rw [(armB_ix _ _ _).1]
    have h3 : ∑ i : Unit, 1/(((fkb l).ac ((fkb l).e1 (φ, .inr (.inr i))) : ℝ) + (fkb l).ac ((fkb l).e2 (φ, .inr (.inr i)))) = 1/((slp 0 : ℝ) + 14) := by
      rw [Fintype.sum_unique]; show 1/((slp 0 : ℝ) + ((slp 8 : ℕ) : ℝ)) = _; rw [show slp 8 = 14 from rfl]; norm_num
    rw [h1, h2, h3]; ring
  rw [sum_congr rfl fun φ _ => h φ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- Label and length weight of the bundle. -/
def LamB (l : ℕ) : ℝ := ∑ j, (if (fkb l).bun.ce j then 3 else 1) / ((fkb l).bun.a j : ℝ)
def LenB (l : ℕ) : ℝ := ∑ e, 1/(((fkb l).bun.a ((fkb l).bun.l e) : ℝ) + (fkb l).bun.a ((fkb l).bun.r e))

/-- **Gain of the bundle.** -/
theorem fkb_gain (hl : 3 ≤ l) : LamB l/2 + 1/20 ≤ LenB l := by
  unfold LamB LenB
  rw [(fkb_ok hl).bun_lab, (fkb_ok hl).bun_len, path_len hl, cen_sum, fork_len]
  have h := fork_gain
  have e : ∑ i ∈ range 32, Fc i (i+1) = ∑ i ∈ range 32, (1/((slp i : ℝ) + slp (i+1)) - (1/(slp i : ℝ) + 1/slp (i+1))/4) := rfl
  rw [e]; linarith

/-- **Few centres.** -/
theorem fkb_cen (hl : 3 ≤ l) : 6*l*∑ j, (if (fkb l).bun.ce j then 1 else 0) / ((fkb l).bun.a j : ℝ) ≤ LamB l := by
  unfold LamB
  rw [(fkb_ok hl).bun_lab, Fk.bun_cen, path_lab hl]
  have h0 : 0 ≤ ∑ c, 1/((fkb l).ac c : ℝ) := sum_nonneg fun c _ => by positivity
  have h1 : ∑ c, 1/((fkb l).ac c : ℝ) ≤ 16*∑ i ∈ range 33, 1/(slp i : ℝ) := by
    rw [cen_sum, show slp 0 = 6 from rfl]; norm_num; linarith
  have l0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 6*l)
  linarith
end LargeTrees.LongChains
