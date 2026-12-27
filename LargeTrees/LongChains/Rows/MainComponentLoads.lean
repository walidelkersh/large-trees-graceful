import LargeTrees.LongChains.Rows.MainPatterns
import LargeTrees.LongChains.Tilts.TiltedVertices

/-!
# Classes 3/4: loads of the main components

Leaf plus connector have the label law of two ordinary vertices, and their three edges have the length law of three ordinary edges plus the excess
`θ(2D/N-1)`.
-/

noncomputable section

namespace LargeTrees.LongChains
open Finset Function RandomTree.Colour
open scoped Classical

section sums
variable {N m : ℕ} {θ B ω : ℝ} {w : ℕ → ℝ} {V : Type} [Fintype V] [DecidableEq V]

/-- Law of the block of a vertex. -/
def labP (hw : BaseW N w) (hN : 0 < N) (m : ℕ) (θ : ℝ) (κ h₀ : ℕ) (v : V) (j : ℕ) : ℝ :=
  mean (mlaw hw hN m V) fun z => ch (mblk N m θ κ ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v) = j)

/-- Law of the block difference of an edge, doubled at `0`. -/
def lenP (hw : BaseW N w) (hN : 0 < N) (m : ℕ) (θ : ℝ) (κ h₀ : ℕ) (v : V) (D : ℕ) : ℝ :=
  dbl D * mean (mlaw hw hN m V) fun z => ch (mdif N m θ κ ((h₀ + z.1.2) % 2) z.1.1 (z.2.1 v) (z.2.2 v) = D)

theorem Slow.om0 (hs : Slow N m θ w B ω) (h0 : 0 ≤ θ) : 0 ≤ ω := by
  refine (abs_nonneg _).trans (hs.slow 0 0 (Nat.zero_le _) (Nat.zero_le _) ?_)
  have h2 : (0:ℝ) ≤ min ((0:ℕ):ℝ) (2*N-(0:ℕ)) := le_min (by simp) (by push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)])
  have h3 := mul_nonneg h0 h2
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [sub_self, abs_zero]; linarith

/-- Two kinds with opposite displacements. -/
def Opp (κ κ' : ℕ) : Prop := κ = 1 ∧ κ' = 2 ∨ κ = 4 ∧ κ' = 5

theorem Opp.sgn {κ κ' : ℕ} (o : Opp κ κ') (h : ℕ) : sgn κ h = 1 ∧ sgn κ' h = -1 ∨ sgn κ h = -1 ∧ sgn κ' h = 1 := by
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨sgn1 h, sgn2 h⟩
  · unfold LongChains.sgn
    rcases Nat.mod_two_eq_zero_or_one h with e | e
    · exact .inl ⟨if_pos (.inr ⟨by omega, by omega⟩), if_neg (by omega)⟩
    · exact .inr ⟨if_neg (by omega), if_pos (.inr ⟨by omega, by omega⟩)⟩

theorem tcnt_two {c : Bool} (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {s s' : ℝ} (o : s = 1 ∧ s' = -1 ∨ s = -1 ∧ s' = 1) {i : ℕ} (hi : i ≤ 1) {j : ℕ} (hj : j < N) :
    |tcnt c N m θ s i w j + tcnt c N m θ s' i w j - 2*(w (2*j) + w (2*j+1))| ≤ B*(12*θ^2 + 4/(2*m+1)) + 16*ω := by
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact tcnt_sum hN h0 h1 hs hi hi hj
  · rw [add_comm (tcnt c N m θ (-1) i w j)]; exact tcnt_sum hN h0 h1 hs hi hi hj

theorem labT_sum (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) (v v' : V) {h₀ h₀' κ κ' : ℕ} (o : Opp κ κ') (hh : h₀ ≤ 1) (hh' : h₀' ≤ 1) {j : ℕ} (hj : j < N) :
    |labP hw hN m θ κ h₀ v j + labP hw hN m θ κ' h₀' v' j - 2*(w (2*j) + w (2*j+1))| ≤ B*(12*θ^2 + 4/(2*m+1)) + 17*ω := by
  unfold labP
  rw [labT hw hN h0 h1 hs v hh (by unfold Opp at o; omega) hj, labT hw hN h0 h1 hs v' hh' (by unfold Opp at o; omega) hj]
  have ek : kc κ' = kc κ := by rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [ek]
  have a := tcnt_two (c := kc κ) hN h0 h1 hs (o.sgn 0) zero_le_one hj
  have b := tcnt_two (c := kc κ) hN h0 h1 hs (o.sgn 1) le_rfl (show N-1-j < N by omega)
  have e1 : w (2*(N-1-j)) = w (2*j) := by rw [← hw.sym (2*j) (by omega)]; congr 1; omega
  have e2 : |w (2*(N-1-j)+1) - w (2*j+1)| ≤ ω := by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have z1 : w (2*(N-1-0)+1) = 0 := by rw [show 2*(N-1-0)+1 = 2*N-1 by omega]; exact hw.top
      have z2 : w (2*0+1) = 0 := Classical.byContradiction fun h => by have := (hs.supp _ h).1; omega
      rw [z1, z2, sub_self, abs_zero]; exact hs.om0 h0

    · rw [show 2*(N-1-j)+1 = 2*N-2-(2*j-1) by omega, hw.sym (2*j-1) (by omega)]
      by_cases h2 : 2*j+1 ≤ 2*N-2
      · refine hs.slow (2*j-1) (2*j+1) (by omega) h2 ?_
        have : ((2*j-1 : ℕ):ℝ) - ((2*j+1 : ℕ):ℝ) = -2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [this, abs_neg, abs_two]
        have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
        have : (0:ℝ) ≤ min ((2*j-1 : ℕ):ℝ) (2*N-((2*j-1 : ℕ):ℝ)) := le_min (Nat.cast_nonneg _) (by
          have : ((2*j-1 : ℕ):ℝ) ≤ ((2*N : ℕ):ℝ) := by exact_mod_cast (by omega : 2*j-1 ≤ 2*N)
          push_cast at this ⊢; linarith)
        have := mul_nonneg h0 this
        linarith
      · have z1 : w (2*j-1) = 0 := Classical.byContradiction fun h => by have := (hs.supp _ h).2; omega
        have z2 : w (2*j+1) = 0 := by rw [show 2*j+1 = 2*N-1 by omega]; exact hw.top
        rw [z1, z2, sub_self, abs_zero]; exact hs.om0 h0

  rw [e1] at b
  rw [abs_le] at a b e2 ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, e2.1, e2.2]

theorem slope_sum (hN : 0 < N) {D : ℕ} (hD : D < N) : |slope (2*N) (N-1-D : ℕ) + slope (2*N) (N-1+D : ℕ) - (4*D/N - 2)| ≤ 4/N := by
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  have d0 : (0:ℝ) ≤ D := Nat.cast_nonneg D
  have dN : (D:ℝ) + 1 ≤ N := by exact_mod_cast hD
  have c1 : ((N-1-D : ℕ):ℝ) = N - 1 - D := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have c2 : ((N-1+D : ℕ):ℝ) = N - 1 + D := by push_cast [Nat.cast_sub (show 1 ≤ N by omega)]; ring
  have s1 : slope (2*N) (N-1-D : ℕ) = 2*(D+1)/N - 1 := by
    rw [c1, slope_left (by positivity) (by linarith) (by linarith)]; field_simp; ring
  have s2 : slope (2*N) (N-1+D : ℕ) = |2*((D:ℝ)-1)/N| - 1 := by
    rw [c2]; unfold slope
    rw [show 4*((N:ℝ)-1+D)/(2*N) - 2 = 2*((D:ℝ)-1)/N by field_simp; ring, min_eq_right]
    have : |2*((D:ℝ)-1)/N| ≤ 2 := by rw [abs_div, abs_of_pos n0, div_le_iff₀ n0, abs_le]; constructor <;> linarith
    linarith
  rw [s1, s2]
  rcases Nat.eq_zero_or_pos D with rfl | hD0
  · rw [show 2*(((0:ℕ):ℝ)-1)/N = -(2/N) by push_cast; ring, abs_neg, abs_of_pos (show 0 < 2/(N:ℝ) by positivity)]
    rw [show 2*(((0:ℕ):ℝ)+1)/N - 1 + (2/(N:ℝ) - 1) - (4*((0:ℕ):ℝ)/N - 2) = 4/N by push_cast; ring, abs_of_pos (show 0 < 4/(N:ℝ) by positivity)]
  · have d1 : (1:ℝ) ≤ D := by exact_mod_cast hD0
    rw [abs_of_nonneg (div_nonneg (by linarith) n0.le), show 2*((D:ℝ)+1)/N - 1 + (2*((D:ℝ)-1)/N - 1) - (4*D/N - 2) = 0 by ring, abs_zero]; positivity

theorem lenT_sum (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) (v v' : V) {h₀ h₀' : ℕ} (hh : h₀ ≤ 1) (hh' : h₀' ≤ 1) {D : ℕ} (hD : D < N) :
    |lenP hw hN m θ 1 h₀ v D + 2*lenP hw hN m θ 2 h₀' v' D - w (N-1-D)*(6 + θ*(2*D/N - 1))| ≤ B*(18*θ^2 + 34*θ*(2*m+1)/N + 80/(2*m+1)) + 32*ω := by
  unfold lenP
  rw [lenT hw hN h0 h1 hs v hh (by decide) hD, lenT hw hN h0 h1 hs v' hh' (by decide) hD]
  simp only [ sgn1, sgn2, show kc 1 = false from rfl, show kc 2 = false from rfl]
  have a0 := tdef_sum (c := false) (K := N-1-D) hN h0 h1 hs (i := 0) (i' := 0) zero_le_one zero_le_one
  have a1 := tdef_sum (c := false) (K := N-1-D) hN h0 h1 hs (i := 1) (i' := 1) le_rfl le_rfl
  have b0 := tdef_sum (c := false) (K := N-1+D) hN h0 h1 hs (i := 0) (i' := 0) zero_le_one zero_le_one
  have b1 := tdef_sum (c := false) (K := N-1+D) hN h0 h1 hs (i := 1) (i' := 1) le_rfl le_rfl
  have e : w (N-1+D) = w (N-1-D) := by rw [← hw.sym (N-1-D) (by omega)]; congr 1; omega
  rw [e] at b0 b1
  simp only [slk, cond_false] at a0 a1 b0 b1
  have n0 : (0:ℝ) < N := by exact_mod_cast hN
  obtain ⟨r, hr⟩ : ∃ r, r = slope (2*N) (N-1-D : ℕ) + slope (2*N) (N-1+D : ℕ) - (4*D/N - 2) := ⟨_, rfl⟩
  have hr' : |r| ≤ 4/N := by rw [hr]; exact slope_sum hN hD
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have hx : |w (N-1-D) * (θ/2 * r)| ≤ B*(2*θ*(2*m+1)/N) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (hs.nn _), abs_of_nonneg (by positivity : 0 ≤ θ/2)]
    refine mul_le_mul (hs.le _) ?_ (by positivity) B0
    calc θ/2*|r| ≤ θ/2*(4/N) := by gcongr
      _ = 2*θ*1/N := by ring
      _ ≤ _ := by gcongr; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hs1 : slope (2*N) (N-1+D : ℕ) = r + (4*D/N - 2) - slope (2*N) (N-1-D : ℕ) := by rw [hr]; ring
  rw [hs1] at b0 b1
  have hf : B*(18*θ^2 + 34*θ*(2*m+1)/N + 80/(2*m+1)) + 32*ω = 2*(B*(9*θ^2 + 16*θ*(2*m+1)/N + 40/(2*m+1)) + 16*ω) + B*(2*θ*(2*m+1)/N) := by ring
  have key : w (N-1-D)*(6 + θ*(2*D/N - 1)) = w (N-1-D)*(3 + θ/2*slope (2*N) (N-1-D : ℕ)) + w (N-1-D)*(3 + θ/2*(r + (4*D/N - 2) - slope (2*N) (N-1-D : ℕ))) - w (N-1-D)*(θ/2*r) := by ring
  rw [hf, key]
  generalize w (N-1-D)*(3 + θ/2*slope (2*N) (N-1-D : ℕ)) = X at *
  generalize w (N-1-D)*(3 + θ/2*(r + (4*D/N - 2) - slope (2*N) (N-1-D : ℕ))) = Y at *
  generalize w (N-1-D)*(θ/2*r) = Z at *
  generalize B*(9*θ^2 + 16*θ*(2*m+1)/N + 40/(2*m+1)) + 16*ω = E at *
  generalize B*(2*θ*(2*m+1)/N) = F at *
  rw [abs_le] at a0 a1 b0 b1 hx ⊢
  obtain ⟨a01, a02⟩ := a0; obtain ⟨a11, a12⟩ := a1; obtain ⟨b01, b02⟩ := b0; obtain ⟨b11, b12⟩ := b1; obtain ⟨x1, x2⟩ := hx
  clear hr hr' hs1 key hf e hs hw
  constructor <;> linarith

end sums

end LargeTrees.LongChains
