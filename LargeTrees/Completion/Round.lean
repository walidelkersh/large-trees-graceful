import Graceful.Five
import LargeTrees.Completion.Codegree

/-! D.3 §§4–5. Adapted from Dumas Graceful/Perfect.round_perfect and
Graceful/UniformCompletion.rounding. We use Dumas's rounding theorem
unchanged, with one objective, rank 14, scale 3n and pair bound 2352 C. -/
noncomputable section
namespace LargeTrees.Completion
open Finset Function Slot
open scoped Classical
variable {n : ℕ}
open RandomTree.Rounding RandomTree.Fractional

def FractionalMatching (U : Finset (Slot n)) (C : ℝ) : Prop :=
  ∃ w ∈ box (PathIn U) (C/n^6), ∀ i, load (block U) w i = 1

def UniformMatching (U : Finset (Slot n)) (k : ℕ) (C : ℝ) : Prop :=
  ∀ V ⊆ U, V.card ≤ k → Tiled (bag V) → Balanced (profile (U \ V)) →
    FractionalMatching (U \ V) C

def RoundScale (n L : ℕ) (C : ℝ) :=
  ∃ ε : ℝ, 0 < ε ∧ threshold 1 14 (2352*C) 1 ε ≤ 3*n ∧ 294*ε*n ≤ L

variable {U R Q : Finset (Slot n)} {w : PathIn U → ℝ}
  {C ε : ℝ} {m : Mode} {k L : ℕ}

theorem link_bound (hu : Separated U) (hn : 0 < n) (hc : 0 < C) (hw : w ∈ box (PathIn U) (C/n^6))
    (i j : ↥U) (he : i ≠ j) : link (block U) w i j ≤ (2352*C)/(3*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [link_shared,matrix_shared]
  refine (sum_le_sum (fun z _ => hw.2 z)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (block_pair hu i j he))
    (by positivity : 0 ≤ C/(n:ℝ)^6)).trans
  push_cast
  apply le_of_eq
  field_simp
  ring

theorem row_packing (hu : Separated U) (hn : 0 < n) (hv : U.card ≤ 3*n) (hc : 0 < C)
    (hw : w ∈ box (PathIn U) (C/n^6)) (hl : ∀ i, load (block U) w i = 1) :
    Packing (block U) w (3*n) 14 (2352*C) := by
  refine ⟨?_,?_,by norm_num,by positivity,?_,?_,hw.1,fun i => (hl i).le,link_bound hu hn hc hw⟩
  · exact_mod_cast (show 1 ≤ 3*n by omega)
  · rw [Fintype.card_coe]
    exact_mod_cast hv
  · intro z; exact card_pos.mp (by rw [block_size];decide)
  intro z; rw [block_size]; norm_num

theorem matching_mass (hl : ∀ i, load (block U) w i = 1) : (U.card:ℝ) = (∑ z, w z)*14 := by
  have hm (z : PathIn U) : ∑ i, inc (block U) i z = (14:ℝ) := by
    simp only [inc, sum_boole, filter_univ_mem, block_size]
    norm_num
  calc
    _ = ∑ i, load (block U) w i := by simp [hl]
    _ = _ := by
      unfold load
      rw [sum_comm,sum_mul]
      simp only [← mul_sum,hm]

theorem FractionalMatching.round (hf : FractionalMatching U C) (hu : Separated U) (hn : 0 < n)
    (hv : U.card ≤ 3*n) (hc : 0 < C) (he : 0 < ε)
    (ht : threshold 1 14 (2352*C) 1 ε ≤ 3*n) :
    ∃ M : Finset (PathIn U), Matching (block U) M ∧
      (U.card:ℝ) - 42*ε*n ≤ 14*(M.card:ℝ) := by
  obtain ⟨w,hw,hl⟩ := hf
  have hp := row_packing hu hn hv hc hw hl
  have hlarge : threshold (Fintype.card Unit) 14 (2352*C) 1 ε ≤ 3*n := by simpa using ht
  obtain ⟨M,hm,hobj⟩ := RandomTree.Rounding.round
    (C:=fun (_ : Unit) (_ : PathIn U) => (1:ℝ)) hp zero_lt_one he
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) hlarge
  have ho := (abs_le.mp (hobj ())).1
  simp only [mul_one,sum_const,nsmul_eq_mul] at ho
  exact ⟨M,hm,by linarith only [ho,matching_mass hl]⟩

theorem FractionalMatching.almost (hf : FractionalMatching U C) (hu : Separated U) (hn : 0 < n)
    (hv : U.card ≤ 3*n) (hc : 0 < C) (hs : RoundScale n L C) : Almost U L := by
  obtain ⟨ε,he,ht,hr⟩ := hs
  obtain ⟨M,hm,hh⟩ := hf.round hu hn hv hc he ht
  obtain ⟨hd,hp,hsz⟩ := packed hm
  refine ⟨U \ covered U M,sdiff_subset,?_,by rwa [sdiff_sdiff_eq_self hd]⟩
  have hcard := card_sdiff_add_card_eq_card hd
  rw [hsz] at hcard
  have hc' := congrArg (fun m : ℕ => (m:ℝ)) hcard
  push_cast at hc'
  have h : (7:ℝ)*(U \ covered U M).card ≤ L := by linarith only [hc',hh,hr]
  exact_mod_cast h

theorem Stock.exact_paths (h : Stock U m k) (hs : Sizes U R Q m L) (ha : Available U Q m L)
    (hb : Balanced (profile U)) (hk : 244622*(R.card+Q.card) ≤ k)
    (hu : Separated U) (hn : 0 < n) (hv : U.card ≤ 3*n)
    (hc : 0 < C) (hr : RoundScale n L C) (hf : UniformMatching U k C) : Tiled (bag U) := by
  apply h.finish hs ha hb hk
  intro V hV hsmall ht hbal
  exact (hf V hV (hsmall.trans hk) ht hbal).almost (hu.mono sdiff_subset) hn
    ((card_le_card sdiff_subset).trans hv) hc hr

end LargeTrees.Completion
