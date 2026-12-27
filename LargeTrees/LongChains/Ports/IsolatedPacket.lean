import LargeTrees.LongChains.Ports.BandPaths

/-!
# Classes 3/4: turning at an isolated short packet (Younso, `isolated.tex`)

`ret_path`: the return of `2n` edges between `U_0` and `U_{-s}` next to a short packet, `n = 2a+2b+2-s`.
`turn`: the whole short packet of width `w` on `U[0,W]`, `V[1,W]`: two returns and the middle path.
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-- Vertices of a return: `U[0,n) ∪ {-s}`, `V[1,n]` with `n-a` replaced by `n+b+1`. -/
def retM (n a b s : ℤ) : Multiset BV := {(false, -s)} + sd false 0 n + sd true 1 (n-a) + sd true (n-a+1) (n+1) + {(true, n+b+1)}

set_option maxHeartbeats 1000000 in
/-- **The return path.** -/
theorem ret_path {k : ℕ} (hk : 1 ≤ k) {a b s n : ℤ} (hs : s = 2*k) (hn : n = 2*a+2*b+2-s) (ha : 4*s+4 ≤ a) (hb : b = a ∨ (a+4 ≤ b ∧ b-a+3 ≤ a/2)) :
    Pth (false, 0) (false, -s) (retM n a b s) (Finset.Ico 1 (2*n+1)).val := by
  have low := Pth.oddU (A := 0) (B := 0) (h := a) (x := 0) (by omega) (by omega) (by omega)
  have sp := ((Pth.single (false, b)).snoc (-b-1)).snoc (2*a+b+1)
  suffices h : Pth (false, n-1) (false, n-1+s) ({(false, n-1+s)} + sd false 0 n + sd true 0 a + sd true (a+1) n + {(true, -b-1)}) (Finset.Ico (-1) (2*n-1)).val from
    (h.refl (n-1) n).cast (by simp [rf]) (by simp [rf]) (by unfold retM; bv_tac') (by sum_tac')
  rcases hb with rfl | ⟨hb1, hb2⟩
  · obtain ⟨M₁, X₁, M₂, X₂, q1, q2, hM, hX⟩ := h_refl hk (d := n-b-1) (z := b+1-s) hs (.inl ⟨by omega, by omega⟩)
    have q1 := (q1.shift (b+1) (b+1)).cast (a' := (false, n-1+s)) (b' := (true, 2*b+1)) (by simp [sh]; ring) (by simp [sh]; ring) rfl rfl
    have q2 := (q2.shift (b+1) (b+1)).cast (a' := (false, n-1)) (b' := (false, 2*b+b+1)) (by simp [sh]; ring) (by simp [sh]; omega) rfl rfl
    simp only [Bool.not_true, Bool.not_false] at sp
    obtain ⟨N1, e1, p1⟩ := q2.glueE sp.rev
    obtain ⟨N2, e2, p2⟩ := p1.glueE (low.cast rfl (b' := (false, b)) (by congr 1; ring) rfl rfl).rev
    have p3 := p2.join (s := false) (v := 2*b+1) q1.rev
    refine p3.cast rfl rfl ?_ ?_
    · have hM' := congrArg (Multiset.map (sh (b+1) (b+1))) hM
      rw [Multiset.map_add] at hM'
      bv_use [e1, e2, hM']
    · have hX' := congrArg (Multiset.map fun x => x + (b+1+(b+1))) hX
      rw [Multiset.map_add] at hX'
      refine Multiset.ext.2 fun x => ?_
      have := congrArg (fun M => ((count x M : ℕ) : ℤ)) hX'
      rw [← Nat.cast_inj (R := ℤ)]
      simp only [count_add, count_addR, count_subL, count_Ico, count_singleton, count_zero, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this ⊢
      omega
  · obtain ⟨w, hw⟩ : ∃ w, w = b - a := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e, e = a/2 - 2 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = b + a/2 := ⟨_, rfl⟩
    obtain ⟨M₁, X₁, M₂, X₂, q1, q2, hM, hX⟩ := h_refl hk (d := n-a-1-g) (z := b+1-s) hs (.inr ⟨by omega, by omega⟩)
    have q1 := (q1.shift (g+a+1) (g+a+1)).cast (a' := (false, n-1+s)) (b' := (true, g+b+a+1)) (by simp [sh]; ring) (by simp [sh]; ring) rfl rfl
    have q2 := (q2.shift (g+a+1) (g+a+1)).cast (a' := (false, n-1)) (b' := (false, 2*a+b+1)) (by simp [sh]; ring) (by simp [sh]; omega) rfl rfl
    have g1 := ((((Pth.single (false, 0)).snoc 1).rev.growU (A := 3) (B := 3) (h := w-1) (by omega) (by omega)).rev.growV (A := w+2+e) (B := w+2+e) (h := a) (by omega) (by omega)).shift (a+1) (a+1)
    have g2 := ((((((Pth.single (false, 1)).snoc 2).snoc 2).snoc 0).rev.growU (A := w+2) (B := w+2) (h := e) (by omega) (by omega))).shift (a+1) (a+1)
    have g1 := g1.cast (a' := (false, b)) (b' := (true, 2*a+2)) (by simp [sh]; omega) (by simp [sh]; ring) rfl rfl
    have g2 := g2.cast (a' := (true, a+1)) (b' := (false, e+a+2)) (by simp [sh]) (by simp [sh]; ring) rfl rfl
    have lowV := ((low.snoc (a+1)).rev.snoc (2*a+2)).rev
    simp only [Bool.not_true, Bool.not_false] at sp g1 g2 lowV
    obtain ⟨N1, e1, p1⟩ := q2.glueE sp.rev
    obtain ⟨N2, e2, p2⟩ := p1.glueE g1
    obtain ⟨N3, e3, p3⟩ := p2.glueE lowV
    obtain ⟨N4, e4, p4⟩ := p3.glueE g2
    have p5 := p4.join (s := false) (v := g+b+a+1) q1.rev
    refine p5.cast rfl rfl ?_ ?_
    · have hM' := congrArg (Multiset.map (sh (g+a+1) (g+a+1))) hM
      rw [Multiset.map_add] at hM'
      bv_use [e1, e2, e3, e4, hM']
    · have hX' := congrArg (Multiset.map fun x => x + (g+a+1+(g+a+1))) hX
      rw [Multiset.map_add] at hX'
      refine Multiset.ext.2 fun x => ?_
      have := congrArg (fun M => ((count x M : ℕ) : ℤ)) hX'
      rw [← Nat.cast_inj (R := ℤ)]
      simp only [count_add, count_addR, count_subL, count_Ico, count_singleton, count_zero, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at this ⊢
      omega

theorem card_retM {n a b s : ℤ} (ha : 0 ≤ a) (hn : a + 1 ≤ n) : ((card (retM n a b s) : ℕ) : ℤ) = 2*n+1 := by
  unfold retM
  simp only [card_add, card_singleton, Nat.cast_add, Nat.cast_one]
  rw [card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega)]
  ring

/-- **Turning at an isolated short packet** of width `w`, states `s` (in) and `t` (out). -/
theorem turn {k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k') {W w a b s t l r x : ℤ} (hs : s = 2*k) (ht : t = 2*k') (hb : b = a + w) (hl : l = 2*a+2*b+2-s) (hr : r = 2*a+2*b+2-t)
    (hW : l + r + w = W) (h1 : 4*s+4 ≤ a) (h2 : 4*t+4 ≤ a) (hw : w = 0 ∨ (4 ≤ w ∧ w+3 ≤ a/2)) (x1 : l ≤ x) (x2 : x ≤ l+w) (x3 : w = 0 ∨ 2*x ≠ 2*l+w) :
    ∃ M₁ X₁ M₂ X₂ M₃ X₃, Pth (false, 0) (false, -s) M₁ X₁ ∧ Pth (false, W) (false, W+t) M₂ X₂ ∧ Pth (false, x) (false, W+t-s-x) M₃ X₃ ∧
      M₁ + M₂ + M₃ = {(false, -s)} + {(false, W+t)} + sd false 0 (W+1) + sd true 1 (W+1) ∧ X₁ + X₂ + X₃ = (Finset.Ico 1 (2*W+1)).val ∧
      ((card M₁ : ℕ) : ℤ) = 2*l+1 ∧ ((card M₂ : ℕ) : ℤ) = 2*r+1 := by
  have p1 := ret_path hk (a := a) (b := b) hs hl h1 (by omega)
  have p2 := (ret_path hk' (a := a) (b := b) ht hr h2 (by omega)).refl W (W+1)
  have p3 := Pth.oddU (A := l) (B := l+1) (h := w) (x := x) x1 x2 x3
  refine ⟨_, _, _, _, _, _, p1, p2.cast (by simp [rf]) (by simp [rf]) rfl rfl, p3.cast rfl (by congr 1; omega) rfl rfl, ?_, ?_, card_retM (by omega) (by omega), ?_⟩
  · unfold retM; bv_tac'
  · sum_tac'
  · rw [card_map]; exact card_retM (by omega) (by omega)

end LargeTrees.LongChains
