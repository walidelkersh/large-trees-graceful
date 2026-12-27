import LargeTrees.LongChains.Rows.BlockMixtures
import LargeTrees.LongChains.Rows.MainComponentLoads
import LargeTrees.LongChains.Tilts.Pairs

/-!
# Classes 3/4: the row of a main cluster

All packets of a cluster share one base. Variable `i` has a type (`B i`: reflected), a side `h i`, a kind `κ i` (`LongChains/Rows/MainPatterns.lean`). The sides of a gadget are mirror images of the
label of the centre, so they lie on the other type automatically, with the same kind and noise. Loads of the row in terms of `labP`, `lenP`.
-/

namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {H N b T m : ℕ} {J : Type} [Fintype J] [DecidableEq J] {θ : ℝ} {w : ℕ → ℝ}

/-- Block of variable `i` for a pattern `z`. -/
noncomputable def cblk (N m : ℕ) (θ : ℝ) (B : J → Bool) (h κ : J → ℕ) (z : Pn N m J) (i : J) : ℕ :=
  if B i then N - 1 - mblk N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) else mblk N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)

omit [Fintype J] [DecidableEq J] in
theorem cblk_lt (hN : 0 < N) (B : J → Bool) (h κ : J → ℕ) (z : Pn N m J) (i : J) : cblk N m θ B h κ z i < N := by
  have := mblk_lt hN m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)
  unfold cblk; split_ifs <;> omega

/-- Law of a main cluster. -/
noncomputable def clus (hb : 0 < b) (hN : 0 < N) (hH : N*b + 2*T = H) (hw : BaseW N w) (m : ℕ) (θ : ℝ) (B : J → Bool) (h κ : J → ℕ) : Law (J → Fin H) :=
  bmix hb hN hH (mlaw hw hN m J) (cblk N m θ B h κ)

variable (hb : 0 < b) (hN : 0 < N) (hH : N*b + 2*T = H) (hw : BaseW N w) (B : J → Bool) (h κ : J → ℕ)

/-- Block of a label as seen by a type. -/
def tb (N : ℕ) (β : Bool) (j : ℕ) : ℕ := if β then N-1-j else j

/-- **Label load of a cluster variable.** -/
theorem clus_lab (i : J) (x : Fin H) : pr (clus hb hN hH hw m θ B h κ) (fun ω => ω i = x) =
    if T ≤ x.1 ∧ x.1 < T + N*b then labP hw hN m θ (κ i) (h i) i (tb N (B i) ((x.1 - T)/b)) / b else 0 := by
  unfold clus
  rw [bmix_lab hb hN hH _ _ (cblk_lt hN B h κ) i x]
  by_cases h1 : T ≤ x.1 ∧ x.1 < T + N*b
  · rw [if_pos h1, if_pos h1]
    congr 1
    unfold pr labP
    refine congrArg _ (funext fun z => congrArg ch (propext ?_))
    have h2 := mblk_lt hN m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)
    have h3 : (x.1 - T)/b < N := (Nat.div_lt_iff_lt_mul hb).2 (by omega)
    unfold cblk tb
    cases B i <;> simp; omega
  · rw [if_neg h1, if_neg h1]

/-- An ordinary vertex uses neither noise nor free block. -/
theorem mblk_zero (N m : ℕ) (θ : ℝ) (h k e x e' x' : ℕ) : mblk N m θ 0 h k e x = mblk N m θ 0 h k e' x' := by
  unfold mblk mdep; simp

/-- **Length load of a cluster edge.** `i` may be tilted, `j` is ordinary; `σ`, `τ`: mirror images. -/
theorem clus_len {i j : J} (hij : i ≠ j) {σ τ : Option Bool} (hT : (B i ^^ decide (σ ≠ none)) = (B j ^^ decide (τ ≠ none))) (hs : h i + h j = 1) (hj : κ j = 0) {d : ℕ} (hd : 1 ≤ d) :
    pr (clus hb hN hH hw m θ B h κ) (fun ω => (ev H σ (ω i) - ev H τ (ω j)).natAbs = d) ≤ (∑ D ∈ range N, lenP hw hN m θ (κ i) (h i) i D * tent b D d) / b^2 + 2/b^2 := by
  unfold clus
  refine (bmix_len hb hN hH _ _ (cblk_lt hN B h κ) hij σ τ hd).trans (_root_.add_le_add_right (div_le_div_of_nonneg_right (le_of_eq ?_) (by positivity)) _)
  have key (z : Pn N m J) : Nat.dist (rb N σ (cblk N m θ B h κ z i)) (rb N τ (cblk N m θ B h κ z j)) = mdif N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) := by
    have h1 := mblk_lt hN m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)
    have h2 := mblk_lt hN m θ 0 (1 - (h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)
    have h3 : mblk N m θ (κ j) ((h j + z.1.2) % 2) z.1.1 (z.2.1 j) (z.2.2 j) = mblk N m θ 0 (1 - (h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) := by
      rw [hj, show (h j + z.1.2) % 2 = 1 - (h i + z.1.2) % 2 by omega]; exact mblk_zero ..
    unfold mdif cblk
    rw [h3]
    generalize mblk N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) = p at h1 ⊢
    generalize mblk N m θ 0 (1 - (h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) = q at h2 ⊢
    have e1 : ∀ (β : Bool) (ρ : Option Bool) (r : ℕ), r < N → rb N ρ (if β then N-1-r else r) = if (β ^^ decide (ρ ≠ none)) then N-1-r else r := fun β ρ r hr => by
      unfold rb
      rcases ρ with - | ρ <;> cases β <;> simp; omega
    rw [e1 _ _ _ h1, e1 _ _ _ h2, hT]
    unfold Nat.dist
    split_ifs <;> omega
  have hlt (z : Pn N m J) : mdif N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) < N := by
    have h1 := mblk_lt hN m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)
    have h2 := mblk_lt hN m θ 0 (1 - (h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)
    unfold mdif Nat.dist; omega
  simp only [key]
  have h4 (z : Pn N m J) : dbl (mdif N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)) * (tent b (mdif N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i)) d : ℝ) =
      ∑ D ∈ range N, (dbl D * tent b D d) * ch (mdif N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) = D) := by
    have h5 := hlt z
    generalize mdif N m θ (κ i) ((h i + z.1.2) % 2) z.1.1 (z.2.1 i) (z.2.2 i) = D₀ at h5 ⊢
    refine ((sum_eq_single D₀ (fun D _ hD => ?_) fun h => absurd (mem_range.2 h5) h).trans ?_).symm
    · rw [ch_not (Ne.symm hD), mul_zero]
    · rw [ch_of rfl, mul_one]
  simp only [h4]
  rw [mean_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [mul]; unfold lenP; ring

/-- **Two oppositely tilted edges** load every length like two ordinary ones. -/
theorem lenT_pair {V : Type} [Fintype V] [DecidableEq V] {β ω : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w β ω) (v v' : V) {h₀ h₀' : ℕ} (hh : h₀ ≤ 1) (hh' : h₀' ≤ 1) {D : ℕ} (hD : D < N) :
    |lenP hw hN m θ 1 h₀ v D + lenP hw hN m θ 2 h₀' v' D - 4*w (N-1-D)| ≤ 2*(β*(6*θ^2 + 40/(2*m+1)) + 16*ω) := by
  unfold lenP
  rw [lenT hw hN h0 h1 hs v hh (by decide) hD, lenT hw hN h0 h1 hs v' hh' (by decide) hD]
  simp only [ sgn1, sgn2, show kc 1 = false from rfl, show kc 2 = false from rfl]
  have a0 := tdef_pair (c := false) (K := N-1-D) hN h0 h1 hs (i := 0) (i' := 0) zero_le_one zero_le_one
  have a1 := tdef_pair (c := false) (K := N-1-D) hN h0 h1 hs (i := 1) (i' := 1) le_rfl le_rfl
  have b0 := tdef_pair (c := false) (K := N-1+D) hN h0 h1 hs (i := 0) (i' := 0) zero_le_one zero_le_one
  have b1 := tdef_pair (c := false) (K := N-1+D) hN h0 h1 hs (i := 1) (i' := 1) le_rfl le_rfl
  have e : w (N-1+D) = w (N-1-D) := by rw [← hw.sym (N-1-D) (by omega)]; congr 1; omega
  rw [e] at b0 b1
  generalize β*(6*θ^2 + 40/(2*m+1)) + 16*ω = E at *
  rw [abs_le] at a0 a1 b0 b1 ⊢
  obtain ⟨a01, a02⟩ := a0; obtain ⟨a11, a12⟩ := a1; obtain ⟨b01, b02⟩ := b0; obtain ⟨b11, b12⟩ := b1
  constructor <;> linarith

/-- A tilted packet with two edges. -/
theorem lenT_two {V : Type} [Fintype V] [DecidableEq V] {β ω : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w β ω) (v : V) {h₀ : ℕ} (hh : h₀ ≤ 1) {D : ℕ} (hD : D < N) :
    |lenP hw hN m θ 2 h₀ v D - w (N-1-D)*(2 + θ*(2*D/N - 1))| ≤ β*(30*θ^2 + 34*θ*(2*m+1)/N + 160/(2*m+1)) + 64*ω := by
  have a := lenT_sum hw hN h0 h1 hs v v hh hh hD
  have b := lenT_pair hN hw h0 h1 hs v v hh hh hD
  have e : β*(30*θ^2 + 34*θ*(2*m+1)/N + 160/(2*m+1)) + 64*ω = (β*(18*θ^2 + 34*θ*(2*m+1)/N + 80/(2*m+1)) + 32*ω) + 2*(β*(6*θ^2 + 40/(2*m+1)) + 16*ω) := by ring
  have e' : w (N-1-D)*(2 + θ*(2*D/N - 1)) = w (N-1-D)*(6 + θ*(2*D/N - 1)) - 4*w (N-1-D) := by ring
  rw [e, e']
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- **A tilted hub child** loads the lengths of its edges inside the row like an ordinary vertex: its displacement of the labels does not depend on the side. -/
theorem lenT_even {V : Type} [Fintype V] [DecidableEq V] {β ω : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w β ω) (v : V) {h₀ κ : ℕ} (hκ : κ = 4 ∨ κ = 5) (hh : h₀ ≤ 1) {D : ℕ} (hD : D < N) :
    |lenP hw hN m θ κ h₀ v D - 2*w (N-1-D)| ≤ β*(6*θ^2 + 40/(2*m+1)) + 16*ω := by
  unfold lenP
  rw [lenT hw hN h0 h1 hs v hh (by omega) hD]
  have a := tdef_pair (c := kc κ) (K := N-1-D) hN h0 h1 hs (i := 0) (i' := 1) zero_le_one le_rfl
  have b := tdef_pair (c := kc κ) (K := N-1+D) hN h0 h1 hs (i := 0) (i' := 1) zero_le_one le_rfl
  have a' := tdef_pair (c := kc κ) (K := N-1-D) hN h0 h1 hs (i := 1) (i' := 0) le_rfl zero_le_one
  have b' := tdef_pair (c := kc κ) (K := N-1+D) hN h0 h1 hs (i := 1) (i' := 0) le_rfl zero_le_one
  have e : w (N-1+D) = w (N-1-D) := by rw [← hw.sym (N-1-D) (by omega)]; congr 1; omega
  rw [e] at b b'
  have o : sgn κ 0 = 1 ∧ sgn κ 1 = -1 ∨ sgn κ 0 = -1 ∧ sgn κ 1 = 1 := by
    rcases hκ with rfl | rfl
    · exact .inl ⟨if_pos (.inr ⟨by omega, by omega⟩), if_neg (by omega)⟩
    · exact .inr ⟨if_neg (by omega), if_pos (.inr ⟨by omega, by omega⟩)⟩
  rw [abs_le] at a b a' b' ⊢
  rcases o with ⟨o1, o2⟩ | ⟨o1, o2⟩ <;> rw [o1, o2] <;> constructor <;> linarith only [a.1, a.2, b.1, b.2, a'.1, a'.2, b'.1, b'.2]

/-- **Leaf group**: a tilted leaf (one edge), its two flanks (two edges each) and three oppositely tilted packets (two edges each) load the lengths like eleven ordinary edges
plus the excess `θ (2D/N - 1)`. -/
theorem leaf_group {V : Type} [Fintype V] [DecidableEq V] {β ω : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w β ω) (v v' : V) {h₀ h₀' : ℕ} (hh : h₀ ≤ 1) (hh' : h₀' ≤ 1) {D : ℕ} (hD : D < N) :
    |5*lenP hw hN m θ 1 h₀ v D + 6*lenP hw hN m θ 2 h₀' v' D - w (N-1-D)*(22 + θ*(2*D/N - 1))| ≤ β*(66*θ^2 + 34*θ*(2*m+1)/N + 400/(2*m+1)) + 160*ω := by
  have a := lenT_sum hw hN h0 h1 hs v v' hh hh' hD
  have b := lenT_pair hN hw h0 h1 hs v v' hh hh' hD
  have e : β*(66*θ^2 + 34*θ*(2*m+1)/N + 400/(2*m+1)) + 160*ω = (β*(18*θ^2 + 34*θ*(2*m+1)/N + 80/(2*m+1)) + 32*ω) + 4*(2*(β*(6*θ^2 + 40/(2*m+1)) + 16*ω)) := by ring
  have e' : w (N-1-D)*(22 + θ*(2*D/N - 1)) = w (N-1-D)*(6 + θ*(2*D/N - 1)) + 4*(4*w (N-1-D)) := by ring
  rw [e, e']
  generalize w (N-1-D)*(6 + θ*(2*D/N - 1)) = X at *
  generalize β*(18*θ^2 + 34*θ*(2*m+1)/N + 80/(2*m+1)) + 32*ω = Y at *
  generalize 2*(β*(6*θ^2 + 40/(2*m+1)) + 16*ω) = Z at *
  rw [abs_le] at a b ⊢
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  constructor <;> linarith

end LargeTrees.LongChains
