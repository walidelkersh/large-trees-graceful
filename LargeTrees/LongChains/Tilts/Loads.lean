import LargeTrees.LongChains.Tilts.OppositeTilts

/-!
# Classes 3/4: loads of tilted leaves and connectors

The tilted vertex of base position `q` goes to `q + ⌊sθψ(q)⌋ + ε`, `|ε| ≤ m`: leaves with `s = 1`, connectors with `s = -1`. A leaf and a connector
together use every label block like two ordinary vertices, and their three edges have an excess `(θ/2)(1-2h)` at deficit `h`.
-/

open Finset

namespace LargeTrees.LongChains

/-- Base positions whose tilted image lies in `[a,b)`. -/
noncomputable def win (c : Bool) (N : ℕ) (θ s a b : ℝ) : Finset ℤ := (Ico (0:ℤ) N).filter fun q => a ≤ q + s*θ*dsk c N q ∧ q + s*θ*dsk c N q < b

variable {c : Bool} {N : ℕ} {θ : ℝ}

theorem mem_win (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {s : ℝ} (hs : |s| = 1) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ N) (q : ℤ) :
    q ∈ win c N θ s a b ↔ a ≤ q + s*θ*dsk c N q ∧ q + s*θ*dsk c N q < b := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hd := dsk_disp (c := c) hN'
  have hi := hd.lt_iff h0 h1 s hs
  rw [win, mem_filter, and_iff_right_iff_imp]
  rintro ⟨h2, h3⟩
  rw [mem_Ico]
  constructor
  · by_contra hc
    have h4 : (q:ℝ) < 0 := by exact_mod_cast not_le.1 hc
    have := (hi _ _).2 h4
    rw [hd.zlo] at this; linarith
  · by_contra hc
    have h4 : (N:ℝ) ≤ q := by exact_mod_cast not_lt.1 hc
    have : ¬ (q + s*θ*dsk c N q < N + s*θ*dsk c N N) := fun h => absurd ((hi _ _).1 h) (not_lt.2 h4)
    rw [hd.zhi] at this; push_neg at this; linarith

/-- The noise window: `q + ⌊sθψ(q)⌋` is within `m` of `i`. -/
theorem win_iff (s : ℝ) (i m : ℤ) (q : ℤ) : (i - m ≤ q + ⌊s*θ*dsk c N q⌋ ∧ q + ⌊s*θ*dsk c N q⌋ ≤ i + m) ↔
    ((i:ℝ) - m ≤ q + s*θ*dsk c N q ∧ q + s*θ*dsk c N q < i + m + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : i - m - q ≤ ⌊s*θ*dsk c N q⌋ := by omega
    have h4 : ⌊s*θ*dsk c N q⌋ < i + m + 1 - q := by omega
    rw [Int.le_floor] at h3; rw [Int.floor_lt] at h4
    push_cast at h3 h4; constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have h3 : i - m - q ≤ ⌊s*θ*dsk c N q⌋ := by rw [Int.le_floor]; push_cast; linarith
    have h4 : ⌊s*θ*dsk c N q⌋ < i + m + 1 - q := by rw [Int.floor_lt]; push_cast; linarith
    omega

/-- **Labels**: a leaf and a connector load every block like two ordinary vertices. -/
theorem win_labels (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ N) :
    |((win c N θ 1 a b).card + (win c N θ (-1) a b).card : ℝ) - 2*(b-a)| ≤ 6*θ^2*(b-a) + 2 :=
  tilt_window (by exact_mod_cast hN) h0 h1 hab ha hb (fun i => by rw [mem_win hN h0 h1 (by norm_num) ha hb, one_mul])
    fun i => by rw [mem_win hN h0 h1 (by norm_num) ha hb, show (i:ℝ) + -1*θ*dsk c N i = i - θ*dsk c N i by ring]

/-- **Lengths**: one leaf edge and two connector edges. -/
theorem win_lengths (hN : 1 ≤ N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) (hb : b ≤ N) :
    |((win c N θ 1 a b).card + 2*(win c N θ (-1) a b).card : ℝ) - (b-a)*(3 + θ*slk c N a)| ≤ (9*θ^2 + 16*θ*(b-a)/N)*(b-a) + 3 := by
  have h2 := win_labels (c := c) hN h0 h1 hab ha hb
  have h3 := tilt_one (by exact_mod_cast hN) h0 h1 hab ha hb (S := win c N θ (-1) a b) fun i => by
    rw [mem_win hN h0 h1 (by norm_num) ha hb, show (i:ℝ) + -1*θ*dsk c N i = i - θ*dsk c N i by ring]
  rw [abs_le] at h2 h3 ⊢
  constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]

/-- The slope is `1 - 2h` when the base `k` of an edge is used as position on `[0,2N]`. -/
theorem slope_left {N x : ℝ} (hN : 0 < N) (hx : x ≤ N/2) (h0 : 0 ≤ x) : slope N x = 1 - 4*x/N := by
  have h1 : 4*x/N ≤ 2 := by rw [div_le_iff₀ hN]; linarith
  have h2 : 0 ≤ 4*x/N := by positivity
  rw [slope, abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring

/-- Doubling the positions halves the displacement. -/
theorem dsp_two {N x : ℝ} (hN : 0 < N) (h0 : 0 ≤ x) (hx : x ≤ N) : dsp (2*N) (2*x) = 2*dsp N x := by
  rcases le_total x (N/2) with h | h
  · rw [dsp_left (by linarith) (by linarith) (by linarith), dsp_left hN h0 h]; field_simp; ring
  · rw [dsp_right (by linarith) (by linarith) (by linarith), dsp_right hN h hx]; field_simp; ring

theorem dsk_two {N x : ℝ} (hN : 0 < N) (h0 : 0 ≤ x) (hx : x ≤ N) : dsk c (2*N) (2*x) = 2*dsk c N x := by
  cases c
  · exact dsp_two hN h0 hx
  · show dsp (2*(2*N)) (2*x)/2 = 2*(dsp (2*N) x/2); rw [dsp_two (by linarith) h0 (by linarith)]; ring

end LargeTrees.LongChains
