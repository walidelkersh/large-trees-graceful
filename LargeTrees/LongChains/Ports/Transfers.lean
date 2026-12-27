import LargeTrees.LongChains.Ports.IsolatedPacket
import LargeTrees.LongChains.Ports.Packet

/-!
# Classes 3/4: transfers between neighbouring packets (Younso, `automatic_midpoint_ports.tex` §§3–6)

A `Xfer` records what a boundary adds to (`vp`, `xp`) and takes from (`vm`, `xm`) the packet on its right, in the coordinates of
that packet; `tau w` rewrites it in the coordinates of the packet of width `w` on its left. `Low`, `High`: a packet side whose
connector exists with a given transfer. `Low.close`: both sides give the packet's path, with vertices and sums accounted for.
`don_right`, `don_left`, `short_packet`: the possible boundaries.
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-! ### Moving coordinates -/

/-- Cross links move their sum by `κ`, same-side links keep their difference. -/
def Mv (f : BV → BV) (κ : ℤ) : Prop := ∀ a b : BV, (a.1 = b.1 → (f a).1 = (f b).1 ∧ |(f a).2 - (f b).2| = |a.2 - b.2|) ∧
  (a.1 ≠ b.1 → (f a).1 ≠ (f b).1 ∧ (f a).2 + (f b).2 = a.2 + b.2 + κ)

theorem Mv.comp {f g : BV → BV} {κ μ : ℤ} (hf : Mv f κ) (hg : Mv g μ) : Mv (g ∘ f) (κ + μ) := fun a b =>
  ⟨fun h => ⟨((hg _ _).1 ((hf a b).1 h).1).1, ((hg _ _).1 ((hf a b).1 h).1).2.trans ((hf a b).1 h).2⟩,
    fun h => ⟨((hg _ _).2 ((hf a b).2 h).1).1, by rw [Function.comp, Function.comp, ((hg _ _).2 ((hf a b).2 h).1).2, ((hf a b).2 h).2]; ring⟩⟩

theorem xs_mv {f : BV → BV} {κ : ℤ} (hf : Mv f κ) : ∀ p : List BV, xs (p.map f) = (xs p).map (· + κ)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, xs_cc, ← List.map_cons, xs_mv hf (b :: l), xs_cc, Multiset.map_add]
    congr 1
    by_cases h : a.1 = b.1
    · rw [lk, lk, if_pos h, if_pos ((hf a b).1 h).1]; rfl
    · rw [lk, lk, if_neg h, if_neg ((hf a b).2 h).1, ((hf a b).2 h).2, map_singleton]

theorem ds_mv {f : BV → BV} {κ : ℤ} (hf : Mv f κ) : ∀ p : List BV, ds (p.map f) = ds p
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [List.map_cons, List.map_cons, ds_cc, ← List.map_cons, ds_mv hf (b :: l), ds_cc]
    congr 1
    by_cases h : a.1 = b.1
    · rw [ld, ld, if_pos h, if_pos ((hf a b).1 h).1, ((hf a b).1 h).2]
    · rw [ld, ld, if_neg h, if_neg ((hf a b).2 h).1]

theorem Pt.map {f : BV → BV} {κ : ℤ} (hf : Mv f κ) {a b : BV} {M : Multiset BV} {X D : Multiset ℤ} (h : Pt a b M X D) : Pt (f a) (f b) (M.map f) (X.map (· + κ)) D := by
  obtain ⟨p, h⟩ := h
  obtain ⟨p₁, h₁⟩ := h.head; obtain ⟨p₂, h₂⟩ := h.last
  exact ⟨p.map f, ⟨p₁.map f, by rw [h₁]; rfl⟩, ⟨p₂.map f, by rw [h₂, List.map_append]; rfl⟩, by rw [← h.verts, map_coe], by rw [xs_mv hf, h.sums], by rw [ds_mv hf, h.diffs]⟩

theorem Pth.map {f : BV → BV} {κ : ℤ} (hf : Mv f κ) {a b : BV} {M : Multiset BV} {X : Multiset ℤ} (h : Pth a b M X) : Pth (f a) (f b) (M.map f) (X.map (· + κ)) :=
  Pt.map hf h.pt

/-- Coordinates of a packet, read in the coordinates of its left neighbour of width `w`. -/
def tau (w : ℤ) (x : BV) : BV := (!x.1, x.2 + if x.1 = true then w else w + 1)
def tauI (w : ℤ) (x : BV) : BV := (!x.1, x.2 - if x.1 = true then w + 1 else w)
/-- Coordinates of `isolated.tex` (majority `U[0,W]`, minority `V[1,W]`) to ours. -/
def flp (x : BV) : BV := (!x.1, if x.1 = true then x.2 - 1 else x.2)

theorem mv_tau (w : ℤ) : Mv (tau w) (2*w+1) := by
  rintro ⟨s, x⟩ ⟨t, y⟩
  cases s <;> cases t <;> simp [tau] <;> ring
theorem mv_tauI (w : ℤ) : Mv (tauI w) (-(2*w+1)) := by
  rintro ⟨s, x⟩ ⟨t, y⟩
  cases s <;> cases t <;> simp [tauI] <;> ring
theorem mv_flp : Mv flp (-1) := by
  rintro ⟨s, x⟩ ⟨t, y⟩
  cases s <;> cases t <;> simp [flp] <;> ring

theorem tau_tauI (w : ℤ) (M : Multiset BV) : (M.map (tauI w)).map (tau w) = M := by
  rw [map_map]
  conv_rhs => rw [← Multiset.map_id M]
  refine map_congr rfl ?_
  rintro ⟨s, x⟩ _
  cases s <;> simp [tau, tauI]

theorem map_back (w : ℤ) (Y : Multiset ℤ) : (Y.map (· + -(2*w+1))).map (· + (2*w+1)) = Y := by
  rw [map_map]
  conv_rhs => rw [← Multiset.map_id Y]
  exact map_congr rfl fun x _ => by show x + -(2*w+1) + (2*w+1) = x; ring

theorem map_flp_f (a b : ℤ) : (sd false a b).map flp = sd true a b := by rw [sd, map_map, sd]; rfl
theorem map_flp_t (a b : ℤ) : (sd true (a+1) (b+1)).map flp = sd false a b := by
  have h : (Finset.Ico (a+1) (b+1)).val = (Finset.Ico a b).val.map (· + 1) := by sum_tac'
  rw [sd, map_map, sd, h, map_map]
  exact map_congr rfl fun x _ => by simp [flp]

/-! ### Transfers -/

/-- What a boundary adds to and takes from the packet on its right. -/
structure Xfer where
  vp : Multiset BV
  vm : Multiset BV
  xp : Multiset ℤ
  xm : Multiset ℤ

/-- The same transfer in the coordinates of the left packet. -/
def Xfer.left (T : Xfer) (w : ℤ) : Xfer := ⟨T.vp.map (tau w), T.vm.map (tau w), T.xp.map (· + (2*w+1)), T.xm.map (· + (2*w+1))⟩

/-- Twice the net number of edges moved to the right. -/
def Xfer.net (T : Xfer) : ℤ := ((card T.vp : ℕ) : ℤ) - ((card T.vm : ℕ) : ℤ)

/-- Low side of a packet of width `w` at local state `s`, with transfer `T` from the left. -/
def Low (w s : ℤ) (T : Xfer) : Prop := ∃ a P Q M X, LowEnds a s P Q ∧ 32*a ≤ w ∧ Pth (true, a-P) (true, a-Q) M X ∧
  M + T.vm = sd false 0 a + sd true 0 (a+1) + T.vp ∧ X + T.xm = (Finset.Ico 0 (2*a)).val + T.xp

/-- High side of a packet of width `w` at state `t`, with transfer `T` to the right (in the packet's own coordinates). The sums `E`
are replaced by same-side links of the lengths `2w - x`. -/
def High (w t : ℤ) (T : Xfer) (E : Multiset ℤ) : Prop := ∃ b G H M X, LowEnds b t G H ∧ 32*b ≤ w ∧ Pt (true, w-b+G) (true, w-b+H) M X (E.map (2*w - ·)) ∧
  M + T.vp = sd false (w-b) w + sd true (w-b) (w+1) + T.vm ∧ X + E + T.xp = (Finset.Ico (2*w-2*b) (2*w)).val + T.xm

/-- **Both sides give the packet.** -/
theorem Low.close {w s t L J : ℤ} {x y : Xfer} {E : Multiset ℤ} (hx : Low w s x) (hy : High w t y E) (hLJ : L + J = w + t - s) (hne : L ≠ J) (hw : 400 ≤ w)
    (hL : 48*w ≤ 100*L) (hL' : 100*L ≤ 52*w) (hJ : 48*w ≤ 100*J) (hJ' : 100*J ≤ 52*w) :
    ∃ M X, Pt (true, L) (true, J) M X (E.map (2*w - ·)) ∧ M + x.vm + y.vp = sd false 0 w + sd true 0 (w+1) + x.vp + y.vm ∧
      X + E + x.xm + y.xp = (Finset.Ico 0 (2*w)).val + x.xp + y.xm := by
  obtain ⟨a, P, Q, MA, XA, hA, ha, pA, hMA, hXA⟩ := hx
  obtain ⟨b, G, H, MB, XB, hB, hb, pB, hMB, hXB⟩ := hy
  have h0 := hA.P0; have h1 := hA.Pa; have h2 := hB.P0; have h3 := hB.Pa
  obtain ⟨M, X, hp, rfl, rfl⟩ : ∃ M X, Pt (true, L) (true, J) M X (E.map (2*w - ·)) ∧ M = MA + MB + (sd false a (w-b) + sd true (a+1) (w-b)) ∧ X = XA + XB + (Finset.Ico (2*a) (2*w-2*b)).val := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, _, packet hA hB pA pB hLJ h ha hb hL hJ', rfl, rfl⟩
    · exact ⟨_, _, (packet hA hB pA pB (by rw [add_comm]; exact hLJ) h ha hb hJ hL').rev, rfl, rfl⟩
  refine ⟨_, _, hp, ?_, ?_⟩
  · rw [← sd_add false (show 0 ≤ a by omega) (show a ≤ w by omega), ← sd_add false (show a ≤ w-b by omega) (show w-b ≤ w by omega),
      ← sd_add true (show 0 ≤ a+1 by omega) (show a+1 ≤ w+1 by omega), ← sd_add true (show a+1 ≤ w-b by omega) (show w-b ≤ w+1 by omega)]
    calc _ = (MA + x.vm) + (MB + y.vp) + (sd false a (w-b) + sd true (a+1) (w-b)) := by abel
      _ = _ := by rw [hMA, hMB]; abel
  · rw [← iv_add (show 0 ≤ 2*a by omega) (show 2*a ≤ 2*w by omega), ← iv_add (show 2*a ≤ 2*w-2*b by omega) (show 2*w-2*b ≤ 2*w by omega)]
    calc _ = (XA + x.xm) + (XB + E + y.xp) + (Finset.Ico (2*a) (2*w-2*b)).val := by abel
      _ = _ := by rw [hXA, hXB]; abel

/-! ### The possible sides -/

/-- The inactive low side of the outermost packet. -/
theorem low_zero {w : ℤ} (hw : 32 ≤ w) : Low w 0 ⟨0, 0, 0, 0⟩ :=
  ⟨1, 1, 0, _, _, ⟨by norm_num, by norm_num, le_refl _, le_refl _, by norm_num, by norm_num⟩, by omega,
    (odV 0 1 0 2 0 1 0 2 (by norm_num)).cast (by norm_num) (by norm_num) rfl rfl, by simp, by simp⟩

/-- The final high side. -/
theorem high_final {c t w : ℤ} (hc : 1 ≤ c) (ht : t = 2*c) (hw : 32*(3*c+2) ≤ w) : ∃ E : Multiset ℤ, High w t ⟨0, 0, 0, 0⟩ E := by
  obtain ⟨b, h1, h2, hL, X, hp, hX⟩ := final_start (w := w) hc ht
  refine ⟨{2*w-2*c-1} + {2*w-1}, b, t, b, _, X, hL, by omega, hp.cast rfl rfl ?_, rfl, ?_⟩
  · simp only [Multiset.map_add, map_singleton]; congr 2 <;> ring
  · rw [add_zero, add_zero, ← hX, add_assoc]

theorem low_recv {k : ℕ} (hk : 2 ≤ k) {s w : ℤ} (hs : s = 2*k) (hw : 32*(s+1) ≤ w) {N : Multiset BV} {Y : Multiset ℤ} (R : Pth (false, -1) (false, s-1) N Y) :
    Low w s ⟨N, {(false, s-1)}, Y, 0⟩ := by
  obtain ⟨M, hp, hM⟩ := recvLow hk hs R
  exact ⟨s+1, s, s+1, M, _, (receive_start hk hs).1, hw, hp, hM, by rw [add_zero, add_comm]⟩

theorem high_recv {k : ℕ} (hk : 2 ≤ k) {s w : ℤ} (hs : s = 2*k) (hw : 32*(s+1) ≤ w) {N : Multiset BV} {Y : Multiset ℤ} (R : Pth (false, w-s) (false, w) N Y) :
    High w s ⟨{(false, w-s)}, N, 0, Y⟩ 0 := by
  obtain ⟨M, hp, hM⟩ := recvHigh hk hs R
  exact ⟨s+1, s, s+1, M, _, (receive_start hk hs).1, hw, hp.pt, hM, by rw [add_zero, add_zero, add_comm]⟩

/-- A return path at the low end of a packet serves the previous packet. -/
theorem high_of_return {k : ℕ} (hk : 2 ≤ k) {s w : ℤ} (hs : s = 2*k) (hw : 32*(s+1) ≤ w) {N : Multiset BV} {Y : Multiset ℤ} (R : Pth (true, -s) (true, 0) N Y) :
    High w s (Xfer.left ⟨{(true, -s)}, N, 0, Y⟩ w) 0 := by
  have h := high_recv hk hs hw ((R.map (mv_tau w)).cast (a' := (false, w-s)) (b' := (false, w)) (by simp [tau]; ring) (by simp [tau]) rfl rfl)
  have e : Xfer.left ⟨{(true, -s)}, N, 0, Y⟩ w = ⟨{(false, w-s)}, N.map (tau w), 0, Y.map (· + (2*w+1))⟩ := by
    simp only [Xfer.left, map_singleton, Multiset.map_zero]; congr 2; simp [tau]; ring
  rw [e]; exact h

/-- A return path at the high end of a packet of width `v` serves the next packet (width `w`). -/
theorem low_of_return {k : ℕ} (hk : 2 ≤ k) {s w v : ℤ} (hs : s = 2*k) (hw : 32*(s+1) ≤ w) {N : Multiset BV} {Y : Multiset ℤ} (R : Pth (true, v) (true, v+s) N Y) :
    ∃ x : Xfer, Low w s x ∧ x.left v = ⟨N, {(true, v+s)}, Y, 0⟩ ∧ x.net = ((card N : ℕ) : ℤ) - 1 := by
  refine ⟨_, low_recv hk hs hw ((R.map (mv_tauI v)).cast (a' := (false, -1)) (b' := (false, s-1)) (by simp [tauI]) (by simp [tauI]) rfl rfl), ?_, by simp [Xfer.net]⟩
  simp only [Xfer.left, map_singleton, Multiset.map_zero, tau_tauI, map_back]
  congr 2; simp [tau]; ring

/-- Boundary where the right packet donates `f`. -/
theorem don_right {r : ℕ} (hr : 1 ≤ r) {m s f v w : ℤ} (hm : m = 2*r+1) (hs : s = 2*m) (hf : 4*s+5 ≤ f) (hv : 32*(3*f+5) ≤ v) (hw : 32*(3*f+5) ≤ w) :
    ∃ x : Xfer, Low w s x ∧ High v s (x.left v) 0 ∧ x.net = -(2*f) := by
  obtain ⟨a, P, Q, hL, h1, h2, M₁, X₁, M₂, X₂, p, q, hM, hX, hc⟩ := donate_start hr hm hs hf
  refine ⟨⟨{(true, -s)}, M₁, 0, X₁⟩, ⟨a, P, Q, M₂, X₂, hL, by omega, q, by rw [add_comm, hM]; abel, by rw [add_comm, hX, add_zero]⟩,
    high_of_return (k := 2*r+1) (by omega) (by push_cast; omega) (by omega) p, ?_⟩
  simp only [Xfer.net, card_singleton, hc]; push_cast; ring

/-- Boundary where the left packet donates `f`. -/
theorem don_left {r : ℕ} (hr : 1 ≤ r) {m s f v w : ℤ} (hm : m = 2*r+1) (hs : s = 2*m) (hf : 4*s+5 ≤ f) (hv : 32*(3*f+5) ≤ v) (hw : 32*(3*f+5) ≤ w) :
    ∃ x : Xfer, Low w s x ∧ High v s (x.left v) 0 ∧ x.net = 2*f := by
  obtain ⟨b, G, H, hL, h1, h2, M₁, X₁, M₂, X₂, p, q, hM, hX, hc⟩ := donateHigh hr hm hs hf v
  obtain ⟨x, hx, he, hn⟩ := low_of_return (k := 2*r+1) (w := w) (by omega) (by push_cast; omega) (by omega) p
  refine ⟨x, hx, ?_, by rw [hn, hc]; ring⟩
  rw [he]
  exact ⟨b, G, H, M₂, X₂, hL, by omega, q.pt, by rw [add_comm, hM]; abel, by rw [add_zero, add_comm, hX, add_zero]⟩

/-- **Short packet** of width `d` between two ordinary packets of widths `v`, `w`; it has its own band of width `W`. -/
theorem short_packet {k k' : ℕ} (hk : 7 ≤ k) (hk' : 7 ≤ k') {W d s t v w x : ℤ} (hs : s = 2*k) (ht : t = 2*k') (hW : 20000 ≤ W) (hs1 : 500*s ≤ W) (ht1 : 500*t ≤ W)
    (hd : d = 0 ∨ (12 ≤ d ∧ 64*d ≤ W)) (h8 : (8:ℤ) ∣ W - 5*d - 4 + s + t) (hv : 32*(s+1) ≤ v) (hw : 32*(t+1) ≤ w)
    (hx : (d = 0 ∧ 2*x = W + t - s) ∨ (0 < d ∧ W - d + t - s ≤ 2*x ∧ 2*x ≤ W + d + t - s ∧ 2*x ≠ W + t - s)) :
    ∃ y z : Xfer, High v s (y.left v) 0 ∧ Low w t z ∧ y.net = -(W - d + t - s) ∧ z.net = W - d + s - t ∧
      ∃ M X, Pt (true, x) (true, W+t-s-x) M X 0 ∧ M + y.vm + (z.left W).vp = sd false 0 W + sd true 0 (W+1) + y.vp + (z.left W).vm ∧
        X + y.xm + (z.left W).xp = (Finset.Ico 0 (2*W)).val + y.xp + (z.left W).xm := by
  obtain ⟨a, ha⟩ := h8
  obtain ⟨M₁, X₁, M₂, X₂, M₃, X₃, p1, p2, p3, hM, hX, c1, c2⟩ := turn (k := k) (k' := k') (by omega) (by omega) (W := W) (w := d) (a := a) (b := a+d) (s := s) (t := t)
    (l := 2*a+2*(a+d)+2-s) (r := 2*a+2*(a+d)+2-t) (x := x) hs ht rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have p1 := (p1.map mv_flp).rev.cast (a' := (true, -s)) (b' := (true, 0)) (by simp [flp]) (by simp [flp]) rfl rfl
  have p2 := (p2.map mv_flp).cast (a' := (true, W)) (b' := (true, W+t)) (by simp [flp]) (by simp [flp]) rfl rfl
  have p3 := (p3.map mv_flp).cast (a' := (true, x)) (b' := (true, W+t-s-x)) (by simp [flp]) (by simp [flp]) rfl rfl
  obtain ⟨z, hz, hzl, hzn⟩ := low_of_return (k := k') (w := w) (by omega) ht hw p2
  have hM' := congrArg (Multiset.map flp) hM
  have hX' := congrArg (Multiset.map (· + (-1:ℤ))) hX
  refine ⟨⟨{(true, -s)}, _, 0, _⟩, z, high_of_return (by omega) hs hv p1, hz, ?_, ?_, _, _, p3.pt, ?_, ?_⟩
  · simp only [Xfer.net, card_singleton, card_map, c1]; push_cast; omega
  · rw [hzn, card_map, c2]; omega
  · rw [hzl]
    have h1 := map_flp_t 0 W
    rw [zero_add] at h1
    simp only [Multiset.map_add, map_singleton, map_flp_f, h1] at hM'
    have h2 : flp (false, -s) = (true, -s) := by simp [flp]
    have h3 : flp (false, W+t) = (true, W+t) := by simp [flp]
    rw [h2, h3] at hM'
    calc _ = map flp M₁ + map flp M₂ + map flp M₃ := by dsimp only; abel
      _ = _ := by rw [hM']; abel
  · rw [hzl]
    have h1 : map (· + (-1:ℤ)) (Finset.Ico 1 (2*W+1)).val = (Finset.Ico 0 (2*W)).val := by sum_tac'
    simp only [Multiset.map_add, h1] at hX'
    rw [add_zero, add_zero, ← hX']; abel

end LargeTrees.LongChains
