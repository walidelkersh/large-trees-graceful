import LargeTrees.LongChains.Ports.JoinStarts

/-!
# Classes 3/4: one packet (Younso, `automatic_midpoint_ports.tex` §§3–6)

Coordinates of a packet of local width `w`: majority `V[0,w]` (side `true`), minority `U[0,w)` (side `false`).
`recvLow`, `recvHigh`: a neighbour's return path closed by the reception start. `final_start`: the central start.
`packet`: a low and a high connector become one path with prescribed ends `L`, `J`.
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-- Like `Pth`, with same-side links of differences `D`. -/
def Pt (a b : BV) (M : Multiset BV) (X D : Multiset ℤ) : Prop := ∃ p, PD p a b M X D

theorem Pth.pt {a b : BV} {M : Multiset BV} {X : Multiset ℤ} (h : Pth a b M X) : Pt a b M X 0 := h

namespace Pt
variable {a b c d v : BV} {M N : Multiset BV} {X X' D D' : Multiset ℤ}

theorem rev (h : Pt a b M X D) : Pt b a M X D := let ⟨_, h⟩ := h; ⟨_, h.reverse⟩

theorem cast (h : Pt a b M X D) {M' : Multiset BV} {X' D' : Multiset ℤ} (hM : M = M') (hX : X = X') (hD : D = D') : Pt a b M' X' D' := by
  subst hM hX hD; exact h

theorem joinSame {s : Bool} {x y : ℤ} (h : Pt a (s, x) M X D) (h' : Pt (s, y) d N X' D') : Pt a d (M + N) (X + X') (D + {|x - y|} + D') := by
  obtain ⟨p, h⟩ := h; obtain ⟨q, h'⟩ := h'
  exact ⟨_, (h.join h').cast rfl rfl rfl (by simp [lk]) (by simp [ld])⟩

theorem glueE (h : Pt a v M X D) (h' : Pt v b N X' D') : ∃ M', N = {v} + M' ∧ Pt a b (M + M') (X + X') (D + D') := by
  obtain ⟨p, h⟩ := h; obtain ⟨q, h'⟩ := h'
  obtain ⟨p', rfl⟩ := h.last
  obtain ⟨q', rfl⟩ := h'.head
  have hv : N = {v} + (q' : Multiset BV) := by rw [← h'.verts, ← cons_coe, ← singleton_add]
  refine ⟨q', hv, p' ++ v :: q', ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, hl⟩ := h.head
    cases p' with
    | nil => simp only [List.nil_append, List.cons.injEq] at hl ⊢; exact ⟨q', hl.1, rfl⟩
    | cons x p' => simp only [List.cons_append, List.cons.injEq] at hl ⊢; exact ⟨p' ++ v :: q', hl.1, rfl⟩
  · obtain ⟨l, hl⟩ := h'.last
    exact ⟨p' ++ l, by rw [hl, List.append_assoc]⟩
  · rw [← h.verts, coe_add, List.append_assoc]; rfl
  · cases q' with
    | nil => rw [h.sums, ← h'.sums, xs_single, add_zero]
    | cons y q' => rw [xs_append, h.sums, ← h'.sums, xs_cc, add_assoc]
  · cases q' with
    | nil => rw [h.diffs, ← h'.diffs, ds_single, add_zero]
    | cons y q' => rw [ds_append, h.diffs, ← h'.diffs, ds_cc, add_assoc]

end Pt

/-! ### Connectors at a receiving side -/

/-- Reception on the low side at state `s`: a return path `U_{-1} – U_{s-1}` of the previous packet. -/
theorem recvLow {k : ℕ} (hk : 2 ≤ k) {s : ℤ} (hs : s = 2*k) {N : Multiset BV} {Y : Multiset ℤ} (R : Pth (false, -1) (false, s-1) N Y) :
    ∃ M, Pth (true, s+1-s) (true, s+1-(s+1)) M (Y + (Finset.Ico 0 (2*(s+1))).val) ∧ M + {(false, s-1)} = sd false 0 (s+1) + sd true 0 (s+1+1) + N := by
  obtain ⟨-, M₁, X₁, M₂, X₂, p, q, hM, hX⟩ := receive_start hk hs
  obtain ⟨N1, e1, p1⟩ := p.rev.glueE R
  obtain ⟨N2, e2, p2⟩ := p1.glueE q
  refine ⟨_, p2.cast rfl rfl rfl (by rw [← hX]; abel), add_left_cancel (a := {(false, -1)}) ?_⟩
  calc _ = M₁ + ({(false, -1)} + N1) + ({(false, s-1)} + N2) := by abel
    _ = M₁ + M₂ + N := by rw [← e1, ← e2]; abel
    _ = _ := by rw [hM, show s+1+1 = s+2 by ring]; abel

/-- Reception on the high side of a packet of width `w` at state `s`: a return path `U_{w-s} – U_w` of the next packet. -/
theorem recvHigh {k : ℕ} (hk : 2 ≤ k) {s w : ℤ} (hs : s = 2*k) {N : Multiset BV} {Y : Multiset ℤ} (R : Pth (false, w-s) (false, w) N Y) :
    ∃ M, Pth (true, w-(s+1)+s) (true, w-(s+1)+(s+1)) M (Y + (Finset.Ico (2*w-2*(s+1)) (2*w)).val) ∧
      M + {(false, w-s)} = sd false (w-(s+1)) w + sd true (w-(s+1)) (w+1) + N := by
  obtain ⟨-, M₁, X₁, M₂, X₂, p, q, hM, hX⟩ := receive_start hk hs
  have p := (p.refl (w-1) w).cast (a' := (false, w)) (b' := (true, w-(s+1)+s)) (by simp [rf]) (by simp [rf]; ring) rfl rfl
  have q := (q.refl (w-1) w).cast (a' := (false, w-s)) (b' := (true, w-(s+1)+(s+1))) (by simp [rf]) (by simp [rf]) rfl rfl
  obtain ⟨N1, e1, p1⟩ := p.rev.glueE R.rev
  obtain ⟨N2, e2, p2⟩ := p1.glueE q
  have hM' := congrArg (Multiset.map (rf (w-1) w)) hM
  have hX' := congrArg (Multiset.map fun x => (w-1+w) - x) hX
  rw [Multiset.map_add] at hM' hX'
  refine ⟨_, p2.cast rfl rfl rfl ?_, add_left_cancel (a := {(false, w)}) ?_⟩
  · have : (Finset.Ico (2*w-2*(s+1)) (2*w)).val = map (fun x => (w-1+w) - x) (Finset.Ico 0 (2*(s+1))).val := by sum_tac'
    rw [this, ← hX']; abel
  · have h1 : {(false, w)} + (sd false (w-(s+1)) w + sd true (w-(s+1)) (w+1)) = map (rf (w-1) w) ({(false, -1)} + sd false 0 (s+1) + sd true 0 (s+2)) := by bv_tac'
    calc _ = map (rf (w-1) w) M₁ + ({(false, w)} + N1) + ({(false, w-s)} + N2) := by abel
      _ = map (rf (w-1) w) M₁ + map (rf (w-1) w) M₂ + N := by rw [← e1, ← e2]; abel
      _ = _ := by rw [hM', ← h1]; abel

/-- Reflection of the donation start to the high side of a packet of width `w`. -/
theorem donateHigh {r : ℕ} (hr : 1 ≤ r) {m s f : ℤ} (hm : m = 2*r+1) (hs : s = 2*m) (hf : 4*s+5 ≤ f) (w : ℤ) :
    ∃ b G H, LowEnds b s G H ∧ b ≤ 3*f+5 ∧ 3*f+4 ≤ b ∧ ∃ M₁ X₁ M₂ X₂, Pth (true, w) (true, w+s) M₁ X₁ ∧ Pth (true, w-b+G) (true, w-b+H) M₂ X₂ ∧
      M₁ + M₂ = {(true, w+s)} + sd false (w-b) w + sd true (w-b) (w+1) ∧ X₁ + X₂ = (Finset.Ico (2*w-2*b) (2*w)).val ∧ ((card M₁ : ℕ) : ℤ) = 2*f+1 := by
  obtain ⟨b, G, H, hL, h1, h2, M₁, X₁, M₂, X₂, p, q, hM, hX, hc⟩ := donate_start hr hm hs hf
  refine ⟨b, G, H, hL, h1, h2, _, _, _, _, (p.refl (w-1) w).rev.cast (by simp [rf]) (by simp [rf]) rfl rfl, (q.refl (w-1) w).cast (by simp [rf]; ring) (by simp [rf]; ring) rfl rfl, ?_, ?_, by rw [card_map]; exact hc⟩
  · rw [← Multiset.map_add, hM]; bv_tac'
  · rw [← Multiset.map_add, hX]; sum_tac'

/-! ### The final start -/

/-- **Final start** at state `t = 2c`, `c` odd or not, `c ≥ 1`: all lengths `1, …, 2b` at the centre. A cross link of sum `x` has length `2w - x`. -/
theorem final_start {c t w : ℤ} (hc : 1 ≤ c) (ht : t = 2*c) : ∃ b, 3*c+1 ≤ b ∧ b ≤ 3*c+2 ∧ LowEnds b t t b ∧
    ∃ X, Pt (true, w-b+t) (true, w-b+b) (sd false (w-b) w + sd true (w-b) (w+1)) X ({2*c+1} + {1}) ∧
      X + {2*w-2*c-1} + {2*w-1} = (Finset.Ico (2*w-2*b) (2*w)).val := by
  obtain ⟨b, h1, h2, h3⟩ : ∃ b, 3*c+1 ≤ b ∧ b ≤ 3*c+2 ∧ ¬ (3:ℤ) ∣ t - b := by
    by_cases e : (3:ℤ) ∣ t - (3*c+1)
    · exact ⟨3*c+2, by omega, by omega, by omega⟩
    · exact ⟨3*c+1, by omega, by omega, e⟩
  refine ⟨b, h1, h2, ⟨by ring, by omega, by omega, by omega, le_refl _, h3⟩, ?_⟩
  have p1 := (evU (w-b) (w-c) (w-b) (w-c) (w-c-1-t) (w-b+t) (2*w-2*b) (2*w-2*c-1) (by omega)).rev.pt
  have p2 := (evU (w-c) w (w-c) w (w-c) (w-1) (2*w-2*c) (2*w-1) (by omega)).pt
  have p3 := (p1.joinSame p2).joinSame (Pth.single (true, w-b+b)).pt
  refine ⟨_, p3.cast ?_ rfl ?_, ?_⟩
  · rw [← sd_add false (show w-b ≤ w-c by omega) (show w-c ≤ w by omega), ← sd_add true (show w-b ≤ w-c by omega) (show w-c ≤ w+1 by omega), ← sd_add true (show w-c ≤ w by omega) (show w ≤ w+1 by omega),
      ← sd_one true w, show w-b+b = w by ring]; abel
  · rw [show w-c-1-t-(w-c) = -(2*c+1) by omega, abs_neg, abs_of_pos (by omega), show w-1-(w-b+b) = -1 by ring]; simp
  · rw [← iv_add (show 2*w-2*b ≤ 2*w-2*c-1 by omega) (show 2*w-2*c-1 ≤ 2*w by omega), ← iv_add (show 2*w-2*c-1 ≤ 2*w-2*c by omega) (show 2*w-2*c ≤ 2*w by omega),
      ← iv_add (show 2*w-2*c ≤ 2*w-1 by omega) (show 2*w-1 ≤ 2*w by omega), ← Ico_one (2*w-2*c-1), ← Ico_one (2*w-1), show 2*w-2*c-1+1 = 2*w-2*c by ring, show 2*w-1+1 = 2*w by ring]; abel

/-! ### One ordinary packet -/

theorem LowEnds.symm {a s P Q : ℤ} (h : LowEnds a s P Q) : LowEnds a s Q P :=
  ⟨by rw [add_comm]; exact h.sum, h.Q0, h.Qa, h.P0, h.Pa, fun e => h.mod (by have := (dvd_neg (α := ℤ)).2 e; rwa [neg_sub] at this)⟩

/-- **Ordinary packet.** Low connector of width `a` (state `s`), high connector of width `b` (state `t`); ends `L < J` near the middle. -/
theorem packet {w a b s t P Q G H L J : ℤ} {MA MB : Multiset BV} {XA XB DB : Multiset ℤ} (hA : LowEnds a s P Q) (hB : LowEnds b t G H)
    (pA : Pth (true, a-P) (true, a-Q) MA XA) (pB : Pt (true, w-b+G) (true, w-b+H) MB XB DB) (hLJ : L + J = w + t - s) (hlt : L < J)
    (ha : 32*a ≤ w) (hb : 32*b ≤ w) (hL : 48*w ≤ 100*L) (hJ : 100*J ≤ 52*w) :
    Pt (true, L) (true, J) (MA + MB + (sd false a (w-b) + sd true (a+1) (w-b))) (XA + XB + (Finset.Ico (2*a) (2*w-2*b)).val) DB := by
  wlog hdiv : (3:ℤ) ∣ (J - a) - P + Q + H generalizing P Q G H with key
  · have hs1 := hA.mod; have hs2 := hB.mod
    have u1 : ((J-a)-P+Q+H) % 3 = 1 ∨ ((J-a)-P+Q+H) % 3 = 2 := by omega
    have d1 : (P-Q) % 3 = 1 ∨ (P-Q) % 3 = 2 := by omega
    have d2 : (G-H) % 3 = 1 ∨ (G-H) % 3 = 2 := by omega
    clear * - u1 d1 d2 key hA hB pA pB
    rcases u1 with u | u <;> rcases d1 with d | d <;> rcases d2 with g | g <;>
      first
      | exact key hA.symm hB pA.rev pB (by omega)
      | exact key hA hB.symm pA pB.rev (by omega)
      | exact key hA.symm hB.symm pA.rev pB.rev (by omega)
  obtain ⟨τ, hτ⟩ := hdiv
  have a1 := hA.sum; have a2 := hA.P0; have a3 := hA.Pa; have a4 := hA.Q0; have a5 := hA.Qa
  have b1 := hB.sum; have b2 := hB.P0; have b3 := hB.Pa; have b4 := hB.Q0; have b5 := hB.Qa
  obtain ⟨M₁, X₁, M₂, X₂, M₃, X₃, p1, p2, p3, hM, hX⟩ := four_block (c := w-a-b) (P := P) (Q := Q) (G := G) (H := H) (L := L-a) (J := J-a) (t := τ)
    (by omega) (by omega) a2 b4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have p1 := (p1.shift a a).cast (a' := (true, a-P)) (b' := (true, w-b+H)) (by simp [sh]; ring) (by simp [sh]; ring) rfl rfl
  have p2 := (p2.shift a a).cast (a' := (true, a-Q)) (b' := (true, J)) (by simp [sh]; ring) (by simp [sh]) rfl rfl
  have p3 := (p3.shift a a).cast (a' := (true, w-b+G)) (b' := (true, L)) (by simp [sh]; ring) (by simp [sh]) rfl rfl
  obtain ⟨N1, e1, q1⟩ := p3.rev.pt.glueE pB
  obtain ⟨N2, e2, q2⟩ := q1.glueE p1.rev.pt
  obtain ⟨N3, e3, q3⟩ := q2.glueE pA.pt
  obtain ⟨N4, e4, q4⟩ := q3.glueE p2.pt
  have hM' := congrArg (Multiset.map (sh a a)) hM
  have hX' := congrArg (Multiset.map fun x => x + (a+a)) hX
  rw [Multiset.map_add, Multiset.map_add] at hM' hX'
  refine q4.cast ?_ ?_ (by simp)
  · refine add_left_cancel (a := {(true, w-b+G)} + {(true, w-b+H)} + {(true, a-P)} + {(true, a-Q)}) ?_
    have h1 : map (sh a a) ({(true, -P)} + {(true, -Q)} + {(true, w-a-b+G)} + {(true, w-a-b+H)} + sd false 0 (w-a-b) + sd true 1 (w-a-b)) =
        {(true, w-b+G)} + {(true, w-b+H)} + {(true, a-P)} + {(true, a-Q)} + (sd false a (w-b) + sd true (a+1) (w-b)) := by
      have h2 : map (sh a a) (sd false 0 (w-a-b) + sd true 1 (w-a-b)) = sd false a (w-b) + sd true (a+1) (w-b) := by
        clear * - ha hb a2 a3 b2 b3; bv_tac'
      simp only [Multiset.map_add, map_singleton] at h2 ⊢
      rw [add_assoc _ (map _ (sd false _ _)), h2]
      simp only [sh, if_true]
      rw [show -P + a = a - P by ring, show -Q + a = a - Q by ring, show w-a-b+G+a = w-b+G by ring, show w-a-b+H+a = w-b+H by ring]; abel
    calc _ = map (sh a a) M₃ + ({(true, w-b+G)} + N1) + ({(true, w-b+H)} + N2) + ({(true, a-P)} + N3) + ({(true, a-Q)} + N4) := by abel
      _ = MA + MB + (map (sh a a) M₁ + map (sh a a) M₂ + map (sh a a) M₃) := by rw [← e1, ← e2, ← e3, ← e4]; abel
      _ = _ := by rw [hM', h1]; abel
  · have h1 : map (fun x => x + (a+a)) (Finset.Ico 0 (2*(w-a-b))).val = (Finset.Ico (2*a) (2*w-2*b)).val := by clear * - ha hb a2 a3 b2 b3; sum_tac'
    rw [← h1, ← hX']; abel

end LargeTrees.LongChains
