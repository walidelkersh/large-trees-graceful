import LargeTrees.LongChains.Ports.Transfers

/-!
# Classes 3/4: a whole word of packets (Younso, `automatic_midpoint_ports.tex`)

Depths `0, …, H-1`; depth `0` has width `W+e`, the others `W`. `Word` collects the paper's hypotheses: port coordinates
`p j`, `q j` (within `4` of the common shift `b`), states `s j`, isolated short packets of widths `d j`, flows `φ j` across ordinary boundaries.
`Word.packets`: transfers and packet paths for all depths, with prescribed ends.
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-- Dependent choice along `0, …, H`. -/
theorem chain {σ α : Type} [Inhabited α] {St : ℕ → σ → Prop} {Q : ℕ → σ → σ → α → Prop} (x0 : σ) (h0 : St 0 x0) : ∀ H : ℕ, (∀ j < H, ∀ x, St j x → ∃ y a, St (j+1) y ∧ Q j x y a) →
    ∃ (x : ℕ → σ) (a : ℕ → α), x 0 = x0 ∧ (∀ j ≤ H, St j (x j)) ∧ ∀ j < H, Q j (x j) (x (j+1)) (a j)
  | 0, _ => ⟨fun _ => x0, fun _ => default, rfl, fun j hj => by obtain rfl : j = 0 := by omega
                                                                exact h0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | H + 1, step => by
    obtain ⟨x, a, hx, h1, h2⟩ := chain x0 h0 H fun j hj => step j (by omega)
    obtain ⟨y, b, h3, h4⟩ := step H (by omega) _ (h1 H le_rfl)
    refine ⟨Function.update x (H+1) y, Function.update a H b, by rw [Function.update_of_ne (by omega)]; exact hx, fun j hj => ?_, fun j hj => ?_⟩
    · by_cases h : j = H+1
      · subst h; rw [Function.update_self]; exact h3
      · rw [Function.update_of_ne h]; exact h1 j (by omega)
    · by_cases h : j = H
      · subst h; rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega)]; exact h4
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne h]; exact h2 j (by omega)

structure Word (H : ℕ) (W e b : ℤ) (p q : ℕ → ℤ) (sh : ℕ → Prop) (d φ s : ℕ → ℤ) : Prop where
  hW : 20000 ≤ W
  h8 : (8:ℤ) ∣ W
  he : 18 ≤ e
  he' : 1000*e ≤ W
  hb : 0 ≤ b
  hb4 : (4:ℤ) ∣ b
  hb' : 5000*b ≤ W
  H1 : 1 ≤ H
  s0 : s 0 = e
  step : ∀ j < H, s (j+1) = s j + (-1)^j*(p j + q j)
  lo : ∀ j ≤ H, e - 4 ≤ s j
  hi : ∀ j ≤ H, s j ≤ e + 12 + 2*b
  mod : ∀ j ≤ H, s j % 4 = 2
  p4 : ∀ j < H, -4 ≤ p j - b ∧ p j - b ≤ 4
  q4 : ∀ j < H, -4 ≤ q j - b ∧ q j - b ≤ 4
  ord : ∀ j < H, ¬ sh j → p j ≠ q j
  first : ¬ sh 0
  last : ¬ sh (H-1)
  iso : ∀ j, j + 1 < H → sh j → ¬ sh (j+1)
  short : ∀ j < H, sh j → (d j = 0 ∧ p j = b ∧ q j = b) ∨ (12 ≤ d j ∧ 64*d j ≤ W ∧ d j % 8 = 4 ∧ p j ≠ q j ∧ (p j + q j = 2*b + 4 ∨ p j + q j = 2*b - 4))
  flow : ∀ j, j + 1 < H → ¬ sh j → ¬ sh (j+1) → 4*(e+12+2*b)+8 ≤ |φ (j+1)| ∧ 100*|φ (j+1)| ≤ W

/-- Width of the band at depth `j`. -/
def wdt (W e : ℤ) (j : ℕ) : ℤ := W + if j = 0 then e else 0
/-- Majority index of the port with coordinate `x`. -/
def ix (W e : ℤ) (j : ℕ) (x : ℤ) : ℤ := W/2 + (if j = 0 then e else 0) + (-1)^j*x
/-- Local incoming state. -/
def sin (s : ℕ → ℤ) (j : ℕ) : ℤ := if j = 0 then 0 else s j

open Classical in
/-- Twice the net number of edges entering packet `j` from the left. -/
noncomputable def net (W : ℤ) (sh : ℕ → Prop) (d φ s : ℕ → ℤ) (H j : ℕ) : ℤ :=
  if j = 0 ∨ j = H then 0 else if sh j then -(W - d j + s (j+1) - s j) else if sh (j-1) then W - d (j-1) + s (j-1) - s j else 2*φ j

/-- Packet `j` with incoming transfer `x` and outgoing transfer `y`. -/
def Pack (W e : ℤ) (p q : ℕ → ℤ) (H j : ℕ) (x y : Xfer) (a : Multiset BV × Multiset ℤ × Multiset ℤ) : Prop :=
  Pt (true, ix W e j (p j)) (true, ix W e j (q j)) a.1 a.2.1 (a.2.2.map (2*wdt W e j - ·)) ∧
  a.1 + x.vm + (y.left (wdt W e j)).vp = sd false 0 (wdt W e j) + sd true 0 (wdt W e j + 1) + x.vp + (y.left (wdt W e j)).vm ∧
  a.2.1 + a.2.2 + x.xm + (y.left (wdt W e j)).xp = (Finset.Ico 0 (2*wdt W e j)).val + x.xp + (y.left (wdt W e j)).xm ∧ (j + 1 < H → a.2.2 = 0)

namespace Word
variable {H : ℕ} {W e b : ℤ} {p q : ℕ → ℤ} {sh : ℕ → Prop} {d φ s : ℕ → ℤ}

/-- What is known about packet `j` before its right side is built. -/
def Ready (H : ℕ) (W e : ℤ) (p q : ℕ → ℤ) (sh : ℕ → Prop) (d φ s : ℕ → ℤ) (j : ℕ) (x : Xfer) : Prop :=
  x.net = net W sh d φ s H j ∧ (j = H → x = ⟨0, 0, 0, 0⟩) ∧ (j < H → ¬ sh j → Low (wdt W e j) (sin s j) x) ∧
  (j < H → sh j → ∃ z a, z.net = net W sh d φ s H (j+1) ∧ Low W (s (j+1)) z ∧ Pack W e p q H j x z a)

theorem half (h : Word H W e b p q sh d φ s) {j : ℕ} (hj : j ≤ H) : ∃ r : ℕ, 3 ≤ r ∧ s j = 2*(2*(r:ℤ)+1) := by
  have h1 := h.lo j hj; have h2 := h.mod j hj; have h3 := h.he
  exact ⟨((s j - 2)/4).toNat, by omega, by omega⟩

/-- Sum of the two end indices. -/
theorem ends (h : Word H W e b p q sh d φ s) {j : ℕ} (hj : j < H) : ix W e j (p j) + ix W e j (q j) = wdt W e j + s (j+1) - sin s j := by
  have h1 := h.step j hj; have h2 := h.h8; have h3 := h.s0
  unfold ix wdt sin
  split_ifs with h0
  · subst h0; rw [h3] at h1; simp only [pow_zero, one_mul] at h1 ⊢; omega
  · have : (-1:ℤ)^j*(p j) + (-1)^j*(q j) = (-1)^j*(p j + q j) := by ring
    omega

theorem sgn (j : ℕ) (x : ℤ) : (-1:ℤ)^j*x = x ∨ (-1:ℤ)^j*x = -x := by rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] <;> simp

theorem near (h : Word H W e b p q sh d φ s) (j : ℕ) {x : ℤ} (hx : -4 ≤ x - b ∧ x - b ≤ 4) : 48*wdt W e j ≤ 100*ix W e j x ∧ 100*ix W e j x ≤ 52*wdt W e j := by
  have h1 := h.hW; have h2 := h.he; have h3 := h.he'; have h4 := h.h8; have h6 := h.hb; have h7 := h.hb'
  unfold ix wdt
  split_ifs <;> rcases sgn j x with h5 | h5 <;> omega

/-- Closing an ordinary packet. -/
theorem close (h : Word H W e b p q sh d φ s) {j : ℕ} (hj : j < H) (ho : ¬ sh j) {x y : Xfer} {E : Multiset ℤ} (hx : Low (wdt W e j) (sin s j) x)
    (hy : High (wdt W e j) (s (j+1)) (y.left (wdt W e j)) E) (hE : j + 1 < H → E = 0) : ∃ a, Pack W e p q H j x y a := by
  have n1 := h.near j (h.p4 j hj); have n2 := h.near j (h.q4 j hj)
  have hne : ix W e j (p j) ≠ ix W e j (q j) := fun e1 => h.ord j hj ho (by
    unfold ix at e1; rcases neg_one_pow_eq_or ℤ j with h | h <;> rw [h] at e1 <;> omega)
  obtain ⟨M, X, h1, h2, h3⟩ := hx.close hy (h.ends hj) hne (by have := h.hW; have := h.he; unfold wdt; split_ifs <;> omega) n1.1 n1.2 n2.1 n2.2
  exact ⟨(M, X, E), h1, h2, h3, hE⟩

theorem step_ready (h : Word H W e b p q sh d φ s) {j : ℕ} (hj : j < H) {x : Xfer} (hx : Ready H W e p q sh d φ s j x) :
    ∃ y a, Ready H W e p q sh d φ s (j+1) y ∧ Pack W e p q H j x y a := by
  obtain ⟨-, -, hxl, hxs⟩ := hx
  have k1 := h.hW; have k2 := h.he; have k3 := h.he'; have k4 := h.lo (j+1) hj; have k5 := h.hi (j+1) hj; have b0 := h.hb; have b1 := h.hb'; have b4 := h.hb4
  have hw : W ≤ wdt W e j := by unfold wdt; split_ifs <;> omega
  obtain ⟨r, hr, hs⟩ := h.half (show j+1 ≤ H from hj)
  by_cases hl : j + 1 = H
  · -- the last packet
    have ho : ¬ sh j := by have := h.last; rwa [show H - 1 = j by omega] at this
    obtain ⟨E, hE⟩ := high_final (w := wdt W e j) (t := s (j+1)) (c := 2*r+1) (by omega) hs (by omega)
    have e0 : Xfer.left ⟨0, 0, 0, 0⟩ (wdt W e j) = ⟨0, 0, 0, 0⟩ := by simp [Xfer.left]
    obtain ⟨a, ha⟩ := h.close hj ho (y := ⟨0, 0, 0, 0⟩) (hxl hj ho) (by rw [e0]; exact hE) (fun h' => absurd hl (by omega))
    exact ⟨⟨0, 0, 0, 0⟩, a, ⟨by simp [Xfer.net, net, hl], fun _ => rfl, fun h' => absurd hl (by omega), fun h' => absurd hl (by omega)⟩, ha⟩
  have hj1 : j + 1 < H := by omega
  have wd1 : wdt W e (j+1) = W := by simp [wdt]
  have sn1 : sin s (j+1) = s (j+1) := by simp [sin]
  by_cases ho : sh j
  · -- a short packet: everything is prepared
    obtain ⟨z, a, hz, hlow, ha⟩ := hxs hj ho
    exact ⟨z, a, ⟨hz, fun h' => absurd h' hl, fun _ _ => by rw [wd1, sn1]; exact hlow, fun _ h' => absurd h' (h.iso j hj1 ho)⟩, ha⟩
  by_cases hn : sh (j+1)
  · -- the next packet is short
    have hj2 : j + 2 < H := by
      by_contra h'
      have : H - 1 = j + 1 := by omega
      exact h.last (this ▸ hn)
    obtain ⟨r', hr', hs'⟩ := h.half (show j+1+1 ≤ H by omega)
    have k6 := h.lo (j+1+1) (by omega); have k7 := h.hi (j+1+1) (by omega)
    have hst := h.step (j+1) hj1
    have hen := h.ends hj1
    rw [wd1, sn1] at hen
    have hp4 := h.p4 (j+1) hj1; have hq4 := h.q4 (j+1) hj1
    have hix (x) : ix W e (j+1) x = W/2 + (-1)^(j+1)*x := by simp [ix]
    have h8 := h.h8
    have hds : (-1:ℤ)^(j+1)*(p (j+1) + q (j+1)) = (-1)^(j+1)*p (j+1) + (-1)^(j+1)*q (j+1) := by ring
    obtain ⟨B, hB, hcase, hb1, hb2⟩ : ∃ B : ℤ, (B = b ∨ B = -b) ∧ ((d (j+1) = 0 ∧ s (j+1+1) = s (j+1) + 2*B ∧ (-1)^(j+1)*p (j+1) = B) ∨
        (12 ≤ d (j+1) ∧ 64*d (j+1) ≤ W ∧ d (j+1) % 8 = 4 ∧ (-1)^(j+1)*p (j+1) ≠ (-1)^(j+1)*q (j+1) ∧ (s (j+1+1) = s (j+1) + 2*B + 4 ∨ s (j+1+1) = s (j+1) + 2*B - 4))) ∧
        (-4 ≤ (-1:ℤ)^(j+1)*p (j+1) - B ∧ (-1:ℤ)^(j+1)*p (j+1) - B ≤ 4) ∧ (-4 ≤ (-1:ℤ)^(j+1)*q (j+1) - B ∧ (-1:ℤ)^(j+1)*q (j+1) - B ≤ 4) := by
      have h9 := h.short (j+1) hj1 hn
      rcases neg_one_pow_eq_or ℤ (j+1) with h' | h' <;> rw [h'] at hst ⊢
      · exact ⟨b, .inl rfl, by omega, by omega, by omega⟩
      · exact ⟨-b, .inr rfl, by omega, by omega, by omega⟩
    obtain ⟨y, z, y1, z1, y2, z2, M, X, m1, m2, m3⟩ := short_packet (k := 2*r+1) (k' := 2*r'+1) (W := W) (d := d (j+1)) (s := s (j+1)) (t := s (j+1+1)) (v := wdt W e j) (w := W)
      (x := ix W e (j+1) (p (j+1))) (by omega) (by omega) (by push_cast; omega) (by push_cast; omega) k1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [hix]; omega)
    obtain ⟨a, ha⟩ := h.close hj ho (y := y) (hxl hj ho) y1 (fun _ => rfl)
    refine ⟨y, a, ⟨?_, fun h' => absurd h' hl, fun _ h' => absurd hn h', fun _ _ => ⟨z, (M, X, 0), ?_, z1, ?_⟩⟩, ha⟩
    · rw [y2, net, if_neg (by omega), if_pos hn]
    · rw [z2, net, if_neg (by omega), if_neg (h.iso (j+1) hj2 hn), Nat.add_sub_cancel, if_pos hn]
    · refine ⟨?_, by rw [wd1]; exact m2, by rw [wd1]; simpa using m3, fun _ => rfl⟩
      rw [show ix W e (j+1) (q (j+1)) = W + s (j+1+1) - s (j+1) - ix W e (j+1) (p (j+1)) by omega]
      exact m1
  · -- both ordinary
    obtain ⟨f1, f2⟩ := h.flow j hj1 ho hn
    have hnet : net W sh d φ s H (j+1) = 2*φ (j+1) := by rw [net, if_neg (by omega), if_neg hn, Nat.add_sub_cancel, if_neg ho]
    obtain ⟨y, y1, y2, y3⟩ : ∃ y : Xfer, Low W (s (j+1)) y ∧ High (wdt W e j) (s (j+1)) (y.left (wdt W e j)) 0 ∧ y.net = 2*φ (j+1) := by
      rcases le_total 0 (φ (j+1)) with h' | h'
      · rw [abs_of_nonneg h'] at f1 f2
        exact don_left (r := r) (m := 2*r+1) (by omega) rfl hs (by omega) (by omega) (by omega)
      · rw [abs_of_nonpos h'] at f1 f2
        obtain ⟨y, a1, a2, a3⟩ := don_right (r := r) (m := 2*r+1) (s := s (j+1)) (f := -φ (j+1)) (v := wdt W e j) (w := W) (by omega) rfl hs (by omega) (by omega) (by omega)
        exact ⟨y, a1, a2, by rw [a3]; ring⟩
    obtain ⟨a, ha⟩ := h.close hj ho (y := y) (hxl hj ho) y2 (fun _ => rfl)
    exact ⟨y, a, ⟨by rw [y3, hnet], fun h' => absurd h' hl, fun _ _ => by rw [wd1, sn1]; exact y1, fun _ h' => absurd h' hn⟩, ha⟩

/-- **All packets of a word.** -/
theorem packets (h : Word H W e b p q sh d φ s) : ∃ (x : ℕ → Xfer) (a : ℕ → Multiset BV × Multiset ℤ × Multiset ℤ), x 0 = ⟨0, 0, 0, 0⟩ ∧ x H = ⟨0, 0, 0, 0⟩ ∧
    (∀ j ≤ H, (x j).net = net W sh d φ s H j) ∧ ∀ j < H, Pack W e p q H j (x j) (x (j+1)) (a j) := by
  have h0 : Ready H W e p q sh d φ s 0 ⟨0, 0, 0, 0⟩ := by
    have h1 := h.H1; have h2 := h.hW; have h3 := h.he
    exact ⟨by simp [Xfer.net, net], fun _ => rfl, fun _ _ => by rw [show sin s 0 = 0 from rfl]; exact low_zero (by unfold wdt; simp; omega), fun _ h' => absurd h' h.first⟩
  obtain ⟨x, a, x0, h1, h2⟩ := chain (St := Ready H W e p q sh d φ s) (Q := Pack W e p q H) _ h0 H fun j hj x hx => h.step_ready hj hx
  exact ⟨x, a, x0, (h1 H le_rfl).2.1 rfl, fun j hj => (h1 j hj).1, h2⟩

end Word

end LargeTrees.LongChains
