import LargeTrees.LongChains.Ports.BandPaths

/-!
# Classes 3/4: donation and reception starts, joining two starts
(Younso, `automatic_midpoint_ports.tex` §§4–6, `isolated.tex` "Joining two starts")
-/

namespace LargeTrees.LongChains
open Multiset LargeTrees.BoundedSkeleton

/-- A low start of width `a` at state `s`: `V`-ends `a-P`, `a-Q`. -/
structure LowEnds (a s P Q : ℤ) : Prop where
  sum : P + Q = a + s
  P0 : 0 ≤ P
  Pa : P ≤ a
  Q0 : 0 ≤ Q
  Qa : Q ≤ a
  mod : ¬ (3:ℤ) ∣ P - Q

/-- **Reception start** (`a = s+1`): arms from the shared positions `U_{-1}`, `U_{s-1}`. -/
theorem receive_start {k : ℕ} (hk : 2 ≤ k) {s : ℤ} (hs : s = 2*k) : LowEnds (s+1) s s (s+1) ∧
    ∃ M₁ X₁ M₂ X₂, Pth (false, -1) (true, s+1-s) M₁ X₁ ∧ Pth (false, s-1) (true, s+1-(s+1)) M₂ X₂ ∧
      M₁ + M₂ = {(false, -1)} + sd false 0 (s+1) + sd true 0 (s+2) ∧ X₁ + X₂ = (Finset.Ico 0 (2*(s+1))).val := by
  refine ⟨⟨by ring, by omega, by omega, by omega, le_refl _, by omega⟩, ?_⟩
  obtain ⟨M₁, X₁, M₂, X₂, p, q, hM, hX⟩ := o_start hk hs
  refine ⟨_, _, _, _, (p.shift (-1) 0).cast (by simp [sh]) (by simp [sh]) rfl rfl, (q.shift (-1) 0).cast (by simp [sh]; ring) (by simp [sh]) rfl rfl, ?_, ?_⟩
  · rw [← Multiset.map_add, hM]; bv_tac'
  · rw [← Multiset.map_add, hX]; sum_tac'

/-- Even order with all data prescribed. -/
theorem evU (A A' B B' x y lo hi : ℤ) (h : A ≤ x ∧ x < A' ∧ B' - B = A' - A ∧ y = B' + A - 1 - x ∧ lo = A + B ∧ hi = A' + B' - 1) :
    Pth (false, x) (true, y) (sd false A A' + sd true B B') (Finset.Ico lo hi).val := by
  obtain ⟨h1, h2, h3, rfl, rfl, rfl⟩ := h
  have := Pth.evenU (A := A) (B := B) (h := A'-A) h1 (by omega)
  rw [show A + (A'-A) = A' by ring, show B + (A'-A) = B' by omega] at this
  exact this.cast rfl (by congr 1; omega) rfl (by congr 2; omega)

/-- Odd order with all data prescribed, long side `U`. -/
theorem odU (A A' B B' x y lo hi : ℤ) (h : A ≤ x ∧ x < A' ∧ B' - B = A' - A - 1 ∧ (A' = A + 1 ∨ 2*x ≠ A + A' - 1) ∧ y = A + A' - 1 - x ∧ lo = A + B ∧ hi = A' + B' - 1) :
    Pth (false, x) (false, y) (sd false A A' + sd true B B') (Finset.Ico lo hi).val := by
  obtain ⟨h1, h2, h3, h4, rfl, rfl, rfl⟩ := h
  have := Pth.oddU (A := A) (B := B) (h := A'-A-1) h1 (by omega) (by omega)
  rw [show A + (A'-A-1) + 1 = A' by ring, show B + (A'-A-1) = B' by omega] at this
  exact this.cast rfl (by congr 1; omega) rfl (by congr 2; omega)

/-- Odd order with all data prescribed, long side `V`. -/
theorem odV (A A' B B' x y lo hi : ℤ) (h : B ≤ x ∧ x < B' ∧ B' - B - 1 = A' - A ∧ (B' = B + 1 ∨ 2*x ≠ B + B' - 1) ∧ y = B + B' - 1 - x ∧ lo = A + B ∧ hi = A' + B' - 1) :
    Pth (true, x) (true, y) (sd false A A' + sd true B B') (Finset.Ico lo hi).val := by
  obtain ⟨h1, h2, h3, h4, rfl, rfl, rfl⟩ := h
  have := Pth.oddV (A := A) (B := B) (h := B'-B-1) h1 (by omega) (by omega)
  rw [show B + (B'-B-1) + 1 = B' by ring, show A + (B'-B-1) = A' by omega] at this
  exact this.cast rfl (by congr 1; omega) rfl (by congr 2; omega)

theorem sd_add (s : Bool) {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) : sd s a b + sd s b c = sd s a c := by
  rw [sd, sd, ← Multiset.map_add, Ico_add_gen h1 h2 rfl]; rfl

theorem sd_one (s : Bool) (a : ℤ) : ({(s, a)} : Multiset BV) = sd s a (a+1) := by rw [sd, Ico_one]; rfl

theorem iv_add {a b c : ℤ} (h1 : a ≤ b) (h2 : b ≤ c) : (Finset.Ico a b).val + (Finset.Ico b c).val = (Finset.Ico a c).val := Ico_add_gen h1 h2 rfl

/-! ### Joining two starts -/

theorem fb_verts {A L F c : ℤ} (S₁ S₂ S₃ S₄ : Multiset BV) (h0 : 0 ≤ A) (h1 : A ≤ L) (h2 : L ≤ F) (h3 : F + 1 ≤ c) :
    (S₁ + (sd false 0 A + sd true 1 (A+1)) + (sd false F c + sd true (F+1) c) + S₂) + (S₃ + (sd false L F + sd true (L+1) (F+1))) + (S₄ + (sd false A L + sd true (A+1) (L+1))) =
      S₁ + S₃ + S₄ + S₂ + sd false 0 c + sd true 1 c := by
  rw [← sd_add false h0 (h1.trans (h2.trans (by omega : F ≤ c))), ← sd_add false h1 (h2.trans (by omega : F ≤ c)), ← sd_add false h2 (by omega : F ≤ c),
    ← sd_add true (show 1 ≤ A+1 by omega) (show A+1 ≤ c by omega), ← sd_add true (show A+1 ≤ L+1 by omega) (show L+1 ≤ c by omega), ← sd_add true (show L+1 ≤ F+1 by omega) h3]
  abel

theorem fb_sums {A L F c : ℤ} (h0 : 0 < A) (h1 : A < L) (h2 : L < F) (h3 : F + 1 ≤ c) :
    ({0} + (Finset.Ico 1 (2*A)).val + {2*L} + (Finset.Ico (2*F+1) (2*c-1)).val + {2*c-1}) + ({2*A} + (Finset.Ico (2*L+1) (2*F)).val) + ({2*F} + (Finset.Ico (2*A+1) (2*L)).val) =
      (Finset.Ico 0 (2*c)).val := by
  sum_tac'

/-- **Joining two starts.** Between low ends `V_{-P}, V_{-Q}` and high ends `V_{c+G}, V_{c+H}` the free bands `U[0,c)`, `V[1,c)`
and the sums `[0, 2c)` form three connecting paths; the ends `L`, `J` stay free. -/
theorem four_block {c P Q G H L J t : ℤ} (h1 : L + J = c + G + H - P - Q) (h2 : 3*t = J - P + Q + H) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (b1 : P < L - t) (b2 : L ≤ 2*(L-t)+Q) (b3 : 2*(L-t)+Q < L+t+P-H) (b5 : 2*(L+t+P-H)-c-G < L) (b6 : 2*H < c-1-(L+t+P-H)) :
    ∃ M₁ X₁ M₂ X₂ M₃ X₃, Pth (true, -P) (true, c+H) M₁ X₁ ∧ Pth (true, -Q) (true, J) M₂ X₂ ∧ Pth (true, c+G) (true, L) M₃ X₃ ∧
      M₁ + M₂ + M₃ = {(true, -P)} + {(true, -Q)} + {(true, c+G)} + {(true, c+H)} + sd false 0 c + sd true 1 c ∧ X₁ + X₂ + X₃ = (Finset.Ico 0 (2*c)).val := by
  obtain ⟨A, hA⟩ : ∃ A, A = L - t := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = L + t + P - H := ⟨_, rfl⟩
  have p1 := (((evU 0 A 1 (A+1) P (A-P) 1 (2*A) (by omega)).cons (-P)).join (odU F c (F+1) c (F+H) (c-1-H) (2*F+1) (2*c-1) (by omega))).snoc (c+H)
  have p2 := (evU L F (L+1) (F+1) (2*A+Q) J (2*L+1) (2*F) (by omega)).cons (-Q)
  have p3 := (evU A L (A+1) (L+1) (2*F-c-G) L (2*A+1) (2*L) (by omega)).cons (c+G)
  simp only [Bool.not_false, show -P + P = 0 by ring, show A - P + (F + H) = 2*L by omega, show c - 1 - H + (c + H) = 2*c - 1 by ring, show -Q + (2*A+Q) = 2*A by ring,
    show c + G + (2*F-c-G) = 2*F by ring] at p1 p2 p3
  exact ⟨_, _, _, _, _, _, p1, p2, p3, fb_verts _ _ _ _ (by omega) (by omega) (by omega) (by omega), fb_sums (by omega) (by omega) (by omega) (by omega)⟩

/-! ### Donation -/

theorem dn_verts {s i v u j d a : ℤ} (S : Multiset BV) (h1 : 0 ≤ s) (h2 : s + 1 ≤ i) (h3 : i + 1 ≤ v) (h4 : v + 1 ≤ j) (h5 : i + 1 ≤ u) (h6 : u ≤ j) (h7 : j + 1 ≤ d) (h8 : d ≤ a) :
    (S + {(false, s+1)} + (sd false 1 (s+1) + sd false (s+2) (i+1) + sd true 1 (i+1)) + (sd true (i+1) v + sd true (v+1) j + sd false (i+1) u + sd false (u+1) (j+1)) +
      (sd false (j+1) d + sd true j d) + {(false, 0)} + {(true, 0)}) + ({(true, v)} + {(false, u)} + (sd false d a + sd true d (a+1))) = S + sd false 0 a + sd true 0 (a+1) := by
  rw [← sd_add false (show 0 ≤ 1 by norm_num) (show 1 ≤ a by omega), ← sd_add false (show 1 ≤ s+1 by omega) (show s+1 ≤ a by omega), ← sd_add false (show s+1 ≤ s+2 by omega) (show s+2 ≤ a by omega),
    ← sd_add false (show s+2 ≤ i+1 by omega) (show i+1 ≤ a by omega), ← sd_add false h5 (show u ≤ a by omega), ← sd_add false (show u ≤ u+1 by omega) (show u+1 ≤ a by omega),
    ← sd_add false (show u+1 ≤ j+1 by omega) (show j+1 ≤ a by omega), ← sd_add false h7 h8,
    ← sd_add true (show 0 ≤ 1 by norm_num) (show 1 ≤ a+1 by omega), ← sd_add true (show 1 ≤ i+1 by omega) (show i+1 ≤ a+1 by omega), ← sd_add true h3 (show v ≤ a+1 by omega),
    ← sd_add true (show v ≤ v+1 by omega) (show v+1 ≤ a+1 by omega), ← sd_add true h4 (show j ≤ a+1 by omega), ← sd_add true (show j ≤ d by omega) (show d ≤ a+1 by omega),
    sd_one false (s+1), sd_one false 0, sd_one true 0, sd_one true v, sd_one false u, show s+1+1 = s+2 by ring, show (0:ℤ)+1 = 1 by ring]
  abel

theorem dn_core {i s q : ℤ} {XC : Multiset ℤ} (h : XC + {2*s+q} + {s+q} = (Finset.Ico (-1) (2*s+2)).val) :
    XC.map (fun x => x + (i+1+(i+1))) + {2*i+2+2*s+q} + {2*i+2+s+q} = (Finset.Ico (2*i+1) (2*i+2*s+4)).val := by
  have := congrArg (Multiset.map fun x => x + (i+1+(i+1))) h
  rw [Multiset.map_add, Multiset.map_add, map_singleton, map_singleton] at this
  rw [show 2*i+2+2*s+q = 2*s+q+(i+1+(i+1)) by ring, show 2*i+2+s+q = s+q+(i+1+(i+1)) by ring, this]
  sum_tac'

/-- **Donation start** at state `s = 2m`, `m = 2r+1`: a path `V_{-s} – V_0` with `2f` edges and a second path with the two free ends. -/
theorem donate_start {r : ℕ} (hr : 1 ≤ r) {m s f : ℤ} (hm : m = 2*r+1) (hs : s = 2*m) (hf : 4*s+5 ≤ f) :
    ∃ a P Q, LowEnds a s P Q ∧ a ≤ 3*f+5 ∧ 3*f+4 ≤ a ∧ ∃ M₁ X₁ M₂ X₂, Pth (true, -s) (true, 0) M₁ X₁ ∧ Pth (true, a-P) (true, a-Q) M₂ X₂ ∧
      M₁ + M₂ = {(true, -s)} + sd false 0 a + sd true 0 (a+1) ∧ X₁ + X₂ = (Finset.Ico 0 (2*a)).val ∧ ((card M₁ : ℕ) : ℤ) = 2*f+1 := by
  obtain ⟨p, i, hp, hfi⟩ : ∃ p i : ℤ, (p = 0 ∨ p = 1) ∧ f = 2*i+2+2*s+p := ⟨f % 2, (f-2-2*s-f%2)/2, by omega, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, d = f + 1 := ⟨_, rfl⟩
  obtain ⟨h, hh, hh'⟩ : ∃ h, (h = 2*d+1 ∨ h = 2*d+2) ∧ ¬ (3:ℤ) ∣ h+1+p := by
    by_cases e : (3:ℤ) ∣ 2*d+1+1+p
    · exact ⟨2*d+2, .inr rfl, by omega⟩
    · exact ⟨2*d+1, .inl rfl, e⟩
  obtain ⟨XC, hC, hXC⟩ := donate_core hr hm hp
  obtain ⟨v, hv⟩ : ∃ v, v = i+1+m := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = i+1+m+p := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = i+s+2 := ⟨_, rfl⟩
  have p1 := (Pth.single (true, -s)).snoc (s+1)
  have b1 := (evU 1 (i+1) 1 (i+1) (s+1) (i-s) 2 (2*i+1) (by omega)).cast rfl rfl (M' := {(false, s+1)} + (sd false 1 (s+1) + sd false (s+2) (i+1) + sd true 1 (i+1)))
    (by rw [← sd_add false (show 1 ≤ s+1 by omega) (show s+1 ≤ i+1 by omega), ← sd_add false (show s+1 ≤ s+2 by omega) (show s+2 ≤ i+1 by omega), sd_one false (s+1), show s+1+1 = s+2 by ring]; abel) rfl
  have b2 := (hC.shift (i+1) (i+1)).cast (a' := (true, i-s)) (b' := (false, j)) (M' := {(true, i-s)} + (sd true (i+1) v + sd true (v+1) j + sd false (i+1) u + sd false (u+1) (j+1)))
    (by simp [sh]; omega) (by simp [sh]; omega) (by clear hh hh' hp; unfold coreM; bv_tac') rfl
  have b3 := (evU j d j d j (d-1) (2*j) (2*d-1) (by omega)).cast rfl rfl (M' := {(false, j)} + (sd false (j+1) d + sd true j d))
    (by rw [← sd_add false (show j ≤ j+1 by omega) (show j+1 ≤ d by omega), sd_one false j]; abel) rfl
  have p5 := ((((p1.glue b1).glue b2).glue b3).snoc 0).snoc 0
  have q := ((Pth.single (true, v)).snoc u).join (odV d (d+h) d (d+h+1) (2*d-1-u) (h+1+u) (2*d) (2*d+2*h) (by omega))
  simp only [Bool.not_true, Bool.not_false] at p5 q
  refine ⟨d+h, d+h-v, d+h-(h+1+u), ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega, by omega, _, _, _, _, p5,
    q.cast (by simp) (by simp) rfl rfl, dn_verts _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ?_, ?_⟩
  · have e := dn_core (i := i) (s := s) (q := p) (XC := XC) (by rw [show 2*s+p = 4*m+p by omega, show s+p = 2*m+p by omega, show 2*s+2 = 4*m+2 by omega]; exact hXC)
    rw [show -s+(s+1) = 1 by ring, show d-1+0 = 2*i+2+2*s+p by omega, show v+u = 2*i+2+s+p by omega, show u+(2*d-1-u) = 2*d-1 by ring, show (0:ℤ)+0 = 0 by ring]
    calc _ = {0} + {1} + (Finset.Ico 2 (2*i+1)).val + (XC.map (fun x => x + (i+1+(i+1))) + {2*i+2+2*s+p} + {2*i+2+s+p}) + (Finset.Ico (2*j) (2*d-1)).val + {2*d-1} + (Finset.Ico (2*d) (2*d+2*h)).val := by abel
      _ = _ := by
        rw [e, ← iv_add (show 0 ≤ 1 by norm_num) (show 1 ≤ 2*(d+h) by omega), ← iv_add (show (1:ℤ) ≤ 2 by norm_num) (show 2 ≤ 2*(d+h) by omega), ← iv_add (show 2 ≤ 2*i+1 by omega) (show 2*i+1 ≤ 2*(d+h) by omega),
          ← iv_add (show 2*i+1 ≤ 2*j by omega) (show 2*j ≤ 2*(d+h) by omega), ← iv_add (show 2*j ≤ 2*d-1 by omega) (show 2*d-1 ≤ 2*(d+h) by omega), ← iv_add (show 2*d-1 ≤ 2*d by omega) (show 2*d ≤ 2*(d+h) by omega),
          ← Ico_one 0, ← Ico_one 1, ← Ico_one (2*d-1), show 2*i+2*s+4 = 2*j by omega, show 2*d-1+1 = 2*d by ring, show 2*(d+h) = 2*d+2*h by ring, show (0:ℤ)+1 = 1 by ring, show (1:ℤ)+1 = 2 by ring]
        abel
  · simp only [card_add, card_singleton, Nat.cast_add, Nat.cast_one]
    rw [card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega), card_sd _ (by omega)]
    omega

end LargeTrees.LongChains
