import LargeTrees.LongChains.Hubs.LinksAsEdges
import LargeTrees.LongChains.Lengths.ShortAndTotal

/-!
# Class 4: tilted hub links

A child of a hub may have the kind `4` or `5`: its labels move away from the hub, so its link is long more often than short. `pl`: node of one link, exact up to shifts of blocks; below `X₁` it is raised to the untilted profile.
**`pl_up`**, **`pl_lo`**: the link loads every length like its node; **`pl_near`**: the node in terms of the profile; **`pl_total`**: the total load of a link node.
**`Bulk.hnd`**: nodes of the rows together with their hub links; **`Bulk.hnd_nod`**: they form a `Bulk.Nod`, a tilted link counts like an edge of a tilted connector.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

section one
variable {N m : ℕ} {θ B ω X₀ X₁ : ℝ}

/-- Node of a hub link of kind `κ` and type `β`. -/
def pl (N m : ℕ) (θ X₀ X₁ : ℝ) (κ : ℕ) (β : Bool) (D : ℕ) : ℝ :=
  if D < N then if κ = 0 then 2*baseW N X₀ X₁ (N-1-D) else if D < ⌈X₁⌉₊ then max (lb N m θ (baseW N X₀ X₁) κ (tb N β (N-1-D))) (baseW N X₀ X₁ (N-1-D)*(2 + θ*(2*D/N - 1))) else lb N m θ (baseW N X₀ X₁) κ (tb N β (N-1-D)) else 0

/-- Error of a link against its node. -/
def plE (N m : ℕ) (X₀ X₁ B ω : ℝ) : ℝ := 2*(Real.log 12 / Real.log (X₁/X₀))/tw N X₀ X₁ + 5*(8*B/(2*m+1) + 2*ω) + 11*ω

theorem lb_tb (hN : 0 < N) {w : ℕ → ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) (κ : ℕ) (β : Bool) {i j : ℕ} (hi : i < N) (hj : j < N) (h : i ≤ j + 5) (h' : j ≤ i + 5) :
    |lb N m θ w κ (tb N β i) - lb N m θ w κ (tb N β j)| ≤ 5*(8*B/(2*m+1) + 2*ω) := by
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 := hs.om0 h0
  have s0 : 0 ≤ 8*B/(2*m+1) + 2*ω := by positivity
  have st : ∀ n a, a + n < N → |lb N m θ w κ a - lb N m θ w κ (a+n)| ≤ n*(8*B/(2*m+1) + 2*ω) := fun n => by
    induction n with
    | zero => intro a _; simp
    | succ n ih =>
      intro a ha
      have g1 := ih a (by omega)
      have g2 := lb_shift hN h0 h1 hs (κ := κ) (j := a+n) (by omega)
      have g3 := abs_sub_le (lb N m θ w κ a) (lb N m θ w κ (a+n)) (lb N m θ w κ (a+(n+1)))
      rw [← add_assoc] at g3 ⊢; push_cast; linarith
  have key : ∀ a c, a < N → c < N → a ≤ c → c ≤ a + 5 → |lb N m θ w κ a - lb N m θ w κ c| ≤ 5*(8*B/(2*m+1) + 2*ω) := fun a c _ hc h2 h3 => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h2
    exact (st n a hc).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n ≤ 5)) s0)
  have a1 := tb_lt β hi; have a2 := tb_lt β hj
  rcases le_total (tb N β i) (tb N β j) with h2 | h2
  · exact key _ _ a1 a2 h2 (by unfold tb; split_ifs <;> omega)
  · rw [abs_sub_comm]; exact key _ _ a2 a1 h2 (by unfold tb; split_ifs <;> omega)

/-- No label of a tilted hub child next to the ends. -/
theorem lb_end {w : ℕ → ℝ} (hw : BaseW N w) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ w B ω) {κ : ℕ} (hκ : κ = 4 ∨ κ = 5) (β : Bool) {j : ℕ} (hj : j < N) (h : j ≤ 5) : lb N m θ w κ (tb N β j) ≤ 11*ω := by
  have g := (abs_le.1 (lb_even hw hN h0 h1 hs hκ (tb_lt β hj))).2
  have z : w (2*tb N β j) = 0 := by_contra fun hz => by
    have := hs.supp _ hz; unfold tb at this; split_ifs at this <;> omega
  rw [z] at g; linarith

variable (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2) (hs : Slow N m θ (baseW N X₀ X₁) B ω) (hw : BaseW N (baseW N X₀ X₁))

theorem pl_zero (β : Bool) (D : ℕ) : pl N m θ X₀ X₁ 0 β D = 2/tw N X₀ X₁ * (1 - uwE N X₀ X₁ D) := by
  unfold pl uwE; rw [if_pos rfl]; split_ifs
  · rw [baseW_uw]; ring
  · ring

include h0 h1 hs hw in
theorem pl_nn {κ : ℕ} (hκ : κ ≠ 3) (β : Bool) (D : ℕ) : 0 ≤ pl N m θ X₀ X₁ κ β D := by
  unfold pl
  split_ifs with h h2 h3
  · exact mul_nonneg zero_le_two (hw.nn _)
  · exact le_max_of_le_left (lb_nn hw (by omega) h0 h1 hs hκ (tb_lt β (by omega)))
  · exact lb_nn hw (by omega) h0 h1 hs hκ (tb_lt β (by omega))
  · exact le_rfl

include h0 h1 hs hw in
/-- **A link loads every length at most like its node.** -/
theorem pl_up (hN : 20 ≤ N) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw N X₀ X₁) {b T : ℕ} (hb : 0 < b) {κ : ℕ} (hκ : κ = 0 ∨ κ = 4 ∨ κ = 5) (β : Bool) {e x d : ℕ} (he : T + N*b ≤ e ∧ e ≤ T + N*b + 3*b) (hx : x + d = e) (hxe : x < T + N*b) :
    den N m θ (baseW N X₀ X₁) b T κ β x ≤ (itp b (pl N m θ X₀ X₁ κ β) d + plE N m X₀ X₁ B ω)/b := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 := hs.om0 h0
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg ((one_le_div (by linarith)).2 x1.le))
  have la' := div_nonneg (mul_nonneg zero_le_two la) hW.le
  have s0 : 0 ≤ 5*(8*B/(2*m+1) + 2*ω) := by positivity
  rcases hκ with rfl | hκ
  · refine (den_hub (m := m) (θ := θ) x0 x1 hb hW β he hx hxe).trans ?_
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ b0.le
    rw [show pl N m θ X₀ X₁ 0 β = fun D => 2/tw N X₀ X₁ * (1 - uwE N X₀ X₁ D) from funext fun D => pl_zero β D, itp_mul, itp_sub (fun _ => 1), itp_const hb]
    unfold plE
    rw [show 2*(1 - itp b (uwE N X₀ X₁) d + Real.log 12 / Real.log (X₁/X₀))/tw N X₀ X₁ = 2/tw N X₀ X₁*(1 - itp b (uwE N X₀ X₁) d) + 2*(Real.log 12 / Real.log (X₁/X₀))/tw N X₀ X₁ by ring]
    linarith
  have h3 : κ ≠ 3 := by omega
  have p0 := fun D => pl_nn h0 h1 hs hw h3 β D
  have e0 : 0 ≤ plE N m X₀ X₁ B ω := by unfold plE; linarith
  unfold den
  split_ifs with h
  swap
  · exact div_nonneg (add_nonneg (itp_ge hb (p0 _) (p0 _)) e0) b0.le
  refine div_le_div_of_nonneg_right ?_ b0.le
  obtain ⟨j, hj⟩ : ∃ j, j = (x-T)/b := ⟨_, rfl⟩
  have j1 : j*b ≤ x - T := by rw [hj]; exact Nat.div_mul_le_self _ _
  have j2 : x - T < (j+1)*b := by rw [hj]; exact (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
  have jN : j < N := by rw [hj]; exact (Nat.div_lt_iff_lt_mul hb).2 (by omega)
  rw [← hj]
  have dD : d/b + j ≤ N + 3 := by
    have e1 : (d/b)*b ≤ d := Nat.div_mul_le_self _ _
    have e2 : (d/b + j)*b ≤ (N+3)*b := by rw [add_mul, add_mul]; omega
    exact Nat.le_of_mul_le_mul_right e2 hb
  have dD' : N ≤ d/b + j + 1 := by
    have e1 : d < (d/b+1)*b := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
    have e2 : N*b < (d/b + 1 + (j+1))*b := by rw [add_mul (d/b+1)]; omega
    have := Nat.lt_of_mul_lt_mul_right e2; omega
  have key : ∀ D, D + j ≤ N + 4 → N ≤ D + j + 1 → lb N m θ (baseW N X₀ X₁) κ (tb N β j) - plE N m X₀ X₁ B ω ≤ pl N m θ X₀ X₁ κ β D := fun D g1 g2 => by
    by_cases hD : D < N
    · have g3 := (abs_le.1 (lb_tb (by omega) h0 h1 hs κ β jN (show N-1-D < N by omega) (by omega) (by omega))).2
      have g4 : lb N m θ (baseW N X₀ X₁) κ (tb N β (N-1-D)) ≤ pl N m θ X₀ X₁ κ β D := by
        unfold pl; rw [if_pos hD, if_neg (by omega)]; split_ifs; exacts [le_max_left _ _, le_rfl]
      unfold plE; linarith
    · have g3 := lb_end hw (by omega) h0 h1 hs hκ β jN (by omega)
      have := p0 D
      unfold plE; linarith
  have := itp_ge hb (d := d) (key (d/b) (by omega) (by omega)) (key (d/b+1) (by omega) (by omega))
  linarith

include h0 h1 hs hw in
/-- **A link loads the long lengths at least like its node.** -/
theorem pl_lo (hN : 20 ≤ N) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw N X₀ X₁) {b T : ℕ} (hb : 0 < b) {κ : ℕ} (hκ : κ = 0 ∨ κ = 4 ∨ κ = 5) (β : Bool) {e x d : ℕ} (he : T + N*b ≤ e ∧ e ≤ T + N*b + 3*b) (hx : x + d = e) (hT : T ≤ x) (hj2 : 2*((x-T)/b) ≤ N) (hY : ⌈X₁⌉₊ ≤ d/b) :
    (itp b (pl N m θ X₀ X₁ κ β) d - plE N m X₀ X₁ B ω)/b ≤ den N m θ (baseW N X₀ X₁) b T κ β x := by
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 := hs.om0 h0
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg ((one_le_div (by linarith)).2 x1.le))
  have la' := div_nonneg (mul_nonneg zero_le_two la) hW.le
  have s0 : 0 ≤ 5*(8*B/(2*m+1) + 2*ω) := by positivity
  rcases hκ with rfl | hκ
  · refine le_trans ?_ (den_hub_ge (m := m) (θ := θ) x0 x1 hb hN hW β he.1 hx hT hj2)
    rw [← div_div (2*(1 - itp b (uwE N X₀ X₁) d - Real.log 12 / Real.log (X₁/X₀)))]
    refine div_le_div_of_nonneg_right ?_ b0.le
    rw [show pl N m θ X₀ X₁ 0 β = fun D => 2/tw N X₀ X₁ * (1 - uwE N X₀ X₁ D) from funext fun D => pl_zero β D, itp_mul, itp_sub (fun _ => 1), itp_const hb]
    unfold plE
    rw [show 2*(1 - itp b (uwE N X₀ X₁) d - Real.log 12 / Real.log (X₁/X₀))/tw N X₀ X₁ = 2/tw N X₀ X₁*(1 - itp b (uwE N X₀ X₁) d) - 2*(Real.log 12 / Real.log (X₁/X₀))/tw N X₀ X₁ by ring]
    linarith
  have h3 : κ ≠ 3 := by omega
  have e0 : 0 ≤ plE N m X₀ X₁ B ω := by unfold plE; linarith
  obtain ⟨j, hj⟩ : ∃ j, j = (x-T)/b := ⟨_, rfl⟩
  rw [← hj] at hj2
  have j1 : j*b ≤ x - T := by rw [hj]; exact Nat.div_mul_le_self _ _
  have j2 : x - T < (j+1)*b := by rw [hj]; exact (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
  have jN : j < N := by omega
  have x2 : x < T + N*b := by have := Nat.mul_le_mul_right b (show j+1 ≤ N by omega); omega
  unfold den; rw [if_pos ⟨hT, x2⟩, ← hj]
  refine div_le_div_of_nonneg_right ?_ b0.le
  have dD : d/b + j ≤ N + 3 := by
    have e1 : (d/b)*b ≤ d := Nat.div_mul_le_self _ _
    have e2 : (d/b + j)*b ≤ (N+3)*b := by rw [add_mul, add_mul]; omega
    exact Nat.le_of_mul_le_mul_right e2 hb
  have dD' : N ≤ d/b + j + 1 := by
    have e1 : d < (d/b+1)*b := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
    have e2 : N*b < (d/b + 1 + (j+1))*b := by rw [add_mul (d/b+1)]; omega
    have := Nat.lt_of_mul_lt_mul_right e2; omega
  have key : ∀ D, ⌈X₁⌉₊ ≤ D → D + j ≤ N + 4 → N ≤ D + j + 1 → pl N m θ X₀ X₁ κ β D ≤ lb N m θ (baseW N X₀ X₁) κ (tb N β j) + plE N m X₀ X₁ B ω := fun D g0 g1 g2 => by
    unfold pl
    by_cases hD : D < N
    · have g3 := (abs_le.1 (lb_tb (by omega) h0 h1 hs κ β jN (show N-1-D < N by omega) (by omega) (by omega))).1
      rw [if_pos hD, if_neg (by omega), if_neg (by omega)]; unfold plE; linarith
    · rw [if_neg hD]; exact add_nonneg (lb_nn hw (by omega) h0 h1 hs h3 (tb_lt β jN)) e0
  have := itp_leC hb (d := d) (key (d/b) hY (by omega) (by omega)) (key (d/b+1) (by omega) (by omega) (by omega))
  linarith

/-- The profile of a label against that of the length. -/
theorem bw_near (hN : 1 ≤ N) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw N X₀ X₁) (hl : Real.log 12 / Real.log (X₁/X₀) / tw N X₀ X₁ ≤ 2*ω) {D : ℕ} (hD : D < N) :
    baseW N X₀ X₁ (2*D) ≤ baseW N X₀ X₁ (N-1-D) + 2*ω ∧ (⌈X₁⌉₊ ≤ D → baseW N X₀ X₁ (N-1-D) ≤ baseW N X₀ X₁ (2*D) + 2*ω) := by
  have X0 : 0 < X₀ := by linarith
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg ((one_le_div (by linarith)).2 x1.le))
  have e1 : dep N (N-1-D) + 1 = N - D := by unfold dep; omega
  have e2 : ((dep N (N-1-D) : ℝ)+1) = ((N-D : ℕ) : ℝ) := by rw [← e1]; push_cast; ring
  have n0 : (0:ℝ) < ((N-D : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N-D)
  have compareProf {a c : ℝ} (h : c ≤ a + Real.log 12 / Real.log (X₁/X₀)) : (1-a)/tw N X₀ X₁ ≤ (1-c)/tw N X₀ X₁ + 2*ω := by
    refine le_trans ?_ (add_le_add le_rfl hl)
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hW.le
  rw [baseW_uw, baseW_uw, uw_eq (k := 2*D) (by omega), uw_eq (k := N-1-D) (by omega), e2]
  constructor
  · refine compareProf (prof_cmp X0 x1 (by norm_num) n0 (by positivity) ?_)
    exact_mod_cast (by unfold dep; omega : dep N (2*D) + 1 ≤ 12*(N-D))
  · intro hY
    refine compareProf ?_
    by_cases h : 2*D ≤ 2*N-2-2*D
    · have g1 : X₁ ≤ (dep N (2*D) : ℝ) + 1 := by
        have : ((⌈X₁⌉₊ : ℕ):ℝ) ≤ (dep N (2*D) : ℝ) := by exact_mod_cast (by unfold dep; omega : ⌈X₁⌉₊ ≤ dep N (2*D))
        linarith [Nat.le_ceil X₁]
      rw [prof_zero X0 x1 g1]; exact add_nonneg prof_nn la
    · refine prof_cmp X0 x1 (by norm_num) (by positivity) n0 ?_
      exact_mod_cast (by unfold dep; omega : N - D ≤ 12*(dep N (2*D) + 1))

include h0 h1 hs hw in
/-- **The node of a tilted link in terms of the profile.** -/
theorem pl_near (hN : 1 ≤ N) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw N X₀ X₁) (hl : Real.log 12 / Real.log (X₁/X₀) / tw N X₀ X₁ ≤ 2*ω) (β : Bool) {D : ℕ} (hD : D < N) :
    |pl N m θ X₀ X₁ (if β then 4 else 5) β D - baseW N X₀ X₁ (N-1-D)*(2 + θ*(2*D/N - 1))| ≤ (baseW N X₀ X₁ (N-1-D) + 2*ω)*(18*θ^2 + 39*(θ*(2*m+1)/N) + 6/(2*m+1)) + 16*ω := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have DN : (D:ℝ) ≤ N := by exact_mod_cast hD.le
  have m0 : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have o0 := hs.om0 h0
  obtain ⟨v1, v2⟩ := bw_near hN x0 x1 hW hl hD
  have V0 := hw.nn (N-1-D); have W0 := hw.nn (2*D)
  have hk : (if β then 4 else 5) = 4 ∨ (if β then 4 else 5) = 5 := by cases β <;> simp
  have tN : 0 ≤ θ/N := by positivity
  have tm : θ/N ≤ θ*(2*m+1)/N := div_le_div_of_nonneg_right (le_mul_of_one_le_right h0 (by linarith)) N0.le
  -- the block law
  have a : |lb N m θ (baseW N X₀ X₁) (if β then 4 else 5) (tb N β (N-1-D)) - baseW N X₀ X₁ (2*D)*(2 + θ*(2*D/N - 1))| ≤ baseW N X₀ X₁ (2*D)*(18*θ^2 + 39*(θ*(2*m+1)/N) + 6/(2*m+1)) + 11*ω := by
    have g := lb_even hw (by omega) h0 h1 hs hk (tb_lt β (show N-1-D < N by omega))
    have k1 := mul_le_mul_of_nonneg_left tm W0
    have k2 := mul_nonneg W0 tN
    cases β
    · rw [show tb N false (N-1-D) = N-1-D from rfl, show baseW N X₀ X₁ (2*(N-1-D)) = baseW N X₀ X₁ (2*D) by rw [← hw.sym (2*D) (by omega)]; congr 1; omega,
        show sgn (if false = true then 4 else 5) 0 = -1 from if_neg (by decide), show ((N-1-D : ℕ):ℝ) = N - 1 - D by rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring] at g
      rw [show 2 - -1*(θ*(1 - 2*((N:ℝ)-1-D)/N)) = 2 + θ*(2*D/N - 1) + 2*(θ/N) by field_simp; ring] at g
      rw [show tb N false (N-1-D) = N-1-D from rfl]
      rw [abs_le] at g ⊢; constructor <;> linarith [g.1, g.2]
    · rw [show tb N true (N-1-D) = D by unfold tb; rw [if_pos rfl]; omega, show sgn (if true = true then 4 else 5) 0 = 1 from if_pos (.inr (by decide))] at g
      rw [show tb N true (N-1-D) = D by unfold tb; rw [if_pos rfl]; omega]
      rw [show 2 - 1*(θ*(1 - 2*(D:ℝ)/N)) = 2 + θ*(2*D/N - 1) by ring] at g
      rw [abs_le] at g ⊢; constructor <;> linarith [g.1, g.2]
  -- the profiles
  obtain ⟨t, ht⟩ : ∃ t, t = 2 + θ*(2*D/N - 1) := ⟨_, rfl⟩
  have q0 : 0 ≤ 2*(D:ℝ)/N := by positivity
  have q1 : 2*(D:ℝ)/N ≤ 2 := (div_le_iff₀ N0).2 (by linarith)
  have t0 : 0 ≤ t := by rw [ht]; nlinarith
  have t1 : t ≤ 5/2 := by rw [ht]; nlinarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 18*θ^2 + 39*(θ*(2*m+1)/N) + 6/(2*m+1) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  rw [← ht, ← hE] at a ⊢
  have w1 := mul_le_mul_of_nonneg_right v1 E0
  have w2 := mul_le_mul_of_nonneg_right v1 t0
  have w3 := mul_le_mul_of_nonneg_left t1 o0
  have up : lb N m θ (baseW N X₀ X₁) (if β then 4 else 5) (tb N β (N-1-D)) - baseW N X₀ X₁ (N-1-D)*t ≤ (baseW N X₀ X₁ (N-1-D) + 2*ω)*E + 16*ω := by linarith [(abs_le.1 a).2]
  have r0 : 0 ≤ (baseW N X₀ X₁ (N-1-D) + 2*ω)*E + 16*ω := by positivity
  unfold pl
  rw [if_pos hD, if_neg (by rcases hk with h | h <;> rw [h] <;> decide), ← ht]
  by_cases hY : D < ⌈X₁⌉₊
  · rw [if_pos hY, abs_le]
    refine ⟨?_, sub_le_iff_le_add.2 (max_le (by linarith) (by linarith))⟩
    linarith [le_max_right (lb N m θ (baseW N X₀ X₁) (if β then 4 else 5)
      (tb N β (N-1-D))) (baseW N X₀ X₁ (N-1-D)*t)]
  · have w4 := mul_le_mul_of_nonneg_right (v2 (not_lt.1 hY)) t0
    rw [if_neg hY, abs_le]
    exact ⟨by linarith [(abs_le.1 a).1], up⟩

include h0 h1 hs hw in
/-- Total of the node of a link. -/
theorem pl_total (hN : 1 ≤ N) (x0 : 12 ≤ X₀) (hW : 0 < tw N X₀ X₁) (x1 : X₀ < X₁) {κ : ℕ} (hκ : κ ≠ 3) (β : Bool) : ∑ D ∈ Ico 1 N, pl N m θ X₀ X₁ κ β D + pl N m θ X₀ X₁ κ β 0/2 ≤ 1 + 3*X₁/tw N X₀ X₁ := by
  have r0 : 0 ≤ 3*X₁/tw N X₀ X₁ := div_nonneg (by linarith) hW.le
  by_cases hz : κ = 0
  · subst hz
    refine le_trans (le_of_eq ?_) ((lq_total hw hN h0 h1 hs (κ := 0) (by decide)).trans (le_add_of_nonneg_right r0))
    have e (D : ℕ) (hD : D < N) : pl N m θ X₀ X₁ 0 β D = lq N m θ (baseW N X₀ X₁) 0 D := by unfold pl; rw [if_pos hD, if_pos rfl]; exact (show lq N m θ _ 0 D = 2*_ from if_pos rfl).symm
    rw [e 0 hN, sum_congr rfl fun D hD => e D (mem_Ico.1 hD).2]
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  have p0 := fun D => pl_nn h0 h1 hs hw hκ β D
  have l0 : ∀ j, j < N → 0 ≤ lb N m θ (baseW N X₀ X₁) κ (tb N β j) := fun j hj => lb_nn hw hN h0 h1 hs hκ (tb_lt β hj)
  have h2 : ∑ D ∈ Ico 1 N, pl N m θ X₀ X₁ κ β D + pl N m θ X₀ X₁ κ β 0/2 ≤ ∑ D ∈ range N, pl N m θ X₀ X₁ κ β D := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hN]; linarith [p0 0]
  have h3 : ∀ D ∈ range N, pl N m θ X₀ X₁ κ β D ≤ lb N m θ (baseW N X₀ X₁) κ (tb N β (N-1-D)) + if D < ⌈X₁⌉₊ then 5/2/tw N X₀ X₁ else 0 := fun D hD => by
    have hD := mem_range.1 hD
    have a0 := l0 (N-1-D) (by omega)
    unfold pl; rw [if_pos hD, if_neg hz]
    split_ifs
    · refine max_le (le_add_of_nonneg_right (by positivity)) (le_trans ?_ (le_add_of_nonneg_left a0))
      have q0 : 0 ≤ 2*(D:ℝ)/N := by positivity
      have hDN : (D : ℝ) ≤ N := by exact_mod_cast hD.le
      have q1 : 2*(D:ℝ)/N ≤ 2 := (div_le_iff₀ N0).2 (by linarith)
      have q2 : baseW N X₀ X₁ (N-1-D) ≤ 1/tw N X₀ X₁ := by
        rw [baseW_uw]
        exact div_le_div_of_nonneg_right
          (by linarith [uw_nn (N := N) (X₀ := X₀) (X₁ := X₁) (N-1-D)]) hW.le
      calc
        _ ≤ baseW N X₀ X₁ (N-1-D)*(5/2) := mul_le_mul_of_nonneg_left (by nlinarith) (hw.nn _)
        _ ≤ 1/tw N X₀ X₁*(5/2) := mul_le_mul_of_nonneg_right q2 (by norm_num)
        _ = _ := by ring
    · rw [add_zero]
  refine h2.trans ((sum_le_sum h3).trans ?_)
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (lb_total hw hN h0 h1 hs hκ)
    rw [sum_range_reflect (fun j => lb N m θ (baseW N X₀ X₁) κ (tb N β j)) N]
    cases β
    · rfl
    · refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_range_reflect (fun j => lb N m θ (baseW N X₀ X₁) κ j) N)
      rfl
  · rw [← sum_filter, sum_const, nsmul_eq_mul]
    have c1 : (((range N).filter fun D => D < ⌈X₁⌉₊).card : ℝ) ≤ X₁ + 1 := by
      refine (Nat.cast_le.2 ((card_le_card fun D hD => mem_range.2 (mem_filter.1 hD).2).trans_eq (card_range ⌈X₁⌉₊))).trans (Nat.ceil_lt_add_one (by linarith)).le
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hW.le

theorem pl_far {κ : ℕ} {β : Bool} {D : ℕ} (h : N ≤ D) : pl N m θ X₀ X₁ κ β D = 0 := if_neg (not_lt.2 h)

include h0 hs in
theorem plE_nn (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw N X₀ X₁) : 0 ≤ plE N m X₀ X₁ B ω := by
  have B0 : 0 ≤ B := (hs.nn 0).trans (hs.le 0)
  have o0 := hs.om0 h0
  have la : 0 ≤ Real.log 12 / Real.log (X₁/X₀) := div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg ((one_le_div (by linarith)).2 x1.le))
  have := hW.le
  unfold plE; positivity
end one

theorem itp_fsum {α : Type} [Fintype α] {b d : ℕ} (f : α → ℕ → ℝ) : itp b (fun D => (∑ a, f a D) / b) d = ∑ a, itp b (f a) d / b := by
  unfold itp; rw [← sum_div, ← sum_div, sum_add_distrib, ← sum_mul, ← sum_mul]; ring

/-- The profile of the row edges and the hub links together. Each tilted hub
link supplies one unit of the same linear term as a kind-2 row edge. -/
theorem nodes_with_hub_links {N m : ℕ} {θ B ω X₀ X₁ : ℝ}
    {E A : Type} [Fintype E] [Fintype A]
    (hw : BaseW N (baseW N X₀ X₁)) (hN : 0 < N) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (hs : Slow N m θ (baseW N X₀ X₁) B ω) (x0 : 12 ≤ X₀) (x1 : X₀ < X₁)
    (hW : 0 < tw N X₀ X₁) (hl : Real.log 12 / Real.log (X₁/X₀) / tw N X₀ X₁ ≤ 2*ω)
    (k : E → ℕ) (hk : ∀ e, k e ≠ 3 ∧ k e ≤ 5) (tilted β : A → Bool) {g r : ℕ}
    (hBalance : (univ.filter fun e => k e = 2).card + (univ.filter fun a => tilted a).card =
      (univ.filter fun e => k e = 1).card + g)
    (hCount : (univ.filter fun e => k e ≠ 0).card + (univ.filter fun a => tilted a).card ≤ r)
    {D : ℕ} (hD : D < N) :
    |(∑ e, lq N m θ (baseW N X₀ X₁) (k e) D) +
      (∑ a, pl N m θ X₀ X₁ (if tilted a then if β a then 4 else 5 else 0) (β a) D) -
      baseW N X₀ X₁ (N-1-D) * (2*((Fintype.card E : ℝ) + Fintype.card A) + g*(θ*(2*D/N-1)))| ≤
      r * ((baseW N X₀ X₁ (N-1-D) + 2*ω) *
        (42*θ^2 + 39*(θ*(2*m+1)/N) + 240/(2*m+1)) + 96*ω) := by
  let w := baseW N X₀ X₁ (N-1-D)
  let slope : ℝ := θ*(2*D/N-1)
  let error : ℝ := (w + 2*ω)*(42*θ^2 + 39*(θ*(2*m+1)/N) + 240/(2*m+1)) + 96*ω
  let link (a : A) := pl N m θ X₀ X₁ (if tilted a then if β a then 4 else 5 else 0) (β a) D
  let flag (a : A) : ℝ := if tilted a then 1 else 0
  let n₁ := (univ.filter fun e => k e = 1).card
  let n₂ := (univ.filter fun e => k e = 2).card
  let nE := (univ.filter fun e => k e ≠ 0).card
  let nH := (univ.filter fun a => tilted a).card
  have w0 : 0 ≤ w := hw.nn _
  have ω0 := hs.om0 h0
  have hScale : 0 ≤ θ*(2*m+1)/N := by positivity
  have hErr : 0 ≤ error := by dsimp only [error]; positivity
  have eBound : (w + ω)*(42*θ^2 + 34*θ*(2*m+1)/N + 240/(2*m+1)) + 96*ω ≤ error := by
    rw [show 34*θ*(2*m+1)/N = 34*(θ*(2*m+1)/N) by ring]
    dsimp only [error]
    gcongr <;> linarith
  have hBound : (w + 2*ω)*(18*θ^2 + 39*(θ*(2*m+1)/N) + 6/(2*m+1)) + 16*ω ≤ error := by
    dsimp only [error]
    have hFrac : 0 ≤ (1 : ℝ)/(2*m+1) := by positivity
    gcongr <;> linarith [sq_nonneg θ]
  have hEdge : |∑ e, lq N m θ (baseW N X₀ X₁) (k e) D -
      w * (2*Fintype.card E + ((n₂ : ℝ) - n₁)*slope)| ≤ nE*error :=
    (nodes_gen hw hN h0 h1 hs k (fun e => (hk e).1) (fun e => (hk e).2) hD).trans
      (mul_le_mul_of_nonneg_left eBound (Nat.cast_nonneg _))
  have hPoint (a : A) : |link a - w * (2 + flag a*slope)| ≤ if tilted a then error else 0 := by
    by_cases h : tilted a
    · simpa only [link, flag, slope, mul_assoc, one_mul, if_pos h] using
        (pl_near h0 h1 hs hw hN x0 x1 hW hl (β a) hD).trans hBound
    · simp [link, flag, pl, w, h, hD, mul_comm]
  have hFlag : ∑ a, flag a = nH := by
    dsimp only [flag, nH]
    rw [sum_boole]
  have hLink : |∑ a, link a - w * (2*Fintype.card A + nH*slope)| ≤ nH*error := by
    have hSum : (∑ a, link a) - w * (2*Fintype.card A + nH*slope) =
        ∑ a, (link a - w * (2 + flag a*slope)) := by
      rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← sum_mul, hFlag,
        sum_const, card_univ, nsmul_eq_mul]
      ring
    rw [hSum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a _ => hPoint a).trans_eq ?_)
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hBalR : (n₂ : ℝ) + nH = n₁ + (g : ℝ) := by exact_mod_cast hBalance
  have hSlope : ((n₂ : ℝ) - n₁) + nH = g := by linarith
  have hSplit : (∑ e, lq N m θ (baseW N X₀ X₁) (k e) D) + (∑ a, link a) -
      w * (2*((Fintype.card E : ℝ) + Fintype.card A) + g*slope) =
      ((∑ e, lq N m θ (baseW N X₀ X₁) (k e) D) -
        w * (2*Fintype.card E + ((n₂ : ℝ) - n₁)*slope)) +
      ((∑ a, link a) - w * (2*Fintype.card A + nH*slope)) := by
    rw [← hSlope]
    ring
  change |_| ≤ r*error
  rw [hSplit]
  have hCountR : (nE : ℝ) + nH ≤ (r : ℝ) := by exact_mod_cast hCount
  refine (abs_add_le _ _).trans ((add_le_add hEdge hLink).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hCountR hErr

/-- Relative error shared by the row edges and the tilted hub links. -/
def hubTiltError (u m : ℕ) (θ : ℝ) : ℝ :=
  42*θ^2 + 39*(θ*(2*m+1)/(20*u : ℕ)) + 240/(2*m+1)

section bulk
variable {R J₀ E₀ St A : Type} [Fintype R] [Fintype J₀] [DecidableEq J₀]
  [Fintype E₀] [DecidableEq E₀] [Fintype St] [DecidableEq St] [Fintype A]

/-- Nodes of the rows and of hub links of the kinds `k` and types `β`. -/
def Bulk.hnd (Z : Bulk R J₀ E₀ St) (u b m : ℕ) (θ X₀ X₁ : ℝ) (k : A → ℕ) (β : A → Bool) (D : ℕ) : ℝ :=
  Z.mnod m θ (baseW (20*u) X₀ X₁) u b D + (∑ a, pl (20*u) m θ X₀ X₁ (k a) (β a) D) / b

omit [Fintype St] [DecidableEq St] in
set_option maxHeartbeats 550000 in
omit [DecidableEq E₀] in
/-- **Rows and hub links together.** The extra edges of `Z.ph` count the links, the nodes use their tilted laws. -/
theorem Bulk.hnd_nod {Z : Bulk R J₀ E₀ St} (ok : Z.Ok) {k : A → ℕ} {β : A → Bool} (hk : ∀ a, k a = 0 ∨ k a = if β a then 4 else 5) {i₀ i₁ : J₀} {e₀ : E₀} {u b m g rt : ℕ}
    {θ B ω X₀ X₁ : ℝ} (hu : 0 < u) (hb : 0 < b) (h0 : 0 ≤ θ) (h1 : θ ≤ 1/2)
    (hw : BaseW (20*u) (baseW (20*u) X₀ X₁)) (hs : Slow (20*u) m θ (baseW (20*u) X₀ X₁) B ω)
    (x0 : 12 ≤ X₀) (x1 : X₀ < X₁) (hW : 0 < tw (20*u) X₀ X₁)
    (hl : Real.log 12 / Real.log (X₁/X₀) / tw (20*u) X₀ X₁ ≤ 2*ω)
    (hCap : 3*Fintype.card A ≤ (b : ℝ)*tw (20*u) X₀ X₁)
    (hBalance : (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 = 2).card + (univ.filter fun a => k a ≠ 0).card =
      (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 = 1).card + g)
    (hCount : (univ.filter fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1 ≠ 0).card + (univ.filter fun a => k a ≠ 0).card ≤ rt*g) :
    (Z.ph A i₀ i₁ e₀).Nod (Z.hnd u b m θ X₀ X₁ k β) u b g θ ω X₀ X₁
      (rt*hubTiltError u m θ) (rt*(2*hubTiltError u m θ+96)) := by
  obtain ⟨tilted, rfl⟩ : ∃ tilted : A → Bool, k = fun a => if tilted a then if β a then 4 else 5 else 0 :=
    ⟨fun a => decide (k a ≠ 0), funext fun a => by rcases hk a with h | h <;> cases hβ : β a <;> simp [h, hβ]⟩
  have hT : (univ.filter fun a => (fun a => if tilted a then if β a then 4 else 5 else 0) a ≠ 0) = univ.filter fun a => tilted a = true :=
    filter_congr fun a _ => by dsimp only; cases tilted a <;> cases β a <;> decide
  rw [hT] at hBalance hCount
  have hN : 0 < 20*u := by omega
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  let k (a : A) := if tilted a then if β a then 4 else 5 else 0
  let node (a : A) := pl (20*u) m θ X₀ X₁ (k a) (β a)
  let link (D : ℕ) := (∑ a, node a D) / (b : ℝ)
  have hKind (a : A) : k a ≠ 3 := by unfold k; split_ifs <;> decide
  have hNN (D : ℕ) : 0 ≤ link D :=
    div_nonneg (sum_nonneg fun a _ => pl_nn h0 h1 hs hw (hKind a) (β a) D) b0.le
  have hFar {D : ℕ} (hD : 20*u ≤ D) : link D = 0 := by
    simp [link, node, pl, not_lt.2 hD]
  refine ⟨?_, fun D => add_nonneg (mnod_nn hu hw ok h0 h1 hs D) (hNN D), ?_, ?_⟩
  · intro D hD
    have h := nodes_with_hub_links hw hN h0 h1 hs x0 x1 hW hl
      (fun e : Z.Ed => Z.κ e.1.1.1 e.1.2.1.1) (fun _ => ok.k2 _ _)
      tilted β hBalance hCount hD
    have hDiv := div_le_div_of_nonneg_right h b0.le
    rw [← abs_of_pos b0, ← abs_div, abs_of_pos b0] at hDiv
    refine le_of_eq_of_le (congrArg abs ?_) (hDiv.trans_eq ?_)
    · unfold Bulk.hnd Bulk.mnod
      rw [if_pos hD, ph_Ed, Nat.cast_add, baseW_uw, sub_div, add_div]
      simp only [div_mul_eq_div_div]
      ring
    · unfold hubTiltError
      rw [baseW_uw]
      push_cast
      simp only [div_mul_eq_div_div]
      ring
  · intro D hD
    change Z.mnod m θ (baseW (20*u) X₀ X₁) u b D + link D = 0
    unfold Bulk.mnod
    rw [if_neg (not_lt.2 hD), hFar hD, add_zero]
  · have hLink : ∑ d ∈ Ico 1 (20*(u*b)), itp b link d ≤ (Fintype.card A : ℝ) + b*X₁ := by
      rw [← mul_assoc]
      refine (itp_sum hb hN hNN).trans ?_
      rw [hFar le_rfl, zero_div, add_zero]
      have hEq : (b : ℝ) * ((∑ D ∈ Ico 1 (20*u), link D) + link 0 / 2) =
          ∑ a, ((∑ D ∈ Ico 1 (20*u), node a D) + node a 0 / 2) := by
        dsimp only [link]
        rw [← sum_div, sum_comm, sum_add_distrib, ← sum_div]
        field_simp [b0.ne']; ring
      rw [hEq]
      have hBound := sum_le_sum (s := (univ : Finset A))
        fun a _ => pl_total h0 h1 hs hw hN x0 hW x1 (hKind a) (β a)
      have hMax : (Fintype.card A : ℝ) * (3*X₁/tw (20*u) X₀ X₁) ≤ b*X₁ := by
        rw [← mul_div_assoc, div_le_iff₀ hW]
        calc
          _ = (3*Fintype.card A)*X₁ := by ring
          _ ≤ (b*tw (20*u) X₀ X₁)*X₁ := mul_le_mul_of_nonneg_right hCap (by linarith)
          _ = _ := by ring
      rw [sum_const, card_univ, nsmul_eq_mul] at hBound
      linarith only [hBound, hMax]
    have hRows := mnod_sum hu hb hw ok h0 h1 hs (mnod_nn hu hw ok h0 h1 hs)
    rw [show Z.hnd u b m θ X₀ X₁ (fun a => if tilted a then if β a then 4 else 5 else 0) β =
        (fun D => Z.mnod m θ (baseW (20*u) X₀ X₁) u b D + link D) from rfl,
      sum_congr rfl (fun d _ => itp_add _ _ d), sum_add_distrib, ph_Ed, Nat.cast_add]
    linarith only [hRows, hLink]

end bulk
end LargeTrees.LongChains
