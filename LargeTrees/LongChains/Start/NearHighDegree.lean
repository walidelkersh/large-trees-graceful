import LargeTrees.Fork.TipCongruence
import LargeTrees.LongChains.Start.AlongSequence
import LargeTrees.LongChains.Start.CommonForm

/-!
# Classes 3/4: the start near a vertex of diverging degree, along a sequence (Younso, `general_asymptotic.tex` §1, "Choosing the start")

`high_road`: if degrees near long chains are not bounded by `d`, a road of bounded skeleton length starts with a long chain and ends at a vertex of
degree more than `d`. `last_long`: some chain of the road is long compared with everything after it. `start_high`: hence the shifted start.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree Filter
open scoped Classical

section Tree
variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}

theorem run_down (R : Prune.Rooted G x) {a b u : Fin n} (h : Run G a b u) : G.Adj a b → R.p b = a → Prune.rank G x a < Prune.rank G x u := by
  have key : ∀ {a b : Fin n}, G.Adj a b → R.p b = a → Prune.rank G x a < Prune.rank G x b := fun {a b} hab hp => by
    have := R.decrease b fun h => hab.ne (by rw [← hp, h, R.top]); rwa [hp] at this
  induction h with
  | here _ => exact key
  | next _ hbc hca _ ih => exact fun hab hp => (key hab hp).trans (ih hbc ((R.all hbc).resolve_left fun h => hca (h.symm.trans hp)))

/-- Two skeleton neighbours: one is the next skeleton vertex of the other. -/
theorem nbs_sg (R : Prune.Rooted G x) (hx : x ∈ skel G) {v y : Fin n} (hv : v ∈ skel G) (h : y ∈ nbs G v) : sg R v = y ∨ y ≠ x ∧ sg R y = v := by
  have up : ∀ {v w y : Fin n}, G.Adj v w → Run G v w y → R.p v = w → v ≠ x ∧ sg R v = y := fun {v w y} h1 h2 h3 => by
    have hvx : v ≠ x := fun h => h1.ne (by rw [← h3, h, R.top])
    have h4 := run_iter R hx hvx (upLen R (skel G) v - 1) 0 (by have := (upLen_spec R hx v).1; omega)
    have h5 : Run G v (R.p v) (sg R v) := h4
    rw [h3] at h5
    exact ⟨hvx, h5.det h1 h2⟩
  obtain ⟨w, h1, h2⟩ := mem_nbs.1 h
  rcases R.all h1 with h3 | h3
  · exact .inl (up h1 h2 h3).2
  · obtain ⟨w', h4, h5⟩ := h2.rev h1 v (.here (mem_skel.1 hv))
    rcases R.all h4 with h6 | h6
    · exact .inr (up h4 h5 h6)
    · exact absurd (run_down R h2 h1 h3) (Nat.lt_asymm (run_down R h5 h4 h6))

/-- Balls and steps towards the root. -/
theorem ball_sg (R : Prune.Rooted G x) (hx : x ∈ skel G) : ∀ (r : ℕ) {v : Fin n}, v ∈ skel G → x ∈ ball G r {v} → (sg R)^[r] v = x
  | 0, v, _, h => (mem_singleton.1 (show x ∈ ({v} : Finset _) from h)).symm
  | r + 1, v, hv, h => by
    rw [ball_succ'] at h
    obtain ⟨y, h1, h2⟩ := mem_ball_iff.1 h
    rcases mem_union.1 h1 with h3 | h3
    · rw [mem_singleton.1 h3] at h2
      rw [Function.iterate_succ_apply', ball_sg R hx r hv h2, sg_top]
    · obtain ⟨v', h4, h5⟩ := mem_biUnion.1 h3
      rw [mem_singleton.1 h4] at h5
      have hy : y ∈ skel G := by obtain ⟨_, _, h6⟩ := mem_nbs.1 h5; exact mem_skel.2 h6.stop
      have h7 := ball_sg R hx r hy h2
      rcases nbs_sg R hx hv h5 with h8 | ⟨h8, h9⟩
      · rw [Function.iterate_succ_apply, h8, h7]
      · have r0 : r ≠ 0 := fun h0 => h8 (by rw [h0] at h7; exact h7)
        obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r-1, by omega⟩
        rw [Function.iterate_succ_apply, h9] at h7
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h7, sg_top, sg_top]

theorem up_sum (R : Prune.Rooted G x) (w : Fin n) (i : ℕ) : R.p^[∑ j ∈ range i, upLen R (skel G) ((sg R)^[j] w)] w = (sg R)^[i] w := by
  induction i with
  | zero => rfl
  | succ i ih => rw [sum_range_succ, add_comm, Function.iterate_add_apply, ih, Function.iterate_succ_apply']; rfl

theorem high_road (hG : G.IsTree) {t₀ d : ℕ} (hd : 2 ≤ d) (h : ¬ NearDeg G t₀ d) : ∃ P s t, t ≤ t₀ ∧ Road G P s t n ∧ n - 1 ≤ s 1*m G ∧ d < G.degree (P (s (t+1))) := by
  rw [NearDeg] at h; push_neg at h
  obtain ⟨z, R₀, hz, v, hv, hvz, hlen, x, hx, hdx⟩ := h
  have hxs : x ∈ skel G := mem_skel.2 (by omega)
  obtain ⟨R⟩ := Prune.rooted hG x
  have h1 := ball_sg R hxs t₀ hv hx
  obtain ⟨v', g1, g2, g3⟩ := reroot R₀ hz R hxs hv hvz
  have h2 : (sg R)^[t₀+1] v' = x := by
    rcases g3 with ⟨rfl, _⟩ | ⟨_, g4⟩
    · rw [Function.iterate_succ_apply', h1, sg_top]
    · rw [Function.iterate_succ_apply, g4, h1]
  have hex : ∃ i, (sg R)^[i] v' = x := ⟨_, h2⟩
  have h0 : Nat.find hex ≠ 0 := fun h0 => g1 (by have := Nat.find_spec hex; rwa [h0] at this)
  obtain ⟨t, ht⟩ : ∃ t, Nat.find hex = t + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hsp : (sg R)^[t+1] v' = x := ht ▸ Nat.find_spec hex
  have hvs : v' ∈ skel G := by
    rcases g3 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hv
    · exact sg_mem R₀ hz v
  have hdeg : ∀ u, G.degree u ≤ n := fun u => by have := G.degree_lt_card_verts u; rw [Fintype.card_fin] at this; omega
  refine ⟨_, _, t, by have := Nat.find_min' hex h2; omega, road_of R hxs (w := v') (t := t) (d := n) fun i hi => ⟨fun h3 => by have := Nat.find_min' hex h3; omega, ?_, hdeg _, fun u _ => hdeg u, fun _ v _ _ => hdeg v⟩, ?_, ?_⟩
  · cases i with
    | zero => exact hvs
    | succ i => rw [Function.iterate_succ_apply']; exact sg_mem R hxs _
  · beta_reduce
    rw [sum_range_one]; show _ ≤ upLen R (skel G) v'*m G
    rw [g2]; exact hlen
  · beta_reduce
    rw [up_sum, hsp]; exact hdx

/-- Light neighbours of a vertex of large degree. -/
theorem pick_arms (hG : G.IsTree) (x p : Fin n) {u : ℕ} {δ : ℝ} (hδ : 0 < δ) (hm : 2 ≤ δ*m G) (hd : u + 2/δ + 1 ≤ G.degree x) : ∃ Z : Finset (Fin n), Z.card = u ∧ ∀ z ∈ Z, G.Adj x z ∧ z ≠ p ∧ (G.degree z : ℝ) ≤ δ*m G := by
  obtain ⟨F, hF⟩ : ∃ F, F = ((G.neighborFinset x).erase p).filter fun z => (G.degree z : ℝ) ≤ δ*m G := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (skel G).filter fun z => δ*m G < G.degree z := ⟨_, rfl⟩
  have h1 : (B.card : ℝ) ≤ 2/δ := by
    have hm0 : 0 < (m G : ℝ) := (mul_pos_iff_of_pos_left hδ).1 (by linarith)
    have h2 : (B.card : ℝ)*(δ*m G) ≤ 2*m G := by
      calc (B.card : ℝ)*(δ*m G) = ∑ _z ∈ B, δ*m G := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ B, (G.degree z : ℝ) := sum_le_sum fun z hz => by rw [hB] at hz; exact (mem_filter.1 hz).2.le
        _ ≤ ∑ z ∈ skel G, (G.degree z : ℝ) := sum_le_sum_of_subset_of_nonneg (hB ▸ filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
        _ = 2*m G := by rw [← Nat.cast_sum, skel_degree_sum hG]; push_cast; ring
    rw [le_div_iff₀ hδ]
    exact le_of_mul_le_mul_right (by linarith) hm0
  have h2 : G.neighborFinset x ⊆ insert p (F ∪ B) := fun z hz => by
    rw [mem_insert, mem_union, hF, hB, mem_filter, mem_filter, mem_erase]
    by_cases hp : z = p
    · exact .inl hp
    · rcases le_or_lt (G.degree z : ℝ) (δ*m G) with h3 | h3
      · exact .inr (.inl ⟨⟨hp, hz⟩, h3⟩)
      · refine .inr (.inr ⟨mem_skel.2 fun h4 => ?_, h3⟩)
        rw [h4] at h3; push_cast at h3; linarith
  have h3 := (card_le_card h2).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
  rw [card_neighborFinset_eq_degree] at h3
  have h4 : (G.degree x : ℝ) ≤ F.card + B.card + 1 := by exact_mod_cast h3
  have h5 : u ≤ F.card := by
    have : (u : ℝ) ≤ F.card := by linarith
    exact_mod_cast this
  obtain ⟨Z, h6, h7⟩ := exists_subset_card_eq h5
  refine ⟨Z, h7, fun z hz => ?_⟩
  have h8 := h6 hz
  rw [hF, mem_filter, mem_erase, mem_neighborFinset] at h8
  exact ⟨h8.1.2, h8.1.1, h8.2⟩

end Tree

/-- Some chain is long compared with the rest of the road after it. -/
theorem last_long {C : ℝ} (hC : 0 ≤ C) (t₀ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (s : ℕ → ℝ) (t : ℕ) (y A : ℝ), t ≤ t₀ → 0 < y → (∀ i ≤ t, s i ≤ s (i+1)) → A ≤ s 1 - s 0 → c*y < A →
    ∃ i₀ ≤ t, 0 ≤ s (t+1) - s (i₀+1) ∧ s (t+1) - s (i₀+1) ≤ c*y ∧ C*((s (t+1) - s (i₀+1))/y + 1)^2*y ≤ s (i₀+1) - s i₀ := by
  obtain ⟨f, f0, f1⟩ : ∃ f : ℕ → ℝ, f 0 = 0 ∧ ∀ i, f (i+1) = f i + C*(f i + 1)^2 := ⟨fun i => Nat.rec 0 (fun _ c => c + C*(c+1)^2) i, rfl, fun _ => rfl⟩
  have fm : Monotone f := monotone_nat_of_le_succ fun i => by rw [f1]; have : 0 ≤ C*(f i + 1)^2 := by positivity
                                                              linarith
  have fp : ∀ i, 0 ≤ f i := fun i => f0 ▸ fm (Nat.zero_le i)
  refine ⟨f (t₀+1) + 1, by have := fp (t₀+1); linarith, fun s t y A ht hy hs h1 hcy => ?_⟩
  refine Classical.byContradiction fun hc => ?_
  have hfy : ∀ i ≤ t₀ + 1, f i*y ≤ (f (t₀+1) + 1)*y := fun i hi => mul_le_mul_of_nonneg_right (by have := fm hi; linarith) hy.le
  have key : ∀ i ≤ t + 1, 0 ≤ s (t+1) - s (t+1-i) ∧ s (t+1) - s (t+1-i) ≤ f i*y := fun i => by
    induction i with
    | zero => intro _; rw [f0]; simp
    | succ i ih =>
      intro hi
      obtain ⟨h2, h3⟩ := ih (by omega)
      have h4 := hs (t-i) (by omega)
      rw [show t - i + 1 = t + 1 - i by omega] at h4
      rw [show t + 1 - (i+1) = t - i by omega]
      refine ⟨by linarith, ?_⟩
      refine le_of_not_lt fun h5 => hc ⟨t - i, by omega, ?_⟩
      rw [show t - i + 1 = t + 1 - i by omega]
      refine ⟨h2, h3.trans (hfy i (by omega)), ?_⟩
      have h6 : (s (t+1) - s (t+1-i))/y ≤ f i := (div_le_iff₀ hy).2 h3
      have h7 : 0 ≤ (s (t+1) - s (t+1-i))/y := div_nonneg h2 hy.le
      have h8 : C*((s (t+1) - s (t+1-i))/y + 1)^2*y ≤ C*(f i + 1)^2*y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC) hy.le
      rw [f1] at h5; linarith
  have h2 := (key (t+1) le_rfl).2
  have h3 := (key t (by omega)).1
  rw [Nat.sub_self] at h2
  rw [show t + 1 - t = 1 by omega] at h3
  have h4 := hfy (t+1) (by omega)
  linarith

/-- Conditions on the shifts `e`, `b` asked by `Units`. -/
structure Shifts (W e b : ℤ) : Prop where
  hW : 20000 ≤ W
  h8 : (8:ℤ) ∣ W
  he : 18 ≤ e
  he' : 1000*e ≤ W
  he4 : e % 4 = 2
  hb : 0 ≤ b
  hb4 : (4:ℤ) ∣ b
  hb' : 5000*b ≤ W

/-- `Fork.tipcong` for both parities. -/
theorem tipcong2 (K : ℕ) (hK : 1 ≤ K) (E : ℤ) (D : ℕ) (hD : Odd D) : ∃ t e : ℕ, 18 ≤ e ∧ e < 18 + 16*K ∧ e % 4 = 2 ∧ K*(4*t) < 2*D ∧ (D:ℤ) ∣ E - 2*e + K + K^2 + 4*K*(4*t) := by
  obtain ⟨t, e, h1, h2, h3, h4, h5⟩ := LargeTrees.Fork.tipcong K hK ((E - K - 3*K^2)*((D+1)/2 : ℕ)) D hD
  have h6 : ((2*((D+1)/2) : ℕ):ℤ) = D + 1 := by have := Nat.odd_iff.1 hD; omega
  refine ⟨2*t, e, h1, h2, h3, by have : K*(4*(2*t)) = 2*(K*(4*t)) := by ring
                                 omega, ?_⟩
  have h7 := dvd_sub (h5.mul_left 2) (dvd_mul_left (D:ℤ) (E - K - 3*K^2))
  convert h7 using 1; push_cast at h6 ⊢; linear_combination -(E - K - 3*K^2)*h6

/-- The same congruence for the start with `x` on the low side. -/
theorem tipcong_low (K : ℕ) (hK : 1 ≤ K) (E : ℤ) (D : ℕ) (hD : Odd D) : ∃ t e : ℕ, 18 ≤ e ∧ e < 18 + 16*K ∧ e % 4 = 2 ∧ K*(4*t) < 2*D ∧ (D:ℤ) ∣ E - 2*e - K + K^2 - 4*K*(4*t) := by
  obtain ⟨t, e, h1, h2, h3, h4, h5⟩ := LargeTrees.Fork.tipcong K hK ((64 + 31*K - 5*K^2 - E)*((D+1)/2 : ℕ)) D hD
  have h6 : ((2*((D+1)/2) : ℕ):ℤ) = D + 1 := by have := Nat.odd_iff.1 hD; omega
  have h8 : K*(4*(2*t)) = 2*(K*(4*t)) := by ring
  refine ⟨2*t, 32 + 16*K - e, by omega, by omega, by omega, by omega, ?_⟩
  have h7 := dvd_sub (dvd_mul_left (D:ℤ) (64 + 31*K - 5*K^2 - E)) (h5.mul_left 2)
  convert h7 using 1; rw [Nat.cast_sub (by omega)]; push_cast at h6 ⊢; linear_combination (64 + 31*(K:ℤ) - 5*K^2 - E)*h6

/-- Number of arms and shifts for a given side of `x`. -/
theorem tip_pick (τ : Bool) (k : ℕ) (hk : 1 ≤ k) (E : ℤ) (D : ℕ) (hD : Odd D) : ∃ (K t e : ℕ) (κ : ℤ), ((τ = true ∧ κ = K ∧ E % 2 = K % 2) ∨ (τ = false ∧ κ = 1 - K ∧ ¬ E % 2 = K % 2)) ∧ K ≤ 2*k+2 ∧
    18 ≤ e ∧ e < 18 + 16*(2*k+1) ∧ e % 4 = 2 ∧ k*(4*t) < D ∧ (D:ℤ) ∣ E - 2*e + κ + κ^2 + 4*κ*(4*t) := by
  obtain ⟨K, hK, hK1, hK2⟩ : ∃ K : ℕ, E % 2 = K % 2 ∧ 2*k ≤ K ∧ K ≤ 2*k+1 := ⟨2*k + (E%2).toNat, by omega, by omega, by omega⟩
  have low : ∀ t, K*(4*t) < 2*D → k*(4*t) < D := fun t h => by
    have h4 : 2*(k*(4*t)) ≤ K*(4*t) := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hK1
    omega
  cases τ with
  | true =>
    obtain ⟨t, e, e1, e2, e3, e4, e5⟩ := tipcong2 K (by omega) E D hD
    exact ⟨K, t, e, K, .inl ⟨rfl, rfl, hK⟩, by omega, e1, by omega, e3, low t e4, e5⟩
  | false =>
    obtain ⟨t, e, e1, e2, e3, e4, e5⟩ := tipcong_low K (by omega) E D hD
    refine ⟨K+1, t, e, -K, .inr ⟨rfl, by push_cast; ring, by omega⟩, by omega, e1, by omega, e3, low t e4, ?_⟩
    convert e5 using 1; ring

set_option maxHeartbeats 1000000 in
/-- **Start near a vertex of diverging degree**, for both sides of this vertex. -/
theorem start_high {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) {t₀ : ℕ} (U X K₁ k₀ : ℕ) {P : ∀ j, ℕ → Fin (S.N j)} {s : ℕ → ℕ → ℕ} {t : ℕ → ℕ} (ht : ∀ j, t j ≤ t₀) (hR : ∀ j, Road (S.G j) (P j) (s j) (t j) (S.N j))
    (h1 : ∀ᶠ j in atTop, meanLength (S.G j) ≤ s j 1) (hx : Tendsto (fun j => (S.G j).degree (P j (s j (t j + 1)))) atTop atTop)
    (hl : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ((∑ i ∈ Icc 1 (t j), (S.G j).degree (P j (s j i)) : ℕ) : ℝ) ≤ η*m (S.G j)) (f : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ N₁ : ℕ, ∀ (τ : Bool) (η : ℝ), 0 < η → ∀ᶠ j in atTop, ∀ W Q E, Scaled (S.G j) f ε W Q E →
      ∃ e b : ℤ, Shifts W e b ∧ (e ≤ 18 + 16*(2*(20000+k₀)+1) ∧ k₀*b ≤ 2*W) ∧ StartX (S.G j) (P j (s j (t j + 1))) τ U X N₁ (K₁*(2*W+1)) Q ⌊η*m (S.G j)⌋₊ W e b := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20000 + k₀ := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 7*(6*Kc (t₀+2*k+2)) + 6*(X+2) + 6 := ⟨_, rfl⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = 3*(κ+12) + 2 := ⟨_, rfl⟩
  have hC'0 : 0 < C' := by rw [hC']; positivity
  obtain ⟨c, hc, hlast⟩ := last_long (C := 2*C' + 2 + K₁) (by positivity) t₀
  refine ⟨1/(2*c), by positivity, fun ε hε hεε => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈2*c⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = 2*((κ+6*B)*(B+1)+2) + t₀ + 2*k + 6 := ⟨_, rfl⟩
  refine ⟨N₁, fun τ η hη => ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = η/(2*((2*k+U+3 : ℕ):ℝ)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hm1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg.1
  have hx1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hx
  filter_upwards [h1, hl (η/2) (by positivity), hm1.eventually_ge_atTop (ε*((2*N₁ : ℕ)+1)), hm1.eventually_ge_atTop (2/δ), hx1.eventually_ge_atTop (((2*k+2+U : ℕ):ℝ) + 2/δ + 1),
    hg.2.eventually_ge_atTop (2*(2*((1000*(18+16*(2*k+1)) + 20000 : ℕ):ℝ) + 1)/ε)] with j a1 a2 a3 a4 a5 a6 W Q E hSc
  have a3 : ε*((2*N₁ : ℕ)+1) ≤ m (S.G j) := a3
  have a4 : 2/δ ≤ m (S.G j) := a4
  have a5 : ((2*k+2+U : ℕ):ℝ) + 2/δ + 1 ≤ (S.G j).degree (P j (s j (t j + 1))) := a5
  have a4' : 2 ≤ δ*m (S.G j) := by rw [div_le_iff₀ hδ0] at a4; linarith
  have hm0 : 0 < m (S.G j) := by
    have : (0:ℝ) < m (S.G j) := lt_of_lt_of_le (by positivity) a4
    exact_mod_cast this
  have hNQ := hSc.q_large hε hm0 a3
  obtain ⟨Al, hAl⟩ : ∃ Al, Al = meanLength (S.G j) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ε*Al := ⟨_, rfl⟩
  have hup := hSc.up; have hlo := hSc.lo
  rw [← hAl] at hup hlo a1 a6
  rw [div_le_iff₀ hε] at a6
  rw [← hy] at hup hlo
  have hWk : 1000*(18+16*(2*k+1)) + 20000 ≤ W := by
    have h4 : ((1000*(18+16*(2*k+1)) + 20000 : ℕ):ℝ) ≤ W := by rw [mul_comm Al ε, ← hy] at a6; linarith
    exact_mod_cast h4
  obtain ⟨D, hD⟩ : ∃ D, D = 2*W+1 := ⟨_, rfl⟩
  have hD' : (D:ℝ) = 2*W+1 := by rw [hD]; push_cast; ring
  have hDz : (D:ℤ) = 2*(W:ℤ)+1 := by rw [hD]; push_cast; ring
  rw [← hD'] at hup hlo
  have hDp : (0:ℝ) < D := by rw [hD']; positivity
  have hy0 : 0 < y := hDp.trans_le hup
  have hAl0 : 0 < Al := (mul_pos_iff_of_pos_left hε).1 (hy ▸ hy0)
  have hs0 := (hR j).s0
  have hmo := (hR j).mono
  -- the last long chain
  obtain ⟨i₀, i1, b0, b1, b2⟩ := hlast (fun i => (s j i : ℝ)) (t j) y Al (ht j) hy0 (fun i hi => by beta_reduce; exact_mod_cast (hmo i hi).le) (by beta_reduce; rw [hs0]; push_cast; linarith) (by
    have h4 : c*ε ≤ 1/2 := by
      calc c*ε ≤ c*(1/(2*c)) := mul_le_mul_of_nonneg_left hεε hc.le
        _ = 1/2 := by field_simp; ring
    have h5 := mul_le_mul_of_nonneg_right h4 hAl0.le
    rw [hy]; linarith)
  obtain ⟨T, hT'⟩ : ∃ T, T = s j (t j + 1) - s j (i₀+1) := ⟨_, rfl⟩
  have hsle : s j (i₀+1) ≤ s j (t j + 1) := by
    have : (s j (i₀+1) : ℝ) ≤ s j (t j + 1) := by linarith
    exact_mod_cast this
  have hTr : (s j (t j + 1) : ℝ) - s j (i₀+1) = T := by rw [hT', Nat.cast_sub hsle]
  rw [hTr] at b0 b1 b2
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T/y := ⟨_, rfl⟩
  rw [← hu] at b2
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huc : u ≤ c := by rw [hu]; exact (div_le_iff₀ hy0).2 b1
  obtain ⟨Bm, hBm⟩ : ∃ Bm, Bm = T/D + 2 := ⟨_, rfl⟩
  have hBu : (Bm:ℝ) ≤ 2*u + 2 := by
    have h4 : ((T/D : ℕ):ℝ) ≤ T/D := Nat.cast_div_le
    have h5 : (T:ℝ)/D ≤ 2*u := by
      rw [hu, div_le_iff₀ hDp]
      calc (T:ℝ) = T/y*y := by field_simp
        _ ≤ T/y*(2*D) := mul_le_mul_of_nonneg_left hlo (by positivity)
        _ = _ := by ring
    rw [hBm]; push_cast; linarith
  have hBB : Bm ≤ B := by
    have h4 : (Bm:ℝ) ≤ B := by rw [hB]; push_cast; have := Nat.le_ceil (2*c); linarith
    exact_mod_cast h4
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, N₀ = (κ+6*Bm)*(Bm+1) + 2 := ⟨_, rfl⟩
  have hN₀C : (N₀:ℝ) ≤ C'*(u+1)^2 := by
    have g1 : (κ:ℝ) + 6*Bm ≤ (κ+12)*(u+1) := by
      have : 0 ≤ (κ:ℝ)*u := by positivity
      linarith
    have g2 : (Bm:ℝ) + 1 ≤ 3*(u+1) := by linarith
    have g3 := mul_le_mul g1 g2 (by positivity) (by positivity)
    have g4 : (1:ℝ) ≤ (u+1)^2 := one_le_pow₀ (by linarith)
    rw [hN₀, hC']; push_cast
    calc ((κ:ℝ) + 6*Bm)*(Bm+1) + 2 ≤ (κ+12)*(u+1)*(3*(u+1)) + 2*(u+1)^2 := by linarith
      _ = _ := by ring
  have hlong : s j i₀ + ((2*N₀+2)*D + K₁*D) ≤ s j (i₀+1) := by
    have g4 : (1:ℝ) ≤ (u+1)^2 := one_le_pow₀ (by linarith)
    have g5 : ((2*N₀+2+K₁ : ℕ):ℝ) ≤ (2*C'+2+K₁)*(u+1)^2 := by
      have : ((2:ℝ)+K₁)*1 ≤ (2+K₁)*(u+1)^2 := mul_le_mul_of_nonneg_left g4 (by positivity)
      push_cast; linarith
    have g6 : ((2*N₀+2+K₁ : ℕ):ℝ)*D ≤ (2*C'+2+K₁)*(u+1)^2*y := mul_le_mul g5 hup hDp.le (by positivity)
    have g7 : ((s j i₀ + ((2*N₀+2)*D + K₁*D) : ℕ):ℝ) ≤ s j (i₀+1) := by push_cast at g6 ⊢; linarith
    exact_mod_cast g7
  obtain ⟨K, t', e, κ', hK, hK2, e1, e2, e3, e4, e5⟩ := tip_pick τ k (by omega) E D (Nat.odd_iff.2 (by omega))
  have hBD : T + K + 1 ≤ Bm*D := by
    have g1 := Nat.div_add_mod T D
    have g2 := Nat.mod_lt T (show 0 < D by omega)
    have g3 : (T/D+2)*D = D*(T/D) + 2*D := by ring
    rw [hBm, g3]; omega
  -- arms and spikes
  have a5' : ((K+U : ℕ):ℝ) + 2/δ + 1 ≤ (S.G j).degree (P j (s j (t j + 1))) := by
    have h4 : ((K+U : ℕ):ℝ) ≤ ((2*k+2+U : ℕ):ℝ) := by exact_mod_cast (by omega : K+U ≤ 2*k+2+U)
    linarith
  obtain ⟨V, v1, v2⟩ := pick_arms (hT j) (P j (s j (t j + 1))) (P j (s j (t j + 1) - 1)) hδ0 a4' a5'
  obtain ⟨Z, z1, z2⟩ := exists_subset_card_eq (show K ≤ V.card by omega)
  have hZV : Z ∪ (V \ Z) = V := union_sdiff_of_subset z1
  have hVd : ((∑ z ∈ V, (S.G j).degree z : ℕ):ℝ) ≤ η/2*m (S.G j) := by
    calc ((∑ z ∈ V, (S.G j).degree z : ℕ):ℝ) ≤ ∑ _z ∈ V, δ*m (S.G j) := by rw [Nat.cast_sum]; exact sum_le_sum fun z hz => (v2 z hz).2.2
      _ = ((K+U : ℕ):ℝ)*(δ*m (S.G j)) := by rw [sum_const, v1, nsmul_eq_mul]
      _ ≤ ((2*k+U+3 : ℕ):ℝ)*(δ*m (S.G j)) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : K+U ≤ 2*k+U+3)) (by positivity)
      _ = _ := by rw [hδ]; field_simp; ring
  -- shifts
  have hb1 : 20000*(4*t') + k₀*(4*t') < D := by rw [← Nat.add_mul, ← hk]; exact e4
  have hb0 : 20000*(4*t') < D := by omega
  have hb2 : (k₀:ℤ)*((4*t' : ℕ):ℤ) ≤ 2*W := by
    have : k₀*(4*t') ≤ 2*W := by omega
    exact_mod_cast this
  refine ⟨e, ((4*t' : ℕ):ℤ), ⟨by omega, ?_, by omega, by omega, by omega, by omega, by omega, by omega⟩, ⟨by omega, hb2⟩, ?_⟩
  · exact Int.natCast_dvd_natCast.2 ((dvd_mul_right 8 f).trans hSc.dvd)
  have hfin := (hR j).shifted (hT j) (D := D) (Q := Q) (K := K) (U := U) (W := W) (e := e) (b := ((4*t' : ℕ):ℤ)) (E := E) (κ := κ') (τ := τ) hDz (Int.natCast_dvd_natCast.2 ((dvd_mul_right 8 f).trans hSc.dvd)) (by omega) (by omega) (by omega)
    (by rw [hDz]; exact hSc.order) hSc.err (by convert e5 using 1) hK (Z := Z) (Z' := V \ Z) (fun z hz => by rw [hZV] at hz; exact ⟨(v2 z hz).1, (v2 z hz).2.1⟩) disjoint_sdiff z2
    (by rw [card_sdiff z1, v1, z2]; omega) (X := X+2+Bm) (N₀ := N₀) (L₁ := K₁*D) (i₀ := i₀) (Bm := Bm) (N₁ := N₁) (Δ := ⌊η*m (S.G j)⌋₊) i1 (by rw [← hT']; exact hBD) (by omega)
    (by
      have h4 := Kc_mono (show t j + K ≤ t₀ + 2*k + 2 by have := ht j; omega)
      rw [hN₀, hκ]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _) hlong (by
      have h4 : (κ+6*Bm)*(Bm+1) ≤ (κ+6*B)*(B+1) := Nat.mul_le_mul (by omega) (by omega)
      have h5 := ht j
      rw [hN₁, hN₀]; omega) hNQ (by
      rw [hZV]
      refine Nat.le_floor ?_
      rw [Nat.cast_add]; linarith)
  rw [← hD]
  exact StartX.mono (by omega) hfin

end LargeTrees.LongChains
