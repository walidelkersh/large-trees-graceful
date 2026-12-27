import LargeTrees.Place.Layout

/-!
# Slopes of the bulk

Tilted contacts (`lin_tot`) or tilted leaf parents (`tent_tot`) give the lengths `d` the load `Mo - σ (1 - 2d/m)`
up to a small error; `slope_goal` compares this with the goal of a layout.
-/

noncomputable section

namespace LargeTrees.Place
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding RandomTree.Colour Function
  LargeTrees.Rows
open scoped Classical

namespace Slab
variable {m n H w : ℕ} {Kx : Type} {S : Slab m n Kx} [Fintype Kx] [DecidableEq Kx] {E : Env m H} {L A J₀ s₀ : ℕ}
  {e c : ℝ} {ε₁ ε₂ : ℕ → ℝ}

omit [DecidableEq Kx] in
theorem tot0 (d : ℕ) : S.tot E w ε₁ ε₂ 0 d = S.Mo E + (∑ k, ∑ a ∈ internal E.G (S.Z k),
    ∑ v ∈ (S.Z k).filter (fun v => v ∈ a), S.sv ε₁ ε₂ v d + ∑ k, ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, S.sc w ε₁ ε₂ v (E.f₀ y) d) := by
  unfold tot Mo
  push_cast
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [add_zero, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  ring

omit [DecidableEq Kx] in
theorem Good.sum_D (h : S.Good E w L A J₀ s₀ e ε₁ ε₂) (hD : ∀ v ∈ S.D, ∃ k, v ∈ S.Z k) {F : Fin (m+1) → ℝ}
    (hF : ∀ v, v ∉ S.D → F v = 0) : ∑ k, ∑ v ∈ S.Z k \ E.PI, F v = ∑ v ∈ S.D, F v := by
  rw [← sum_biUnion fun k _ k' _ hk => (h.sep k k' hk).1.mono sdiff_subset sdiff_subset]
  symm
  refine sum_subset (fun v hv => ?_) fun v _ hv => hF v hv
  obtain ⟨k, hk⟩ := hD v hv
  exact mem_biUnion.2 ⟨k, mem_univ _, mem_sdiff.2 ⟨hk, (h.tD v hv).2.1⟩⟩

omit [DecidableEq Kx] in
/-- **Tilted contacts.** -/
theorem Good.lin_tot (h : S.Good E w L A J₀ s₀ e (lin n c) (lin n c)) (hc : 0 ≤ c)
    (hD : ∀ v ∈ S.D, (∃ k, v ∈ S.Z k) ∧ (E.nbs v).card = 1 ∧ E.nbs (S.μ v) = ∅) {d : ℕ} (hd : d + A < n) :
    |S.tot E w (lin n c) (lin n c) 0 d - S.Mo E + c*S.D.card*(1 - 2*d/m)| ≤ c*S.D.card*((2*A + 4*w + 4)/n) := by
  have hn : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hd
  have hmn := h.hn
  have hwn : (n:ℝ) = m + 2 - w := by
    have : (m:ℝ) + 2 = n + w := by exact_mod_cast hmn
    linarith only [this]
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast h.hw
  have hdm : d ≤ m := by have := h.c₂; have := h.c₃; have := h.hw; omega
  have hm : (0:ℝ) < m := by
    have h1 : 0 < n := by exact_mod_cast hn
    have : 0 < m := by have := h.c₂; have := h.c₃; omega
    exact_mod_cast this
  have sv0 (v : Fin (m+1)) : S.sv (lin n c) (lin n c) v d = 0 := by
    have h1 : lin n c ((n-d)/2) + lin n c (n-(n-d)/2) = 0 := by
      unfold lin
      rw [Nat.cast_sub (by omega : (n-d)/2 ≤ n)]
      field_simp; ring
    unfold sv sl
    split
    · rw [h1, zero_div]
    · split
      · rw [h1, zero_div]
      · norm_num
  let F (v : Fin (m+1)) : ℝ := ∑ y ∈ E.nbs v, S.sc w (lin n c) (lin n c) v (E.f₀ y) d
  have hF (v) (hv : v ∉ S.D) : F v = 0 := by
    by_cases h1 : v ∈ S.D.image S.μ
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 h1
      show ∑ y ∈ E.nbs _, _ = _
      rw [(hD u hu).2.2, sum_empty]
    · refine sum_eq_zero fun y _ => ?_
      unfold sc sl slC
      rw [if_neg hv, if_neg h1]
      simp
  rw [tot0, h.sum_D (fun v hv => (hD v hv).1) hF]
  simp only [sv0, sum_const_zero, zero_add]
  have key (v) (hv : v ∈ S.D) : |F v + c*(1 - 2*d/m)| ≤ c*((2*A + 4*w + 4)/n) := by
    obtain ⟨⟨k, hk⟩, h1, _⟩ := hD v hv
    obtain ⟨y, hy⟩ := card_eq_one.1 h1
    have h2 : F v = S.sc w (lin n c) (lin n c) v (E.f₀ y) d := by
      show ∑ y ∈ E.nbs v, _ = _
      rw [hy, sum_singleton]
    have h3 := mem_filter.1 (show y ∈ E.nbs v by rw [hy]; exact mem_singleton_self _)
    have ha := h.ct k v hk y h3.1 h3.2
    have h4 : F v = c*(2*(((E.f₀ y).val + d + 1 - w : ℕ) : ℝ)/n - 1) := by
      rw [h2]; unfold sc sl slC
      rw [if_pos (by omega), if_pos hv, (h.tD v hv).1, if_pos rfl]; rfl
    obtain ⟨z, hz⟩ : ∃ z, z = (E.f₀ y).val + d + 1 - w := ⟨_, rfl⟩
    rw [h4, ← hz, show c*(2*(z:ℝ)/n - 1) + c*(1 - 2*d/m) = c*((2*z - 2*(d/m)*n)/n) by field_simp; ring, abs_mul,
      abs_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [abs_div, abs_of_pos hn]
    refine div_le_div_of_nonneg_right ?_ hn.le
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = d/m := ⟨_, rfl⟩
    have r0 : 0 ≤ ρ := by rw [hρ]; positivity
    have r1 : ρ ≤ 1 := by rw [hρ, div_le_one hm]; exact_mod_cast hdm
    have r2 : ρ*m = d := by rw [hρ, div_mul_cancel₀ _ hm.ne']
    have z1 : (z:ℝ) ≤ A + d + 1 := by exact_mod_cast (by omega : z ≤ A + d + 1)
    have z2 : (d:ℝ) + 1 ≤ z + w := by exact_mod_cast (by omega : d + 1 ≤ z + w)
    have A0 : (0:ℝ) ≤ A := Nat.cast_nonneg _
    have rw0 : 0 ≤ ρ*w := mul_nonneg r0 (by linarith only [hw1])
    have rw1 : ρ*w ≤ 1*w := mul_le_mul_of_nonneg_right r1 (by linarith only [hw1])
    rw [← hρ, hwn, abs_le]
    constructor <;> nlinarith only [r0, r1, r2, z1, z2, A0, rw0, rw1, hw1]
  have h5 : (S.Mo E : ℝ) + ∑ v ∈ S.D, F v - S.Mo E + c*S.D.card*(1 - 2*d/m) = ∑ v ∈ S.D, (F v + c*(1 - 2*d/m)) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  rw [h5]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum key).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul]; ring

/-- Number of inner edges at a vertex. -/
def dg (S : Slab m n Kx) (E : Env m H) (v : Fin (m+1)) : ℕ := ∑ k, ((internal E.G (S.Z k)).filter fun a => v ∈ a).card

omit [DecidableEq Kx] in
/-- **Tilted leaf parents.** -/
theorem Good.tent_tot (h : S.Good E w L A J₀ s₀ e (tent n c) (tent n (-c))) (hn : 0 < n)
    (hD : ∀ v ∈ S.D, E.nbs v = ∅ ∧ E.nbs (S.μ v) = ∅) (d : ℕ) :
    S.tot E w (tent n c) (tent n (-c)) 0 d = S.Mo E + c*(1 - 4*(((n-d)/2 : ℕ):ℝ)/n)/2 *
      ∑ v ∈ S.D, ((S.dg E v : ℝ) - S.dg E (S.μ v)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨p, hp⟩ : ∃ p, p = (n-d)/2 := ⟨_, rfl⟩
  have hp2 : 2*p ≤ n := by omega
  have hp2' : 2*(p:ℝ) ≤ n := by exact_mod_cast hp2
  have t1 (c : ℝ) : tent n c p = c*(1 - 4*p/n) := by
    unfold tent; rw [min_eq_left (by linarith only [hp2'])]
  have t2 (c : ℝ) : tent n c (n-p) = c*(1 - 4*p/n) := by
    unfold tent
    rw [Nat.cast_sub (by omega), min_eq_right (by linarith only [hp2']), sub_sub_cancel]
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = c*(1 - 4*(p:ℝ)/n)/2 := ⟨_, rfl⟩
  have sD (v) (hv : v ∈ S.D) : S.sv (tent n c) (tent n (-c)) v d = θ := by
    unfold sv sl
    rw [if_pos hv, ← hp, t1, t2, hθ]; ring
  have sM (v) (hv : v ∈ S.D) : S.sv (tent n c) (tent n (-c)) (S.μ v) d = -θ := by
    unfold sv sl
    rw [if_neg (h.tD v hv).2.2.1, if_pos (mem_image_of_mem _ hv), ← hp, t1, t2, hθ]; ring
  have s0 (v) (hv : v ∉ S.D) (hv' : v ∉ S.D.image S.μ) : S.sv (tent n c) (tent n (-c)) v d = 0 := by
    unfold sv sl
    rw [if_neg hv, if_neg hv']; norm_num
  have ct0 : ∑ k, ∑ v ∈ S.Z k \ E.PI, ∑ y ∈ E.nbs v, S.sc w (tent n c) (tent n (-c)) v (E.f₀ y) d = 0 := by
    refine sum_eq_zero fun k _ => sum_eq_zero fun v _ => sum_eq_zero fun y hy => ?_
    have h1 : v ∉ S.D := fun h1 => by rw [(hD v h1).1] at hy; exact not_mem_empty _ hy
    have h2 : v ∉ S.D.image S.μ := fun h2 => by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 h2
      rw [(hD u hu).2] at hy; exact not_mem_empty _ hy
    unfold sc sl slC
    rw [if_neg h1, if_neg h2]; simp
  have in0 : ∑ k, ∑ a ∈ internal E.G (S.Z k), ∑ v ∈ (S.Z k).filter (fun v => v ∈ a), S.sv (tent n c) (tent n (-c)) v d =
      ∑ v, S.sv (tent n c) (tent n (-c)) v d*S.dg E v := by
    unfold dg
    push_cast
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    have h1 (v : Fin (m+1)) : S.sv (tent n c) (tent n (-c)) v d*(((internal E.G (S.Z k)).filter fun a => v ∈ a).card : ℝ) =
        ∑ a ∈ internal E.G (S.Z k), if v ∈ a then S.sv (tent n c) (tent n (-c)) v d else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rw [sum_congr rfl fun v _ => h1 v, sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext v
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hv
    induction a using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨_, h3, h4⟩ := Fam.mem_internal.1 ha
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      exacts [h3, h4]
  rw [tot0, ct0, in0, add_zero, ← hp, ← hθ]
  congr 1
  have dis : Disjoint S.D (S.D.image S.μ) := disjoint_left.2 fun v h1 h2 => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 h2
    exact (h.tD u hu).2.2.1 h1
  rw [← sum_subset (subset_univ (S.D ∪ S.D.image S.μ)) fun v _ hv => ?_, sum_union dis, sum_image h.inj,
    ← sum_add_distrib, mul_sum]
  · refine sum_congr rfl fun v hv => ?_
    rw [sD v hv, sM v hv]; ring
  · rw [mem_union, not_or] at hv
    rw [s0 v hv.1 hv.2, zero_mul]

/-- The factor of `tent_tot`. -/
theorem tent_err {d : ℕ} (hn : 0 < n) (hdn : d ≤ n) (hmn : m + 2 = n + w) (hw : 0 < w) (hm : 0 < m) (hdm : d ≤ m) :
    |(1 - 4*(((n-d)/2 : ℕ):ℝ)/n) + (1 - 2*d/m)| ≤ (4*w + 4)/n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hwn : (n:ℝ) = m + 2 - w := by
    have : (m:ℝ) + 2 = n + w := by exact_mod_cast hmn
    linarith only [this]
  obtain ⟨p, hp⟩ : ∃ p, p = (n-d)/2 := ⟨_, rfl⟩
  have p1 : 2*(p:ℝ) + d ≤ n := by exact_mod_cast (by omega : 2*p + d ≤ n)
  have p2 : (n:ℝ) ≤ 2*p + d + 1 := by exact_mod_cast (by omega : n ≤ 2*p + d + 1)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = d/m := ⟨_, rfl⟩
  have r0 : 0 ≤ ρ := by rw [hρ]; positivity
  have r1 : ρ ≤ 1 := by rw [hρ, div_le_one hm']; exact_mod_cast hdm
  have r2 : ρ*m = d := by rw [hρ, div_mul_cancel₀ _ hm'.ne']
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast hw
  have rw0 : 0 ≤ ρ*w := mul_nonneg r0 (by linarith only [hw1])
  have rw1 : ρ*w ≤ 1*w := mul_le_mul_of_nonneg_right r1 (by linarith only [hw1])
  rw [← hp, show (1 - 4*(p:ℝ)/n) + (1 - 2*d/m) = (2*n - 4*p - 2*(d/m)*n)/n by field_simp; ring, ← hρ, abs_div,
    abs_of_pos hn']
  refine div_le_div_of_nonneg_right ?_ hn'.le
  rw [abs_le]
  constructor <;> nlinarith only [p1, p2, r0, r1, r2, rw0, rw1, hw1, hwn]

omit [DecidableEq Kx] in
/-- **Slopes against the goal.** -/
theorem slope_goal {τ κ κ' δ ζ er : ℝ} {d : ℕ} (hm : 0 < m) (hd : d ≤ m) (hτ : 0 ≤ E.C.q*τ) (hτ1 : E.C.q*τ ≤ 1/8)
    (her : 0 ≤ er) (her1 : er ≤ 1/8) (hζ1 : ζ ≤ 1)
    (hs : |S.tot E w ε₁ ε₂ 0 d - S.Mo E + E.C.q*τ*m*(1 - 2*d/m)| ≤ E.C.q*τ*m*ζ)
    (hM : S.Mo E ≤ m) (hM2 : (m:ℝ)/2 ≤ S.Mo E) (hMo : |(S.Mo E : ℝ) - (1 - E.C.q - qc E S)*m| ≤ δ*m)
    (h1 : δ + er + E.C.q*τ*ζ ≤ κ) (h2 : δ + er + E.C.q*τ*ζ ≤ κ') :
    (0 ≤ S.tot E w ε₁ ε₂ er d ∧ S.tot E w ε₁ ε₂ er d ≤ 2*m ∧
      S.tot E w ε₁ ε₂ er d ≤ (goal m E.C.q τ d - qc E S + κ)*m) ∧
    S.tot E w ε₁ ε₂ (-er) d ≤ 2*m ∧ (goal m E.C.q τ d - qc E S - κ')*m ≤ S.tot E w ε₁ ε₂ (-er) d := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hM' : (S.Mo E : ℝ) ≤ m := by exact_mod_cast hM
  have hM0 : (0:ℝ) ≤ S.Mo E := Nat.cast_nonneg _
  rw [tot_add er, tot_add (-er)]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = 1 - 2*d/m := ⟨_, rfl⟩
  have u1 : |u| ≤ 1 := by
    have h3 : (d:ℝ)/m ≤ 1 := by rw [div_le_one hm']; exact_mod_cast hd
    have h4 : (0:ℝ) ≤ d/m := by positivity
    rw [hu, mul_div_assoc, abs_le]
    constructor <;> linarith only [h3, h4]
  have hG : goal m E.C.q τ d = 1 - E.C.q - E.C.q*τ*u := by unfold goal; rw [← hu]; ring
  rw [hG]
  rw [← hu] at hs
  obtain ⟨u2, u3⟩ := abs_le.1 u1
  obtain ⟨s1, s2⟩ := abs_le.1 hs
  obtain ⟨m1, m2⟩ := abs_le.1 hMo
  generalize S.tot E w ε₁ ε₂ 0 d = T at *
  generalize E.C.q*τ = σ at *
  have g1 : σ*m*u ≤ σ*m*1 := mul_le_mul_of_nonneg_left u3 (mul_nonneg hτ hm'.le)
  have g2 : σ*m*(-1) ≤ σ*m*u := mul_le_mul_of_nonneg_left u2 (mul_nonneg hτ hm'.le)
  have g3 : σ*m*ζ ≤ σ*m*1 := mul_le_mul_of_nonneg_left hζ1 (mul_nonneg hτ hm'.le)
  have g4 : σ*m ≤ 1/8*m := mul_le_mul_of_nonneg_right hτ1 hm'.le
  have g5 : (S.Mo E : ℝ)*er ≤ m*er := mul_le_mul_of_nonneg_right hM' her
  have g6 : 0 ≤ (S.Mo E : ℝ)*er := mul_nonneg hM0 her
  have g7 : m*er ≤ m*(1/8) := mul_le_mul_of_nonneg_left her1 hm'.le
  have g8 : (δ + er + σ*ζ)*m ≤ κ*m := mul_le_mul_of_nonneg_right h1 hm'.le
  have g9 : (δ + er + σ*ζ)*m ≤ κ'*m := mul_le_mul_of_nonneg_right h2 hm'.le
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;> nlinarith only [s1, s2, m1, m2, g1, g2, g3, g4, g5, g6, g7, g8, g9, hM', hM2, hm']

end Slab
end LargeTrees.Place
