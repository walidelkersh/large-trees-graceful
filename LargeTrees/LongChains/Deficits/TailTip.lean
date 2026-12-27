import LargeTrees.LongChains.Deficits.Prescribed

/-!
# Classes 3/4: the tip of the tail (Younso, `prescribed_deficits.tex` §2)

`tip_eq`: in a seed the deficit of the tip is a fixed linear combination of the deficits of the core (coefficients degree minus two,
one more at the base) minus a constant depending on order and cut. `cut_eq`: the cut is fixed by the sides and the order.
`Presc.exact_tip`: if one coefficient is a unit modulo `D`, the tip can be prescribed together with all other marked vertices.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Multiset
open scoped Classical

variable {V : Type*} {T : SimpleGraph V}

/-- Coefficient of `v` in the tip identity. -/
noncomputable def cf (T : SimpleGraph V) (C : Finset V) (r v : V) : ℤ := ((inner T C).filter (v ∈ ·)).card + (if v = r then 1 else 0) - 2

/-- The constant of the tip identity. -/
def kap0 (n a : ℕ) : ℤ := ∑ d ∈ Finset.range (n-1), (d:ℤ) - 2*∑ z ∈ Finset.range n, dz a z

/-- Sum of the deficits of both ends. -/
def dz2 (a : ℕ) : Sym2 ℕ → ℤ := Sym2.lift ⟨fun x y => dz a x + dz a y, fun _ _ => add_comm _ _⟩

theorem sum_alpha {L : Multiset ℕ} {E : Multiset (Sym2 ℕ)} {n a : ℕ} (h : IsAlpha L E n a) : (E.map (dz2 a)).sum = ∑ d ∈ Finset.range (n-1), (d:ℤ) := by
  have h1 : E.map (dz2 a) = (E.map len).map fun d : ℕ => (d:ℤ) - 1 := by
    rw [map_map]
    refine map_congr rfl fun e he => ?_
    obtain ⟨x, y, rfl, hx, hy, -⟩ := h.cross e he
    simp only [dz2, Sym2.lift_mk, Function.comp, len_mk, dz]
    rw [if_pos hx, if_neg (by omega)]; push_cast [Nat.sub_eq_zero_of_le (show x ≤ y by omega), Nat.cast_sub (show x ≤ y by omega)]; ring
  rw [h1, h.lengths, lens, map_map]
  show _ = (map (fun d : ℕ => (d:ℤ)) (range (n-1))).sum
  exact congrArg _ (map_congr rfl fun d _ => by simp)

theorem sum_inner (C : Finset V) (f : V → ℕ) (a : ℕ) : (((inner T C).val.map (Sym2.map f)).map (dz2 a)).sum = ∑ v ∈ C, (((inner T C).filter (v ∈ ·)).card : ℤ) * dz a (f v) := by
  have h1 : ∀ e ∈ inner T C, dz2 a (Sym2.map f e) = ∑ v ∈ C, if v ∈ e then dz a (f v) else 0 := fun e he => by
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy, hxy⟩ := mem_inner.1 he
      have h2 : C.filter (· ∈ s(x, y)) = {x, y} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      rw [← Finset.sum_filter, h2, Finset.sum_pair hxy.ne]; rfl
  rw [map_map]
  show ∑ e ∈ inner T C, dz2 a (Sym2.map f e) = _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem sum_path (a : ℕ) (ρ : ℕ → ℕ) : ∀ t : ℕ, ((pathE (t+1) ρ).map (dz2 a)).sum = dz a (ρ 0) + 2*∑ k ∈ Finset.range t, dz a (ρ (k+1)) - dz a (ρ t)
  | 0 => by simp [pathE]
  | t + 1 => by
    have h := sum_path a ρ t
    have h1 : pathE (t+1+1) ρ = s(ρ t, ρ (t+1)) ::ₘ pathE (t+1) ρ := by simp only [pathE, Nat.add_sub_cancel, range_succ, map_cons]
    rw [h1, map_cons, sum_cons, h, Finset.sum_range_succ]
    show dz a (ρ t) + dz a (ρ (t+1)) + _ = _; ring

/-- **The tip identity.** -/
theorem tip_eq {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) : dz a (ρ t) = ∑ v ∈ C, cf T C r v * dz a (f v) - kap0 n a := by
  have h1 := sum_alpha S.alpha
  rw [seedE, Multiset.map_add, sum_add, sum_inner, sum_path, S.base] at h1
  have h2 : ∑ z ∈ Finset.range n, dz a z = ∑ v ∈ C, dz a (f v) + ∑ k ∈ Finset.range t, dz a (ρ (k+1)) := by
    show ((range n).map (dz a)).sum = _
    rw [← S.alpha.labels, seedL, Multiset.map_add, sum_add, map_map, map_map]; rfl
  have h3 : ∑ v ∈ C, cf T C r v * dz a (f v) = ∑ v ∈ C, (((inner T C).filter (v ∈ ·)).card : ℤ) * dz a (f v) + dz a (f r) - 2*∑ v ∈ C, dz a (f v) := by
    have : ∀ v ∈ C, cf T C r v * dz a (f v) = (((inner T C).filter (v ∈ ·)).card : ℤ) * dz a (f v) + (if v = r then dz a (f v) else 0) - 2*dz a (f v) := fun v _ => by
      rw [cf]; split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' C r, if_pos S.root, Finset.mul_sum]
  rw [h3, kap0, ← h1, h2]; ring

/-- Closed form of the constant. -/
theorem kap0_eq {n a : ℕ} (ha : a ≤ n) (hn : 1 ≤ n) : 2*kap0 n a = 2 - n - (2*(a:ℤ) - n)^2 := by
  have h1 : ∀ m : ℕ, 2*∑ d ∈ Finset.range m, (d:ℤ) = m*(m-1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, 2*∑ z ∈ Finset.range (a+m), dz a z = a*(a-1) + m*(m-1) := fun m => by
    induction m with
    | zero =>
      have : ∑ z ∈ Finset.range a, dz a z = ∑ z ∈ Finset.range a, (((a - 1 - z : ℕ)):ℤ) := Finset.sum_congr rfl fun z hz => by
        have := Finset.mem_range.1 hz; rw [dz, if_pos this]; omega
      rw [add_zero, this, Finset.sum_range_reflect (fun z => (z:ℤ)), h1]; simp
    | succ m ih => rw [← add_assoc, Finset.sum_range_succ, mul_add, ih, dz, if_neg (by omega)]; push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = a + m := ⟨n - a, by omega⟩
  have h3 := h1 (a+m-1); have h4 := h2 m
  rw [Nat.cast_sub hn] at h3
  rw [kap0, mul_sub, h3, h4]; push_cast; ring

/-- Tail vertices alternate sides. -/
theorem tail_side {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) (ht : ρ t < a) : ∀ j ≤ t, (ρ (t - j) < a ↔ j % 2 = 0)
  | 0, _ => by simpa using ht
  | j + 1, hj => by
    have ih := tail_side S ht j (by omega)
    have hm : s(ρ (t-(j+1)), ρ (t-(j+1)+1)) ∈ seedE T C f t ρ := mem_add.2 (.inr (mem_map.2 ⟨t-(j+1), mem_range.2 (by omega), rfl⟩))
    rw [show t-(j+1)+1 = t-j by omega] at hm
    obtain ⟨x, y, hxy, hx, hy, -⟩ := S.alpha.cross _ hm
    rcases Sym2.eq_iff.1 hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> omega

/-- Order and cut from the sides. -/
theorem cut_eq {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) (ht : ρ t < a) :
    n = C.card + t ∧ a = (C.filter fun v => f v < a).card + (n - C.card + 1)/2 := by
  have h0 : n = C.card + t := by
    have := congrArg card S.alpha.labels
    rw [seedL, card_add, card_map, card_map, card_range, card_range] at this; exact this.symm
  have h1 := congrArg (countP (· < a)) S.alpha.labels
  have h2 : countP (· < a) (range n) = a := by
    rw [countP_eq_card_filter]
    have : filter (· < a) (range n) = range a := by
      refine eq_of_nodup ((nodup_range n).filter _) (nodup_range a) fun x => ?_
      have := S.alpha.cut_le
      simp only [mem_filter, mem_range]; omega
    rw [this, card_range]
  have h3 : ∀ m ≤ t, countP (· < a) ((range m).map fun k => ρ (t - k)) = (m+1)/2 := fun m => by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have h4 := tail_side S ht m (by omega)
      rw [range_succ, map_cons, countP_cons, ih (by omega)]
      split_ifs with h5 <;> omega
  have h4 : (range t).map (fun k => ρ (k+1)) = (range t).map fun k => ρ (t - k) := by
    rw [← map_range_rev t fun k => ρ (k+1)]
    exact map_congr rfl fun k hk => by have := mem_range.1 hk; rw [show t - 1 - k + 1 = t - k by omega]
  rw [h2, seedL, countP_add, h4, h3 t le_rfl, countP_map] at h1
  refine ⟨h0, ?_⟩
  have h5 : (C.filter fun v => f v < a).card = card (filter (fun v => f v < a) C.val) := rfl
  rw [h5, show n - C.card = t by omega]; exact h1.symm

variable {Mk : Set V} {D : ℕ}

/-- **PREDEF with the tip.** -/
theorem Presc.exact_tip {C : Finset V} {r : V} {K : ℕ} {side : V → Prop} {π : ℕ} (h : Presc T Mk D C r K side π) (hD : 0 < D) (X : ℕ) (τ : V → ℤ) (σ : ℤ) {n : ℕ} (hπ : n % 2 = π)
    (hn : (7*K+6*X+6)*(C.card + D) ≤ n) {x₀ : V} (hx : x₀ ∈ C) (hu : IsCoprime (cf T C r x₀) D) (hM : ∀ v ∈ C, v ∉ Mk → cf T C r v = 0) :
    ∃ f t ρ a, Seed T C r f t ρ n a ∧ ρ t < a ∧ (∀ v ∈ C, f v < a ↔ side v) ∧ (∀ v ∈ C, v ∈ Mk → v ≠ x₀ → (D:ℤ) ∣ dz a (f v) - τ v) ∧
      (∀ v ∈ C, (X*D:ℤ) ≤ dz a (f v) ∧ X*D ≤ f v ∧ f v + X*D < n) ∧ X*D ≤ ρ t ∧ (X*D:ℤ) ≤ dz a (ρ t) ∧ (D:ℤ) ∣ dz a (ρ t) - σ := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = (C.filter side).card + (n - C.card + 1)/2 := ⟨_, rfl⟩
  obtain ⟨p, q, hpq⟩ := hu
  obtain ⟨c, hc⟩ : ∃ c, c = σ + kap0 n a₀ - ∑ v ∈ C.erase x₀, cf T C r v * τ v := ⟨_, rfl⟩
  obtain ⟨f, t, ρ, a, S, h1, h2, h3, h4, h5, h6⟩ := h.exact hD X (Function.update τ x₀ (p*c)) hπ hn
  have ha : a = a₀ := by rw [(cut_eq S h1).2, ha₀, Finset.filter_congr fun v hv => h2 v hv]
  refine ⟨f, t, ρ, a, S, h1, h2, fun v hv hm hne => by have := h3 v hv hm; rwa [Function.update_of_ne hne] at this, h4, h5, h6, ?_⟩
  have h7 : (D:ℤ) ∣ ∑ v ∈ C, (cf T C r v * dz a (f v) - cf T C r v * Function.update τ x₀ (p*c) v) := Finset.dvd_sum fun v hv => by
    by_cases hm : v ∈ Mk
    · rw [← mul_sub]; exact (h3 v hv hm).mul_left _
    · rw [hM v hv hm]; simp
  rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase C (fun v => cf T C r v * Function.update τ x₀ (p*c) v) hx, Function.update_self,
    Finset.sum_congr rfl fun v hv => show cf T C r v * Function.update τ x₀ (p*c) v = cf T C r v * τ v by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]] at h7
  rw [tip_eq S, ha]
  rw [ha] at h7
  have h8 : cf T C r x₀*(p*c) = c - q*c*D := by linear_combination c*hpq
  obtain ⟨m, hm⟩ := h7
  exact ⟨m - q*c, by rw [h8] at hm; linear_combination hm + hc⟩

end LargeTrees.LongChains
