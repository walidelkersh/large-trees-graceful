import LargeTrees.Place.CoreTests

/-!
# The bulk stays away from the start zone

`zone_eq`: pieces with positive weight never meet the objects `Zo` kept for the start, so the lost weight only counts the core.
-/

noncomputable section

namespace LargeTrees.Place.Med
open Finset LargeTrees.Rows Function
open RandomTree.Colour (Law)
open scoped Classical

variable {m J J₀ J₁ n L w H Y : ℕ} {q τ c D ε δ R B M E : ℝ} {exc : ℤ → ℝ} {Lf Bk : Type} [Fintype Lf] [Fintype Bk] {lo : Lf → Bool} {e : Lf → ℕ} {ω ω' : Nm m → ℝ}
  {Us : Finset (Nm m)}

theorem Clr.mono (h : Clr Us ω R E exc) (hω : ∀ v, ω' v ≤ ω v) : Clr Us ω' R E exc :=
  ⟨(sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hω v) (ind_nonneg _)).trans h.self,
    fun i i' α β t hα hβ => (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hω v) (ind_nonneg _)).trans (h.rel i i' α β t hα hβ), h.exc0, h.tot⟩

theorem Wn.mono (h : Wn ω Y R) (hω : ∀ v, ω' v ≤ ω v) : Wn ω' Y R := fun i a => (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hω v) (ind_nonneg _)).trans (h i a)

/-- A weighted piece misses the zone. -/
theorem zone_out (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hJ : J₁ ≤ J₀) {e' : Edg m L w Lf Bk} (he : wtE (bulk lo e m J J₀ L w H q τ c D ε) h.hw e' ≠ 0) :
    ∀ v ∈ Obs (bulk lo e m J J₀ L w H q τ c D ε) e', v ∉ Zo m J₀ J₁ := by
  have hJm := h.rt.Jm
  have hJ0 := h.rt.J0
  have hJJ : J₀ ≤ J := (Nat.le_mul_of_pos_right _ (by positivity)).trans h.rt.top
  have no1 {x : ℕ} (hx : x ≤ m) (h1 : J₀ ≤ x) (h2 : x + J₀ ≤ m) : (ob 1 x : Nm m) ∉ Zo m J₀ J₁ := fun hz => by
    rcases (mem_filter.1 hz).2 with ⟨_, h3⟩ | ⟨h3, _⟩
    · rw [ob_val hx] at h3; omega
    · exact absurd h3 (show ¬ (1 : Fin 3) = 2 by decide)
  have no2 {x : ℕ} (hx : x + J₀ ≤ m) : (ob 2 x : Nm m) ∉ Zo m J₀ J₁ := fun hz => by
    rcases (mem_filter.1 hz).2 with ⟨h3, _⟩ | ⟨_, h3⟩
    · exact absurd h3 (show ¬ (2 : Fin 3) = 1 by decide)
    · rw [ob_val (by omega)] at h3; omega
  rcases e' with ⟨l, t⟩ | ⟨β, s, σ⟩
  · have h1 : rte m J J₀ q τ c D t ≠ 0 := fun h1 => he (by
      show (1-ε) * sf H (rte m J J₀ q τ c D) t / _ = 0
      rw [le_antisymm ((sf_le' _).trans h1.le) (sf_nonneg (rte_nonneg h.rt) t), mul_zero, zero_div])
    have h2 : ¬ (t.val < J₀ ∨ m < t.val + J₀) := fun h2 => h1 (if_pos h2)
    intro v hv
    rcases mem_insert.1 hv with rfl | hv
    · show (ob 1 (ats m (lo l) t) : Nm m) ∉ _
      unfold ats
      split
      · exact no1 (by omega) (by omega) (by omega)
      · exact no1 (by omega) (by omega) (by omega)
    · rw [mem_singleton.1 hv]
      exact no2 (show t.val - e l + J₀ ≤ m by omega)
  · have hb : (bulk lo e m J J₀ L w H q τ c D ε).b s ≠ 0 := fun h1 => he (by
      show (bulk lo e m J J₀ L w H q τ c D ε).b s / _ * _ = 0
      rw [h1, zero_div, zero_mul])
    have h1 : s.val + 2*w + 2 + J ≤ m := h.ok.br s hb
    have h2 : 2*J₀ ≤ s.val/2 := Classical.byContradiction fun h2 => hb (by
      show (if s.val + 2*w + 2 + J ≤ m then (1-ε) * (rmp c D J₀ (s.val/2) / L) else 0) = 0
      rw [if_pos h1, rmp_low (Nat.lt_of_not_le h2), zero_div, mul_zero])
    intro v hv
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨i, _, rfl⟩ := mem_image.1 hv
    · have o1 := off_lt h.hw σ i
      unfold slab
      split
      · exact no1 (by omega) (by omega) (by omega)
      · exact no1 (by omega) (by omega) (by omega)
    · have o1 := off_lt h.hw σ i
      have o2 := off_lt h.hw σ (i+1)
      unfold slen
      exact no2 (by omega)

theorem zone_eq (h : Bd lo e m J J₀ n L w H q τ c D ε δ Bk) (hJ : J₁ ≤ J₀) (e' : Edg m L w Lf Bk) (v : Nm m) :
    gW (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) h.hw e' * ind (v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e') =
      gW (bulk lo e m J J₀ L w H q τ c D ε) Us h.hw e' * ind (v ∈ gO (bulk lo e m J J₀ L w H q τ c D ε) Us e') := by
  by_cases he : wtE (bulk lo e m J J₀ L w H q τ c D ε) h.hw e' = 0
  · have h1 (X : Finset (Nm m)) : gW (bulk lo e m J J₀ L w H q τ c D ε) X h.hw e' = 0 := by
      unfold gW; split
      · exact he
      · rfl
    rw [h1, h1, zero_mul, zero_mul]
  · have h1 : Gd (bulk lo e m J J₀ L w H q τ c D ε) (Us ∪ Zo m J₀ J₁) e' ↔ Gd (bulk lo e m J J₀ L w H q τ c D ε) Us e' :=
      ⟨fun h2 => ⟨fun v hv hu => h2.1 v hv (mem_union_left _ hu), h2.2⟩, fun h2 => ⟨fun v hv hu => (mem_union.1 hu).elim (h2.1 v hv) (zone_out h hJ he v hv), h2.2⟩⟩
    simp only [gW, gO, h1]

end LargeTrees.Place.Med
