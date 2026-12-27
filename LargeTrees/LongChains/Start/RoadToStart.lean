import LargeTrees.LongChains.Start.ChoosePath
import LargeTrees.LongChains.Start.PathWithStar

/-!
# Classes 3/4: from a road to a start (Younso, `bounded_degree_arbitrary_chains.tex` §§2–3, `unrestricted_quotient_start.tex` §2)

`StartOK`: all properties of the start used later. `Road.forward`: the first chain and the chain `J` are long, every chain between them is long or
very short. `Road.backward`: one long chain followed by short ones.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A start with `r` branch contacts, degrees at most `d`, tip margin `X`, sizes at most `N₁`, and `L₁` free chain vertices after the cut tip. -/
def StartOK (G : SimpleGraph (Fin n)) (r d X N₁ L₁ Q : ℕ) (W e b : ℤ) : Prop :=
  ∃ (N q : ℕ) (l : ℤ) (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (a₀ : Fin n), StartT G (Q-2*N) N q W e b l A g EA a₀ ∧ 2*N ≤ Q ∧ N ≤ N₁ ∧ X ≤ q ∧ q ≤ N₁ ∧
    ((∀ v ∈ A, G.degree v ≤ d) ∧ ∀ v ∈ A, ∀ u, G.Adj v u → G.degree u ≤ d) ∧ (∃ x ∈ A, ∃ R : Prune.Rooted G x, ∀ v ∈ A, v ≠ x → R.p v ∈ A) ∧ (∃ B ⊆ A, r ≤ B.card ∧ ∀ v ∈ B, v ≠ a₀ ∧ ∃ u ∉ A, G.Adj v u ∧ G.degree u ≤ d ∧ ∀ w, G.Adj u w → G.degree w ≤ d) ∧
    (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁ ∧
    ∃ w' : ℕ → Fin n, w' 0 = a₀ ∧ Set.InjOn w' (Set.Iic L₁) ∧ ∀ k < L₁, G.Adj (w' k) (w' (k+1)) ∧ w' (k+1) ∉ A ∧ G.degree (w' (k+1)) = 2 ∧ G.degree (w' k) = 2

/-- Order of the first part of the start. -/
theorem first_order {N₀ D : ℕ} {W e E : ℤ} (hD : (D:ℤ) = 2*W+1) (he : 0 ≤ e) (hW : 2*e ≤ W) (hE : |E| ≤ 2*W+1) (hN : 2 ≤ N₀) :
    ∃ n₀ : ℕ, (n₀:ℤ) = 2*(N₀*D - e) + E ∧ (n₀:ℤ) % 2 = E % 2 ∧ n₀ ≤ 2*(N₀*D) + D ∧ 2*(N₀*D) ≤ n₀ + 2*D := by
  have hE1 := abs_le.1 hE
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N₀*D := ⟨_, rfl⟩
  have h1 : 2*D ≤ Y := by rw [hY]; exact Nat.mul_le_mul_right _ hN
  have h2 : (N₀:ℤ)*D = Y := by rw [hY]; push_cast; ring
  rw [h2, ← hY]
  exact ⟨(2*(Y - e) + E).toNat, by omega, by omega, by omega, by omega⟩

theorem short_run {s : ℕ → ℕ} {t D : ℕ} {i : ℕ} : ∀ k, (∀ j, i ≤ j → j < i + k → s j ≤ s (j+1)) → (∀ j, i ≤ j → j < i + k → t*(s (j+1) - s j) ≤ D) → s i ≤ s (i+k) ∧ t*(s (i+k) - s i) ≤ k*D
  | 0, _, _ => by simp
  | k + 1, h1, h2 => by
    obtain ⟨h3, h4⟩ := short_run k (fun j a b => h1 j a (by omega)) fun j a b => h2 j a (by omega)
    have h5 := h1 (i+k) (by omega) (by omega)
    have h6 := h2 (i+k) (by omega) (by omega)
    refine ⟨h3.trans h5, ?_⟩
    rw [show i + (k+1) = i+k+1 by ring, show s (i+k+1) - s i = (s (i+k+1) - s (i+k)) + (s (i+k) - s i) by omega, mul_add, add_mul, one_mul]; omega

/-- **Forward start.** -/
theorem Road.deg_lt {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d) (hd2 : 2 ≤ d) {k : ℕ} (hk : k < s (t+1)) : G.degree (P k) ≤ d := by
  obtain ⟨i, i1, i2, i3⟩ := h.loc (k := k) le_rfl hk
  rcases Nat.eq_or_lt_of_le i2 with h1 | h1
  · rw [← h1]; exact (h.skel i (by omega)).2
  · rw [h.two i (by omega) k h1 i3]; exact hd2

/-- Neighbours of the road have small degree. -/
theorem Road.nb_le {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d) (hd2 : 2 ≤ d) {k : ℕ} (hk : k ≤ s t ∨ k + 1 < s (t+1)) {u : Fin n} (hu : G.Adj (P k) u) : G.degree u ≤ d := by
  have h0 := h.mono t le_rfl
  obtain ⟨i, i1, i2, i3⟩ := h.loc (k := k) le_rfl (by omega)
  rcases Nat.eq_or_lt_of_le i2 with h1 | h1
  · exact h.near i (by omega) u (by rw [h1]; exact hu)
  · have h2 : k + 1 < s (t+1) := by
      refine hk.elim (fun h2 => ?_) id
      rcases Nat.eq_or_lt_of_le h2 with h3 | h3
      · have := h.s_le (show i + 1 ≤ t from by_contra fun h4 => by obtain rfl : i = t := by omega
                                                                   omega) (by omega); omega
      · omega
    rcases h.nb (by omega) (by omega) (h.two i (by omega) k h1 i3) hu with rfl | rfl
    · exact h.deg_lt hd2 (by omega)
    · exact h.deg_lt hd2 h2

theorem Road.forward (hG : G.IsTree) {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d) (hd2 : 2 ≤ d) {D Q : ℕ} {W e b E : ℤ} (hD : (D:ℤ) = 2*W+1) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W)
    (hQ : (n:ℤ) = D*Q + E) (hE : |E| ≤ 2*W+1) (hdD : d + 4 ≤ D) (hcop : ∀ v, G.degree v ≠ 2 → G.degree v ≤ d → IsCoprime ((G.degree v:ℤ) - 2) D) {X N₀ L₁ J N₁ : ℕ} (hX : 4*Kb t ≤ X) (hX3 : 3 ≤ X)
    (hN₀ : 7*(6*Kc (d+1)) + 6*X + 7 ≤ N₀) (hJ1 : 1 ≤ J) (hJ : J ≤ t) (h0 : (20*N₀+40)*D ≤ s 1) (hJl : s J + ((20*N₀+40)*D + L₁) ≤ s (J+1))
    (hmid : ∀ i, 1 ≤ i → i < J → t*(s (i+1) - s i) ≤ D ∨ (20*N₀+40)*D ≤ s (i+1) - s i) (hN₁ : 11*N₀ + s J/D + d + t + 20 ≤ N₁) (hNQ : 2*N₁ ≤ Q) : StartOK G J d X N₁ L₁ Q W e b := by
  obtain ⟨n₀, a1, a2, a3, a4⟩ := first_order (N₀ := N₀) hD he (by omega) hE (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N₀*D := ⟨_, rfl⟩
  rw [← hY] at a3 a4
  have hbig : (20*N₀+40)*D = 20*Y + 40*D := by rw [hY]; ring
  rw [hbig] at h0 hJl hmid
  have hYD : 7*D ≤ Y := by rw [hY]; exact Nat.mul_le_mul_right _ (by omega)
  have sJ : s 1 ≤ s J := h.s_le hJ1 (by omega)
  have sJt : s (J+1) ≤ s (t+1) := h.s_le (by omega) le_rfl
  -- the core: `x` and its other neighbours
  have hSP : SP G (P 0) (fun _ => P 0) 0 (P 1) := ⟨rfl, fun k hk => by omega, fun i hi j hj _ => by have := Set.mem_Iic.1 hi; have := Set.mem_Iic.1 hj; omega, h.adj 0 (by omega),
    fun k _ e => by have := h.pi (by omega) (by omega) e; omega⟩
  obtain ⟨R⟩ := Prune.rooted hG (P 0)
  have hdx : G.degree (P 0) ≠ 2 ∧ G.degree (P 0) ≤ d := by have := h.skel 0 (Nat.zero_le _); rwa [h.s0] at this
  obtain ⟨C, hC⟩ : ∃ C, C = spC G (P 0) (fun _ => P 0) 0 (P 1) := ⟨_, rfl⟩
  have hCd : C.card ≤ d := by have := hSP.card_le; rw [← hC] at this; omega
  have hxC : P 0 ∈ C := hC ▸ hSP.root
  have hxM : P 0 ∈ spM G (P 0) (fun _ => P 0) 0 := .inr (.inl rfl)
  obtain ⟨c, hc, hcd⟩ : ∃ c, (C.filter (· ∈ spM G (P 0) (fun _ => P 0) 0)).card = c + 1 ∧ c ≤ d + 1 := by
    have h1 := hSP.marks.trans (Nat.add_le_add_right (Nat.add_le_add_left (card_filter_le _ _) _) 1)
    rw [← hC, card_range] at h1
    have h3 : 0 < (C.filter (· ∈ spM G (P 0) (fun _ => P 0) 0)).card := card_pos.2 ⟨P 0, mem_filter.2 ⟨hxC, hxM⟩⟩
    exact ⟨_, (Nat.succ_pred_eq_of_pos h3).symm, by simp only [Nat.pred_eq_sub_one]; omega⟩
  -- the continuation
  obtain ⟨z, hz⟩ : ∃ z, z = s J/2 + 4*n₀ := ⟨_, rfl⟩
  obtain ⟨Pp, hPp⟩ : ∃ Pp, Pp = z/D + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = Pp*D := ⟨_, rfl⟩
  have hp1 : z < p ∧ p ≤ z + D := by
    have h1 := Nat.div_add_mod z D; have h2 := Nat.mod_lt z (show 0 < D by omega)
    have h3 : p = D*(z/D) + D := by rw [hp, hPp]; ring
    omega
  have hPpb : Pp ≤ s J/D + 8*N₀ + 5 := by
    have h1 : z ≤ s J + (8*N₀+4)*D := by have : (8*N₀+4)*D = 8*Y + 4*D := by rw [hY]; ring
                                         omega
    have h2 := Nat.div_le_div_right (c := D) h1
    rw [Nat.add_mul_div_right _ _ (by omega)] at h2; omega
  obtain ⟨N, hN⟩ : ∃ N, N = N₀ + Pp := ⟨_, rfl⟩
  have hNQ' : 2*N ≤ Q := by omega
  have hn0 : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ n₀ := by
    have h1 : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ (N₀-1)*(2*D) := Nat.mul_le_mul (by have := Kc_mono hcd; omega) (by omega)
    have h2 : (N₀-1)*(2*D) + 2*D = 2*Y := by obtain ⟨k, rfl⟩ : ∃ k, N₀ = k+1 := ⟨N₀-1, by omega⟩
                                             rw [hY, Nat.add_sub_cancel]; ring
    omega
  have hn0' : 6*(C.card + D) ≤ n₀ := (Nat.mul_le_mul_right _ (by omega)).trans hn0
  obtain ⟨T, hT⟩ : ∃ T, T = n₀ + 2*p - C.card := ⟨_, rfl⟩
  have hTJ : s J < T := by omega
  have hTJ' : T + L₁ < s (J+1) := by omega
  have hstart : ∀ i, 1 ≤ i → i ≤ J → 20*Y + 40*D ≤ s i ∧ s i ≤ s J := fun i h1 h2 => ⟨h0.trans (h.s_le h1 (by omega)), h.s_le h2 (by omega)⟩
  -- membership in the start
  obtain ⟨A, hA⟩ : ∃ A, A = C ∪ (range T).image fun k => P (k+1) := ⟨_, rfl⟩
  have hPA : ∀ k ≤ T, P k ∈ A := fun k hk => by
    rw [hA]
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (mem_image.2 ⟨k-1, mem_range.2 (by omega), by rw [show k-1+1 = k by omega]⟩)
  have hAc : ∀ v ∈ A, v ∈ C ∨ ∃ k, 1 ≤ k ∧ k ≤ T ∧ v = P k := fun v hv => by
    rw [hA] at hv
    rcases mem_union.1 hv with h1 | h1
    · exact .inl h1
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 h1; exact .inr ⟨k+1, by omega, mem_range.1 hk, rfl⟩
  have wadj : ∀ k < T + L₁, G.Adj (P k) (P (k+1)) := fun k hk => h.adj k (by omega)
  have winj : Set.InjOn P (Set.Iic (T + L₁)) := h.inj.mono fun k hk => Set.mem_Iic.2 (by have := Set.mem_Iic.1 hk; omega)
  have wC : ∀ k, 1 ≤ k → k ≤ T + L₁ → P k ∉ C := hC ▸ hSP.tail R rfl rfl wadj winj
  have hup : ∀ k < T + L₁, R.p (P (k+1)) = P k := tail_up R rfl wadj winj
  have hclC : ∀ v ∈ C, v ≠ P 0 → R.p v ∈ C := hC ▸ hSP.closed R
  -- branches on the tail
  have hbr : ∀ k, 1 ≤ k → k < T → ∀ u ∉ A, G.Adj (P k) u → ∃ i, 1 ≤ i ∧ i ≤ J ∧ k = s i := fun k k1 k2 u hu hku => by
    obtain ⟨i, i1, i2, i3⟩ := h.loc (show J + 1 ≤ t + 1 by omega) (show k < s (J+1) by omega)
    rcases Nat.eq_or_lt_of_le i2 with h1 | h1
    · refine ⟨i, Nat.pos_of_ne_zero fun h2 => ?_, by omega, h1.symm⟩
      rw [h2, h.s0] at h1; omega
    · rcases h.nb k1 (by omega) (h.two i (by omega) k h1 i3) hku with rfl | rfl
      · exact absurd (hPA (k-1) (by omega)) hu
      · exact absurd (hPA (k+1) (by omega)) hu
  obtain ⟨M, hM⟩ : ∃ M, M = (Icc 1 J).image fun i => s i - (n₀ - C.card) - 1 := ⟨_, rfl⟩
  have hD4 : 4 ≤ D := by omega
  obtain ⟨g, EA, l, q, hS, q1, q2⟩ := free_start R hxM (C := C) hxC hclC (hC ▸ hSP.child R) hc (k := t) (T := D) (X := X) (n₀ := n₀) (p := p) (H := Q-2*N) (N := N) hD he hb hW
    (by rw [hC, hSP.coef R]; exact hcop _ hdx.1 hdx.2) hn0 (by
      calc Kb t*(2*D+4+D) ≤ Kb t*(4*D) := Nat.mul_le_mul_left _ (by omega)
        _ = 4*Kb t*D := by ring
        _ ≤ X*D := Nat.mul_le_mul_right _ hX) (by have : 3*D ≤ X*D := Nat.mul_le_mul_right _ hX3
                                                  omega) M (by rw [hM]; exact card_image_le.trans (by rw [Nat.card_Icc]; omega))
    (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hM ▸ ha)
      obtain ⟨i1, i2⟩ := mem_Icc.1 hi
      obtain ⟨g1, g2⟩ := hstart i i1 i2
      constructor <;> omega) (fun a ha a' ha' hle => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hM ▸ ha); obtain ⟨j, hj, rfl⟩ := mem_image.1 (hM ▸ ha')
      obtain ⟨i1, i2⟩ := mem_Icc.1 hi; obtain ⟨j1, j2⟩ := mem_Icc.1 hj
      obtain ⟨g1, g2⟩ := hstart i i1 i2; obtain ⟨g3, g4⟩ := hstart j j1 j2
      rcases Nat.lt_or_ge i j with hij | hij
      · by_cases hall : ∀ k, i ≤ k → k < j → t*(s (k+1) - s k) ≤ D
        · obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j-i, by omega⟩
          obtain ⟨g5, g6⟩ := short_run m (fun k k1 k2 => (h.mono k (by omega)).le) hall
          have g7 : t*(s (i+m) - s i) ≤ t*D := g6.trans (Nat.mul_le_mul_right _ (by omega))
          have g8 := Nat.le_of_mul_le_mul_left g7 (by omega)
          left; omega
        · push_neg at hall
          obtain ⟨k, k1, k2, k3⟩ := hall
          have g5 := (hmid k (by omega) (by omega)).resolve_left (by omega)
          have g6 := h.s_le (show i ≤ k by omega) (by omega)
          have g7 := h.s_le (show k+1 ≤ j by omega) (by omega)
          right; omega
      · have := h.s_le hij (by omega); left; omega) (.inr (by omega))
    (by rw [Nat.cast_sub hNQ', hQ]; push_cast; rw [a1, hp, hN, ← hD]; push_cast; ring) (by push_cast; rw [a1, hp, hN, ← hD]; push_cast; ring) hE (w := P) rfl
    (fun k hk => wadj k (by omega)) (winj.mono fun k hk => Set.mem_Iic.2 (by have := Set.mem_Iic.1 hk; omega)) (fun k k1 k2 => wC k k1 (by omega))
    (fun u hu => by
      rw [← hT, ← hA]
      by_cases h1 : u = P 1
      · rw [h1]; exact hPA 1 (by omega)
      · rw [hA, hC]; exact mem_union_left _ (SP.mem.2 (.inr ⟨h1, hu⟩))) (hC ▸ hSP.nbrs)
    (fun k k1 k2 u hu hku => by
      rw [← hT, ← hA] at hu
      obtain ⟨i, i1, i2, rfl⟩ := hbr k k1 (by omega) u hu hku
      have := (hstart i i1 i2).1
      exact ⟨_, hM ▸ mem_image_of_mem _ (mem_Icc.2 ⟨i1, i2⟩), by omega⟩)
  rw [← hT, ← hA] at hS
  have hqb : q ≤ 2*N₀ + 2 := by
    have h1 : q*D ≤ n₀ + D := by exact_mod_cast q2
    refine Nat.le_of_mul_le_mul_right (h1.trans ?_) (show 0 < D by omega)
    have : (2*N₀+2)*D = 2*Y + 2*D := by rw [hY]; ring
    omega
  have hinjs : Set.InjOn (fun i => P (s i)) (Icc 1 J : Set ℕ) := fun i hi j hj hij => by
    obtain ⟨i1, i2⟩ := mem_Icc.1 (mem_coe.1 hi); obtain ⟨j1, j2⟩ := mem_Icc.1 (mem_coe.1 hj)
    have h1 := h.pi ((hstart i i1 i2).2.trans (by omega)) ((hstart j j1 j2).2.trans (by omega)) hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := h.s_lt h2 (by omega); omega
    · exact h2
    · have := h.s_lt h2 (by omega); omega
  refine ⟨N, q, l, A, g, EA, P T, hS, hNQ', by omega, q1, by omega, ⟨fun v hv => ?_, fun v hv u hu => ?_⟩, ⟨P 0, hPA 0 (Nat.zero_le _), R, fun v hv hvx => ?_⟩, ⟨(Icc 1 J).image fun i => P (s i), fun v hv => ?_, ?_, fun v hv => ?_⟩, ?_,
    fun k => P (T + k), rfl, fun i hi j hj hij => ?_, fun k hk => ⟨wadj (T+k) (by omega), fun h1 => ?_, h.two J hJ _ (by omega) (by omega), h.two J hJ _ (by omega) (by omega)⟩⟩
  · -- degrees
    rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rcases SP.mem.1 (hC ▸ h1) with ⟨_, _, rfl⟩ | ⟨_, h2⟩
      · exact hdx.2
      · exact h.near 0 (Nat.zero_le _) v (by rw [h.s0]; exact h2)
    · obtain ⟨i, i1, i2, i3⟩ := h.loc (show J + 1 ≤ t + 1 by omega) (show k < s (J+1) by omega)
      rcases Nat.eq_or_lt_of_le i2 with h1 | h1
      · rw [← h1]; exact (h.skel i (by omega)).2
      · rw [h.two i (by omega) k h1 i3]; exact hd2
  · rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rcases SP.mem.1 (hC ▸ h1) with ⟨_, _, rfl⟩ | ⟨_, h2⟩
      · exact h.near 0 (Nat.zero_le _) u (by rw [h.s0]; exact hu)
      · exact h.near2 0 (Nat.zero_le _) v u (by rw [h.s0]; exact h2) hu
    · exact h.nb_le hd2 (.inr (by omega)) hu
  · -- closed under parents
    rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rw [hA]; exact mem_union_left _ (hclC v h1 hvx)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [hup j (by omega)]; exact hPA j (by omega)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi
    exact hPA _ (by have := (hstart i i1 i2).2; omega)
  · rw [card_image_of_injOn hinjs, Nat.card_Icc]; omega
  · -- branches have a neighbour outside
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi
    obtain ⟨g1, g2⟩ := hstart i i1 i2
    refine ⟨fun e => by have := h.pi (by omega) (by omega) e; omega, ?_⟩
    obtain ⟨u, u1, u2, u3⟩ := h.side (k := s i) (by omega) (by omega) (h.skel i (by omega)).1
    refine ⟨u, fun huA => ?_, u1, h.near i (by omega) u u1, fun w hw => h.near2 i (by omega) u w u1 hw⟩
    have hpar : R.p (P (s i)) = P (s i - 1) := by have := hup (s i - 1) (by omega); rwa [show s i - 1 + 1 = s i by omega] at this
    have hpu : R.p u = P (s i) := (R.all u1).resolve_left fun h1 => u2 (h1.symm.trans hpar)
    rcases hAc u huA with h1 | ⟨k, k1, k2, rfl⟩
    · rcases SP.mem.1 (hC ▸ h1) with ⟨_, _, h2⟩ | ⟨_, h2⟩
      · rw [← h2, R.top] at hpu; have := h.pi (Nat.zero_le _) (by omega) hpu; omega
      · rw [R.first h2] at hpu; have := h.pi (Nat.zero_le _) (by omega) hpu; omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [hup j (by omega)] at hpu
      exact u3 (by rw [h.pi (by omega) (by omega) hpu])
  · -- number of contacts
    have h1 : (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u) ⊆ insert (P T) (C ∪ (Icc 1 J).image fun i => P (s i)) := fun v hv => by
      obtain ⟨h1, h0⟩ := mem_filter.1 hv
      rw [mem_insert, mem_union]
      rcases hAc v h1 with h2 | ⟨k, k1, k2, rfl⟩
      · exact .inr (.inl h2)
      · rcases Nat.eq_or_lt_of_le k2 with rfl | h3
        · exact .inl rfl
        · obtain ⟨i, i1, i2, rfl⟩ : ∃ i, 1 ≤ i ∧ i ≤ J ∧ k = s i := by
            rcases h0 with h0 | ⟨u, u1, u2⟩
            · obtain ⟨i, i1, i2, i3⟩ := h.loc (show J + 1 ≤ t + 1 by omega) (show k < s (J+1) by omega)
              have h4 : s i = k := (Nat.eq_or_lt_of_le i2).resolve_right fun h4 => h0 (h.two i (by omega) k h4 i3)
              exact ⟨i, Nat.pos_of_ne_zero fun h5 => by rw [h5, h.s0] at h4; omega, by omega, h4.symm⟩
            · exact hbr k k1 h3 u u1 u2
          exact .inr (.inr (mem_image.2 ⟨i, mem_Icc.2 ⟨i1, i2⟩, rfl⟩))
    have h2 := (card_le_card h1).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) 1))
    rw [Nat.card_Icc] at h2; omega
  · have := winj (Set.mem_Iic.2 (by have := Set.mem_Iic.1 hi; omega)) (Set.mem_Iic.2 (by have := Set.mem_Iic.1 hj; omega)) hij; omega
  · rcases hAc _ h1 with h2 | ⟨j, j1, j2, h2⟩
    · exact wC (T+(k+1)) (by omega) (by omega) h2
    · have := winj (Set.mem_Iic.2 (show T+(k+1) ≤ T+L₁ by omega)) (Set.mem_Iic.2 (show j ≤ T+L₁ by omega)) h2; omega

theorem Road.deg_le {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d) (hd2 : 2 ≤ d) {k : ℕ} (hk : k ≤ s t) : G.degree (P k) ≤ d := by
  obtain ⟨i, i1, i2, i3⟩ := h.loc (k := k) le_rfl (lt_of_le_of_lt hk (h.mono t le_rfl))
  rcases Nat.eq_or_lt_of_le i2 with h1 | h1
  · rw [← h1]; exact (h.skel i (by omega)).2
  · rw [h.two i (by omega) k h1 i3]; exact hd2

/-- **Backward start.** The tail runs back along the chain `i₀`, the core is the path over the next `r+1` chains. -/
theorem Road.backward (hG : G.IsTree) {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d) (hd2 : 2 ≤ d) {D Q : ℕ} {W e b E : ℤ} (hD : (D:ℤ) = 2*W+1) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W)
    (hQ : (n:ℤ) = D*Q + E) (hE : |E| ≤ 2*W+1) (hdD : d + 4 ≤ D) (hcop : ∀ v, G.degree v ≠ 2 → G.degree v ≤ d → IsCoprime ((G.degree v:ℤ) - 2) D) {X N₀ L₁ i₀ r Bm N₁ : ℕ} (hi : i₀ + r + 2 ≤ t)
    (hm : s (i₀+r+2) - s (i₀+1) ≤ Bm*D) (hX : 2*Kb 0 ≤ X) (hX3 : Bm + 3 ≤ X) (hN₀ : (7*(6*Kc (d+r+3)) + 6*X + 6)*(Bm+2) + 2 ≤ N₀) (hlen : s i₀ + ((2*N₀+2)*D + L₁) ≤ s (i₀+1))
    (hN₁ : 2*N₀ + d + r + 8 ≤ N₁) (hNQ : 2*N₁ ≤ Q) : StartOK G r d X N₁ L₁ Q W e b := by
  obtain ⟨n₀, a1, a2, a3, a4⟩ := first_order (N₀ := N₀) hD he (by omega) hE (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N₀*D := ⟨_, rfl⟩
  rw [← hY] at a3 a4
  have hbig : (2*N₀+2)*D = 2*Y + 2*D := by rw [hY]; ring
  rw [hbig] at hlen
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s (i₀+1) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = s (i₀+r+2) - σ := ⟨_, rfl⟩
  have hσm : σ + m = s (i₀+r+2) := by have := h.s_le (show i₀+1 ≤ i₀+r+2 by omega) (by omega); omega
  have hmt : s (i₀+r+2) ≤ s t := h.s_le hi (by omega)
  have htt : s t < s (t+1) := h.mono t le_rfl
  rw [← hσ] at hlen hm
  rw [← hmd] at hm
  -- the core
  have hSP : SP G (P σ) (fun k => P (σ + k)) m (P (σ-1)) := ⟨rfl, fun k hk => h.adj (σ+k) (by omega), fun i hi' j hj e => by
      have h1 := Set.mem_Iic.1 hi'; have h2 := Set.mem_Iic.1 hj; have := h.pi (by omega) (by omega) e; omega,
    by have := h.adj (σ-1) (by omega); rw [show σ-1+1 = σ by omega] at this; exact this.symm, fun k hk e => by have := h.pi (by omega) (by omega) e; omega⟩
  obtain ⟨R⟩ := Prune.rooted hG (P σ)
  have hdx : G.degree (P σ) ≠ 2 ∧ G.degree (P σ) ≤ d := hσ ▸ h.skel (i₀+1) (by omega)
  obtain ⟨C, hC⟩ : ∃ C, C = spC G (P σ) (fun k => P (σ + k)) m (P (σ-1)) := ⟨_, rfl⟩
  have hCd : C.card ≤ m + d := by have := hSP.card_le; rw [← hC] at this; omega
  have hxC : P σ ∈ C := hC ▸ hSP.root
  obtain ⟨Mk, hMk⟩ : ∃ Mk, Mk = spM G (P σ) (fun k => P (σ + k)) m := ⟨_, rfl⟩
  have hxM : P σ ∈ Mk := hMk ▸ .inr (.inl rfl)
  have hsk : ((range (m+1)).filter fun k => G.degree (P (σ + k)) ≠ 2).card ≤ r + 2 := by
    have h1 : ((range (m+1)).filter fun k => G.degree (P (σ + k)) ≠ 2) ⊆ (Icc (i₀+1) (i₀+r+2)).image fun i => s i - σ := fun k hk => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hk
      have h1 := mem_range.1 h1
      rw [mem_image]
      rcases Nat.eq_or_lt_of_le (show σ + k ≤ s (i₀+r+2) by omega) with h3 | h3
      · exact ⟨i₀+r+2, mem_Icc.2 ⟨by omega, le_rfl⟩, by omega⟩
      · obtain ⟨i, i1, i2, i3⟩ := h.loc (by omega) h3
        have h4 : s i = σ + k := (Nat.eq_or_lt_of_le i2).resolve_right fun h4 => h2 (h.two i (by omega) _ h4 i3)
        refine ⟨i, mem_Icc.2 ⟨Nat.lt_of_not_le fun h5 => ?_, by omega⟩, by omega⟩
        have := h.s_le h5 (by omega); omega
    exact (card_le_card h1).trans (card_image_le.trans (by rw [Nat.card_Icc]; omega))
  have hmarks : (C.filter (· ∈ Mk)).card ≤ d + r + 3 := by
    have h1 : (C.filter (· ∈ Mk)).card ≤ G.degree (P σ) + ((range (m+1)).filter fun k => G.degree (P (σ + k)) ≠ 2).card + 1 := by rw [hC, hMk]; exact hSP.marks
    omega
  obtain ⟨c, hc, hcd⟩ : ∃ c, (C.filter (· ∈ Mk)).card = c + 1 ∧ c ≤ d + r + 3 := by
    have h3 : 0 < (C.filter (· ∈ Mk)).card := card_pos.2 ⟨P σ, mem_filter.2 ⟨hxC, hxM⟩⟩
    exact ⟨_, (Nat.succ_pred_eq_of_pos h3).symm, by simp only [Nat.pred_eq_sub_one]; omega⟩
  have hBD : (Bm+2)*D = Bm*D + 2*D := by ring
  have hn0 : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ n₀ := by
    have h1 : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ (7*(6*Kc (d+r+3))+6*X+6)*((Bm+2)*D) := Nat.mul_le_mul (by have := Kc_mono hcd; omega) (by omega)
    have h2 : ((7*(6*Kc (d+r+3))+6*X+6)*(Bm+2) + 2)*D ≤ Y := hY ▸ Nat.mul_le_mul_right _ hN₀
    have h3 : ((7*(6*Kc (d+r+3))+6*X+6)*(Bm+2) + 2)*D = (7*(6*Kc (d+r+3))+6*X+6)*((Bm+2)*D) + 2*D := by ring
    rw [h3] at h2; clear * - h1 h2 a4; omega
  have hn0' : 6*(C.card + D) ≤ n₀ := (Nat.mul_le_mul_right _ (by omega)).trans hn0
  obtain ⟨T, hT⟩ : ∃ T, T = n₀ + 2*0 - C.card := ⟨_, rfl⟩
  have hTl : s i₀ + (T + L₁) < σ := by omega
  obtain ⟨A, hA⟩ : ∃ A, A = C ∪ (range T).image fun k => P (σ - (k+1)) := ⟨_, rfl⟩
  have hPA : ∀ k ≤ T, P (σ - k) ∈ A := fun k hk => by
    rw [hA]
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · exact mem_union_left _ hxC
    · exact mem_union_right _ (mem_image.2 ⟨k-1, mem_range.2 (by omega), by rw [show k-1+1 = k by omega]⟩)
  have hAc : ∀ v ∈ A, v ∈ C ∨ ∃ k, 1 ≤ k ∧ k ≤ T ∧ v = P (σ - k) := fun v hv => by
    rw [hA] at hv
    rcases mem_union.1 hv with h1 | h1
    · exact .inl h1
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 h1; exact .inr ⟨k+1, by omega, mem_range.1 hk, rfl⟩
  have wadj : ∀ k < T + L₁, G.Adj (P (σ - k)) (P (σ - (k+1))) := fun k hk => by
    have := h.adj (σ-(k+1)) (by omega); rw [show σ-(k+1)+1 = σ-k by omega] at this; exact this.symm
  have winj : Set.InjOn (fun k => P (σ - k)) (Set.Iic (T + L₁)) := fun i hi' j hj e => by
    have h1 := Set.mem_Iic.1 hi'; have h2 := Set.mem_Iic.1 hj; have := h.pi (by omega) (by omega) e; omega
  have wC : ∀ k, 1 ≤ k → k ≤ T + L₁ → P (σ - k) ∉ C := hC ▸ hSP.tail R (w := fun k => P (σ - k)) rfl rfl wadj winj
  have hup : ∀ k < T + L₁, R.p (P (σ - (k+1))) = P (σ - k) := tail_up R (w := fun k => P (σ - k)) rfl wadj winj
  have hclC : ∀ v ∈ C, v ≠ P σ → R.p v ∈ C := hC ▸ hSP.closed R
  have hbr : ∀ k, 1 ≤ k → k < T → ∀ u ∉ A, ¬ G.Adj (P (σ - k)) u := fun k k1 k2 u hu hku => by
    rcases h.nb (k := σ-k) (by omega) (by omega) (h.two i₀ (by omega) _ (by omega) (by omega)) hku with rfl | rfl
    · exact hu (by have := hPA (k+1) (by omega); rwa [show σ-(k+1) = σ-k-1 by omega] at this)
    · exact hu (by have := hPA (k-1) (by omega); rwa [show σ-(k-1) = σ-k+1 by omega] at this)
  have hNQ' : 2*N₀ ≤ Q := by omega
  obtain ⟨g, EA, l, q, hS, q1, q2⟩ := free_start R hxM (C := C) hxC hclC (by rw [hC, hMk]; exact hSP.child R) hc (k := 0) (T := 0) (X := X) (n₀ := n₀) (p := 0) (H := Q-2*N₀) (N := N₀) hD he hb hW
    (by rw [hC, hSP.coef R]; exact hcop _ hdx.1 hdx.2) hn0 (by
      calc Kb 0*(2*0+4+D) ≤ Kb 0*(2*D) := Nat.mul_le_mul_left _ (by omega)
        _ = 2*Kb 0*D := by ring
        _ ≤ X*D := Nat.mul_le_mul_right _ hX) (by have h1 : (Bm+3)*D ≤ X*D := Nat.mul_le_mul_right _ hX3
                                                  have h2 : (Bm+3)*D = Bm*D + 3*D := by ring
                                                  omega) ∅ le_rfl (fun a ha => absurd ha (not_mem_empty a)) (fun a ha => absurd ha (not_mem_empty a)) (.inl rfl)
    (by rw [Nat.cast_sub hNQ', hQ]; push_cast; rw [a1, ← hD]; ring) (by push_cast; rw [a1, ← hD]; ring) hE (w := fun k => P (σ - k)) rfl
    (fun k hk => wadj k (by omega)) (winj.mono fun k hk => Set.mem_Iic.2 (by have := Set.mem_Iic.1 hk; omega)) (fun k k1 k2 => wC k k1 (by omega))
    (fun u hu => by
      rw [← hT, ← hA]
      by_cases h1 : u = P (σ-1)
      · rw [h1]; exact hPA 1 (by omega)
      · rw [hA, hC]; exact mem_union_left _ (SP.mem.2 (.inr ⟨h1, hu⟩))) (by rw [hC, hMk]; exact hSP.nbrs)
    (fun k k1 k2 u hu hku => by rw [← hT, ← hA] at hu; exact absurd hku (hbr k k1 (by omega) u hu))
  rw [← hT, ← hA] at hS
  have hqb : q ≤ 2*N₀ + 2 := by
    have h1 : q*D ≤ n₀ + D := by exact_mod_cast q2
    refine Nat.le_of_mul_le_mul_right (h1.trans ?_) (show 0 < D by omega)
    omega
  have hbd : ∀ i, i₀ + 2 ≤ i → i ≤ i₀ + r + 1 → σ < s i ∧ s i < s (i₀+r+2) := fun i i1 i2 => ⟨hσ ▸ h.s_lt (by omega) (by omega), h.s_lt (by omega) (by omega)⟩
  have hinjs : Set.InjOn (fun i => P (s i)) (Icc (i₀+2) (i₀+r+1) : Set ℕ) := fun i hi' j hj hij => by
    obtain ⟨i1, i2⟩ := mem_Icc.1 (mem_coe.1 hi'); obtain ⟨j1, j2⟩ := mem_Icc.1 (mem_coe.1 hj)
    have g1 := hbd i i1 i2; have g2 := hbd j j1 j2
    have h1 := h.pi (by omega) (by omega) hij
    rcases lt_trichotomy i j with h2 | h2 | h2
    · have := h.s_lt h2 (by omega); omega
    · exact h2
    · have := h.s_lt h2 (by omega); omega
  refine ⟨N₀, q, l, A, g, EA, P (σ - T), hS, hNQ', by omega, q1, by omega, ⟨fun v hv => ?_, fun v hv u hu => ?_⟩, ⟨P σ, hPA 0 (Nat.zero_le _), R, fun v hv hvx => ?_⟩, ⟨(Icc (i₀+2) (i₀+r+1)).image fun i => P (s i), fun v hv => ?_, ?_, fun v hv => ?_⟩, ?_,
    fun k => P (σ - (T + k)), rfl, fun i hi' j hj hij => ?_, fun k hk => ⟨wadj (T+k) (by omega), fun h1 => ?_, h.two i₀ (by omega) _ (by omega) (by omega), h.two i₀ (by omega) _ (by omega) (by omega)⟩⟩
  · rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rcases SP.mem.1 (hC ▸ h1) with ⟨k, hk, rfl⟩ | ⟨_, h2⟩
      · exact h.deg_le hd2 (by omega)
      · exact h.near (i₀+1) (by omega) v (by rw [← hσ]; exact h2)
    · exact h.deg_le hd2 (by omega)
  · rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rcases SP.mem.1 (hC ▸ h1) with ⟨k, hk, rfl⟩ | ⟨_, h2⟩
      · exact h.nb_le hd2 (.inl (by omega)) hu
      · exact h.near2 (i₀+1) (by omega) v u (by rw [← hσ]; exact h2) hu
    · exact h.nb_le hd2 (.inl (by omega)) hu
  · rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rw [hA]; exact mem_union_left _ (hclC v h1 hvx)
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [hup j (by omega)]; exact hPA j (by omega)
  · obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi'
    have g1 := hbd i i1 i2
    rw [hA, hC]; exact mem_union_left _ (SP.mem.2 (.inl ⟨s i - σ, by omega, by rw [show σ + (s i - σ) = s i by omega]⟩))
  · rw [card_image_of_injOn hinjs, Nat.card_Icc]; omega
  · obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
    obtain ⟨i1, i2⟩ := mem_Icc.1 hi'
    have g1 := hbd i i1 i2
    refine ⟨fun e => by have := h.pi (by omega) (by omega) e; omega, ?_⟩
    obtain ⟨u, u1, u2, u3⟩ := h.side (k := s i) (by omega) (by omega) (h.skel i (by omega)).1
    refine ⟨u, fun huA => ?_, u1, h.near i (by omega) u u1, fun w hw => h.near2 i (by omega) u w u1 hw⟩
    have hpar : R.p (P (s i)) = P (s i - 1) := by
      have h1 : R.p (P (σ + (s i - 1 - σ + 1))) = P (σ + (s i - 1 - σ)) := hSP.up R (k := s i - 1 - σ) (by omega)
      rwa [show σ + (s i - 1 - σ + 1) = s i by omega, show σ + (s i - 1 - σ) = s i - 1 by omega] at h1
    have hpu : R.p u = P (s i) := (R.all u1).resolve_left fun h1 => u2 (h1.symm.trans hpar)
    rcases hAc u huA with h1 | ⟨k, k1, k2, rfl⟩
    · rcases SP.mem.1 (hC ▸ h1) with ⟨j, hj, rfl⟩ | ⟨_, h2⟩
      · rcases Nat.eq_zero_or_pos j with rfl | j0
        · rw [show P (σ + 0) = P σ from rfl, R.top] at hpu; have := h.pi (by omega) (by omega) hpu; omega
        · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j-1, by omega⟩
          have h2 : R.p (P (σ + (j+1))) = P (σ + j) := hSP.up R (by omega)
          rw [h2] at hpu
          have := h.pi (by omega) (by omega) hpu
          exact u3 (by rw [← this]; rfl)
      · rw [R.first h2] at hpu; have := h.pi (by omega) (by omega) hpu; omega
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [hup j (by omega)] at hpu; have := h.pi (by omega) (by omega) hpu; omega
  · have h1 : (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u) ⊆ insert (P (σ - T)) (C.filter (· ∈ Mk)) := fun v hv => by
      obtain ⟨h1, h0⟩ := mem_filter.1 hv
      rw [mem_insert]
      rcases hAc v h1 with h2 | ⟨k, k1, k2, rfl⟩
      · refine .inr (mem_filter.2 ⟨h2, Classical.byContradiction fun h3 => ?_⟩)
        obtain ⟨u, u1, u2⟩ := h0.resolve_left fun h4 => h3 (hMk ▸ .inl h4)
        refine u1 ?_
        rw [hA, hC]; rw [hC] at h2; rw [hMk] at h3; exact mem_union_left _ (hSP.nbrs v h2 h3 u u2)
      · rcases Nat.eq_or_lt_of_le k2 with rfl | h3
        · exact .inl rfl
        · rcases h0 with h0 | ⟨u, u1, u2⟩
          · exact absurd (h.two i₀ (by omega) _ (by omega) (by omega)) h0
          · exact absurd u2 (hbr k k1 h3 u u1)
    have h2 := (card_le_card h1).trans (card_insert_le _ _)
    omega
  · have := winj (Set.mem_Iic.2 (by have := Set.mem_Iic.1 hi'; omega)) (Set.mem_Iic.2 (by have := Set.mem_Iic.1 hj; omega)) hij; omega
  · rcases hAc _ h1 with h2 | ⟨j, j1, j2, h2⟩
    · exact wC (T+(k+1)) (by omega) (by omega) h2
    · have := winj (Set.mem_Iic.2 (show T+(k+1) ≤ T+L₁ by omega)) (Set.mem_Iic.2 (show j ≤ T+L₁ by omega)) h2; omega

end LargeTrees.LongChains
