import LargeTrees.LongChains.Start.RoadToStart
import LargeTrees.LongChains.Start.Shifted

/-!
# Classes 3/4: the common form of all starts, and the start near a vertex of large degree
(Younso, `general_asymptotic.tex` §1, `integrable_skeleton_degrees.tex` §3)

`StartG`: the start read by the quotient step. It has `U` ordinary spikes on one side, at monotone depths `p i ≥ X`. `StartX`: all spikes at one
vertex `x`, whose side `τ` is known. `Road.shifted`: a long chain at position `i₀` of a road which ends at a vertex with `2k + U` further neighbours; the
parity of the number `K` of arms decides the side.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The start read by the quotient step. `Δ` bounds the degrees of assigned skeleton vertices other than one vertex `x` and of the `U` spikes. -/
def StartG (G : SimpleGraph (Fin n)) (U X N₁ L₁ Q Δ : ℕ) (W e b : ℤ) : Prop :=
  ∃ (N q : ℕ) (l : ℤ) (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (a₀ : Fin n), StartT G (Q-2*N) N q W e b l A g EA a₀ ∧ 2*N ≤ Q ∧ N ≤ N₁ ∧ X ≤ q ∧ q ≤ N₁ ∧
    (∃ x ∈ A, ∃ R : Prune.Rooted G x, ∀ v ∈ A, v ≠ x → R.p v ∈ A) ∧
    (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁ ∧
    (∃ (σ : Bool) (y sp : Fin U → Fin n) (p : Fin U → ℕ), Function.Injective sp ∧ Monotone p ∧ (∀ i, y i ∈ A ∧ y i ≠ a₀ ∧ sp i ∉ A ∧ G.Adj (y i) (sp i) ∧ X ≤ p i ∧
        g (y i) = l + ((2*W+1)*(if σ then ((Q-2*N : ℕ) : ℤ) + p i else -1 - p i) + e + W/2 + b)) ∧
      ∃ x, ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v + ∑ i, G.degree (sp i) ≤ Δ) ∧
    ∃ w' : ℕ → Fin n, w' 0 = a₀ ∧ Set.InjOn w' (Set.Iic L₁) ∧ ∀ k < L₁, G.Adj (w' k) (w' (k+1)) ∧ w' (k+1) ∉ A ∧ G.degree (w' (k+1)) = 2 ∧ G.degree (w' k) = 2

/-- The start with all its spikes at one vertex `x`. `τ`: `x` lies on the high side. -/
def StartX (G : SimpleGraph (Fin n)) (x : Fin n) (τ : Bool) (U X N₁ L₁ Q Δ : ℕ) (W e b : ℤ) : Prop :=
  ∃ (N q : ℕ) (l : ℤ) (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (a₀ : Fin n), StartT G (Q-2*N) N q W e b l A g EA a₀ ∧ 2*N ≤ Q ∧ N ≤ N₁ ∧ X ≤ q ∧ q ≤ N₁ ∧
    (∃ x ∈ A, ∃ R : Prune.Rooted G x, ∀ v ∈ A, v ≠ x → R.p v ∈ A) ∧
    (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁ ∧
    (∃ (sp : Fin U → Fin n) (p : ℕ), Function.Injective sp ∧ (x ∈ A ∧ x ≠ a₀ ∧ X ≤ p ∧ g x = l + ((2*W+1)*(if τ then ((Q-2*N : ℕ) : ℤ) + p else -1 - p) + e + W/2 + b)) ∧ (∀ i, sp i ∉ A ∧ G.Adj x (sp i)) ∧
      ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v + ∑ i, G.degree (sp i) ≤ Δ) ∧
    ∃ w' : ℕ → Fin n, w' 0 = a₀ ∧ Set.InjOn w' (Set.Iic L₁) ∧ ∀ k < L₁, G.Adj (w' k) (w' (k+1)) ∧ w' (k+1) ∉ A ∧ G.degree (w' (k+1)) = 2 ∧ G.degree (w' k) = 2

theorem StartX.mono {x : Fin n} {τ : Bool} {U X X' N₁ L₁ Q Δ : ℕ} {W e b : ℤ} (hX : X' ≤ X) : StartX G x τ U X N₁ L₁ Q Δ W e b → StartX G x τ U X' N₁ L₁ Q Δ W e b := by
  rintro ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, h6, h7, ⟨sp, p, k1, ⟨k2, k3, k4, k5⟩, k6⟩, h8⟩
  exact ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, hX.trans h4, h5, h6, h7, ⟨sp, p, k1, ⟨k2, k3, hX.trans k4, k5⟩, k6⟩, h8⟩

/-- **Shifted start.** -/
theorem Road.shifted (hG : G.IsTree) {P : ℕ → Fin n} {s : ℕ → ℕ} {t d : ℕ} (h : Road G P s t d) {D Q K U : ℕ} {W e b E κ : ℤ} {τ : Bool} (hD : (D:ℤ) = 2*W+1) (h8 : (8:ℤ) ∣ W) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W)
    (hQ : (n:ℤ) = D*Q + E) (hE : |E| ≤ 2*W+1) (hcong : (D:ℤ) ∣ E - 2*e + κ + κ^2 + 4*κ*b) (hKE : (τ = true ∧ κ = K ∧ E % 2 = K % 2) ∨ (τ = false ∧ κ = 1 - K ∧ ¬ E % 2 = K % 2)) {Z Z' : Finset (Fin n)} (hZ : ∀ z ∈ Z ∪ Z', G.Adj (P (s (t+1))) z ∧ z ≠ P (s (t+1) - 1)) (hZZ : Disjoint Z Z')
    (hZk : Z.card = K) (hZU : Z'.card = U) {X N₀ L₁ i₀ Bm N₁ Δ : ℕ} (hi : i₀ ≤ t) (hm : s (t+1) - s (i₀+1) + K + 1 ≤ Bm*D) (hX3 : Bm + 2 ≤ X) (hN₀ : (7*(6*Kc (t+K)) + 6*X + 6)*(Bm+1) + 2 ≤ N₀)
    (hlen : s i₀ + ((2*N₀+2)*D + L₁) ≤ s (i₀+1)) (hN₁ : 2*N₀ + t + K + 4 ≤ N₁) (hNQ : 2*N₁ ≤ Q)
    (hΔ : ∑ i ∈ Icc 1 t, G.degree (P (s i)) + ∑ z ∈ Z ∪ Z', G.degree z ≤ Δ) : StartX G (P (s (t+1))) τ U X N₁ L₁ Q Δ W e b := by
  obtain ⟨n₀, a1, a2, a3, a4⟩ := first_order (N₀ := N₀) hD he (by omega) hE (by omega)
  obtain ⟨Y, hY⟩ : ∃ Y, Y = N₀*D := ⟨_, rfl⟩
  rw [← hY] at a3 a4
  have hbig : (2*N₀+2)*D = 2*Y + 2*D := by rw [hY]; ring
  rw [hbig] at hlen
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s (i₀+1) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = s (t+1) := ⟨_, rfl⟩
  have hσS : σ ≤ S := by rw [hσ, hS]; exact h.s_le (by omega) le_rfl
  obtain ⟨L, hL⟩ : ∃ L, S = σ + L := ⟨S - σ, by omega⟩
  rw [← hσ] at hlen hm
  rw [← hS] at hm hZ ⊢
  have pinj : ∀ {i j}, i ≤ S → j ≤ S → P i = P j → i = j := fun hi hj e => h.pi (hS ▸ hi) (hS ▸ hj) e
  obtain ⟨R⟩ := Prune.rooted hG (P σ)
  have hup1 : ∀ j < L, R.p (P (σ + (j+1))) = P (σ + j) := tail_up R (w := fun j => P (σ + j)) rfl (fun j hj => h.adj (σ+j) (by omega)) fun i hi' j hj e => by
    have h1 := Set.mem_Iic.1 hi'; have h2 := Set.mem_Iic.1 hj; have := pinj (by omega) (by omega) e; omega
  have hit : ∀ i ≤ L, R.p^[i] (P S) = P (S - i) := fun i => by
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi'; rw [Function.iterate_succ_apply', ih (by omega), show S - i = σ + (L-i-1+1) by omega, hup1 _ (by omega), show S-(i+1) = σ + (L-i-1) by omega]
  have hZp : ∀ z ∈ Z ∪ Z', z ≠ P σ ∧ R.p z = P S := fun z hz => by
    obtain ⟨g1, g2⟩ := hZ z hz
    have hp : R.p z = P S := by
      rcases Nat.eq_zero_or_pos L with h0 | h0
      · have h1 : S = σ := by omega
        rw [h1] at g1 ⊢; exact R.first g1
      · refine (R.all g1).resolve_left fun h1 => g2 ?_
        have h2 := hup1 (L-1) (by omega)
        rw [show σ + (L-1+1) = S by omega, show σ+(L-1) = S-1 by omega] at h2
        exact h1.symm.trans h2
    refine ⟨fun h1 => ?_, hp⟩
    rw [h1, R.top] at hp
    have h2 := pinj hσS le_rfl hp
    rw [h1, h2] at g1; exact G.loopless _ g1
  obtain ⟨C, hC⟩ : ∃ C, C = (range (L+1)).image (fun i => R.p^[i] (P S)) ∪ Z := ⟨_, rfl⟩
  have hmC : ∀ v, v ∈ C ↔ (∃ i ≤ L, v = P (σ + i)) ∨ v ∈ Z := fun v => by
    rw [hC, mem_union, mem_image]
    refine or_congr ⟨fun ⟨i, g1, g2⟩ => ?_, fun ⟨i, g1, g2⟩ => ?_⟩ Iff.rfl
    · have g1 := mem_range.1 g1
      exact ⟨L - i, by omega, by rw [← g2, hit i (by omega), show S - i = σ + (L-i) by omega]⟩
    · exact ⟨L - i, mem_range.2 (by omega), by rw [hit _ (by omega), g2, show S - (L-i) = σ + i by omega]⟩
  have hCd : C.card ≤ L + 1 + K := by
    have g1 := card_union_le ((range (L+1)).image (fun i => R.p^[i] (P S))) Z
    have g2 := card_image_le (s := range (L+1)) (f := fun i => R.p^[i] (P S))
    rw [card_range] at g2; rw [hC]; omega
  obtain ⟨Mk, hMk⟩ : ∃ Mk : Set (Fin n), Mk = {v | G.degree v ≠ 2 ∨ v = P σ ∨ v = P S ∨ v ∈ Z} := ⟨_, rfl⟩
  have hskel : ∀ i ≤ L, G.degree (P (σ + i)) ≠ 2 ∨ i = 0 ∨ i = L → ∃ j ∈ Icc (i₀+1) (t+1), P (σ + i) = P (s j) := fun i hi' g => by
    rcases Nat.eq_or_lt_of_le hi' with g1 | g1
    · exact ⟨t+1, mem_Icc.2 ⟨by omega, le_rfl⟩, by rw [← hS, hL, g1]⟩
    · rcases Nat.eq_zero_or_pos i with rfl | g2
      · exact ⟨i₀+1, mem_Icc.2 ⟨le_rfl, by omega⟩, by rw [← hσ]; rfl⟩
      · obtain ⟨j, j1, j2, j3⟩ := h.loc le_rfl (show σ + i < s (t+1) by omega)
        have h4 : s j = σ + i := (Nat.eq_or_lt_of_le j2).resolve_right fun h4 => (g.resolve_right (by omega)) (h.two j (by omega) _ h4 j3)
        refine ⟨j, mem_Icc.2 ⟨Nat.lt_of_not_le fun h5 => ?_, by omega⟩, by rw [h4]⟩
        have := h.s_le h5 (by omega); omega
  have hmarks : (C.filter (· ∈ Mk)).card ≤ t + 1 + K := by
    have h1 : C.filter (· ∈ Mk) ⊆ (Icc (i₀+1) (t+1)).image (fun j => P (s j)) ∪ Z := fun v hv => by
      obtain ⟨g1, g2⟩ := mem_filter.1 hv
      rw [mem_union, mem_image]
      rcases (hmC v).1 g1 with ⟨i, i1, rfl⟩ | g3
      · rw [hMk] at g2
        rcases g2 with g2 | g2 | g2 | g2
        · obtain ⟨j, j1, j2⟩ := hskel i i1 (.inl g2); exact .inl ⟨j, j1, j2.symm⟩
        · obtain ⟨j, j1, j2⟩ := hskel i i1 (.inr (.inl (by have := pinj (by omega) (by omega) g2; omega))); exact .inl ⟨j, j1, j2.symm⟩
        · obtain ⟨j, j1, j2⟩ := hskel i i1 (.inr (.inr (by have := pinj (by omega) (by omega) g2; omega))); exact .inl ⟨j, j1, j2.symm⟩
        · exact .inr g2
      · exact .inr g3
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans (Nat.add_le_add_right card_image_le _))
    rw [Nat.card_Icc] at h2; omega
  have hσM : P σ ∈ Mk := hMk ▸ .inr (.inl rfl)
  have hSM : P S ∈ Mk := hMk ▸ .inr (.inr (.inl rfl))
  have hσC : P σ ∈ C := (hmC _).2 (.inl ⟨0, Nat.zero_le _, rfl⟩)
  have hSC : P S ∈ C := (hmC _).2 (.inl ⟨L, le_rfl, by rw [hL]⟩)
  obtain ⟨c, hc, hcd⟩ : ∃ c, (C.filter (· ∈ Mk)).card = c + 1 ∧ c ≤ t + K := by
    have h3 : 0 < (C.filter (· ∈ Mk)).card := card_pos.2 ⟨P σ, mem_filter.2 ⟨hσC, hσM⟩⟩
    exact ⟨_, (Nat.succ_pred_eq_of_pos h3).symm, by simp only [Nat.pred_eq_sub_one]; omega⟩
  have hn0 : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ n₀ := by
    have h0 : (Bm+1)*D = Bm*D + D := by ring
    have h1 : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ (7*(6*Kc (t+K))+6*X+6)*((Bm+1)*D) := Nat.mul_le_mul (by have := Kc_mono hcd; omega) (by omega)
    have h2 : ((7*(6*Kc (t+K))+6*X+6)*(Bm+1) + 2)*D ≤ Y := hY ▸ Nat.mul_le_mul_right _ hN₀
    have h3 : ((7*(6*Kc (t+K))+6*X+6)*(Bm+1) + 2)*D = (7*(6*Kc (t+K))+6*X+6)*((Bm+1)*D) + 2*D := by ring
    rw [h3] at h2; clear * - h1 h2 a4; omega
  have hn0' : 6*(C.card + D) ≤ n₀ := (Nat.mul_le_mul_right _ (by omega)).trans hn0
  obtain ⟨T, hT⟩ : ∃ T, T = n₀ - C.card := ⟨_, rfl⟩
  have hTl : s i₀ + (T + L₁) < σ := by omega
  obtain ⟨A, hA⟩ : ∃ A, A = C ∪ (range T).image fun k => P (σ - (k+1)) := ⟨_, rfl⟩
  have hPA : ∀ k ≤ T, P (σ - k) ∈ A := fun k hk => by
    rw [hA]
    rcases Nat.eq_zero_or_pos k with rfl | h1
    · exact mem_union_left _ hσC
    · exact mem_union_right _ (mem_image.2 ⟨k-1, mem_range.2 (by omega), by rw [show k-1+1 = k by omega]⟩)
  have hAc : ∀ v ∈ A, v ∈ C ∨ ∃ k, 1 ≤ k ∧ k ≤ T ∧ v = P (σ - k) := fun v hv => by
    rw [hA] at hv
    rcases mem_union.1 hv with h1 | h1
    · exact .inl h1
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 h1; exact .inr ⟨k+1, by omega, mem_range.1 hk, rfl⟩
  have wadj : ∀ k < T + L₁, G.Adj (P (σ - k)) (P (σ - (k+1))) := fun k hk => by
    have := h.adj (σ-(k+1)) (by omega); rw [show σ-(k+1)+1 = σ-k by omega] at this; exact this.symm
  have winj : Set.InjOn (fun k => P (σ - k)) (Set.Iic (T + L₁)) := fun i hi' j hj e => by
    have h1 := Set.mem_Iic.1 hi'; have h2 := Set.mem_Iic.1 hj; have := pinj (by omega) (by omega) e; omega
  have hup : ∀ k < T + L₁, R.p (P (σ - (k+1))) = P (σ - k) := tail_up R (w := fun k => P (σ - k)) rfl wadj winj
  -- neighbours of `x` chosen as arms or spikes are not on the tail
  have hZw : ∀ z ∈ Z ∪ Z', ∀ k, k ≤ T + L₁ → z ≠ P (σ - k) := fun z hz k k2 g => by
    obtain ⟨g1, g2⟩ := hZp z hz
    rcases Nat.eq_zero_or_pos k with rfl | k1
    · exact g1 g
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [g, hup j (by omega)] at g2
      have g3 := pinj (by omega) le_rfl g2
      exact (hZ z hz).2 (by rw [g, show σ - (j+1) = S - 1 by omega])
  have hZl : ∀ z ∈ Z ∪ Z', ∀ i ≤ L, z ≠ P (σ + i) := fun z hz i i2 g => by
    obtain ⟨g1, g2⟩ := hZp z hz
    rcases Nat.eq_zero_or_pos i with rfl | k1
    · exact g1 g
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      rw [g, hup1 j (by omega)] at g2
      have g3 := pinj (by omega) le_rfl g2; omega
  have wC : ∀ k, 1 ≤ k → k ≤ T + L₁ → P (σ - k) ∉ C := fun k k1 k2 g => by
    rcases (hmC _).1 g with ⟨i, i1, i2⟩ | g
    · have := pinj (by omega) (by omega) i2; omega
    · exact hZw _ (mem_union_left _ g) k k2 rfl
  have hun : ∀ v ∈ C, v ∉ Mk → ∀ u, G.Adj v u → u ∈ C := fun v hv hvM u hu => by
    have h1 : ¬ (G.degree v ≠ 2 ∨ v = P σ ∨ v = P S ∨ v ∈ Z) := by rw [hMk] at hvM; exact hvM
    push_neg at h1
    rcases (hmC v).1 hv with ⟨i, i1, rfl⟩ | g
    · have i2 : i ≠ 0 := fun g => h1.2.1 (by rw [g]; rfl)
      have i3 : i ≠ L := fun g => h1.2.2.1 (by rw [g, hL])
      rcases h.nb (k := σ+i) (by omega) (by omega) h1.1 hu with rfl | rfl
      · exact (hmC _).2 (.inl ⟨i-1, by omega, by rw [show σ+i-1 = σ+(i-1) by omega]⟩)
      · exact (hmC _).2 (.inl ⟨i+1, by omega, rfl⟩)
    · exact absurd g h1.2.2.2
  have hbr : ∀ k, 1 ≤ k → k < T → ∀ u ∉ A, ¬ G.Adj (P (σ - k)) u := fun k k1 k2 u hu hku => by
    rcases h.nb (k := σ-k) (by omega) (by omega) (h.two i₀ (by omega) _ (by omega) (by omega)) hku with rfl | rfl
    · exact hu (by have := hPA (k+1) (by omega); rwa [show σ-(k+1) = σ-k-1 by omega] at this)
    · exact hu (by have := hPA (k-1) (by omega); rwa [show σ-(k-1) = σ-k+1 by omega] at this)
  have hNQ' : 2*N₀ ≤ Q := by omega
  obtain ⟨g, EA, l, q, hSt, q1, q2, γ, x1, x2⟩ := shift_start R hσM (x := P S) (L := L) (K := K) (Z := Z) (C := C) (by rw [hit L le_rfl, show S - L = σ by omega])
    (fun i hi' g => by rw [hit i hi'.le] at g; have := pinj (by omega) (by omega) g; omega) (fun z hz => hZp z (mem_union_left _ hz)) (fun z hz => hMk ▸ .inr (.inr (.inr hz))) hSM hZk hC hc
    (X := X) (n₀ := n₀) (H := Q-2*N₀) (N := N₀) hD h8 he hb hW hcong (by rcases hKE with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩; exacts [.inl ⟨h1, by omega⟩, .inr ⟨h1, by omega⟩]) hn0 (by
      have h1 : (Bm+2)*D ≤ X*D := Nat.mul_le_mul_right _ hX3
      have h2 : (Bm+2)*D = Bm*D + 2*D := by ring
      omega)
    (by rw [Nat.cast_sub hNQ', hQ]; push_cast; rw [a1, ← hD]; ring) (by rw [a1, ← hD]) hE (w := fun k => P (σ - k)) rfl
    (fun k hk => wadj k (by omega)) (winj.mono fun k hk => Set.mem_Iic.2 (by have := Set.mem_Iic.1 hk; omega)) (fun k k1 k2 => wC k k1 (by omega)) hun
    (fun k k1 k2 u hu => by rw [← hT, ← hA] at hu; exact hbr k k1 (by omega) u hu)
  rw [← hT, ← hA] at hSt
  have hqb : q ≤ 2*N₀ + 2 := by
    have h1 : q*D ≤ n₀ + D := by exact_mod_cast q2
    refine Nat.le_of_mul_le_mul_right (h1.trans ?_) (show 0 < D by omega)
    omega
  have hCA : ∀ v ∈ C, v ∈ A := fun v hv => by rw [hA]; exact mem_union_left _ hv
  have hSσ : P S ≠ P (σ - T) := fun g => by have := pinj le_rfl (by omega) g; omega
  have hsub : (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u) ⊆ insert (P (σ - T)) (C.filter (· ∈ Mk)) := fun v hv => by
    obtain ⟨h1, h0⟩ := mem_filter.1 hv
    rw [mem_insert]
    rcases hAc v h1 with h2 | ⟨k, k1, k2, rfl⟩
    · refine .inr (mem_filter.2 ⟨h2, Classical.byContradiction fun h3 => ?_⟩)
      obtain ⟨u, u1, u2⟩ := h0.resolve_left fun h4 => h3 (hMk ▸ .inl h4)
      exact u1 (hCA _ (hun v h2 h3 u u2))
    · rcases Nat.eq_or_lt_of_le k2 with rfl | h3
      · exact .inl rfl
      · rcases h0 with h0 | ⟨u, u1, u2⟩
        · exact absurd (h.two i₀ (by omega) _ (by omega) (by omega)) h0
        · exact absurd u2 (hbr k k1 h3 u u1)
  obtain ⟨p, p1, p2⟩ : ∃ p : ℕ, X ≤ p ∧ (if τ then ((Q-2*N₀ : ℕ) : ℤ) + p else -1 - p) = γ := by
    rcases hKE with ⟨rfl, h1, -⟩ | ⟨rfl, h1, -⟩ <;> rcases x2 with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact ⟨(γ - ((Q-2*N₀ : ℕ):ℤ)).toNat, by omega, by rw [if_pos rfl]; omega⟩
    · omega
    · omega
    · exact ⟨(-1-γ).toNat, by omega, by rw [if_neg (by simp)]; omega⟩
  refine ⟨N₀, q, l, A, g, EA, P (σ - T), hSt, hNQ', by omega, q1, by omega, ⟨P σ, hPA 0 (Nat.zero_le _), R, fun v hv hvx => ?_⟩, ?_,
    ⟨fun i => Z'.orderEmbOfFin hZU i, p, (Z'.orderEmbOfFin hZU).injective, ⟨hCA _ hSC, hSσ, p1, by rw [p2]; exact x1⟩, fun i => ?_, ?_⟩,
    fun k => P (σ - (T + k)), rfl, fun i hi' j hj hij => ?_, fun k hk => ⟨wadj (T+k) (by omega), fun h1 => ?_, h.two i₀ (by omega) _ (by omega) (by omega), h.two i₀ (by omega) _ (by omega) (by omega)⟩⟩
  · rcases hAc v hv with h1 | ⟨k, k1, k2, rfl⟩
    · rcases (hmC v).1 h1 with ⟨i, i1, rfl⟩ | g
      · have i0 : i ≠ 0 := fun g => hvx (by rw [g]; rfl)
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
        rw [hup1 j (by omega)]; exact hCA _ ((hmC _).2 (.inl ⟨j, by omega, rfl⟩))
      · rw [(hZp v (mem_union_left _ g)).2]; exact hCA _ hSC
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
      rw [hup j (by omega)]; exact hPA j (by omega)
  · have h2 := (card_le_card hsub).trans (card_insert_le _ _); omega
  · have hz : Z'.orderEmbOfFin hZU i ∈ Z' := orderEmbOfFin_mem _ _ _
    refine ⟨fun g => ?_, (hZ _ (mem_union_right _ hz)).1⟩
    rcases hAc _ g with g | ⟨k, k1, k2, g⟩
    · rcases (hmC _).1 g with ⟨i, i1, g⟩ | g
      · exact hZl _ (mem_union_right _ hz) i i1 g
      · exact disjoint_left.1 hZZ g hz
    · exact hZw _ (mem_union_right _ hz) k (by omega) g
  · -- degrees
    have h1 : A.filter (fun v => v ≠ P S ∧ G.degree v ≠ 2) ⊆ (Icc 1 t).image (fun i => P (s i)) ∪ Z := fun v hv => by
      obtain ⟨g1, g2, g3⟩ := mem_filter.1 hv
      rw [mem_union, mem_image]
      rcases hAc v g1 with h1 | ⟨k, k1, k2, rfl⟩
      · rcases (hmC v).1 h1 with ⟨i, i1, rfl⟩ | g
        · obtain ⟨j, j1, j2⟩ := hskel i i1 (.inl g3)
          obtain ⟨j3, j4⟩ := mem_Icc.1 j1
          refine .inl ⟨j, mem_Icc.2 ⟨by omega, ?_⟩, j2.symm⟩
          have : j ≠ t + 1 := fun g => g2 (by rw [j2, g, hS])
          omega
        · exact .inr g
      · exact absurd (h.two i₀ (by omega) _ (by omega) (by omega)) g3
    have h2 : ∑ i, G.degree (Z'.orderEmbOfFin hZU i) = ∑ z ∈ Z', G.degree z := by
      rw [← sum_coe_sort Z' fun z => G.degree z]
      exact Fintype.sum_equiv (Z'.orderIsoOfFin hZU).toEquiv _ _ fun i => rfl
    rw [h2]
    calc _ ≤ ∑ v ∈ (Icc 1 t).image (fun i => P (s i)) ∪ Z, G.degree v + ∑ z ∈ Z', G.degree z := Nat.add_le_add_right (sum_le_sum_of_subset h1) _
      _ ≤ (∑ v ∈ (Icc 1 t).image (fun i => P (s i)), G.degree v + ∑ z ∈ Z, G.degree z) + ∑ z ∈ Z', G.degree z := Nat.add_le_add_right (by rw [← sum_union_inter]; omega) _
      _ ≤ (∑ i ∈ Icc 1 t, G.degree (P (s i)) + ∑ z ∈ Z, G.degree z) + ∑ z ∈ Z', G.degree z := Nat.add_le_add_right (Nat.add_le_add_right (sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) _) _
      _ = _ := by rw [sum_union hZZ, add_assoc]
      _ ≤ Δ := hΔ
  · have := winj (Set.mem_Iic.2 (by have := Set.mem_Iic.1 hi'; omega)) (Set.mem_Iic.2 (by have := Set.mem_Iic.1 hj; omega)) hij; omega
  · rcases hAc _ h1 with h2 | ⟨j, j1, j2, h2⟩
    · exact wC (T+(k+1)) (by omega) (by omega) h2
    · have := winj (Set.mem_Iic.2 (show T+(k+1) ≤ T+L₁ by omega)) (Set.mem_Iic.2 (show j ≤ T+L₁ by omega)) h2; omega

end LargeTrees.LongChains
