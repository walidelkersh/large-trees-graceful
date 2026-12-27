import LargeTrees.LongChains.Start.NearHighDegree

/-!
# Classes 3/4: every growing sequence has a start (Younso, `general_asymptotic.tex` §1, `unrestricted_quotient_start.tex` §2)

`StartOK.toG`: the bounded start in the common form. **`start_cases`**: either the degrees near the long chains are bounded along a subsequence, or there is
a start at vertices `x j` of diverging degree, with `x j` on either side. `start_exists`: along a subsequence, every small scale `ε` eventually admits a start `StartG`
of bounded size `N₁(ε)` whose assigned skeleton vertices and spikes, except one vertex, carry total degree at most `η m` for every `η > 0`.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree Filter
open scoped Classical

section Tree
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- `U` of at least `X + U` distinct depths, all at least `X`, in increasing order. -/
theorem pick_depths {α : Type} [DecidableEq α] {B : Finset α} {p : α → ℕ} (hp : Set.InjOn p B) {U X : ℕ} (hB : X + U ≤ B.card) :
    ∃ y : Fin U → α, Function.Injective y ∧ Monotone (fun i => p (y i)) ∧ ∀ i, y i ∈ B ∧ X ≤ p (y i) := by
  obtain ⟨V, hV⟩ : ∃ V, V = (B.image p).filter (X ≤ ·) := ⟨_, rfl⟩
  have h1 : U ≤ V.card := by
    have h2 : (B.image p).card = B.card := card_image_of_injOn hp
    have h3 : B.image p ⊆ V ∪ range X := fun a ha => by
      rw [hV, mem_union, mem_filter, mem_range]
      rcases Nat.lt_or_ge a X with h | h
      · exact .inr h
      · exact .inl ⟨ha, h⟩
    have h4 := (card_le_card h3).trans (card_union_le _ _)
    rw [card_range] at h4; omega
  obtain ⟨V', h2, h3⟩ := exists_subset_card_eq h1
  have h4 : ∀ i : Fin U, ∃ a ∈ B, p a = V'.orderEmbOfFin h3 i := fun i => by
    have h5 := h2 (orderEmbOfFin_mem V' h3 i)
    rw [hV] at h5; exact mem_image.1 (mem_filter.1 h5).1
  choose y y1 y2 using h4
  refine ⟨y, fun i j hij => ?_, fun i j hij => ?_, fun i => ⟨y1 i, ?_⟩⟩
  · exact (V'.orderEmbOfFin h3).injective (by rw [← y2, ← y2, hij])
  · beta_reduce; rw [y2, y2]; exact (V'.orderEmbOfFin h3).monotone hij
  · have h5 := h2 (orderEmbOfFin_mem V' h3 i)
    rw [hV] at h5; rw [y2]; exact (mem_filter.1 h5).2

/-- The start in the form of Class 4. `far`: all spikes at the low vertex `x` (its degree may be large); otherwise the start, its neighbours and the neighbours of the spikes have degree at most `d`. -/
def Start4 (G : SimpleGraph (Fin n)) (x : Fin n) (far : Bool) (d U X N₁ L₁ Q Δ : ℕ) (W e b : ℤ) : Prop :=
  ∃ (N q : ℕ) (l : ℤ) (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (a₀ : Fin n), StartT G (Q-2*N) N q W e b l A g EA a₀ ∧ 2*N ≤ Q ∧ N ≤ N₁ ∧ X ≤ q ∧ q ≤ N₁ ∧
    (∃ x ∈ A, ∃ R : Prune.Rooted G x, ∀ v ∈ A, v ≠ x → R.p v ∈ A) ∧
    (A.filter fun v => G.degree v ≠ 2 ∨ ∃ u ∉ A, G.Adj v u).card ≤ N₁ ∧
    (∃ (σ : Bool) (y sp : Fin U → Fin n) (p : Fin U → ℕ), Function.Injective sp ∧ Monotone p ∧ (∀ i, y i ∈ A ∧ y i ≠ a₀ ∧ sp i ∉ A ∧ G.Adj (y i) (sp i) ∧ X ≤ p i ∧
        g (y i) = l + ((2*W+1)*(if σ then ((Q-2*N : ℕ) : ℤ) + p i else -1 - p i) + e + W/2 + b)) ∧
      ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v + ∑ i, G.degree (sp i) ≤ Δ ∧
      (far = true → σ = false ∧ (∀ i, y i = x) ∧ ∀ i j, p i = p j) ∧
      (far = false → (∀ v ∈ A, G.degree v ≤ d) ∧ (∀ v ∈ A, ∀ u, G.Adj v u → G.degree u ≤ d) ∧ ∀ i u, G.Adj (sp i) u → G.degree u ≤ d)) ∧
    ∃ w' : ℕ → Fin n, w' 0 = a₀ ∧ Set.InjOn w' (Set.Iic L₁) ∧ ∀ k < L₁, G.Adj (w' k) (w' (k+1)) ∧ w' (k+1) ∉ A ∧ G.degree (w' (k+1)) = 2 ∧ G.degree (w' k) = 2

theorem StartX.to4 {x : Fin n} {d U X N₁ L₁ Q Δ : ℕ} {W e b : ℤ} : StartX G x false U X N₁ L₁ Q Δ W e b → Start4 G x true d U X N₁ L₁ Q Δ W e b := by
  rintro ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, h6, h7, ⟨sp, p, k1, ⟨k2, k3, k4, k5⟩, k6, k7⟩, h8⟩
  exact ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, h6, h7, ⟨false, fun _ => x, sp, fun _ => p, k1, fun _ _ _ => le_rfl, fun i => ⟨k2, k3, (k6 i).1, (k6 i).2, k4, k5⟩, k7,
    fun _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, fun h => absurd h (by simp)⟩, h8⟩

theorem Start4.toG {x : Fin n} {far : Bool} {d U X N₁ L₁ Q Δ : ℕ} {W e b : ℤ} : Start4 G x far d U X N₁ L₁ Q Δ W e b → StartG G U X N₁ L₁ Q Δ W e b := by
  rintro ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, h6, h7, ⟨σ, y, sp, p, k1, k2, k3, k4, -⟩, h8⟩
  exact ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, h6, h7, ⟨σ, y, sp, p, k1, k2, k3, x, k4⟩, h8⟩

theorem StartOK.to4 {r d X N₁ L₁ Q U Δ : ℕ} {W e b : ℤ} (hW : 0 ≤ W) (he : 0 ≤ e) (hr : 2*(X + U) ≤ r) (hΔ : N₁*d + U*d ≤ Δ) (h : StartOK G r d X N₁ L₁ Q W e b) : ∃ x, Start4 G x false d U X N₁ L₁ Q Δ W e b := by
  obtain ⟨N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, ⟨h6, h6'⟩, ⟨x, hx, R, hR⟩, ⟨B, b1, b2, b3⟩, h8, h9⟩ := h
  -- labels are injective on `A`
  have hg : ∀ a ∈ A, ∀ b ∈ A, g a = g b → a = b := by
    have h10 : (A.val.map g).Nodup := by
      rw [h1.lab, Multiset.nodup_add]
      refine ⟨(Ico 0 l).nodup, (Ico _ (n:ℤ)).nodup, Multiset.disjoint_left.2 fun {a} ha hb => ?_⟩
      have h11 := mem_Ico.1 (mem_def.2 ha)
      have h12 := mem_Ico.1 (mem_def.2 hb)
      have h13 : 0 ≤ ((Q-2*N : ℕ):ℤ)*(2*W+1) := by positivity
      linarith [h11.2, h12.1]
    exact fun a ha b hb hab => Multiset.inj_on_of_nodup_map h10 a ha b hb hab
  have hc : ∀ v ∈ B, ∃ (σ : Bool) (p : ℕ), g v = l + ((2*W+1)*(if σ then ((Q-2*N : ℕ):ℤ) + p else -1 - p) + e + W/2 + b) := fun v hv => by
    obtain ⟨k1, u, k2, k3, -⟩ := b3 v hv
    obtain ⟨γ, k4, k5 | k5⟩ := h1.contact v (b1 hv) k1 u k2 k3
    · refine ⟨false, (-1-γ).toNat, ?_⟩
      have h6 : -1 - ((-1-γ).toNat : ℤ) = γ := by omega
      rw [if_neg (by simp), h6]; exact k4
    · refine ⟨true, (γ - ((Q-2*N : ℕ):ℤ)).toNat, ?_⟩
      have h6 : ((Q-2*N : ℕ):ℤ) + ((γ - ((Q-2*N : ℕ):ℤ)).toNat : ℤ) = γ := by omega
      rw [if_pos rfl, h6]; exact k4
  choose! σ p hp using hc
  have ho : ∀ v ∈ B, ∃ u ∉ A, G.Adj v u ∧ G.degree u ≤ d ∧ ∀ w, G.Adj u w → G.degree w ≤ d := fun v hv => (b3 v hv).2
  choose! u u1 u2 u3 u4 using ho
  have hpar : ∀ v ∈ B, R.p (u v) = v := fun v hv => (R.all (u2 v hv)).resolve_left fun h => by
    have hvx : v ≠ x := fun h' => (u2 v hv).ne (by rw [← h, h', R.top])
    exact u1 v hv (h ▸ hR v (b1 hv) hvx)
  -- one side has many contacts
  obtain ⟨τ, hτ⟩ : ∃ τ : Bool, X + U ≤ (B.filter fun v => σ v = τ).card := by
    have h10 := filter_card_add_filter_neg_card_eq_card (s := B) (fun v => σ v = true)
    by_contra hc; push_neg at hc
    have h11 := hc true; have h12 := hc false
    have h13 : (B.filter fun v => ¬ σ v = true) = B.filter fun v => σ v = false := filter_congr fun v _ => by simp
    rw [h13] at h10; omega
  obtain ⟨y, y1, y2, y3⟩ := pick_depths (B := B.filter fun v => σ v = τ) (p := p) (fun v hv v' hv' hvv => by
    obtain ⟨k1, k2⟩ := mem_filter.1 (mem_coe.1 hv); obtain ⟨k3, k4⟩ := mem_filter.1 (mem_coe.1 hv')
    exact hg v (b1 k1) v' (b1 k3) (by rw [hp v k1, hp v' k3, k2, k4, hvv])) hτ
  have hyB : ∀ i, y i ∈ B ∧ σ (y i) = τ := fun i => mem_filter.1 (y3 i).1
  refine ⟨x, N, q, l, A, g, EA, a₀, h1, h2, h3, h4, h5, ⟨x, hx, R, hR⟩, h8, ⟨τ, y, fun i => u (y i), fun i => p (y i), fun i j hij => ?_, y2, fun i => ?_, ?_, fun h => absurd h (by simp), fun _ => ⟨h6, h6', fun i => u4 _ (hyB i).1⟩⟩, h9⟩
  · have hij : u (y i) = u (y j) := hij
    exact y1 (by rw [← hpar _ (hyB i).1, hij, hpar _ (hyB j).1])
  · have k1 := (hyB i).1
    exact ⟨b1 k1, (b3 _ k1).1, u1 _ k1, u2 _ k1, (y3 i).2, by have := hp _ k1; rw [(hyB i).2] at this; exact this⟩
  · have k1 : ∑ v ∈ A.filter (fun v => v ≠ x ∧ G.degree v ≠ 2), G.degree v ≤ N₁*d := by
      refine (sum_le_card_nsmul _ _ d fun v hv => h6 v (mem_filter.1 hv).1).trans ?_
      rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card fun v hv => mem_filter.2 ⟨(mem_filter.1 hv).1, .inl (mem_filter.1 hv).2.2⟩).trans h8)
    have k2 : ∑ i, G.degree (u (y i)) ≤ U*d := by
      refine (sum_le_card_nsmul _ _ d fun i _ => u3 _ (hyB i).1).trans ?_
      rw [card_univ, Fintype.card_fin, smul_eq_mul]
    exact (Nat.add_le_add k1 k2).trans hΔ

theorem Road.trunc {P : ℕ → Fin n} {s : ℕ → ℕ} {t t' d : ℕ} (h : Road G P s t d) (ht : t' ≤ t) : Road G P s t' d where
  s0 := h.s0
  mono i hi := h.mono i (hi.trans ht)
  adj k hk := h.adj k (hk.trans_le (h.s_le (by omega) le_rfl))
  inj := h.inj.mono fun k hk => Set.mem_Iic.2 ((Set.mem_Iic.1 hk).trans (h.s_le (by omega) le_rfl))
  two i hi := h.two i (hi.trans ht)
  skel i hi := h.skel i (hi.trans ht)
  near i hi := h.near i (hi.trans ht)
  near2 i hi := h.near2 i (hi.trans ht)

end Tree

theorem Shifts.zero {W : ℕ} (h8 : 8 ∣ W) (hW : 20000 ≤ W) : Shifts W 18 0 :=
  ⟨by omega, Int.natCast_dvd_natCast.2 h8, le_rfl, by omega, by norm_num, le_rfl, dvd_zero _, by omega⟩

/-- **START, the two cases.** -/
theorem start_cases {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) (U X K₁ k₀ t₀ f : ℕ) : (∃ d, 2 ≤ d ∧ ∃ᶠ j in atTop, NearDeg (S.G j) t₀ d) ∨
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ x : ∀ j, Fin (S.N (φ j)), Tendsto (fun j => (S.G (φ j)).degree (x j)) atTop atTop ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ N₁ : ℕ, ∀ (τ : Bool) (η : ℝ), 0 < η → ∀ᶠ j in atTop, ∀ W Q E, Scaled (S.G (φ j)) f ε W Q E →
      ∃ e b : ℤ, Shifts W e b ∧ (e ≤ 18 + 16*(2*(20000+k₀)+1) ∧ k₀*b ≤ 2*W) ∧ StartX (S.G (φ j)) (x j) τ U X N₁ (K₁*(2*W+1)) Q ⌊η*m (S.G (φ j))⌋₊ W e b := by
  by_cases h : ∃ d, 2 ≤ d ∧ ∃ᶠ j in atTop, NearDeg (S.G j) t₀ d
  · exact .inl h
  · -- a vertex of diverging degree
    refine .inr ?_
    push_neg at h
    obtain ⟨φ, hφ, hφd⟩ := extraction_forall_of_eventually (P := fun d j => ¬ NearDeg (S.G j) t₀ (d+2)) fun d => by have := h (d+2) (by omega); rwa [not_frequently] at this
    choose P s t ht hR hs hdeg using fun j => high_road (hT (φ j)) (show 2 ≤ j + 2 by omega) (hφd j)
    -- degree ratios along the road; positions beyond the road count as heavy
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → Fin (t₀+2) → ℝ, ρ = fun j (i : Fin (t₀+2)) => if (i:ℕ) ≤ t j then ((S.G (φ j)).degree (P j (s j i)) : ℝ)/m (S.G (φ j)) else 1 := ⟨_, rfl⟩
    have hdm : ∀ j, ∀ i ≤ t j, ((S.G (φ j)).degree (P j (s j i)) : ℝ)/m (S.G (φ j)) ≤ 2 := fun j i hi => by
      have h1 : (S.G (φ j)).degree (P j (s j i)) ≤ 2*m (S.G (φ j)) := by
        rw [← skel_degree_sum (hT (φ j))]
        exact single_le_sum (f := fun v => (S.G (φ j)).degree v) (fun _ _ => Nat.zero_le _) (mem_skel.2 ((hR j).skel i hi).1)
      have h2 : ((S.G (φ j)).degree (P j (s j i)) : ℝ) ≤ 2*m (S.G (φ j)) := by exact_mod_cast h1
      exact div_le_of_le_mul₀ (Nat.cast_nonneg _) (by norm_num) h2
    obtain ⟨lam, -, ψ, hψ, hlim⟩ := (isCompact_univ_pi fun _ : Fin (t₀+2) => isCompact_Icc (a := (0:ℝ)) (b := 2)).tendsto_subseq (x := ρ) fun j i _ => by
      rw [hρ]; beta_reduce
      split_ifs with h1
      · exact ⟨by positivity, hdm j i h1⟩
      · exact ⟨by norm_num, by norm_num⟩
    rw [tendsto_pi_nhds] at hlim
    have hex : ∃ i, ∃ h : i + 1 < t₀ + 2, 0 < lam ⟨i+1, h⟩ := by
      refine ⟨t₀, by omega, ?_⟩
      have h1 := hlim ⟨t₀+1, by omega⟩
      have h2 : (fun j => (ρ ∘ ψ) j ⟨t₀+1, by omega⟩) = fun _ => 1 := by
        funext j; rw [hρ]; simp only [Function.comp]
        rw [if_neg]; have := ht (ψ j); omega
      rw [h2] at h1
      rw [tendsto_nhds_unique h1 tendsto_const_nhds]; norm_num
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = Nat.find hex := ⟨_, rfl⟩
    obtain ⟨g1, g2⟩ : ∃ h : i₀ + 1 < t₀ + 2, 0 < lam ⟨i₀+1, h⟩ := hi₀ ▸ Nat.find_spec hex
    -- lighter positions
    have hlt : ∀ i, 1 ≤ i → i ≤ i₀ → ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ᶠ j in atTop, i ≤ t (ψ j) ∧ ((S.G (φ (ψ j))).degree (P (ψ j) (s (ψ j) i)) : ℝ)/m (S.G (φ (ψ j))) < η := fun i i1 i2 η hη hη1 => by
      have h0 : i < t₀ + 2 := by omega
      have h1 := hlim ⟨i, h0⟩
      have h2 : lam ⟨i, h0⟩ ≤ 0 := by
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i-1, by omega⟩
        exact le_of_not_lt fun h3 => Nat.find_min hex (show i' < Nat.find hex by omega) ⟨h0, h3⟩
      filter_upwards [h1.eventually_lt_const (show lam ⟨i, h0⟩ < η by linarith)] with j hj
      rw [hρ] at hj; simp only [Function.comp] at hj
      split_ifs at hj with h3
      · exact ⟨h3, hj⟩
      · linarith
    have hev : ∀ᶠ j in atTop, i₀ ≤ t (ψ j) := by
      rcases Nat.eq_zero_or_pos i₀ with h0 | h0
      · exact Eventually.of_forall fun j => by omega
      · filter_upwards [hlt i₀ h0 le_rfl 1 one_pos le_rfl] with j hj using hj.1
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
    have hψ' : StrictMono fun j => ψ (j+j₀) := fun i j hij => hψ (Nat.add_lt_add_right hij _)
    have hsh := tendsto_add_atTop_nat j₀
    have hφ' : StrictMono fun j => φ (ψ (j+j₀)) := hφ.comp hψ'
    have hm1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hg.1.comp hφ'.tendsto_atTop)
    have hxd : Tendsto (fun j => (S.G (φ (ψ (j+j₀)))).degree (P (ψ (j+j₀)) (s (ψ (j+j₀)) (i₀+1)))) atTop atTop := by
        rw [← tendsto_natCast_atTop_iff (R := ℝ)]
        refine tendsto_atTop.2 fun M => ?_
        have h1 := ((hlim ⟨i₀+1, g1⟩).comp hsh).eventually_const_lt (show lam ⟨i₀+1, g1⟩/2 < lam ⟨i₀+1, g1⟩ by linarith)
        filter_upwards [h1, hm1.eventually_ge_atTop (2*M/lam ⟨i₀+1, g1⟩), hm1.eventually_gt_atTop 0, eventually_ge_atTop ⌈M⌉₊] with j k1 k2 k3 k4
        have k3 : (0:ℝ) < m (S.G (φ (ψ (j+j₀)))) := k3
        have k2 : 2*M/lam ⟨i₀+1, g1⟩ ≤ m (S.G (φ (ψ (j+j₀)))) := k2
        show M ≤ ((S.G (φ (ψ (j+j₀)))).degree (P (ψ (j+j₀)) (s (ψ (j+j₀)) (i₀+1))) : ℝ)
        have k5 := hj₀ (j+j₀) (by omega)
        rw [hρ] at k1; simp only [Function.comp] at k1
        split_ifs at k1 with k6
        · rw [lt_div_iff₀ k3] at k1
          rw [div_le_iff₀ g2] at k2; linarith
        · have k7 : i₀ + 1 = t (ψ (j+j₀)) + 1 := by omega
          rw [k7]
          have k8 := hdeg (ψ (j+j₀))
          have k9 : j ≤ ψ (j+j₀) := hψ'.id_le j
          have k10 : ⌈M⌉₊ ≤ (S.G (φ (ψ (j+j₀)))).degree (P (ψ (j+j₀)) (s (ψ (j+j₀)) (t (ψ (j+j₀)) + 1))) := by omega
          exact (Nat.le_ceil M).trans (by exact_mod_cast k10)
    obtain ⟨ε₀, hε₀, hmain⟩ := start_high (S := S.comp fun j => φ (ψ (j+j₀))) (fun j => hT _) (hg.comp hφ'.tendsto_atTop) (t₀ := t₀) U X K₁ k₀ (P := fun j => P (ψ (j+j₀))) (s := fun j => s (ψ (j+j₀))) (t := fun _ => i₀) (fun _ => by beta_reduce; omega)
      (fun j => (hR _).trunc (hj₀ _ (by omega))) (by
        filter_upwards [hm1.eventually_gt_atTop 0] with j hj
        have hj : (0:ℝ) < m (S.G (φ (ψ (j+j₀)))) := hj
        show meanLength (S.G (φ (ψ (j+j₀)))) ≤ s (ψ (j+j₀)) 1
        rw [meanLength, div_le_iff₀ hj]
        have h1 := hs (ψ (j+j₀))
        have h2 : S.N (φ (ψ (j+j₀))) ≤ s (ψ (j+j₀)) 1*m (S.G (φ (ψ (j+j₀)))) + 1 := by omega
        have h3 : (S.N (φ (ψ (j+j₀))) : ℝ) ≤ s (ψ (j+j₀)) 1*m (S.G (φ (ψ (j+j₀)))) + 1 := by exact_mod_cast h2
        linarith) hxd (fun η hη => by
        have h1 : ∀ᶠ j in atTop, ∀ i ∈ Icc 1 i₀, ((S.G (φ (ψ (j+j₀)))).degree (P (ψ (j+j₀)) (s (ψ (j+j₀)) i)) : ℝ)/m (S.G (φ (ψ (j+j₀)))) < min (η/(i₀+1)) 1 :=
          (eventually_all_finset _).2 fun i hi => by
            obtain ⟨i1, i2⟩ := mem_Icc.1 hi
            filter_upwards [hsh.eventually (hlt i i1 i2 (min (η/(i₀+1)) 1) (by positivity) (min_le_right _ _))] with j hj using hj.2
        filter_upwards [h1, hm1.eventually_gt_atTop 0] with j k1 k3
        have k3 : (0:ℝ) < m (S.G (φ (ψ (j+j₀)))) := k3
        show ((∑ i ∈ Icc 1 i₀, (S.G (φ (ψ (j+j₀)))).degree (P (ψ (j+j₀)) (s (ψ (j+j₀)) i)) : ℕ) : ℝ) ≤ η*m (S.G (φ (ψ (j+j₀))))
        rw [Nat.cast_sum]
        calc _ ≤ ∑ _i ∈ Icc 1 i₀, η/(i₀+1)*m (S.G (φ (ψ (j+j₀)))) := sum_le_sum fun i hi => ((div_lt_iff₀ k3).1 ((k1 i hi).trans_le (min_le_left _ _))).le
          _ = i₀*(η/(i₀+1)*m (S.G (φ (ψ (j+j₀))))) := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          _ ≤ (i₀+1)*(η/(i₀+1)*m (S.G (φ (ψ (j+j₀))))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by field_simp) f
    exact ⟨fun j => φ (ψ (j+j₀)), hφ', fun j => P (ψ (j+j₀)) (s (ψ (j+j₀)) (i₀+1)), hxd, ε₀, hε₀, hmain⟩

/-- **The start for Class 4**: all spikes at a vertex `x` of diverging degree (`far`), or bounded degrees near the start. -/
theorem start4 {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) (U X K₁ k₀ : ℕ) :
    ∃ (far : Bool) (d : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∃ f : ℕ, 0 < f ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ N₁ : ℕ, ∀ (η : ℝ) (K : ℕ), 0 < η → ∀ᶠ j in atTop, ∀ W Q E, Scaled (S.G (φ j)) f ε W Q E →
      ∃ e b : ℤ, Shifts W e b ∧ (e ≤ 18 + 16*(2*(20000+k₀)+1) ∧ k₀*b ≤ 2*W) ∧ ∃ x, (far = true → K ≤ (S.G (φ j)).degree x) ∧ Start4 (S.G (φ j)) x far d U X N₁ (K₁*(2*W+1)) Q ⌊η*m (S.G (φ j))⌋₊ W e b := by
  rcases start_cases hT hg U X K₁ k₀ (2*(2*(X+U))+4) 1 with ⟨d, hd2, hd⟩ | ⟨φ, hφ, x, hx, ε₀, hε₀, hmain⟩
  · -- bounded degrees near the long chains
    obtain ⟨φ, hφ, hφd⟩ := extraction_of_frequently_atTop hd
    obtain ⟨ψ, hψ, ε₀, hε₀, hmain⟩ := start_bounded (S := S.comp φ) (fun j => hT _) (hg.comp hφ.tendsto_atTop) (r := 2*(X+U)) X K₁ hd2 hφd
    refine ⟨false, d, φ ∘ ψ, hφ.comp hψ, d.factorial, d.factorial_pos, ε₀, hε₀, fun ε hε hεε => ?_⟩
    obtain ⟨N₁, hN₁⟩ := hmain ε hε hεε
    refine ⟨N₁, fun η K hη => ?_⟩
    have hT' := (hφ.comp hψ).tendsto_atTop
    have hm1 := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hg.1.comp hT')
    filter_upwards [hN₁, hm1.eventually_ge_atTop (((N₁*d+U*d : ℕ):ℝ)/η), (hg.2.comp hT').eventually_ge_atTop (2*(2*20000+1)/ε)] with j a1 a2 a3 W Q E hSc
    have a2 : ((N₁*d+U*d : ℕ):ℝ)/η ≤ m (S.G ((φ ∘ ψ) j)) := a2
    have a3 : 2*(2*20000+1)/ε ≤ meanLength (S.G ((φ ∘ ψ) j)) := a3
    have hW : 20000 ≤ W := by
      rw [div_le_iff₀ hε] at a3
      have h1 := hSc.lo
      have h2 : ((20000:ℕ):ℝ) ≤ W := by push_cast; linarith
      exact_mod_cast h2
    obtain ⟨x, hx⟩ := (a1 W Q E hSc).to4 (Δ := ⌊η*m (S.G ((φ ∘ ψ) j))⌋₊) (by positivity) (by norm_num) le_rfl (Nat.le_floor (by rw [div_le_iff₀ hη] at a2; linarith))
    exact ⟨18, 0, Shifts.zero ((dvd_mul_right 8 _).trans hSc.dvd) hW, ⟨by omega, by rw [mul_zero]; omega⟩, x, fun h => absurd h (by simp), hx⟩
  · refine ⟨true, 0, φ, hφ, 1, one_pos, ε₀, hε₀, fun ε hε hεε => ?_⟩
    obtain ⟨N₁, hN₁⟩ := hmain ε hε hεε
    refine ⟨N₁, fun η K hη => ?_⟩
    filter_upwards [hN₁ false η hη, hx.eventually_ge_atTop K] with j a1 a2 W Q E hSc
    obtain ⟨e, b, h1, h2, h3⟩ := a1 W Q E hSc
    exact ⟨e, b, h1, h2, x j, fun _ => a2, h3.to4⟩

/-- **START, all growing sequences.** -/
theorem start_exists {S : TreeSeq} (hT : ∀ j, (S.G j).IsTree) (hg : Growing S) (U X K₁ k₀ : ℕ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℕ, 0 < f ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ N₁ : ℕ, ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ W Q E, Scaled (S.G (φ j)) f ε W Q E →
      ∃ e b : ℤ, Shifts W e b ∧ (e ≤ 18 + 16*(2*(20000+k₀)+1) ∧ k₀*b ≤ 2*W) ∧ StartG (S.G (φ j)) U X N₁ (K₁*(2*W+1)) Q ⌊η*m (S.G (φ j))⌋₊ W e b := by
  obtain ⟨_, _, φ, hφ, f, hf, ε₀, hε₀, h⟩ := start4 hT hg U X K₁ k₀
  refine ⟨φ, hφ, f, hf, ε₀, hε₀, fun ε h0 h1 => ?_⟩
  obtain ⟨N₁, h2⟩ := h ε h0 h1
  refine ⟨N₁, fun η hη => (h2 η 0 hη).mono fun j h3 W Q E hSc => ?_⟩
  obtain ⟨e, b, h4, h5, x, -, h6⟩ := h3 W Q E hSc
  exact ⟨e, b, h4, h5, h6.toG⟩

end LargeTrees.LongChains
