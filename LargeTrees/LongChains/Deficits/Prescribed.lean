import LargeTrees.BoundedSkeleton.MergeSeeds

/-!
# Classes 3/4: prescribed deficits (Younso, `prescribed_deficits.tex` §1)

The deficit of a vertex in an alpha labelling is its distance from the inner end of its band. A tree cut into path pieces with at most one
marked vertex each has seeds in which the deficits of all marked vertices have arbitrary prescribed residues modulo an odd `D`; the sides
of the vertices do not depend on the residues, and the order is at most `Kc c * (|C| + D)` for `c` cuts.
Built on the operations and on `Seed.join` of Class 1.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Multiset
open scoped Classical

/-- Deficit of rank `z` in an order with cut `a`. -/
def dz (a z : ℕ) : ℤ := if z < a then (a:ℤ) - 1 - z else (z:ℤ) - a

theorem dz_add (a z v : ℕ) : dz (v + a) (z + v) = dz a z := by unfold dz; split_ifs <;> omega
theorem dz_compl {n a z : ℕ} (hz : z < n) (ha : a ≤ n) : dz (n - a) (BoundedSkeleton.compl n z) = dz a z := by unfold dz BoundedSkeleton.compl; split_ifs <;> omega
theorem dz_up (a z v : ℕ) : dz (v + a) (if z < a then z else z + 2*v) = dz a z + v := by unfold dz; split_ifs <;> omega
theorem dz_raise {a b n z : ℕ} (ha : a ≤ n) : dz (b + a) (raise b n z) = dz b z + if z < b then (a:ℤ) else n - a := by unfold dz raise; split_ifs <;> omega

variable {V : Type*} {T : SimpleGraph V}

/-! Bookkeeping for the merge, kept apart so that `omega` sees only what it needs. -/

theorem mz_size {n1 m1 δ vB x fu gw b1 px vF p d s t : ℕ} (hvB : vB = m1 + 2*n1 + δ) (hx : x = gw + vB - b1) (hpx : px = x - fu) (hvF : vF = n1 + 2*px + 3*(m1 + 2*vB))
    (hp : p = d + (s + vB) + (t + vF) - (m1 + 2*vB - (vB + b1))) (hd : d < m1 + 2*vB) (hs : s < m1) (ht : t < n1) (hg : gw < m1) :
    n1 + 2*px + 2*vF + (m1 + 2*vB + (2*p + 1)) ≤ 100*(n1 + m1 + δ) + 1 ∧ (n1 + 2*px + 2*vF + (m1 + 2*vB + (2*p + 1))) % 2 = (n1 + m1 + 1) % 2 := by omega

theorem mz_sideF {z px a1 vF b : ℕ} : ((if z + px < px + a1 then z + px else z + px + 2*vF) + b < b + (vF + (px + a1)) ↔ z < a1) := by split_ifs <;> omega

theorem mz_sideB {z b1 vB p n a : ℕ} (ha : a ≤ n) :
    ((if (if z < b1 then z else z + 2*vB) + p < p + (vB + b1) then (if z < b1 then z else z + 2*vB) + p else (if z < b1 then z else z + 2*vB) + p + n) < p + (vB + b1) + a ↔ z < b1) ∧
    ((if z < b1 then z else z + 2*vB) + p < p + (vB + b1) ↔ z < b1) := by
  by_cases h : z < b1
  · rw [if_pos h, if_pos (by omega)]; omega
  · rw [if_neg h, if_neg (by omega)]; omega

theorem mz_defB {n1 m1 δ vB x fu gw b1 px vF a1 : ℕ} (c : ℤ) (z : ℕ) (hvB : vB = m1 + 2*n1 + δ) (hx : x = gw + vB - b1) (hpx : px = x - fu) (hfu : fu ≤ x) (hb : b1 ≤ gw) :
    c + vB + (if z < b1 then ((vF + (px + a1) : ℕ):ℤ) else ((n1 + 2*px + 2*vF : ℕ):ℤ) - ((vF + (px + a1) : ℕ):ℤ)) =
      c + (if z < b1 then (a1:ℤ) else n1 - a1) + (2*δ + 2*(m1 + 2*n1) + (gw - b1) - fu) + vF := by split_ifs <;> omega

/-- **Merge with one free parameter `δ`**, recording sides and deficits. -/
theorem mergeZ {CF CB : Finset V} {rF u w : V} {f1 g1 : V → ℕ} {t1 s1 : ℕ} {ρ1 σ1 : ℕ → ℕ} {n1 a1 m1 b1 : ℕ} (F1 : Seed T CF rF f1 t1 ρ1 n1 a1) (B1 : Seed T CB w g1 s1 σ1 m1 b1)
    (hu : u ∈ CF) (hd : Disjoint CF CB) (hcut : (inner T (CF.disjUnion CB hd)).val = s(u, w) ::ₘ ((inner T CF).val + (inner T CB).val))
    (hu1 : f1 u < a1) (ht1 : ρ1 t1 < a1) (hw1 : ¬ g1 w < b1) (hs1 : σ1 s1 < b1) (δ : ℕ) :
    ∃ f t ρ n a, ∃ y : ℤ, Seed T (CF.disjUnion CB hd) rF f t ρ n a ∧ ρ t < a ∧ n ≤ 100*(n1 + m1 + δ) + 1 ∧ n % 2 = (n1 + m1 + 1) % 2 ∧
      (∀ z ∈ CF, (f z < a ↔ f1 z < a1) ∧ dz a (f z) = dz a1 (f1 z) + y) ∧
      ∀ z ∈ CB, (f z < a ↔ g1 z < b1) ∧ dz a (f z) = dz b1 (g1 z) + (if g1 z < b1 then (a1:ℤ) else n1 - a1) + (2*δ + 2*(m1 + 2*n1) + (g1 w - b1) - f1 u) + y := by
  have hw : w ∈ CB := B1.root
  have hx0 := F1.f_lt hu
  have hy0 := F1.ρ_lt (le_refl t1)
  have hwb := B1.f_lt hw
  have hτ1 := B1.ρ_lt (le_refl s1)
  have ha1 := F1.alpha.cut_le
  have hb1 := B1.alpha.cut_le
  have hs1p := B1.tail_pos
  obtain ⟨vB, hvB⟩ : ∃ vB, vB = m1 + 2 * n1 + δ := ⟨_, rfl⟩
  obtain ⟨σ2, B2, hs2t, -⟩ := B1.invertAppendEven hs1 (v := vB) (by omega)
  generalize hg2 : (fun z => if g1 z < b1 then g1 z else g1 z + 2 * vB) = g2 at B2
  have hg2w : g2 w = g1 w + 2 * vB := by rw [← hg2]; simp [hw1]
  obtain ⟨x, hx⟩ : ∃ x, x = g1 w + vB - b1 := ⟨_, rfl⟩
  obtain ⟨ρ2, F2, h2t, -⟩ := F1.appendEven ht1 (v := x - f1 u) (by omega)
  generalize hf2 : ((· + (x - f1 u)) ∘ f1) = f2 at F2
  have hf2u : f2 u = x := by rw [← hf2]; simp only [Function.comp]; omega
  obtain ⟨vF, hvF⟩ : ∃ vF, vF = n1 + 2 * (x - f1 u) + 3 * (m1 + 2 * vB) := ⟨_, rfl⟩
  have hy2 : ρ2 (t1 + 2 * (x - f1 u)) < x - f1 u + a1 := by rw [h2t]; omega
  obtain ⟨ρ3, F3, h3t, -⟩ := F2.invertAppendEven hy2 (v := vF) (by omega)
  generalize hf3 : (fun z => if f2 z < x - f1 u + a1 then f2 z else f2 z + 2 * vF) = f3 at F3
  have hf3u : f3 u = x := by rw [← hf3]; simp only [hf2u]; rw [if_pos (by omega)]
  obtain ⟨d, hd'⟩ : ∃ d, d = len s(σ2 0, σ2 1) := ⟨_, rfl⟩
  have hdl := B2.first_len
  rw [← hd'] at hdl
  have hb2 := B2.alpha.cut_le
  obtain ⟨p, hp⟩ : ∃ p, p = d + (σ1 s1 + vB) + (ρ1 t1 + vF) - (m1 + 2 * vB - (vB + b1)) := ⟨_, rfl⟩
  have hτ : σ2 (s1 + 2 * vB) < vB + b1 := by rw [hs2t]; omega
  obtain ⟨wp, hwp⟩ := exists_isEO p 1 (σ2 (s1 + 2 * vB)) le_rfl (by rw [hs2t]; omega) (by rw [hs2t]; omega)
  have B3 := B2.extend (hwp.isAlpha le_rfl) (by omega) hτ hwp.rank_first (by rw [hs2t]; omega)
  have hend3 : tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp) (s1 + 2 * vB + (2 * p + 1)) = 2 * p - σ2 (s1 + 2 * vB) + (m1 + 2 * vB) := by
    rw [show s1 + 2 * vB + (2 * p + 1) = s1 + 2 * vB + 1 + 2 * p by omega, tcat_gt]
    have := hwp.rank_last le_rfl (by rw [hs2t]; omega)
    rw [if_neg one_ne_zero, show 2 * p + 1 - 1 = 2 * p by omega] at this
    rw [this, raise, if_neg (by rw [hs2t]; omega)]
  have hfirst : len s(tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp) 0, tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp) 1) = d := by
    rw [tcat_le (Nat.zero_le _), tcat_le (by omega), hd']
    simp only [Function.comp, len_mk]; omega
  have J := F3.join B3 hu hw hd hcut (by rw [hf3u]; omega) (by simp only [Function.comp, hg2w, hf3u]; omega) (by rw [h3t, h2t]; omega)
    (by rw [hend3, hs2t]; omega) (by rw [hend3, h3t, h2t, hfirst, hs2t]; omega)
  -- the new tip is the first tail vertex of `B`, opposite to `w`
  have hσ : tcat (s1 + 2 * vB) ((· + p) ∘ σ2) (raise p (m1 + 2 * vB)) (rank p wp) 1 < p + (vB + b1) := by
    obtain ⟨x₀, y₀, hxy, hx0', hy0', -⟩ := B3.alpha.cross _ (mem_add.2 (Or.inr (by rw [pathE_succ _ _ (by omega)]; exact mem_cons_self _ _)))
    have hb0 := B3.base
    have hgw : ((· + p) ∘ g2) w = g1 w + 2*vB + p := by simp only [Function.comp, hg2w]
    rcases Sym2.eq_iff.1 hxy with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exfalso; rw [hb0, hgw] at e1; omega
    · rw [e2]; exact hx0'
  have hsz := mz_size (d := d) (s := σ1 s1) (t := ρ1 t1) hvB hx rfl hvF hp hdl.2 hτ1 hy0 hwb
  have ha3 : vF + (x - f1 u + a1) ≤ n1 + 2*(x - f1 u) + 2*vF := by clear * - ha1; omega
  have hfx : f1 u ≤ x := by clear * - hx hvB hw1 hx0; omega
  refine ⟨_, _, _, _, _, (vF:ℤ), J, ?_, hsz.1, hsz.2, fun z hz => ?_, fun z hz => ?_⟩
  · have e1 : t1 + 2 * (x - f1 u) + 2 * vF + (s1 + 2 * vB + (2 * p + 1)) = t1 + 2 * (x - f1 u) + 2 * vF + 1 + (s1 + 2 * vB + 2 * p) := by clear * -; omega
    rw [e1, tcat_gt, show s1 + 2 * vB + (2 * p + 1) - (s1 + 2 * vB + 2 * p) = 1 by clear * -; omega]
    show raise _ _ _ < _
    rw [raise, if_pos hσ]; exact Nat.lt_add_right _ hσ
  · have e3 : f3 z = if f1 z + (x - f1 u) < x - f1 u + a1 then f1 z + (x - f1 u) else f1 z + (x - f1 u) + 2*vF := by rw [← hf3, ← hf2]; rfl
    rw [if_pos hz, dz_add, e3]
    exact ⟨mz_sideF, by rw [dz_up, dz_add]⟩
  · have hzF : z ∉ CF := fun h => (Finset.disjoint_left.1 hd h) hz
    have e2 : ((· + p) ∘ g2) z = (if g1 z < b1 then g1 z else g1 z + 2*vB) + p := by rw [← hg2]; rfl
    have hs := mz_sideB (z := g1 z) (b1 := b1) (vB := vB) (p := p) ha3
    rw [if_neg hzF, dz_raise ha3, e2, dz_add, dz_up]
    refine ⟨hs.1, ?_⟩
    rw [if_congr hs.2 rfl rfl]
    exact mz_defB _ _ hvB hx rfl hfx (not_lt.1 hw1)
/-- Exchange the sides, keeping deficits and a low tip. -/
theorem flipAll {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (S : Seed T C r f t ρ n a) (ht : ρ t < a) :
    ∃ f' t' ρ' a', Seed T C r f' t' ρ' (5*n+1) a' ∧ ρ' t' < a' ∧ ∀ v ∈ C, (f' v < a' ↔ ¬ f v < a) ∧ dz a' (f' v) = dz a (f v) := by
  have ha := S.alpha.cut_le
  have hyt := S.ρ_lt (le_refl t)
  obtain ⟨ρ', S', h', -⟩ := S.appendOdd ht (v := 2 * n) (by omega)
  have S3 := S'.complement
  have hb3 := S'.ρ_lt (le_refl _)
  rw [show n + (2*(2*n)+1) = 5*n+1 by omega] at S3 hb3
  refine ⟨_, _, _, _, S3, ?_, fun v hv => ?_⟩
  · simp only [Function.comp, BoundedSkeleton.compl, h'] at hb3 ⊢; omega
  · have hfv := S.f_lt hv
    refine ⟨by simp only [Function.comp, BoundedSkeleton.compl]; constructor <;> intro <;> omega, ?_⟩
    show dz (5*n+1 - (2*n+a)) (BoundedSkeleton.compl (5*n+1) (f v + 2*n)) = _
    rw [dz_compl (by omega) (by omega), dz_add]

/-- Seeds on `C` whose marked deficits have prescribed residues modulo `D` up to a common error; sides and parity of the order are fixed. -/
def Presc (T : SimpleGraph V) (Mk : Set V) (D : ℕ) (C : Finset V) (r : V) (K : ℕ) (side : V → Prop) (π : ℕ) : Prop :=
  ∀ τ : V → ℤ, ∃ f t ρ n a, Seed T C r f t ρ n a ∧ ρ t < a ∧ (∀ v ∈ C, f v < a ↔ side v) ∧ n % 2 = π ∧ n ≤ K*(C.card + D) ∧ ∃ err : ℤ, ∀ v ∈ C, v ∈ Mk → (D:ℤ) ∣ dz a (f v) - τ v - err

variable {Mk : Set V} {D : ℕ}

theorem Presc.flip {C : Finset V} {r : V} {K : ℕ} {side : V → Prop} {π : ℕ} (h : Presc T Mk D C r K side π) : Presc T Mk D C r (6*K) (fun v => ¬ side v) ((π+1)%2) := fun τ => by
  obtain ⟨f, t, ρ, n, a, S, h1, h2, h3, h4, err, h5⟩ := h τ
  obtain ⟨f', t', ρ', a', S', g1, g2⟩ := flipAll S h1
  have hn : 1 ≤ n := by have := S.f_lt S.root; omega
  refine ⟨f', t', ρ', _, a', S', g1, fun v hv => by rw [(g2 v hv).1, h2 v hv], by omega, ?_, err, fun v hv hm => by rw [(g2 v hv).2]; exact h5 v hv hm⟩
  calc 5*n+1 ≤ 6*n := by omega
    _ ≤ 6*(K*(C.card+D)) := by omega
    _ = _ := by ring

theorem Presc.mono {C : Finset V} {r : V} {K K' : ℕ} {side : V → Prop} {π : ℕ} (h : Presc T Mk D C r K side π) (hK : K ≤ K') : Presc T Mk D C r K' side π := fun τ => by
  obtain ⟨f, t, ρ, n, a, S, h1, h2, h3, h4, h5⟩ := h τ
  exact ⟨f, t, ρ, n, a, S, h1, h2, h3, h4.trans (Nat.mul_le_mul_right _ hK), h5⟩

/-- Any prescribed side for one vertex. -/
theorem Presc.orient {C : Finset V} {r u : V} {K : ℕ} {side : V → Prop} {π : ℕ} (h : Presc T Mk D C r K side π) (s : Prop) : ∃ side' π', (side' u ↔ s) ∧ Presc T Mk D C r (6*K) side' π' := by
  by_cases hs : side u ↔ s
  · exact ⟨side, π, hs, h.mono (by omega)⟩
  · exact ⟨_, _, by tauto, h.flip⟩

/-- **Merging prescriptions.** -/
theorem Presc.merge {CF CB : Finset V} {rF u w : V} {K : ℕ} {sF sB : V → Prop} {πF πB : ℕ} (hF : Presc T Mk D CF rF K sF πF) (hB : Presc T Mk D CB w K sB πB) (hu : u ∈ CF)
    (hd : Disjoint CF CB) (hcut : (inner T (CF.disjUnion CB hd)).val = s(u, w) ::ₘ ((inner T CF).val + (inner T CB).val)) (hsu : sF u) (hsw : ¬ sB w) (hD : D % 2 = 1) :
    Presc T Mk D (CF.disjUnion CB hd) rF (200*K+101) (fun v => if v ∈ CF then sF v else sB v) ((πF+πB+1)%2) := fun τ => by
  obtain ⟨f1, t1, ρ1, n1, a1, F, ft, fs, fπ, fn, α, fα⟩ := hF τ
  obtain ⟨g1, s1, σ1, m1, b1, B, bt, bs, bπ, bn, β, bβ⟩ := hB fun v => τ v - if sB v then (a1:ℤ) else n1 - a1
  -- the free parameter equalizes the errors
  obtain ⟨c, hc⟩ : ∃ c : ℤ, c = α - β - (2*(m1 + 2*n1) + (g1 w - b1) - f1 u) := ⟨_, rfl⟩
  obtain ⟨δ, hδ, hδD⟩ : ∃ δ : ℕ, δ < D ∧ (D:ℤ) ∣ 2*δ - c := by
    refine ⟨((((D:ℤ)+1)/2*c) % D).toNat, by have := Int.emod_lt_of_pos (((D:ℤ)+1)/2*c) (show (0:ℤ) < D by omega); omega, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have h1 := Int.emod_add_ediv (((D:ℤ)+1)/2*c) D
    have h2 : 2*(((D:ℤ)+1)/2) = D + 1 := by omega
    refine ⟨c - 2*(((D:ℤ)+1)/2*c / D), ?_⟩
    linear_combination 2*h1 + c*h2
  obtain ⟨f, t, ρ, n, a, y, S, ht, hn, hπ, hCF, hCB⟩ := mergeZ F B hu hd hcut ((fs u hu).2 hsu) ft (fun h => hsw ((bs w B.root).1 h)) bt δ
  refine ⟨f, t, ρ, n, a, S, ht, fun v hv => ?_, by omega, ?_, α + y, fun v hv hm => ?_⟩
  · by_cases h : v ∈ CF
    · show _ ↔ if v ∈ CF then sF v else sB v
      rw [(hCF v h).1, if_pos h, fs v h]
    · have h' : v ∈ CB := (Finset.mem_disjUnion.1 hv).resolve_left h
      show _ ↔ if v ∈ CF then sF v else sB v
      rw [(hCB v h').1, if_neg h, bs v h']
  · rw [Finset.card_disjUnion]
    have h1 : K*(CF.card + D) + K*(CB.card + D) = K*(CF.card + CB.card + D) + K*D := by ring
    have h2 : K*D ≤ K*(CF.card + CB.card + D) := Nat.mul_le_mul_left K (Nat.le_add_left _ _)
    have h3 : (200*K+101)*(CF.card + CB.card + D) = 200*(K*(CF.card + CB.card + D)) + 101*(CF.card + CB.card + D) := by ring
    omega
  · by_cases h : v ∈ CF
    · rw [(hCF v h).2, show dz a1 (f1 v) + y - τ v - (α + y) = dz a1 (f1 v) - τ v - α by ring]; exact fα v h hm
    · have h' : v ∈ CB := (Finset.mem_disjUnion.1 hv).resolve_left h
      have h1 := bβ v h' hm
      have h2 : (if g1 v < b1 then (a1:ℤ) else n1 - a1) = if sB v then (a1:ℤ) else n1 - a1 := if_congr (bs v h') rfl rfl
      rw [(hCB v h').2, h2]
      have h3 := dvd_add h1 hδD
      rw [hc] at h3
      convert h3 using 1; ring

/-- Extension of an alpha core, without a condition on the tail. -/
theorem extend0 {C : Finset V} {r : V} {f : V → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n a : ℕ} (hr : r ∈ C) (hb : ρ 0 = f r) (ha : IsAlpha (seedL C f t ρ) (seedE T C f t ρ) n a) {N c : ℕ} {P : ℕ → ℕ}
    (hP : IsAlpha (pathV N P) (pathE N P) N c) (hN : 1 ≤ N) (hy : ρ t < a) (hP0 : P 0 = c + ρ t) (hc : c + ρ t < N) :
    Seed T C r ((· + c) ∘ f) (t + N) (tcat t ((· + c) ∘ ρ) (raise c n) P) (n + N) (c + a) where
  root := hr
  base := by rw [tcat_le (Nat.zero_le _)]; simp only [Function.comp, hb]
  tail_pos := by omega
  alpha := by
    have h := ha.blockJoin hP hy hc
    have hr : raise c n (P 0) = c + ρ t + n := by rw [hP0, raise, if_neg (by omega)]
    have hE : seedE T C ((· + c) ∘ f) (t + N) (tcat t ((· + c) ∘ ρ) (raise c n) P) =
        s(ρ t + c, c + ρ t + n) ::ₘ ((seedE T C f t ρ).map (Sym2.map (· + c)) + (pathE N P).map (Sym2.map (raise c n))) := by
      rw [← seedE_comp]
      simp only [seedE]
      rw [pathE_tcat _ _ _ _ _ hN, hr]
      simp only [Function.comp, Multiset.add_cons, add_assoc]
    rw [seedL_tcat, seedL_comp, hE]
    exact h

/-- A seed of a path piece at any of its vertices. -/
theorem path_seed {C : Finset V} {r : V} {m : ℕ} {v : ℕ → V} (hm : 1 ≤ m) (hv : Set.InjOn v (Finset.range m : Set ℕ)) (hC : C = (Finset.range m).image v)
    (hE : (inner T C).val = (range (m-1)).map fun k => s(v k, v (k+1))) (hr : r ∈ C) : ∃ f t ρ n a, Seed T C r f t ρ n a ∧ ρ t < a ∧ n = 3*m := by
  obtain ⟨w, hw⟩ := exists_isEO (m/2) (m%2) 0 (by omega) (by omega) (by omega)
  have hA := hw.isAlpha (by omega)
  rw [show 2*(m/2) + m%2 = m by omega] at hA
  let f0 : V → ℕ := fun x => rank (m/2) w (Function.invFunOn v (Finset.range m : Set ℕ) x)
  have hf0 : ∀ k < m, f0 (v k) = rank (m/2) w k := fun k hk => by
    show rank _ w (Function.invFunOn v _ (v k)) = _
    rw [hv.leftInvOn_invFunOn (by simpa using hk)]
  have h1 : C.val.map f0 = pathV m (rank (m/2) w) := by
    rw [hC, Finset.image_val_of_injOn hv, map_map]
    exact map_congr rfl fun k hk => hf0 k (by simpa using hk)
  have h2 : (inner T C).val.map (Sym2.map f0) = pathE m (rank (m/2) w) := by
    rw [hE, map_map]
    refine map_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    simp only [Function.comp, Sym2.map_pair_eq]
    rw [hf0 k (by omega), hf0 (k+1) (by omega)]
  rw [← h1, ← h2] at hA
  -- make the root low
  obtain ⟨f1, a, hf1, hlow⟩ : ∃ f1 a, IsAlpha (C.val.map f1) ((inner T C).val.map (Sym2.map f1)) m a ∧ f1 r < a := by
    by_cases h : f0 r < m/2
    · exact ⟨f0, _, hA, h⟩
    · have h3 : f0 r < m := by
        have : f0 r ∈ C.val.map f0 := mem_map_of_mem f0 hr
        rw [hA.labels] at this; exact mem_range.1 this
      refine ⟨BoundedSkeleton.compl m ∘ f0, _, by have := hA.complement; rw [map_map, map_map] at this; rw [Sym2.map_comp]; exact this, ?_⟩
      simp only [Function.comp, BoundedSkeleton.compl]; omega
  have hlt : f1 r < m := by have := hf1.cut_le; omega
  obtain ⟨w', hw'⟩ := exists_isEO m 0 (f1 r) (by norm_num) (by omega) (by omega)
  have hA' := hw'.isAlpha (by norm_num)
  simp only [add_zero] at hA'
  have S := extend0 (T := T) (C := C) (f := f1) (t := 0) (ρ := fun _ => f1 r) hr rfl (by simpa [seedL, seedE, pathE] using hf1) hA' (by omega) hlow (by rw [hw'.rank_first]) (by show m + f1 r < 2*m; omega)
  refine ⟨_, _, _, _, _, S, ?_, by omega⟩
  rw [show 0 + 2*m = 0 + 1 + (2*m-1) by omega, tcat_gt]
  have := hw'.rank_last (by norm_num) (by omega)
  rw [if_pos rfl] at this
  simp only [add_zero] at this
  rw [this, raise, if_pos hlt]; omega

/-- A tree cut into path pieces with at most one mark each, by `c` cuts; `r` is the base. -/
inductive Pieces (T : SimpleGraph V) (Mk : Set V) : ℕ → Finset V → V → Prop
  | one {C : Finset V} {r : V} {m : ℕ} {v : ℕ → V} (hm : 1 ≤ m) (hv : Set.InjOn v (Finset.range m : Set ℕ)) (hC : C = (Finset.range m).image v)
      (hE : (inner T C).val = (range (m-1)).map fun k => s(v k, v (k+1))) (hr : r ∈ C) (h1 : ∀ x ∈ C, ∀ y ∈ C, x ∈ Mk → y ∈ Mk → x = y) : Pieces T Mk 0 C r
  | join {c₁ c₂ : ℕ} {CF CB : Finset V} {r u w : V} (F : Pieces T Mk c₁ CF r) (B : Pieces T Mk c₂ CB w) (hu : u ∈ CF) (hd : Disjoint CF CB)
      (hcut : (inner T (CF.disjUnion CB hd)).val = s(u, w) ::ₘ ((inner T CF).val + (inner T CB).val)) : Pieces T Mk (c₁+c₂+1) (CF.disjUnion CB hd) r

/-- The constant for `c` cuts. -/
def Kc : ℕ → ℕ
  | 0 => 3
  | c + 1 => 200*(6*Kc c) + 101

theorem Kc_mono : Monotone Kc := monotone_nat_of_le_succ fun c => by rw [Kc]; omega

/-- **PREDEF, up to a common error.** -/
theorem Pieces.presc {c : ℕ} {C : Finset V} {r : V} (h : Pieces T Mk c C r) (hD : D % 2 = 1) : ∃ side π, Presc T Mk D C r (Kc c) side π := by
  induction h with
  | @one C r m v hm hv hC hE hr h1 =>
    obtain ⟨f, t, ρ, n, a, S, ht, hn⟩ := path_seed hm hv hC hE hr
    refine ⟨fun v => f v < a, n % 2, fun τ => ⟨f, t, ρ, n, a, S, ht, fun _ _ => Iff.rfl, rfl, ?_, ?_⟩⟩
    · rw [hC, Finset.card_image_of_injOn hv, Finset.card_range, hn, Kc]; omega
    · by_cases h : ∃ x ∈ C, x ∈ Mk
      · obtain ⟨x, hx, hxm⟩ := h
        exact ⟨dz a (f x) - τ x, fun v hv hm => by rw [h1 v hv x hx hm hxm, sub_self]; exact dvd_zero _⟩
      · exact ⟨0, fun v hv hm => absurd ⟨v, hv, hm⟩ h⟩
  | @join c₁ c₂ CF CB r u w F B hu hd hcut ihF ihB =>
    obtain ⟨sF, πF, hF⟩ := ihF
    obtain ⟨sB, πB, hB⟩ := ihB
    obtain ⟨sF', πF', h1, hF'⟩ := (hF.mono (Kc_mono (show c₁ ≤ c₁+c₂ by omega))).orient (u := u) True
    obtain ⟨sB', πB', h2, hB'⟩ := (hB.mono (Kc_mono (show c₂ ≤ c₁+c₂ by omega))).orient (u := w) False
    exact ⟨_, _, hF'.merge hB' hu hd hcut (h1.2 trivial) (fun h => h2.1 h) hD⟩

/-- **PREDEF.** Exact residues at any large order of the right parity, with margin `X D` for all indices and deficits. -/
theorem Presc.exact {C : Finset V} {r : V} {K : ℕ} {side : V → Prop} {π : ℕ} (h : Presc T Mk D C r K side π) (hD : 0 < D) (X : ℕ) (τ : V → ℤ) {n : ℕ} (hπ : n % 2 = π)
    (hn : (7*K+6*X+6)*(C.card + D) ≤ n) : ∃ f t ρ a, Seed T C r f t ρ n a ∧ ρ t < a ∧ (∀ v ∈ C, f v < a ↔ side v) ∧ (∀ v ∈ C, v ∈ Mk → (D:ℤ) ∣ dz a (f v) - τ v) ∧
      (∀ v ∈ C, (X*D:ℤ) ≤ dz a (f v) ∧ X*D ≤ f v ∧ f v + X*D < n) ∧ X*D ≤ ρ t ∧ (X*D:ℤ) ≤ dz a (ρ t) := by
  obtain ⟨f, t, ρ, n₁, a, S, h1, h2, h3, h4, err, h5⟩ := h τ
  have ha := S.alpha.cut_le
  have hyt := S.ρ_lt (le_refl t)
  obtain ⟨E, hE⟩ : ∃ E, E = X*D := ⟨_, rfl⟩
  obtain ⟨j, hj, hjD⟩ : ∃ j : ℕ, j < D ∧ (D:ℤ) ∣ err + (n₁ + E + j) := by
    refine ⟨((-(err + n₁ + E)) % D).toNat, by have := Int.emod_lt_of_pos (-(err + n₁ + E)) (show (0:ℤ) < D by omega); omega, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have := Int.emod_add_ediv (-(err + n₁ + E)) D
    exact ⟨-(-(err + n₁ + E) / D), by linear_combination this⟩
  obtain ⟨v₁, hv₁⟩ : ∃ v₁, v₁ = n₁ + E + j := ⟨_, rfl⟩
  obtain ⟨ρ₂, S₂, t₂, -⟩ := S.invertAppendEven h1 (v := v₁) (by omega)
  have hbig : 7*n₁ + 6*E + 6*D ≤ n := by
    refine le_trans ?_ hn
    have e1 : (7*K+6*X+6)*(C.card + D) = 7*(K*(C.card+D)) + 6*(X*C.card) + 6*(X*D) + 6*(C.card + D) := by ring
    rw [e1, hE]; omega
  obtain ⟨v₂, hv₂⟩ : ∃ v₂, n = n₁ + 2*v₁ + 2*v₂ := ⟨(n - n₁ - 2*v₁)/2, by omega⟩
  obtain ⟨ρ₃, S₃, t₃, -⟩ := S₂.appendEven (by rw [t₂]; omega) (v := v₂) (by rw [t₂]; omega)
  rw [← hv₂] at S₃
  have hfv : ∀ v, ((· + v₂) ∘ fun z => if f z < a then f z else f z + 2*v₁) v = (if f v < a then f v else f v + 2*v₁) + v₂ := fun v => rfl
  have hdz : ∀ v, dz (v₂ + (v₁ + a)) (((· + v₂) ∘ fun z => if f z < a then f z else f z + 2*v₁) v) = dz a (f v) + v₁ := fun v => by rw [hfv, dz_add, dz_up]
  have hpos : ∀ v, 0 ≤ dz a (f v) := fun v => by unfold dz; split_ifs <;> omega
  refine ⟨_, _, _, _, S₃, by rw [t₃, t₂]; omega, fun v hv => ?_, fun v hv hm => ?_, fun v hv => ⟨?_, ?_, ?_⟩, by rw [t₃, t₂, ← hE]; omega, ?_⟩
  · rw [hfv, ← h2 v hv]; split_ifs <;> omega
  · rw [hdz]
    have := dvd_add (h5 v hv hm) hjD
    convert this using 1; rw [hv₁]; push_cast; ring
  · rw [hdz]; have := hpos v; have e : (X*D:ℤ) = E := by rw [hE]; push_cast; ring
    rw [e]; omega
  · rw [hfv, ← hE]; split_ifs <;> omega
  · have := S.f_lt hv; rw [hfv, ← hE]; split_ifs <;> omega
  · have e : (X*D:ℤ) = E := by rw [hE]; push_cast; ring
    rw [t₃, t₂, e, dz, if_pos (by omega)]; push_cast; omega

end LargeTrees.LongChains
