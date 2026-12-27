import LargeTrees.LongChains.Deficits.PathInterpolation
import LargeTrees.LongChains.Deficits.TailTip

/-!
# Classes 3/4: prescribed residues along a path (Younso, `prescribed_deficits.tex` §§3–4)

`block`: an endpoint order with entry `s`, width between `s` and `1.5 s`, and prescribed residues modulo `D` at a bounded number of early
positions. `interp`: the same at a bounded number of positions of a long path that lie in short clusters far apart.
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset
open scoped Classical

/-- A seed on an interval of the ray with the tail at its end is an alpha path. -/
theorem ray_path {u t n a : ℕ} {f ρ : ℕ → ℕ} (hu : 1 ≤ u) (S : Seed ray (Ico 0 u) (u-1) f t ρ n a) :
    IsAlpha (pathV (u+t) fun k => if k < u then f k else ρ (k-(u-1))) (pathE (u+t) fun k => if k < u then f k else ρ (k-(u-1))) n a := by
  have h := S.alpha
  have h1 : seedL (Ico 0 u) f t ρ = pathV (u+t) fun k => if k < u then f k else ρ (k-(u-1)) := by
    rw [seedL, pathV, Multiset.range_add, Multiset.map_add, Multiset.map_map]
    congr 1
    · rw [← range_eq_Ico]; exact Multiset.map_congr rfl fun k hk => (if_pos (Multiset.mem_range.1 hk)).symm
    · refine Multiset.map_congr rfl fun k _ => ?_
      show _ = if u + k < u then _ else ρ (u+k-(u-1))
      rw [if_neg (by omega), show u+k-(u-1) = k+1 by omega]
  have h2 : seedE ray (Ico 0 u) f t ρ = pathE (u+t) fun k => if k < u then f k else ρ (k-(u-1)) := by
    rw [seedE]
    show _ = (Multiset.range (u+t-1)).map _
    rw [show u+t-1 = (u-1)+t by omega, Multiset.range_add, Multiset.map_add, inner_ray, Multiset.map_map, Multiset.map_map, Nat.sub_zero]
    congr 1
    · refine Multiset.map_congr rfl fun k hk => ?_
      have hk := Multiset.mem_range.1 hk
      show s(f (0+k), f (0+(k+1))) = s(if k < u then f k else _, if k+1 < u then f (k+1) else _)
      rw [if_pos (by omega), if_pos (by omega), zero_add, zero_add]
    · rw [pathE, Nat.add_sub_cancel]
      refine Multiset.map_congr rfl fun k _ => ?_
      have h3 : ∀ j, (if u-1+j < u then f (u-1+j) else ρ (u-1+j-(u-1))) = ρ j := fun j => by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rw [if_pos (by omega), add_zero, S.base]
        · rw [if_neg (by omega), show u-1+j-(u-1) = j by omega]
      show _ = s(if u-1+k < u then f (u-1+k) else ρ (u-1+k-(u-1)), if u-1+(k+1) < u then f (u-1+(k+1)) else ρ (u-1+(k+1)-(u-1)))
      rw [h3, h3]
  rw [← h1, ← h2]; exact h

/-- The constant for a block with `c` marks. -/
def Kb (c : ℕ) : ℕ := 2*(7*(6*Kc c)+6)+4

/-- Prescribable at even orders. -/
theorem Pieces.even {V : Type*} {T : SimpleGraph V} {Mk : Set V} {D c : ℕ} {C : Finset V} {r : V} (P : Pieces T Mk c C r) (hD : D % 2 = 1) : ∃ side, Presc T Mk D C r (6*Kc c) side 0 := by
  obtain ⟨side, π, h⟩ := P.presc hD
  have hπ : π < 2 := by obtain ⟨f, t, ρ, n, a, -, -, -, h3, -⟩ := h 0; omega
  rcases (show π = 0 ∨ π = 1 by omega) with rfl | rfl
  · exact ⟨side, h.mono (by omega)⟩
  · exact ⟨_, h.flip⟩

/-- Both parities of the order. -/
theorem Pieces.par {V : Type*} {T : SimpleGraph V} {Mk : Set V} {D c : ℕ} {C : Finset V} {r : V} (P : Pieces T Mk c C r) (hD : D % 2 = 1) (n : ℕ) : ∃ side, Presc T Mk D C r (6*Kc c) side (n % 2) := by
  obtain ⟨side, π, h⟩ := P.presc hD
  have hπ : π < 2 := by obtain ⟨f, t, ρ, n, a, -, -, -, h3, -⟩ := h 0; omega
  by_cases h1 : π = n % 2
  · exact ⟨side, h1 ▸ h.mono (by omega)⟩
  · exact ⟨_, (show (π+1)%2 = n % 2 by omega) ▸ h.flip⟩

/-- **Block.** -/
theorem block {D : ℕ} (hD : D % 2 = 1) {c u s : ℕ} (hu : 1 ≤ u) (hs : Kb c*(u+D) ≤ s) (M : Finset ℕ) (hM : M.card ≤ c) (hMu : ∀ h ∈ M, h < u) (hM0 : 0 ∉ M) (y : ℕ → ℤ) :
    ∃ B v, s < B ∧ 2*B < 3*s ∧ IsEO B 0 s v ∧ ∀ h ∈ M, (D:ℤ) ∣ v h - y h := by
  obtain ⟨c', hc', P⟩ := ray_pieces (insert 0 M) (lo := 0) c u (by omega) ((card_filter_le _ _).trans ((card_insert_le _ _).trans (by omega)))
  obtain ⟨side, h⟩ := P.even hD
  have h := h.mono (Nat.mul_le_mul_left 6 (Kc_mono hc'))
  obtain ⟨b, hb⟩ : ∃ b, b = (7*(6*Kc c)+6)*(u+D) := ⟨_, rfl⟩
  have hbs : 2*b + 4*(u+D) ≤ s := by refine le_trans (le_of_eq ?_) hs; rw [hb, Kb]; ring
  have hb1 : 1 ≤ b := by rw [hb]; exact Nat.mul_pos (by omega) (by omega)
  obtain ⟨f, t, ρ, a, S, ht, -, hres, -⟩ := h.exact (by omega) 0 (fun h => if h = 0 then 0 else (s:ℤ) - y h) (n := 2*b) (by omega) (by
    rw [Nat.card_Ico, hb, Nat.sub_zero]; have : 0 < (7*(6*Kc c)+6)*(u+D) := Nat.mul_pos (by omega) (by omega)
    simp only [mul_zero, add_zero]; omega)
  have hn := (cut_eq S ht).1
  rw [Nat.card_Ico, Nat.sub_zero] at hn
  have A1 := ray_path hu S
  rw [← hn] at A1
  obtain ⟨hab, -⟩ := isEO_of_alpha hb1 A1
  have hf : ∀ h < u, f h < 2*b := fun h hh => S.f_lt (mem_Ico.2 ⟨Nat.zero_le _, hh⟩)
  have hix : ∀ z < 2*b, (ixo (2*b) a z : ℤ) = b - 1 - dz a z := fun z hz => by unfold ixo dz; split_ifs <;> omega
  have hix0 := hix _ (hf 0 (by omega))
  have h0b : ixo (2*b) a (f 0) < b := by have := hf 0 (by omega); unfold ixo; split_ifs <;> omega
  obtain ⟨w, hw⟩ : ∃ w, w = s - ixo (2*b) a (f 0) := ⟨_, rfl⟩
  obtain ⟨ρ', S', -, -⟩ := S.appendEven ht (v := w) (by omega)
  have A2 := ray_path hu S'
  rw [show u + (t + 2*w) = 2*(b+w) by omega, show 2*b + 2*w = 2*(b+w) by ring] at A2
  obtain ⟨-, E⟩ := isEO_of_alpha (by omega) A2
  have hsh : ∀ h < u, ixo (2*(b+w)) (w+a) (if h < u then ((· + w) ∘ f) h else ρ' (h-(u-1))) = ixo (2*b) a (f h) + w := fun h hh => by
    have := hf h hh
    rw [if_pos hh]; show ixo _ _ (f h + w) = _
    unfold ixo; split_ifs <;> omega
  rw [hsh 0 (by omega), show ixo (2*b) a (f 0) + w = s by omega] at E
  refine ⟨b+w, _, by omega, by omega, E, fun h hh => ?_⟩
  have hhu := hMu h hh
  have h0 : h ≠ 0 := fun h0 => hM0 (h0 ▸ hh)
  have r0 := hres 0 (mem_Ico.2 ⟨le_rfl, by omega⟩) (mem_coe.2 (mem_insert_self _ _))
  have r1 := hres h (mem_Ico.2 ⟨Nat.zero_le _, hhu⟩) (mem_coe.2 (mem_insert_of_mem hh))
  rw [if_pos rfl] at r0
  rw [if_neg h0] at r1
  show (D:ℤ) ∣ (ixo (2*(b+w)) (w+a) (if h < u then ((· + w) ∘ f) h else ρ' (h-(u-1))) : ℤ) - y h
  rw [hsh h hhu, Nat.cast_add, hix _ (hf h hhu)]
  have hws : (w:ℤ) = s - ixo (2*b) a (f 0) := by omega
  have := dvd_sub r0 r1
  convert this using 1; rw [hws, hix0]; ring

/-- **Interpolation.** Marks at most `G` apart or at least `4 t` apart (in half-positions), away from both ends. -/
theorem interp {D k G t : ℕ} (hD : D % 2 = 1) (ht : Kb k*(2*G+4+D) ≤ t) : ∀ n ≤ k, ∀ (M : Finset ℕ) (B : ℕ) (y : ℕ → ℤ), M.card = n → t < B → (∀ h ∈ M, t + 2 ≤ h/2 ∧ h/2 + 4*t ≤ B) →
    (∀ h ∈ M, ∀ h' ∈ M, h/2 ≤ h'/2 → h'/2 ≤ h/2 + G ∨ h/2 + 4*t ≤ h'/2) → ∃ v, IsEO B 0 t v ∧ ∀ h ∈ M, (D:ℤ) ∣ v h - y h := by
  have ht4 : 4*(2*G+4+D) ≤ t := (Nat.mul_le_mul_right _ (by unfold Kb; omega)).trans ht
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hnk M B y hMn htB hend hdich
    rcases M.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨v, hv⟩ := exists_isEO B 0 t (by omega) (by omega) (by omega)
      exact ⟨v, hv, fun h hh => absurd hh (not_mem_empty h)⟩
    obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = M.min' hne := ⟨_, rfl⟩
    have hm0 : h₀ ∈ M := hh₀ ▸ min'_mem _ _
    have hmin : ∀ h ∈ M, h₀ ≤ h := fun h hh => hh₀ ▸ min'_le _ _ hh
    have e0 := hend h₀ hm0
    obtain ⟨A, hA⟩ : ∃ A, A = h₀/2 - 1 := ⟨_, rfl⟩
    obtain ⟨w₀, hw₀⟩ := exists_isEO A 0 t (by omega) (by omega) (by omega)
    let M1 := M.filter fun h => h/2 ≤ h₀/2 + G
    have hM1 : ∀ h ∈ M1, 2*A + 2 ≤ h ∧ h - 2*A < 2*G+4 := fun h hh => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hh; have := hmin h h1; omega
    obtain ⟨b, v₁, hb1, hb2, E₁, hv₁⟩ := block hD (c := k) (u := 2*G+4) (s := t) (by omega) ht (M1.image (· - 2*A)) (card_image_le.trans ((card_filter_le _ _).trans (by omega)))
      (fun h hh => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hh; exact (hM1 j hj).2) (fun hh => by obtain ⟨j, hj, h1⟩ := mem_image.1 hh; have := hM1 j hj; omega) fun h => y (h + 2*A) - A
    let M2 := M.filter fun h => ¬ h/2 ≤ h₀/2 + G
    have hM2 : ∀ h ∈ M2, h ∈ M ∧ h₀/2 + 4*t ≤ h/2 := fun h hh => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hh
      exact ⟨h1, (hdich h₀ hm0 h h1 (Nat.div_le_div_right (hmin h h1))).resolve_left h2⟩
    have hinj : Set.InjOn (· - 2*(A+b)) (M2 : Set ℕ) := fun x hx z hz h => by
      have h1 := (hM2 x (mem_coe.1 hx)).2; have h2 := (hM2 z (mem_coe.1 hz)).2; simp only at h; omega
    have hcard : (M2.image (· - 2*(A+b))).card < n := by
      rw [card_image_of_injOn hinj, ← hMn]
      exact card_lt_card (filter_ssubset.2 ⟨h₀, hm0, by simp⟩)
    obtain ⟨v₂, E₂, hv₂⟩ := ih _ hcard (by omega) (M2.image (· - 2*(A+b))) (B - A - b) (fun h => y (h + 2*(A+b)) - (A+b)) rfl (by omega)
      (fun h hh => by obtain ⟨j, hj, rfl⟩ := mem_image.1 hh; obtain ⟨h1, h2⟩ := hM2 j hj; have := hend j h1; omega)
      (fun h hh h' hh' hle => by
        obtain ⟨j, hj, rfl⟩ := mem_image.1 hh; obtain ⟨i, hi, rfl⟩ := mem_image.1 hh'
        obtain ⟨h1, h2⟩ := hM2 j hj; obtain ⟨h3, h4⟩ := hM2 i hi
        have h5 := hdich j h1 i h3; omega)
    have E := hw₀.concat (by omega) (by omega) (E₁.concat (by omega) (by omega) E₂ (by omega)) (by omega)
    rw [show A + (b + (B - A - b)) = B by omega] at E
    refine ⟨_, E, fun h hh => ?_⟩
    by_cases h1 : h/2 ≤ h₀/2 + G
    · have h2 := hM1 h (mem_filter.2 ⟨hh, h1⟩)
      have h3 := hv₁ (h - 2*A) (mem_image.2 ⟨h, mem_filter.2 ⟨hh, h1⟩, rfl⟩)
      rw [BoundedSkeleton.concat, if_neg (by omega), BoundedSkeleton.concat, if_pos (by omega)]
      rw [show h - 2*A + 2*A = h by omega] at h3
      convert h3 using 1; push_cast; ring
    · have h2 := hM2 h (mem_filter.2 ⟨hh, h1⟩)
      have h3 := hv₂ (h - 2*(A+b)) (mem_image.2 ⟨h, mem_filter.2 ⟨hh, h1⟩, rfl⟩)
      rw [BoundedSkeleton.concat, if_neg (by omega), BoundedSkeleton.concat, if_neg (by omega), show h - 2*A - 2*b = h - 2*(A+b) by omega]
      rw [show h - 2*(A+b) + 2*(A+b) = h by omega] at h3
      convert h3 using 1; push_cast; ring

end LargeTrees.LongChains
