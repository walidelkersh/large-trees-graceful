import LargeTrees.BoundedSkeleton.ChainLengths
import LargeTrees.BoundedSkeleton.RootedTrees

/-!
# Class 1: trees with a bounded skeleton

`fixed.tex` F.1 (compactness), done directly. Root the tree at the midpoint of a longest chain
(`far_root`), cut it into chains (`graceful_of_chains`), pick a scale `F_s` with no chain length in
`[N / F_{s+1}, N / F_s)` (pigeonhole over `M + 2` scales), call the chains above the gap long, and
apply `chainsCore` with `D = 5p`, `p` large for that scale.
-/

open Finset SimpleGraph RandomTree
open scoped Classical

namespace LargeTrees.BoundedSkeleton

/-- Constants of scale `F` for at most `M1` chains. -/
def pOf (M1 F : ℕ) : ℕ := 2 * (480 * M1 * F + 24 * M1) + 1
def aOf (M1 F : ℕ) : ℕ := 5 * (480 * M1 * F + 24 * M1) + 2
def DOf (M1 F : ℕ) : ℕ := 5 * pOf M1 F
def KOf (M1 F : ℕ) : ℕ :=
  7500 * DOf M1 F ^ 2 * 401 ^ (aOf M1 F + 1) * (600 * DOf M1 F + 1) ^ aOf M1 F
def BOf (M1 : ℕ) : ℕ := 512 * 2048 ^ M1 * M1
def AOf (M1 F : ℕ) : ℕ :=
  256 * (2 * (2048 ^ M1 * (2 + M1 * (2 * DOf M1 F + 4))) + DOf M1 F + 1) + DOf M1 F + 10

/-- The scales. -/
def Fs (M1 : ℕ) : ℕ → ℕ
  | 0 => 4 * M1 + 4
  | s + 1 => 2 * KOf M1 (Fs M1 s) * BOf M1 + Fs M1 s + 1

theorem aOf_spec (M1 F : ℕ) : 2 * aOf M1 F + 1 = DOf M1 F ∧ 2 * aOf M1 F + 1 = 5 * pOf M1 F := by
  simp only [aOf, DOf, pOf]; omega

theorem Fs_strictMono (M1 : ℕ) : StrictMono (Fs M1) :=
  strictMono_nat_of_lt_succ fun s => by simp only [Fs]; omega

theorem D_ge (M1 F : ℕ) : 480 * M1 * F ≤ DOf M1 F := by simp only [DOf, pOf]; omega

theorem K_ge {M1 : ℕ} (F : ℕ) (hM : 1 ≤ M1) : 2 * F ≤ KOf M1 F := by
  have hD : 1 ≤ DOf M1 F := by simp only [DOf, pOf]; omega
  have hF : F ≤ DOf M1 F := by
    have := D_ge M1 F
    have : F ≤ 480 * M1 * F := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h1 : 1 ≤ 401 ^ (aOf M1 F + 1) * (600 * DOf M1 F + 1) ^ aOf M1 F :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  have h2 : DOf M1 F ≤ DOf M1 F ^ 2 := by nlinarith
  calc 2 * F ≤ 7500 * DOf M1 F ^ 2 * 1 := by nlinarith
    _ ≤ 7500 * DOf M1 F ^ 2 * (401 ^ (aOf M1 F + 1) * (600 * DOf M1 F + 1) ^ aOf M1 F) :=
        Nat.mul_le_mul_left _ h1
    _ = KOf M1 F := by simp only [KOf]; ring

/-- **Gap.** Among `M1 + 1` consecutive scales one has no chain length in `[N / F_{s+1}, N / F_s)`,
given at most `M1` chains and chain `0` above all scales. -/
theorem gap_level {m M1 N : ℕ} (hm : m ≤ M1) (F : ℕ → ℕ) (hF : Monotone F) (ℓ : ℕ → ℕ)
    (hl0 : N ≤ ℓ 0 * F 0) :
    ∃ s ≤ M1, ∀ i < m, N ≤ ℓ i * F s ∨ ℓ i * F (s + 1) < N := by
  by_contra hcon
  push_neg at hcon
  choose g hg using fun s : Fin (M1 + 1) => hcon s.val (by omega)
  have hg0 : ∀ s, g s ≠ 0 := fun s h => by
    have := (hg s).2.1
    rw [h] at this
    have : ℓ 0 * F 0 ≤ ℓ 0 * F s.val := Nat.mul_le_mul_left _ (hF (Nat.zero_le _))
    omega
  have hinj : Function.Injective g := by
    intro s s' h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have h1 := (hg s).2.2
      have h2 := (hg s').2.1
      rw [h] at h1
      have : ℓ (g s') * F (s.val + 1) ≤ ℓ (g s') * F s'.val := Nat.mul_le_mul_left _ (hF hlt)
      omega
    · have h1 := (hg s').2.2
      have h2 := (hg s).2.1
      rw [← h] at h1
      have : ℓ (g s) * F (s'.val + 1) ≤ ℓ (g s) * F s.val := Nat.mul_le_mul_left _ (hF hlt)
      omega
  have hmap : ∀ s, g s ∈ (Finset.range m).erase 0 := fun s =>
    Finset.mem_erase.2 ⟨hg0 s, Finset.mem_range.2 (hg s).1⟩
  have := Finset.card_le_card_of_injOn (s := Finset.univ) g (fun s _ => hmap s) (fun s _ s' _ h => hinj h)
  rw [Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_range.2 (by
    by_contra h0; push_neg at h0
    have := (hg 0).1; omega)), Finset.card_range] at this
  omega

/-- Size threshold for at most `M1` chains. -/
def nOf (M1 : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (M1 + 1), 2 * KOf M1 (Fs M1 s) * AOf M1 (Fs M1 s) + M1 + 2

set_option maxHeartbeats 1000000 in
/-- **Bounded chain count.** At most `M1` chains, total length `N ≥ nOf M1`, chain `0` of length
`≥ N / F_0`: a graceful chain labelling exists. -/
theorem chains_bounded {M1 m N : ℕ} {π ℓ : ℕ → ℕ} (hM : 1 ≤ M1) (hm : m ≤ M1)
    (hπ : ∀ i, π i ≤ i) (hℓ1 : ∀ i, 1 ≤ ℓ i) (hsum : ∑ i ∈ Finset.range m, ℓ i = N)
    (hN : nOf M1 ≤ N) (hl0 : N ≤ ℓ 0 * Fs M1 0) : ∃ c R, IsChains m π ℓ c R N := by
  have hN2 : M1 + 2 ≤ N := le_trans (by simp only [nOf]; omega) hN
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; rw [Finset.range_zero, Finset.sum_empty] at hsum; omega
    · exact h
  obtain ⟨s, hsM, hgap⟩ := gap_level hm (Fs M1) (Fs_strictMono M1).monotone ℓ hl0
  have hF1 : Fs M1 (s + 1) = 2 * KOf M1 (Fs M1 s) * BOf M1 + Fs M1 s + 1 := rfl
  have hF0s : Fs M1 0 ≤ Fs M1 s := (Fs_strictMono M1).monotone (Nat.zero_le s)
  have hF00 : Fs M1 0 = 4 * M1 + 4 := rfl
  set F := Fs M1 s with hF
  set D := DOf M1 F with hD
  set K := KOf M1 F with hK
  have hFpos : 1 ≤ F := by omega
  set Lg := (Finset.range m).filter (fun i => N ≤ ℓ i * F) with hLg
  have h0Lg : 0 ∈ Lg := Finset.mem_filter.2 ⟨Finset.mem_range.2 hm1,
    le_trans hl0 (Nat.mul_le_mul_left _ hF0s)⟩
  obtain ⟨e, idx, he1, he2, hmono⟩ := enum 0 Lg id (Set.injOn_id _)
  set k := Lg.card with hk
  have hkpos : 1 ≤ k := Finset.card_pos.2 ⟨0, h0Lg⟩
  have he0 : e 0 = 0 := by
    by_contra hne
    have h1 := he1 0 hkpos
    have := hmono 0 h0Lg (e 0) h1.1 (Nat.pos_of_ne_zero hne)
    rw [h1.2] at this
    omega
  have hkm : k ≤ m := le_trans (Finset.card_filter_le _ _) (Finset.card_range m).le
  obtain ⟨sh, hsh⟩ : ∃ sh : ℕ → ℕ, sh = fun i => if i ∈ Lg then 0 else ℓ i := ⟨_, rfl⟩
  have hT : ∑ i ∈ Finset.range m, (trimL k D e ℓ i + 1) ≤
      M1 * (2 * D + 4) + ∑ i ∈ Finset.range m, sh i := by
    calc ∑ i ∈ Finset.range m, (trimL k D e ℓ i + 1)
        ≤ ∑ i ∈ Finset.range m, ((2 * D + 4) + sh i) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : ∃ β < k, e β = i
          · have ht : trimL k D e ℓ i = 2 * D + (ℓ i - 2 * D) % 4 := by
              unfold trimL; exact if_pos h
            have := Nat.mod_lt (ℓ i - 2 * D) (by norm_num : 4 > 0)
            omega
          · have ht : trimL k D e ℓ i = ℓ i := by unfold trimL; exact if_neg h
            have hiL : i ∉ Lg := fun hi => h ⟨idx i, (he2 i hi).1, (he2 i hi).2⟩
            rw [ht, hsh]
            beta_reduce
            rw [if_neg hiL]
            omega
      _ = m * (2 * D + 4) + ∑ i ∈ Finset.range m, sh i := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ M1 * (2 * D + 4) + ∑ i ∈ Finset.range m, sh i :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _
  have hS : Fs M1 (s + 1) * ∑ i ∈ Finset.range m, sh i ≤ M1 * N := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.range m, Fs M1 (s + 1) * sh i ≤ ∑ i ∈ Finset.range m, N :=
          Finset.sum_le_sum fun i hi => by
            rw [hsh]
            beta_reduce
            split_ifs with hiL
            · simp
            · rcases hgap i (Finset.mem_range.1 hi) with h | h
              · exact absurd (Finset.mem_filter.2 ⟨hi, h⟩) hiL
              · rw [mul_comm]; exact h.le
      _ = m * N := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ M1 * N := Nat.mul_le_mul_right _ hm
  obtain ⟨X, hXdef⟩ : ∃ X, X = 256 * (2 * (2048 ^ m * (2 + ∑ i ∈ Finset.range m,
      (trimL k D e ℓ i + 1))) + D + 1) + D + 10 := ⟨_, rfl⟩
  have hXA : X ≤ AOf M1 F + 512 * 2048 ^ M1 * ∑ i ∈ Finset.range m, sh i := by
    have hP : 2048 ^ m ≤ 2048 ^ M1 := Nat.pow_le_pow_right (by norm_num) hm
    have := Nat.mul_le_mul hP (Nat.add_le_add_left hT 2)
    rw [hXdef]
    simp only [AOf]
    linarith [this]
  have hKA : 2 * K * AOf M1 F ≤ N := by
    refine le_trans ?_ hN
    have := Finset.single_le_sum (f := fun s => 2 * KOf M1 (Fs M1 s) * AOf M1 (Fs M1 s))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hsM))
    simp only [nOf]
    linarith [this]
  have hB : 2 * K * BOf M1 ≤ Fs M1 (s + 1) := by rw [hF1]; omega
  have hKS : 2 * K * (512 * 2048 ^ M1 * ∑ i ∈ Finset.range m, sh i) ≤ N := by
    have h1 := Nat.mul_le_mul_right (∑ i ∈ Finset.range m, sh i) hB
    have h2 : M1 * (2 * K * (512 * 2048 ^ M1 * ∑ i ∈ Finset.range m, sh i)) =
        2 * K * BOf M1 * ∑ i ∈ Finset.range m, sh i := by simp only [BOf]; ring
    exact Nat.le_of_mul_le_mul_left (by rw [h2]; linarith [h1, hS]) (by omega : 0 < M1)
  have hKX : K * X ≤ N := by
    have h1 := Nat.mul_le_mul_left (2 * K) hXA
    have e1 : 2 * K * (AOf M1 F + 512 * 2048 ^ M1 * ∑ i ∈ Finset.range m, sh i) =
        2 * K * AOf M1 F + 2 * K * (512 * 2048 ^ M1 * ∑ i ∈ Finset.range m, sh i) := by ring
    rw [e1] at h1
    linarith [h1, hKA, hKS]
  have hlong : ∀ β < k, 240 * k * N + D * X ≤ D * ℓ (e β) := by
    intro β hβ
    have hL : N ≤ ℓ (e β) * F := (Finset.mem_filter.1 (he1 β hβ).1).2
    have hK2 : 2 * F ≤ K := K_ge F hM
    have h2X : 2 * X ≤ ℓ (e β) := by
      have : F * (2 * X) ≤ F * ℓ (e β) := by
        calc F * (2 * X) = (2 * F) * X := by ring
          _ ≤ K * X := Nat.mul_le_mul_right _ hK2
          _ ≤ N := hKX
          _ ≤ ℓ (e β) * F := hL
          _ = F * ℓ (e β) := by ring
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hDg : 480 * M1 * F ≤ D := D_ge M1 F
    have h1 : 480 * k * N ≤ D * ℓ (e β) := by
      calc 480 * k * N ≤ 480 * k * (ℓ (e β) * F) := Nat.mul_le_mul_left _ hL
        _ = (480 * k * F) * ℓ (e β) := by ring
        _ ≤ (480 * M1 * F) * ℓ (e β) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_left _ (le_trans hkm hm)))
        _ ≤ D * ℓ (e β) := Nat.mul_le_mul_right _ hDg
    have h2 : D * (2 * X) ≤ D * ℓ (e β) := Nat.mul_le_mul_left _ h2X
    linarith [h1, h2]
  have hG : 24 * (k - 1) < pOf M1 F := by simp only [pOf]; omega
  have hspec := aOf_spec M1 F
  exact chainsCore hπ hℓ1 hm1 hspec.2 hspec.1 (by simp only [aOf]; omega) hkpos hG e
    (fun β hβ => Finset.mem_range.1 (Finset.mem_filter.1 (he1 β hβ).1).1) he0
    (fun β hβ β' hβ' h => by rw [← (he1 β hβ).2, ← (he1 β' hβ').2, h]) hsum.symm
    (le_of_eq hXdef.symm) hKX hlong

/-- **Class 1 core.** Every tree with at most `M` skeleton edges and enough vertices is graceful. -/
theorem bounded_graceful (M : ℕ) : ∃ n₀, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n), G.IsTree →
    LargeTrees.m G ≤ M → Graceful G := by
  refine ⟨nOf (M + 1) + 1, fun n hn G ht hmG => ?_⟩
  have hNn : nOf (M + 1) ≤ n - 1 := by omega
  have hN2 : M + 3 ≤ n - 1 := le_trans (by simp only [nOf]; omega) hNn
  have hsk : (LargeTrees.skel G).card ≤ M + 1 := by unfold LargeTrees.m at hmG; omega
  have h2 : ∀ (z : Fin n), ∀ v, v ∉ insert z (LargeTrees.skel G) → G.degree v = 2 := fun z v hv => by
    have : v ∉ LargeTrees.skel G := fun h => hv (Finset.mem_insert_of_mem h)
    simpa [LargeTrees.skel] using this
  have hsub : ∀ z : Fin n, (insert z (LargeTrees.skel G)).erase z ⊆ LargeTrees.skel G := fun z =>
    Finset.erase_insert_subset z _
  obtain ⟨z0, -⟩ : ∃ z0 : Fin n, True := ⟨⟨0, by omega⟩, trivial⟩
  obtain ⟨R0⟩ := Prune.rooted ht z0
  have hz0 : z0 ∈ insert z0 (LargeTrees.skel G) := Finset.mem_insert_self _ _
  have hsum0 := sum_upLen R0 (h2 z0) hz0
  have hm0 : ((insert z0 (LargeTrees.skel G)).erase z0).card ≤ M + 1 :=
    le_trans (Finset.card_le_card (hsub z0)) hsk
  have hne : ((insert z0 (LargeTrees.skel G)).erase z0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at hsum0
    omega
  obtain ⟨w, hw, hwL⟩ := Finset.exists_le_of_sum_le hne (f := fun _ => n - 1)
    (g := fun w => ((insert z0 (LargeTrees.skel G)).erase z0).card * upLen R0 (insert z0 (LargeTrees.skel G)) w)
    (le_of_eq (by rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, hsum0]))
  have hwS := Finset.mem_erase.1 hw
  have hL : 2 ≤ upLen R0 (insert z0 (LargeTrees.skel G)) w := by
    by_contra hcon
    have : ((insert z0 (LargeTrees.skel G)).erase z0).card * upLen R0 (insert z0 (LargeTrees.skel G)) w ≤
        ((insert z0 (LargeTrees.skel G)).erase z0).card * 1 := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨-, hfar⟩ := far_root R0 ht (h2 z0) hz0 hwS.1 hL
  obtain ⟨R'⟩ := Prune.rooted ht (R0.p^[upLen R0 (insert z0 (LargeTrees.skel G)) w / 2] w)
  obtain ⟨m', π, ℓ, hm', hπ, hℓ1, hsum, hfirst, hfin⟩ :=
    graceful_of_chains R' (Finset.mem_insert_self _ (LargeTrees.skel G)) (h2 _)
  have hm'M : m' ≤ M + 1 := hm' ▸ le_trans (Finset.card_le_card (hsub _)) hsk
  have hm'pos : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h | h
    · rw [h, Finset.range_zero, Finset.sum_empty] at hsum; omega
    · exact h
  obtain ⟨x, hx, hxr⟩ := hfirst hm'pos
  have hxS : x ∈ insert z0 (LargeTrees.skel G) := Finset.mem_insert_of_mem (hsub _ hx)
  have hU : upLen R0 (insert z0 (LargeTrees.skel G)) w / 2 ≤ ℓ 0 := le_trans (hfar x hxS) hxr
  have hl0 : n - 1 ≤ ℓ 0 * Fs (M + 1) 0 := by
    show n - 1 ≤ ℓ 0 * (4 * (M + 1) + 4)
    have h1 := hℓ1 0
    have h3 : upLen R0 (insert z0 (LargeTrees.skel G)) w ≤ 2 * ℓ 0 + 1 := by omega
    have h4 := Nat.mul_le_mul hm0 h3
    have h5 := Nat.mul_le_mul_left (M + 1) h1
    nlinarith [h4, hwL, h5]
  obtain ⟨c, R, hC⟩ := chains_bounded (M1 := M + 1) (by omega) hm'M hπ hℓ1 hsum hNn hl0
  exact hfin c R hC

/-- **Class 1** (`fixed.tex`, Appendix F): no sequence of failures has bounded skeleton. -/
theorem class1_holds : ∀ S, Failures S → ¬ Class1 S := by
  rintro S ⟨hF, hT⟩ ⟨M, hM⟩
  obtain ⟨n₀, hn₀⟩ := bounded_graceful M
  obtain ⟨j, hj⟩ := (hT.eventually (Filter.eventually_ge_atTop n₀)).exists
  exact (hF j).2 (hn₀ _ hj _ (hF j).1 (hM j))

end LargeTrees.BoundedSkeleton
