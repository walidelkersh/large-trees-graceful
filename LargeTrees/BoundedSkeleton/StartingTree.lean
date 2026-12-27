import LargeTrees.BoundedSkeleton.JoinTips
import LargeTrees.BoundedSkeleton.SubdividedSkeletons

/-!
# Chain labellings and the starting tree (Younso, `fixed.tex`, "Starting tree")

A graceful labelling of a subdivided skeleton (parent array `π`, chain lengths `L`) is recorded by
chain label functions: chain `i` reads `c i 0, …, c i (L i)` from skeleton vertex `π i` to skeleton
vertex `i + 1`. The labels of the `N + 1` vertices are exactly `0..N` and the edge lengths `1..N`.

`start`: with chain `0` deleted, both sides get seeds (`side_seed`), the seeds are prepared
(`Seed.tipPrep`) and block joined; the joining edge and the two tails form chain `0`, whose length
is at least `2D` and has any prescribed residue modulo four. All other chains keep their lengths.
-/

namespace LargeTrees.BoundedSkeleton

open Multiset
open scoped Classical

/-- Label of skeleton vertex `v`: `R` for the root, else the far end of chain `v - 1`. -/
def skl (L : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (R v : ℕ) : ℕ := if v = 0 then R else c (v - 1) (L (v - 1))

/-- Graceful chain labelling of the subdivided skeleton with `m` chains. -/
structure IsChains (m : ℕ) (π L : ℕ → ℕ) (c : ℕ → ℕ → ℕ) (R N : ℕ) : Prop where
  start : ∀ i < m, c i 0 = skl L c R (π i)
  labels : {R} + ∑ i ∈ Finset.range m, (range (L i)).map (fun j => c i (j + 1)) = range (N + 1)
  lengths : (∑ i ∈ Finset.range m, pathE (L i + 1) (c i)).map len = lens (N + 1)

theorem map_fsum {ι α β : Type*} (F : α → β) (s : Finset ι) (g : ι → Multiset α) :
    (∑ i ∈ s, g i).map F = ∑ i ∈ s, (g i).map F :=
  map_sum (Multiset.mapAddMonoidHom F) g s

theorem map_range_succ' {α : Type*} (h : ℕ → α) :
    ∀ s, (range (s + 1)).map h = h 0 ::ₘ (range s).map fun k => h (k + 1)
  | 0 => by simp only [range_succ, range_zero, map_cons, map_zero]
  | s + 1 => by
    rw [range_succ (s + 1), map_cons, map_range_succ' h s, range_succ s, map_cons]
    exact cons_swap _ _ _

theorem pathE_rev (s : ℕ) (σ : ℕ → ℕ) : pathE (s + 1) (fun k => σ (s - k)) = pathE (s + 1) σ := by
  simp only [pathE, Nat.add_sub_cancel]
  rw [← map_range_rev s fun k => s(σ k, σ (k + 1))]
  refine map_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  show s(σ (s - j), σ (s - (j + 1))) = s(σ (s - 1 - j), σ (s - 1 - j + 1))
  rw [Sym2.eq_swap, show s - (j + 1) = s - 1 - j by omega, show s - 1 - j + 1 = s - j by omega]

theorem pathV_rev (s : ℕ) (σ : ℕ → ℕ) : pathV (s + 1) (fun k => σ (s - k)) = pathV (s + 1) σ := by
  rw [pathV, pathV, ← map_range_rev (s + 1) σ]
  simp only [Nat.add_sub_cancel]

variable {π ℓ : ℕ → ℕ}

theorem done_ne {i₀ k i : ℕ} {b : Bool} (h : i ∈ done π i₀ b k) : i ≠ i₀ :=
  (Finset.mem_filter.1 h).2.1

/-- Splitting the chains `0, …, m-1` into chain `0` and the two sides. -/
theorem sum_sides {M : Type*} [AddCommMonoid M] (g : ℕ → M) : ∀ m, 1 ≤ m →
    ∑ i ∈ Finset.range m, g i = g 0 + ∑ i ∈ done π 0 false m, g i + ∑ i ∈ done π 0 true m, g i
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [done, Finset.filter_singleton]
  | k + 1 + 1, _ => by
    rw [Finset.sum_range_succ, sum_sides g (k + 1) (by omega), done_succ (k := k + 1) (b := false),
      done_succ (k := k + 1) (b := true)]
    cases hb : onB π 0 (k + 1 + 1) <;> simp [Finset.sum_insert, not_mem_done] <;> abel

theorem mem_core_iff (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) {i₀ k : ℕ} {b : Bool} {x : ℕ × ℕ} :
    x ∈ core π ℓ i₀ b k ↔ x = sroot ℓ i₀ b ∨ ∃ i ∈ done π i₀ b k, x ∈ piece ℓ i := by
  have : x ∈ core π ℓ i₀ b k ↔ x ∈ (core π ℓ i₀ b k).val := Iff.rfl
  rw [this, core_val hπ hℓ, Multiset.mem_add, Multiset.mem_singleton, Finset.mem_sum]
  rfl

theorem core_disjoint (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) (k : ℕ) :
    Disjoint (core π ℓ 0 false k) (core π ℓ 0 true k) := by
  refine Finset.disjoint_left.2 fun x hA hB => ?_
  rw [mem_core_iff hπ hℓ] at hA hB
  have h0 := hℓ 0
  have hsA : sroot ℓ 0 false = (0, 0) := rfl
  have hsB : sroot ℓ 0 true = (0, ℓ 0) := rfl
  rcases hA with rfl | ⟨i, hi, hxi⟩ <;> rcases hB with h | ⟨j, hj, hxj⟩
  · rw [hsA, hsB] at h
    have := congrArg Prod.snd h
    simp only at this
    omega
  · rw [hsA, mem_piece] at hxj
    exact absurd hxj.2.1 (by norm_num)
  · subst h
    rw [hsB, mem_piece] at hxi
    exact done_ne hi hxi.1.symm
  · rw [mem_piece] at hxi hxj
    have hij : i = j := by omega
    subst hij
    have h1 := (Finset.mem_filter.1 hi).2.2
    have h2 := (Finset.mem_filter.1 hj).2.2
    rw [h1] at h2
    exact absurd h2 (by decide)

/-- **Starting tree (F.2).** For a skeleton with `m ≥ 1` chains, chain `0` can be given any length
`≥ 2D` in a prescribed class modulo four (keeping all other chain lengths) so that the subdivided
skeleton is graceful, with `N + 1` vertices bounded in terms of the other chain lengths and `D`. -/
theorem start (hπ : ∀ i, π i ≤ i) (hℓ : ∀ i, 1 ≤ ℓ i) {m : ℕ} (hm : 1 ≤ m) (D r : ℕ) :
    ∃ L c R N, IsChains m π L c R N ∧ 2 * D ≤ L 0 ∧ L 0 % 4 = r % 4 ∧
      (∀ i, i ≠ 0 → L i = ℓ i) ∧
      N + 1 ≤ 256 * (2 * (2048 ^ m * (2 + ∑ i ∈ Finset.range m, (ℓ i + 1))) + D + 1) := by
  obtain ⟨fA, tA, ρA, nA, aA, SA, hnA⟩ := side_seed hπ hℓ 0 false m
  obtain ⟨fB, tB, ρB, nB, aB, SB, hnB⟩ := side_seed hπ hℓ 0 true m
  obtain ⟨f, t, ρ, n₁, a₁, g, s, σ, n₂, c, A, B, hy, hσ, hD, hr, hn⟩ := SA.tipPrep SB D r
  have hd := core_disjoint hπ hℓ m
  obtain ⟨F, hF⟩ : ∃ F : ℕ × ℕ → ℕ, ∀ z,
      F z = if z ∈ core π ℓ 0 false m then f z + c else raise c n₁ (g z) := ⟨_, fun _ => rfl⟩
  have hFA : ∀ z ∈ core π ℓ 0 false m, F z = f z + c := fun z hz => by rw [hF, if_pos hz]
  have hFB : ∀ z ∈ core π ℓ 0 true m, F z = raise c n₁ (g z) := fun z hz => by
    rw [hF, if_neg (Finset.disjoint_right.1 hd hz)]
  obtain ⟨ch, hch0, hchi⟩ : ∃ ch : ℕ → ℕ → ℕ,
      ch 0 = tcat t ((· + c) ∘ ρ) (raise c n₁) (fun k => σ (s - k)) ∧
      ∀ i, i ≠ 0 → ch i = fun j => F (cv π ℓ i j) :=
    ⟨fun i => if i = 0 then tcat t ((· + c) ∘ ρ) (raise c n₁) (fun k => σ (s - k))
      else fun j => F (cv π ℓ i j), by simp, fun i hi => by simp [hi]⟩
  obtain ⟨L, hL0, hLi⟩ : ∃ L : ℕ → ℕ, L 0 = t + s + 1 ∧ ∀ i, i ≠ 0 → L i = ℓ i :=
    ⟨fun i => if i = 0 then t + s + 1 else ℓ i, by simp, fun i hi => by simp [hi]⟩
  have hx₂ : c + ρ t < n₂ := by rw [← hσ]; exact B.ρ_lt le_rfl
  have J := IsAlpha.blockJoin A.alpha B.alpha hy hx₂
  have hn1 : 1 ≤ n₁ := by have := A.alpha.cut_le; omega
  have hr' : raise c n₁ (σ s) = c + ρ t + n₁ := by
    rw [hσ, raise, if_neg (Nat.not_lt.2 (Nat.le_add_right c (ρ t)))]
  -- vertex labels
  have hLs : ∀ b, ∀ i ∈ done π 0 b m,
      (range (L i)).map (fun j => ch i (j + 1)) = (piece ℓ i).val.map F := by
    intro b i hi
    have hi0 := done_ne hi
    rw [hLi i hi0, hchi i hi0, piece_val, map_map]
    refine map_congr rfl fun j _ => ?_
    simp [cv]
  have hCv : ∀ b, (core π ℓ 0 b m).val.map F =
      {F (sroot ℓ 0 b)} + ∑ i ∈ done π 0 b m, (piece ℓ i).val.map F := by
    intro b
    rw [core_val hπ hℓ 0 b m, Multiset.map_add, map_singleton, map_fsum]
  have hJA : (seedL (core π ℓ 0 false m) f t ρ).map (· + c) =
      (core π ℓ 0 false m).val.map F + (range t).map (fun k => ρ (k + 1) + c) := by
    rw [seedL, Multiset.map_add, map_map, map_map]
    congr 1
    exact map_congr rfl fun z hz => by rw [Function.comp_apply, hFA z hz]
  have hJB : (seedL (core π ℓ 0 true m) g s σ).map (raise c n₁) =
      (core π ℓ 0 true m).val.map F + (range s).map (fun k => raise c n₁ (σ (k + 1))) := by
    rw [seedL, Multiset.map_add, map_map, map_map]
    congr 1
    exact map_congr rfl fun z hz => by rw [Function.comp_apply, hFB z hz]
  have hT0 : (range (L 0)).map (fun j => ch 0 (j + 1)) =
      (range t).map (fun k => ρ (k + 1) + c) +
        (F (sroot ℓ 0 true) ::ₘ (range s).map fun k => raise c n₁ (σ (k + 1))) := by
    have h := seedL_tcat (∅ : Finset (ℕ × ℕ)) (fun _ => 0) t (s + 1) ((· + c) ∘ ρ) (raise c n₁)
      (fun k => σ (s - k))
    simp only [seedL, Finset.empty_val, Multiset.map_zero, zero_add] at h
    rw [hL0, show t + s + 1 = t + (s + 1) by ring, hch0, h, pathV_rev, pathV, map_range_succ' σ s,
      map_cons, map_map, B.base, ← hFB _ B.root]
    all_goals rfl
  -- edges
  have hEs : ∀ b, ∀ i ∈ done π 0 b m,
      pathE (L i + 1) (ch i) = (chainEdges π ℓ i).map (Sym2.map F) := by
    intro b i hi
    have hi0 := done_ne hi
    rw [hLi i hi0, hchi i hi0, pathE, chainEdges, map_map, Nat.add_sub_cancel]
    refine map_congr rfl fun j _ => ?_
    simp [Sym2.map_pair_eq]
  have hIv : ∀ b, (inner (subG π ℓ (· ≠ 0)) (core π ℓ 0 b m)).val.map (Sym2.map F) =
      ∑ i ∈ done π 0 b m, (chainEdges π ℓ i).map (Sym2.map F) := by
    intro b
    rw [inner_core_val hπ hℓ 0 b m, map_fsum]
  have hJEA : (seedE (subG π ℓ (· ≠ 0)) (core π ℓ 0 false m) f t ρ).map (Sym2.map (· + c)) =
      (inner (subG π ℓ (· ≠ 0)) (core π ℓ 0 false m)).val.map (Sym2.map F) +
        pathE (t + 1) ((· + c) ∘ ρ) := by
    rw [← seedE_comp, seedE, ← map_inner_congr (f := (· + c) ∘ f) (f' := F) hFA]
  have hJEB : (seedE (subG π ℓ (· ≠ 0)) (core π ℓ 0 true m) g s σ).map (Sym2.map (raise c n₁)) =
      (inner (subG π ℓ (· ≠ 0)) (core π ℓ 0 true m)).val.map (Sym2.map F) +
        (pathE (s + 1) σ).map (Sym2.map (raise c n₁)) := by
    rw [← seedE_comp, seedE, ← map_inner_congr (f := raise c n₁ ∘ g) (f' := F) hFB, pathE_comp]
  have hE0 : pathE (L 0 + 1) (ch 0) = pathE (t + 1) ((· + c) ∘ ρ) +
      (s(ρ t + c, c + ρ t + n₁) ::ₘ (pathE (s + 1) σ).map (Sym2.map (raise c n₁))) := by
    rw [hL0, hch0, show t + s + 1 + 1 = t + (s + 1) + 1 by ring,
      pathE_tcat t (s + 1) _ _ _ (by omega), pathE_rev]
    refine congrArg (_ + ·) (congrArg (· ::ₘ _) ?_)
    show s(ρ t + c, raise c n₁ (σ (s - 0))) = _
    rw [Nat.sub_zero, hr']
  refine ⟨L, ch, F (sroot ℓ 0 false), n₁ + n₂ - 1, ⟨?_, ?_, ?_⟩, by omega, by rw [hL0]; exact hr,
    hLi, ?_⟩
  · intro i hi
    by_cases hi0 : i = 0
    · subst hi0
      have hp : π 0 = 0 := Nat.le_zero.1 (hπ 0)
      rw [hp, skl, if_pos rfl, hch0, tcat_le (Nat.zero_le t), Function.comp_apply, A.base,
        hFA _ A.root]
    · rw [hchi i hi0]
      show F (cv π ℓ i 0) = skl L ch (F (sroot ℓ 0 false)) (π i)
      rw [cv, if_pos rfl]
      rcases Nat.eq_zero_or_pos (π i) with hp | hp
      · rw [hp, skl, if_pos rfl]
        rfl
      · obtain ⟨w, hw⟩ : ∃ w, π i = w + 1 := ⟨π i - 1, by omega⟩
        rw [hw, skl, if_neg (Nat.succ_ne_zero w), Nat.add_sub_cancel]
        by_cases hw0 : w = 0
        · subst hw0
          rw [hL0, hch0, show t + s + 1 = t + 1 + s by ring, tcat_gt]
          simp only [Nat.sub_self]
          rw [B.base, ← hFB _ B.root]
          rfl
        · rw [hLi w hw0, hchi w hw0]
          show F (skel ℓ (w + 1)) = F (cv π ℓ w (ℓ w))
          rw [cv, if_neg (by have := hℓ w; omega)]
          simp [skel]
  · rw [show n₁ + n₂ - 1 + 1 = n₁ + n₂ by omega, ← J.labels, sum_sides (π := π) _ m hm]
    rw [Finset.sum_congr rfl (hLs false), Finset.sum_congr rfl (hLs true), hT0, hJA, hJB,
      hCv false, hCv true, ← singleton_add]
    abel
  · rw [show n₁ + n₂ - 1 + 1 = n₁ + n₂ by omega, ← J.lengths]
    congr 1
    rw [sum_sides (π := π) _ m hm]
    rw [Finset.sum_congr rfl (hEs false), Finset.sum_congr rfl (hEs true), hE0, hJEA, hJEB,
      hIv false, hIv true]
    simp only [← singleton_add]
    abel
  · generalize 2048 ^ m * (2 + ∑ i ∈ Finset.range m, (ℓ i + 1)) = X at hnA hnB ⊢
    omega

end LargeTrees.BoundedSkeleton
