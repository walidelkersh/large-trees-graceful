import LargeTrees.LongChains.Start.Cores
import LargeTrees.LongChains.Start.StartTree

/-!
# Classes 3/4: the start tree inside `G` (Younso, `bounded_degree_arbitrary_chains.tex` §§2–3, `unrestricted_quotient_start.tex` §1)

`StartT`: everything the quotient step and `Lift` read from the start. `StartT.of_seed`: a seed on a core of `G` whose tail is a path of `G`
gives it, once the vertices with outside neighbours have the right residues. `free_start`: the start with a free vertex at `x` (bounded
degrees), forward (`p > 0`) or backward (`p = 0`).
-/

namespace LargeTrees.LongChains
open LargeTrees.BoundedSkeleton Finset SimpleGraph RandomTree
open scoped Classical

variable {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n}

/-- The assigned tree `A` with labels `g`, cut tip `a₀` at quotient depth `q`, inner interval `[l, l + HD + 2e)`, `N` exterior ranks on each side. -/
structure StartT (G : SimpleGraph (Fin n)) (H N q : ℕ) (W e b l : ℤ) (A : Finset (Fin n)) (g : Fin n → ℤ) (EA : Multiset (Fin n × Fin n)) (a₀ : Fin n) : Prop where
  l0 : 0 ≤ l
  l1 : l + (H*(2*W+1) + 2*e) ≤ n
  lab : A.val.map g = (Ico 0 l).val + (Ico (l + (H*(2*W+1) + 2*e)) (n:ℤ)).val
  start : ∀ y ∈ EA, y.1 ∈ A ∧ y.2 ∈ A ∧ G.Adj y.1 y.2
  startL : EA.map (fun y => |g y.1 - g y.2|) = (Ico (H*(2*W+1) + 2*e + 1) (n:ℤ)).val
  contact : ∀ v ∈ A, v ≠ a₀ → ∀ u ∉ A, G.Adj v u → ∃ γ : ℤ, g v = l + ((2*W+1)*γ + e + W/2 + b) ∧ (-N ≤ γ ∧ γ ≤ -1 ∨ H ≤ γ ∧ γ < H + N)
  tipA : a₀ ∈ A
  tip : 2*q ≤ H → |g a₀ - (l + port H W e (2*q-1) b)| = H*(2*W+1) + 2*e

/-- A path leaving the root goes down. -/
theorem tail_up (R : Prune.Rooted G x) {w : ℕ → Fin n} {t : ℕ} (w0 : w 0 = x) (wadj : ∀ k < t, G.Adj (w k) (w (k+1))) (winj : Set.InjOn w (Set.Iic t)) : ∀ k < t, R.p (w (k+1)) = w k := by
  intro k
  induction k with
  | zero => intro hk; have h := wadj 0 hk; rw [w0] at h ⊢; exact R.first h
  | succ k ih =>
    intro hk
    refine (R.all (wadj (k+1) hk)).resolve_left fun h => ?_
    have := winj (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) ((ih (by omega)).symm.trans h); omega

theorem StartT.of_seed {C : Finset (Fin n)} {f : Fin n → ℕ} {t : ℕ} {ρ : ℕ → ℕ} {n' a : ℕ} (S : Seed G C x f t ρ n' a) {w : ℕ → Fin n} (w0 : w 0 = x) (wadj : ∀ k < t, G.Adj (w k) (w (k+1)))
    (winj : Set.InjOn w (Set.Iic t)) (wC : ∀ k, 1 ≤ k → k ≤ t → w k ∉ C) {H N X D : ℕ} {W e b E : ℤ} (hD : (D:ℤ) = 2*W+1) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W)
    (hn : (n:ℤ) = n' + (H*(2*W+1) + 2*e)) (hN : (n':ℤ) = 2*(N*(2*W+1) - e) + E) (hE : |E| ≤ 2*W+1) (hCX : C.card + 2*D ≤ X*D)
    (hcC : ∀ v ∈ C, ∀ u ∉ C ∪ (range t).image (fun k => w (k+1)), G.Adj v u → (D:ℤ) ∣ dz a (f v) - cres W e b (f v < a) ∧ X*D ≤ f v ∧ f v + X*D < n')
    (hcT : ∀ k, 1 ≤ k → k < t → ∀ u ∉ C ∪ (range t).image (fun k => w (k+1)), G.Adj (w k) u → (D:ℤ) ∣ dz a (ρ k) - cres W e b (ρ k < a) ∧ X*D ≤ ρ k ∧ ρ k + X*D < n')
    (ht : ρ t < a) (hσ : (D:ℤ) ∣ dz a (ρ t) - (-1 + e - W/2 - b)) :
    ∃ g EA q, StartT G H N q W e b a (C ∪ (range t).image fun k => w (k+1)) g EA (w t) ∧ 1 ≤ q ∧ dz a (ρ t) = (2*W+1)*q - 1 + e - W/2 - b ∧ (∀ v ∈ C, g v = up a (H*(2*W+1) + 2*e) (f v)) ∧
      ∀ k ≤ t, g (w k) = up a (H*(2*W+1) + 2*e) (ρ k) := by
  obtain ⟨φ, p1, p2, p3, EA, p4, p5⟩ := Seed.embed S w0 wadj winj wC (A := C ∪ (range t).image fun k => w (k+1)) (fun v => by rw [mem_union, mem_image]; simp only [mem_range])
  have hSp : 0 ≤ (H:ℤ)*(2*W+1) + 2*e := by have : 0 ≤ (H:ℤ)*(2*W+1) := mul_nonneg (by omega) (by omega); omega
  have ha := S.alpha.cut_le
  obtain ⟨L1, L2⟩ := lift_labels hSp p3 ha (fun y hy => (p4 y hy).2.2.2) p5 (n := n) (by rw [hn])
  rw [hD] at hσ
  obtain ⟨q, q1, q2, q3⟩ := tip_rank he hb hW ht hσ
  obtain ⟨c1, c2⟩ := cut_eq S ht
  have hcard : (C.filter fun v => f v < a).card ≤ C.card := card_filter_le _ _
  have hXD : (X*D:ℤ) = ((X*D : ℕ) : ℤ) := by push_cast; ring
  obtain ⟨Y, hY⟩ : ∃ Y, Y = X*D := ⟨_, rfl⟩
  rw [← hY] at hCX
  obtain ⟨NN, hNN⟩ : ∃ NN : ℤ, NN = N*(2*W+1) := ⟨_, rfl⟩
  have hE1 := abs_le.1 hE
  -- quotient ranks of contacts
  have key : ∀ z : ℕ, (D:ℤ) ∣ dz a z - cres W e b (z < a) → Y ≤ z → z + Y < n' → ∃ γ : ℤ, up a (H*(2*W+1) + 2*e) z = a + ((2*W+1)*γ + e + W/2 + b) ∧ (-N ≤ γ ∧ γ ≤ -1 ∨ H ≤ γ ∧ γ < H + N) := fun z h1 h2 h3 => by
    rw [hD] at h1
    obtain ⟨γ, g1, g2, g3⟩ := contact_rank (H := H) he hb hW h1
    refine ⟨γ, g1, ?_⟩
    by_cases hz : z < a
    · obtain ⟨g4, g5⟩ := g2 hz
      refine .inl ⟨?_, g4⟩
      rw [dz, if_pos hz] at g5
      by_contra hc
      have h4 : (2*W+1)*(γ + N) ≤ (2*W+1)*(-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h5 : (2*W+1)*(γ + N) = (2*W+1)*γ + NN := by rw [hNN]; ring
      omega
    · obtain ⟨g4, g5⟩ := g3 (by omega)
      refine .inr ⟨g4, ?_⟩
      rw [dz, if_neg hz] at g5
      by_contra hc
      have h4 : (2*W+1)*N ≤ (2*W+1)*(γ - H) := mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h5 : (2*W+1)*N = NN := by rw [hNN]; ring
      omega
  refine ⟨fun v => up a (H*(2*W+1) + 2*e) (φ v), EA, q, ⟨by omega, by rw [hn]; omega, L1, fun y hy => ⟨(p4 y hy).1, (p4 y hy).2.1, (p4 y hy).2.2.1⟩, L2, fun v hv hne u hu huv => ?_, ?_, fun hq => ?_⟩, q1, q2,
    fun v hv => by simp only; rw [p1 v hv], fun k hk => by simp only; rw [p2 k hk]⟩
  · rcases mem_union.1 hv with h | h
    · obtain ⟨h1, h2, h3⟩ := hcC v h u hu huv
      rw [p1 v h]; exact key _ h1 (hY ▸ h2) (hY ▸ h3)
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
      have hk := mem_range.1 hk
      have hkt : k + 1 < t := lt_of_le_of_ne hk fun h => hne (by rw [h])
      obtain ⟨h1, h2, h3⟩ := hcT (k+1) (by omega) hkt u hu huv
      rw [p2 _ hkt.le]; exact key _ h1 (hY ▸ h2) (hY ▸ h3)
  · have := S.tail_pos
    exact mem_union_right _ (mem_image.2 ⟨t-1, mem_range.2 (by omega), by rw [show t-1+1 = t by omega]⟩)
  · rw [p2 t le_rfl]; exact q3 H hq

/-- **Start with a free vertex.** The core `C` is closed under parents, unmarked core vertices have one child, `x` has all its neighbours in the start; the tail `w` has its branches at positions `n₀ - |C| + 1 + h`, `h ∈ M`. -/
theorem free_start (R : Prune.Rooted G x) {Mk : Set (Fin n)} (hxM : x ∈ Mk) {c : ℕ} {C : Finset (Fin n)} (hx : x ∈ C) (hcl : ∀ v ∈ C, v ≠ x → R.p v ∈ C)
    (hch : ∀ v ∈ C, v ∉ Mk → ∃ u ∈ C, u ≠ x ∧ R.p u = v ∧ ∀ u' ∈ C, u' ≠ x → R.p u' = v → u' = u) (hc : (C.filter (· ∈ Mk)).card = c + 1)
    {k T X n₀ p H N D : ℕ} {W e b E : ℤ} (hD : (D:ℤ) = 2*W+1) (he : 0 ≤ e) (hb : 0 ≤ b) (hW : 2*b + 2*e ≤ W) (hu : IsCoprime (cf G C x x) D)
    (hn₀ : (7*(6*Kc c)+6*X+6)*(C.card + D) ≤ n₀) (hX : Kb k*(2*T+4+D) ≤ X*D) (hCX : C.card + 2*D ≤ X*D)
    (M : Finset ℕ) (hMk : M.card ≤ k) (hend : ∀ h ∈ M, n₀ + 2 ≤ h/2 ∧ h/2 + 4*n₀ ≤ p) (gap : ∀ h ∈ M, ∀ h' ∈ M, h/2 ≤ h'/2 → h'/2 ≤ h/2 + T ∨ h/2 + 4*n₀ ≤ h'/2) (hp : p = 0 ∨ n₀ < p)
    (hn : (n:ℤ) = (n₀ + 2*p : ℕ) + (H*(2*W+1) + 2*e)) (hN : ((n₀ + 2*p : ℕ):ℤ) = 2*(N*(2*W+1) - e) + E) (hE : |E| ≤ 2*W+1)
    {w : ℕ → Fin n} (w0 : w 0 = x) (wadj : ∀ k < n₀ + 2*p - C.card, G.Adj (w k) (w (k+1))) (winj : Set.InjOn w (Set.Iic (n₀ + 2*p - C.card))) (wC : ∀ k, 1 ≤ k → k ≤ n₀ + 2*p - C.card → w k ∉ C)
    (hxA : ∀ u, G.Adj x u → u ∈ C ∪ (range (n₀ + 2*p - C.card)).image fun k => w (k+1)) (hun : ∀ v ∈ C, v ∉ Mk → ∀ u, G.Adj v u → u ∈ C)
    (hbr : ∀ k, 1 ≤ k → k < n₀ + 2*p - C.card → ∀ u ∉ C ∪ (range (n₀ + 2*p - C.card)).image (fun k => w (k+1)), G.Adj (w k) u → ∃ h ∈ M, k = n₀ - C.card + 1 + h) :
    ∃ g EA l q, StartT G H N q W e b l (C ∪ (range (n₀ + 2*p - C.card)).image fun k => w (k+1)) g EA (w (n₀ + 2*p - C.card)) ∧ X ≤ q ∧ (q:ℤ)*D ≤ n₀ + D := by
  have hD1 : D % 2 = 1 := by omega
  obtain ⟨side, hP⟩ := (pieces_of_rooted R hxM c C hx hcl hch hc).par hD1 n₀
  obtain ⟨f, ρ, a, S, h1, h2, h3, h4, ⟨h5, h6, h7⟩, h8⟩ := hP.start hD1 hx hu (fun v hv hm => cf_free R hcl hv (fun h => hm (h ▸ hxM)) (hch v hv hm)) hn₀ hX M hMk hend gap hp
    (fun v => cres W e b (side v)) (-1 + e - W/2 - b) (fun h => cres W e b (h % 2 = 1))
  have H1 : ∀ v ∈ C, ∀ u ∉ C ∪ (range (n₀ + 2*p - C.card)).image (fun k => w (k+1)), G.Adj v u → (D:ℤ) ∣ dz a (f v) - cres W e b (f v < a) ∧ X*D ≤ f v ∧ f v + X*D < n₀ + 2*p := fun v hv u hu hvu => by
    have hvx : v ≠ x := fun h => hu (hxA u (h ▸ hvu))
    have hvM : v ∈ Mk := Classical.byContradiction fun h => hu (mem_union_left _ (hun v hv h u hvu))
    have h9 := h3 v hv hvM hvx
    simp only at h9
    rw [← propext (h2 v hv)] at h9
    exact ⟨h9, (h4 v hv).2⟩
  have H2 : ∀ j, 1 ≤ j → j < n₀ + 2*p - C.card → ∀ u ∉ C ∪ (range (n₀ + 2*p - C.card)).image (fun k => w (k+1)), G.Adj (w j) u →
      (D:ℤ) ∣ dz a (ρ j) - cres W e b (ρ j < a) ∧ X*D ≤ ρ j ∧ ρ j + X*D < n₀ + 2*p := fun j j1 j2 u hu hju => by
    obtain ⟨h, hh, rfl⟩ := hbr j j1 j2 u hu hju
    obtain ⟨g1, g2, g3⟩ := h8 h hh
    rw [← propext g2] at g1
    exact ⟨g1, g3⟩
  obtain ⟨g, EA, q, hS, q1, q2, -, -⟩ := StartT.of_seed S w0 wadj winj wC hD he hb hW hn hN hE hCX H1 H2 h1 h7
  refine ⟨g, EA, a, q, hS, ?_, ?_⟩
  · rw [q2, hD] at h5
    refine Nat.le_of_not_lt fun hc => ?_
    have h9 : (2*W+1)*(q:ℤ) ≤ (2*W+1)*(X-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h10 : (2*W+1)*((X:ℤ)-1) = X*(2*W+1) - (2*W+1) := by ring
    omega
  · rw [q2] at h6; rw [hD]; have : (q:ℤ)*(2*W+1) = (2*W+1)*q := mul_comm _ _; omega

end LargeTrees.LongChains
