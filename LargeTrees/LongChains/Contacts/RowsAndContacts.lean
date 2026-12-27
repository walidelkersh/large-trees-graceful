import LargeTrees.LongChains.Labelling.Main

/-!
# Class 4: rows and contacts together

`ConTree`: the vertices `hd z` that may receive the high label `z`, each joined by the link `lc z` to a site in `S₀` with the label `c z`, or to a vertex of the start with the label `c z < 0`; they have no role yet. **`Roles.con`**: vertices of this kind may be counted as already labelled.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour
open scoped Classical

variable {V 𝓛 I Γ : Type} [Fintype V] [Fintype 𝓛] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {ctr : Γ → V} {sd : Γ → Bool → V} {hub : V → Prop}

/-- Vertices for contacts. `S₀, q₀`: the labelled part with the sites. A site may also be a vertex of the start: then its label is outside `[0, H)` and the link has the form `.inl`. -/
structure ConTree {𝓡 : Type} (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S₀ : Finset V) (q₀ : V → ℕ) (tg : Fin H → Option (Fin H)) (ctr : Γ → V) (sd : Γ → Bool → V) (hub : V → Prop) (pt : V → Option (Prt 𝓡)) (hd : Fin H → V) (lc : Fin H → 𝓛) (c : Fin H → ℤ) : Prop where
  inj : ∀ z z' d d', tg d = some z → tg d' = some z' → hd z = hd z' → z = z'
  non : ∀ z d, tg d = some z → pt (hd z) = none
  lnk : ∀ z d, tg d = some z → (a (lc z) = .inl (c z) ∨ ∃ w ∈ S₀, a (lc z) = .inr w ∧ (q₀ w : ℤ) = c z) ∧ b (lc z) = hd z
  sole : ∀ z d, tg d = some z → ∀ l, b l = hd z → l = lc z
  kid : ∀ z d, tg d = some z → ∀ l, a l = .inr (hd z) → pt (b l) = none
  val : ∀ z d, tg d = some z → (z.1 : ℤ) = c z + d.1 ∧ 0 < d.1
  npl : ∀ z d, tg d = some z → ¬ Pln ctr sd hub (hd z)
  ngc : ∀ z d γ, tg d = some z → ctr γ ≠ hd z
  ngs : ∀ z d γ σ, tg d = some z → sd γ σ ≠ hd z

omit [Fintype V] in
/-- **More labelled vertices.** -/
theorem Roles.con {𝓡 : Type} {J Req : 𝓡 → Type} {f : ∀ ρ, Req ρ → Rq (J ρ)} {pv : ∀ ρ, J ρ → Option Bool → V} {S₀ Sc : Finset V} {v : ℕ → Bool → V} {e : ℕ → 𝓛} {m : ℕ} {u : I → Fin 8 → V} {ow : I → 𝓡} {γ₀ : Γ} {B : ℕ} {pt : V → Option (Prt 𝓡)}
    (R : Roles a b f pv S₀ v e m ctr sd hub u ow γ₀ B pt) (hn : ∀ w ∈ Sc, pt w = none) (hk : ∀ w ∈ Sc, ∀ l, a l = .inr w → pt (b l) = none) (hs : ∀ w ∈ Sc, ∀ l, b l = w → (∃ x, a l = .inl x) ∨ ∃ x ∈ S₀, a l = .inr x)
    (hp : ∀ w ∈ Sc, ¬ Pln ctr sd hub w) (hc : ∀ γ, ctr γ ∉ Sc) (hd : ∀ γ σ, sd γ σ ∉ Sc) : Roles a b f pv (S₀ ∪ Sc) v e m ctr sd hub u ow γ₀ B (fun w => if w ∈ Sc then some .z else pt w) := by
  have o {w} (h : w ∉ Sc) : (if w ∈ Sc then some Prt.z else pt w) = pt w := if_neg h
  have rr {w} (ρ) : (if w ∈ Sc then some Prt.z else pt w) = some (.row ρ) ↔ pt w = some (.row ρ) := by
    by_cases h : w ∈ Sc
    · rw [if_pos h, hn w h]; simp
    · rw [o h]
  have rs {w} (k) : (if w ∈ Sc then some Prt.z else pt w) = some (.res k) ↔ pt w = some (.res k) := by
    by_cases h : w ∈ Sc
    · rw [if_pos h, hn w h]; simp
    · rw [o h]
  have ch {l w} (h : a l = .inr w) (h0 : w ∉ S₀) : b l ∉ Sc := fun h1 => by rcases hs _ h1 l rfl with ⟨x, h2⟩ | ⟨x, h3, h2⟩ <;> rw [h] at h2 <;> cases h2; exact h0 h3
  have zS {w} (h : w ∈ S₀) : (if w ∈ Sc then some Prt.z else pt w) = some .z := by rw [(R.z w).2 h, ite_self]
  have pS {w} (h : Pln ctr sd hub w) : w ∉ Sc := fun h1 => hp w h1 h
  refine ⟨fun w => ?_, fun w ρ => (rr ρ).trans (R.row w ρ), fun w k => (rs k).trans (R.res w k), R.vi, fun l w h h1 h2 => ?_, R.he, fun l w k h h1 h2 => R.hl l w k h ((rs k).1 h1) ((rs k).1 h2), fun l x k h h' => R.ct l x k h ((rs k).1 h'), fun γ σ => ?_, fun γ k h => R.gv γ k ((rs k).1 h),
    fun γ ρ h => R.gr γ ρ ((rr ρ).1 h), fun γ σ l => ⟨fun h => ?_, fun h => ?_⟩, R.one, fun w hw => ?_, ?_, R.leaf, R.par, fun i j => ⟨(R.inL i j).1, ?_⟩, R.hE⟩
  · dsimp only
    by_cases h : w ∈ Sc
    · rw [if_pos h]; exact iff_of_true rfl (mem_union_right _ h)
    · rw [o h, R.z, mem_union, or_iff_left h]
  · dsimp only at h1 h2 ⊢
    by_cases h4 : b l ∈ Sc
    · rcases hs _ h4 l rfl with ⟨x, h6⟩ | ⟨x, h5, h6⟩ <;> rw [h] at h6 <;> cases h6
      exact .inl (by rw [zS h5, if_pos h4])
    rw [o h4] at h2 ⊢
    by_cases h3 : w ∈ Sc
    · exact absurd (hk w h3 l h) h2
    · rw [o h3] at h1 ⊢; exact R.sep l w h h1 h2
  · dsimp only; rw [o (hd γ σ), o (hc γ)]; exact R.gp γ σ
  · obtain ⟨p, h1, h2, h3⟩ := (R.sid γ σ l).1 h
    refine ⟨p, h1, h2, ?_⟩
    dsimp only; rw [o (hd γ σ), o (pS h2)]; exact h3
  · obtain ⟨h2, h3⟩ := (R.sid γ σ l).2 h
    refine ⟨h2, ?_⟩
    dsimp only; rw [o (hd γ σ), o (pS h2)]; exact h3
  · dsimp only at hw ⊢
    have h5 : w ∉ Sc := fun h => hw (if_pos h)
    rw [o h5] at hw
    refine (card_le_card fun l hl => ?_).trans (R.kid w hw)
    obtain ⟨-, h2, h3, h4⟩ := mem_filter.1 hl
    rw [o (ch h2 fun h => hw ((R.z w).2 h))] at h3 h4; rw [o h5] at h4
    exact mem_filter.2 ⟨mem_univ _, h2, h3, h4⟩
  · dsimp only; rw [o (hc γ₀)]; exact R.g₀
  · dsimp only; rw [o (pS (R.inL i j).1)]; exact (R.inL i j).2

variable {K Kc A : Type} [Fintype A] {n r cut m : ℕ} {c p₀ qp : ℝ} {P : Tr2 H → Law A} {base : (Tr2 H → A) → Completion.Draw H → Completion.Hue} {col : Fin 4 × Fin H → (Tr2 H → A) → Option Kc} {al : Fin 4 × Fin H → Kc → ℝ} {Bf : K → ℝ} {ι : K → Kc}
  {D : ∀ k, Fam P H n r c p₀ (Bf k)} {pv : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Option Bool → V} {y : Tr2 H → A} {er : K → ℝ} {S₀ : Finset V} {q₀ q : V → ℕ} {M : Finset ((k : K) × (D k).R)} {g : ∀ ρ : (k : K) × (D k).R, (D ρ.1).J → Fin H}

end LargeTrees.LongChains
