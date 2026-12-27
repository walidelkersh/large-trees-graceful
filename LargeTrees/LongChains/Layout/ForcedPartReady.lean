import LargeTrees.LongChains.Layout.Packing
import LargeTrees.LongChains.Layout.PrelabelledHubs

/-!
# Classes 3/4: the forced part of a layout, ready for the labelling

**`Lay.Fr.ready`**: from the start (`Lay.Fz`), the hubs labelled in advance (`Lay.Fr`) and bounds for the links to them: labels of all forced packets with every property that `lay3` asks for.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

variable {X R Γ Ix J₀ St C E Θ : Type} [Fintype X] [Fintype R] [Fintype Γ] [Fintype Ix] [Fintype C] [Fintype E] [Fintype J₀] [Fintype St] [Fintype Θ] {F : UF X} {K : Fk C E} {n : ℕ → ℕ} {mJ : ℕ}

omit [Fintype C] in
omit [Fintype Γ] [Fintype Ix] [Fintype E] [Fintype St] in
/-- **The forced part.** `N`: bound for the contacts, `nL`: links from main packets to hubs, `dm`: links to one hub. -/
theorem Lay.Fr.ready {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) K.J} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {bv : (j : Fin mJ) × Fin (n j) → K.J → Option Bool → F.P} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB q L : ℕ} {jv : F.P → J₀} {sn : Ix → Bool → St}
    (ok : Y.Ok F ctr sd) (rl : Y.Rl F ctr sd K.bun bv rp m' hu cr γ₀ kB) (hcn : ∀ x c, F.up x = some (.inl c) → Y.base x = none)
    {H N : ℕ} {Zs : F.P → Prop} {W : Θ × Option Bool → F.P} {rk : Θ → ℕ} {up : Θ → ℤ ⊕ Θ} {lw : Θ → Bool} {s c zo : ℕ} {so : ℕ → Bool → ℕ} {su : ℕ → X} {ct : ℕ → ℤ} {x : ℕ → ℕ} (fr : Y.Fr F ctr sd H N s c su x Zs W rk up lw)
    (fz : Lay.Fz F Zs ctr sd s c zo so su ct) {X₀ y : ℕ} (hc : 1 ≤ c ∧ c+1 ≤ s)
    (hct : ∀ i < s, (ct i - x i).natAbs + (2*i+2) = H) (hx : ∀ i < s, X₀ ≤ x i ∧ x i + X₀ + 1 ≤ H) (hX : s < X₀) (gap : ∀ i < s, ∀ j < s, i < j → x i + 2 ≤ x j ∨ x j + 2 ≤ x i) (half : (∀ i < s, 2*x i + 2 ≤ H) ∨ ∀ i < s, H + 2 ≤ 2*x i)
    (hy : s < y ∧ y + s < H) (hy' : ∀ i, fok s c (.g i none) → y ≠ x i ∧ y ≠ H - x i ∧ y ≠ H - 1 - x i)
    {u b' T : ℕ} (hH : 20*(u*b') + 2*T = H) (hu : 0 < u) (hT : 2*b' ≤ T) (hb : 2*N + 36*s + 8*Fintype.card Θ + 100 ≤ b')
    {nL dm : ℕ} (n1 : (univ.filter fun v => (∃ c, Y.st v = .m c) ∧ ∃ i, F.Nbr (W (i, none)) v).card ≤ nL) (n2 : ∀ i, (univ.filter fun v => (∃ c, Y.st v = .m c) ∧ F.Nbr (W (i, none)) v).card ≤ dm) {p₀ c' z : ℝ} (h1 : 2*nL ≤ p₀*b') (h2 : 4*c'^2*dm ≤ z*b') :
    ∃ q₀ o X₂, ∃ Y₁ Y₂ Z₂ : Finset ℕ, Fst H s X₀ X₂ y o Y₁ Y₂ Z₂ F.la F.lb (univ.filter fun v => Y.st v = .z) q₀ ∧ Y₁.card ≤ 3*s ∧ Y₂.card + 2*Z₂.card ≤ 5*Fintype.card Θ ∧ b' ≤ 4*X₂ ∧ 6*X₂ + 2 ≤ T ∧ q₀ (F.pk F.x₀ 0) = y ∧
      (∀ γ, ctr γ ∈ (univ.filter fun v : F.P => Y.st v = .z) → ∃ σ, q₀ (sd γ σ) + q₀ (ctr γ) = H ∧ q₀ (sd γ !σ) + q₀ (ctr γ) + 1 = H) ∧
      Cts u b' T H (conF F.la F.lb (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) (univ.filter fun v => Y.st v = .z) q₀) (fun _ => none) p₀ c' z := by
  have ub : b' ≤ u*b' := Nat.le_mul_of_pos_left b' hu
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = b'/4 + 1 := ⟨_, rfl⟩
  obtain ⟨q₀, o, Y₁, Y₂, Z₂, f, k1, k2, k3, k4, k5⟩ := fr.fst fz (X₂ := X₂) (L := X₂ + N + 2*s + 1) (M := 4*(4*s+4) + 4*Fintype.card Θ + 1) hc (by omega) hct hx hX gap half hy hy' (Nat.lt_succ_self _) le_rfl (by omega) (by omega)
  refine ⟨q₀, o, X₂, Y₁, Y₂, Z₂, f, k1, k2, by omega, by omega, k3, k4, ?_⟩
  refine fr.cts f (fun l c h => ?_) k5 (by omega) (by omega) hH (by omega) (fun u v h hz hv => rl.z_m h hz ⟨fun h1 => hv (by unfold Lay.mrk; rw [h1]), fun h1 => hv (by unfold Lay.mrk; rw [h1])⟩) n1 n2 h1 h2
  obtain ⟨y, h3, h4⟩ := UF.la_inl h
  by_contra h5
  obtain ⟨⟨c', i, σ⟩, h6⟩ := Option.ne_none_iff_exists'.1 h5
  have h7 := ok.mk_base h6
  rw [h4] at h7
  exact absurd (h7.symm.trans (hcn y c h3)) (by simp)

end LargeTrees.LongChains
