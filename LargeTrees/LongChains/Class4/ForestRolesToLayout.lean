import LargeTrees.LongChains.Class4.TreeUnits
import LargeTrees.LongChains.Class4.UnitRoles
import LargeTrees.LongChains.Hubs.DesignLabels
import LargeTrees.LongChains.Layout.FromRows

/-!
# Class 4: from the roles in the forest to the roles in the layout

**`rol4_of`**: units of a tree (`TIn`) with roles (`Rls`), dealt into rows and laid out, satisfy `Rol4`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset SimpleGraph RandomTree RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

/-- Contacts of the sites in `Cs` only. -/
def kcOn {X : Type} (Cs : Finset X) (Kc : Option X → Finset X) (s : Option X) : Finset X := if s ∈ insertNone Cs then Kc s else ∅

theorem mem_kcOn {X : Type} {Cs : Finset X} {Kc : Option X → Finset X} {s : Option X} {x : X} : x ∈ kcOn Cs Kc s ↔ s ∈ insertNone Cs ∧ x ∈ Kc s := by
  unfold kcOn; split_ifs with h <;> simp [h]

theorem kcOn_eq {X : Type} {Cs : Finset X} {Kc : Option X → Finset X} {s : Option X} (h : s ∈ insertNone Cs) : kcOn Cs Kc s = Kc s := if_pos h

set_option maxHeartbeats 1600000 in
theorem rol4_of {n : ℕ} {G : SimpleGraph (Fin n)} {E : Type} {K : Fk Empty E} {kq : ℕ → ℝ} {U₁ T_u u v₀ Δr : ℕ} {ε₃ β ρ₂ X₀ X₁ η : ℝ} {B_lay N₁ W : ℕ} {e b : ℤ}
    {rp : UnitRows G K kq U₁ T_u u v₀ Δr ε₃ β ρ₂ X₀ X₁ η B_lay N₁ W e b} {L n₁ Zb kB W_row kt κu : ℕ} {s ρ : ℝ} (P : UnitLay rp L n₁ Zb kB W_row kt κu s ρ) (hTW : 3 ≤ T_u*(2*W+1))
    {x : Fin n} {far : Bool} {y sp : Fin U₁ → Fin n} {Xs seed res : Finset rp.X} (ti : TIn rp.U rp.a₀ x far y sp T_u W rp.x₀ rp.x₁ rp.y₁ rp.su Xs seed res)
    {π₀ : rp.X → ℕ} (hπ : ∀ i j, uPar rp.U i = some j → π₀ i % 2 = (π₀ j + (rp.U.C j).length) % 2)
    {Δ M B T k : ℕ} {ω ω₂ c dz H : ℝ} {cut Na Cs Tl : Finset rp.X} {tp : rp.X → rp.X} {Ps Hs w₀ : rp.X → Prop} {Kc : Option rp.X → Finset rp.X} {κ : Bool}
    (ro : Rls (uPar rp.U) (Att4 rp.U x far rp.su) Xs seed res (fun i => decide (π₀ i % 2 = 1)) rp.x₁ Δ M B T k ω ω₂ c dz H cut Na Cs Tl tp Ps Hs w₀ Kc κ)
    (hcut : rp.X_cut = cut) (hNa : rp.N_all = Na) (hTc : ∀ i, rp.Tc i → i ∈ Tl) (hfa : far = true → ∃ i, Att4 rp.U x far rp.su i)
    {σc Bc dz' : ℕ} (hσ : (far = false → σc = U₁) ∧ (far = true → ∀ i < U₁, rp.x_sp i + 1 < σc ∨ rp.H < rp.x_sp i + σc)) (hcx : ∀ i, Att4 rp.U x far rp.su i → rp.ct_u i = 2*(U₁:ℤ) - σc + 1)
    (hBc : Bc ≤ B) (hdz : 2*(dz*H + 1) ≤ dz') :
    Rol4 P.D U₁ rp.c₀ σc rp.H rp.x_sp (fun i => π₀ i + if κ then 1 else 0) Ps Hs w₀ (fun i => i ∈ Xs ∧ decide (π₀ i % 2 = 1) = κ) Cs (kcOn Cs Kc) (univ.filter Ps).card k Xs.card dz' Bc T := by
  subst hcut; subst hNa
  -- links
  have up1 : ∀ {i j}, (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inr j) → uPar rp.U i = some j := fun h => uPar_some.2 (rp.U.uf_inr.1 h).2
  have up2 : ∀ {i j}, uPar rp.U i = some j → (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inr j) := fun {i j} h => rp.U.uf_inr.2 ⟨fun e => absurd (rp.hx₀.symm.trans (e ▸ uPar_some.1 h)) (by simp), uPar_some.1 h⟩
  have nb1 : ∀ {i j}, ((rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up j = some (.inr i) ∨ (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inr j)) → uPar rp.U j = some i ∨ uPar rp.U i = some j := fun h => h.imp up1 up1
  -- lengths
  have lg1 : ∀ {i}, (rp.U.C i).length = 1 → ¬ P.D.lg i := fun h h' => by have := (P.hDlg _).1 h'; omega
  have ln1 : ∀ {i}, (rp.U.C i).length = 1 → P.ln i = 1 := fun {i} h => by
    rcases P.hsh_spec i (lg1 h) with h1 | h1
    · exact h1.2.1
    · have := h1.2.2.2.2; omega
  have lnp : ∀ i, P.ln i % 2 = (rp.U.C i).length % 2 := fun i => by
    by_cases h : P.D.lg i
    · have := (P.hlg_spec i h).2.1; omega
    · rcases P.hsh_spec i h with h1 | h1
      · have := h1.2.1; have := h1.2.2; omega
      · have := h1.2.2.2.1; have := h1.2.2.2.2; omega
  -- units outside the rows
  have bn : ∀ {i}, i ∈ rp.X_cut ∨ i ∈ rp.N_all → P.D.base i = none := fun {i} h => by
    rw [P.hDbase, rp.hbase_def, rp.hbase_all_excl i]
    rw [rp.hXexcl_def, mem_union, mem_union]; exact h.imp id .inr
  have ncu : ∀ i r c', i ≠ rp.cu r c' := fun _ _ c' => c'.elim
  have nsk : ∀ {i}, i ∉ rp.X_cut → ¬ P.D.sk U₁ rp.c₀ i := fun h ⟨j, h1, h2⟩ => h (by rw [h2, P.hDsu j h1.1]; exact rp.hsu_cut _)
  have gkN : ∀ {i}, i ∈ rp.N_all → P.D.gk U₁ rp.c₀ i := fun {i} h => by
    have h1 := rp.hN_not_cut i h
    exact ⟨bn (.inr h), .inr ⟨fun h2 => h1 ((P.hDfz i).1 h2).2.1, nsk h1, fun _ c' => c'.elim⟩⟩
  have xsC : ∀ {i}, i ∈ Xs → i ∈ rp.X_cut := fun h => ro.seed (ti.sd.2.2.2.2 h)
  have fz1 : ∀ {i}, i ∈ Xs → P.D.fz i ∧ (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).len i = 1 := fun {i} h => by
    refine ⟨(P.hDfz i).2 ⟨lg1 (ti.xs i h).1, xsC h, ncu i, fun ⟨j, h1, h2⟩ => ti.xsu i h ⟨j, h1.1⟩ (h2.trans (P.hDsu j h1.1))⟩, ln1 (ti.xs i h).1⟩
  have x0n : ∀ {i}, i ∉ rp.X_cut → i ≠ rp.x₀ := fun h e => h (e ▸ rp.hx₀_cut)
  have even : ∀ {i}, decide (π₀ i % 2 = 1) = κ → (π₀ i + if κ then 1 else 0) % 2 = 0 := fun {i} h => by
    subst h; by_cases h1 : π₀ i % 2 = 1 <;> simp [h1] <;> omega
  have ksX : ∀ {j}, j ∈ Cs → j ∈ Xs := fun h => (ro.cs _ h).elim (fun h => (ro.ps _ h).1) fun h => (ro.hs _ h).1
  have farw : ∀ {i}, w₀ i → far = false := fun {i} h => by
    rcases ro.first with h1 | h1
    · exact absurd h (h1.1 i)
    · cases hf : far
      · rfl
      · obtain ⟨j, hj⟩ := hfa hf; exact absurd hj (h1.2 j)
  have inl1 : ∀ {i}, i ∉ rp.X_cut → Att4 rp.U x far rp.su i → ∃ c', (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inl c') := fun h h' => ⟨_, rp.U.uf_inl.2 ⟨x0n h, rfl, _, h'.2.1⟩⟩
  have kl : ∀ {t i}, i ∈ kcOn Cs Kc t → (rp.U.C i).length = 1 := fun {t i} h => by
    obtain ⟨h1, h2⟩ := mem_kcOn.1 h
    cases t with
    | none =>
      rcases ro.k_none i h2 with h3 | ⟨w, h3, h4⟩
      · exact ti.att i h3
      · exact (ti.xs w (ro.ws w h3).1).2.1 i (uPar_some.1 h4)
    | some j => exact (ti.xs j (ksX (some_mem_insertNone.1 h1))).2.1 i (uPar_some.1 (ro.k_some j i h2))
  refine {
    par := fun i j h => ?_
    frz := fun i h => ?_
    pe := fun i h => ⟨even (ro.ps i h).2.2.1, (ro.ps i h).2.2.2.1⟩
    wu := fun i h => ⟨⟨fun h' => (ro.ps i h').2.2.2.2 h, fun h' => (ro.hs i h').2.2 h⟩, (ro.ws i h).2.2.2⟩
    wc := fun i h => ?_
    fst := ?_
    con := fun i c' h h' => ?_
    nbh := fun i _ h j h1 _ => ?_
    pn := fun i h j h1 => bn (ro.ps_nb i h j (nb1 h1))
    sm := fun i h h1 h2 => ?_
    tc := fun i h => ?_
    cs := ro.cs
    csP := ro.ps_cs
    kd := fun t t' i h h' => ro.k_disj t t' i (mem_kcOn.1 h).2 (mem_kcOn.1 h').2
    kc := fun t i h => ?_
    ks := fun j i h => up2 (ro.k_some j i (mem_kcOn.1 h).2)
    k0 := fun i h => ?_
    kB := fun t h => by rw [kcOn_eq h]; exact hBc.trans (ro.k_ge t h)
    kT := (ro.k_sum).trans (le_of_eq (sum_congr rfl fun t h => by rw [kcOn_eq h]))
    nP := le_rfl
    nH := ro.nh
    nX := card_le_card fun i h => ((@mem_filter _ _ (_) _ _).1 h).2.1 }
  · show (π₀ i + _) % 2 = ((π₀ j + _) + P.ln j) % 2
    have h1 := hπ i j (up1 h); have h2 := lnp j; omega
  · rcases h with h | h | h | h
    exacts [fz1 (ro.ps i h).1, fz1 (ro.hs i h).1, fz1 (ro.ws i h).1, fz1 h.1]
  · obtain ⟨h1, h2⟩ := ti.near (farw h) i (ro.ws i h).1
    refine ⟨fun c' h3 => ?_, fun j hj h3 => ?_⟩
    · obtain ⟨-, -, v, h4⟩ := rp.U.uf_inl.1 h3; exact h1 v h4
    · rw [P.hDsu j hj.1] at h3; exact h2 _ (rp.U.uf_inr.1 h3).2
  · rcases ro.first with ⟨h1, i, h2⟩ | ⟨⟨i, h1⟩, -⟩
    · exact .inr ⟨h1, hσ.2 h2.1⟩
    · exact .inl ⟨hσ.1 (farw h1), i, h1⟩
  · obtain ⟨h1, rfl, v, h2⟩ := rp.U.uf_inl.1 h
    by_cases h3 : Att4 rp.U x far rp.su i
    · exact hcx i h3
    · have h4 : i ∈ rp.X_cut := ro.seed (ti.sd.2.2.2.1 i v h2 h3)
      rcases h' with h' | h'
      · exact absurd (bn (.inl h4)) h'
      · exact absurd h4 (rp.hN_not_cut i (ro.k_na _ i (mem_kcOn.1 h').2).1)
  · apply lg1
    have h1 := nb1 h1
    rcases h with h | h | ⟨j', h, h2⟩
    · rcases h1 with h1 | h1
      exacts [(ti.xs i (ro.hs i h).1).2.1 j (uPar_some.1 h1), ((ti.xs i (ro.hs i h).1).2.2 j (uPar_some.1 h1)).1]
    · rcases h1 with h1 | h1
      exacts [(ti.xs i (ro.ws i h).1).2.1 j (uPar_some.1 h1), ((ti.xs i (ro.ws i h).1).2.2 j (uPar_some.1 h1)).1]
    · obtain ⟨-, h3, h4⟩ := (ti.xs j' (ro.hs j' h).1).2.2 i (uPar_some.1 (up1 h2))
      rcases h1 with h1 | h1
      exacts [h3 j (uPar_some.1 h1), h4 j (uPar_some.1 h1)]
  · have h3 := ro.row_nb i ((P.hDfz i).1 h).2.1 h1 h2
    have h4 : (univ.filter fun j => ((rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up j = some (.inr i) ∨ (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inr j)) ∧ P.D.base j ≠ none).card ≤
        (univ.filter fun j => (uPar rp.U j = some i ∨ uPar rp.U i = some j) ∧ j ∉ rp.X_cut ∧ j ∉ rp.N_all).card := card_le_card fun j hj => by
      obtain ⟨h5, h6⟩ := (mem_filter.1 hj).2
      exact mem_filter.2 ⟨mem_univ _, nb1 h5, fun h => h6 (bn (.inl h)), fun h => h6 (bn (.inr h))⟩
    have h5 : (2*((univ.filter fun j => ((rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up j = some (.inr i) ∨ (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inr j)) ∧ P.D.base j ≠ none).card : ℝ)) ≤ dz' := by
      have := (Nat.cast_le (α := ℝ)).2 h4; linarith only [this, h3, hdz]
    have h6 : 2*(univ.filter fun j => ((rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up j = some (.inr i) ∨ (rp.U.uf P.ln P.hpos rp.x₀ rp.ct_u).up i = some (.inr j)) ∧ P.D.base j ≠ none).card ≤ dz' := by exact_mod_cast h5
    convert h6
  · obtain ⟨h1, -, h2⟩ := ro.tl i (hTc i (P.hDtl i h).1)
    rcases h2 with h2 | ⟨j, h2, h3, h4⟩
    · exact .inl (inl1 h1 h2)
    · exact .inr ⟨j, up2 h3, .inr ⟨⟨h2, h4⟩, even h4⟩⟩
  · obtain ⟨h1, -, h2⟩ := ro.k_na t i (mem_kcOn.1 h).2
    exact ⟨gkN h1, lg1 (kl h), ln1 (kl h), fun j hj => gkN (h2 j (up1 hj))⟩
  · have h1 := (mem_kcOn.1 h).2
    have h2 := rp.hN_not_cut i (ro.k_na _ i h1).1
    rcases ro.k_none i h1 with h3 | ⟨j, h3, h4⟩
    · exact .inl (inl1 h2 h3)
    · exact .inr ⟨j, h3, up2 h4⟩

end LargeTrees.LongChains
