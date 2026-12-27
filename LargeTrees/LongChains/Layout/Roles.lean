import LargeTrees.LongChains.Layout.Marks
import LargeTrees.LongChains.Layout.RowPackets

/-!
# Classes 3/4: the layout gives the roles of the packets

`Lay.pt`: role of a packet, read from its status. Every last packet of a unit counts as a hub. `Lay.Rl`: conditions besides `Lay.Ok` (gadgets, bundles, reserved edges, holes, children of greedy packets). **`Lay.roles`**: `Roles`, a hypothesis of `lab_all`.
**`Lay.holes`**: `Holes`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset RandomTree.Colour RandomTree.Rounding LargeTrees.Completion
open scoped Classical

variable {X R Γ Ix J J₁ E J₀ St : Type} {F : UF X} {q L : ℕ} {n : ℕ → ℕ} {mJ : ℕ} {fx : R → J₀ → Option ℤ} {Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁}

instance : Nonempty F.P := ⟨F.pk F.x₀ 0⟩

/-- Rows of all families. -/
abbrev RR (Z : Bulk R J₀ (EM J₀) St) (hL : 0 < L) (fx : R → J₀ → Option ℤ) (q : ℕ) (B : Bun J E) (n : ℕ → ℕ) (mJ : ℕ) : Type := (k : Option (Fin mJ)) × (shpS Z hL fx q B n mJ k).R

/-- Role of a packet. -/
def Lay.pt (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) (Z : Bulk R J₀ (EM J₀) St) (hL : 0 < L) (fx : R → J₀ → Option ℤ) (q : ℕ) (B : Bun J E) (v : F.P) : Option (Prt (RR Z hL fx q B n mJ)) := match Y.st v with
  | .g => none
  | .i => none
  | .z => some .z
  | .r k => some (.res k)
  | .m c => some (.row ⟨none, c⟩)
  | .s _ _ c => some (.row ⟨none, c⟩)
  | .t c _ _ _ => some (.row ⟨none, c⟩)
  | .b r _ _ => some (.row ⟨some r.1, r.2⟩)

/-- Linked packets, in any order. -/
def UF.Nbr (F : UF X) (u v : F.P) : Prop := F.Par u v ∨ F.Par v u

/-- Conditions on gadgets, bundles (their packets `J` need not be the names `J₁` in the layout), reserved edges `rp`, holes `hu`, `cr`, and children of greedy packets. -/
structure Lay.Rl [Fintype X] (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) (F : UF X) (ctr : Γ → F.P) (sd : Γ → Bool → F.P) (B : Bun J E) (bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P) (rp : ℕ → X × ℕ) (m' : ℕ) (hu : Ix → X) (cr : Ix → R) (γ₀ : Γ) (kB : ℕ) : Prop where
  nb0 : ∀ u v, F.Par u v → (Y.base u.1 = none ∨ Y.base v.1 = none) → Y.st u = .g ∨ Y.st v = .g ∨ (Y.st u = .z ∧ Y.st v = .z) ∨ (∃ r i σ i' σ', Y.st u = .b r i σ ∧ Y.st v = .b r i' σ') ∨ (Y.st u = .z ∧ ∃ c, Y.st v = .m c) ∨ (∃ c, Y.st u = .m c) ∧ Y.st v = .z
  oz : ∀ u z z', (∃ c, Y.st u = .m c) → Y.st z = .z → Y.st z' = .z → F.Nbr z u → F.Nbr z' u → z = z'
  nbz : ∀ γ σ u, F.Nbr u (sd γ σ) → Y.st (sd γ σ) = .z → ∀ c, Y.st u ≠ .m c
  conb : ∀ y c, F.up y = some (.inl c) → Y.st (F.pk y 0) = .g ∨ Y.st (F.pk y 0) = .z ∨ ∃ r, Y.st (F.pk y 0) = .m r
  rq : ∀ x z k c, Y.base x = some c → z < Y.Zb → Y.bk x z = .re k → 8*Y.Zb < F.len x ∧ k < m' ∧ rp k = (x, z)
  rq' : ∀ k < m', ∃ c, Y.base (rp k).1 = some c ∧ (rp k).2 < Y.Zb ∧ 8*Y.Zb < F.len (rp k).1 ∧ Y.bk (rp k).1 (rp k).2 = .re k
  hb : ∀ i, Y.base (hu i) = some (cr i)
  hz : ∀ i, Y.zk (hu i) = some i
  bst : ∀ v r, (∃ i σ, Y.st v = .b r i σ) ↔ ∃ i σ, bv r i σ = v ∧ (σ ≠ none → B.ce i)
  cm : ∀ γ c, Y.st (ctr γ) = .m c → ∃ x z, Y.base x = some c ∧ z < Y.Zb ∧ Y.bk x z = .sd γ
  cg : ∀ γ, Y.st (ctr γ) = .g → ∀ σ, Y.st (sd γ σ) = .g
  cz : ∀ γ, Y.st (ctr γ) = .z → ∀ σ, Y.st (sd γ σ) = .z
  cb : ∀ γ r i σ, Y.st (ctr γ) = .b r i σ → ∃ i, bv r i none = ctr γ ∧ B.ce i ∧ ∃ τ, bv r i (some true) = sd γ τ ∧ bv r i (some false) = sd γ !τ
  cx : ∀ γ, (∀ c i e w, Y.st (ctr γ) ≠ .t c i e w) ∧ Y.st (ctr γ) ≠ .i ∧ ∀ k, Y.st (ctr γ) ≠ .r k
  mid : ∀ γ σ, ∃ x k, k + 2 < F.len x ∧ sd γ σ = F.pk x (k+1)
  nbs : ∀ γ σ u, F.Nbr u (sd γ σ) → (∀ γ', ctr γ' ≠ u) ∧ (∀ γ' σ', sd γ' σ' ≠ u) ∧ u ≠ F.lst u.1
  nbg : ∀ γ σ u, F.Nbr u (sd γ σ) → Y.st (sd γ σ) = .g → Y.st u = .g
  kid : ∀ x, Y.st (F.lst x) = .g → (univ.filter fun y => F.up y = some (.inr x) ∧ Y.st (F.pk y 0) ≠ .g).card ≤ kB
  g₀ : Y.st (ctr γ₀) = .g
  lf : ∃ x₁ y, ctr γ₀ = F.lst x₁ ∧ ctr γ₀ = F.pk x₁ 0 ∧ F.up x₁ = some (.inr y) ∧ ∀ y', F.up y' ≠ some (.inr x₁)

namespace Lay.Ok
variable {ctr : Γ → F.P} {sd : Γ → Bool → F.P} (ok : Y.Ok F ctr sd)
include ok

theorem of_r {x : X} {k j : ℕ} (h : Y.sa x k = .r j) : ∃ c, Y.base x = some c ∧ k < 8*Y.Zb ∧ Y.bk x (k/8) = .re j ∧ (k%8 = 3 ∨ k%8 = 4) := by
  rcases hb : Y.base x with _ | c'
  · rcases ok.of_none hb k with h1 | h1 | ⟨_, _, _, h1⟩ <;> rw [h1] at h <;> cases h
  by_cases hk : k < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h
    rcases hB : Y.bk x (k/8) with _ | _ | j' | γ' <;> rw [hB] at h
    · cases h
    · cases h
    · have h : (if k%8 = 3 ∨ k%8 = 4 then .r j' else .g : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) = _ := h
      split_ifs at h with h1; cases h; exact ⟨c', rfl, hk, rfl, h1⟩
    · have h : (if k%8 = 1 + Y.ep γ' then .s γ' false c' else if k%8 = 5 + Y.ep γ' then .s γ' true c' else .m c' : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) = _ := h
      split_ifs at h
  · obtain ⟨j', rfl⟩ : ∃ j, k = 8*Y.Zb + j := ⟨k - 8*Y.Zb, by omega⟩
    rw [Lay.sa_zone hb] at h
    rcases hz : Y.zk x with _ | i' <;> rw [hz] at h
    · cases h
    · have h : (if j' < Y.n₁ then .t c' i' false (Y.n₁-1-j') else if j' < Y.n₁+6 then .i else if j' < 2*Y.n₁+6 then .t c' i' true (j'-Y.n₁-6) else .m c' : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) = _ := h
      split_ifs at h

omit ok in
theorem to_r {x : X} {c z j} (hb : Y.base x = some c) (hz : z < Y.Zb) (hB : Y.bk x z = .re j) {p : ℕ} (hp : p = 3 ∨ p = 4) : Y.sa x (8*z+p) = .r j := by
  rw [Lay.sa_blk hb (by omega), show (8*z+p)/8 = z by omega, show (8*z+p)%8 = p by omega, hB]; exact if_pos hp

theorem of_i {x : X} {k : ℕ} (h : Y.sa x k = .i) : ∃ c i, Y.base x = some c ∧ Y.zk x = some i ∧ 8*Y.Zb + Y.n₁ ≤ k ∧ k < 8*Y.Zb + Y.n₁ + 6 := by
  rcases hb : Y.base x with _ | c'
  · rcases ok.of_none hb k with h1 | h1 | ⟨_, _, _, h1⟩ <;> rw [h1] at h <;> cases h
  by_cases hk : k < 8*Y.Zb
  · rw [Lay.sa_blk hb hk] at h
    rcases hB : Y.bk x (k/8) with _ | _ | j' | γ' <;> rw [hB] at h
    · cases h
    · cases h
    · have h : (if k%8 = 3 ∨ k%8 = 4 then .r j' else .g : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) = _ := h
      split_ifs at h
    · have h : (if k%8 = 1 + Y.ep γ' then .s γ' false c' else if k%8 = 5 + Y.ep γ' then .s γ' true c' else .m c' : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) = _ := h
      split_ifs at h
  · obtain ⟨j', rfl⟩ : ∃ j, k = 8*Y.Zb + j := ⟨k - 8*Y.Zb, by omega⟩
    rw [Lay.sa_zone hb] at h
    rcases hz : Y.zk x with _ | i' <;> rw [hz] at h
    · cases h
    · have h : (if j' < Y.n₁ then .t c' i' false (Y.n₁-1-j') else if j' < Y.n₁+6 then .i else if j' < 2*Y.n₁+6 then .t c' i' true (j'-Y.n₁-6) else .m c' : Sts R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) = _ := h
      split_ifs at h with h1 h2
      exact ⟨c', i', rfl, rfl, by omega, by omega⟩

omit ok in
theorem to_i {x : X} {c i} (hb : Y.base x = some c) (hz : Y.zk x = some i) {k : ℕ} (h1 : Y.n₁ ≤ k) (h2 : k < Y.n₁ + 6) : Y.sa x (8*Y.Zb+k) = .i := by
  rw [Lay.sa_zone hb, hz]; exact (if_neg (by omega)).trans (if_pos h2)
end Lay.Ok

section
variable [Fintype X] {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {jv : F.P → J₀} {sn : Ix → Bool → St} {Z : Bulk R J₀ (EM J₀) St} {hL : 0 < L} {B : Bun J E} {bv : (j : Fin mJ) × Fin (n j) → J → Option Bool → F.P} {rp : ℕ → X × ℕ} {m' : ℕ} {hu : Ix → X} {cr : Ix → R} {γ₀ : Γ} {kB : ℕ}

omit [Fintype X] in
theorem pt_none {v : F.P} : Y.pt Z hL fx q B v = none ↔ Y.st v = .g ∨ Y.st v = .i := by
  unfold Lay.pt; rcases Y.st v with _ | _ | _ | _ | _ | _ | _ | _ <;> simp
omit [Fintype X] in
theorem pt_z {v : F.P} : Y.pt Z hL fx q B v = some .z ↔ Y.st v = .z := by
  unfold Lay.pt; rcases Y.st v with _ | _ | _ | _ | _ | _ | _ | _ <;> simp
omit [Fintype X] in
theorem pt_res {v : F.P} {k : ℕ} : Y.pt Z hL fx q B v = some (.res k) ↔ Y.st v = .r k := by
  unfold Lay.pt; rcases Y.st v with _ | _ | _ | _ | _ | _ | _ | _ <;> simp

/-- Linked packets with roles have the same role, or one lies in the forced part and the other one is a main packet of a row. -/
theorem Lay.Rl.same (ok : Y.Ok F ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) {u v : F.P} (h : F.Par u v) (h1 : Y.pt Z hL fx q B u ≠ none) (h2 : Y.pt Z hL fx q B v ≠ none) : Y.pt Z hL fx q B u = Y.pt Z hL fx q B v ∨ (Y.st u = .z ∧ ∃ c, Y.st v = .m c) ∨ (∃ c, Y.st u = .m c) ∧ Y.st v = .z := by
  by_cases hb : Y.base u.1 = none ∨ Y.base v.1 = none
  · rcases rl.nb0 u v h hb with h3 | h3 | ⟨h3, h4⟩ | ⟨r, i, σ, i', σ', h3, h4⟩ | h3
    · exact absurd (pt_none.2 (.inl h3)) h1
    · exact absurd (pt_none.2 (.inl h3)) h2
    · exact .inl (by rw [pt_z.2 h3, pt_z.2 h4])
    · exact .inl (by unfold Lay.pt; rw [h3, h4])
    · exact .inr h3
  · obtain ⟨h3, h4⟩ := not_or.1 hb
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h3
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 h4
    obtain ⟨-, -, h5⟩ := ok.near h hc hc'
    have h6 : ∀ a b, Y.st u = a → Y.st v = b → Lay.Nb Y.n₁ c a b → Y.pt Z hL fx q B u = Y.pt Z hL fx q B v := by
      intro a b ha hb' hn
      cases hn
      · exact absurd (pt_none.2 (.inl ha)) h1
      · exact absurd (pt_none.2 (.inl hb')) h2
      · exact absurd (pt_none.2 (.inr ha)) h1
      · exact absurd (pt_none.2 (.inr hb')) h2
      all_goals unfold Lay.pt; rw [ha, hb']
    exact .inl (h6 _ _ rfl rfl h5)

/-- The sides of a gadget have the role of its centre. -/
theorem Lay.Rl.sides (ok : Y.Ok F ctr sd) (ga : Gads ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (γ : Γ) (σ : Bool) :
    Y.pt Z hL fx q B (sd γ σ) = Y.pt Z hL fx q B (ctr γ) ∧ (Y.pt Z hL fx q B (sd γ σ) = none → Y.st (sd γ σ) = .g) := by
  have h0 := rl.cx γ
  rcases h : Y.st (ctr γ) with _ | _ | _ | k | c | ⟨γ', σ', c⟩ | ⟨c, i, e, w⟩ | ⟨r, i, τ⟩
  · have h1 := rl.cg γ h σ; exact ⟨by rw [pt_none.2 (.inl h), pt_none.2 (.inl h1)], fun _ => h1⟩
  · have h1 := rl.cz γ h σ; exact ⟨by rw [pt_z.2 h, pt_z.2 h1], fun h2 => by rw [pt_z.2 h1] at h2; cases h2⟩
  · exact absurd h h0.2.1
  · exact absurd h (h0.2.2 k)
  · obtain ⟨x, z, h1, h2, h3⟩ := rl.cm γ c h
    obtain ⟨h4, -, -, h5⟩ := ok.side _ _ _ _ h1 h2 h3
    have h6 : Y.st (sd γ σ) = .s γ σ c := by
      have := ok.e1 γ
      rw [h5, Lay.st_pk (by split_ifs <;> omega)]; exact Lay.Ok.to_s h1 h2 h3 this σ
    have h7 : Y.pt Z hL fx q B (sd γ σ) = some (.row ⟨none, c⟩) := by unfold Lay.pt; rw [h6]
    exact ⟨by rw [h7]; unfold Lay.pt; rw [h], fun h8 => by rw [h7] at h8; cases h8⟩
  · exact absurd (ok.side_of_st h).1 (ga.cs _ _ _)
  · exact absurd h (h0.1 _ _ _ _)
  · obtain ⟨i, -, h1, τ', h2, h3⟩ := rl.cb γ r i τ h
    have h4 : ∃ τ'', bv r i (some τ'') = sd γ σ := by
      by_cases h5 : σ = τ'
      · exact ⟨true, by rw [h2, h5]⟩
      · exact ⟨false, by rw [h3]; congr 1; cases σ <;> cases τ' <;> simp_all⟩
    obtain ⟨τ'', h5⟩ := h4
    obtain ⟨_, _, h6⟩ := (rl.bst (sd γ σ) r).2 ⟨i, some τ'', h5, fun _ => h1⟩
    have h7 : Y.pt Z hL fx q B (sd γ σ) = some (.row ⟨some r.1, r.2⟩) := by unfold Lay.pt; rw [h6]
    exact ⟨by rw [h7]; unfold Lay.pt; rw [h], fun h8 => by rw [h7] at h8; cases h8⟩

/-- Sides are no main packets without mirror image. -/
theorem Lay.Rl.sd_m (ok : Y.Ok F ctr sd) (ga : Gads ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (γ : Γ) (σ : Bool) (c : R) : Y.st (sd γ σ) ≠ .m c := fun h => by
  have h0 := rl.cx γ
  rcases h1 : Y.st (ctr γ) with _ | _ | _ | k | c' | ⟨γ', σ', c'⟩ | ⟨c', i, e, w⟩ | ⟨r, i, τ⟩
  · have h2 := rl.cg γ h1 σ; rw [h] at h2; cases h2
  · have h2 := rl.cz γ h1 σ; rw [h] at h2; cases h2
  · exact absurd h1 h0.2.1
  · exact absurd h1 (h0.2.2 k)
  · obtain ⟨x, z, h2, h3, h4⟩ := rl.cm γ _ h1
    obtain ⟨h5, -, -, h6⟩ := ok.side _ _ _ _ h2 h3 h4
    have h7 : Y.st (sd γ σ) = .s γ σ c' := by
      have := ok.e1 γ
      rw [h6, Lay.st_pk (by split_ifs <;> omega)]; exact Lay.Ok.to_s h2 h3 h4 this σ
    rw [h] at h7; cases h7
  · exact absurd (ok.side_of_st h1).1 (ga.cs _ _ _)
  · exact absurd h1 (h0.1 _ _ _ _)
  · obtain ⟨i, -, h2, τ', h3, h4⟩ := rl.cb γ r i τ h1
    have h5 : ∃ τ'', bv r i (some τ'') = sd γ σ := by
      by_cases h5 : σ = τ'
      · exact ⟨true, by rw [h3, h5]⟩
      · exact ⟨false, by rw [h4]; congr 1; cases σ <;> cases τ' <;> simp_all⟩
    obtain ⟨τ'', h5⟩ := h5
    obtain ⟨_, _, h6⟩ := (rl.bst (sd γ σ) r).2 ⟨i, some τ'', h5, fun _ => h2⟩
    rw [h] at h6; cases h6

/-- Ends of the reserved edges, the edges, the packets of the holes. -/
def rsV (F : UF X) (rp : ℕ → X × ℕ) (k : ℕ) (σ : Bool) : F.P := F.pk (rp k).1 (8*(rp k).2 + if σ then 4 else 3)
def rsE (F : UF X) [Nonempty F.Lk] (rp : ℕ → X × ℕ) (k : ℕ) : F.Lk := Classical.epsilon fun l => F.lb l = rsV F rp k true
def hoV (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) (F : UF X) (hu : Ix → X) (i : Ix) (j : Fin 8) : F.P := F.pk (hu i) (8*Y.Zb + (Y.n₁ - 1 + j.1))
def hoE (Y : Lay X R Γ Ix ((j : Fin mJ) × Fin (n j)) J₁) (F : UF X) [Nonempty F.Lk] (hu : Ix → X) (i : Ix) (j : Fin 7) : F.Lk := Classical.epsilon fun l => F.lb l = hoV Y F hu i j.succ

theorem Lay.Rl.hlen (ok : Y.Ok F ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (i : Ix) : 8*Y.Zb+2*Y.n₁+6 < F.len (hu i) := by
  rcases ok.len _ _ (rl.hb i) with ⟨-, h⟩ | ⟨-, h⟩
  · rw [rl.hz] at h; cases h
  · exact h (by rw [rl.hz]; simp)

theorem rsE_lb [Nonempty F.Lk] (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) {k : ℕ} (hk : k < m') : F.lb (rsE F rp k) = rsV F rp k true ∧ F.la (rsE F rp k) = .inr (rsV F rp k false) := by
  obtain ⟨c, h1, h2, h3, h4⟩ := rl.rq' k hk
  have h5 : F.Par (rsV F rp k false) (rsV F rp k true) := (UF.par_in (F := F) (x := (rp k).1) (k := 8*(rp k).2+3) (by omega)).2 rfl
  obtain ⟨l, h6, h7⟩ := UF.lk_of h5
  have h8 : F.lb (rsE F rp k) = rsV F rp k true := Classical.epsilon_spec (p := fun l => F.lb l = rsV F rp k true) ⟨l, h7⟩
  exact ⟨h8, UF.la_inr.2 (h8 ▸ h5)⟩

theorem hoE_lb [Nonempty F.Lk] (ok : Y.Ok F ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (i : Ix) (j : Fin 7) : F.lb (hoE Y F hu i j) = hoV Y F hu i j.succ ∧ F.la (hoE Y F hu i j) = .inr (hoV Y F hu i j.castSucc) := by
  have h1 := rl.hlen ok i
  have h2 := ok.n1
  have h5 : F.Par (hoV Y F hu i j.castSucc) (hoV Y F hu i j.succ) := (UF.par_in (F := F) (x := hu i) (k := 8*Y.Zb+(Y.n₁-1+j.1)) (by omega)).2 rfl
  obtain ⟨l, h6, h7⟩ := UF.lk_of h5
  have h8 : F.lb (hoE Y F hu i j) = hoV Y F hu i j.succ := Classical.epsilon_spec (p := fun l => F.lb l = hoV Y F hu i j.succ) ⟨l, h7⟩
  exact ⟨h8, UF.la_inr.2 (h8 ▸ h5)⟩

theorem hoV_in (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (ok : Y.Ok F ctr sd) (i : Ix) (j : Fin 6) : Y.st (hoV Y F hu i j.succ.castSucc) = .i := by
  have h1 := rl.hlen ok i
  have h2 := ok.n1
  have h3 : (j.succ.castSucc : Fin 8).1 = j.1 + 1 := rfl
  unfold hoV
  rw [h3, Lay.st_pk (by omega)]
  exact Lay.Ok.to_i (rl.hb i) (rl.hz i) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **The layout gives the roles.** -/
theorem Lay.roles [Nonempty F.Lk] {dir : R → J₀ × Option Bool → J₀ × Option Bool → Prop} (ok : Y.Ok F ctr sd) (ga : Gads ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) (hkB : 1 ≤ kB)
    (hm : Marks F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool))) (hZ : ∀ ρ, Z.D ρ = rowM F.la F.lb hL (Y.mrk ctr jv sn : F.P → Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) dir ρ) (hn : Y.n₁ = q+14+14*L) :
    Roles F.la F.lb (fS (shpS Z hL fx q B n mJ)) (fun ρ => pvS Z hL fx (Y.mrk ctr jv sn) B n mJ bv ρ.1 ρ.2) (univ.filter fun v => Y.st v = .z) (rsV F rp) (rsE F rp) m' ctr sd (fun v => v = F.lst v.1) (hoV Y F hu)
      (fun i => ⟨none, cr i⟩) γ₀ kB (Y.pt Z hL fx q B) := by
  have s0 : (svi 0 : SV q L) = .inl 0 := svn_zero.1 (svn_svi (by omega))
  have hZb := ok.Z2
  have hn1 := ok.n1
  have rv : ∀ k < m', ∀ σ, Y.st (rsV F rp k σ) = .r k := fun k hk σ => by
    obtain ⟨c, h1, h2, h3, h4⟩ := rl.rq' k hk
    unfold rsV
    rw [Lay.st_pk (by split_ifs <;> omega)]
    exact Lay.Ok.to_r h1 h2 h4 (by cases σ <;> simp)
  have rv' : ∀ v k, Y.st v = .r k → k < m' ∧ ∃ σ, rsV F rp k σ = v := fun v k h => by
    obtain ⟨c, h1, h2, h3, h4⟩ := ok.of_r h
    obtain ⟨h5, h6, h7⟩ := rl.rq _ _ _ _ h1 (by omega) h3
    refine ⟨h6, ?_⟩
    rcases h4 with h4 | h4
    · refine ⟨false, ?_⟩
      show F.pk (rp k).1 (8*(rp k).2+3) = v
      rw [h7]; show F.pk v.1 (8*(v.2.1/8)+3) = v
      rw [show 8*(v.2.1/8)+3 = v.2.1 by omega, UF.pk_self]
    · refine ⟨true, ?_⟩
      show F.pk (rp k).1 (8*(rp k).2+4) = v
      rw [h7]; show F.pk v.1 (8*(v.2.1/8)+4) = v
      rw [show 8*(v.2.1/8)+4 = v.2.1 by omega, UF.pk_self]
  -- compatible roles next to a side
  have cmp : ∀ γ σ u, F.Nbr u (sd γ σ) → Y.pt Z hL fx q B u ≠ none → Y.pt Z hL fx q B u = Y.pt Z hL fx q B (sd γ σ) := fun γ σ u h h1 => by
    by_cases h2 : Y.pt Z hL fx q B (sd γ σ) = none
    · exact absurd (pt_none.2 (.inl (rl.nbg γ σ u h ((rl.sides ok ga γ σ).2 h2)))) h1
    · rcases h with h | h
      · exact (rl.same ok h h1 h2).resolve_right fun h3 => h3.elim (fun ⟨_, c, h3⟩ => rl.sd_m ok ga γ σ c h3) fun ⟨⟨c, h3⟩, h4⟩ => rl.nbz γ σ u (.inl h) h4 c h3
      · exact ((rl.same ok h h2 h1).resolve_right fun h3 => h3.elim (fun ⟨h4, c, h3⟩ => rl.nbz γ σ u (.inr h) h4 c h3) fun ⟨⟨c, h3⟩, _⟩ => rl.sd_m ok ga γ σ c h3).symm
  have pln : ∀ γ σ u, F.Nbr u (sd γ σ) → Pln ctr sd (fun v => v = F.lst v.1) u := fun γ σ u h => rl.nbs γ σ u h
  constructor
  · -- z
    intro w; rw [pt_z, mem_filter]; simp
  · -- row
    rintro w ⟨k, r⟩
    refine Iff.trans ?_ (shp_act (bv := bv) hZ hm k r w).symm
    rcases k with _ | j
    · constructor
      · intro h
        show ∃ i σ, Y.mrk ctr jv sn w = some (r, i, σ)
        unfold Lay.pt at h
        rcases h1 : Y.st w with _ | _ | _ | k | c | ⟨γ', σ', c⟩ | ⟨c, i, e, w'⟩ | ⟨r', i, τ⟩ <;> rw [h1] at h <;> cases h
        exacts [⟨_, _, mk_m h1⟩, ⟨_, _, mk_s h1⟩, ⟨_, _, mk_t h1⟩]
      · rintro ⟨i, σ, h⟩
        unfold Lay.pt
        rcases mk_cases h with ⟨h1, -⟩ | ⟨γ, τ, h1, -⟩ | ⟨h', e, w, h1, -⟩ <;> rw [h1]
    · constructor
      · intro h
        show ∃ i σ, (σ ≠ none → B.ce i) ∧ bv ⟨j, r⟩ i σ = w
        unfold Lay.pt at h
        rcases h1 : Y.st w with _ | _ | _ | k | c | ⟨γ', σ', c⟩ | ⟨c, i, e, w'⟩ | ⟨r', i, τ⟩ <;> rw [h1] at h <;> cases h
        obtain ⟨i, τ, h2, h3⟩ := (rl.bst w _).1 ⟨i, τ, h1⟩
        exact ⟨i, τ, h3, h2⟩
      · rintro ⟨i, σ, h1, h2⟩
        obtain ⟨_, _, h3⟩ := (rl.bst w ⟨j, r⟩).2 ⟨i, σ, h2, h1⟩
        unfold Lay.pt; rw [h3]
  · -- res
    intro w k; rw [pt_res]
    exact ⟨rv' w k, fun ⟨h1, σ, h2⟩ => h2 ▸ rv k h1 σ⟩
  · -- vi
    intro k hk h
    obtain ⟨c, h1, h2, h3, h4⟩ := rl.rq' k hk
    have := (UF.pk_inj (F := F) (x := (rp k).1) (y := (rp k).1) (k := 8*(rp k).2+3) (l := 8*(rp k).2+4) (by omega) (by omega) h).2
    omega
  · -- sep
    exact fun l w h h1 h2 => (rl.same ok (UF.la_inr.1 h) h1 h2).imp_right fun h => h.imp (fun ⟨h3, c, h4⟩ => ⟨⟨none, c⟩, pt_z.2 h3, by unfold Lay.pt; rw [h4]⟩) fun ⟨⟨c, h3⟩, h4⟩ => ⟨⟨none, c⟩, by unfold Lay.pt; rw [h3], pt_z.2 h4⟩
  · -- he
    exact fun k hk => ⟨false, (rsE_lb rl hk).2, (rsE_lb rl hk).1⟩
  · -- hl
    intro l w k h h1 h2
    obtain ⟨hk, σ, h3⟩ := rv' _ _ (pt_res.1 h1)
    obtain ⟨-, σ', h4⟩ := rv' _ _ (pt_res.1 h2)
    obtain ⟨c, h5, h6, h7, -⟩ := rl.rq' k hk
    have h8 := UF.la_inr.1 h
    rw [← h3] at h8
    unfold rsV at h8
    rw [UF.par_in (by split_ifs <;> omega), ← h4] at h8
    have h9 := (UF.pk_inj (F := F) (by split_ifs <;> omega) (by split_ifs <;> omega) (show F.pk (rp k).1 (8*(rp k).2 + if σ' then 4 else 3) = _ from h8)).2
    refine UF.lb_inj (h4.symm.trans (Eq.trans ?_ (rsE_lb rl hk).1.symm))
    cases σ' <;> cases σ <;> simp at h9 ⊢
  · -- ct
    intro l x k h h3
    obtain ⟨y, h1, h2⟩ := UF.la_inl h
    rw [h2] at h3
    rcases rl.conb y x h1 with h | h | ⟨_, h⟩
    · rw [pt_none.2 (.inl h)] at h3; cases h3
    · rw [pt_z.2 h] at h3; cases h3
    · unfold Lay.pt at h3; rw [h] at h3; cases h3
  · exact fun γ σ => (rl.sides ok ga γ σ).1
  · exact fun γ k h => (rl.cx γ).2.2 k (pt_res.1 h)
  · -- gr
    rintro γ ⟨k, r⟩ h
    unfold Lay.pt at h
    rcases h1 : Y.st (ctr γ) with _ | _ | _ | k' | c | ⟨γ', σ', c⟩ | ⟨c, i, e, w'⟩ | ⟨r', i, τ⟩ <;> rw [h1] at h <;> cases h
    · obtain ⟨x, z, h2, h3, h4⟩ := rl.cm γ _ h1
      obtain ⟨h5, -, -, h6⟩ := ok.side _ _ _ _ h2 h3 h4
      have h7 : ∀ σ, Y.st (sd γ σ) = .s γ σ c := fun σ => by
        have := ok.e1 γ
        rw [h6, Lay.st_pk (by split_ifs <;> omega)]; exact Lay.Ok.to_s h2 h3 h4 this σ
      have h8 : ∀ σ, ∃ v, (Y.mrk ctr jv sn v : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (c, .inl (jv (ctr γ)), σ) := fun σ => by
        rcases σ with _ | σ
        exacts [⟨_, mk_m h1⟩, ⟨_, mk_s (h7 σ)⟩]
      refine ⟨(.inl (jv (ctr γ)) : J₀ ⊕ (St × SV q L)), true, fun σ => ?_, pvM_eq hm (mk_m h1), pvM_eq hm (mk_s (h7 true)), pvM_eq hm (mk_s (h7 false))⟩
      show Act (Sum.elim ((Z.D c).f hL) (conR fx _ c)) _ σ
      refine act_con.2 ?_
      rw [hZ]; exact (hm.act dir c _ σ).2 (h8 σ)
    · exact absurd (ok.side_of_st h1).1 (ga.cs _ _ _)
    · exact absurd h1 ((rl.cx γ).1 _ _ _ _)
    · obtain ⟨i, h0, h2, τ', h3, h4⟩ := rl.cb γ r' i τ h1
      exact ⟨(.inl i : J ⊕ (Empty × SV 0 1)), τ', fun σ => Bun.act.2 fun _ => h2, h0, h3, h4⟩
  · -- sid
    intro γ σ l
    constructor
    · intro h
      obtain ⟨x, k, h1, h2⟩ := rl.mid γ σ
      have h3 : F.Par (F.pk x k) (sd γ σ) := by rw [h2]; exact (UF.par_in (by omega)).2 rfl
      exact ⟨_, UF.la_inr.2 (h ▸ h3), pln _ _ _ (.inl h3), cmp _ _ _ (.inl h3)⟩
    · intro h
      have h3 := UF.la_inr.1 h
      exact ⟨pln _ _ _ (.inr h3), cmp _ _ _ (.inr h3)⟩
  · -- one
    intro w h
    have h1 : w ≠ F.lst w.1 := by
      rcases h with h | ⟨γ, σ, rfl⟩
      · exact h.2.2
      · obtain ⟨x, k, h1, h2⟩ := rl.mid γ σ
        rw [h2]; intro h3
        have := (UF.pk_inj (F := F) (by omega) (UF.lst_lt x) h3).2; omega
    obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex w
    have h2 : k + 1 < F.len x := by
      by_contra h3
      exact h1 (by show _ = F.pk x (F.len x - 1); rw [show k = F.len x - 1 by omega])
    obtain ⟨l, h3, h4⟩ := UF.lk_of ((UF.par_in (F := F) h2).2 rfl)
    exact ⟨l, h3, fun l' h5 => UF.lb_inj (((UF.par_in h2).1 (UF.la_inr.1 h5)).trans h4.symm)⟩
  · -- kid
    intro w hwz
    suffices h9 : (univ.filter fun l => F.la l = .inr w ∧ Y.pt Z hL fx q B (F.lb l) ≠ none ∧ Y.pt Z hL fx q B (F.lb l) ≠ Y.pt Z hL fx q B w).card ≤ kB from le_trans (le_of_eq (by congr)) h9
    by_cases hw : Y.pt Z hL fx q B w = none
    swap
    · -- at most one packet of the forced part below a main packet
      refine le_trans (card_le_one.2 fun l hl l' hl' => ?_) hkB
      have key : ∀ l, F.la l = .inr w ∧ Y.pt Z hL fx q B (F.lb l) ≠ none ∧ Y.pt Z hL fx q B (F.lb l) ≠ Y.pt Z hL fx q B w → (∃ c, Y.st w = .m c) ∧ Y.st (F.lb l) = .z := fun l hl =>
        ((rl.same ok (UF.la_inr.1 hl.1) hw hl.2.1).resolve_left fun h => hl.2.2 h.symm).resolve_left fun h => hwz (pt_z.2 h.1)
      have h3 := (mem_filter.1 hl).2; have h3' := (mem_filter.1 hl').2
      exact UF.lb_inj (rl.oz w _ _ (key l h3).1 (key l h3).2 (key l' h3').2 (.inr (UF.la_inr.1 h3.1)) (.inr (UF.la_inr.1 h3'.1)))
    suffices h0 : (univ.filter fun l => F.la l = .inr w ∧ Y.pt Z hL fx q B (F.lb l) ≠ none).card ≤ kB from le_trans (card_le_card fun l hl => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hl).2.1, (mem_filter.1 hl).2.2.1⟩) h0
    obtain ⟨x, k, hk, rfl⟩ := UF.pk_ex w
    by_cases h2 : k + 1 < F.len x
    · refine le_trans (card_le_one.2 fun l hl l' hl' => ?_) hkB
      exact UF.lb_inj (((UF.par_in h2).1 (UF.la_inr.1 (mem_filter.1 hl).2.1)).trans ((UF.par_in h2).1 (UF.la_inr.1 (mem_filter.1 hl').2.1)).symm)
    · obtain rfl : k = F.len x - 1 := by omega
      have h3 : Y.st (F.lst x) = .g := by
        rcases pt_none.1 hw with h | h
        · exact h
        · rw [Lay.st_pk hk] at h
          obtain ⟨c, i, h4, h5, h6, h7⟩ := ok.of_i h
          rw [ok.last h4] at h; cases h
      refine le_trans (card_le_card_of_injOn (fun l => (F.lb l).1) (fun l hl => ?_) fun l hl l' hl' h => ?_) (rl.kid x h3)
      · obtain ⟨-, h4, h5⟩ := mem_filter.1 (mem_coe.1 hl)
        obtain ⟨y, h6, h7⟩ := UF.par_lst.1 (UF.la_inr.1 h4)
        rw [h7] at h5
        refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_, ?_⟩)
        · show F.up (F.lb l).1 = _; rw [h7]; exact h6
        · show Y.st (F.pk (F.lb l).1 0) ≠ .g; rw [h7]; exact fun h8 => h5 (pt_none.2 (.inl h8))
      · obtain ⟨y, h6, h7⟩ := UF.par_lst.1 (UF.la_inr.1 (mem_filter.1 (mem_coe.1 hl)).2.1)
        obtain ⟨y', h6', h7'⟩ := UF.par_lst.1 (UF.la_inr.1 (mem_filter.1 (mem_coe.1 hl')).2.1)
        have h : (F.lb l).1 = (F.lb l').1 := h
        rw [h7, h7'] at h
        have h : y = y' := h
        exact UF.lb_inj (by rw [h7, h7', h])
  · exact pt_none.2 (.inl rl.g₀)
  · -- leaf
    intro l h
    obtain ⟨x₁, y, h1, h2, h3, h4⟩ := rl.lf
    rw [h1] at h
    obtain ⟨y', h5, -⟩ := UF.par_lst.1 (UF.la_inr.1 h)
    exact h4 y' h5
  · -- par
    obtain ⟨x₁, y, h1, h2, h3, h4⟩ := rl.lf
    obtain ⟨l, h5, h6⟩ := UF.lk_of (F := F) (u := F.lst y) (v := F.pk x₁ 0) (.inr ⟨y, x₁, h3, rfl, rfl⟩)
    refine ⟨l, F.lst y, h6.trans h2.symm, h5, fun h7 => h7.2.2 rfl, fun γ σ h7 => ?_⟩
    obtain ⟨x, k, h8, h9⟩ := rl.mid γ σ
    rw [h9] at h7
    obtain ⟨rfl, h10⟩ := UF.pk_inj (F := F) (by omega) (UF.lst_lt y) h7; omega
  · -- inL
    intro i j
    have h1 := hoV_in rl ok i j
    refine ⟨⟨fun γ h => (rl.cx γ).2.1 (h ▸ h1), fun γ σ h => ?_, fun h => ?_⟩, pt_none.2 (.inr h1)⟩
    · rw [← h] at h1
      have h2 := (rl.sides (Z := Z) (hL := hL) (fx := fx) (q := q) ok ga γ σ).2 (pt_none.2 (.inr h1))
      rw [h1] at h2; cases h2
    · have h2 := rl.hlen ok i
      have h3 := (UF.pk_inj (F := F) (x := hu i) (k := 8*Y.Zb+(Y.n₁-1+(j.1+1))) (by omega) (UF.lst_lt (hu i)) h).2
      omega
  · -- hE
    intro i
    have h1 := rl.hlen ok i
    have key : ∀ e j, hoV Y F hu i j = F.pk (hu i) (8*Y.Zb + spl Y.n₁ e 0) → ∃ s i₀, fS (shpS Z hL fx q B n mJ) ⟨none, cr i⟩ s = .lab 2 i₀ ∧ pvS Z hL fx (Y.mrk ctr jv sn) B n mJ bv none (cr i) i₀ none = hoV Y F hu i j := by
      intro e j hj
      have h2 : Y.st (hoV Y F hu i j) = .t (cr i) i e 0 := by
        rw [hj, Lay.st_pk (by have := ok.spl_lt (rl.hb i) (rl.hz i) hn1 e; omega)]; exact Lay.Ok.to_t (rl.hb i) (rl.hz i) hn1 e
      have h3 : (Y.mrk ctr jv sn (hoV Y F hu i j) : Option (R × (J₀ ⊕ (St × SV q L)) × Option Bool)) = some (cr i, .inr (sn i e, .inl 0), none) := by rw [mk_t h2, s0]
      obtain ⟨a, h4, -⟩ := hm.an_some (dir := dir) h3
      refine ⟨(.inl (.inr (.inr (sn i e, .inl (.inl 0)))) : RowQ (EM J₀) J₀ St q L ⊕ J₀), (.inr (sn i e, .inl 0) : J₀ ⊕ (St × SV q L)), ?_, pvM_eq hm h3⟩
      show (Z.D (cr i)).f hL (.inr (.inr (sn i e, .inl (.inl 0)))) = _
      rw [hZ]
      show strQ hL ((rowM F.la F.lb hL (Y.mrk ctr jv sn) dir (cr i)).an (sn i e)) (sn i e) (.inl (.inl 0)) = _
      rw [h4]; show Rq.lab (if (Sum.inl 0 : SV q L) = .inl 0 then 2 else 0) _ = _; rw [if_pos rfl]
    exact ⟨key false 0 (by show F.pk _ (8*Y.Zb + (Y.n₁-1+0)) = F.pk _ (8*Y.Zb + (Y.n₁-1-0)); rfl), key true 7 (by show F.pk _ (8*Y.Zb + (Y.n₁-1+7)) = F.pk _ (8*Y.Zb + (Y.n₁+6+0)); rw [show Y.n₁-1+7 = Y.n₁+6+0 by omega])⟩

/-- **The holes of the layout.** -/
theorem Lay.holes [Nonempty F.Lk] (ok : Y.Ok F ctr sd) (rl : Y.Rl F ctr sd B bv rp m' hu cr γ₀ kB) : Holes F.la F.lb (univ.filter fun v => Y.st v ≠ .i) (hoV Y F hu) (hoE Y F hu) := by
  have hn1 := ok.n1
  have huj : ∀ i i', hu i = hu i' → i = i' := fun i i' h => Option.some.inj ((rl.hz i).symm.trans (h ▸ rl.hz i'))
  have inj : ∀ i i' (j j' : Fin 8), hoV Y F hu i j = hoV Y F hu i' j' → i = i' ∧ j = j' := fun i i' j j' h => by
    have h1 := rl.hlen ok i; have h2 := rl.hlen ok i'
    obtain ⟨h3, h4⟩ := UF.pk_inj (F := F) (by omega) (by omega) h
    exact ⟨huj _ _ h3, Fin.ext (by omega)⟩
  have ent : ∀ i e j, hoV Y F hu i j = F.pk (hu i) (8*Y.Zb + spl Y.n₁ e 0) → Y.st (hoV Y F hu i j) ≠ .i := fun i e j hj h => by
    have h2 : Y.st (hoV Y F hu i j) = .t (cr i) i e 0 := by
      rw [hj, Lay.st_pk (by have := ok.spl_lt (rl.hb i) (rl.hz i) hn1 e; omega)]; exact Lay.Ok.to_t (rl.hb i) (rl.hz i) hn1 e
    rw [h2] at h; cases h
  have e0 : ∀ i, hoV Y F hu i 0 = F.pk (hu i) (8*Y.Zb + spl Y.n₁ false 0) := fun i => rfl
  have e7 : ∀ i, hoV Y F hu i 7 = F.pk (hu i) (8*Y.Zb + spl Y.n₁ true 0) := fun i => by
    show F.pk _ (8*Y.Zb + (Y.n₁-1+7)) = F.pk _ (8*Y.Zb + (Y.n₁+6+0)); rw [show Y.n₁-1+7 = Y.n₁+6+0 by omega]
  have sur : ∀ v, Y.st v = .i → ∃ i, ∃ j : Fin 6, hoV Y F hu i j.succ.castSucc = v := fun v h => by
    obtain ⟨c, i, h1, h2, h3, h4⟩ := ok.of_i h
    refine ⟨i, ⟨v.2.1 - (8*Y.Zb+Y.n₁), by omega⟩, ?_⟩
    show F.pk (hu i) (8*Y.Zb + (Y.n₁-1 + (v.2.1 - (8*Y.Zb+Y.n₁) + 1))) = v
    rw [ok.zki _ _ _ (rl.hz i) h2, show 8*Y.Zb + (Y.n₁-1 + (v.2.1 - (8*Y.Zb+Y.n₁) + 1)) = v.2.1 by omega, UF.pk_self]
  refine ⟨fun i j => .inl ⟨(hoE_lb ok rl i j).2, (hoE_lb ok rl i j).1⟩, fun i => mem_filter.2 ⟨mem_univ _, ent i false 0 (e0 i)⟩, fun i => mem_filter.2 ⟨mem_univ _, ent i true 7 (e7 i)⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨i, σ⟩ ⟨i', σ'⟩ h
    cases σ <;> cases σ'
    · exact Prod.ext (inj _ _ _ _ h).1 rfl
    · exact absurd (inj _ _ _ _ h).2 (by decide)
    · exact absurd (inj _ _ _ _ h).2 (by decide)
    · exact Prod.ext (inj _ _ _ _ h).1 rfl
  · rintro ⟨i, j⟩ -
    show ¬ _ ∈ univ.filter _
    rw [mem_filter, not_and, not_not]; exact fun _ => hoV_in rl ok i j
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    obtain ⟨rfl, h1⟩ := inj _ _ _ _ h
    exact Prod.ext rfl (Fin.succ_injective _ (Fin.castSucc_injective _ h1))
  · intro v hv
    have hv : ¬ v ∈ univ.filter fun v => Y.st v ≠ .i := hv
    rw [mem_filter, not_and, not_not] at hv
    obtain ⟨i, j, h⟩ := sur v (hv (mem_univ _))
    exact ⟨(i, j), trivial, h⟩
  · rintro ⟨i, j⟩ - ⟨h1, h2⟩
    have h1 := h1 _ (hoE_lb ok rl i j).2
    have h2 : F.lb (hoE Y F hu i j) ∈ _ := h2
    rw [(hoE_lb ok rl i j).1] at h2
    have h1 := (mem_filter.1 h1).2; have h2 := (mem_filter.1 h2).2
    by_cases h3 : j.1 < 6
    · exact h2 (hoV_in rl ok i ⟨j.1, h3⟩)
    · exact h1 (by have h4 := hoV_in rl ok i 5; rwa [show (j.castSucc : Fin 8) = ((5 : Fin 6).succ.castSucc) from Fin.ext (by show j.1 = 6; omega)])
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - h
    have h : hoE Y F hu i j = hoE Y F hu i' j' := h
    obtain ⟨rfl, h1⟩ := inj i i' j.succ j'.succ (by rw [← (hoE_lb ok rl i j).1, ← (hoE_lb ok rl i' j').1, h])
    exact Prod.ext rfl (Fin.succ_injective _ h1)
  · intro l hl
    have hl : ¬ ((∀ v, F.la l = .inr v → v ∈ univ.filter fun v => Y.st v ≠ .i) ∧ F.lb l ∈ univ.filter fun v => Y.st v ≠ .i) := hl
    by_cases h1 : Y.st (F.lb l) = .i
    · obtain ⟨i, j, h2⟩ := sur _ h1
      exact ⟨(i, j.castSucc), trivial, UF.lb_inj ((hoE_lb ok rl i j.castSucc).1.trans h2)⟩
    · have h2 : ∃ v, F.la l = .inr v ∧ Y.st v = .i := Classical.byContradiction fun h3 =>
        hl ⟨fun v hv => mem_filter.2 ⟨mem_univ _, fun h4 => h3 ⟨v, hv, h4⟩⟩, mem_filter.2 ⟨mem_univ _, h1⟩⟩
      obtain ⟨v, h3, h4⟩ := h2
      obtain ⟨i, j, rfl⟩ := sur v h4
      have h5 := UF.la_inr.1 h3
      have h6 := rl.hlen ok i
      refine ⟨(i, j.succ), trivial, UF.lb_inj ((hoE_lb ok rl i j.succ).1.trans ?_)⟩
      exact ((UF.par_in (F := F) (x := hu i) (k := 8*Y.Zb+(Y.n₁-1+(j.1+1))) (by omega)).1 h5).symm
end
end LargeTrees.LongChains
