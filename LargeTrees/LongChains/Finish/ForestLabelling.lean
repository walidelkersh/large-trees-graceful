import LargeTrees.LongChains.Finish.FillHoles
import LargeTrees.LongChains.Tree.UnitPacketForest

/-!
# Classes 3/4: from a labelling of the packet forest to `Good`

`UF.K x`: list of the packets of the unit `x`; `UF.yy x σ`: its first (`false`) and last (`true`) packet; `UF.XL`, `UF.YL`: links between units and contacts with the start.
**`UF.good`**: a full labelling of the links `F.la, F.lb` is `Good` for `packE`, `packY`.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset
open scoped Classical

theorem cons2_ofFn {V : Type} : ∀ {m : ℕ} (f : Fin (m+1) → V), cons2 (List.ofFn f) = ∑ k : Fin m, {(f k.castSucc, f k.succ)}
  | 0, f => by simp [cons2]
  | m+1, f => by
    have h := cons2_ofFn (m := m) fun k => f k.succ
    rw [List.ofFn_succ] at h
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    show {_} + cons2 _ = _
    rw [h]; rfl

/-- Consecutive entries of a list indexed by `Fin m`, seen from the second one. -/
theorem sum_cons2 {V : Type} {m : ℕ} (hm : 0 < m) (f : Fin m → V) (w : Fin m → Multiset ℤ) (g : V × V → ℤ)
    (h : ∀ k (hk : k + 1 < m), w ⟨k+1, hk⟩ = {g (f ⟨k, by omega⟩, f ⟨k+1, hk⟩)}) : ∑ k, w k = w ⟨0, hm⟩ + (cons2 (List.ofFn f)).map g := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
  rw [Fin.sum_univ_succ, cons2_ofFn]
  have h1 : (∑ k : Fin m, ({(f k.castSucc, f k.succ)} : Multiset (V × V))).map g = ∑ k : Fin m, ({(f k.castSucc, f k.succ)} : Multiset (V × V)).map g := map_sum (Multiset.mapAddMonoidHom g) _ _
  rw [h1]
  congr 1
  exact sum_congr rfl fun k _ => (h k.1 (by omega)).trans (Multiset.map_singleton _ _).symm

namespace UF
variable {X : Type} (F : UF X)

/-- Packets of a unit. -/
def K (x : X) : List F.P := List.ofFn fun k : Fin (F.len x) => (⟨x, k⟩ : F.P)
/-- First and last packet of a unit. -/
def yy (x : X) (σ : Bool) : F.P := if σ then F.lst x else F.pk x 0
/-- Links between units. -/
def XL [Fintype X] : Multiset ((X × Bool) × (X × Bool)) := ∑ y, match F.up y with
  | some (.inr x) => {((x, true), (y, false))}
  | _ => 0
/-- Contacts, `a y` the vertex of the start which carries the unit `y`. -/
def YL [Fintype X] {A : Type} (a : X → A) : Multiset ((A × ℤ) × (X × Bool)) := ∑ y, match F.up y with
  | some (.inl c) => {((a y, c), (y, false))}
  | _ => 0

variable {F}

theorem mk_pk {x : X} {k : ℕ} (hk : k < F.len x) : (⟨x, ⟨k, hk⟩⟩ : F.P) = F.pk x k := (pk_self (F := F) ⟨x, ⟨k, hk⟩⟩).symm
theorem mem_K {x : X} {v : F.P} : v ∈ F.K x ↔ v.1 = x := by
  unfold K; rw [List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · rintro rfl; exact ⟨v.2, rfl⟩
theorem K_nodup (x : X) : (F.K x).Nodup := List.nodup_ofFn.2 fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
theorem K_len (x : X) : (F.K x).length = F.len x := List.length_ofFn
theorem K_first (x : X) : ∃ m, F.K x = F.yy x false :: m := by
  have h : ∀ (m : ℕ) (hm : 0 < m) (f : Fin m → F.P), ∃ l, List.ofFn f = f ⟨0, hm⟩ :: l := fun m hm f => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
    exact ⟨_, List.ofFn_succ⟩
  obtain ⟨l, hl⟩ := h _ (F.pos x) fun k => ⟨x, k⟩
  refine ⟨l, hl.trans ?_⟩
  congr 1
  exact mk_pk _
theorem K_last (x : X) : ∃ m, F.K x = m ++ [F.yy x true] := by
  have h : ∀ (m : ℕ) (hm : 0 < m) (f : Fin m → F.P), ∃ l, List.ofFn f = l ++ [f ⟨m-1, by omega⟩] := fun m hm f => by
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m-1, by omega⟩
    exact ⟨_, (List.ofFn_succ' f).trans List.concat_eq_append⟩
  obtain ⟨l, hl⟩ := h _ (F.pos x) fun k => ⟨x, k⟩
  refine ⟨l, hl.trans ?_⟩
  congr 2
  exact mk_pk _

/-- All link lengths of the packet forest, read unit by unit. -/
theorem lens [Fintype X] {A : Type} (a : X → A) (q : F.P → ℕ) :
    (univ : Finset F.Lk).val.map (fun l => (llen F.la F.lb q l : ℤ)) =
      (∑ x, cons2 (F.K x) + F.XL.map fun p => (F.yy p.1.1 p.1.2, F.yy p.2.1 p.2.2)).map (fun e => |(q e.1 : ℤ) - q e.2|) +
      (F.YL a).map (fun p => |p.1.2 - (q (F.yy p.2.1 p.2.2) : ℤ)|) := by
  obtain ⟨w, hw⟩ : ∃ w : F.P → Multiset ℤ, ∀ v, w v = if h : v ≠ F.pk F.x₀ 0 then {(llen F.la F.lb q ⟨v, h⟩ : ℤ)} else 0 := ⟨_, fun _ => rfl⟩
  have h1 : (univ : Finset F.Lk).val.map (fun l => (llen F.la F.lb q l : ℤ)) = ∑ v, w v := by
    have h2 : (univ : Finset F.Lk).val.map (fun l => (llen F.la F.lb q l : ℤ)) = ∑ l : F.Lk, w l.1 := by
      rw [sum_congr rfl fun l _ => (hw l.1).trans (dif_pos l.2)]
      rw [show (∑ l : F.Lk, ({(llen F.la F.lb q l : ℤ)} : Multiset ℤ)) = ∑ l : F.Lk, ({l} : Multiset F.Lk).map (fun l => (llen F.la F.lb q l : ℤ)) from sum_congr rfl fun l _ => (Multiset.map_singleton _ _).symm]
      exact ((map_sum (Multiset.mapAddMonoidHom fun l : F.Lk => (llen F.la F.lb q l : ℤ)) (fun l => {l}) univ).symm.trans (congrArg _ (sum_multiset_singleton _))).symm
    rw [h2, ← sum_subtype (univ.filter (· ≠ F.pk F.x₀ 0)) (by simp) w]
    refine sum_filter_of_ne fun v _ h h3 => h ?_
    rw [hw, dif_neg (not_not.2 h3)]
  have h4 : ∀ x, ∑ k, w ⟨x, k⟩ = w ⟨x, ⟨0, F.pos x⟩⟩ + (cons2 (F.K x)).map fun e => |(q e.1 : ℤ) - q e.2| := fun x => by
    refine sum_cons2 (F.pos x) (fun k => (⟨x, k⟩ : F.P)) (fun k => w ⟨x, k⟩) _ fun k hk => ?_
    have h5 : (⟨x, ⟨k+1, hk⟩⟩ : F.P) = F.pk x (k+1) := mk_pk _
    have h6 : (⟨x, ⟨k, by omega⟩⟩ : F.P) = F.pk x k := mk_pk _
    have h7 : F.Par (F.pk x k) (F.pk x (k+1)) := .inl ⟨x, k, hk, rfl, rfl⟩
    show w ⟨x, ⟨k+1, hk⟩⟩ = {|(q ⟨x, ⟨k, _⟩⟩ : ℤ) - q ⟨x, ⟨k+1, hk⟩⟩|}
    rw [h5, h6, hw, dif_pos (par_ne_tip h7)]
    have h8 : F.la ⟨F.pk x (k+1), par_ne_tip h7⟩ = .inr (F.pk x k) := la_inr.2 h7
    unfold llen; rw [h8, Int.natCast_natAbs]; rfl
  have h9 : ∀ x, w ⟨x, ⟨0, F.pos x⟩⟩ = (match F.up x with
      | some (.inr y) => {((y, true), (x, false))}
      | _ => 0 : Multiset ((X × Bool) × (X × Bool))).map (fun p => |(q (F.yy p.1.1 p.1.2) : ℤ) - q (F.yy p.2.1 p.2.2)|) + (match F.up x with
      | some (.inl c) => {((a x, c), (x, false))}
      | _ => 0 : Multiset ((A × ℤ) × (X × Bool))).map (fun p => |p.1.2 - (q (F.yy p.2.1 p.2.2) : ℤ)|) := fun x => by
    have h5 : (⟨x, ⟨0, F.pos x⟩⟩ : F.P) = F.pk x 0 := mk_pk _
    rw [h5, hw]
    rcases h6 : F.up x with _ | c | y
    · rw [dif_neg (not_not.2 (by rw [(F.top x).1 h6]))]; rfl
    · have h7 : F.pk x 0 ≠ F.pk F.x₀ 0 := fun h7 => by
        have h8 := (pk_inj (F.pos _) (F.pos _) h7).1
        rw [(F.top x).2 h8] at h6; cases h6
      have h8 : F.la ⟨F.pk x 0, h7⟩ = .inl c := by
        show (if (F.pk x 0).2.1 = 0 then _ else _) = _
        rw [if_pos (pk_snd (F.pos x))]
        show (match F.up x with | some (.inl c) => .inl c | some (.inr y) => .inr (F.lst y) | none => .inl 0 : ℤ ⊕ F.P) = _
        rw [h6]
      rw [dif_pos h7]
      unfold llen; rw [h8, Int.natCast_natAbs]
      show _ = Multiset.map _ 0 + Multiset.map _ {((a x, c), (x, false))}
      rw [Multiset.map_zero, zero_add, Multiset.map_singleton]; rfl
    · have h7 : F.Par (F.lst y) (F.pk x 0) := .inr ⟨y, x, h6, rfl, rfl⟩
      have h8 : F.la ⟨F.pk x 0, par_ne_tip h7⟩ = .inr (F.lst y) := la_inr.2 h7
      rw [dif_pos (par_ne_tip h7)]
      unfold llen; rw [h8, Int.natCast_natAbs]
      show _ = Multiset.map _ {((y, true), (x, false))} + Multiset.map _ 0
      rw [Multiset.map_zero, add_zero, Multiset.map_singleton]; rfl
  have ms : ∀ {α β : Type} (f : α → β) (s : X → Multiset α), (∑ x, s x).map f = ∑ x, (s x).map f := fun f s => map_sum (Multiset.mapAddMonoidHom f) _ _
  rw [h1, Fintype.sum_sigma, sum_congr rfl fun x _ => (h4 x).trans (by rw [h9 x])]
  rw [sum_add_distrib, sum_add_distrib, Multiset.map_add, Multiset.map_map, ms]
  unfold XL YL
  rw [ms, ms]
  have ac : ∀ a b c : Multiset ℤ, a + b + c = c + a + b := fun a b c => by rw [add_comm (a+b) c, add_assoc]
  exact ac _ _ _

/-- **From a full labelling of the packet forest to `Good`.** -/
theorem good [Fintype X] {n H : ℕ} {Γ : Type} {ctr : Γ → F.P} {sd : Γ → Bool → F.P} {q : F.P → ℕ} (a : X → Fin n) (h : Full H F.la F.lb q) (hH : ∑ x, F.len x = H)
    (mir : ∀ γ, ∃ σ, q (sd γ σ) + q (ctr γ) = H ∧ q (sd γ !σ) + q (ctr γ) + 1 = H) : Good H ctr sd (packE F.K F.yy F.XL) (packY F.yy (F.YL a)) q := by
  have hc : Fintype.card F.P = H := by rw [Fintype.card_sigma, ← hH]; exact sum_congr rfl fun x _ => Fintype.card_fin _
  refine ⟨h.inj, h.lt, hc, mir, ?_⟩
  have h1 := lens (F := F) a q
  unfold packE packY
  rw [Multiset.map_map]
  refine Eq.trans h1.symm ?_
  have h2 : ((univ : Finset F.Lk).val.map fun l => (llen F.la F.lb q l : ℤ)).Nodup := Multiset.Nodup.map (fun l l' e => h.linj (Nat.cast_injective e)) (univ : Finset F.Lk).nodup
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset h2).2 fun z hz => ?_) ?_
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hz
    have h3 := h.pos l; have h4 := h.llt l
    exact mem_def.1 (mem_Ico.2 ⟨by omega, by omega⟩)
  · have h3 := card_lk (F := F)
    rw [Multiset.card_map, card_val, card_val, card_univ, Int.card_Ico]; omega

end UF
end LargeTrees.LongChains
