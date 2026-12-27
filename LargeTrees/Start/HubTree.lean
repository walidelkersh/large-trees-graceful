import LargeTrees.Place.Families
import LargeTrees.Start.LongestLengths

/-!
# The start next to suppliers, on a tree

`S` is labelled by small multiples of 12. `Rays`: vertices `v y` with one neighbour `s y` in `S` and a further neighbour
`u y`. `rays_start`: some of them get labels such that all lengths `m - h`, `h < J`, are used, and many `v y` keep their
`u y` unplaced.
-/

noncomputable section

namespace LargeTrees.Start
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding Function LargeTrees.Place
open scoped Classical

variable {m J A : ℕ} {G : SimpleGraph (Fin (m+1))} {S : Finset (Fin (m+1))} {fS : Fin (m+1) → Fin (m+1)}
  {v u s : ℕ → Fin (m+1)} {b : ℕ → ℕ}

structure Rays (G : SimpleGraph (Fin (m+1))) (S : Finset (Fin (m+1))) (J : ℕ) (v u s : ℕ → Fin (m+1)) : Prop where
  sS : ∀ y < J, s y ∈ S
  vS : ∀ y < J, v y ∉ S
  uS : ∀ y < J, u y ∉ S
  vs : ∀ y < J, ∀ z ∈ S, G.Adj (v y) z ↔ z = s y
  us : ∀ y < J, ∀ z ∈ S, ¬ G.Adj (u y) z
  vu : ∀ y < J, G.Adj (v y) (u y)
  ne : ∀ y < J, ∀ y' < J, y ≠ y' → v y ≠ v y' ∧ u y ≠ u y' ∧ v y ≠ u y'
  sep : ∀ y < J, ∀ y' < J, y ≠ y' → ¬ G.Adj (v y) (v y') ∧ ¬ G.Adj (u y) (u y') ∧ ¬ G.Adj (v y) (u y')

/-- Result of the start. -/
structure Started (G : SimpleGraph (Fin (m+1))) (S : Finset (Fin (m+1))) (fS : Fin (m+1) → Fin (m+1)) (J : ℕ)
    (v u : ℕ → Fin (m+1)) (Y : Finset (Fin (m+1))) (f : Fin (m+1) → Fin (m+1)) (R : Finset ℕ) : Prop where
  valid : Valid G Y f
  sub : S ⊆ Y
  eqS : ∀ z ∈ S, f z = fS z
  mem : ∀ z ∈ Y, z ∈ S ∨ ∃ y < J, z = v y ∨ (z = u y ∧ v y ∈ Y)
  lab : ∀ z ∈ Y, z ∈ S ∨ m < (f z).val + J ∨ (5*(f z).val ≤ 4*J ∧ ¬ 12 ∣ (f z).val)
  len : ∀ d ∈ lengths G Y f, d ∈ lengths G S fS ∨ m < d + J
  cov : ∀ d ≤ m, m < d + J → d ∈ lengths G Y f
  card : Y.card ≤ S.card + 2*J
  spare : ∀ r ∈ R, r < J ∧ v r ∈ Y ∧ u r ∉ Y ∧ 8*m ≤ 8*(f (v r)).val + J
  many : J ≤ 200*R.card

theorem rays_start (hf : Valid G S fS) (hA : ∀ z ∈ S, (fS z).val ≤ A) (hR : Rays G S J v u s)
    (hs : ∀ y < J, (fS (s y)).val = b y) (h12 : ∀ z ∈ S, 12 ∣ (fS z).val) (hb : Monotone b) (hb12 : ∀ y, 12 ∣ b y)
    (hby : ∀ y, 1000*b y ≤ y) (hJ : 10000 ≤ J) (hm : A + 2*J ≤ m) :
    ∃ Y f R, Started G S fS J v u Y f R := by
  obtain ⟨V, R, c, hV, hg, hc, hcc, hRV, hR8, hR2⟩ := hub_start hb hb12 hby hJ
  have hV (y) (hy : y ∈ V) : y < J := mem_range.1 (hV hy)
  have dle (y : ℕ) : dep b y ≤ y := Nat.sub_le _ _
  have bd (y : ℕ) : dep b y + b y = y := Nat.sub_add_cancel (by have := hby y; omega)
  let X := (range J).filter fun h => h ∉ V
  have hX {h} : h ∈ X ↔ h < J ∧ h ∉ V := by simp only [X, mem_filter, mem_range]
  have cJ {h} (hh : h ∈ X) : c h ∈ V := (hc h (hX.1 hh).1 (hX.1 hh).2).1
  have clt {h} (hh : h ∈ X) : c h < J := hV _ (cJ hh)
  have cinj {h h'} (hh : h ∈ X) (hh' : h' ∈ X) (he : c h = c h') : h = h' := Classical.byContradiction fun hne =>
    (hcc h (hX.1 hh).1 (hX.1 hh).2 h' (hX.1 hh').1 (hX.1 hh').2 hne).1 he
  have vinj {y y'} (hy : y < J) (hy' : y' < J) (he : v y = v y') : y = y' := Classical.byContradiction fun hne =>
    (hR.ne y hy y' hy' hne).1 he
  have uinj {y y'} (hy : y < J) (hy' : y' < J) (he : u y = u y') : y = y' := Classical.byContradiction fun hne =>
    (hR.ne y hy y' hy' hne).2.1 he
  have vu {y y'} (hy : y < J) (hy' : y' < J) (he : v y = u y') : False := by
    by_cases h1 : y = y'
    · subst h1; exact (hR.vu y hy).ne he
    · exact (hR.ne y hy y' hy' h1).2.2 he
  let f : Fin (m+1) → Fin (m+1) := fun z => if z ∈ S then fS z else
    if h : ∃ y, y ∈ V ∧ v y = z then ⟨m - dep b h.choose, by omega⟩ else
    if h : ∃ h, h ∈ X ∧ u (c h) = z then ⟨(h.choose - dep b (c h.choose)) % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩ else 0
  have fSe {z} (hz : z ∈ S) : f z = fS z := if_pos hz
  have fV {y} (hy : y ∈ V) : (f (v y)).val = m - dep b y := by
    have h1 : ∃ y', y' ∈ V ∧ v y' = v y := ⟨y, hy, rfl⟩
    simp only [f]
    rw [if_neg (hR.vS y (hV y hy)), dif_pos h1]
    have h2 : h1.choose = y := vinj (hV _ h1.choose_spec.1) (hV y hy) h1.choose_spec.2
    show m - dep b h1.choose = _
    rw [h2]
  have fX {h} (hh : h ∈ X) : (f (u (c h))).val = h - dep b (c h) := by
    have h0 : ¬ ∃ y', y' ∈ V ∧ v y' = u (c h) := fun ⟨y, hy, he⟩ => vu (hV y hy) (clt hh) he
    have h1 : ∃ h', h' ∈ X ∧ u (c h') = u (c h) := ⟨h, hh, rfl⟩
    simp only [f]
    rw [if_neg (hR.uS _ (clt hh)), dif_neg h0, dif_pos h1]
    have h2 : h1.choose = h := cinj h1.choose_spec.1 hh (uinj (clt h1.choose_spec.1) (clt hh) h1.choose_spec.2)
    show (h1.choose - dep b (c h1.choose)) % (m+1) = _
    rw [h2, Nat.mod_eq_of_lt]
    have := (hX.1 hh).1
    omega
  let Y := S ∪ V.image v ∪ X.image fun h => u (c h)
  have hY {z} : z ∈ Y ↔ z ∈ S ∨ (∃ y ∈ V, v y = z) ∨ ∃ h ∈ X, u (c h) = z := by
    simp only [Y, mem_union, mem_image, or_assoc]
  have yS {z} (hz : z ∈ S) : z ∈ Y := hY.2 (.inl hz)
  have yV {y} (hy : y ∈ V) : v y ∈ Y := hY.2 (.inr (.inl ⟨y, hy, rfl⟩))
  have yX {h} (hh : h ∈ X) : u (c h) ∈ Y := hY.2 (.inr (.inr ⟨h, hh, rfl⟩))
  -- the edge with the length `m - h`
  let ed (h : ℕ) : Sym2 (Fin (m+1)) := if h ∈ V then s(v h, s h) else s(v (c h), u (c h))
  have edV {h} (hh : h ∈ V) : ed h = s(v h, s h) := if_pos hh
  have edX {h} (hh : h ∈ X) : ed h = s(v (c h), u (c h)) := if_neg (hX.1 hh).2
  have edl {h} (hh : h < J) : partialLength f (ed h) = m - h := by
    by_cases h1 : h ∈ V
    · rw [edV h1]
      show distLabel (f (v h)) (f (s h)) = _
      unfold distLabel
      rw [fV h1, fSe (hR.sS h hh), hs h hh]
      have := bd h
      omega
    · have h2 := hX.2 ⟨hh, h1⟩
      rw [edX h2]
      show distLabel (f (v (c h))) (f (u (c h))) = _
      unfold distLabel
      rw [fV (cJ h2), fX h2]
      have := (hc h hh h1).2.1
      omega
  have edm {h} (hh : h < J) : ed h ∈ internal G Y := by
    by_cases h1 : h ∈ V
    · rw [edV h1]
      exact Fam.mem_internal.2 ⟨(hR.vs h hh _ (hR.sS h hh)).2 rfl, yV h1, yS (hR.sS h hh)⟩
    · have h2 := hX.2 ⟨hh, h1⟩
      rw [edX h2]
      exact Fam.mem_internal.2 ⟨hR.vu _ (clt h2), yV (cJ h2), yX h2⟩
  have two {z z'} (hz : z ∈ Y) (hz' : z' ∈ Y) (ha : G.Adj z z') : s(z, z') ∈ internal G S ∨ ∃ h < J, s(z, z') = ed h := by
    have SV {z y} (hz : z ∈ S) (hy : y ∈ V) (ha : G.Adj (v y) z) : s(v y, z) = ed y := by
      rw [edV hy, (hR.vs y (hV y hy) z hz).1 ha]
    have VX {y h} (hy : y ∈ V) (hh : h ∈ X) (ha : G.Adj (v y) (u (c h))) : s(v y, u (c h)) = ed h := by
      by_cases h1 : y = c h
      · rw [edX hh, h1]
      · exact ((hR.sep y (hV y hy) _ (clt hh) h1).2.2 ha).elim
    rcases hY.1 hz with h1 | ⟨y, hy, rfl⟩ | ⟨h, hh, rfl⟩ <;> rcases hY.1 hz' with h1' | ⟨y', hy', rfl⟩ | ⟨h', hh', rfl⟩
    · exact .inl (Fam.mem_internal.2 ⟨ha, h1, h1'⟩)
    · exact .inr ⟨y', hV _ hy', by rw [Sym2.eq_swap]; exact SV h1 hy' ha.symm⟩
    · exact (hR.us _ (clt hh') z h1 ha.symm).elim
    · exact .inr ⟨y, hV _ hy, SV h1' hy ha⟩
    · by_cases h1 : y = y'
      · subst h1; exact (G.loopless _ ha).elim
      · exact ((hR.sep y (hV y hy) y' (hV y' hy') h1).1 ha).elim
    · exact .inr ⟨h', (hX.1 hh').1, VX hy hh' ha⟩
    · exact (hR.us _ (clt hh) z' h1' ha).elim
    · exact .inr ⟨h, (hX.1 hh).1, by rw [Sym2.eq_swap]; exact VX hy' hh ha.symm⟩
    · by_cases h1 : c h = c h'
      · rw [h1] at ha; exact (G.loopless _ ha).elim
      · exact ((hR.sep _ (clt hh) _ (clt hh') h1).2.1 ha).elim
  have cases {a} (ha : a ∈ internal G Y) : a ∈ internal G S ∨ ∃ h < J, a = ed h := by
    induction a using Sym2.inductionOn with
    | _ z z' =>
      obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 ha
      exact two h2 h3 h1
  have same {a} (ha : a ∈ internal G S) : partialLength f a = partialLength fS a :=
    same_length G (fun z hz => fSe (mem_coe.1 hz)) (mem_coe.2 ha)
  have small {a} (ha : a ∈ internal G S) : partialLength f a ≤ A := by
    rw [same ha]
    induction a using Sym2.inductionOn with
    | _ z z' =>
      obtain ⟨_, h2, h3⟩ := Fam.mem_internal.1 ha
      have h4 := hA z h2
      have h5 := hA z' h3
      show distLabel (fS z) (fS z') ≤ A
      unfold distLabel; omega
  have ddl {y} (hy : y ∈ V) : dep b y < J := (dle y).trans_lt (hV y hy)
  have xb {h} (hh : h ∈ X) : 5*(h - dep b (c h)) ≤ 4*J ∧ ¬ 12 ∣ h - dep b (c h) ∧ h - dep b (c h) < J := by
    obtain ⟨_, _, h3, h4⟩ := hc h (hX.1 hh).1 (hX.1 hh).2
    exact ⟨h3, h4, by omega⟩
  refine ⟨Y, f, R, ⟨⟨?_, ?_⟩, fun z hz => yS hz, fun z hz => fSe hz, ?_, ?_, ?_, ?_, ?_, ?_, hR2⟩⟩
  · intro z hz z' hz' he
    have he' : (f z).val = (f z').val := congrArg Fin.val he
    rcases hY.1 (mem_coe.1 hz) with h1 | ⟨y, hy, rfl⟩ | ⟨h, hh, rfl⟩ <;>
      rcases hY.1 (mem_coe.1 hz') with h1' | ⟨y', hy', rfl⟩ | ⟨h', hh', rfl⟩
    · rw [fSe h1, fSe h1'] at he
      exact hf.inj (mem_coe.2 h1) (mem_coe.2 h1') he
    · rw [fSe h1, fV hy'] at he'
      have := hA z h1; have := ddl hy'; omega
    · rw [fSe h1, fX hh'] at he'
      exact ((xb hh').2.1 (he' ▸ h12 z h1)).elim
    · rw [fSe h1', fV hy] at he'
      have := hA z' h1'; have := ddl hy; omega
    · rw [fV hy, fV hy'] at he'
      have h1 := ddl hy; have h2 := ddl hy'
      rw [(hg y hy).inj (hg y' hy') (by omega)]
    · rw [fV hy, fX hh'] at he'
      have := ddl hy; have := (xb hh').2.2; omega
    · rw [fSe h1', fX hh] at he'
      exact ((xb hh).2.1 (he'.symm ▸ h12 z' h1')).elim
    · rw [fV hy', fX hh] at he'
      have := ddl hy'; have := (xb hh).2.2; omega
    · rw [fX hh, fX hh'] at he'
      by_cases h1 : h = h'
      · rw [h1]
      · exact ((hcc h (hX.1 hh).1 (hX.1 hh).2 h' (hX.1 hh').1 (hX.1 hh').2 h1).2 he').elim
  · intro a ha a' ha' he
    rcases cases (mem_coe.1 ha) with h1 | ⟨h, hh, rfl⟩ <;> rcases cases (mem_coe.1 ha') with h1' | ⟨h', hh', rfl⟩
    · exact hf.diff (mem_coe.2 h1) (mem_coe.2 h1') (by rw [← same h1, ← same h1']; exact he)
    · have := small h1; rw [he, edl hh'] at this; omega
    · have := small h1'; rw [← he, edl hh] at this; omega
    · rw [edl hh, edl hh'] at he
      rw [show h = h' by omega]
  · intro z hz
    rcases hY.1 hz with h1 | ⟨y, hy, rfl⟩ | ⟨h, hh, rfl⟩
    · exact .inl h1
    · exact .inr ⟨y, hV y hy, .inl rfl⟩
    · exact .inr ⟨c h, clt hh, .inr ⟨rfl, yV (cJ hh)⟩⟩
  · intro z hz
    rcases hY.1 hz with h1 | ⟨y, hy, rfl⟩ | ⟨h, hh, rfl⟩
    · exact .inl h1
    · rw [fV hy]; have := ddl hy; exact .inr (.inl (by omega))
    · rw [fX hh]; exact .inr (.inr ⟨(xb hh).1, (xb hh).2.1⟩)
  · intro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hd
    rcases cases ha with h1 | ⟨h, hh, rfl⟩
    · exact .inl (mem_image.2 ⟨a, h1, (same h1).symm⟩)
    · rw [edl hh]; exact .inr (by omega)
  · intro d hd hdJ
    exact mem_image.2 ⟨ed (m-d), edm (by omega), by rw [edl (by omega)]; omega⟩
  · refine (card_union_le _ _).trans ?_
    have h1 := card_union_le S (V.image v)
    have h2 := (card_image_le (s:=V) (f:=v)).trans (card_le_card (fun y hy => mem_range.2 (hV y hy) : V ⊆ range J))
    have h3 := (card_image_le (s:=X) (f:=fun h => u (c h))).trans (card_filter_le (range J) _)
    rw [card_range] at h2 h3
    omega
  · intro r hr
    have h1 := hRV hr
    obtain ⟨h2, h3⟩ := hR8 r hr
    refine ⟨hV r h1, yV h1, fun h4 => ?_, ?_⟩
    · rcases hY.1 h4 with h5 | ⟨y, hy, h5⟩ | ⟨h, hh, h5⟩
      · exact hR.uS r (hV r h1) h5
      · exact vu (hV y hy) (hV r h1) h5
      · exact h3 h (hX.1 hh).1 (hX.1 hh).2 (uinj (clt hh) (hV r h1) h5)
    · rw [fV h1]; have := dle r; omega

/-- **Repairs**: every missing long length can be made at every spare vertex. -/
theorem Started.repair {Y : Finset (Fin (m+1))} {f : Fin (m+1) → Fin (m+1)} {R : Finset ℕ}
    (h : Started G S fS J v u Y f R) (hA : ∀ z ∈ S, (fS z).val ≤ A) (hAJ : 8*A < 7*J) {d : ℕ} (hd : d ≤ m)
    (hdJ : d + J ≤ m) (hd2 : m < d + (m - J)) {r : ℕ} (hr : r ∈ R) :
    ∃ x : Fin (m+1), 1 ≤ x.val ∧ x ∉ Y.image f ∧ distLabel x (f (v r)) = d := by
  obtain ⟨_, h1, _, h2⟩ := h.spare r hr
  have h3 := (f (v r)).isLt
  refine ⟨⟨(f (v r)).val - d, by omega⟩, ?_, fun h4 => ?_, ?_⟩
  · show 1 ≤ (f (v r)).val - d
    omega
  · obtain ⟨z, hz, he⟩ := mem_image.1 h4
    have he : (f z).val = (f (v r)).val - d := congrArg Fin.val he
    rcases h.lab z hz with h5 | h5 | h5
    · rw [h.eqS z h5] at he
      have := hA z h5; omega
    · omega
    · omega
  · unfold distLabel
    show ((((f (v r)).val - d : ℕ) : ℤ) - _).natAbs = d
    omega

end LargeTrees.Start
