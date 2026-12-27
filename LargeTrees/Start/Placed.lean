import LargeTrees.Place.Tiles

/-!
# Placing pieces next to a labelled separator

`exists_placed`: vertices `vt i` with a side and a position, edges coded by `Ec`; distinct positions on each side and
distinct sums along the edges give a valid labelling together with `S`.
-/

noncomputable section

namespace LargeTrees.Start
open Finset SimpleGraph RandomTree RandomTree.Prune RandomTree.Rounding Function LargeTrees.Place
open scoped Classical

variable {m J A : ℕ} {G : SimpleGraph (Fin (m+1))} {S : Finset (Fin (m+1))} {fS : Fin (m+1) → Fin (m+1)}

theorem exists_placed {ι κ : Type} {I : Finset ι} {vt : ι → Fin (m+1)} {sd : ι → Bool} {ps : ι → ℕ} {Ec : Finset κ}
    {a b : κ → ι} (hf : Valid G S fS) (hA : ∀ z ∈ S, (fS z).val ≤ A) (hm : A + 2*J ≤ m)
    (inj : ∀ i ∈ I, ∀ j ∈ I, vt i = vt j → i = j) (out : ∀ i ∈ I, vt i ∉ S) (lt : ∀ i ∈ I, ps i < J)
    (lab : ∀ i ∈ I, ∀ j ∈ I, sd i = sd j → ps i = ps j → i = j)
    (ed : ∀ k ∈ Ec, a k ∈ I ∧ b k ∈ I ∧ sd (a k) = true ∧ sd (b k) = false ∧ G.Adj (vt (a k)) (vt (b k)))
    (ed' : ∀ i ∈ I, ∀ j ∈ I, G.Adj (vt i) (vt j) → ∃ k ∈ Ec, (i = a k ∧ j = b k) ∨ (i = b k ∧ j = a k))
    (far : ∀ i ∈ I, ∀ z ∈ S, ¬ G.Adj (vt i) z)
    (len : ∀ k ∈ Ec, ∀ k' ∈ Ec, ps (a k) + ps (b k) = ps (a k') + ps (b k') → k = k')
    (free : ∀ z ∈ S, ∀ i ∈ I, sd i = true → ps i ≠ (fS z).val) :
    ∃ f, Valid G (S ∪ I.image vt) f ∧ (∀ z ∈ S, f z = fS z) ∧ (∀ i ∈ I, (f (vt i)).val = atd m (sd i) (ps i)) ∧
      ∀ d, d ∈ lengths G (S ∪ I.image vt) f ↔ d ∈ lengths G S fS ∨ ∃ k ∈ Ec, d = m - (ps (a k) + ps (b k)) := by
  let f : Fin (m+1) → Fin (m+1) := fun z => if z ∈ S then fS z else
    if h : ∃ i, i ∈ I ∧ vt i = z then ⟨atd m (sd h.choose) (ps h.choose) % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩ else 0
  have fSe {z} (hz : z ∈ S) : f z = fS z := if_pos hz
  have fI {i} (hi : i ∈ I) : (f (vt i)).val = atd m (sd i) (ps i) := by
    have h1 : ∃ j, j ∈ I ∧ vt j = vt i := ⟨i, hi, rfl⟩
    simp only [f]
    rw [if_neg (out i hi), dif_pos h1]
    have h2 : h1.choose = i := inj _ h1.choose_spec.1 _ hi h1.choose_spec.2
    show atd m (sd h1.choose) (ps h1.choose) % (m+1) = _
    rw [h2, Nat.mod_eq_of_lt]
    have := lt i hi
    unfold atd; split <;> omega
  have hY {z} : z ∈ S ∪ I.image vt ↔ z ∈ S ∨ ∃ i ∈ I, vt i = z := by rw [mem_union, mem_image]
  have le {k} (hk : k ∈ Ec) : partialLength f s(vt (a k), vt (b k)) = m - (ps (a k) + ps (b k)) := by
    obtain ⟨h1, h2, h3, h4, _⟩ := ed k hk
    show distLabel (f (vt (a k))) (f (vt (b k))) = _
    have := lt _ h1; have := lt _ h2
    unfold distLabel
    rw [fI h1, fI h2, h3, h4]
    simp only [atd, if_true, Bool.false_eq_true, if_false]
    omega
  have em {k} (hk : k ∈ Ec) : s(vt (a k), vt (b k)) ∈ internal G (S ∪ I.image vt) := by
    obtain ⟨h1, h2, _, _, h5⟩ := ed k hk
    exact Fam.mem_internal.2 ⟨h5, hY.2 (.inr ⟨_, h1, rfl⟩), hY.2 (.inr ⟨_, h2, rfl⟩)⟩
  have cases {x} (hx : x ∈ internal G (S ∪ I.image vt)) : x ∈ internal G S ∨ ∃ k ∈ Ec, x = s(vt (a k), vt (b k)) := by
    induction x using Sym2.inductionOn with
    | _ z z' =>
      obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 hx
      rcases hY.1 h2 with h2 | ⟨i, hi, rfl⟩ <;> rcases hY.1 h3 with h3 | ⟨j, hj, rfl⟩
      · exact .inl (Fam.mem_internal.2 ⟨h1, h2, h3⟩)
      · exact (far j hj z h2 h1.symm).elim
      · exact (far i hi z' h3 h1).elim
      · obtain ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := ed' i hi j hj h1
        · exact .inr ⟨k, hk, rfl⟩
        · exact .inr ⟨k, hk, Sym2.eq_swap⟩
  have same {x} (hx : x ∈ internal G S) : partialLength f x = partialLength fS x :=
    same_length G (fun z hz => fSe (mem_coe.1 hz)) (mem_coe.2 hx)
  have small {x} (hx : x ∈ internal G S) : partialLength f x ≤ A := by
    rw [same hx]
    induction x using Sym2.inductionOn with
    | _ z z' =>
      obtain ⟨_, h2, h3⟩ := Fam.mem_internal.1 hx
      have h4 := hA z h2
      have h5 := hA z' h3
      show distLabel (fS z) (fS z') ≤ A
      unfold distLabel; omega
  have big {k} (hk : k ∈ Ec) : ps (a k) + ps (b k) + A < m := by
    obtain ⟨h1, h2, _⟩ := ed k hk
    have := lt _ h1; have := lt _ h2; omega
  refine ⟨f, ⟨?_, ?_⟩, fun z hz => fSe hz, fun i hi => fI hi, fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · intro z hz z' hz' he
    have he' : (f z).val = (f z').val := congrArg Fin.val he
    have key {z i} (hz : z ∈ S) (hi : i ∈ I) (he : (f z).val = (f (vt i)).val) : False := by
      rw [fSe hz, fI hi] at he
      have h1 := hA z hz
      have h2 := lt i hi
      by_cases h3 : sd i = true
      · rw [h3] at he; exact free z hz i hi h3 (by simpa [atd] using he.symm)
      · rw [Bool.eq_false_iff.2 h3] at he
        simp only [atd, Bool.false_eq_true, if_false] at he; omega
    rcases hY.1 (mem_coe.1 hz) with h1 | ⟨i, hi, rfl⟩ <;> rcases hY.1 (mem_coe.1 hz') with h2 | ⟨j, hj, rfl⟩
    · rw [fSe h1, fSe h2] at he
      exact hf.inj (mem_coe.2 h1) (mem_coe.2 h2) he
    · exact (key h1 hj he').elim
    · exact (key h2 hi he'.symm).elim
    · rw [fI hi, fI hj] at he'
      have h1 := lt i hi; have h2 := lt j hj
      have h3 : sd i = sd j ∧ ps i = ps j := by
        unfold atd at he'
        cases h4 : sd i <;> cases h5 : sd j <;>
          simp only [h4, h5, if_true, Bool.false_eq_true, if_false, true_and, false_and] at he' ⊢ <;> omega
      rw [lab i hi j hj h3.1 h3.2]
  · intro x hx x' hx' he
    rcases cases (mem_coe.1 hx) with h1 | ⟨k, hk, rfl⟩ <;> rcases cases (mem_coe.1 hx') with h2 | ⟨k', hk', rfl⟩
    · exact hf.diff (mem_coe.2 h1) (mem_coe.2 h2) (by rw [← same h1, ← same h2]; exact he)
    · have h3 := small h1; have h4 := big hk'; rw [he, le hk'] at h3; omega
    · have h3 := small h2; have h4 := big hk; rw [← he, le hk] at h3; omega
    · rw [le hk, le hk'] at he
      have := big hk; have := big hk'
      rw [len k hk k' hk' (by omega)]
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
    rcases cases hx with h1 | ⟨k, hk, rfl⟩
    · exact .inl (mem_image.2 ⟨x, h1, (same h1).symm⟩)
    · exact .inr ⟨k, hk, le hk⟩
  · rcases hd with hd | ⟨k, hk, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hd
      refine mem_image.2 ⟨x, ?_, same hx⟩
      induction x using Sym2.inductionOn with
      | _ z z' =>
        obtain ⟨h1, h2, h3⟩ := Fam.mem_internal.1 hx
        exact Fam.mem_internal.2 ⟨h1, hY.2 (.inl h2), hY.2 (.inl h3)⟩
    · exact mem_image.2 ⟨_, em hk, le hk⟩

end LargeTrees.Start
