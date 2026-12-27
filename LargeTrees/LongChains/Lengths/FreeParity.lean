import LargeTrees.LongChains.Finish.FillHoles
import LargeTrees.LongChains.Labelling.Partial

/-!
# Classes 3/4: parity of the free lengths

The sum of the lengths of the links inside `S` has the parity of the sum of `degree * label` plus the contact values. So packets of even degree do not matter for the parity of the free lengths.
-/

noncomputable section
namespace LargeTrees.LongChains
open Finset LargeTrees.Completion
open scoped Classical

/-- Value of a contact. -/
def ctv {V 𝓛 : Type} (a : 𝓛 → ℤ ⊕ V) (l : 𝓛) : ℕ := Sum.elim Int.natAbs (fun _ => 0) (a l)
/-- Degree inside `S`. -/
def dgS {V 𝓛 : Type} [Fintype 𝓛] (a : 𝓛 → ℤ ⊕ V) (b : 𝓛 → V) (S : Finset V) (v : V) : ℕ := (univ.filter fun l => Ins a b S l ∧ a l = .inr v).card + (univ.filter fun l => Ins a b S l ∧ b l = v).card

/-- **Parity of the free lengths.** -/
theorem par_sum {V 𝓛 : Type} [Fintype 𝓛] {H : ℕ} {a : 𝓛 → ℤ ⊕ V} {b : 𝓛 → V} {S : Finset V} {q : V → ℕ} (h : Part H a b S q) :
    (∑ d ∈ freeD H a b S q, d.val + ∑ v ∈ S, dgS a b S v * q v + ∑ l ∈ univ.filter (Ins a b S), ctv a l) % 2 = (∑ d ∈ range H, d) % 2 := by
  obtain ⟨I, hI⟩ : ∃ I, I = univ.filter (Ins a b S) := ⟨_, rfl⟩
  have mI {l} : l ∈ I ↔ Ins a b S l := by rw [hI, mem_filter]; exact and_iff_right (mem_univ _)
  have A : ∑ d ∈ range H, d = ∑ d ∈ freeD H a b S q, d.val + ∑ l ∈ I, llen a b q l := by
    have e1 : ∑ l ∈ I, llen a b q l = ∑ d ∈ (range H).filter (· ∈ I.image (llen a b q)), d := by
      have : (range H).filter (· ∈ I.image (llen a b q)) = I.image (llen a b q) := by
        ext d; rw [mem_filter]; refine ⟨fun h => h.2, fun hd => ⟨?_, hd⟩⟩
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hd; exact mem_range.2 (h.len l (mI.1 hl)).2
      rw [this, sum_image fun l hl l' hl' e => h.linj (mI.1 hl) (mI.1 hl') e]
    have e2 : ∑ d ∈ freeD H a b S q, d.val = ∑ d ∈ (range H).filter (¬ · ∈ I.image (llen a b q)), d := by
      refine (sum_map (freeD H a b S q) Fin.valEmbedding fun d => d).symm.trans (sum_subset (fun d hd => ?_) fun d hd hd' => ?_)
      · obtain ⟨d, hd2, rfl⟩ := mem_map.1 hd
        refine mem_filter.2 ⟨mem_range.2 d.2, fun h1 => ?_⟩
        obtain ⟨l, hl, e⟩ := mem_image.1 h1
        exact (mem_filter.1 hd2).2.2 l (mI.1 hl) e
      · obtain ⟨h1, h2⟩ := mem_filter.1 hd
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · exact h0
        · exact (hd' (mem_map.2 ⟨⟨d, mem_range.1 h1⟩, mem_filter.2 ⟨mem_univ _, h0, fun l hl e => h2 (mem_image.2 ⟨l, mI.2 hl, e⟩)⟩, rfl⟩)).elim
    rw [e1, e2, add_comm]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have B : ∀ l ∈ I, llen a b q l % 2 = (ctv a l + (∑ v ∈ S, if a l = .inr v then q v else 0) + ∑ v ∈ S, if b l = v then q v else 0) % 2 := fun l hl => by
    obtain ⟨h1, h2⟩ := mI.1 hl
    rw [sum_ite_eq S (b l) q, if_pos h2]
    unfold llen ctv
    rcases ha : a l with c | u
    · rw [sum_eq_zero fun v _ => if_neg (by simp)]
      show ((c:ℤ) - q (b l)).natAbs % 2 = (c.natAbs + 0 + q (b l)) % 2
      omega
    · rw [sum_eq_single u (fun v _ hv => if_neg fun e => hv (Sum.inr.inj e).symm) fun h => absurd (h1 u ha) h, if_pos rfl]
      show ((q u:ℤ) - q (b l)).natAbs % 2 = (0 + q u + q (b l)) % 2
      omega
  have C : ∑ v ∈ S, dgS a b S v * q v = ∑ l ∈ I, ((∑ v ∈ S, if a l = .inr v then q v else 0) + ∑ v ∈ S, if b l = v then q v else 0) := by
    rw [sum_add_distrib, sum_comm, sum_comm (s := I) (f := fun l v => if b l = v then q v else 0), ← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, ← add_mul, hI, filter_filter, filter_filter]
    rfl
  have D : (∑ l ∈ I, llen a b q l) % 2 = (∑ v ∈ S, dgS a b S v * q v + ∑ l ∈ I, ctv a l) % 2 := by
    rw [C, ← sum_add_distrib, sum_nat_mod, sum_nat_mod I 2 fun l => _ + ctv a l]
    refine congrArg (· % 2) (sum_congr rfl fun l hl => ?_)
    rw [B l hl]; congr 1; ring
  rw [A, ← hI]; omega
end LargeTrees.LongChains
