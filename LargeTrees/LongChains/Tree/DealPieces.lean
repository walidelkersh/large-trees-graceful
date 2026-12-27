import Mathlib

/-!
# Classes 3/4: pieces of one shape are dealt out to the rows

`K` rows get `n` pieces each. Dealt out in the order of their demands `f`, the total demands of two rows differ by at most `2a`.
-/

namespace LargeTrees.LongChains
open Finset

private lemma deal_aux {K n : ℕ} (g : Fin (n * K) → ℤ) (hg : Monotone g)
    {a : ℤ} (ha : 0 ≤ a) (hga : ∀ i, |g i| ≤ a) (c c' : Fin K) :
    ∑ j : Fin n, g (finProdFinEquiv (j, c)) -
      ∑ j : Fin n, g (finProdFinEquiv (j, c')) ≤ 2 * a := by
  cases n with
  | zero =>
    rw [Fin.sum_univ_zero, Fin.sum_univ_zero]
    linarith only [ha]
  | succ m =>
    have h1 : ∑ j : Fin (m + 1), g (finProdFinEquiv (j, c)) =
        (∑ j : Fin m, g (finProdFinEquiv (Fin.castSucc j, c))) +
          g (finProdFinEquiv (Fin.last m, c)) :=
      Fin.sum_univ_castSucc (fun j => g (finProdFinEquiv (j, c)))
    have h2 : ∑ j : Fin (m + 1), g (finProdFinEquiv (j, c')) =
        g (finProdFinEquiv (0, c')) +
          ∑ j : Fin m, g (finProdFinEquiv (j.succ, c')) :=
      Fin.sum_univ_succ (fun j => g (finProdFinEquiv (j, c')))
    have hstep (j : Fin m) :
        g (finProdFinEquiv (Fin.castSucc j, c)) ≤ g (finProdFinEquiv (j.succ, c')) := by
      refine hg ?_
      rw [← Fin.val_fin_le]
      change (c : ℕ) + K * (Fin.castSucc j : ℕ) ≤ (c' : ℕ) + K * (j.succ : ℕ)
      rw [Fin.coe_castSucc, Fin.val_succ, Nat.mul_add, Nat.mul_one]
      calc
        (c : ℕ) + K * (j : ℕ) ≤ K + K * (j : ℕ) := Nat.add_le_add_right c.isLt.le _
        _ = K * (j : ℕ) + K := Nat.add_comm _ _
        _ ≤ (c' : ℕ) + (K * (j : ℕ) + K) := Nat.le_add_left _ _
    have hsum : ∑ j : Fin m, g (finProdFinEquiv (Fin.castSucc j, c)) ≤
        ∑ j : Fin m, g (finProdFinEquiv (j.succ, c')) :=
      Finset.sum_le_sum fun j _ => hstep j
    have hlast : g (finProdFinEquiv (Fin.last m, c)) ≤ a :=
      (abs_le.mp (hga (finProdFinEquiv (Fin.last m, c)))).2
    have hfirst : -a ≤ g (finProdFinEquiv (0, c')) :=
      (abs_le.mp (hga (finProdFinEquiv (0, c')))).1
    rw [h1, h2]
    linarith only [hsum, hlast, hfirst]

/-- **Dealing.** -/
theorem deal {K n : ℕ} (f : Fin (n*K) → ℤ) {a : ℤ} (ha : 0 ≤ a) (hf : ∀ i, |f i| ≤ a) :
    ∃ e : Fin n × Fin K ≃ Fin (n*K), ∀ c c' : Fin K, |∑ j, f (e (j, c)) - ∑ j, f (e (j, c'))| ≤ 2*a := by
  refine ⟨finProdFinEquiv.trans (Tuple.sort f), fun c c' => ?_⟩
  simp only [Equiv.trans_apply]
  have hmono : Monotone fun i => f (Tuple.sort f i) := Tuple.monotone_sort f
  have hbound : ∀ i, |f (Tuple.sort f i)| ≤ a := fun i => hf (Tuple.sort f i)
  have hle1 : ∑ j : Fin n, f (Tuple.sort f (finProdFinEquiv (j, c))) -
      ∑ j : Fin n, f (Tuple.sort f (finProdFinEquiv (j, c'))) ≤ 2 * a :=
    deal_aux (fun i => f (Tuple.sort f i)) hmono ha hbound c c'
  have hle2 : ∑ j : Fin n, f (Tuple.sort f (finProdFinEquiv (j, c'))) -
      ∑ j : Fin n, f (Tuple.sort f (finProdFinEquiv (j, c))) ≤ 2 * a :=
    deal_aux (fun i => f (Tuple.sort f i)) hmono ha hbound c' c
  exact abs_le.mpr ⟨(by linarith only [hle2]), hle1⟩

end LargeTrees.LongChains
