import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Research.Directed
open Finset
variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq I]

def charge (w : J → I → ℕ) (f g : J → I) :=
  ∑ j, if f j = g j then 0 else w j (f j)

def loss (w : J → I → ℕ) (g : I → J → I) :=
  ∑ j, ∑ i, if ∀ k, g k j ≠ i then w j i else 0

theorem repair (w : J → I → ℕ) (f g : I → J → I)
    (full : ∀ j i, ∃ k, f k j = i) :
    loss w g ≤ ∑ k, charge w (f k) (g k) := by
  classical
  unfold loss charge
  rw [sum_comm (s := (univ : Finset I)) (t := (univ : Finset J))]
  refine sum_le_sum fun j _ => ?_
  calc
    _ ≤ ∑ i, ∑ k, if f k j = i ∧ f k j ≠ g k j then w j i else 0 := by
      apply sum_le_sum
      intro i _
      split
      next miss =>
        obtain ⟨k,hk⟩ := full j i
        have h : f k j ≠ g k j := by rw [hk]; exact Ne.symm (miss k)
        exact le_trans (by simp [hk,Ne.symm (miss k)] :
          w j i ≤ if f k j = i ∧ f k j ≠ g k j then w j i else 0)
          (single_le_sum (f := fun k => if f k j = i ∧ f k j ≠ g k j then w j i else 0)
            (fun _ _ => Nat.zero_le _) (mem_univ k))
      next => exact Nat.zero_le _
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      by_cases h : f k j = g k j
      · simp [h]
      · simp [h]

theorem discard {C : Type} (s : Finset C) (w : C → ℕ) (M : ℕ) :
    M * ∑ i ∈ s, (if M < w i then w i else 0) ≤ ∑ i ∈ s, w i ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  split
  next h => exact Nat.mul_le_mul_right _ h.le
  next => simp

end Research.Directed
#print axioms Research.Directed.repair
#print axioms Research.Directed.discard
