import Research.Pairs
import Research.Directed
namespace Research.Query
open Finset GapQuery
variable {X J I : Type} [DecidableEq X] [DecidableEq J] [Fintype J]
  [DecidableEq I] [Fintype I]

def weightAt (h : X → J × I) (U : Finset X) (j : J) (i : I) :=
  (U.filter fun x => h x = (j,i)).card

omit [DecidableEq X] in
theorem cells_sum (h : X → J × I) (U : Finset X) (v : J → I → ℕ) :
    ∑ j, ∑ i, weightAt h U j i * v j i = ∑ x ∈ U, v (h x).1 (h x).2 := by
  simp only [weightAt,card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [show (∑ j, ∑ i, ∑ x ∈ U, if h x = (j,i) then v j i else 0) =
    ∑ j, ∑ x ∈ U, ∑ i, if h x = (j,i) then v j i else 0 from
      sum_congr rfl fun _ _ => sum_comm, sum_comm]
  apply sum_congr rfl
  intro x _
  obtain ⟨j,i,e⟩ : ∃ j i, h x = (j,i) := ⟨_,_,Prod.mk.eta.symm⟩
  simp [e,ite_and]

theorem cells_square (h : X → J × I) (U : Finset X) :
    ∑ j, ∑ i, weightAt h U j i ^ 2 = collisions h U + U.card := by
  simp only [pow_two]
  rw [cells_sum h U (weightAt h U)]
  unfold collisions
  conv_rhs => rhs; rw [show U.card = ∑ _x ∈ U, 1 by simp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  simp only [weightAt,Prod.mk.eta,card_filter]
  rw [← add_sum_erase _ _ hx,add_comm]
  simp [eq_comm]

def clipped (w : J → I → ℕ) (M : ℕ) (j : J) (i : I) :=
  if M < w j i then 0 else w j i

theorem clip_loss (h : X → J × I) (U : Finset X) (M : ℕ) :
    (M+1) * ∑ j, ∑ i, (if M < weightAt h U j i then weightAt h U j i else 0)
      ≤ collisions h U + U.card := by
  rw [← cells_square,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  split
  next a => rw [sq];exact Nat.mul_le_mul_right _ a
  next => simp

omit [DecidableEq X] in
theorem missed_cells (h : X → J × I) (U : Finset X) (M : ℕ) (g : I → J → I) :
    (U.filter fun x => ∀ k, g k (h x).1 ≠ (h x).2).card ≤
      (∑ j, ∑ i, if M < weightAt h U j i then weightAt h U j i else 0) +
      Directed.loss (clipped (weightAt h U) M) g := by
  rw [card_filter,← cells_sum h U (fun j i => if ∀ k, g k j ≠ i then 1 else 0)]
  unfold Directed.loss
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold clipped
  split_ifs <;> simp

#print axioms Research.Query.missed_cells
#print axioms Research.Query.clip_loss
end Research.Query
