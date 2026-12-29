module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finite.GaloisField

namespace Research.BinaryField

private def bit : ZMod 2 ≃ Bool where
  toFun x := decide (x = 1)
  invFun b := if b then 1 else 0
  left_inv := by decide
  right_inv := by decide

private theorem bit_add : ∀ x y, bit (x+y) = (bit x ^^ bit y) := by decide

private theorem bit_value : ∀ x : ZMod 2, x = if bit x then 1 else 0 := by decide

public theorem exists_field (n : ℕ) (hn : n ≠ 0) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F,
      ∃ coord : F ≃ (Fin n → Bool), ∃ basis : Fin n → F,
        (∀ x y i, coord (x+y) i = (coord x i ^^ coord y i)) ∧
        (∀ x, (∑ i, if coord x i then basis i else 0) = x) := by
  let F := GaloisField 2 n
  let inst : Fintype F := Fintype.ofFinite _
  let b := Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 hn)
  let coord := b.equivFun.toEquiv.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) bit)
  have eq : ∀ x i, coord x i = bit (b.repr x i) := by
    intro x i
    change bit (b.equivFun x i) = _
    rw [b.equivFun_apply]
  refine ⟨F,inferInstance,inst,coord,b,?_,?_⟩
  · intro x y i
    simp only [eq,map_add,Finsupp.add_apply,bit_add]
  · intro x
    refine Eq.trans ?_ (b.sum_repr x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eq]
    have a := bit_value (b.repr x i)
    cases h : bit (b.repr x i) <;> rw [h] at a <;> simp [a]

end Research.BinaryField
#print axioms Research.BinaryField.exists_field
