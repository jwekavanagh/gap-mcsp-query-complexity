import Research.Polynomial
namespace Research.Query.Poly
noncomputable section

structure Coding (n : ℕ) (F : Type) [Field F] where
  coord : F ≃ (Fin n → Bool)
  basis : Fin n → F
  add : ∀ x y i, coord (x+y) i = (coord x i ^^ coord y i)
  sum : ∀ x, (∑ i, if coord x i then basis i else 0) = x


theorem Coding.product {n : ℕ} {F : Type} [Field F] (d : Coding n F) (x y : F) :
    x * y = ∑ p : Fin n × Fin n, (if d.coord x p.1 && d.coord y p.2
      then d.basis p.1 * d.basis p.2 else 0) := by
  calc
    _ = (∑ i, if d.coord x i then d.basis i else 0) *
        (∑ j, if d.coord y j then d.basis j else 0) := by rw [d.sum,d.sum]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      cases d.coord x i <;> cases d.coord y j <;> simp

end
end Research.Query.Poly
#print axioms Research.Query.Poly.Coding.product
