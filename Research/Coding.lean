import Research.BinaryField
import Research.Physical

namespace Research.Query.Poly

theorem coding (n : ℕ) (hn : n ≠ 0) :
    ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, Nonempty (Coding n F) := by
  obtain ⟨F,hf,fin,e,b,add,sum⟩ := BinaryField.exists_field n hn
  exact ⟨F,hf,fin,⟨⟨e,b,add,sum⟩⟩⟩

/-- Fully instantiated finite adaptive bound. Only numerical constraints on
the dimensions, thresholds and budgets remain. -/
theorem adaptive_bound {n d l h k t j q v L U : ℕ}
    (hn : n ≠ 0) (rows : n = d+l) (keys : h+k ≤ n)
    (hj : 0 < j) (lim : j ≤ t)
    (light : 4*q ≤ j * (2^h*2^k) * 2^l)
    (high : (j+j) * 2^l ≤ v+1)
    (room : programs n U < (2^l)^(2^d))
    (budget : yesBudget n l h k t ≤ L)
    (A : Law (Tree n)) (ε : ℝ) (correct : Correct A L U ε) :
    ∃ x, Yes L x ∧
      (q:ℝ) * (1-2*ε-((programs n U:ℝ)/(((2:ℝ)^l)^(2^d))
        + ((2:ℝ)^h*2^k) * (1/4:ℝ)^j +
        ((2:ℝ)^h*2^k)*((v.choose t : ℝ)*2^t*(((2:ℝ)^l)⁻¹)^t))) ≤ avg A (fun T => cost T x) := by
  obtain ⟨F,inst,fin,⟨c⟩⟩ := coding n hn
  exact lower c (cutOf rows) (cutOf (show n = h+k+(n-(h+k)) by omega))
    (cutOf (show h+k = h+k from rfl)) hj lim light high room budget A ε correct
end Research.Query.Poly
#print axioms Research.Query.Poly.coding
#print axioms Research.Query.Poly.adaptive_bound
