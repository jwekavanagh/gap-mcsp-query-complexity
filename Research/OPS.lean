import Research.Rounding

namespace Research.Query

theorem ops {γ c : ℝ} (hg : 0 < γ) (hb : γ < 1) (hc : 0 < c) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∃ N : ℕ, ∀ n ≥ N,
      let H := (2:ℝ)^(γ*n)
      let L := ⌊H/(c*n)⌋₊
      ∀ U : ℕ, (U = ⌈H⌉₊ ∨ U = ⌊H⌋₊+1) →
      ∀ na worst one : Bool,
        A * 2^n / n ≤ optimum n L U na worst one (1/4) ∧
        optimum n L U na worst one (1/4) ≤ B * 2^n / n := by
  obtain ⟨N,threshold⟩ := rounded hg hb hc
  obtain ⟨K,C,M,hk,hC,order⟩ := four_costs (α:=γ/2) (β:=(1+γ)/2)
    (by linarith) (by linarith) (by linarith)
  refine ⟨1/(4*c*K),C/c,by positivity,by positivity,N+M+1,?_⟩
  intro n hn H L U hu na worst one
  obtain ⟨lo,gap,hi,small,big⟩ := threshold n (by omega) U hu
  have up : 0 < U := by omega
  have np : 0 < n := by omega
  obtain ⟨low,high⟩ := order n (by omega) L U lo gap hi na worst one
  refine ⟨le_trans ?_ low,high.trans ?_⟩
  · calc
      _ = (2:ℝ)^n * U / (4*c*K*n*U) := by field_simp
      _ ≤ (2:ℝ)^n * (4*c*n*L) / (4*c*K*n*U) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left small (by positivity)) (by positivity)
      _ = _ := by field_simp
  · calc
      _ = C * (2:ℝ)^n * (c*n*L) / (c*n*U) := by field_simp
      _ ≤ C * (2:ℝ)^n * U / (c*n*U) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left big (by positivity)) (by positivity)
      _ = _ := by field_simp

#print axioms Research.Query.ops
end Research.Query
