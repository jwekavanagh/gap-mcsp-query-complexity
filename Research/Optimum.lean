import Research.Tight

namespace Research.Query
open B2

/-- Nonadaptive and worst-case restrictions are independent. A one-sided
variant adds exact YES acceptance to the same pointwise error constraint. -/
def achievable (n L U : ℕ) (na worst one : Bool) (e : ℝ) : Set ℝ :=
  {b | ∃ A : Law (Tree n), Correct A L U e ∧ (na → nonadaptive A) ∧
    (one → ∀ x, Yes L x → avg A (fun T => accept T x) = 1) ∧
    ∀ x, Yes L x ∨ No U x →
      if worst then ∀ T ∈ A.support, cost T x ≤ b else avg A (fun T => cost T x) ≤ b}

noncomputable def optimum (n L U : ℕ) (na worst one : Bool) (e : ℝ) :=
  sInf (achievable n L U na worst one e)

theorem four_costs {α β : ℝ} (ha : 0 < α) (hab : α < β) (hb : β < 1) :
    ∃ K C N : ℕ, 0 < K ∧ 0 < C ∧ ∀ n ≥ N, ∀ L U : ℕ,
      (2:ℝ)^(α*n) ≤ L → L < U → (U:ℝ) ≤ 2^(β*n) →
      ∀ na worst one : Bool,
        (2:ℝ)^n * L / (K * (U:ℝ)) ≤ optimum n L U na worst one (1/4) ∧
        optimum n L U na worst one (1/4) ≤ C * (2:ℝ)^n * L / U := by
  obtain ⟨K,C,N,hk,hc,bounds⟩ := tight (τ:=α/2) (by linarith) (by linarith) hab hb
  refine ⟨K,C,N,hk,hc,?_⟩
  intro n hn L U lo gap hi na worst one
  obtain ⟨lower,cap,vol,A,ad,_,ok,full,costs⟩ := bounds n hn L U lo gap hi
  have up : 0 < U := by omega
  have ub : (cap:ℝ) ∈ achievable n L U na worst one (1/4) := by
    refine ⟨A,ok,fun _ => ad,fun _ => full,?_⟩
    intro x _
    have u (T) (ht : T ∈ A.support) : cost T x ≤ cap := Nat.cast_le.mpr (costs T ht x)
    split
    · exact u
    · exact (mono A u).trans (const A _).le
  have lb : ∀ b ∈ achievable n L U na worst one (1/4),
      (2:ℝ)^n * L / (K * (U:ℝ)) ≤ b := by
    rintro b ⟨P,good,_,_,price⟩
    obtain ⟨x,hx,heavy⟩ := lower P good
    have bound : avg P (fun T => cost T x) ≤ b := by
      specialize price x (Or.inl hx)
      split at price
      · exact (mono P price).trans (const P b).le
      · exact price
    rw [div_le_iff₀ (by positivity),mul_comm b]
    exact heavy.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  refine ⟨le_csInf ⟨_,ub⟩ lb,(csInf_le ⟨_,lb⟩ ub).trans ?_⟩
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast vol

#print axioms Research.Query.four_costs
end Research.Query
