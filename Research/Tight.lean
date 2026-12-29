import Research.Exponents
import Research.Adaptive
import Research.UniformUpper

namespace Research.Query
open B2 Poly

theorem relax {n L U : ℕ} {A : Law (Tree n)} {e d : ℝ} (ok : Correct A L U e)
    (le : e ≤ d) : Correct A L U d :=
  ⟨fun x hx => (sub_le_sub_left le 1).trans (ok.1 x hx),fun x hx => (ok.2 x hx).trans le⟩

/-- The two extremal cost conventions. The lower witness may depend on
the algorithm. The upper law is chosen before the truth table. -/
theorem tight {τ α β : ℝ} (ht : 0 < τ) (ha : τ < α) (_hab : α < β) (hb : β < 1) :
    ∃ K C N : ℕ, 0 < K ∧ 0 < C ∧ ∀ n ≥ N, ∀ L U : ℕ,
      (2:ℝ)^(α*n) ≤ L → L < U → (U:ℝ) ≤ 2^(β*n) →
      (∀ A : Law (Tree n), Correct A L U (1/4) →
        ∃ x, Yes L x ∧ (2:ℝ)^n * L ≤ (K:ℝ) * U * avg A (fun T => cost T x)) ∧
      ∃ cap : ℕ, cap*U ≤ C*2^n*L ∧ ∃ A : Law (Tree n), nonadaptive A ∧
        Correct A L U ((2:ℝ)^(-((2:ℝ)^(τ*n)))) ∧ Correct A L U (1/4) ∧
        (∀ x, Yes L x → avg A (fun T => accept T x) = 1) ∧
        ∀ T ∈ A.support, ∀ x, (run x T).2 ≤ cap := by
  obtain ⟨c,hc,room,space⟩ := exponent_choice ha hb
  obtain ⟨K,N,hk,low⟩ := adaptive_lower c hc
  obtain ⟨m,hm⟩ := exists_nat_gt (1/τ)
  refine ⟨K,512*c,N + startN (32*c) + 32*c + m,hk,by positivity,?_⟩
  intro n hn L U lo gap hi
  have range := upper_range hc space hi
  obtain ⟨slack,base,err⟩ := lower_range ht room (by omega) lo
  have u : U ≤ 2^n := (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))).trans
    (gap_slack hc range)
  obtain ⟨cap,vol,A,na,ok,yes,worst⟩ := uniform_upper hc (by omega) gap u slack
  refine ⟨low n (by omega) L U gap base range,cap,vol,A,na,relax ok err,
    relax ok (err.trans ?_),yes,worst⟩
  have rate : (1:ℝ) ≤ τ*n := by
    have q : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    nlinarith [(div_lt_iff₀ ht).mp hm]
  have e := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) rate
  rw [Real.rpow_one] at e
  refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg e)) ?_
  rw [Real.rpow_neg (by norm_num)]
  norm_num

#print axioms Research.Query.tight
end Research.Query
