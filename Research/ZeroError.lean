import Research.Tight

namespace Research.Query
open B2

/-- Zero error in the same real exponent range. The loss is simultaneously
small for expected cost on every YES input and for a positive-mass path. -/
theorem zero_error {β : ℝ} (hb : β < 1) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L U : ℕ, L < U → (U:ℝ) ≤ 2^(β*n) →
    ∃ loss : ℕ, k*loss ≤ 2^n ∧
      (∀ A : Law (Tree n), Correct A L U 0 → ∀ x, Yes L x →
        ((2^n-loss : ℕ) : ℝ) ≤ avg A (fun t => cost t x) ∧
        ∃ t ∈ A.support, 0 < A.weight t ∧ 2^n-loss ≤ (run x t).2) ∧
      Upper n L U (2^n) 0 := by
  obtain ⟨c,hc,_,room⟩ := exponent_choice (by norm_num : (0:ℝ) < 1) hb
  obtain ⟨N,bound⟩ := complementary c k hc 1 (by norm_num) le_rfl
  refine ⟨N,?_⟩
  intro n hn L U gap hi
  obtain ⟨loss,small,low,_⟩ := bound n hn L U gap (upper_range hc room hi)
  refine ⟨loss,small,?_,full_upper gap 0 le_rfl⟩
  intro A ok x yes
  simpa only [one_mul] using low A ok.2 (by simpa using ok) x yes

#print axioms Research.Query.zero_error
end Research.Query
