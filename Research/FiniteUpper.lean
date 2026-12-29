import Research.Retain
import Research.Coding
namespace Research.Query
open B2 Poly

def translate {k : ℕ} (a : Address k) : Address k ≃ Address k where
  toFun x i := a i ^^ x i
  invFun x i := a i ^^ x i
  left_inv x := by funext i;change (a i ^^ (a i ^^ x i)) = x i;cases a i <;> cases x i <;> rfl
  right_inv x := by funext i;change (a i ^^ (a i ^^ x i)) = x i;cases a i <;> cases x i <;> rfl

theorem translate_full {k : ℕ} (x y : Address k) : ∃ a, translate a x = y := by
  refine ⟨fun i => y i ^^ x i,?_⟩
  funext i
  change (y i ^^ x i ^^ x i) = y i
  cases x i <;> cases y i <;> rfl

theorem finite_upper {n h k t a s L U cap : ℕ}
    (hn : n ≠ 0) (width : h+k ≤ n) (ap : 0 < a)
    (space : (t+2)*((8*a)^2)^2 ≤ 2^h) (many : 2^n < a^s)
    (budget : s*2^k*(sampleBudget n h k (2*(t+2))+L+2) + (2^h*2^k)*(n+1) < U)
    (volume : 2*2^n ≤ cap*2^k) :
    Upper n L U cap (((2:ℝ)^t)⁻¹) := by
  obtain ⟨F,inst,fin,⟨c⟩⟩ := coding n hn
  let u := cutOf (show n = h+k+(n-(h+k)) by omega)
  let v := cutOf (show h+k = h+k from rfl)
  let H := generate (t:=2*(t+2)) c.coord.symm.toEmbedding (packed c u v)
  have tw : Twise (push (fair _) H) (2*(t+2)) := independent _ _ _
  have ret := retain (draw H) (cap:=cap) (by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,zero_mul] at volume
    have : 0 < 2*2^n := by positivity
    omega) (by
      rw [draw_mean,count_bits,← mul_div_assoc,div_le_iff₀ (by positivity)]
      exact_mod_cast volume)
  apply capped (draw H) _ (by positivity) ret
  intro x no
  rw [show ((2:ℝ)^t)⁻¹ = 2*(2*((2:ℝ)^(t+2))⁻¹) by rw [pow_add];ring]
  refine sound _ _ _ _ (sampleBudget n h k (2*(t+2))) (Fintype.card (Address k))
    (Fintype.card (Address h × Address k)) a s _ _ ret Fintype.card_pos many ?_ ?_ x no
  · simpa only [Fintype.card_prod,count_bits] using budget
  · exact dense_round H tw (membership c u v) ap (by rwa [count_bits]) translate translate_full

#print axioms Research.Query.finite_upper
end Research.Query
