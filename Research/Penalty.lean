import Research.Physical
import Research.OneSided
import Mathlib.Tactic.GCongr

namespace Research.Query.Poly

private theorem choose_le (n k : ℕ) : n.choose k ≤ 2^n := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simpa using (Nat.one_le_two_pow (n:=n+1))
    | succ k =>
      rw [Nat.choose_succ_succ,pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

private theorem factorial_bound (s : ℕ) : s^s ≤ 4^s * Nat.factorial s := by
  have h := Nat.factorial_mul_pow_sub_le_factorial (show s ≤ s+s by omega)
  rw [Nat.add_sub_cancel,← Nat.add_choose_mul_factorial_mul_factorial] at h
  have small : (s+s).choose s ≤ 4^s := by
    simpa only [show 4 = (2:ℕ)*2 by rfl,mul_pow,pow_add] using choose_le (s+s) s
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos s)
  rw [Nat.mul_comm (s^s)]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))

theorem bucket_numerical (v t Q : ℕ) (light : 32*v ≤ t*Q) :
    4^t * (v.choose t * 2^t) ≤ Q^t := by
  have b := Nat.descFactorial_le_pow v t
  rw [Nat.descFactorial_eq_factorial_mul_choose] at b
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 4) (n:=t))
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos t)
  calc
    _ = 32^t * (t.factorial * v.choose t) := by
      rw [show (32:ℕ)=4*2*4 by decide,mul_pow,mul_pow]
      ring
    _ ≤ 32^t * v^t := Nat.mul_le_mul_left _ b
    _ = (32*v)^t := (mul_pow _ _ _).symm
    _ ≤ (t*Q)^t := Nat.pow_le_pow_left light _
    _ = Q^t*t^t := by rw [mul_pow,Nat.mul_comm]
    _ ≤ _ := by rw [Nat.mul_assoc (Q^t)]; exact Nat.mul_le_mul_left _ (factorial_bound t)

theorem total_penalty (n U d l h k : ℕ)
    (hn : 4 ≤ n) (hu : 1 ≤ U) (small : U ≤ 2^n)
    (keys : h+k ≤ n) (room : 4+8*n*U ≤ l*2^d) :
    ((programs n U:ℝ)/(((2:ℝ)^l)^(2^d))
        + ((2:ℝ)^h*2^k) * (1/4:ℝ)^n +
        ((2:ℝ)^h*2^k)*((((n+n)*2^l).choose (64*n) : ℝ)*2^(64*n)*(((2:ℝ)^l)⁻¹)^(64*n))) ≤ 1/4 := by
  have c : (16:ℕ)*programs n U ≤ (2^l)^(2^d) := by
    rw [← pow_mul]
    refine le_trans (Nat.mul_le_mul_left _ (log_count n U (by omega) hu small)) ?_
    rw [show (16:ℕ) = 2^4 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) room
  have r : ((programs n U:ℝ)/(((2:ℝ)^l)^(2^d))) ≤ 1/16 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have eq : (16:ℝ)*programs n U ≤ ((2:ℝ)^l)^(2^d) := by exact_mod_cast c
    linarith
  have overflow_bound : (2:ℝ)^h * 2^k * (1/4:ℝ)^n ≤ 1/16 := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    have m : (16:ℕ)*(2^h*2^k) ≤ 4^n := by
      rw [show (16:ℕ) = 2^4 by rfl,show (4:ℕ) = 2^2 by rfl,← pow_add,← pow_add,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have e : (16:ℝ)*(2^h*2^k) ≤ 4^n := by exact_mod_cast m
    linarith
  have term : ∀ v t : ℕ, 32*v ≤ t*2^l →
      (v.choose t : ℝ)*2^t*(((2:ℝ)^l)⁻¹)^t ≤ (1/4:ℝ)^t := by
    intro v t h
    rw [inv_pow,← div_eq_mul_inv,div_pow,one_pow]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul,mul_comm]
    exact_mod_cast bucket_numerical _ _ _ h
  have z := term ((n+n)*2^l) (64*n) (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by omega))
  have pow : (1/4:ℝ)^(64*n) ≤ (1/4:ℝ)^n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have last := le_trans (mul_le_mul_of_nonneg_left (le_trans z pow)
    (by positivity : 0 ≤ (2:ℝ)^h*2^k)) overflow_bound
  linarith

end Research.Query.Poly
#print axioms Research.Query.Poly.bucket_numerical
#print axioms Research.Query.Poly.total_penalty
