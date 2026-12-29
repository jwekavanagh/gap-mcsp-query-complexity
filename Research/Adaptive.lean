import Research.Dimensions
import Research.Coding

namespace Research.Query
open B2 Poly

/-- Fully uniform lower bound, with c simultaneously controlling the lower
exponent and the distance of the upper exponent from one. -/
theorem adaptive_lower (c : ℕ) (hc : 0 < c) :
    ∃ K N : ℕ, 0 < K ∧ ∀ n ≥ N, ∀ L U : ℕ, L < U → 2^n ≤ L^c →
      U^c ≤ (2^n)^(c-1) → ∀ A : Law (Tree n), Correct A L U (1/4) →
      ∃ x, Yes L x ∧ (2:ℝ)^n * L ≤ (K:ℝ) * U * avg A (fun T => cost T x) := by
  let K := 4 * 8 * 64 * 65536 * c * c
  refine ⟨K,startN c+8,by unfold K;positivity,?_⟩
  intro n hn L U gap lo hi A ok
  have nn : 8 ≤ n := by omega
  have hu : U ≤ 2^n := le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2)))
    (gap_slack hc hi)
  obtain ⟨m,hm,mc,low,top,large,base⟩ := resources hc (by omega : startN c ≤ n) lo
  obtain ⟨d,l,rows,right,room⟩ := row_dimensions hc (by omega : 1 ≤ U) hm mc low top.le hi
  obtain ⟨h,k,keys,budget,key⟩ := key_dimensions hc hm low top large base gap hu l (by omega)
  let q := (n/4)*(2^h*2^k)*2^l
  have light : 4*q ≤ n*(2^h*2^k)*2^l := by
    unfold q
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have count : programs n U < (2^l)^(2^d) := by
    rw [← pow_mul]
    exact lt_of_le_of_lt (log_count n U (by omega) (by omega) hu)
      (Nat.pow_lt_pow_right (by decide) (by omega))
  obtain ⟨x,yes,costly⟩ := adaptive_bound (t:=64*n) (by omega) rows keys
    (by omega : 0 < n) (by omega) light (Nat.le_succ _) count budget A (1/4) ok
  have penalty := total_penalty n U d l h k (by omega) (by omega) hu keys room
  have price : (q:ℝ) ≤ 4 * avg A (fun T => cost T x) := by
    have a := mul_le_mul_of_nonneg_left penalty (Nat.cast_nonneg (α:=ℝ) q)
    linarith
  have compare : 2^n*L ≤ (8*64*65536*c*c)*U*q := by
    calc
      _ = (2^d*2^l)*L := by rw [← pow_add,rows]
      _ ≤ (64*c*U*2^l)*(65536*c*n*(2^h*2^k)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ right) key
      _ ≤ (64*c*U*2^l)*(65536*c*(8*(n/4))*(2^h*2^k)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by unfold q;ring
  refine ⟨x,yes,?_⟩
  have p : (2:ℝ)^n*L ≤ (8*64*65536*(c:ℝ)*c)*U*q := by exact_mod_cast compare
  have b := mul_le_mul_of_nonneg_left price
    (by positivity : 0 ≤ (8*64*65536*(c:ℝ)*c)*U)
  refine p.trans (b.trans (le_of_eq ?_))
  unfold K
  push_cast
  ring

end Research.Query
#print axioms Research.Query.adaptive_lower
