import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Research.Query
open Real

theorem exponent_choice {τ α β : ℝ} (ha : τ < α) (hb : β < 1) :
    ∃ c : ℕ, 0 < c ∧ 2 ≤ (α-τ)*c ∧ 1 ≤ (1-β)*c := by
  let d := min (α-τ) (1-β)
  have dp : 0 < d := lt_min (by linarith) (by linarith)
  obtain ⟨c,hc⟩ := exists_nat_gt (2/d)
  have cp : 0 < (c:ℝ) := lt_trans (by positivity) hc
  have v := (div_lt_iff₀ dp).mp hc
  refine ⟨c,by exact_mod_cast cp,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (show d ≤ α-τ from min_le_left _ _) cp.le]
  · nlinarith [mul_le_mul_of_nonneg_left (show d ≤ 1-β from min_le_right _ _) cp.le]

theorem upper_range {n U c : ℕ} {β : ℝ} (hc : 0 < c)
    (room : 1 ≤ (1-β)*c) (hi : (U:ℝ) ≤ 2^(β*n)) :
    U^c ≤ (2^n)^(c-1) := by
  have a : ((U:ℝ)^c) ≤ ((2:ℝ)^n)^(c-1) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hi c).trans
    rw [← Real.rpow_mul_natCast (by norm_num),← pow_mul,← Real.rpow_natCast,
      Nat.cast_mul,Nat.cast_sub hc,Nat.cast_one]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) n)]
  exact_mod_cast a

theorem lower_range {n L c : ℕ} {τ α : ℝ} (ht : 0 < τ) (room : 2 ≤ (α-τ)*c)
    (hn : 2*c ≤ n) (lo : (2:ℝ)^(α*n) ≤ L) :
    let t := ⌈(2:ℝ)^(τ*n)⌉₊
    (t+2)^c * 2^n ≤ L^c ∧ 2^n ≤ L^c ∧
      ((2:ℝ)^t)⁻¹ ≤ 2^(-((2:ℝ)^(τ*n))) := by
  let H := (2:ℝ)^(τ*n)
  let t := ⌈H⌉₊
  have hp : 1 ≤ H := one_le_rpow (by norm_num) (by positivity)
  have top : (t:ℝ)+2 ≤ 2^(τ*n+(2:ℝ)) := by
    rw [Real.rpow_add (by norm_num),show (2:ℝ)^(2:ℝ) = 4 by norm_num]
    have u : (t:ℝ) < H+1 := Nat.ceil_lt_add_one (by linarith)
    unfold H at *
    linarith
  have bound : ((t:ℝ)+2)^c * (2:ℝ)^n ≤ (L:ℝ)^c := by
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) top c)
      (by positivity : (0:ℝ) ≤ 2^n)).trans ?_
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) lo c)
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_mul_natCast (by norm_num),
      ← Real.rpow_natCast,← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have big : (2:ℝ)*c ≤ n := by exact_mod_cast hn
    nlinarith [mul_le_mul_of_nonneg_left room (Nat.cast_nonneg (α:=ℝ) n)]
  have e : (t+2)^c * 2^n ≤ L^c := by exact_mod_cast bound
  refine ⟨e,(Nat.le_mul_of_pos_left _ (by positivity)).trans e,?_⟩
  rw [Real.rpow_neg (by norm_num)]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil H)

#print axioms Research.Query.lower_range
#print axioms Research.Query.upper_range
#print axioms Research.Query.exponent_choice
end Research.Query
