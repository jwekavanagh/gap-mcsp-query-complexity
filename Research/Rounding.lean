import Research.Optimum

namespace Research.Query
open Real

theorem linear_room {δ : ℝ} (hd : 0 < δ) (a : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, ∀ n ≥ N, a*n ≤ (2:ℝ)^(δ*n) := by
  obtain ⟨d,h⟩ := exists_nat_gt (1/δ)
  have dp : 0 < d := by exact_mod_cast (lt_trans (by positivity) h : 0 < (d:ℝ))
  obtain ⟨k,hk⟩ := exists_nat_gt (a*d)
  refine ⟨(6+k)*d,?_⟩
  intro n hn
  let m := n/d
  have big : 6+k ≤ m := (Nat.le_div_iff_mul_le dp).mpr hn
  have mid : n < (m+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (Nat.lt_succ_self m)
  have ub : (n:ℝ) ≤ (m+1:ℝ)*d := by exact_mod_cast mid.le
  have lb : (m:ℝ)*d ≤ n := by exact_mod_cast Nat.div_mul_le_self n d
  have cap : (k:ℝ) ≤ m+1 := by exact_mod_cast (show k ≤ m+1 by omega)
  have r : (m:ℝ) ≤ δ*n := by
    have z := mul_le_mul_of_nonneg_left lb hd.le
    have y := mul_le_mul_of_nonneg_left ((div_lt_iff₀ hd).mp h).le (Nat.cast_nonneg (α:=ℝ) m)
    nlinarith
  calc
    _ ≤ a*((m+1:ℝ)*d) := mul_le_mul_of_nonneg_left ub ha.le
    _ = a*d*(m+1) := by ring
    _ ≤ (m+1:ℝ)^2 := by rw [sq];exact mul_le_mul_of_nonneg_right (hk.le.trans cap) (by positivity)
    _ ≤ (2:ℝ)^m := by exact_mod_cast dyadic_square (show 6 ≤ m by omega)
    _ ≤ _ := by rw [← Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le (by norm_num) r

theorem rounded {γ c : ℝ} (hg : 0 < γ) (hb : γ < 1) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n ≥ N, let H := (2:ℝ)^(γ*n)
      let L := ⌊H/(c*n)⌋₊
      ∀ U : ℕ, (U = ⌈H⌉₊ ∨ U = ⌊H⌋₊+1) →
        (2:ℝ)^(γ/2*n) ≤ L ∧ L < U ∧ (U:ℝ) ≤ 2^((1+γ)/2*n) ∧
        (U:ℝ) ≤ 4*c*n*L ∧ c*n*L ≤ U := by
  obtain ⟨N,low⟩ := linear_room (δ:=γ/2) (by linarith) (2*c) (by positivity)
  obtain ⟨M,high⟩ := linear_room (δ:=(1-γ)/2) (by linarith) 2 (by norm_num)
  obtain ⟨q,hq⟩ := exists_nat_gt (1/c)
  refine ⟨N+M+q+1,?_⟩
  intro n hn H L U hu
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have cp : 1 < c*n := by
    have a : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by omega)
    nlinarith [(div_lt_iff₀ hc).mp hq]
  have pos : 0 < c*n := by linarith
  let A := (2:ℝ)^(γ/2*n)
  have ap : 1 ≤ A := one_le_rpow (by norm_num) (by positivity)
  have hp : 1 ≤ H := one_le_rpow (by norm_num) (by positivity)
  have range : H ≤ U ∧ (U:ℝ) ≤ H+1 := by
    rcases hu with rfl | rfl
    · exact ⟨Nat.le_ceil H,(Nat.ceil_lt_add_one (by linarith)).le⟩
    · rw [Nat.cast_add,Nat.cast_one]
      exact ⟨(Nat.lt_floor_add_one H).le,add_le_add_left (Nat.floor_le (by linarith)) _⟩
  have plenty : 2*A ≤ H/(c*n) := by
    rw [le_div_iff₀ pos,show H = A*A by
      unfold H A;rw [← Real.rpow_add (by norm_num)];ring_nf]
    have b : 2*c*n ≤ A := low n (by omega)
    nlinarith [mul_le_mul_of_nonneg_right b (by linarith : 0 ≤ A)]
  have fl : H/(c*n) < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have le : (L:ℝ) ≤ H/(c*n) := Nat.floor_le (by positivity)
  have la : A ≤ L := by linarith
  have up : c*n*L ≤ H := by rw [mul_comm];exact (le_div_iff₀ pos).mp le
  have lpos : 0 < (L:ℝ) := by linarith
  refine ⟨la,?_,?_,?_,up.trans range.1⟩
  · have : (L:ℝ) < U := by nlinarith [range.1,mul_lt_mul_of_pos_right cp lpos]
    exact_mod_cast this
  · have z := high n (by omega)
    rw [show (1+γ)/2*n = (1-γ)/2*n + γ*n by ring,Real.rpow_add (by norm_num)]
    apply range.2.trans
    change H+1 ≤ _ * H
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ (2:ℝ)^((1-γ)/2*n) by linarith)
      (by linarith : 0 ≤ H)]
  · have l : H/(c*n) ≤ 2*(L:ℝ) := by linarith
    have y := (div_le_iff₀ pos).mp l
    nlinarith [range.2]

#print axioms Research.Query.rounded
end Research.Query
