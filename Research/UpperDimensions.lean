import Research.Dimensions
import Research.FiniteUpper

namespace Research.Query.Poly

theorem room_upper {c n t L : ℕ} (hc : 0 < c)
    (hn : startN (32*c) + 32*c ≤ n) (slack : (t+2)^c*2^n ≤ L^c) :
    ∃ m h : ℕ, n < m*(32*c) ∧ (t+2)*((8*2^m)^2)^2 ≤ 2^h ∧
      2^h*(n+1) ≤ L ∧ ∀ k ≤ n, sampleBudget n h k (2*(t+2))+2 ≤ L := by
  let m := n/(16*c)
  have cp : 0 < 16*c := by omega
  have left : m*(16*c) ≤ n := Nat.div_mul_le_self _ _
  have right : n < (m+1)*(16*c) := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self m)
  have mp : 1 < m := by
    by_contra! e
    have u := Nat.mul_le_mul_right (16*c) e
    rw [Nat.add_mul,one_mul] at right
    omega
  have top : n < m*(32*c) := by
    rw [show m*(32*c) = (m+m)*(16*c) by ring]
    exact right.trans_le (Nat.mul_le_mul_right _ (by omega))
  have exp : 2^n ≤ (2^m)^(32*c) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) top.le
  obtain ⟨_,_,_,_,_,big,_⟩ := resources (by omega : 0 < 32*c) (by omega) exp
  let B := (t+2)*(2^m)^4
  have funds : B*(65536*n^4) ≤ L := by
    refine (Nat.mul_le_mul_left B big).trans ?_
    apply le_of_not_gt
    intro bad
    have low : L^c < (B*2^m)^c := Nat.pow_lt_pow_left bad hc.ne'
    rw [show B*2^m = (t+2)*2^(m*5) by unfold B;rw [pow_mul];ring,
      mul_pow,← pow_mul] at low
    have rate : m*5*c ≤ n := by
      rw [Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ (by omega : 5*c ≤ 16*c)).trans left
    exact (not_lt_of_ge slack) (low.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide) rate)))
  have bp : 0 < B := by unfold B;positivity
  obtain ⟨h,low,high⟩ := binary_floor (by decide : 0 < 1) (show 1 ≤ 8192*B by omega)
  have limit : 2^h ≤ 8192*B := by omega
  have np : 1 ≤ n := by omega
  have n4 : n ≤ n^4 := Nat.le_self_pow (by decide) _
  have b4 : n^4 ≤ B*n^4 := Nat.le_mul_of_pos_left _ bp
  have nB := Nat.mul_le_mul_left B n4
  rw [show B*(65536*n^4) = 65536*(B*n^4) by ring] at funds
  refine ⟨m,h,top,?_,?_,?_⟩
  · rw [show (t+2)*((8*2^m)^2)^2 = 4096*B by unfold B;ring]
    omega
  · have a := Nat.mul_le_mul limit (show n+1 ≤ 2*n by omega)
    rw [show 8192*B*(2*n) = 16384*(B*n) by ring] at a
    omega
  intro k hk
  have tB : t+2 ≤ B := Nat.le_mul_of_pos_right _ (by positivity)
  have e : evalBudget n (2*(t+2)) ≤ 6*(B*n^4) := by
    have n3 : n^3 ≤ n^4 := Nat.pow_le_pow_right np (by decide)
    have u : mulBudget n + n ≤ 3*n^4 := by
      rw [show mulBudget n = 2*n^3 by unfold mulBudget;ring]
      omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 tB) u).trans_eq (by ring)
  have r : k*treeBudget h ≤ 24576*(B*n) := by
    have a : treeBudget h ≤ 3*(8192*B) := by unfold treeBudget;omega
    exact (Nat.mul_le_mul hk a).trans_eq (by ring)
  unfold sampleBudget
  omega

#print axioms Research.Query.Poly.room_upper
end Research.Query.Poly
