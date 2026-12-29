import Research.Penalty

namespace Research.Query.Poly

/-- Round a scaled integer down to the nearest power of two. -/
theorem binary_floor {s x : ℕ} (pos : 0 < s) (start : s ≤ x) :
    ∃ k : ℕ, s*2^k ≤ x ∧ x < 2*s*2^k := by
  have h : ∃ k : ℕ, x < s * 2^k :=
    ⟨x,lt_of_lt_of_le Nat.lt_two_pow_self (Nat.le_mul_of_pos_left _ pos)⟩
  have first := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e,pow_zero,mul_one] at first; omega
  | succ k =>
    rw [e,pow_succ] at first
    refine ⟨k,le_of_not_gt (Nat.find_min h (m:=k) (by omega)),?_⟩
    rwa [show 2*s*2^k=s*(2^k*2) by ring]

def startN (c : ℕ) := (65536*(4*c)^4+6)*(4*c)

theorem resources {n L c : ℕ} (hc : 0 < c) (hn : startN c ≤ n)
    (lo : 2^n ≤ L^c) :
    ∃ m, 6 ≤ m ∧ 64*c ≤ m ∧ m*(4*c) ≤ n ∧ n < (m+1)*(4*c) ∧
      65536*n^4 ≤ L ∧ 16*(2^m)^2 ≤ L := by
  let m := n/(4*c)
  have pos : 0 < 4*c := by omega
  have u : 65536*(4*c)^4+6 ≤ m := (Nat.le_div_iff_mul_le pos).mpr hn
  have ge : 4*c ≤ (4*c)^4 := le_trans (le_of_eq (pow_one _).symm)
    (Nat.pow_le_pow_right pos (by decide : 1 ≤ 4))
  have b := Nat.div_mul_le_self n (4*c)
  have w : n ≤ (m+1)*(4*c) := ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m)).le
  have big : 2^(4*m) ≤ L := by
    have a : (2^(4*m))^c ≤ L^c := by
      rw [← pow_mul]
      refine le_trans (Nat.pow_le_pow_right (by decide) ?_) lo
      rw [show 4*m*c = m*(4*c) by ring]
      exact b
    by_contra! e
    exact (not_lt_of_ge a) (Nat.pow_lt_pow_left e hc.ne')
  refine ⟨m,by omega,by omega,b,(Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self m),?_,?_⟩
  · have small : 65536*(4*c)^4 ≤ 2^m :=
      le_trans (show 65536*(4*c)^4 ≤ m by omega) Nat.lt_two_pow_self.le
    have sq := dyadic_square (show 6 ≤ m by omega)
    calc
      _ ≤ 65536*((m+1)*(4*c))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
      _ = (65536*(4*c)^4)*((m+1)^2)^2 := by ring
      _ ≤ 2^m*(2^m)^2 := Nat.mul_le_mul small (Nat.pow_le_pow_left sq _)
      _ ≤ 2^(4*m) := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := big
  · apply le_trans _ big
    rw [show (16:ℕ)=2^4 by rfl,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem row_dimensions {n U c m : ℕ} (hc : 0 < c) (hu : 1 ≤ U)
    (_hm : 6 ≤ m) (mc : 64*c ≤ m) (low : m*(4*c) ≤ n) (top : n ≤ (m+1)*(4*c))
    (hi : U^c ≤ (2^n)^(c-1)) :
    ∃ d l : ℕ, n = d+l ∧ 2^d ≤ 64*c*U ∧ 4+8*n*U ≤ l*2^d := by
  obtain ⟨a,al,ah⟩ := binary_floor (s:=1) (x:=32*c*U) (by decide)
    (by have := Nat.mul_le_mul_left (32*c) hu;omega)
  let d := a+1
  have left : 32*c*U ≤ 2^d := by unfold d; rw [pow_succ];omega
  have right : 2^d ≤ 64*c*U := by
    unfold d
    rw [pow_succ,show 64*c*U=2*(32*c*U) by ring]
    omega
  have extra : 2^(d+3*m) ≤ 2^n := by
    calc
      _ = 2^d * 2^(3*m) := by rw [pow_add]
      _ ≤ 2^m * U * 2^(3*m) := Nat.mul_le_mul_right _
        (right.trans (Nat.mul_le_mul_right _ (mc.trans Nat.lt_two_pow_self.le)))
      _ = 2^(4*m) * U := by rw [show 4*m=m+3*m by omega,pow_add];ring
      _ ≤ 2^(n/c) * U := by
        apply Nat.mul_le_mul_right
        exact Nat.pow_le_pow_right (by decide)
          ((Nat.le_div_iff_mul_le hc).mpr (by rw [show 4*m*c = m*(4*c) by ring];exact low))
      _ ≤ _ := gap_slack hc hi
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp extra
  let l := n-d
  have lg : 3*m ≤ l := by unfold l;omega
  have ratio : n ≤ 2*c*l := by
    have a := Nat.mul_le_mul_left (2*c) lg
    nlinarith
  refine ⟨d,l,by unfold l;omega,right,?_⟩
  have e := Nat.mul_le_mul_right U ratio
  have g := Nat.mul_le_mul_left l left
  have np : 1 ≤ n := by omega
  have pos := Nat.mul_le_mul np hu
  nlinarith

theorem key_dimensions {c m n L U : ℕ} (hc : 0 < c) (hm : 6 ≤ m)
    (low : m*(4*c) ≤ n) (top : n < (m+1)*(4*c)) (large : 65536*n^4 ≤ L) (base : 16*(2^m)^2 ≤ L)
    (gap : L < U) (hu : U ≤ 2^n) (l : ℕ) (le : l ≤ n) :
    ∃ h k, h+k ≤ n ∧ yesBudget n l h k (64*n) ≤ L ∧
      L ≤ 65536*c*n*(2^h*2^k) := by
  have a : 4*c ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < m)) low
  have b : 0 < n := by omega
  have sq : n^2 ≤ n^4 := Nat.pow_le_pow_right b (by decide)
  have lin : n ≤ n^2 := le_trans (le_of_eq (pow_one _).symm) (Nat.pow_le_pow_right b (by decide))
  obtain ⟨k,kl,kr⟩ := binary_floor (show 0 < 4*c by omega) a
  obtain ⟨h,hl,hr⟩ := binary_floor (s:=4096*n^2) (x:=L)
    (by have : 0 < n^2 := Nat.pow_pos b;omega) (by omega)
  have one : 2^k ≤ n := le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 4*c)) kl
  have km : 2^k ≤ m := by
    have e : 4*c*2^k < 4*c*(m+1) := lt_of_le_of_lt kl (by rw [Nat.mul_comm];exact top)
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left e)
  have keys : h+k ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add,Nat.mul_comm]
    exact le_trans (Nat.mul_le_mul_right _ (show 2^k ≤ 4096*n^2 by omega)) (hl.trans (gap.le.trans hu))
  refine ⟨h,k,keys,?_,?_⟩
  · have step : evalBudget n (64*n) = 128*n^4 + 64*n^2 := by
      unfold evalBudget mulBudget
      ring
    have lowCost : 2^(2^k) * treeBudget k ≤ 3*(2^m)^2 := by
      calc
        _ ≤ 2^m * (3*2^m) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) km)
          (Nat.mul_le_mul_left _ (by have : m ≤ 2^m := Nat.lt_two_pow_self.le;omega))
        _ = _ := by ring
    have highCost : 64*n*n*treeBudget h ≤ 192*n^2*2^h := by
      calc
        _ ≤ 64*n*n*(3*2^h) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 (Nat.sub_le _ _))
        _ = _ := by ring
    unfold yesBudget lookupBudget
    rw [step]
    rw [Nat.mul_assoc 4096] at hl
    rw [Nat.mul_assoc 192] at highCost
    omega
  · apply Nat.le_of_mul_le_mul_right _ b
    calc
      _ ≤ (2*(4096*n^2)*2^h)*(2*(4*c)*2^k) := Nat.mul_le_mul hr.le kr.le
      _ = _ := by ring

end Research.Query.Poly
#print axioms Research.Query.Poly.resources
#print axioms Research.Query.Poly.row_dimensions
#print axioms Research.Query.Poly.key_dimensions
