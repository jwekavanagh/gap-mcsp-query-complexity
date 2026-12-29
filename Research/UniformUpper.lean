import Research.UpperDimensions

namespace Research.Query
open B2 Poly

theorem full_upper {n L U : ℕ} (gap : L < U) (ε : ℝ) (ep : 0 ≤ ε) :
    Upper n L U (2^n) ε := by
  obtain ⟨A,na,no,ok,cost,_⟩ := exact_read (n:=n) L U gap 1 (by norm_num) le_rfl
  have yes (x : Table n) (h : Yes L x) : avg A (fun t => accept t x) = 1 := by
    have b := ok.1 x h
    have a : avg A (fun t => accept t x) ≤ 1 := by
      refine le_trans (mono A ?_) (const A 1).le
      intro t _
      unfold accept
      split <;> norm_num
    linarith
  exact ⟨A,na,⟨fun x h => by rw [yes x h];linarith,fun x h => (no x h).trans ep⟩,
    yes,cost⟩

theorem uniform_upper {n c t L U : ℕ} (hc : 0 < c)
    (hn : startN (32*c) + 32*c ≤ n) (gap : L < U) (hu : U ≤ 2^n)
    (slack : (t+2)^c*2^n ≤ L^c) :
    ∃ cap, cap*U ≤ (512*c)*2^n*L ∧ Upper n L U cap (((2:ℝ)^t)⁻¹) := by
  obtain ⟨m,h,top,space,exceptions,lookup⟩ := room_upper hc hn slack
  let s := 32*c
  have sp : 0 < s := by unfold s;omega
  have lp : 0 < L := lt_of_lt_of_le (by positivity) exceptions
  by_cases narrow : U < 4*s*L
  · refine ⟨2^n,?_,full_upper gap _ (by positivity)⟩
    refine (Nat.mul_le_mul_left _ narrow.le).trans ?_
    rw [show 2^n*(4*s*L) = 128*c*2^n*L by unfold s;ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨k,low,high⟩ := binary_floor (by positivity : 0 < 4*s*L) (le_of_not_gt narrow)
  have width : h+k ≤ n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_add]
    have a : 2^h ≤ L := (Nat.le_mul_of_pos_right _ (by omega)).trans exceptions
    exact (Nat.mul_le_mul_right _ (a.trans (Nat.le_mul_of_pos_left _ (by positivity)))).trans
      (low.trans hu)
  let cap := 2*2^(n-k)
  have vol : cap*2^k = 2*2^n := by
    unfold cap
    rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel (by omega)]
  refine ⟨cap,?_,finite_upper (s:=s) (by omega) width (by positivity) space ?_ ?_ vol.ge⟩
  · calc
      _ ≤ cap*(2*(4*s*L)*2^k) := Nat.mul_le_mul_left _ high.le
      _ = 8*s*(cap*2^k)*L := by ring
      _ = _ := by rw [vol];unfold s;ring
  · rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) top
  · let M := sampleBudget n h k (2*(t+2))
    have mm : M+L+2 ≤ 2*L := by have := lookup k (by omega); unfold M;omega
    have extra : 2^h*2^k*(n+1) ≤ s*L*2^k := by
      rw [mul_right_comm]
      exact Nat.mul_le_mul_right _ (exceptions.trans (Nat.le_mul_of_pos_left _ sp))
    have p : 0 < s*L*2^k := by positivity
    calc
      _ ≤ s*2^k*(2*L) + s*L*2^k := Nat.add_le_add (Nat.mul_le_mul_left _ mm) extra
      _ = 3*(s*L*2^k) := by ring
      _ < 4*(s*L*2^k) := by omega
      _ = 4*s*L*2^k := by ring
      _ ≤ U := low

#print axioms Research.Query.uniform_upper
end Research.Query
