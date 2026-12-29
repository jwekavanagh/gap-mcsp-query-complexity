import Research.Access
import Research.Count
import Research.Uniform

namespace Research.Query
open B2 Finset
noncomputable section
variable {n : ℕ}

/-- A certificate for the actual output. Repeated addresses are counted only once. -/
theorem pathCertificate (x : Table n) (t : Tree n) :
    ∃ s : Finset (Address n), s.card ≤ (run x t).2 ∧
      ∀ y : Table n, (∀ i ∈ s, y i = x i) → (run y t).1 = (run x t).1 := by
  classical
  induction t with
  | leaf b => exact ⟨∅,by simp,fun _ _ => rfl⟩
  | read i l r hl hr =>
    cases h : x i with
    | false =>
      obtain ⟨s,hs,all⟩ := hl
      refine ⟨insert i s,?_,?_⟩
      · simp only [run,h,Bool.false_eq_true,↓reduceIte]
        exact le_trans (card_insert_le i s) (Nat.succ_le_succ hs)
      · intro y e
        have ey := e i (mem_insert_self _ _)
        simpa [run,ey,h] using all y (fun j hj => e j (mem_insert_of_mem hj))
    | true =>
      obtain ⟨s,hs,all⟩ := hr
      refine ⟨insert i s,?_,?_⟩
      · simp only [run,h,↓reduceIte]
        exact le_trans (card_insert_le i s) (Nat.succ_le_succ hs)
      · intro y e
        have ey := e i (mem_insert_self _ _)
        simpa [run,ey,h] using all y (fun j hj => e j (mem_insert_of_mem hj))

theorem completions (s : Finset (Address n)) (x : Table n) (T : Finset (Table n))
    (all : ∀ y : Table n, (∀ i ∈ s, y i = x i) → y ∈ T) :
    2^(2^n) ≤ T.card * 2^s.card := by
  classical
  let patch (y : Table n) : Table n := fun i => if i ∈ s then x i else y i
  have hit : ∀ y, patch y ∈ T := fun y => all _ fun i hi => by simp [patch,hi]
  let enc (y : Table n) : ↥T × (↥s → Bool) := (⟨patch y,hit y⟩,fun i => y i.val)
  have inj : Function.Injective enc := by
    intro y z eq
    funext i
    by_cases hi : i ∈ s
    · exact congrFun (congrArg Prod.snd eq) ⟨i,hi⟩
    · have h : patch y = patch z := congrArg (fun p => p.1.val) eq
      simpa [patch,hi] using congrFun h i
  simpa [Table] using Fintype.card_le_of_injective enc inj

theorem log_count (n U : ℕ) (hn : 2 ≤ n) (hu : 1 ≤ U) (bound : U ≤ 2^n) :
    (n+U+2)*(16*(n+U+2)^2)^U ≤ 2^(8*n*U) := by
  have wires : n+U+2 ≤ 2^(n+2) := by
    have h : n < 2^n := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  calc
    _ ≤ 2^(n+2) * (2^4 * (2^(n+2))^2)^U :=
      Nat.mul_le_mul wires (Nat.pow_le_pow_left
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left wires 2)) _)
    _ = 2^((n+2)+(4+(n+2)*2)*U) := by
      rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have a := Nat.mul_le_mul_right U (show 4+(n+2)*2 ≤ 6*n by omega)
      have b := Nat.mul_le_mul_left (2*n) hu
      rw [Nat.mul_one] at b
      rw [Nat.mul_assoc] at a b ⊢
      omega

theorem accepting_cost (U : ℕ) (hn : 2 ≤ n) (hu : 1 ≤ U) (bound : U ≤ 2^n)
    (x : Table n) (t : Tree n) (yes : (run x t).1 = true)
    (perfectNo : ∀ y, No U y → (run y t).1 ≠ true) :
    2^n - 8*n*U ≤ (run x t).2 := by
  obtain ⟨s,hs,all⟩ := pathCertificate x t
  obtain ⟨T,ht,inside⟩ := B2.enumerate n U
  have c := completions s x T (by
    intro y ey
    have bad : ¬ No U y := fun hy => perfectNo y hy ((all y ey).trans yes)
    unfold No at bad
    push Not at bad
    obtain ⟨d,eq,lt⟩ := bad
    exact inside y ⟨d,eq,lt.le⟩)
  have p := le_trans c (Nat.mul_le_mul_right (2^s.card)
    (le_trans ht (log_count n U hn hu bound)))
  rw [← pow_add] at p
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
  omega

def Rejects (A : Law (Tree n)) (U : ℕ) :=
  ∀ y, No U y → avg A (fun t => accept t y) ≤ 0

theorem each_rejects (A : Law (Tree n)) (U : ℕ) (h : Rejects A U)
    (t : Tree n) (ht : t ∈ A.support) (pos : 0 < A.weight t) :
    ∀ y, No U y → (run y t).1 ≠ true := by
  intro y no eq
  have hp : ∀ v ∈ A.support, 0 ≤ A.weight v * accept v y := by
    intro v _
    refine mul_nonneg (A.pos _) ?_
    unfold accept
    split <;> norm_num
  have e := le_trans (single_le_sum hp ht) (h y no)
  simp [accept,eq] at e
  exact (not_lt_of_ge e) pos

theorem perfect_no_expected (A : Law (Tree n)) (U : ℕ)
    (hn : 2 ≤ n) (hu : 1 ≤ U) (bound : U ≤ 2^n)
    (h : Rejects A U) (x : Table n) (p : ℝ)
    (ok : p ≤ avg A (fun t => accept t x)) :
    p * ((2^n - 8*n*U : ℕ) : ℝ) ≤ avg A (fun t => cost t x) := by
  refine le_trans (mul_le_mul_of_nonneg_right ok (Nat.cast_nonneg _)) ?_
  unfold avg
  rw [sum_mul]
  refine sum_le_sum fun t ht => ?_
  rcases (A.pos t).eq_or_lt with z | pos
  · simp [← z]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ pos.le
  simp only [accept,cost]
  split
  next eq =>
    rw [one_mul]
    exact Nat.cast_le.mpr (accepting_cost U hn hu bound x t eq (each_rejects A U h t ht pos))
  next => simp

theorem zero_expected (A : Law (Tree n)) (L U : ℕ)
    (hn : 2 ≤ n) (hu : 1 ≤ U) (bound : U ≤ 2^n)
    (h : Correct A L U 0) (x : Table n) (yes : Yes L x) :
    ((2^n - 8*n*U : ℕ) : ℝ) ≤ avg A (fun t => cost t x) := by
  simpa using perfect_no_expected A U hn hu bound h.2 x (1-0) (h.1 x yes)

def nonadaptive (A : Law (Tree n)) :=
  ∀ t ∈ A.support, ∃ s f, t = fixed s f

def flipLaw (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) : Law Bool where
  support := univ
  weight b := if b then p else 1-p
  pos b := by cases b <;> simp [lo,hi]
  total := by simp

theorem avg_flip (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) (f : Bool → ℝ) :
    avg (flipLaw p lo hi) f = p * f true + (1-p) * f false := by
  simp [avg,flipLaw]

theorem exact_read (L U : ℕ) (gap : L < U) (p : ℝ) (lo : 0 ≤ p) (hi : p ≤ 1) :
    ∃ A : Law (Tree n), nonadaptive A ∧ Rejects A U ∧ Correct A L U (1-p) ∧
      (∀ t ∈ A.support, ∀ x, (run x t).2 ≤ 2^n) ∧
      (∀ x, avg A (fun t => cost t x) = p * (2:ℝ)^n) := by
  classical
  let s := (univ : Finset (Address n)).toList
  have full : ∀ i, i ∈ s := by simp [s]
  have len : s.length = 2^n := by simp [s,Address]
  let pick (b : Bool) : Tree n := if b then sampler L s else .leaf false
  let A := push (flipLaw p lo hi) pick
  have acc : ∀ x, avg A (fun t => accept t x) = p * accept (sampler L s) x := by
    intro x
    unfold A
    rw [avg_push,avg_flip]
    simp [pick,accept,run]
  have reject : Rejects A U := by
    intro x no
    rw [acc]
    have neg : (run x (sampler L s)).1 ≠ true := by
      intro h
      obtain ⟨c,hc,e⟩ := (sampler_spec L s x).2.mp h
      have eq : c.eval = x := by
        funext i
        exact List.map_eq_map_iff.mp e i (full i)
      exact (not_lt_of_ge (no c eq)) (lt_of_le_of_lt hc gap)
    simp [accept,neg]
  have mem : ∀ t ∈ A.support, ∃ b, pick b = t := by
    intro t ht
    obtain ⟨b,_,h⟩ := mem_image.mp ht
    exact ⟨b,h⟩
  refine ⟨A,?_,reject,⟨?_,?_⟩,?_,?_⟩
  · intro t ht
    obtain ⟨b,rfl⟩ := mem t ht
    cases b
    · exact ⟨[],fun _ => false,rfl⟩
    · exact ⟨s,test L s,rfl⟩
  · intro x hx
    rw [acc,perfect L s x hx]
    linarith
  · intro x hx
    exact le_trans (reject x hx) (sub_nonneg.mpr hi)
  · intro t ht x
    obtain ⟨b,rfl⟩ := mem t ht
    cases b
    · exact Nat.zero_le _
    · exact ((sampler_spec L s x).1.trans len).le
  · intro x
    unfold A
    rw [avg_push,avg_flip]
    simp [pick,cost,(sampler_spec L s x).1,len,run]

theorem perfect_no_worst (A : Law (Tree n)) (U : ℕ)
    (hn : 2 ≤ n) (hu : 1 ≤ U) (bound : U ≤ 2^n)
    (h : Rejects A U) (x : Table n) (ok : 0 < avg A (fun t => accept t x)) :
    ∃ t ∈ A.support, 0 < A.weight t ∧ 2^n - 8*n*U ≤ (run x t).2 := by
  by_contra! none
  apply (not_le_of_gt ok)
  refine sum_nonpos (fun t ht => ?_)
  rcases (A.pos t).eq_or_lt with z | pos
  · simp [← z]
  have neg : (run x t).1 ≠ true := fun eq => (not_lt_of_ge
    (accepting_cost U hn hu bound x t eq (each_rejects A U h t ht pos))) (none t ht pos)
  simp [accept,neg]

/-- A dyadic bound with an explicit modulus, independent of the thresholds. -/
theorem dyadic_square {m : ℕ} (hm : 6 ≤ m) : (m+1)^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    have sq : 2*m ≤ m*m := by
      have h := Nat.mul_le_mul_left m (show 2 ≤ m by omega)
      omega
    simp only [pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at ih ⊢
    omega

theorem gap_slack {c n U : ℕ} (hc : 0 < c)
    (range : U^c ≤ (2^n)^(c-1)) : 2^(n/c)*U ≤ 2^n := by
  have h : (2^(n/c)*U)^c ≤ (2^n)^c := by
    rw [mul_pow,← pow_mul]
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.div_mul_le_self n c)) range) ?_
    rw [← pow_succ',Nat.sub_add_cancel hc]
  by_contra! bad
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left bad hc.ne')

theorem uniform_loss (c k : ℕ) (hc : 0 < c)
    {n U : ℕ} (hn : (6+8*k*c)*c ≤ n)
    (range : U^c ≤ (2^n)^(c-1)) : k*(8*n*U) ≤ 2^n := by
  have m : 6+8*k*c ≤ n/c := (Nat.le_div_iff_mul_le hc).mpr hn
  have b : n < (n/c+1)*c := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self _)
  have a : k*(8*n) ≤ 2^(n/c) := by
    calc
      _ ≤ k*(8*((n/c+1)*c)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b.le)
      _ = (8*k*c)*(n/c+1) := by ac_rfl
      _ ≤ (n/c+1)^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := dyadic_square (by omega)
  rw [← Nat.mul_assoc]
  exact le_trans (Nat.mul_le_mul_right U a) (gap_slack hc range)

/-- Arbitrarily small relative loss at perfect NO rejection. In particular p=1
gives zero error. The upper procedure uses a nonadaptive random list. -/
theorem complementary (c k : ℕ) (hc : 0 < c) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ L U : ℕ, L < U → U^c ≤ (2^n)^(c-1) →
    ∃ loss : ℕ, k*loss ≤ 2^n ∧
      (∀ A : Law (Tree n), Rejects A U → Correct A L U (1-p) →
        ∀ x, Yes L x →
          (p * ((2^n - loss : ℕ) : ℝ) ≤ avg A (fun t => cost t x)) ∧
          (∃ t ∈ A.support, 0 < A.weight t ∧ 2^n - loss ≤ (run x t).2)) ∧
      (∃ A : Law (Tree n), nonadaptive A ∧ Rejects A U ∧ Correct A L U (1-p) ∧
        (∀ t ∈ A.support, ∀ x, (run x t).2 ≤ 2^n) ∧
        (∀ x, avg A (fun t => cost t x) = p * (2:ℝ)^n)) := by
  refine ⟨(6+8*k*c)*c + 2,?_⟩
  intro n hn L U gap range
  refine ⟨8*n*U,uniform_loss c k hc (by omega) range,?_,exact_read L U gap p hp.le hp'⟩
  intro A no ok x yes
  have hu : U ≤ 2^n := le_trans (Nat.le_mul_of_pos_left _ (by
    exact Nat.pow_pos (by decide))) (gap_slack hc range)
  have acc := ok.1 x yes
  rw [sub_sub_cancel] at acc
  exact ⟨perfect_no_expected A U (by omega) (by omega) hu no x p acc,
    perfect_no_worst A U (by omega) (by omega) hu no x (lt_of_lt_of_le hp acc)⟩

end
end Research.Query
#print axioms Research.Query.complementary
#print axioms Research.Query.exact_read
#print axioms Research.Query.perfect_no_worst
#print axioms Research.Query.completions
#print axioms Research.Query.accepting_cost
#print axioms Research.Query.perfect_no_expected
#print axioms Research.Query.zero_expected
