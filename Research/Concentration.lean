import Research.Mix
import Mathlib.Analysis.Complex.Exponential

namespace Research.Query
open Finset Real
noncomputable section

theorem exp_step {X : Type} (P : Law X) (f : X → ℝ) (d b : ℝ) (small : d ≤ 1)
    (osc : ∀ x y, f x ≤ f y + d) :
    avg P (fun x => exp (f x + b)) ≤ exp (avg P f + (b + d^2)) := by
  let m := avg P f
  have bound (x : X) : |f x - m| ≤ d := by
    apply abs_le.mpr
    have lo := avg_le P f (fun _ => f x) d (fun y _ => osc y x)
    have hi := avg_le P (fun _ => f x) f d (fun y _ => osc x y)
    rw [const] at lo hi
    unfold m
    constructor <;> linarith
  calc
    _ ≤ avg P (fun x => (1 + (f x - m) + d^2) * exp (m+b)) := by
      apply mono
      intro x _
      rw [show f x + b = f x - m + (m+b) by ring,exp_add]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      have a := (abs_le.mp (abs_exp_sub_one_sub_id_le ((bound x).trans small))).2
      have t := sq_le_sq' (abs_le.mp (bound x)).1 (abs_le.mp (bound x)).2
      linarith
    _ = (1+d^2)*exp (m+b) := by
      have eq : avg P (fun x => 1 + (f x - m) + d^2) = 1+d^2 := by
        simp only [sub_eq_add_neg,avg_add,const]
        unfold m
        ring
      rw [← eq]
      simp only [avg,mul_assoc,sum_mul]
    _ ≤ _ := by
      rw [show avg P f + (b + d^2) = d^2 + (m+b) by unfold m;ring,exp_add (d^2),add_comm 1]
      exact mul_le_mul_of_nonneg_right (add_one_le_exp _) (exp_pos _).le

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [Nonempty I]

def smooth (f : (J → I) → ℝ) : List J → (J → I) → ℝ
  | [], x => f x
  | j::l, x => avg (fair _) fun y => smooth f l (replaceBucket id j x y)

theorem smooth_all (f : (J → I) → ℝ) (x : J → I) :
    smooth f univ.toList x = avg (fair _) f := by
  have same (l : List J) (u v : J → I) (agree : ∀ i ∉ l, u i = v i) :
      smooth f l u = smooth f l v := by
    induction l generalizing u v with
    | nil => rw [show u = v from funext fun i => agree i (by simp)]
    | cons j l ih =>
      rw [smooth,smooth]
      apply congrArg (avg _)
      funext y
      apply ih
      intro i hi
      by_cases e : i = j
      · simp [replaceBucket,e]
      · simp [replaceBucket,e,agree i (by simp [hi,e])]
  have inv (l : List J) : avg (fair _) (smooth f l) = avg (fair _) f := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      exact (fresh_bucket id (fair _) [] j (by simp) (smooth f l)).trans ih
  have a := inv univ.toList
  rw [show smooth f univ.toList = fun _ => smooth f univ.toList x from
    funext fun y => same _ y x (by simp),const] at a
  exact a

def sensitive (f : (J → I) → ℝ) (d : ℝ) :=
  ∀ (j : J) (x y : J → I), (∀ i, i ≠ j → x i = y i) → f x ≤ f y + d

theorem smooth_bound (f : (J → I) → ℝ) (d : ℝ) (lip : sensitive f d)
    (l : List J) : sensitive (smooth f l) d := by
  induction l with
  | nil => exact lip
  | cons k l ih =>
    intro j x y eq
    rw [smooth,smooth]
    apply avg_le
    intro z _
    apply ih j
    intro i hi
    simp [replaceBucket,eq i hi]

theorem bounded_exp (f : (J → I) → ℝ) (d : ℝ) (small : d ≤ 1) (lip : sensitive f d) :
    avg (fair _) (fun x => exp (f x)) ≤ exp (avg (fair _) f + Fintype.card J * d^2) := by
  have step (l : List J) (x : J → I) :
      smooth (fun y => exp (f y)) l x ≤ exp (smooth f l x + l.length * d^2) := by
    induction l generalizing x with
    | nil => simp [smooth]
    | cons j l ih =>
      rw [smooth,smooth,List.length_cons,Nat.cast_succ,add_mul,one_mul]
      refine le_trans (mono _ (fun y _ => ih (replaceBucket id j x y))) ?_
      apply exp_step _ _ _ _ small
      intro y z
      apply smooth_bound f d lip l j
      intro i hi
      simp [replaceBucket,hi]
  obtain ⟨x⟩ := (inferInstance : Nonempty (J → I))
  simpa only [smooth_all,length_toList,card_univ] using step univ.toList x

theorem small_mean (f : (J → I) → ℝ) (M b : ℝ) (k : ℕ)
    (hm : 0 < M) (hb : 1 ≤ b) (size : k * b^2 ≤ Fintype.card J)
    (lip : sensitive f M) (G : (J → I) → Bool)
    (zero : ∀ x, G x → f x = 0) (dense : ((2:ℝ)^k)⁻¹ < prob (fair _) G) :
    b * avg (fair _) f ≤ 2 * Fintype.card J * M := by
  let g := fun x => -f x / (b*M)
  have bp : 0 < b := by linarith
  have mp := mul_pos bp hm
  have lg : sensitive g (1/b) := by
    intro j x y e
    have a := lip j y x (fun i hi => (e i hi).symm)
    unfold g
    rw [show (1:ℝ)/b = M/(b*M) by field_simp,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) mp.le
  have ub := bounded_exp g (1/b) ((div_le_iff₀ bp).mpr (by linarith)) lg
  have lb : prob (fair _) G ≤ avg (fair _) (fun x => exp (g x)) := by
    apply mono
    intro x _
    split
    next h => simp [g,zero x h]
    next => exact (exp_pos _).le
  have low : exp (-(k:ℝ)) ≤ ((2:ℝ)^k)⁻¹ := by
    rw [exp_neg,show exp (k:ℝ) = exp 1 ^ k by simpa only [mul_one] using exp_natCast_mul k 1]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) k)
  have t := exp_lt_exp.mp ((low.trans_lt dense).trans_le (lb.trans ub))
  have eq : avg (fair _) g = -avg (fair _) f / (b*M) := by
    simp only [avg,g,div_eq_mul_inv,← mul_assoc,mul_neg,neg_mul,sum_neg_distrib,← sum_mul]
  rw [eq] at t
  have z : -(k:ℝ)*b^2*M < -avg (fair _) f * b + Fintype.card J * M := by
    field_simp at t
    linarith
  nlinarith [mul_le_mul_of_nonneg_right size hm.le]

end
end Research.Query
#print axioms Research.Query.small_mean
#print axioms Research.Query.bounded_exp
