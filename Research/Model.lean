import Research.Probe
import Research.Foundations.B2

namespace Research.Query
open B2 Finset
noncomputable section

variable {n : ℕ}
abbrev Address (n : ℕ) := Fin n → Bool
def Yes (L : ℕ) (x : Table n) := MCSP x L
def No (U : ℕ) (x : Table n) := ∀ c : Circuit n, c.eval = x → U ≤ c.cost

inductive Tree (n : ℕ)
| leaf (b : Bool)
| read (i : Address n) (left right : Tree n)

def run (x : Table n) : Tree n → Bool × ℕ
| .leaf b => (b,0)
| .read i l r =>
  let p := if x i then run x r else run x l
  (p.1,p.2+1)

def fixed (s : List (Address n)) (f : List Bool → Bool) : Tree n :=
  match s with
  | [] => .leaf (f [])
  | i :: tail => .read i (fixed tail (fun bs => f (false::bs)))
      (fixed tail (fun bs => f (true::bs)))

theorem fixed_run (s : List (Address n)) (f : List Bool → Bool) (x : Table n) :
    run x (fixed s f) = (f (s.map x),s.length) := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih => cases h : x i <;> simp [fixed,run,h,ih]

structure Law (X : Type) where
  support : Finset X
  weight : X → ℝ
  pos : ∀ x, 0 ≤ weight x
  total : ∑ x ∈ support, weight x = 1

variable {X Y : Type}
def avg (p : Law X) (f : X → ℝ) := ∑ x ∈ p.support, p.weight x * f x

theorem mono (p : Law X) {f g : X → ℝ}
    (h : ∀ x ∈ p.support, f x ≤ g x) : avg p f ≤ avg p g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (h x hx) (p.pos x)

theorem const (p : Law X) (c : ℝ) : avg p (fun _ => c) = c := by
  unfold avg
  rw [← sum_mul,p.total,one_mul]

theorem commute (p : Law X) (q : Law Y) (f : X → Y → ℝ) :
    avg p (fun x => avg q (f x)) = avg q (fun y => avg p (fun x => f x y)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

def accept (t : Tree n) (x : Table n) : ℝ := if (run x t).1 then 1 else 0
def early (q : ℕ) (t : Tree n) (x : Table n) : ℝ :=
  if (run x t).2 ≤ q then accept t x else 0
def cost (t : Tree n) (x : Table n) : ℝ := (run x t).2

def Correct (A : Law (Tree n)) (L U : ℕ) (ε : ℝ) :=
  (∀ x, Yes L x → 1 - ε ≤ avg A (fun t => accept t x)) ∧
  (∀ x, No U x → avg A (fun t => accept t x) ≤ ε)

theorem early_cost (q : ℕ) (t : Tree n) (x : Table n) :
    (q : ℝ) * (accept t x - early q t x) ≤ cost t x := by
  unfold early cost
  split
  · simp
  · have h : (q : ℝ) ≤ ((run x t).2 : ℝ) := Nat.cast_le.mpr (by omega)
    unfold accept
    split <;> simp_all

theorem transfer (A : Law (Tree n)) (P N : Law (Table n))
    (L U q : ℕ) (ε η : ℝ) (yes : ∀ x ∈ P.support, Yes L x)
    (no : ∀ x ∈ N.support, No U x) (ok : Correct A L U ε)
    (close : ∀ t ∈ A.support, avg P (early q t) ≤ avg N (early q t) + η) :
    (q : ℝ) * (1 - 2*ε - η) ≤ avg P (fun x => avg A (fun t => cost t x)) := by
  have hY := mono P (fun x hx => ok.1 x (yes x hx))
  have hN := mono N (fun x hx => ok.2 x (no x hx))
  rw [const] at hY hN
  have hE := mono A close
  have ha : avg A (fun t => avg N (early q t) + η) =
      avg A (fun t => avg N (early q t)) + η := by
    unfold avg
    simp only [mul_add,sum_add_distrib,← sum_mul,A.total,one_mul]
  rw [ha,commute A P (early q),commute A N (early q)] at hE
  have leN : avg N (fun x => avg A (fun t => early q t x)) ≤ ε := by
    refine le_trans (mono N (fun x _ => mono A (fun t _ => ?_))) hN
    unfold early accept
    split <;> split <;> norm_num
  have hc : (q : ℝ) * (avg P (fun x => avg A (fun t => accept t x)) -
      avg P (fun x => avg A (fun t => early q t x))) ≤
      avg P (fun x => avg A (fun t => cost t x)) := by
    unfold avg
    rw [← sum_sub_distrib,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sub,mul_left_comm,← sum_sub_distrib,mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => ?_) (P.pos x)
    rw [← mul_sub,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (early_cost q t x) (A.pos t)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg q)) hc

end
end Research.Query
#print axioms Research.Query.fixed_run
#print axioms Research.Query.transfer


