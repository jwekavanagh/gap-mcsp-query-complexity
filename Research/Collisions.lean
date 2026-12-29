import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace GapQuery
open Finset
variable {X Ω J : Type} [DecidableEq X] [DecidableEq J]

/-- A seed survives a pair if its two hash values agree. -/
def survivors (h : Ω → X → J) (S : Finset Ω) (x y : X) : Finset Ω :=
  S.filter fun i => h i x = h i y

/-- Ordered collisions between distinct points. -/
def collisions (g : X → J) (V : Finset X) : ℕ :=
  ∑ x ∈ V, ∑ y ∈ V.erase x, if g x = g y then 1 else 0

/-- Fixed disjoint pairs bound. At the root p = 1 and N is the number
of seeds. Each prescribed collision costs a factor r in surviving mass.
At depth t this is the usual upper bound N / r^t on surviving seeds. -/
def pairBound (h : Ω → X → J) (r N : ℕ) :
    ℕ → Finset X → Finset Ω → ℕ → Prop
  | 0, _, S, p => p * S.card ≤ N
  | k+1, V, S, p => ∀ x ∈ V, ∀ y ∈ V.erase x,
      pairBound h r N k ((V.erase x).erase y) (survivors h S x y) (p*r)

theorem popularPair (h : Ω → X → J) (r w : ℕ) (V : Finset X) (S : Finset Ω)
    (hv : V.card ≤ w) (hs : S.Nonempty)
    (dense : ∀ i ∈ S, 2 * (w*w) < r * collisions (h i) V) :
    ∃ x ∈ V, ∃ y ∈ V.erase x, 2 * S.card ≤ r * (survivors h S x y).card := by
  by_contra nope
  have low : (∑ _i ∈ S, 2 * (w*w)) < ∑ i ∈ S, r * collisions (h i) V := by
    obtain ⟨i, hi⟩ := hs
    exact sum_lt_sum (fun j hj => (dense j hj).le) ⟨i,hi,dense i hi⟩
  have high : (∑ i ∈ S, r * collisions (h i) V) ≤ ∑ _x ∈ V, w * (2*S.card) := by
    unfold collisions
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_le_sum
    intro x hx
    rw [sum_comm]
    calc
      _ ≤ ∑ _y ∈ V.erase x, 2 * S.card := by
        apply sum_le_sum
        intro y hy
        have hp : r * (survivors h S x y).card < 2 * S.card :=
          lt_of_not_ge fun bad => nope ⟨x,hx,y,hy,bad⟩
        rw [← mul_sum, ← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact hp.le
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset x V)).trans hv)
  have z := low.trans_le high
  rw [sum_const, smul_eq_mul, sum_const, smul_eq_mul] at z
  have z' := z.trans_le (Nat.mul_le_mul_right _ hv)
  exact (Nat.lt_irrefl _) (show S.card * (2 * (w*w)) < S.card * (2 * (w*w)) from
    z'.trans_eq (by ac_rfl))

/-- A bad seed remains dense after every deletion of at most 2t points.
Any set S of such seeds has mass at most 2^(-t), assuming the fixed
disjoint pairs bound on S. The proof chooses one common pair at a time. -/
theorem badSeeds (h : Ω → X → J) (r N w t : ℕ)
    (V : Finset X) (S : Finset Ω) (p : ℕ)
    (hv : V.card ≤ w)
    (bound : pairBound h r N t V S p)
    (dense : ∀ U ⊆ V, V.card ≤ U.card + 2*t → ∀ i ∈ S,
      2 * (w*w) < r * collisions (h i) U) :
    2^t * p * S.card ≤ N := by
  induction t generalizing V S p with
  | zero => simpa only [pow_zero, one_mul] using (show p * S.card ≤ N from bound)
  | succ k ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨x,hx,y,hy,hp⟩ := popularPair h r w V S hv hs
        (dense V (Subset.refl V) (by omega))
      let T := (V.erase x).erase y
      have sub : T ⊆ V := (erase_subset y (V.erase x)).trans (erase_subset x V)
      have size : V.card = T.card + 2 := by
        have ex := card_erase_add_one hx
        have ey := card_erase_add_one hy
        unfold T
        omega
      have step := ih T (survivors h S x y) (p*r) ((card_le_card sub).trans hv)
        (bound x hx y hy) (by
          intro U hu hsize i hi
          exact dense U (hu.trans sub) (by omega) i (mem_filter.mp hi).1)
      calc
        2^(k+1) * p * S.card = 2^k * p * (2 * S.card) := by rw [pow_succ]; ac_rfl
        _ ≤ 2^k * p * (r * (survivors h S x y).card) := Nat.mul_le_mul_left _ hp
        _ = 2^k * (p*r) * (survivors h S x y).card := by ac_rfl
        _ ≤ N := step
    · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, mul_zero]
      exact Nat.zero_le _

#print axioms GapQuery.badSeeds
end GapQuery
