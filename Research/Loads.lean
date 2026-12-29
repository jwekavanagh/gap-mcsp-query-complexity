import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace GapMCSP.Loads
open Finset

variable {I X : Type} [DecidableEq I]

/-- Sum of products over ordered samples of distinct indices, without replacement. -/
def ordered (w : I → ℝ) (s : Finset I) : ℕ → ℝ
  | 0 => 1
  | j + 1 => ∑ i ∈ s, w i * ordered w (s.erase i) j

theorem ordered_nonneg (w : I → ℝ) (s : Finset I) (j : ℕ)
    (hw : ∀ i, 0 ≤ w i) : 0 ≤ ordered w s j := by
  induction j generalizing s with
  | zero => simp [ordered]
  | succ j ih =>
    rw [ordered]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (ih _)

theorem ordered_lower (w : I → ℝ) (s : Finset I) (j : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (large : a + (j : ℝ) ≤ ∑ i ∈ s, w i) : a^j ≤ ordered w s j := by
  induction j generalizing s with
  | zero => simp [ordered]
  | succ j ih =>
    rw [ordered, pow_succ']
    rw [Nat.cast_succ] at large
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ (∑ i ∈ s, w i) * a^j :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha _)
      _ = ∑ i ∈ s, w i * a^j := sum_mul _ _ _
      _ ≤ _ := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ ?_) (hw i).1
        rw [← add_sum_erase _ w hi] at large
        linarith [(hw i).2]

theorem ordered_upper (w : I → ℝ) (s : Finset I) (j : ℕ) (a : ℝ)
    (ha : 0 ≤ a) (hw : ∀ i, 0 ≤ w i)
    (small : ∑ i ∈ s, w i ≤ a) : ordered w s j ≤ a^j := by
  induction j generalizing s with
  | zero => simp [ordered]
  | succ j ih =>
    rw [ordered, pow_succ']
    calc
      _ ≤ ∑ i ∈ s, w i * a^j := by
        refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ih _ ?_) (hw i)
        rw [← add_sum_erase _ w hi] at small
        linarith [hw i]
      _ = (∑ i ∈ s, w i) * a^j := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right small (pow_nonneg ha _)

/-- The mixed moments on small subsets suffice. The induction absorbs the
first factor into the weight of each outcome, without conditioning. -/
theorem ordered_moment (W : X → I → ℝ) (μ : I → ℝ) (Ω : Finset X)
    (p : X → ℝ) (s : Finset I) (j : ℕ) (scale : ℝ)
    (mix : ∀ u ⊆ s, u.card ≤ j →
      (∑ x ∈ Ω, p x * ∏ i ∈ u, W x i) ≤ scale * ∏ i ∈ u, μ i) :
    (∑ x ∈ Ω, p x * ordered (W x) s j) ≤ scale * ordered μ s j := by
  induction j generalizing p s scale with
  | zero => simpa [ordered] using mix ∅ (empty_subset _) (by simp)
  | succ j ih =>
    simp only [ordered, mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun i hi => ?_

    have aux : ∀ u ⊆ s.erase i, u.card ≤ j →
        (∑ x ∈ Ω, p x * W x i * ∏ k ∈ u, W x k) ≤ (scale * μ i) * ∏ k ∈ u, μ k := by
      intro u hu hcard
      have hn : i ∉ u := fun h => (notMem_erase i s) (hu h)
      have sub : insert i u ⊆ s := insert_subset hi (hu.trans (erase_subset _ _))
      have bound := mix (insert i u) sub (by
        rw [card_insert_of_notMem hn]
        exact Nat.succ_le_succ hcard)
      simpa only [prod_insert hn, mul_assoc] using bound
    simpa only [mul_assoc] using ih (fun x => p x * W x i) (s.erase i) (scale * μ i) aux

/-- Markov's bound for any designated set of overflowing outcomes. -/
theorem load_tail (W : X → I → ℝ) (μ : I → ℝ) (Ω bad : Finset X)
    (p : X → ℝ) (s : Finset I) (j : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : ∀ x, 0 ≤ p x) (hm : ∀ i, 0 ≤ μ i)
    (hw : ∀ x i, 0 ≤ W x i ∧ W x i ≤ 1)
    (mix : ∀ u ⊆ s, u.card ≤ j →
      (∑ x ∈ Ω, p x * ∏ i ∈ u, W x i) ≤ ∏ i ∈ u, μ i)
    (small : ∑ i ∈ s, μ i ≤ b) (sub : bad ⊆ Ω)
    (large : ∀ x ∈ bad, a + (j : ℝ) ≤ ∑ i ∈ s, W x i) :
    (∑ x ∈ bad, p x) * a^j ≤ b^j := by
  have h := ordered_moment W μ Ω p s j 1 (by simpa only [one_mul] using mix)
  rw [one_mul] at h
  rw [sum_mul]
  calc
    _ ≤ ∑ x ∈ bad, p x * ordered (W x) s j := by
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
        (ordered_lower (W x) s j a ha (hw x) (large x hx)) (hp x)
    _ ≤ ∑ x ∈ Ω, p x * ordered (W x) s j := by
      exact sum_le_sum_of_subset_of_nonneg sub fun x _ _ =>
        mul_nonneg (hp x) (ordered_nonneg _ _ _ fun i => (hw x i).1)
    _ ≤ _ := h.trans (ordered_upper μ s j b hb hm small)

end GapMCSP.Loads

#print axioms GapMCSP.Loads.ordered_lower
#print axioms GapMCSP.Loads.ordered_upper
#print axioms GapMCSP.Loads.ordered_moment
#print axioms GapMCSP.Loads.load_tail
