import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace Research.ResponseInfo.Probe
open Finset

/-- A test of the transcript, with no repeated query on any path. -/
inductive Reads {I X : Type} (ask : I → X → Bool) :
    Nat → List I → (X → Bool) → Prop
  | stop (d history b) : Reads ask d history (fun _ => b)
  | fork {d history i f g} (fresh : i ∉ history)
      (no : Reads ask d (i :: history) f) (yes : Reads ask d (i :: history) g) :
      Reads ask (d+1) history (fun x => if ask i x then g x else f x)

/-- Signed mass on the event f, intersected with hits on the listed queries. -/
def mass {I X : Type} [Fintype X] (ask : I → X → Bool) (w : X → ℝ)
    (hits : List I) (f : X → Bool) : ℝ :=
  ∑ x, if hits.all (fun i => ask i x) && f x then w x else 0

theorem forkMass {I X : Type} [Fintype X] (ask : I → X → Bool) (w : X → ℝ)
    (hits : List I) (i : I) (f g : X → Bool) :
    mass ask w hits (fun x => if ask i x then g x else f x) =
    mass ask w hits f + mass ask w (i::hits) g - mass ask w (i::hits) f := by
  unfold mass
  rw [← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  cases h : ask i x <;> simp [List.all_cons, h]

/-- Matching short all-positive moments suffices even with adaptive
negative answers. The boundary bound applies to arbitrary subevents. -/
theorem adaptive {I X : Type} [Fintype X] (ask : I → X → Bool) (w : X → ℝ)
    (t : Nat) (cap : ℝ) (pos : 0 ≤ cap)
    (agree : ∀ l : List I, l.Nodup → l.length < t →
      ∀ b, mass ask w l (fun _ => b) = 0)
    (edge : ∀ l : List I, l.Nodup → l.length = t →
      ∀ f, |mass ask w l f| ≤ cap)
    {d seen f} (tree : Reads ask d seen f)
    (hits : List I) (nd : hits.Nodup) (sub : hits ⊆ seen)
    (k : Nat) (len : hits.length + k = t) :
    |mass ask w hits f| ≤ (d.choose k : ℝ) * 2^k * cap := by
  induction tree generalizing hits k with
  | stop d history b =>
    cases k with
    | zero => simpa using edge hits nd (by omega) (fun _ => b)
    | succ k =>
      rw [agree hits nd (by omega), abs_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)) pos
  | @fork d history i f g fresh no yes ih0 ih1 =>
    cases k with
    | zero => simpa using edge hits nd (by omega) (fun x => if ask i x then g x else f x)
    | succ k =>
      have hh : (i :: hits).Nodup :=
        List.nodup_cons.mpr ⟨fun hi => fresh (sub hi), nd⟩
      have longer : i :: hits ⊆ i :: history := List.cons_subset_cons i sub
      have l : (i :: hits).length + k = t := by simp; omega
      have a := ih0 hits nd (fun _ hi => List.mem_cons_of_mem _ (sub hi)) (k+1) len
      have b := ih1 _ hh longer k l
      have c := ih0 _ hh longer k l
      rw [pow_succ] at a
      rw [forkMass, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) c).trans ?_
      refine (add_le_add (add_le_add a b) (le_refl _)).trans ?_
      linarith

end Research.ResponseInfo.Probe
#print axioms Research.ResponseInfo.Probe.forkMass
#print axioms Research.ResponseInfo.Probe.adaptive

namespace Research.Cover
-- The unrepaired samples use every colour once in each group.
theorem missedRow {I J : Type} (original repaired : I → J → I)
    (j : J) (colour : I) (full : ∃ i, original i j = colour)
    (miss : ∀ i, repaired i j ≠ colour) :
    ∃ i, original i j ≠ repaired i j := by
  obtain ⟨i, hi⟩ := full
  exact ⟨i, by rw [hi]; exact Ne.symm (miss i)⟩

theorem coverRounds (w : Nat → Nat) (a r s : Nat)
    (dec : ∀ i, i < s → w (i+1) ≤ w i)
    (shrink : ∀ i, i < s → r ≤ w i → a * w (i+1) ≤ w i)
    (enough : w 0 < a^s) (pos : 0 < r) : w s < r := by
  have bound : ∀ i, i ≤ s → r ≤ w i → a^i * w i ≤ w 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi hw
      have prev := Nat.le_trans hw (dec i hi)
      rw [Nat.pow_succ, Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (shrink i hi prev))
        (ih (by omega) prev)
  apply Nat.lt_of_not_ge
  intro h
  have low := Nat.mul_le_mul_left (a^s) (show 1 ≤ w s by omega)
  rw [Nat.mul_one] at low
  exact Nat.not_le_of_lt enough (Nat.le_trans low (bound s (by omega) h))

def firstRow {X : Type} (fallback : X → Bool)
    (xs : List ((X → Bool) × (X → Bool))) (x : X) : Bool :=
  match xs with
  | [] => fallback x
  | (test, read) :: tail => if test x then read x else firstRow fallback tail x

theorem assembleRows {X : Type} (target fallback : X → Bool)
    (xs : List ((X → Bool) × (X → Bool))) (x : X)
    (ok : ∀ p ∈ xs, p.1 x = true → p.2 x = target x)
    (last : (∀ p ∈ xs, p.1 x ≠ true) → fallback x = target x) :
    firstRow fallback xs x = target x := by
  induction xs with
  | nil => exact last (by simp)
  | cons p ps ih =>
    obtain ⟨test, read⟩ := p
    simp only [firstRow]
    split
    · exact ok (test, read) (by simp) (by assumption)
    · apply ih (fun q h => ok q (List.mem_cons_of_mem _ h))
      intro hn
      apply last
      intro q h
      rcases List.mem_cons.mp h with h | h
      · subst q
        exact ‹test x ≠ true›
      · exact hn q h
end Research.Cover
#print axioms Research.Cover.missedRow
#print axioms Research.Cover.coverRounds
#print axioms Research.Cover.assembleRows
