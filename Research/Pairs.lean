import Research.Uniform
import Research.Collisions
namespace Research.Query
open Finset GapQuery
variable {X Ω J : Type} [DecidableEq X] [DecidableEq J] [Fintype J] [Nonempty J]

theorem pairs_aux (h : Ω → X → J) (N k p : ℕ) (V : Finset X) (S : Finset Ω)
    (joint : ∀ l : List (X × J), (l.map Prod.fst).Nodup → (∀ z ∈ l, z.1 ∈ V) →
      l.length ≤ 2*k → p * Fintype.card J ^ l.length *
        (S.filter fun i => hits l (h i)).card ≤ N) :
    pairBound h (Fintype.card J) N k V S p := by
  induction k generalizing V S p with
  | zero =>
    rw [pairBound]
    simpa [hits] using joint [] (by simp) (by simp) (by simp)
  | succ k ih =>
    rw [pairBound]
    intro x hx y hy
    apply ih
    intro l nd sub hl
    obtain ⟨yx,yv⟩ := mem_erase.mp hy
    have rest : ∀ z ∈ l, z.1 ≠ y ∧ z.1 ≠ x ∧ z.1 ∈ V := by
      simpa only [mem_erase] using sub
    let A := fun j : J => S.filter fun i => hits ((x,j)::(y,j)::l) (h i)
    have eq : ∑ j, (A j).card =
        ((survivors h S x y).filter fun i => hits l (h i)).card := by
      simp only [A,survivors,filter_filter,card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single (h i x)]
      · simp only [hits,List.all_cons,probe,Bool.and_eq_true,decide_eq_true_eq,true_and]
        congr 1
      · intro j _ hj
        simp [hits,probe,hj]
      · simp
    let m := Fintype.card J
    have step (j : J) : p * m ^ (l.length+2) * (A j).card ≤ N := by
      apply joint ((x,j)::(y,j)::l)
      · simp only [List.map_cons,List.nodup_cons,List.mem_cons,List.mem_map]
        exact ⟨fun e => e.elim yx.symm (fun ⟨z,hz,hz'⟩ => (rest z hz).2.1 hz'),
          fun ⟨z,hz,hz'⟩ => (rest z hz).1 hz',nd⟩
      · simp only [List.forall_mem_cons]
        exact ⟨hx,yv,fun z hz => (rest z hz).2.2⟩
      · simp only [List.length_cons]; omega
    have u := sum_le_sum (s := univ) (fun j _ => step j)
    rw [← mul_sum,eq,sum_const,card_univ,smul_eq_mul] at u
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m from Fintype.card_pos)
    refine le_trans (le_of_eq ?_) u
    rw [pow_add,pow_two]
    unfold m
    ac_rfl

theorem pairs [Fintype Ω] [Nonempty Ω] (h : Ω → X → J) (k : ℕ)
    (tw : Twise (push (fair Ω) h) (2*k)) (V : Finset X) (S : Finset Ω) :
    pairBound h (Fintype.card J) (Fintype.card Ω) k V S 1 := by
  apply pairs_aux
  intro l nd _ len
  have e := tw l nd len
  rw [prob_push,prob_spec] at e
  simp only [fair,← sum_filter,sum_const,nsmul_eq_mul,inv_pow] at e
  have a : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have b : (Fintype.card J : ℝ)^l.length ≠ 0 := pow_ne_zero _ (by exact_mod_cast Fintype.card_ne_zero)
  rw [← div_eq_mul_inv,← one_div,div_eq_div_iff a b,one_mul,mul_comm] at e
  rw [one_mul]
  exact le_trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ (subset_univ S))))
    (le_of_eq (by exact_mod_cast e))

/-- A sufficiently large family of seeds contains a hash with low
collision count after at most twice the moment order many deletions. -/
theorem trimmed [Fintype Ω] [Nonempty Ω] (h : Ω → X → J) (k : ℕ)
    (tw : Twise (push (fair Ω) h) (2*k)) (V : Finset X) (S : Finset Ω)
    (many : Fintype.card Ω < 2^k * S.card) :
    ∃ i ∈ S, ∃ U ⊆ V, V.card ≤ U.card + 2*k ∧
      Fintype.card J * collisions (h i) U ≤ 2 * (V.card * V.card) := by
  by_contra fail
  apply many.not_ge
  rw [← mul_one (2^k)]
  apply badSeeds h _ _ V.card k V S 1 le_rfl (pairs h k tw V S)
  intro U sub size i hi
  exact lt_of_not_ge fun le => fail ⟨i,hi,U,sub,size,le⟩

#print axioms Research.Query.trimmed
#print axioms Research.Query.pairs
end Research.Query
