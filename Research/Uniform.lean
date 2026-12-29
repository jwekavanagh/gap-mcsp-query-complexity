import Research.Bucket
namespace Research.Query
open Finset
noncomputable section
variable {X Y : Type}

open Classical in
def push (P : Law X) (f : X → Y) : Law Y where
  support := P.support.image f
  weight y := ∑ x ∈ P.support, if y = f x then P.weight x else 0
  pos y := sum_nonneg fun x _ => by split <;> [exact P.pos x;exact le_rfl]
  total := by
    rw [sum_comm,← P.total]
    refine sum_congr rfl (fun x hx => ?_)
    simp [mem_image_of_mem f hx]

theorem avg_push (P : Law X) (f : X → Y) (g : Y → ℝ) :
    avg (push P f) g = avg P (fun x => g (f x)) := by
  classical
  unfold avg push
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun x hx => ?_)
  simp [ite_mul,mem_image_of_mem f hx]

theorem prob_push (P : Law X) (f : X → Y) (g : Y → Bool) :
    prob (push P f) g = prob P (fun x => g (f x)) := avg_push P f _

def fair (X : Type) [Fintype X] [Nonempty X] : Law X where
  support := univ
  weight _ := (Fintype.card X : ℝ)⁻¹
  pos _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have h : (Fintype.card X : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]

theorem fair_invariant [Fintype X] [Nonempty X] (f : X → Bool) (e : X ≃ X) :
    prob (fair X) (fun x => f (e x)) = prob (fair X) f := by
  simp only [prob_spec, fair]
  exact Equiv.sum_comp e (fun x => if f x then (Fintype.card X : ℝ)⁻¹ else 0)

variable {R C : Type} [DecidableEq C] [Fintype C] [Nonempty C]

omit [Nonempty C] in
theorem partition_hit (P : Law (R → C)) (i : R) (l : List (R × C)) :
    ∑ c : C, prob P (hits ((i,c)::l)) = prob P (hits l) := by
  simp only [prob_spec]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x i)]
  · have ha : hits ((i,x i)::l) x = hits l x := by
      change (decide (x i = x i) && hits l x) = hits l x
      simp
    rw [ha]
  · intro b _ ne
    simp [hits,List.all_cons,probe,ne]
  · simp

/-- Seed permutations that can change any one prescribed row while fixing the
other selected rows suffice. The permutations need not fix unselected rows. -/
def CanChange (F : X → R → C) (t : ℕ) :=
  ∀ (l : List R), l.length < t → ∀ i ∉ l, ∀ a b : C, ∃ e : X ≃ X,
    (∀ x, F (e x) i = Equiv.swap a b (F x i)) ∧
    (∀ x, ∀ j ∈ l, F (e x) j = F x j)

theorem uniform_of_change [Fintype X] [Nonempty X] (F : X → R → C)
    (t : ℕ) (move : CanChange F t) : Twise (push (fair X) F) t := by
  intro l ok small
  induction l with
  | nil => simp [prob,hits, const]
  | cons p l ih =>
    obtain ⟨i,a⟩ := p
    rw [List.map_cons,List.nodup_cons] at ok
    have eq : ∀ b : C, prob (push (fair X) F) (hits ((i,b)::l)) =
        prob (push (fair X) F) (hits ((i,a)::l)) := by
      intro b
      obtain ⟨e,here,there⟩ := move (l.map Prod.fst) (by simp at small ⊢;omega) i ok.1 a b
      rw [prob_push,prob_push,← fair_invariant (fun x => hits ((i,b)::l) (F x)) e]
      apply congrArg (prob (fair X))
      funext x
      have h : hits l (F (e x)) = hits l (F x) := by
        apply Bool.eq_iff_iff.mpr
        simp only [hits,List.all_eq_true,probe,decide_eq_true_eq]
        exact forall_congr' fun p => forall_congr' fun hp => by
          rw [there x _ (List.mem_map_of_mem hp)]
      have w : b = Equiv.swap a b (F x i) ↔ a = F x i := by
        simpa using ((Equiv.swap a b).injective.eq_iff (a := a) (b := F x i))
      simp only [hits,List.all_cons,probe] at h ⊢
      simp [here,h,w]
    have part := partition_hit (push (fair X) F) i l
    rw [sum_congr rfl (fun b _ => eq b),sum_const,card_univ,nsmul_eq_mul,
      ih ok.2 (by simp at small; omega)] at part
    have nz : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [List.length_cons,pow_succ',← part,← mul_assoc,inv_mul_cancel₀ nz,one_mul]

def alter [DecidableEq R] (i : R) (a b : C) : (R → C) ≃ (R → C) where
  toFun f j := if j = i then Equiv.swap a b (f j) else f j
  invFun f j := if j = i then Equiv.swap a b (f j) else f j
  left_inv f := by funext j; by_cases h : j = i <;> simp [h]
  right_inv f := by funext j; by_cases h : j = i <;> simp [h]

theorem iid [Fintype R] [DecidableEq R] (t : ℕ) : Twise (fair (R → C)) t := by
  have h := uniform_of_change (fun x : R → C => x) t (by
    intro l _ i hi a b
    refine ⟨alter i a b,fun x => by simp [alter],?_⟩
    intro x j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [alter,ne])
  intro l nd len
  simpa only [prob_push] using h l nd len

end
end Research.Query
#print axioms Research.Query.avg_push
#print axioms Research.Query.uniform_of_change
#print axioms Research.Query.iid


