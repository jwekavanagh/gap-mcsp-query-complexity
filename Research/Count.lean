import Research.Foundations.B2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace Research.B2
open Finset
abbrev Ref (n : ℕ) := Fin n ⊕ Bool

def ref {n : ℕ} : Ref n → Wire n
  | .inl i => .input i
  | .inr b => .const b

theorem anyRef {n : ℕ} (w : Wire n) : ∃ i, ref i = w := by
  cases w with
  | input i => exact ⟨.inl i,rfl⟩
  | const b => exact ⟨.inr b,rfl⟩

/-- Enumerate gate programs. Pad short circuits at the beginning. -/
theorem enumerate (n s : ℕ) : ∃ S : Finset (Table n),
    S.card ≤ (n+s+2)*(16*(n+s+2)^2)^s ∧ ∀ f, MCSP f s → f ∈ S := by
  classical
  induction s generalizing n with
  | zero =>
    refine ⟨univ.image (fun i : Ref n => (ref i).eval), ?_, ?_⟩
    · exact card_image_le.trans (by simp [Ref])
    · rintro f ⟨c,rfl,h⟩
      cases c with
      | output w =>
        obtain ⟨i,rfl⟩ := anyRef w
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩
      | gate => simp [Circuit.cost] at h
  | succ s ih =>
    obtain ⟨T,ht,all⟩ := ih (n+1)
    let make := fun p : (Gate × Ref n × Ref n) × Table (n+1) =>
      fun x : Fin n → Bool => p.2 (Fin.cases
        (p.1.1 ((ref p.1.2.1).eval x) ((ref p.1.2.2).eval x)) x)
    refine ⟨(univ ×ˢ T).image make, ?_, ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product,card_univ]
      have hc : Fintype.card (Gate × Ref n × Ref n) = 16*(n+2)^2 := by
        simp [Gate,Ref,pow_two]
      rw [hc]
      rw [show n+1+s=n+(s+1) by omega] at ht
      have h := Nat.mul_le_mul (Nat.mul_le_mul_left 16
        (Nat.pow_le_pow_left (show n+2 ≤ n+(s+1)+2 by omega) 2)) ht
      rw [pow_succ (16*(n+(s+1)+2)^2) s]
      exact h.trans (le_of_eq (by rw [Nat.mul_comm (16*(n+(s+1)+2)^2),Nat.mul_assoc]))
    · rintro f ⟨c,rfl,h⟩
      cases c with
      | output w =>
        let d : Circuit (n+1) := .output w.lift
        have hd : d.eval ∈ T := all _ ⟨d,rfl,Nat.zero_le _⟩
        refine mem_image.mpr ⟨((fun _ _ => false,.inr false,.inr false),d.eval),
          mem_product.mpr ⟨mem_univ _,hd⟩,?_⟩
        funext x
        exact Wire.eval_lift w false x
      | gate g a b tail =>
        obtain ⟨i,rfl⟩ := anyRef a
        obtain ⟨j,rfl⟩ := anyRef b
        have ht' := all tail.eval ⟨tail,rfl,Nat.le_of_succ_le_succ h⟩
        exact mem_image.mpr ⟨((g,i,j),tail.eval),mem_product.mpr ⟨mem_univ _,ht'⟩,rfl⟩

theorem countTables {n s : ℕ} (A : Finset (Table n)) (small : ∀ f ∈ A, MCSP f s) :
    A.card ≤ (n+s+2)*(16*(n+s+2)^2)^s := by
  obtain ⟨S,b,h⟩ := enumerate n s
  exact le_trans (card_le_card (show A ⊆ S from fun f hf => h f (small f hf))) b


variable {I J : Type} [DecidableEq J] {n : ℕ}

def oneHot (e : (Fin n → Bool) ≃ I × J) (f : I → J) : Table n :=
  fun x => decide ((e x).2 = f (e x).1)

theorem oneHot_injective (e : (Fin n → Bool) ≃ I × J) :
    Function.Injective (oneHot e) := by
  intro f g eq
  funext i
  have h := congrFun eq (e.symm (i,f i))
  simpa [oneHot] using h

theorem fewSmall (e : (Fin n → Bool) ≃ I × J) (s : ℕ) (A : Finset (I → J))
    (h : ∀ f ∈ A, MCSP (oneHot e f) s) :
    A.card ≤ (n+s+2)*(16*(n+s+2)^2)^s := by
  classical
  rw [← card_image_of_injective A (oneHot_injective e)]
  apply countTables
  intro x hx
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hx
  exact h f hf

theorem hardRowExists [Fintype I] [Fintype J] (e : (Fin n → Bool) ≃ I × J) (s : ℕ)
    (room : (n+s+2)*(16*(n+s+2)^2)^s < Fintype.card J ^ Fintype.card I) :
    ∃ f, ∀ c : Circuit n, c.eval = oneHot e f → s < c.cost := by
  classical
  by_contra! h
  have low := fewSmall e s univ (fun f _ => h f)
  rw [card_univ,Fintype.card_fun] at low
  exact Nat.not_le_of_lt room low

end Research.B2
#print axioms Research.B2.fewSmall
#print axioms Research.B2.hardRowExists
#print axioms Research.B2.countTables


