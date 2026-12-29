import Research.Assembly
import Mathlib.Data.Fintype.Pi

namespace Research.B2
open Finset
variable {n : Nat}
abbrev Point (n : Nat) := Fin n → Bool

def fits (x : Table n) (M L : Nat) (p : Table n × Table n) :=
  (MCSP p.1 M ∧ MCSP p.2 L) ∧ ∀ z, p.1 z = true → p.2 z = x z

def roundStep (x : Table n) (M L K r a : Nat) :=
  ∀ W : Finset (Point n), (∀ z ∈ W, x z = true) → r ≤ W.card →
    ∃ (ps : List (Table n × Table n)) (V : Finset (Point n)),
    ps.length ≤ K ∧ (∀ p ∈ ps, fits x M L p) ∧ V ⊆ W ∧ a * V.card ≤ W.card ∧
    ∀ z ∈ W, z ∈ V ∨ ∃ p ∈ ps, p.1 z = true

theorem rounds (x : Table n) (M L K r a : Nat)
    (step : roundStep x M L K r a) (rpos : 0 < r)
    (s : Nat) (W : Finset (Point n)) (live : ∀ z ∈ W, x z = true)
    (small : W.card < a^s) :
    ∃ (ps : List (Table n × Table n)) (V : Finset (Point n)),
    ps.length ≤ s*K ∧ (∀ p ∈ ps, fits x M L p) ∧ V ⊆ W ∧ V.card < r ∧
    ∀ z ∈ W, z ∈ V ∨ ∃ p ∈ ps, p.1 z = true := by
  induction s generalizing W with
  | zero =>
    rw [pow_zero] at small
    exact ⟨[],W,by simp,by simp,Subset.rfl,by omega,fun _ hz => Or.inl hz⟩
  | succ s ih =>
    by_cases h : W.card < r
    · exact ⟨[],W,by simp,by simp,Subset.rfl,h,fun _ hz => Or.inl hz⟩
    obtain ⟨ps,V,len,ok,sub,shrink,hit⟩ := step W live (Nat.le_of_not_lt h)
    rw [pow_succ'] at small
    have lt : V.card < a^s := Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt shrink small)
    obtain ⟨qs,T,lq,oq,st,size,rest⟩ := ih V (fun z hz => live z (sub hz)) lt
    refine ⟨ps++qs,T,?_,?_,st.trans sub,size,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      omega
    · intro p hp
      exact (List.mem_append.mp hp).elim (ok p) (oq p)
    · intro z hz
      rcases hit z hz with hv|⟨p,hp,hz⟩
      · rcases rest z hv with ht|⟨p,hp,hz⟩
        · exact Or.inl ht
        · exact Or.inr ⟨p,List.mem_append.mpr (Or.inr hp),hz⟩
      · exact Or.inr ⟨p,List.mem_append.mpr (Or.inl hp),hz⟩

theorem compileCover (x : Table n) (M L K r a s : Nat)
    (step : roundStep x M L K r a) (rpos : 0 < r)
    (enough : 2^n < a^s) :
    MCSP x (s*K*(M+L+2) + r*(n+1)) := by
  classical
  let W : Finset (Point n) := univ.filter fun z => x z = true
  have live : ∀ z ∈ W, x z = true := fun _ h => (mem_filter.mp h).2
  have card : Fintype.card (Point n) = 2^n := by simp [Point]
  have small := lt_of_le_of_lt (card_le_univ W) (card.symm ▸ enough : Fintype.card (Point n) < a^s)
  obtain ⟨ps,V,len,ok,sub,size,hit⟩ := rounds x M L K r a step rpos s W live small
  have h := assemble x ps V.toList M L (fun p hp => (ok p hp).1)
    (fun p hp => (ok p hp).2) (fun z hz => live z (sub (mem_toList.mp hz)))
    (fun z hz => (hit z (mem_filter.mpr ⟨mem_univ _,hz⟩)).imp mem_toList.mpr id)
  obtain ⟨c,e,b⟩ := h
  rw [length_toList] at b
  exact ⟨c,e,le_trans b (Nat.add_le_add (Nat.mul_le_mul_right _ len)
    (Nat.mul_le_mul_right _ size.le))⟩
end Research.B2
#print axioms Research.B2.rounds
#print axioms Research.B2.compileCover

