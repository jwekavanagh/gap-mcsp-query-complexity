import Research.Lookup
import Research.Arithmetic

namespace Research.Query
open B2 Finset
noncomputable section

variable {n d l m h k : ℕ}

abbrev Cut (n d l : ℕ) := Fin n ≃ (Fin d ⊕ Fin l)

def cutOf (size : n = d+l) : Cut n d l :=
  Fintype.equivOfCardEq (by simp [size])

def splitAt (u : Cut n d l) : Address n ≃ Address d × Address l where
  toFun x := (fun i => x (u.symm (.inl i)),fun i => x (u.symm (.inr i)))
  invFun p i := Sum.elim p.1 p.2 (u i)
  left_inv x := by
    funext i
    cases e : u i with
    | inl j => simp [e]; rw [← e,u.symm_apply_apply]
    | inr j => simp [e]; rw [← e,u.symm_apply_apply]
  right_inv p := by
    apply Prod.ext <;> funext j <;> simp

theorem leftWires {a : ℕ} {s : Env a m} {x : Address a → Address n}
    (u : Cut n d l) (hx : OnWires s x) : OnWires s (fun z => (splitAt u (x z)).1) :=
  fun i => hx (u.symm (.inl i))

theorem rightWires {a : ℕ} {s : Env a m} {x : Address a → Address n}
    (u : Cut n d l) (hx : OnWires s x) : OnWires s (fun z => (splitAt u (x z)).2) :=
  fun i => hx (u.symm (.inr i))

theorem inputReady (n : ℕ) : OnWires (n:=n) (fun z => z) (fun z => z) :=
  fun i => ⟨.input i,fun _ => rfl⟩

theorem compareCost {s : Env n m} {x y : Address n → Address l}
    (hx : OnWires s x) (hy : OnWires s y) :
    Make s (l*2) (fun z => decide (x z = y z)) := by
  have each : ∀ A : Finset (Fin l),
      Make s (A.card*2) (fun z => decide (∀ i ∈ A, x z i = y z i)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [notMem_empty,IsEmpty.forall_iff]
      exact (Has.const _ _).free _
    | @insert i A hi ih =>
      obtain ⟨_,t,b,acc⟩ := ih
      obtain ⟨_,u,c,bit⟩ := gate (b.keep (hx i)) (b.keep (hy i)) (fun p q => decide (p=q))
      have g := (b.thenBlock c).finish (gate bit (c.keep acc) Bool.and)
      rw [card_insert_of_notMem hi,Nat.succ_mul]
      have eq : (fun z => decide (x z i = y z i) && decide (∀ j ∈ A, x z j = y z j))
          = (fun z => decide (∀ j ∈ insert i A, x z j = y z j)) := by
        funext z
        apply Bool.eq_iff_iff.mpr
        simp
      rw [← eq]
      exact g
  have a := each univ
  rw [card_univ,Fintype.card_fin] at a
  have eq : (fun z => decide (∀ i ∈ (univ : Finset (Fin l)), x z i = y z i))
      = (fun z => decide (x z = y z)) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [funext_iff]
  rw [← eq]
  exact a

namespace Poly
variable {F : Type} [Field F]

def rowName (c : Coding n F) (u : Cut n d l) : Address d ↪ F where
  toFun x := c.coord.symm ((splitAt u).symm (x,fun _ => false))
  inj' := by
    intro x y eq
    exact congrArg Prod.fst ((splitAt u).symm.injective (c.coord.symm.injective eq))

theorem rowReady (c : Coding n F) (u : Cut n d l) :
    Ready c (fun z => z) (fun z => rowName c u (splitAt u z).1) := by
  intro i
  change Has (fun z : Address n => z) (fun z => c.coord (c.coord.symm
    ((splitAt u).symm ((splitAt u z).1,fun _ => false))) i)
  simp only [Equiv.apply_symm_apply]
  change Has _ (fun z => Sum.elim (splitAt u z).1 (fun _ => false) (u i))
  cases u i with
  | inl j => exact leftWires u (inputReady n) j
  | inr j => exact Has.const _ _

def packed (c : Coding n F) (u : Cut n d l) (w : Cut d h k) :
    F ≃ (Address h × Address k) × Address l :=
  c.coord.trans ((splitAt u).trans (Equiv.prodCongr (splitAt w) (Equiv.refl _)))

def column (c : Coding n F) (u : Cut n d l) : F ≃ Address l × Address d :=
  c.coord.trans ((splitAt u).trans (Equiv.prodComm _ _))

end Poly
end
end Research.Query
#print axioms Research.Query.compareCost
#print axioms Research.Query.Poly.rowReady

