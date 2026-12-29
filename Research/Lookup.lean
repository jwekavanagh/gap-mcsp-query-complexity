import Research.Bank
import Research.Model
import Mathlib.Data.Fintype.Pi

namespace Research.Query
open B2 Finset
variable {n m d h k : ℕ} {s : Env n m}

def OnWires (s : Env n m) (x : Address n → Address d) :=
  ∀ i, Has s (fun z => x z i)

theorem OnWires.keep {x : Address n → Address d} (hx : OnWires s x)
    {u : Env n h} {a : ℕ} (b : Block s u a) : OnWires u x :=
  fun i => b.keep (hx i)

def treeBudget (d : ℕ) := 3*(2^d-1)

theorem treeRec (d : ℕ) :
    treeBudget (d+1) = treeBudget d + treeBudget d + 3 := by
  unfold treeBudget
  rw [pow_succ]
  have : 0 < 2^d := Nat.pow_pos (by decide)
  omega

theorem lookup {x : Address n → Address d} (hx : OnWires s x)
    (f : Address d → Table n) (hf : ∀ w, Has s (f w)) :
    Make s (treeBudget d) (fun z => f (x z) z) := by
  induction d generalizing m with
  | zero =>
    have eq : (fun z => f (x z) z) = f (fun _ => false) := by
      funext z
      rw [Subsingleton.elim (x z) (fun _ => false)]
    rw [eq]
    exact (hf _).free _
  | succ d ih =>
    let tail := fun (z : Address n) (i : Fin d) => x z i.succ
    let part := fun (b : Bool) (v : Address d) => f (Fin.cons b v)
    have ready : OnWires s tail := fun i => hx i.succ
    obtain ⟨_,t,b,p⟩ := ih ready (part true) (fun w => hf _)
    obtain ⟨_,u,c,q⟩ := ih (ready.keep b) (part false) (fun w => b.keep (hf _))
    have prog := (b.thenBlock c).finish (B2.select (c.keep (b.keep (hx 0))) (c.keep p) q)
    rw [treeRec]
    have eq : (fun z => if x z 0 then part true (tail z) z else part false (tail z) z)
        = (fun z => f (x z) z) := by
      funext z
      have recov : (Fin.cons (x z 0) (tail z) : Address (d+1)) = x z := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      cases a : x z 0 <;> rw [a] at recov <;> simp [part,recov]
    rw [← eq]
    exact prog

def lookupBudget (h k w : ℕ) := 2^(2^k)*treeBudget k + w*treeBudget h

/-- All low-coordinate tables share one bank. Each output then selects
one such wire using the high coordinates. -/
theorem packedLookup {x : Address n → Address h} {y : Address n → Address k}
    (hx : OnWires s x) (hy : OnWires s y)
    {I : Type} [Fintype I] (f : Address h × Address k → I → Bool) :
    ∃ l, ∃ u : Env n l, Block s u (lookupBudget h k (Fintype.card I)) ∧
      ∀ i, Has u (fun z => f (x z,y z) i) := by
  classical
  obtain ⟨_,t,b,all⟩ := parallel (s:=s) (a:=treeBudget k) univ
    (fun (g : Address k → Bool) z => g (y z)) (by
      intro g _ _ _ _ blk
      exact lookup (hy.keep blk) (fun w _ => g w) (fun w => Has.const _ _))
  have sz : (univ : Finset (Address k → Bool)).card = 2^(2^k) := by simp [Address]
  rw [sz] at b
  obtain ⟨_,u,c,each⟩ := parallel (s:=t) (a:=treeBudget h) univ
    (fun i z => f (x z,y z) i) (by
      intro i _ _ _ _ blk
      exact lookup ((hx.keep b).keep blk) (fun w z => f (w,y z) i)
        (fun w => blk.keep (all (fun v => f (w,v) i) (mem_univ _))))
  rw [card_univ] at c
  exact ⟨_,u,b.thenBlock c,fun i => each i (mem_univ _)⟩

end Research.Query
#print axioms Research.Query.lookup
#print axioms Research.Query.packedLookup
