import Research.Bank
import Research.Coordinates
namespace Research.Query.Poly
open Research.B2 Finset
noncomputable section

variable {n m d l : ℕ} {F : Type} [Field F]
abbrev Data (m : ℕ) (F : Type) := (Fin m → Bool) → F

def Ready (c : Coding n F) (s : Env m d) (x : Data m F) :=
  ∀ i, Has s (fun z => c.coord (x z) i)

def Compute (c : Coding n F) (s : Env m d) (a : ℕ) (x : Data m F) :=
  ∃ k, ∃ u : Env m k, Block s u a ∧ Ready c u x

variable {c : Coding n F} {s : Env m d} {x y : Data m F}

theorem Ready.keep (h : Ready c s x) {a : ℕ} {t : Env m l} (blk : Block s t a) :
    Ready c t x := fun i => blk.keep (h i)

theorem addCost (hx : Ready c s x) (hy : Ready c s y) :
    Compute c s n (fun z => x z + y z) := by
  obtain ⟨k,u,b,h⟩ := parallel (s:=s) (a:=1) univ
    (fun i z => c.coord (x z + y z) i) (by
      intro i _ l t a blk
      simp only [c.add]
      exact gate (blk.keep (hx i)) (blk.keep (hy i)) Bool.xor)
  rw [card_univ,Fintype.card_fin,mul_one] at b
  exact ⟨k,u,b,fun i => h i (mem_univ i)⟩

theorem termCost (hx : Ready c s x) (hy : Ready c s y) (p : Fin n × Fin n) :
    Compute c s n (fun z => if c.coord (x z) p.1 && c.coord (y z) p.2
      then c.basis p.1 * c.basis p.2 else 0) := by
  obtain ⟨k,u,b,h⟩ := parallel (s:=s) (a:=1) univ
    (fun i z => c.coord (if c.coord (x z) p.1 && c.coord (y z) p.2
      then c.basis p.1 * c.basis p.2 else 0) i) (by
      intro i _ l t a blk
      exact gate (blk.keep (hx p.1)) (blk.keep (hy p.2))
        (fun r s => c.coord (if r && s then c.basis p.1 * c.basis p.2 else 0) i))
  rw [card_univ,Fintype.card_fin,mul_one] at b
  exact ⟨k,u,b,fun i => h i (mem_univ i)⟩

theorem sumCost {I : Type} (A : Finset I) (f : I → Data m F) (k : ℕ)
    (plan : ∀ i ∈ A, ∀ {l} {u : Env m l} {a}, Block s u a → Compute c u k (f i)) :
    Compute c s (A.card*(k+n)) (fun z => ∑ i ∈ A, f i z) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨_,s,by simpa using Block.refl s,?_⟩
    intro i
    simp only [sum_empty]
    exact Has.const s _
  | @insert i A hi ih =>
    obtain ⟨_,t,b,h⟩ := ih (fun j hj => plan j (mem_insert_of_mem hj))
    obtain ⟨_,u,r,w⟩ := plan i (mem_insert_self _ _) b
    obtain ⟨_,v,k',p⟩ := addCost w (h.keep r)
    simp only [sum_insert hi,card_insert_of_notMem hi,Nat.succ_mul]
    exact ⟨_,v,b.thenBlock (r.thenBlock k'),p⟩

def mulBudget (n : ℕ) := n*n*(n+n)

theorem mulCost (hx : Ready c s x) (hy : Ready c s y) :
    Compute c s (mulBudget n) (fun z => x z * y z) := by
  have h := sumCost (s:=s) (c:=c) univ (fun (p : Fin n × Fin n) z =>
    if c.coord (x z) p.1 && c.coord (y z) p.2 then c.basis p.1 * c.basis p.2 else 0)
    n (fun p _ _ _ _ blk => termCost (hx.keep blk) (hy.keep blk) p)
  simp only [card_univ,Fintype.card_prod,Fintype.card_fin] at h
  have eq := funext (fun z => c.product (x z) (y z))
  rw [eq]
  exact h

def evalBudget (n t : ℕ) := t*(mulBudget n + n)

/-- One multiplication and one sum per coefficient, sharing the intermediate
field element on wires rather than duplicating its computation. -/
theorem horner {t : ℕ} (p : Fin t → Data m F)
    (hx : Ready c s x) (hp : ∀ i, Ready c s (p i)) :
    Compute c s (evalBudget n t) (fun z => eval (fun i => p i z) (x z)) := by
  induction t with
  | zero =>
    refine ⟨_,s,by simpa [evalBudget] using Block.refl s,?_⟩
    intro i
    exact Has.const s (c.coord 0 i)
  | succ t ih =>
    obtain ⟨_,u,b,h⟩ := ih (fun i => p i.succ) (fun i => hp i.succ)
    obtain ⟨_,v,a,g⟩ := mulCost (hx.keep b) h
    obtain ⟨_,w,k,f⟩ := addCost ((hp 0).keep (b.thenBlock a)) g
    rw [evalBudget,Nat.succ_mul]
    exact ⟨_,w,b.thenBlock (a.thenBlock k),f⟩

end
end Research.Query.Poly
#print axioms Research.Query.Poly.addCost
#print axioms Research.Query.Poly.mulCost
#print axioms Research.Query.Poly.horner
