import Research.Foundations.B2
import Mathlib.Data.Fintype.BigOperators

namespace Research.B2
open Finset
variable {n m k l a b : ℕ}

abbrev Env (n m : ℕ) := (Fin n → Bool) → Fin m → Bool

def Has (s : Env n m) (f : Table n) := ∃ w : Wire m, ∀ x, w.eval (s x) = f x

theorem Has.const (s : Env n m) (z : Bool) : Has s (fun _ => z) :=
  ⟨.const z,fun _ => rfl⟩

/-- A block of gates preserves old wires and compiles every possible continuation. -/
structure Block (s : Env n m) (t : Env n k) (a : ℕ) : Prop where
  keep : ∀ {f}, Has s f → Has t f
  emit : ∀ c : Circuit k, ∃ d : Circuit m, d.cost ≤ a + c.cost ∧
    ∀ x, d.eval (s x) = c.eval (t x)

theorem Block.refl (s : Env n m) : Block s s 0 :=
  ⟨fun h => h,fun c => ⟨c,by simp,fun _ => rfl⟩⟩

variable {s : Env n m} {t : Env n k} {u : Env n l}

theorem Block.weaken (h : Block s t a) (le : a ≤ b) : Block s t b := by
  refine ⟨h.keep,fun c => ?_⟩
  obtain ⟨d,w,e⟩ := h.emit c
  exact ⟨d,by omega,e⟩

theorem Block.thenBlock (h : Block s t a) (g : Block t u b) : Block s u (a+b) := by
  refine ⟨fun f => g.keep (h.keep f),fun c => ?_⟩
  obtain ⟨d,hd,ed⟩ := g.emit c
  obtain ⟨z,hz,ez⟩ := h.emit d
  exact ⟨z,by omega,fun x => (ez x).trans (ed x)⟩

def Make (s : Env n m) (a : ℕ) (f : Table n) :=
  ∃ k, ∃ t : Env n k, Block s t a ∧ Has t f

theorem Has.free {f : Table n} (h : Has s f) (a : ℕ) : Make s a f :=
  ⟨_,s,(Block.refl s).weaken (Nat.zero_le _),h⟩

theorem Make.weaken {f : Table n} (h : Make s a f) (le : a ≤ b) : Make s b f := by
  obtain ⟨k,t,w,e⟩ := h
  exact ⟨k,t,w.weaken le,e⟩

theorem Block.finish {f : Table n} (h : Block s t a) (g : Make t b f) : Make s (a+b) f := by
  obtain ⟨l,u,w,e⟩ := g
  exact ⟨l,u,h.thenBlock w,e⟩

theorem Make.realize {f : Table n} (h : Make (n:=n) (fun x => x) a f) : MCSP f a := by
  obtain ⟨k,t,b,w,e⟩ := h
  obtain ⟨c,hc,eq⟩ := b.emit (.output w)
  exact ⟨c,funext (fun x => (eq x).trans (e x)),by simpa [Circuit.cost] using hc⟩

theorem gate {f g : Table n} (hf : Has s f) (hg : Has s g) (op : Gate) :
    Make s 1 (fun x => op (f x) (g x)) := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨w,hw⟩ := hg
  let t : Env n (m+1) := fun x => Fin.cases (op (f x) (g x)) (s x)
  refine ⟨_,t,⟨?_,?_⟩,.input 0,fun x => rfl⟩
  · rintro z ⟨i,hi⟩
    exact ⟨i.lift,fun x => (Wire.eval_lift i _ (s x)).trans (hi x)⟩
  · intro c
    refine ⟨.gate op v w c,by simp [Circuit.cost, Nat.add_comm],fun x => ?_⟩
    simp only [Circuit.eval,hv,hw,t]

theorem parallel {I : Type} (A : Finset I) (f : I → Table n)
    (plan : ∀ i ∈ A, ∀ {l} {u : Env n l} {c}, Block s u c → Make u a (f i)) :
    ∃ k, ∃ t : Env n k, Block s t (A.card*a) ∧ ∀ i ∈ A, Has t (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨_,s,by simpa using Block.refl s,by simp⟩
  | @insert i A hi ih =>
    obtain ⟨k,t,b,h⟩ := ih (fun j hj => plan j (mem_insert_of_mem hj))
    obtain ⟨l,u,c,v⟩ := plan i (mem_insert_self _ _) b
    rw [card_insert_of_notMem hi,Nat.succ_mul]
    refine ⟨_,u,b.thenBlock c,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|mem
    · exact v
    · exact c.keep (h j mem)

theorem select {z f g : Table n} (hz : Has s z) (hf : Has s f) (hg : Has s g) :
    Make s 3 (fun x => if z x then f x else g x) := by
  obtain ⟨_,t,b,v⟩ := gate hz hf Bool.and
  obtain ⟨_,u,c,w⟩ := gate (b.keep hz) (b.keep hg) (fun a v => !a && v)
  have k := (b.thenBlock c).finish (gate (c.keep v) w Bool.or)
  have eq : (fun x => (z x && f x) || (!z x && g x)) = (fun x => if z x then f x else g x) := by
    funext x
    cases z x <;> simp
  rw [eq] at k
  exact k

end Research.B2
#print axioms Research.B2.Block.thenBlock
#print axioms Research.B2.Make.realize
#print axioms Research.B2.parallel
#print axioms Research.B2.select
