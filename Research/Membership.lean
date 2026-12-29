import Research.Physical
import Research.Rounds

namespace Research.Query
open B2 Finset
noncomputable section
variable {n h k d l t L M : ℕ} {J I : Type} [DecidableEq I]

def memberBit (u : Address n → J × I) (f : J → I) : Table n :=
  fun z => decide (f (u z).1 = (u z).2)

def sampleList (u : Address n → J × I) (f : J → I) :=
  (univ.filter fun z => memberBit u f z).toList

theorem fit_pair (u : Address n → J × I) (f : J → I) (x : Table n)
    (cheap : MCSP (memberBit u f) M)
    (yes : (run x (sampler L (sampleList u f))).1) :
    ∃ y, fits x M L (memberBit u f,y) := by
  obtain ⟨c,hc,eq⟩ := (sampler_spec L _ x).2.mp yes
  refine ⟨c.eval,⟨cheap,c,rfl,hc⟩,?_⟩
  intro z hz
  have mem : z ∈ sampleList u f := by simpa [sampleList] using hz
  exact List.map_inj_left.mp eq z mem

namespace Poly
variable {F : Type} [Field F]

def sampleBudget (n h k t : ℕ) := evalBudget n t + k*treeBudget h + k*2

theorem membership (c : Coding n F) (a : Cut n d l) (w : Cut d h k)
    (p : Fin t → F) (f : Address h → Address k) :
    MCSP (memberBit (generate c.coord.symm.toEmbedding (packed c a w) p) f)
      (sampleBudget n h k t) := by
  have ready : Ready c (fun z => z) c.coord.symm := by
    intro i
    simpa using inputReady n i
  obtain ⟨_,s,H,bits⟩ := horner (fun i _ => p i) ready (fun i j => Has.const _ _)
  have key : OnWires s (fun z => c.coord (eval p (c.coord.symm z))) := bits
  let u := generate c.coord.symm.toEmbedding (packed c a w) p
  have hi : OnWires s (fun z => (u z).1) := leftWires w (leftWires a key)
  have lo : OnWires s (fun z => (u z).2) := rightWires w (leftWires a key)
  obtain ⟨_,v,T,out⟩ := parallel (s:=s) (a:=treeBudget h) univ
    (fun i : Fin k => fun z => f (u z).1 i)
    (fun i _ _ _ _ B => lookup (hi.keep B) (fun j _ => f j i) (fun _ => Has.const _ _))
  rw [card_univ,Fintype.card_fin] at T
  have selected : OnWires v (fun z => f (u z).1) := fun i => out i (mem_univ i)
  exact ((H.thenBlock T).finish (compareCost selected (lo.keep T))).realize

end Poly
end
end Research.Query
#print axioms Research.Query.Poly.membership
#print axioms Research.Query.fit_pair
