import Research.Split
import Research.Lower

namespace Research.Query.Poly
open B2 Finset
noncomputable section
variable {n d l b r h k t : ℕ} {F : Type} [Field F]

def yesBudget (n l h k t : ℕ) :=
  evalBudget n t + lookupBudget h k (t*n) + evalBudget n t + l*2

/-- The same row name feeds both polynomials. All coefficient wires of
the second polynomial are selected together by a packed lookup bank. -/
theorem generateCost (c : Coding n F) (u : Cut n d l) (a : Cut n b r)
    (w : Cut b h k) (p : Fin t → F) (store : Address h × Address k → Fin t → F) :
    MCSP (oneHot (splitAt u) (fun i =>
      generate (rowName c u) (column c u)
        (store (generate (rowName c u) (packed c a w) p i)) i))
      (yesBudget n l h k t) := by
  let name := fun z => rowName c u (splitAt u z).1
  have ready : Ready c (fun z => z) name := rowReady c u
  obtain ⟨_,s,H,bits⟩ := horner (fun i _ => p i) ready (fun i j => Has.const _ _)
  have key : OnWires s (fun z => c.coord (eval p (name z))) := bits
  let pick := fun z => generate (rowName c u) (packed c a w) p (splitAt u z).1
  have hi : OnWires s (fun z => (pick z).1) := leftWires w (leftWires a key)
  have lo : OnWires s (fun z => (pick z).2) := rightWires w (leftWires a key)
  obtain ⟨_,v,M,coeff⟩ := packedLookup hi lo
    (fun idx (ij : Fin t × Fin n) => c.coord (store idx ij.1) ij.2)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at M
  let selected := fun i z => store (pick z) i
  have sel : ∀ i, Ready c v (selected i) := fun i j => coeff (i,j)
  obtain ⟨_,out,T,label⟩ := horner selected (ready.keep (H.thenBlock M)) sel
  have xb : OnWires out (fun z => c.coord (eval (store (pick z)) (name z))) := label
  have old := (H.thenBlock M).thenBlock T
  have test := compareCost ((rightWires u (inputReady n)).keep old) (rightWires u xb)
  exact (old.finish test).realize

variable [Fintype F]
theorem supported (c : Coding n F) (u : Cut n d l) (a : Cut n b r) (w : Cut b h k)
    (hash : Address d → Address h × Address k)
    (hash_ok : hash ∈ (push (fair (Fin t → F)) (generate (rowName c u) (packed c a w))).support)
    (store : Address h × Address k → Address d → Address l)
    (labels : ∀ i, store i ∈ (push (fair (Fin t → F)) (generate (rowName c u) (column c u))).support)
    {L : ℕ} (budget : yesBudget n l h k t ≤ L) :
    MCSP (oneHot (splitAt u) (fun i => store (hash i) i)) L := by
  obtain ⟨p,_,rfl⟩ := support_push _ _ _ hash_ok
  have coeff := fun i => support_push _ _ _ (labels i)
  choose s _ eq using coeff
  simp only [← eq]
  obtain ⟨g,hg,cost⟩ := generateCost c u a w p s
  exact ⟨g,hg,cost.trans budget⟩

theorem lower (c : Coding n F) (u : Cut n d l) (a : Cut n b r) (w : Cut b h k)
    {j q v L U : ℕ} (hj : 0 < j) (lim : j ≤ t)
    (light : 4*q ≤ j * (2^h*2^k) * 2^l)
    (high : (j+j) * 2^l ≤ v+1)
    (room : programs n U < (2^l)^(2^d))
    (budget : yesBudget n l h k t ≤ L)
    (A : Law (Tree n)) (ε : ℝ) (correct : Correct A L U ε) :
    ∃ x, Yes L x ∧
      (q:ℝ) * (1-2*ε-((programs n U:ℝ)/(((2:ℝ)^l)^(2^d))
        + ((2:ℝ)^h*2^k) * (1/4:ℝ)^j +
        ((2:ℝ)^h*2^k)*((v.choose t : ℝ)*2^t*(((2:ℝ)^l)⁻¹)^t))) ≤ avg A (fun T => cost T x) := by
  have result := finite_lower (q:=q) (v:=v) (splitAt u)
    (independent (rowName c u) (packed c a w) t)
    (independent (rowName c u) (column c u) t) hj lim
    (by simpa [Address] using light) (by simpa [Address] using high)
    (by simpa [Address] using room)
    (fun hash ok store hh => supported c u a w hash ok store hh budget) A ε correct
  simpa [penalty,Address] using result
end
end Research.Query.Poly
#print axioms Research.Query.Poly.generateCost
#print axioms Research.Query.Poly.supported
#print axioms Research.Query.Poly.lower
