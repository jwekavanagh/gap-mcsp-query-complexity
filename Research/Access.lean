import Research.Model
namespace Research.Query
open Research.ResponseInfo.Probe Research.B2 Finset
noncomputable section
variable {n : ℕ}

def raw (i : Address n) (x : Table n) := x i

def before (q : ℕ) (t : Tree n) (x : Table n) :=
  if (run x t).2 ≤ q then (run x t).1 else false

theorem pad {f : Table n → Bool} {h d} (p : Reads raw d h f) :
    Reads raw (d+1) h f := by
  induction p with
  | stop => exact .stop _ _ _
  | fork fresh _ _ l r => exact .fork fresh l r

/-- Eliminate repeated reads, preserving the original deadline. -/
theorem cache (t : Tree n) (q : ℕ) (seen : List (Address n)) (mem : Table n) :
    ∃ f, Reads raw q seen f ∧
      ∀ x : Table n, (∀ i ∈ seen, x i = mem i) → f x = before q t x := by
  classical
  induction t generalizing q seen mem with
  | leaf b => exact ⟨_, .stop q seen b, fun x _ => by simp [before,run]⟩
  | read i l r left right =>
    cases q with
    | zero => exact ⟨_, .stop 0 seen false, fun x _ => by simp [before,run]⟩
    | succ q =>
      by_cases hi : i ∈ seen
      · cases h : mem i with
        | false =>
          obtain ⟨f,p,e⟩ := left q seen mem
          exact ⟨f, pad p, fun x hx => by rw [e x hx]; simp [before,run,hx i hi,h]⟩
        | true =>
          obtain ⟨f,p,e⟩ := right q seen mem
          exact ⟨f, pad p, fun x hx => by rw [e x hx]; simp [before,run,hx i hi,h]⟩
      · obtain ⟨f,p,e⟩ := left q (i::seen) (fun j => if j = i then false else mem j)
        obtain ⟨g,s,u⟩ := right q (i::seen) (fun j => if j = i then true else mem j)
        refine ⟨_, .fork hi p s, ?_⟩
        intro x hx
        have old : ∀ j ∈ seen, j ≠ i := fun j hj eq => hi (eq ▸ hj)
        cases h : x i with
        | false =>
          have z := e x (by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · simp [h]
            · rw [ite_eq_right (old j hj),hx j hj])
          simp [raw,h,before,run] at z ⊢
          exact z
        | true =>
          have z := u x (by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj
            · simp [h]
            · rw [ite_eq_right (old j hj),hx j hj])
          simp [raw,h,before,run] at z ⊢
          exact z

theorem early_reads (t : Tree n) (q : ℕ) : Reads raw q [] (before q t) := by
  obtain ⟨f,h,e⟩ := cache t q [] (fun _ => false)
  have eq : f = before q t := funext fun x => e x (by simp)
  exact eq ▸ h

open Classical in
def test (L : ℕ) (s : List (Address n)) (bs : List Bool) : Bool :=
  decide (∃ c : Circuit n, c.cost ≤ L ∧ s.map c.eval = bs)

def sampler (L : ℕ) (s : List (Address n)) := fixed s (test L s)

theorem sampler_spec (L : ℕ) (s : List (Address n)) (x : Table n) :
    (run x (sampler L s)).2 = s.length ∧
    ((run x (sampler L s)).1 = true ↔
      ∃ c : Circuit n, c.cost ≤ L ∧ s.map c.eval = s.map x) := by
  classical
  simp [sampler,fixed_run,test]

theorem perfect (L : ℕ) (s : List (Address n)) (x : Table n) (yes : Yes L x) :
    accept (sampler L s) x = 1 := by
  obtain ⟨c,eq,le⟩ := yes
  exact ite_eq_left ((sampler_spec L s x).2.mpr ⟨c,le,by rw [eq]⟩)

/-- The conditional probability of a consistent sample is bounded by twice
the unconditioned probability whenever the retained mass is at least half. -/
theorem conditioned {X : Type} (P : Law X) (s : X → List (Address n))
    (L cap : ℕ) (x : Table n) (ε : ℝ)
    (ret : 1/2 ≤ avg P (fun i => if (s i).length ≤ cap then 1 else 0))
    (small : avg P (fun i => accept (sampler L (s i)) x) ≤ ε) :
    avg P (fun i => if (s i).length ≤ cap then accept (sampler L (s i)) x else 0) /
       avg P (fun i => if (s i).length ≤ cap then 1 else 0) ≤ 2*ε := by
  have h : 0 ≤ ε := by
    refine le_trans (le_of_eq (const P 0).symm) (le_trans (mono P ?_) small)
    intro i _
    unfold accept
    split <;> norm_num
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ret)).mpr
  refine le_trans (le_trans (mono P ?_) small) ?_
  · intro i _
    split
    · exact le_rfl
    · unfold accept
      split <;> norm_num
  · have m := mul_le_mul_of_nonneg_left ret h
    linarith

end
end Research.Query
#print axioms Research.Query.early_reads
#print axioms Research.Query.sampler_spec
#print axioms Research.Query.perfect
#print axioms Research.Query.conditioned


