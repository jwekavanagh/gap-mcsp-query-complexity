import Research.Access
import Research.Uniform
import Research.Count

namespace Research.Query
open Research.ResponseInfo.Probe B2
variable {n : ℕ} {R C B : Type} [DecidableEq B] [DecidableEq C]

def used (e : Address n ≃ R × C) (h : R → B) (j : B) (l : List (Address n)) :=
  (l.map e).filter fun p => h p.1 = j

def replaceBucket (h : R → B) (j : B) (outside inside : R → C) (r : R) :=
  if h r = j then inside r else outside r

omit [DecidableEq C] in
theorem used_grows (e : Address n ≃ R × C) (h : R → B) (j : B)
    {l s : List (Address n)} (he : ∃ a, l = a ++ s) :
    (used e h j s).length ≤ (used e h j l).length := by
  obtain ⟨a,rfl⟩ := he
  simp [used]

/-- Extract a path before choosing the hidden partition. Once the outside labels
are fixed, an event constant on overflow is an inside test of bounded depth. -/
theorem simulate (e : Address n ≃ R × C) {d seen f}
    (tr : Reads raw d seen f) (nd : seen.Nodup) :
    ∃ path : Table n → List (Address n),
    (∀ x, (path x).Nodup ∧ (path x).length ≤ seen.length+d ∧ ∃ a, path x = a ++ seen) ∧
    ∀ (h : R → B) (j : B) (out : R → C) (v : ℕ)
      (finish : List (Address n) → Bool → Bool) (z : Bool),
      (∀ l b, v < (used e h j l).length → finish l b = z) →
      Reads probe (v - (used e h j seen).length) (used e h j seen)
        (fun x => let y := oneHot e (replaceBucket h j out x)
                  finish (path y) (f y)) := by
  induction tr with
  | stop d seen b =>
    refine ⟨fun _ => seen,fun x => ⟨nd,by simp,[],rfl⟩,?_⟩
    intro h j out v finish z _
    exact .stop _ _ (finish seen b)
  | @fork d seen i f g fresh _ _ left right =>
    have nd' := List.nodup_cons.mpr ⟨fresh,nd⟩
    obtain ⟨l,hl,sl⟩ := left nd'
    obtain ⟨r,hr,sr⟩ := right nd'
    let path := fun x : Table n => if raw i x then r x else l x
    refine ⟨path,?_,?_⟩
    · intro x
      have both : (path x).Nodup ∧ (path x).length ≤ (i::seen).length+d ∧
          ∃ a, path x = a ++ (i::seen) := by
        unfold path
        split <;> [exact hr x;exact hl x]
      obtain ⟨ok,len,a,eq⟩ := both
      rw [List.length_cons] at len
      exact ⟨ok,by omega,a++[i],by rw [eq,List.append_assoc]; rfl⟩
    intro h j out v finish z force
    have L := sl h j out v finish z force
    have H := sr h j out v finish z force
    let y := fun x : R → C => oneHot e (replaceBucket h j out x)
    change Reads probe _ _ (fun x => finish (path (y x))
      (if raw i (y x) then g (y x) else f (y x)))
    by_cases a : h (e i).1 = j
    · have cons : used e h j (i::seen) = e i :: used e h j seen := by simp [used,a]
      have ask : ∀ x, raw i (y x) = probe (e i) x := by
        intro x
        simp [raw,y,oneHot,replaceBucket,a,probe]
      by_cases budget : (used e h j seen).length < v
      · have ne : e i ∉ used e h j seen := by
          intro mem
          obtain ⟨u,hu,eq⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
          exact fresh (e.injective eq ▸ hu)
        rw [cons,List.length_cons] at L H
        let k := v - ((used e h j seen).length + 1)
        have t : Reads probe (k+1) (used e h j seen)
            (fun x => if probe (e i) x then finish (r (y x)) (g (y x))
                        else finish (l (y x)) (f (y x))) := .fork ne L H
        rw [show v - (used e h j seen).length = k+1 by unfold k;omega]
        refine Eq.mp (congrArg (Reads probe (k+1) (used e h j seen)) ?_) t
        funext x
        unfold path
        rw [ask]
        split <;> rfl
      · have saturated : ∀ x, v < (used e h j (path x)).length := by
          intro x
          have ex : ∃ u, path x = u ++ (i::seen) := by
            unfold path
            split <;> [exact (hr x).2.2;exact (hl x).2.2]
          have step := used_grows e h j ex
          rw [cons,List.length_cons] at step
          omega
        have eq : (fun x => finish (path (y x))
            (if raw i (y x) then g (y x) else f (y x))) = fun _ => z :=
          funext fun x => force _ _ (saturated (y x))
        rw [eq]
        exact .stop _ _ _
    · have unchanged : used e h j (i::seen) = used e h j seen := by simp [used,a]
      rw [unchanged] at L H
      have ask : ∀ x, raw i (y x) = probe (e i) out := by
        intro x
        simp [raw,y,oneHot,replaceBucket,a,probe]
      cases b : probe (e i) out
      · simp only [path,ask,b,Bool.false_eq_true,↓reduceIte]
        exact L
      · simp only [path,ask,b,↓reduceIte]
        exact H

end Research.Query
#print axioms Research.Query.simulate

