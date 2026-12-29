import Research.Mix

namespace Research.Query
open B2 Finset Research.ResponseInfo.Probe
noncomputable section
variable {n : ℕ} {R C B : Type} [DecidableEq B] [DecidableEq C]
  [Fintype B] [Fintype C] [Fintype R] [DecidableEq R] [Nonempty C]

def over (e : Address n ≃ R × C) (v : ℕ) (l : List (Address n)) (h : R → B) :=
  decide (∃ j, v < (used e h j l).length)

def hidden (e : Address n ≃ R × C) (H : Law (R → B)) (P : Law (R → C)) :=
  bind H fun h => push (mix h P univ.toList) (oneHot e)

def reference (e : Address n ≃ R × C) := push (fair (R → C)) (oneHot e)

def penalty (B C : Type) [Fintype B] [Fintype C] (v t : ℕ) : ℝ :=
  Fintype.card B * ((v.choose t : ℝ) * 2^t * ((Fintype.card C : ℝ)⁻¹)^t)

theorem hidden_support (e : Address n ≃ R × C) (H : Law (R → B)) (P : Law (R → C))
    (x : Table n) (hx : x ∈ (hidden e H P).support) :
    ∃ h ∈ H.support, ∃ store : B → R → C,
      (∀ j, store j ∈ P.support) ∧ x = oneHot e (fun i => store (h i) i) := by
  obtain ⟨h,hh,hy⟩ := support_bind _ _ _ hx
  obtain ⟨y,hp,rfl⟩ := support_push _ _ _ hy
  have sel := fun j => mix_support h P univ.toList y hp j (by simp)
  choose store good eq using sel
  exact ⟨h,hh,store,good,congrArg (oneHot e) (funext fun i => eq (h i) i rfl)⟩

private theorem either (a b : Bool) :
    ((if b then 1 else 0 : ℝ) ≤ if a || b then 1 else 0) ∧
    ((if a || b then 1 else 0 : ℝ) ≤ (if b then 1 else 0) + (if a then 1 else 0)) := by
  cases a <;> cases b <;> norm_num

/-- Mark every overflow as accepting. Only the reference overflow probability
enters the upper bound on early YES acceptance. -/
theorem hidden_test (e : Address n ≃ R × C) (H : Law (R → B)) {P : Law (R → C)}
    {t v q : ℕ} (uni : Twise P t) (bad : ℝ)
    (small : ∀ l : List (Address n), l.Nodup → l.length ≤ q → prob H (over e v l) ≤ bad)
    {f : Table n → Bool} (tr : Reads raw q [] f) :
    prob (hidden e H P) f ≤ prob (reference e) f + bad + penalty B C v t := by
  obtain ⟨path,ok,sim⟩ := simulate (B:=B) e tr (by simp)
  let finish := fun (h : R → B) (l : List (Address n)) (b : Bool) => over e v l h || b
  let G := fun h (x : R → C) => finish h (path (oneHot e x)) (f (oneHot e x))
  let g := fun x => f (oneHot e x)
  have per : ∀ h : R → B, prob (mix h P univ.toList) g ≤
      prob (fair _) (G h) + penalty B C v t := by
    intro h
    have view : ∀ j, ∀ x : R → C, Reads probe v [] (fun y => G h (replaceBucket h j x y)) := by
      intro j x
      have a := sim h j x v (finish h) true (by
        intro l b hit
        have o : over e v l h = true := decide_eq_true (show ∃ k, v < (used e h k l).length from ⟨j,hit⟩)
        simp [finish,o])
      simpa only [used,List.map_nil,List.filter_nil,List.length_nil,Nat.sub_zero] using a
    have b := hybrid h uni univ.toList (nodup_toList _) (G h) view
    rw [length_toList,card_univ] at b
    refine le_trans ?_ b
    change prob _ _ ≤ prob _ _
    apply mono
    intro x _
    simp only [G,g,finish]
    exact (either _ _).1
  have lhs : prob (hidden e H P) f = avg H (fun h => prob (mix h P univ.toList) g) := by
    simp only [hidden,prob,avg_bind,avg_push,g]
  rw [lhs]
  refine le_trans (avg_le H _ _ _ (fun h _ => per h)) (add_le_add ?_ le_rfl)
  change avg H (fun h => avg (fair (R → C)) (fun x => if G h x then 1 else 0)) ≤ _
  rw [commute H (fair _) (fun h x => if G h x then 1 else 0),reference,prob_push]
  refine avg_le (fair (R → C)) _ (fun x => if f (oneHot e x) then 1 else 0) bad ?_
  intro x _
  have bound := small (path (oneHot e x)) (ok _).1 (by simpa using (ok (oneHot e x)).2.1)
  refine le_trans (b := avg H (fun h =>
      (if f (oneHot e x) then (1:ℝ) else 0) +
      (if over e v (path (oneHot e x)) h then 1 else 0))) ?_ ?_
  · apply mono
    intro h _
    simp only [G,finish]
    exact (either _ _).2
  · rw [avg_add H (fun _ => if f (oneHot e x) then 1 else 0)
      (fun h => if over e v (path (oneHot e x)) h then 1 else 0),const]
    exact add_le_add le_rfl bound

end
end Research.Query
#print axioms Research.Query.hidden_support
#print axioms Research.Query.hidden_test
