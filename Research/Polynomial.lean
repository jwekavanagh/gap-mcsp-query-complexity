import Research.Uniform
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

namespace Research.Query.Poly
noncomputable section
variable {F : Type} [Field F]

def eval : {t : ℕ} → (Fin t → F) → F → F
  | 0, _, _ => 0
  | t+1, p, z => p 0 + z * eval (t:=t) (fun i => p i.succ) z

theorem cons_eval {t : ℕ} (a : F) (p : Fin t → F) (z : F) :
    eval (Fin.cons a p) z = a + z * eval p z := by
  simp [eval]

theorem eval_linear {t : ℕ} (p q : Fin t → F) (a z : F) :
    eval (fun i => p i + a * q i) z = eval p z + a * eval q z := by
  induction t with
  | zero => simp [eval]
  | succ t ih =>
    simp only [eval]
    rw [ih (fun i => p i.succ) (fun i => q i.succ)]
    ring

theorem extend {t : ℕ} (p : Fin t → F) :
    ∃ q : Fin (t+1) → F, ∀ z, eval q z = eval p z := by
  induction t with
  | zero => exact ⟨fun _ => 0, fun z => by simp [eval]⟩
  | succ t ih =>
    obtain ⟨q,h⟩ := ih (fun i => p i.succ)
    exact ⟨Fin.cons (p 0) q,fun z => by rw [cons_eval,h];rfl⟩

theorem factor {t : ℕ} (p : Fin t → F) (a : F) :
    ∃ q : Fin (t+1) → F, ∀ z, eval q z = (z-a)*eval p z := by
  obtain ⟨s,h⟩ := extend p
  refine ⟨fun i => (Fin.cons (0:F) p : Fin (t+1) → F) i + (-a)*s i,fun z => ?_⟩
  rw [eval_linear,cons_eval,h]
  ring

theorem isolate {t : ℕ} (l : List F) (z : F) (small : l.length < t) (fresh : z ∉ l) :
    ∃ p : Fin t → F, eval p z ≠ 0 ∧ ∀ x ∈ l, eval p x = 0 := by
  induction l generalizing t with
  | nil =>
    cases t with
    | zero => omega
    | succ t =>
      have hz : ∀ k : ℕ, eval (fun _ : Fin k => (0:F)) z = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => rw [eval,ih,mul_zero,add_zero]
      exact ⟨Fin.cons (1:F) (fun _ : Fin t => 0),by rw [cons_eval,hz];simp,by simp⟩
  | cons a l ih =>
    rw [List.mem_cons,not_or] at fresh
    rw [List.length_cons] at small
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨p,hp,zero⟩ := ih (t:=t) (by omega) fresh.2
      obtain ⟨q,hq⟩ := factor p a
      refine ⟨q,by rw [hq];exact mul_ne_zero (sub_ne_zero.mpr fresh.1) hp,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · simp [hq]
      · simp [hq,zero x hx]

variable {C D R : Type} [DecidableEq C]
def relabel (split : F ≃ C × D) (a b : C) (x : F) :=
  split.symm (Equiv.swap a b (split x).1,(split x).2)

omit [Field F] in
theorem twice (split : F ≃ C × D) (a b : C) (x : F) :
    relabel split a b (relabel split a b x) = x := by simp [relabel]

/-- Translate the coefficient vector along a polynomial vanishing on the
protected rows. The translation depends only on its value at the new row. -/
theorem permute {t : ℕ} (p : Fin t → F) (z : F) (hp : eval p z ≠ 0)
    (split : F ≃ C × D) (a b : C) :
    ∃ e : (Fin t → F) ≃ (Fin t → F),
      (∀ x, eval (e x) z = relabel split a b (eval x z)) ∧
      (∀ x y, eval p y = 0 → eval (e x) y = eval x y) := by
  let change := fun x : Fin t → F => (relabel split a b (eval x z) - eval x z) / eval p z
  let move := fun (x : Fin t → F) (i : Fin t) => x i + change x * p i
  have val : ∀ x, eval (move x) z = relabel split a b (eval x z) := by
    intro x
    unfold move change
    rw [eval_linear,div_mul_cancel₀ _ hp]
    ring
  have inv : ∀ x, move (move x) = x := by
    intro x
    have neg : change (move x) = -change x := by
      unfold change
      rw [val,twice,← neg_div,neg_sub]
    funext i
    change move x i + change (move x) * p i = x i
    rw [neg]
    unfold move
    ring
  refine ⟨⟨move,move,inv,inv⟩,val,?_⟩
  intro x y hy
  change eval (fun i => x i + change x * p i) y = eval x y
  rw [eval_linear,hy,mul_zero,add_zero]

def generate (name : R ↪ F) (split : F ≃ C × D) {t : ℕ} (p : Fin t → F) (i : R) :=
  (split (eval p (name i))).1

theorem change_one (name : R ↪ F) (split : F ≃ C × D) (t : ℕ) :
    CanChange (generate name split (t:=t)) t := by
  intro l small i fresh a b
  have h : name i ∉ l.map name := by
    intro bad
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp bad
    exact fresh (name.injective eq ▸ hj)
  obtain ⟨p,hp,zero⟩ := isolate (t:=t) (l.map name) (name i) (by simpa) h
  obtain ⟨e,val,fix⟩ := permute p (name i) hp split a b
  refine ⟨e,fun x => ?_,fun x j hj => ?_⟩
  · simp [generate,val,relabel]
  · simp only [generate,fix x _ (zero _ (List.mem_map_of_mem hj))]

theorem independent [Fintype F] [Fintype C] [Nonempty C]
    (name : R ↪ F) (split : F ≃ C × D) (t : ℕ) :
    Twise (push (fair (Fin t → F)) (generate name split)) t :=
  uniform_of_change _ t (change_one name split t)

end
end Research.Query.Poly
#print axioms Research.Query.Poly.eval_linear
#print axioms Research.Query.Poly.isolate
#print axioms Research.Query.Poly.permute
#print axioms Research.Query.Poly.independent
