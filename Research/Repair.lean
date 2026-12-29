import Research.Concentration
import Research.Cells

namespace Research.Query
open Finset Research.Directed
noncomputable section

theorem minimizing {X : Type} (f : X → ℕ) (G : X → Bool) (h : ∃ x, G x) :
    ∃ x, G x ∧ ∀ y, G y → f x ≤ f y := by
  classical
  have a : ∃ n, ∃ x, G x ∧ f x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,e⟩ := Nat.find_spec a
  exact ⟨x,hx,fun y hy => e.trans_le (Nat.find_min' a ⟨y,hy,rfl⟩)⟩

variable {J I : Type} [Fintype J] [DecidableEq J] [Fintype I] [Nonempty I] [DecidableEq I]

omit [Fintype I] [Nonempty I] in
theorem charge_bound (w : J → I → ℕ) (M : ℕ) (cap : ∀ j i, w j i ≤ M)
    (j : J) (x y z : J → I) (same : ∀ i, i ≠ j → x i = y i) :
    charge w x z ≤ charge w y z + M := by
  unfold charge
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i =>
    if y i = z i then 0 else w i (y i)) (mem_univ j)]
  have eq : (∑ i ∈ univ.erase j, if x i = z i then 0 else w i (x i)) =
      ∑ i ∈ univ.erase j, if y i = z i then 0 else w i (y i) :=
    sum_congr rfl fun i hi => by rw [same i (mem_erase.mp hi).1]
  rw [eq]
  have := cap j (x j)
  split_ifs <;> omega

omit [DecidableEq I] in
theorem shifts (p : I → I ≃ I) (f : (J → I) → ℕ) :
    ∃ x : J → I, ((∑ i, f (p i ∘ x) : ℕ) : ℝ) ≤
      Fintype.card I * avg (fair _) (fun y => (f y : ℝ)) := by
  obtain ⟨x,_,low⟩ := minimizing (fun x : J → I => ∑ i, f (p i ∘ x))
    (fun _ => true) ⟨Classical.arbitrary _,rfl⟩
  refine ⟨x,?_⟩
  let F := fun y : J → I => (f y : ℝ)
  have inv (i : I) : avg (fair _) (fun y => F (p i ∘ y)) = avg (fair _) F := by
    let e : (J → I) ≃ (J → I) := ⟨fun y => p i ∘ y,fun y => (p i).symm ∘ y,
      fun y => by funext j;simp,fun y => by funext j;simp⟩
    exact Equiv.sum_comp e (fun y => (Fintype.card (J → I) : ℝ)⁻¹ * F y)
  calc
    _ = avg (fair (J → I)) (fun _ => ((∑ i, f (p i ∘ x) : ℕ) : ℝ)) := (const _ _).symm
    _ ≤ avg (fair (J → I)) (fun y => ∑ i, F (p i ∘ y)) := by
      apply mono
      intro y _
      unfold F
      exact_mod_cast low y rfl
    _ = ∑ i, avg (fair _) (fun y => F (p i ∘ y)) := by
      simp only [avg,mul_sum]
      rw [sum_comm]
    _ = _ := by simp only [inv,sum_const,card_univ,nsmul_eq_mul];rfl

theorem dense_repair (w : J → I → ℕ) (M b k : ℕ)
    (cap : ∀ j i, w j i ≤ M) (hm : 0 < M) (hb : 1 ≤ b) (size : k*b^2 ≤ Fintype.card J)
    (p : I → I ≃ I) (cover : ∀ i j, ∃ a, p a i = j)
    (G : (J → I) → Bool) (dense : ((2:ℝ)^k)⁻¹ < prob (fair _) G) :
    ∃ g : I → J → I, (∀ i, G (g i)) ∧ b * loss w g ≤
      Fintype.card I * (2 * Fintype.card J * M) := by
  have ne : ∃ x, G x := by
    by_contra! fail
    have z : prob (fair _) G = 0 := by simp [prob,fail,const]
    rw [z] at dense
    exact (not_lt_of_ge (by positivity)) dense
  choose r ok best using fun x => minimizing (charge w x) G ne
  let f := fun x => charge w x (r x)
  have lip : sensitive (fun y => (f y : ℝ)) M := by
    intro j x y e
    change (f x : ℝ) ≤ (f y : ℝ) + M
    exact_mod_cast (best x _ (ok y)).trans (charge_bound w M cap j x y (r y) e)
  have zero : ∀ x, G x → (f x : ℝ) = 0 := by
    intro x hx
    have u := best x _ hx
    rw [show charge w x x = 0 by simp [charge]] at u
    exact_mod_cast (show f x = 0 from Nat.eq_zero_of_le_zero u)
  have m := small_mean _ M b k (by exact_mod_cast hm) (by exact_mod_cast hb)
    (by exact_mod_cast size) lip G zero dense
  obtain ⟨x,low⟩ := shifts p f
  let g := fun i => r (p i ∘ x)
  refine ⟨g,fun _ => ok _,?_⟩
  have a : loss w g ≤ ∑ i, f (p i ∘ x) :=
    repair w (fun i => p i ∘ x) g (fun j i => cover (x j) i)
  have u := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) b)
  rw [mul_left_comm (b:ℝ) (Fintype.card I)] at u
  exact (Nat.mul_le_mul_left b a).trans (by
    exact_mod_cast u.trans (mul_le_mul_of_nonneg_left m (Nat.cast_nonneg _)))

end
end Research.Query
#print axioms Research.Query.dense_repair
