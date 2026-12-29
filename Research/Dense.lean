import Research.Membership
import Research.Shrink
namespace Research.Query
open Finset B2
noncomputable section
variable {Ω J I : Type} [Fintype Ω] [Nonempty Ω]

theorem fair_pair {Y : Type} [Fintype Y] [Nonempty Y] (f : Ω × Y → ℝ) :
    avg (fair _) f = avg (fair Ω) (fun x => avg (fair Y) (fun y => f (x,y))) := by
  simp only [avg,fair,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv,mul_sum,mul_assoc]

open Classical in
theorem plentiful (k : ℕ) (f : Ω → ℝ) (ub : ∀ x, f x ≤ 1)
    (high : 2*((2:ℝ)^k)⁻¹ < avg (fair _) f) :
    Fintype.card Ω < 2^k * (univ.filter fun x => ((2:ℝ)^k)⁻¹ < f x).card := by
  let d := ((2:ℝ)^k)⁻¹
  let S := univ.filter fun x => d < f x
  have up : avg (fair Ω) f ≤ avg (fair Ω) (fun x => if d < f x then 1 else 0) + d := by
    apply avg_le
    intro x _
    split
    next => exact (ub x).trans (le_add_of_nonneg_right (by unfold d;positivity))
    next h => simpa using le_of_not_gt h
  have e : avg (fair Ω) (fun x => if d < f x then 1 else 0) =
      (S.card:ℝ) / Fintype.card Ω := by
    simp [avg,fair,mul_ite,← sum_filter,S,div_eq_mul_inv]
  rw [e] at up
  have a : (1:ℝ) / 2^k < S.card / (Fintype.card Ω:ℝ) := by
    rw [one_div]
    unfold d at up
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by exact_mod_cast Fintype.card_pos),one_mul,mul_comm (S.card:ℝ)] at a
  change Fintype.card Ω < 2^k * S.card
  exact_mod_cast a

variable [Fintype J] [Nonempty J] [DecidableEq J] [Fintype I] [Nonempty I] [DecidableEq I]
  {n L M a k : ℕ}

def draw (h : Ω → Address n → J × I) (s : Ω × (J → I)) := sampleList (h s.1) s.2

theorem dense_round (h : Ω → Address n → J × I)
    (tw : Twise (push (fair Ω) h) (2*k)) (cheap : ∀ i f, MCSP (memberBit (h i) f) M)
    (ap : 0 < a) (size : k*((8*a)^2)^2 ≤ Fintype.card J)
    (p : I → I ≃ I) (cover : ∀ i j, ∃ d, p d i = j)
    (x : Table n) (high : 2*((2:ℝ)^k)⁻¹ <
      avg (fair _) (fun s => accept (sampler L (draw h s)) x)) :
    roundStep x M L (Fintype.card I) (Fintype.card (J × I)) a := by
  classical
  intro W _ large
  let G := fun i f => (run x (sampler L (sampleList (h i) f))).1
  let F := fun i => prob (fair _) (G i)
  have ub (i) : F i ≤ 1 := by
    rw [← const (fair (J → I)) 1]
    unfold F prob
    apply mono
    intro y _
    split <;> norm_num
  rw [fair_pair] at high
  obtain ⟨i,hi,U,sub,trim,sparse⟩ := trimmed h k tw W _ (plentiful k F ub high)
  obtain ⟨g,ok,small⟩ := shrink (h i) W U a k ap size large sub trim sparse p cover
    (G i) (mem_filter.mp hi).2
  choose y fit using fun j => fit_pair (h i) (g j) x (cheap i _) (ok j)
  let q := fun j => (memberBit (h i) (g j), y j)
  refine ⟨univ.toList.map q,_,by simp,?_,filter_subset _ W,small,?_⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact fit j
  intro z hz
  by_cases hit : ∃ j, g j (h i z).1 = (h i z).2
  · obtain ⟨j,e⟩ := hit
    exact Or.inr ⟨q j,List.mem_map.mpr ⟨j,by simp,rfl⟩,decide_eq_true e⟩
  · exact Or.inl (mem_filter.mpr ⟨hz,fun j e => hit ⟨j,e⟩⟩)

end
end Research.Query
#print axioms Research.Query.dense_round
