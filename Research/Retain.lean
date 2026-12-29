import Research.Dense
import Research.Bounds
import Research.OneSided

namespace Research.Query
open B2 Finset
noncomputable section
variable {n L U cap : ℕ} {Ω J I : Type} [Fintype Ω] [Nonempty Ω]

theorem count_bits (k : ℕ) : Fintype.card (Address k) = 2^k := by
  simp [Address]

theorem retain (s : Ω → List (Address n)) (cp : 0 < cap)
    (small : 2 * avg (fair Ω) (fun i => ((s i).length : ℝ)) ≤ cap) :
    1/2 ≤ avg (fair Ω) (fun i => if (s i).length ≤ cap then 1 else 0) := by
  let f := fun i => if (s i).length ≤ cap then (1:ℝ) else 0
  have eq : (cap : ℝ) ≤ avg (fair Ω) (fun i => ((s i).length : ℝ) + cap * f i) := by
    refine le_trans (le_of_eq (const (fair Ω) (cap:ℝ)).symm) (mono _ ?_)
    intro i _
    unfold f
    split
    next => simp
    next h => simpa using (Nat.cast_le.mpr (le_of_not_ge h) : (cap:ℝ) ≤ (s i).length)
  have a : avg (fair Ω) (fun i => cap * f i) = cap * avg (fair Ω) f := by
    simp only [avg,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [avg_add,a] at eq
  change 1/2 ≤ avg (fair Ω) f
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < cap by exact_mod_cast cp)
  linarith

theorem ratio (good : Ω → Prop) [DecidablePred good] (live : (univ.filter good).Nonempty)
    (f : Ω → ℝ) :
    avg (fairOn _ live) f =
    avg (fair Ω) (fun i => if good i then f i else 0) /
    avg (fair Ω) (fun i => if good i then 1 else 0) := by
  simp only [avg,fairOn,fair,mul_ite,mul_one,mul_zero,← sum_filter,sum_const,
    nsmul_eq_mul,← mul_sum]
  have a : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have b : ((univ.filter good).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr live).ne'
  field_simp

def Upper (n L U cap : ℕ) (ε : ℝ) :=
  ∃ A : Law (Tree n), nonadaptive A ∧ Correct A L U ε ∧
    (∀ x, Yes L x → avg A (fun t => accept t x) = 1) ∧
    ∀ t ∈ A.support, ∀ x, (run x t).2 ≤ cap

theorem capped (s : Ω → List (Address n)) (ε : ℝ) (ep : 0 ≤ ε)
    (ret : 1/2 ≤ avg (fair Ω) (fun i => if (s i).length ≤ cap then 1 else 0))
    (bad : ∀ x : Table n, No U x →
      avg (fair Ω) (fun i => if (s i).length ≤ cap then accept (sampler L (s i)) x else 0) /
      avg (fair Ω) (fun i => if (s i).length ≤ cap then 1 else 0) ≤ ε) :
    Upper n L U cap ε := by
  let good := fun i => (s i).length ≤ cap
  have live : (univ.filter good).Nonempty := by
    by_contra h
    have z : ∀ i, ¬ (s i).length ≤ cap := fun i hi => h ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    norm_num [z,const] at ret
  let A := push (fairOn _ live) (fun i => sampler L (s i))
  have one (x : Table n) (hx : Yes L x) : avg A (fun t => accept t x) = 1 := by
    unfold A
    rw [avg_push]
    simp only [fun i => perfect L (s i) x hx,const]
  refine ⟨A,?_,⟨fun x hx => by rw [one x hx];linarith,?_⟩,one,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := support_push _ _ _ ht
    exact ⟨_,_,rfl⟩
  · intro x hx
    unfold A
    rw [avg_push,ratio good live]
    exact bad x hx
  · intro t ht x
    obtain ⟨i,hi,rfl⟩ := support_push _ _ _ ht
    rw [(sampler_spec _ _ _).1]
    exact (mem_filter.mp hi).2

variable [Fintype J] [DecidableEq J] [Fintype I] [Nonempty I] [DecidableEq I]

theorem draw_mean (h : Ω → Address n → J × I) :
    avg (fair _) (fun s => ((draw h s).length : ℝ)) = (2:ℝ)^n / Fintype.card I := by
  rw [fair_pair]
  refine Eq.trans (congrArg (avg (fair Ω)) (show _ = fun _ => (2:ℝ)^n / Fintype.card I from ?_))
    (const _ _)
  funext i
  have point (z : Address n) : prob (fair (J → I)) (fun f => memberBit (h i) f z) =
      (Fintype.card I : ℝ)⁻¹ := by
    rw [show (fun f => memberBit (h i) f z) = hits [h i z] by funext f;simp [hits,probe,memberBit,eq_comm]]
    simpa using
      (iid (R:=J) (C:=I) 1 [h i z] (by simp) (by simp))
  calc
    _ = ∑ z, prob (fair (J → I)) (fun f => memberBit (h i) f z) := by
      simp only [draw,sampleList,length_toList,card_filter,Nat.cast_sum,Nat.cast_ite,
        Nat.cast_one,Nat.cast_zero,prob,avg,mul_sum]
      rw [sum_comm]
    _ = _ := by simp only [point,sum_const,card_univ,count_bits,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv]

end
end Research.Query
#print axioms Research.Query.capped
#print axioms Research.Query.retain
#print axioms Research.Query.draw_mean
