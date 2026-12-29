import Research.Overflow

namespace Research.Query
open B2 Finset
noncomputable section
variable {X : Type}

def fairOn (s : Finset X) (hs : s.Nonempty) : Law X where
  support := s
  weight _ := (s.card : ℝ)⁻¹
  pos _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    have h : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
    simp [h]

theorem keep [Fintype X] [Nonempty X] (good : X → Prop) [DecidablePred good]
    (live : (univ.filter good).Nonempty) (f : X → Bool) :
    prob (fair X) f ≤ prob (fairOn _ live) f +
      ((univ.filter (fun x => ¬ good x)).card : ℝ) / Fintype.card X := by
  rw [prob_spec,prob_spec]
  simp only [fair,fairOn]
  rw [← sum_filter_add_sum_filter_not univ good]
  apply add_le_add
  · refine sum_le_sum fun x _ => ?_
    split
    · exact (inv_anti₀ (by exact_mod_cast card_pos.mpr live : (0:ℝ) < (univ.filter good).card)
        (Nat.cast_le.mpr (card_le_univ _)))
    · exact le_rfl
  · calc
      _ ≤ ∑ _x ∈ univ.filter (fun x => ¬good x), (Fintype.card X : ℝ)⁻¹ :=
          sum_le_sum fun x _ => by split <;> [exact le_rfl;exact inv_nonneg.mpr (Nat.cast_nonneg _)]
      _ = _ := by rw [sum_const,nsmul_eq_mul,div_eq_mul_inv]

variable {n : ℕ} {R C : Type} [Fintype R] [Fintype C] [DecidableEq R]
  [DecidableEq C] [Nonempty C]

def programs (n U : ℕ) := (n+U+2)*(16*(n+U+2)^2)^U

theorem no_law (e : Address n ≃ R × C) {U : ℕ}
    (room : programs n U < Fintype.card C ^ Fintype.card R) :
    ∃ N : Law (Table n), (∀ x ∈ N.support, No U x) ∧
      ∀ f : Table n → Bool, prob (reference e) f ≤ prob N f +
        (programs n U : ℝ) / (Fintype.card C ^ Fintype.card R : ℝ) := by
  classical
  let good := fun y => No U (oneHot e y)
  have count : (univ.filter (fun y => ¬good y)).card ≤ programs n U := by
    apply fewSmall e
    intro y hy
    have h := (mem_filter.mp hy).2
    unfold good No at h
    push Not at h
    obtain ⟨c,eq,lt⟩ := h
    exact ⟨c,eq,lt.le⟩
  have live : (univ.filter good).Nonempty := by
    obtain ⟨y,hy⟩ := hardRowExists e U room
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,fun c eq => (hy c eq).le⟩⟩
  refine ⟨push (fairOn _ live) (oneHot e),?_,?_⟩
  · intro x hx
    obtain ⟨y,h,rfl⟩ := support_push _ _ _ hx
    exact (mem_filter.mp h).2
  · intro f
    rw [reference,prob_push,prob_push]
    have a := keep good live (fun y => f (oneHot e y))
    rw [Fintype.card_fun,Nat.cast_pow] at a
    exact le_trans a (add_le_add le_rfl (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr count) (pow_nonneg (Nat.cast_nonneg _) _)))

omit [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C] [Nonempty C] in
theorem early_prob (P : Law (Table n)) (q : ℕ) (t : Tree n) :
    avg P (early q t) = prob P (before q t) := by
  have eq : early q t = fun x => if before q t x then (1:ℝ) else 0 := by
    funext x
    by_cases a : (run x t).2 ≤ q <;> simp [early,before,accept,a]
  rw [eq]
  rfl

theorem at_least_average (P : Law X) (g : X → ℝ) : ∃ x ∈ P.support, avg P g ≤ g x := by
  by_contra! fail
  have pos : ∃ x ∈ P.support, 0 < P.weight x := by
    by_contra! bad
    have h := sum_nonpos bad
    rw [P.total] at h
    norm_num at h
  obtain ⟨x,hx,hp⟩ := pos
  have lt : avg P g < avg P (fun _ => avg P g) := by
    apply sum_lt_sum
    · exact fun i hi => mul_le_mul_of_nonneg_left (fail i hi).le (P.pos i)
    · exact ⟨x,hx,mul_lt_mul_of_pos_left (fail x hx) hp⟩
  rw [const] at lt
  exact (lt_irrefl _ lt)

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Finite reduction to the physical generator cost and numerical inequalities.
The two input laws and every adaptive transcript comparison are constructed. -/
theorem finite_lower (e : Address n ≃ R × C)
    {H : Law (R → B)} {P : Law (R → C)} {t j q v L U : ℕ}
    (ind : Twise H t) (uni : Twise P t) (hj : 0 < j) (lim : j ≤ t)
    (light : 4*q ≤ j * Fintype.card B * Fintype.card C)
    (high : (j+j) * Fintype.card C ≤ v+1)
    (room : programs n U < Fintype.card C ^ Fintype.card R)
    (cheap : ∀ h ∈ H.support, ∀ store : B → R → C,
      (∀ i, store i ∈ P.support) → MCSP (oneHot e (fun r => store (h r) r)) L)
    (A : Law (Tree n)) (ε : ℝ) (correct : Correct A L U ε) :
    ∃ x, Yes L x ∧
      (q:ℝ) * (1-2*ε-((programs n U:ℝ)/(Fintype.card C ^ Fintype.card R : ℝ)
        + Fintype.card B * (1/4:ℝ)^j + penalty B C v t)) ≤ avg A (fun T => cost T x) := by
  have yes : ∀ x ∈ (hidden e H P).support, Yes L x := by
    intro x hx
    obtain ⟨h,hh,store,good,rfl⟩ := hidden_support e H P x hx
    exact cheap h hh store good
  obtain ⟨N,no,compare⟩ := no_law e room
  obtain ⟨x,hx,lb⟩ := at_least_average (hidden e H P) (fun y => avg A (fun T => cost T y))
  refine ⟨x,yes x hx,le_trans (transfer A _ N L U q ε _ yes no correct ?_) lb⟩
  intro T _
  have a := hidden_early e ind uni hj lim light high T
  have b := compare (before q T)
  rw [← early_prob,← early_prob] at b
  linarith
end
end Research.Query
#print axioms Research.Query.keep
#print axioms Research.Query.no_law
#print axioms Research.Query.finite_lower
