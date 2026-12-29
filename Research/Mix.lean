import Research.Cap

namespace Research.Query
open B2 Finset Research.ResponseInfo.Probe
noncomputable section
variable {X Y : Type}

open Classical in
def bind (P : Law X) (K : X → Law Y) : Law Y where
  support := P.support.biUnion (fun x => (K x).support)
  weight y := ∑ x ∈ P.support, P.weight x * density (K x) y
  pos y := by
    refine sum_nonneg fun x _ => mul_nonneg (P.pos x) ?_
    unfold density
    split <;> [exact (K x).pos y;exact le_rfl]
  total := by
    rw [sum_comm,← P.total]
    refine sum_congr rfl fun x hx => ?_
    rw [← mul_sum]
    have sub : (K x).support ⊆ P.support.biUnion (fun u => (K u).support) :=
      fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
    rw [← sum_subset sub (fun y _ hy => by simp [density,hy])]
    rw [sum_congr rfl (fun y hy => show density (K x) y = (K x).weight y by simp [density,hy]),
      (K x).total,mul_one]

theorem avg_bind (P : Law X) (K : X → Law Y) (g : Y → ℝ) :
    avg (bind P K) g = avg P (fun x => avg (K x) g) := by
  classical
  unfold avg bind
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  have sub : (K x).support ⊆ P.support.biUnion (fun u => (K u).support) :=
    fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
  rw [← sum_subset sub (fun y _ hy => by simp [density,hy]),mul_sum]
  exact sum_congr rfl fun y hy => by simp [density,hy,mul_assoc]

theorem avg_add (P : Law X) (f g : X → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp [avg,mul_add,sum_add_distrib]

theorem avg_le (P : Law X) (f g : X → ℝ) (d : ℝ)
    (h : ∀ x ∈ P.support, f x ≤ g x + d) : avg P f ≤ avg P g + d := by
  have m := mono P h
  rw [avg_add P g (fun _ => d),const] at m
  exact m

theorem support_bind (P : Law X) (K : X → Law Y) (y : Y)
    (hy : y ∈ (bind P K).support) : ∃ x ∈ P.support, y ∈ (K x).support := by
  classical
  exact mem_biUnion.mp hy

theorem support_push (P : Law X) (f : X → Y) (y : Y)
    (hy : y ∈ (push P f).support) : ∃ x ∈ P.support, f x = y := by
  classical
  exact mem_image.mp hy

variable {R C B : Type} [DecidableEq B]

def exchange (h : R → B) (j : B) : ((R → C) × (R → C)) ≃ ((R → C) × (R → C)) where
  toFun p := (replaceBucket h j p.1 p.2,replaceBucket h j p.2 p.1)
  invFun p := (replaceBucket h j p.1 p.2,replaceBucket h j p.2 p.1)
  left_inv p := by
    apply Prod.ext <;> funext i <;> by_cases m : h i = j <;> simp [replaceBucket,m]
  right_inv p := by
    apply Prod.ext <;> funext i <;> by_cases m : h i = j <;> simp [replaceBucket,m]

variable [Fintype R] [DecidableEq R] [Fintype C] [Nonempty C]

def mix (h : R → B) (P : Law (R → C)) : List B → Law (R → C)
  | [] => fair _
  | j :: l => bind (mix h P l) fun x => push P (replaceBucket h j x)

theorem avg_mix (h : R → B) (P : Law (R → C)) (l : List B) (j : B) (G : (R → C) → ℝ) :
    avg (mix h P (j::l)) G =
    avg (mix h P l) (fun x => avg P (fun y => G (replaceBucket h j x y))) := by
  simp only [mix,avg_bind,avg_push]

theorem fresh_bucket (h : R → B) (P : Law (R → C)) (l : List B) (j : B)
    (fresh : j ∉ l) (G : (R → C) → ℝ) :
    avg (mix h P l) (fun x => avg (fair _) (fun y => G (replaceBucket h j x y))) =
    avg (mix h P l) G := by
  induction l generalizing G with
  | nil =>
    let F := fun p : (R → C) × (R → C) =>
      ((Fintype.card (R → C) : ℝ)⁻¹) * (((Fintype.card (R → C) : ℝ)⁻¹) * G p.1)
    have r := Equiv.sum_comp (exchange h j) F
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at r
    have eq : avg (fair (R → C)) (fun x => avg (fair (R → C)) (fun y =>
        G (replaceBucket h j x y))) =
        avg (fair (R → C)) (fun x => avg (fair (R → C)) (fun _ => G x)) := by
      simp only [avg,fair,mul_sum]
      exact r
    simpa only [mix,const] using eq
  | cons k l ih =>
    rw [List.mem_cons,not_or] at fresh
    rw [avg_mix,avg_mix,← ih fresh.2 (fun x => avg P (fun y => G (replaceBucket h k x y)))]
    apply congrArg (avg _)
    funext x
    rw [commute P (fair _)]
    apply congrArg (avg _)
    funext y
    apply congrArg (avg _)
    funext z
    apply congrArg G
    funext i
    by_cases a : h i = j
    · simp [replaceBucket,a,fresh.1]
    · simp [replaceBucket,a]

theorem mix_support (h : R → B) (P : Law (R → C)) (l : List B)
    (x : R → C) (hx : x ∈ (mix h P l).support) :
    ∀ j ∈ l, ∃ y ∈ P.support, ∀ i, h i = j → x i = y i := by
  classical
  induction l generalizing x with
  | nil => simp
  | cons k l ih =>
    rw [mix] at hx
    obtain ⟨w,hw,z⟩ := support_bind _ _ _ hx
    obtain ⟨u,hu,rfl⟩ := support_push _ _ _ z
    intro j hj
    by_cases eq : j = k
    · exact ⟨u,hu,fun i hi => by simp [replaceBucket,hi,eq]⟩
    · obtain ⟨y,hy,v⟩ := ih w hw j ((List.mem_cons.mp hj).resolve_left eq)
      exact ⟨y,hy,fun i hi => by simp [replaceBucket,hi,eq,v i hi]⟩

variable [DecidableEq C]

theorem hybrid (h : R → B) {P : Law (R → C)} {t v : ℕ} (uniform : Twise P t)
    (l : List B) (nd : l.Nodup) (G : (R → C) → Bool)
    (view : ∀ j, ∀ x : R → C, Reads probe v [] (fun y => G (replaceBucket h j x y))) :
    prob (mix h P l) G ≤ prob (fair _) G +
      l.length * ((v.choose t : ℝ) * 2^t * ((Fintype.card C : ℝ)⁻¹)^t) := by
  induction l with
  | nil => simp [mix]
  | cons j l ih =>
    rw [List.nodup_cons] at nd
    let F := fun x => if G x then (1:ℝ) else 0
    have step : prob (mix h P (j::l)) G ≤ prob (mix h P l) G +
        (v.choose t : ℝ) * 2^t * ((Fintype.card C : ℝ)⁻¹)^t := by
      unfold prob
      rw [avg_mix,← fresh_bucket h P l j nd.1 F]
      apply avg_le
      intro x _
      exact sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (bucket uniform (iid t) (view j x)))
    have prev := ih nd.2
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith

end
end Research.Query
#print axioms Research.Query.avg_bind
#print axioms Research.Query.fresh_bucket
#print axioms Research.Query.mix_support
#print axioms Research.Query.hybrid
