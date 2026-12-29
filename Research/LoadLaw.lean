import Research.Hidden
import Research.Loads

namespace Research.Query
open B2 Finset
noncomputable section
variable {n : ℕ} {R C B : Type} [DecidableEq B] [DecidableEq R]

def rowCount (e : Address n ≃ R × C) (l : List (Address n)) (i : R) :=
  ((l.map e).filter fun p => p.1 = i).length

theorem row_bound [Fintype C] (e : Address n ≃ R × C) (l : List (Address n))
    (nd : l.Nodup) (i : R) : rowCount e l i ≤ Fintype.card C := by
  classical
  let s := (l.map e).filter fun p => decide (p.1 = i)
  have hs : s.Nodup := (nd.map e.injective).filter _
  have sub : s.toFinset ⊆ ({i} : Finset R) ×ˢ (univ : Finset C) := by
    intro p hp
    have h := List.mem_filter.mp (List.mem_toFinset.mp hp)
    exact mem_product.mpr ⟨mem_singleton.mpr (of_decide_eq_true h.2),mem_univ _⟩
  have b := card_le_card sub
  rw [List.toFinset_card_of_nodup hs,card_product,card_singleton,one_mul,card_univ] at b
  exact b

theorem row_sums [Fintype R] (e : Address n ≃ R × C) (l : List (Address n))
    (h : R → B) (b : B) :
    ∑ i, (if h i = b then rowCount e l i else 0) = (used e h b l).length := by
  induction l with
  | nil => simp [rowCount,used]
  | cons x xs ih =>
    have point : ∀ i, (if h i = b then rowCount e (x::xs) i else 0) =
        (if h i = b then rowCount e xs i else 0) +
        if i = (e x).1 then (if h (e x).1 = b then 1 else 0) else 0 := by
      intro i
      by_cases m : i = (e x).1
      · subst i
        by_cases a : h (e x).1 = b <;> simp [rowCount,a]
      · simp [rowCount,m,Ne.symm m]
    rw [sum_congr rfl (fun i _ => point i),sum_add_distrib,ih]
    by_cases a : h (e x).1 = b <;> simp [used,a]

theorem row_total [Fintype R] (e : Address n ≃ R × C) (l : List (Address n)) :
    ∑ i, rowCount e l i = l.length := by
  simpa [used] using row_sums e l (fun _ => true) true

variable [Fintype B]

omit [DecidableEq R] in
theorem same_bucket {H : Law (R → B)} {t : ℕ} (ind : Twise H t)
    (u : Finset R) (lim : u.card ≤ t) (b : B) :
    prob H (fun h => decide (∀ i ∈ u, h i = b)) =
      ((Fintype.card B : ℝ)⁻¹)^u.card := by
  let l := u.toList.map (fun i => (i,b))
  have nd : (l.map Prod.fst).Nodup := by simpa [l,Function.comp_def] using u.nodup_toList
  have len : l.length = u.card := by simp [l]
  have eq : (fun h : R → B => decide (∀ i ∈ u, h i = b)) = hits l := by
    funext h
    apply Bool.eq_iff_iff.mpr
    simp [hits,probe,l]
    exact forall_congr' fun i => forall_congr' fun _ => eq_comm
  rw [eq,ind l nd (by omega),len]

def perRow (b : B) (w : R → ℝ) (h : R → B) (i : R) :=
  if h i = b then w i else 0

omit [DecidableEq R] in
theorem mixed {H : Law (R → B)} {t : ℕ} (ind : Twise H t)
    (b : B) (w : R → ℝ) (u : Finset R) (lim : u.card ≤ t) :
    (∑ h ∈ H.support, H.weight h * ∏ i ∈ u, perRow b w h i) =
    ∏ i ∈ u, (Fintype.card B : ℝ)⁻¹ * w i := by
  have eq : ∀ h : R → B, (∏ i ∈ u, perRow b w h i) =
      if (∀ i ∈ u, h i = b) then ∏ i ∈ u, w i else 0 := by
    intro h
    split
    next ok => exact prod_congr rfl (fun i hi => by simp [perRow,ok i hi])
    next bad =>
      push Not at bad
      obtain ⟨i,hi,ne⟩ := bad
      exact prod_eq_zero hi (by simp [perRow,ne])
  rw [prod_mul_distrib,prod_const,← same_bucket ind u lim b,prob_spec,sum_mul]
  exact sum_congr rfl fun h _ => by rw [eq]; simp [mul_ite,ite_mul]

theorem load_one [Fintype R] (H : Law (R → B)) {t j : ℕ} (ind : Twise H t)
    (b : B) (w : R → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (lim : j ≤ t) {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m)
    (small : (Fintype.card B : ℝ)⁻¹ * ∑ i, w i ≤ m)
    (f : (R → B) → Bool)
    (big : ∀ h, f h = true → a + j ≤ ∑ i, perRow b w h i) :
    prob H f ≤ (m/a)^j := by
  rw [prob_spec,← sum_filter,div_pow,le_div_iff₀ (pow_pos ha _)]
  apply GapMCSP.Loads.load_tail (perRow b w) (fun i => (Fintype.card B : ℝ)⁻¹ * w i)
    H.support _ H.weight univ j a m ha.le hm H.pos
  · exact fun i => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hw i).1
  · intro h i
    unfold perRow
    split <;> [exact hw i;norm_num]
  · exact fun u _ size => (mixed ind b w u (size.trans lim)).le
  · rwa [← mul_sum]
  · exact filter_subset _ _
  · exact fun h hh => big h (mem_filter.mp hh).2

end
end Research.Query
#print axioms Research.Query.row_bound
#print axioms Research.Query.row_sums
#print axioms Research.Query.same_bucket
#print axioms Research.Query.load_one

