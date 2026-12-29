import Research.LoadLaw

namespace Research.Query
open B2 Finset Research.ResponseInfo.Probe
noncomputable section
variable {X I : Type} [Fintype I]

omit [Fintype I] in
private theorem sum_div (s : Finset I) (f : I → ℝ) (a : ℝ) :
    (∑ i ∈ s, f i) / a = ∑ i ∈ s, f i / a := by
  simp only [div_eq_mul_inv,sum_mul]

theorem union_bound (P : Law X) (f : I → X → Bool) (g : X → Bool)
    (sub : ∀ x, g x = true → ∃ i, f i x = true) :
    prob P g ≤ ∑ i, prob P (f i) := by
  simp only [prob_spec]
  rw [sum_comm (s := (univ : Finset I)) (t := P.support)]
  refine sum_le_sum fun x _ => ?_
  have h : ∀ i ∈ (univ : Finset I), (0:ℝ) ≤ if f i x then P.weight x else 0 :=
    fun i _ => by split <;> [exact P.pos x;exact le_rfl]
  split
  next eq =>
    obtain ⟨i,hi⟩ := sub x eq
    simpa only [hi,↓reduceIte] using single_le_sum h (mem_univ i)
  next => exact sum_nonneg h

variable {n : ℕ} {R C B : Type} [DecidableEq B] [DecidableEq R]
  [Fintype B] [Nonempty B] [Fintype C] [Nonempty C] [Fintype R]

theorem overflow (e : Address n ≃ R × C) {H : Law (R → B)} {t j q v : ℕ}
    (ind : Twise H t) (hj : 0 < j) (lim : j ≤ t)
    (light : 4*q ≤ j * Fintype.card B * Fintype.card C)
    (high : (j+j) * Fintype.card C ≤ v+1)
    (l : List (Address n)) (nd : l.Nodup) (len : l.length ≤ q) :
    prob H (over e v l) ≤ Fintype.card B * (1/4 : ℝ)^j := by
  let W := fun i => (rowCount e l i : ℝ) / Fintype.card C
  have c : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have b : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have p : (0:ℝ) < j := by exact_mod_cast hj
  have unit : ∀ i, 0 ≤ W i ∧ W i ≤ 1 := by
    intro i
    refine ⟨div_nonneg (Nat.cast_nonneg _) c.le,(div_le_iff₀ c).mpr ?_⟩
    rw [one_mul]
    exact Nat.cast_le.mpr (row_bound e l nd i)
  have mean : (Fintype.card B : ℝ)⁻¹ * ∑ i, W i ≤ (j:ℝ)/4 := by
    unfold W
    rw [← sum_div,← Nat.cast_sum,row_total,inv_mul_le_iff₀ b,div_le_iff₀ c]
    have h : 4*(l.length:ℝ) ≤ (j:ℝ)*Fintype.card B*Fintype.card C := by
      exact_mod_cast le_trans (Nat.mul_le_mul_left 4 len) light
    linarith
  let bad := fun (i : B) (h : R → B) => decide (v < (used e h i l).length)
  have one : ∀ i, prob H (bad i) ≤ (1/4 : ℝ)^j := by
    intro i
    have big : ∀ h, bad i h = true → (j : ℝ)+j ≤ ∑ r, perRow i W h r := by
      intro h hh
      have many : (j+j)*Fintype.card C ≤ (used e h i l).length :=
        le_trans high (of_decide_eq_true hh)
      have eq : ∑ r, perRow i W h r = ((used e h i l).length : ℝ) / Fintype.card C := by
        rw [← row_sums,Nat.cast_sum,sum_div]
        exact sum_congr rfl fun r _ => by by_cases a : h r = i <;> simp [perRow,W,a]
      rw [eq,le_div_iff₀ c]
      exact_mod_cast many
    have a := load_one H ind i W unit lim p (div_nonneg p.le (by norm_num)) mean (bad i) big
    rwa [div_right_comm,div_self p.ne'] at a
  refine le_trans (union_bound H bad _ ?_) ?_
  · intro h hh
    obtain ⟨i,hi⟩ := of_decide_eq_true hh
    exact ⟨i,decide_eq_true hi⟩
  · simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => one i)

variable [DecidableEq C]
theorem hidden_early (e : Address n ≃ R × C) {H : Law (R → B)} {P : Law (R → C)}
    {t j q v : ℕ} (ind : Twise H t) (uni : Twise P t)
    (hj : 0 < j) (lim : j ≤ t) (light : 4*q ≤ j * Fintype.card B * Fintype.card C)
    (high : (j+j) * Fintype.card C ≤ v+1) (T : Tree n) :
    avg (hidden e H P) (early q T) ≤ avg (reference e) (early q T) +
      Fintype.card B * (1/4 : ℝ)^j + penalty B C v t := by
  have h := hidden_test e H uni _ (overflow e ind hj lim light high) (early_reads T q)
  have eq : early q T = fun x => if before q T x then (1:ℝ) else 0 := by
    funext x
    by_cases a : (run x T).2 ≤ q <;> simp [early,before,accept,a]
  rw [eq]
  exact h
end
end Research.Query
#print axioms Research.Query.overflow
#print axioms Research.Query.hidden_early

