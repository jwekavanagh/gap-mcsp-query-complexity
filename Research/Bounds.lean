import Research.Rounds
import Research.Access

namespace Research.Query
open B2 Finset
noncomputable section
variable {n : Nat}

/-- A finite upper bound from the one-round geometric covering property. -/
theorem sound {X : Type} (P : Law X) (sample : X → List (Address n))
    (L U M K r a s cap : Nat) (ε : ℝ)
    (ret : 1/2 ≤ avg P (fun i => if (sample i).length ≤ cap then 1 else 0))
    (rp : 0 < r) (many : 2^n < a^s)
    (budget : s*K*(M+L+2) + r*(n+1) < U)
    (rounds_of_dense : ∀ x : Table n,
      ε < avg P (fun i => accept (sampler L (sample i)) x) → roundStep x M L K r a)
    (x : Table n) (no : No U x) :
    avg P (fun i => if (sample i).length ≤ cap then accept (sampler L (sample i)) x else 0) /
      avg P (fun i => if (sample i).length ≤ cap then 1 else 0) ≤ 2*ε := by
  apply conditioned P sample L cap x ε ret
  by_contra! h
  obtain ⟨c,eq,le⟩ := compileCover x M L K r a s (rounds_of_dense x h) rp many
  exact (Nat.not_le_of_lt budget) (Nat.le_trans (no c eq) le)

/-- Telescope the capped probability differences. -/
theorem telescope (p : Nat → ℝ) (B : Nat) (δ : ℝ)
    (step : ∀ i < B, p i ≤ p (i+1) + δ) :
    p 0 ≤ p B + B*δ := by
  induction B with
  | zero => simp
  | succ b ih =>
    have u := ih fun i hi => step i (by omega)
    have v := step b (by omega)
    rw [Nat.cast_succ,add_mul,one_mul]
    linarith

/-- Track successful nonoverflow paths and the overflow flag separately.
No control on the uncapped YES path is assumed. -/
theorem uncap (p o : Nat → ℝ) (B : Nat) (δ Y N bad removed : ℝ)
    (step : ∀ i < B, p i ≤ p (i+1) + δ ∧ o i ≤ o (i+1) + δ)
    (left : Y ≤ p 0 + o 0) (right : p B ≤ N + removed) (ref : o B ≤ bad) :
    Y ≤ N + (2*(B*δ) + bad + removed) := by
  have a := telescope p B δ fun i hi => (step i hi).1
  have b := telescope o B δ fun i hi => (step i hi).2
  linarith

theorem hard (A : Law (Tree n)) (P N : Law (Table n))
    (L U q B : Nat) (ε δ bad removed : ℝ)
    (yes : ∀ x ∈ P.support, Yes L x) (no : ∀ x ∈ N.support, No U x)
    (ok : Correct A L U ε)
    (events : ∀ t ∈ A.support, ∃ p o : Nat → ℝ,
      (∀ i < B, p i ≤ p (i+1) + δ ∧ o i ≤ o (i+1) + δ) ∧
      avg P (early q t) ≤ p 0 + o 0 ∧ p B ≤ avg N (early q t) + removed ∧ o B ≤ bad) :
    ∃ x, Yes L x ∧ (q : ℝ) * (1 - 2*ε - (2*(B*δ) + bad + removed)) ≤
      avg A (fun t => cost t x) := by
  have e := transfer A P N L U q ε (2*(B*δ) + bad + removed) yes no ok (by
    intro t ht
    obtain ⟨p,o,h,l,r,b⟩ := events t ht
    exact uncap p o B δ _ _ _ _ h l r b)
  let m := (q : ℝ) * (1 - 2*ε - (2*(B*δ) + bad + removed))
  by_contra! hn
  have pos : ∃ x ∈ P.support, 0 < P.weight x := by
    by_contra! fail
    have h := sum_nonpos fail
    rw [P.total] at h
    norm_num at h
  have less : avg P (fun x => avg A (fun t => cost t x)) < avg P (fun _ => m) := by
    obtain ⟨x,hx,hp⟩ := pos
    apply sum_lt_sum
    · exact fun z hz => mul_le_mul_of_nonneg_left (hn z (yes z hz)).le (P.pos z)
    · exact ⟨x,hx,mul_lt_mul_of_pos_left (hn x (yes x hx)) hp⟩
  rw [const] at less
  exact (not_lt_of_ge e) less
end
end Research.Query
#print axioms Research.Query.sound
#print axioms Research.Query.uncap
#print axioms Research.Query.hard
