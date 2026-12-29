import Research.Repair

namespace Research.Query
open Finset GapQuery

theorem loss_sum {a k w C M H R : ℕ} (ap : 0 < a) (wp : 0 < w)
    (few : k * ((8*a)^2)^2 ≤ w)
    (low : M*C ≤ 8*a*w) (high : 8*a*w < (M+1)*C)
    (heavy : C*((M+1)*H) ≤ 3*(w*w))
    (repair : (8*a)^2*R ≤ 2*(M*C)) :
    a * (2*k + H + R) ≤ w := by
  have h : 8*a*H ≤ 3*w := by
    apply Nat.le_of_mul_le_mul_right _ wp
    calc
      _ = (8*a*w)*H := by ring
      _ ≤ (M+1)*C*H := Nat.mul_le_mul_right _ high.le
      _ = C*((M+1)*H) := by ring
      _ ≤ _ := heavy.trans_eq (by ring)
  have r : 8*a*R ≤ 2*w := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*a by omega)
    rw [← mul_assoc,← pow_two]
    exact repair.trans ((Nat.mul_le_mul_left _ low).trans_eq (by ring))
  have e : 8*a*k ≤ w := by
    rw [mul_comm]
    apply le_trans _ few
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _ |>.trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  rw [mul_add,mul_add,mul_left_comm a 2]
  simp only [mul_assoc] at h r e
  omega

variable {X J I : Type} [DecidableEq X] [Fintype J] [DecidableEq J] [Nonempty J]
  [Fintype I] [Nonempty I] [DecidableEq I]

theorem shrink (h : X → J × I) (W U : Finset X) (a k : ℕ) (ap : 0 < a)
    (size : k*((8*a)^2)^2 ≤ Fintype.card J) (large : Fintype.card (J × I) ≤ W.card)
    (sub : U ⊆ W) (trim : W.card ≤ U.card + 2*k)
    (sparse : Fintype.card (J × I) * collisions h U ≤ 2*(W.card*W.card))
    (p : I → I ≃ I) (cover : ∀ i j, ∃ d, p d i = j)
    (G : (J → I) → Bool) (dense : ((2:ℝ)^k)⁻¹ < prob (fair _) G) :
    ∃ g : I → J → I, (∀ i, G (g i)) ∧
      a * (W.filter fun x => ∀ i, g i (h x).1 ≠ (h x).2).card ≤ W.card := by
  let C := Fintype.card (J × I)
  let M := 8*a*W.card / C
  have cp : 0 < C := Fintype.card_pos
  have mp : 0 < M := Nat.div_pos (large.trans
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 8*a))) cp
  have lm : M*C ≤ 8*a*W.card := Nat.div_mul_le_self _ _
  have um : 8*a*W.card < (M+1)*C := (Nat.div_lt_iff_lt_mul cp).mp (Nat.lt_succ_self M)
  let w := weightAt h U
  let H := ∑ j, ∑ i, if M < w j i then w j i else 0
  have heavy : C*((M+1)*H) ≤ 3*(W.card*W.card) := by
    refine le_trans (Nat.mul_le_mul_left C (clip_loss h U M)) ?_
    rw [mul_add]
    have sq : C*U.card ≤ W.card*W.card := Nat.mul_le_mul large (card_le_card sub)
    change C * collisions h U ≤ _ at sparse
    omega
  have cap : ∀ j i, clipped w M j i ≤ M := by
    intro j i
    unfold clipped
    split <;> omega
  obtain ⟨g,ok,loss⟩ := dense_repair _ _ _ _ cap mp (by exact Nat.pow_pos (by omega))
    size p cover G dense
  refine ⟨g,ok,?_⟩
  have r := loss.trans_eq (show Fintype.card I * (2 * Fintype.card J * M) =
    2*(M*C) by unfold C;rw [Fintype.card_prod];ring)
  have few := size.trans ((Nat.le_mul_of_pos_right _ (Fintype.card_pos (α:=I))).trans
    (by simpa only [Fintype.card_prod] using large : Fintype.card J * Fintype.card I ≤ W.card))
  refine le_trans (Nat.mul_le_mul_left _ ?_) (loss_sum ap (cp.trans_le large) few lm um heavy r)
  let miss := fun x => ∀ i, g i (h x).1 ≠ (h x).2
  have easy : (W.filter miss).card ≤ (W \ U).card + (U.filter miss).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro x hx
    obtain ⟨hx,e⟩ := mem_filter.mp hx
    by_cases b : x ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨b,e⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,b⟩)
  rw [card_sdiff_of_subset sub] at easy
  have z : (U.filter miss).card ≤ H + Research.Directed.loss (clipped w M) g :=
    missed_cells h U M g
  change (W.filter miss).card ≤ _
  omega

#print axioms Research.Query.shrink
end Research.Query
