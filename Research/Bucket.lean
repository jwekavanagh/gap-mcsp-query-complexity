import Research.Model
import Mathlib.Data.Fintype.Pi

namespace Research.Query
open Finset Research.ResponseInfo.Probe
noncomputable section
variable {X : Type}

def prob (P : Law X) (f : X → Bool) := avg P fun x => if f x then 1 else 0

theorem prob_spec (P : Law X) (f : X → Bool) :
    prob P f = ∑ x ∈ P.support, if f x then P.weight x else 0 := by
  simp [prob, avg, mul_ite]

theorem prob_pos (P : Law X) (f : X → Bool) : 0 ≤ prob P f := by
  rw [prob_spec]
  exact sum_nonneg fun x _ => by split <;> [exact P.pos x; exact le_rfl]

open Classical in
def density (P : Law X) (x : X) := if x ∈ P.support then P.weight x else 0

theorem prob_full [Fintype X] (P : Law X) (f : X → Bool) :
    prob P f = ∑ x, if f x then density P x else 0 := by
  classical
  rw [prob_spec]
  symm
  rw [← sum_subset (subset_univ P.support) (by
    intro x _ hx
    simp [density,hx] : ∀ x ∈ (univ : Finset X), x ∉ P.support →
      (if f x then density P x else 0) = 0)]
  exact sum_congr rfl (fun x hx => by simp [density,hx])

variable {R C : Type} [DecidableEq C]

def probe (i : R × C) (x : R → C) : Bool := decide (i.2 = x i.1)
def hits (l : List (R × C)) (x : R → C) := l.all fun i => probe i x

/-- Only the joint label probabilities on distinct rows are prescribed. -/
def Twise [Fintype C] (P : Law (R → C)) (t : ℕ) :=
  ∀ l : List (R × C), (l.map Prod.fst).Nodup → l.length ≤ t →
    prob P (hits l) = ((Fintype.card C : ℝ)⁻¹)^l.length

theorem compatible (l : List (R × C)) (x : R → C) (nd : l.Nodup)
    (h : hits l x = true) : (l.map Prod.fst).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at nd
    simp only [hits,List.all_cons,Bool.and_eq_true] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd.2 h.2⟩
    intro m
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp m
    have ha : a.2 = x a.1 := of_decide_eq_true h.1
    have hc : b.2 = x b.1 := of_decide_eq_true (List.all_eq_true.mp h.2 b hb)
    have same : b = a := Prod.ext eq (by rw [hc,eq,ha])
    exact nd.1 (same ▸ hb)

theorem hit_law [DecidableEq R] [Fintype C] {P : Law (R → C)} {t : ℕ} (h : Twise P t)
    (l : List (R × C)) (nd : l.Nodup) (len : l.length ≤ t) :
    prob P (hits l) = if (l.map Prod.fst).Nodup then
      ((Fintype.card C : ℝ)⁻¹)^l.length else 0 := by
  classical
  split
  next ok => exact h l ok len
  next bad =>
    have z : hits l = fun _ => false := by
      funext x
      exact Bool.eq_false_iff.mpr fun e => bad (compatible l x nd e)
    rw [z]
    simp [prob,avg]

theorem subevent (P : Law (R → C)) (l : List (R × C)) (f : (R → C) → Bool) :
    prob P (fun x => hits l x && f x) ≤ prob P (hits l) := by
  refine mono P (fun x _ => ?_)
  cases h : hits l x <;> cases k : f x <;> norm_num [h,k]

variable [Fintype R] [Fintype C] [DecidableEq R]

theorem signed (P N : Law (R → C)) (l : List (R × C)) (f : (R → C) → Bool) :
    mass probe (fun x => density P x - density N x) l f =
    prob P (fun x => hits l x && f x) - prob N (fun x => hits l x && f x) := by
  rw [prob_full,prob_full,← sum_sub_distrib]
  unfold mass hits
  apply sum_congr rfl
  intro x _
  split <;> simp

theorem bucket {P N : Law (R → C)} {t v : ℕ} (h : Twise P t) (g : Twise N t)
    {f : (R → C) → Bool} (test : Reads probe v [] f) :
    |prob P f - prob N f| ≤ (v.choose t : ℝ) * 2^t * ((Fintype.card C : ℝ)⁻¹)^t := by
  have pos : 0 ≤ ((Fintype.card C : ℝ)⁻¹)^t :=
    pow_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) _
  have eq := adaptive probe (fun x => density P x - density N x) t _ pos
    (by
      intro l nd len b
      rw [signed]
      cases b
      · simp [prob,avg]
      · simp only [Bool.and_true]
        rw [hit_law h l nd len.le,hit_law g l nd len.le,sub_self])
    (by
      intro l nd len F
      rw [signed]
      have u := subevent P l F
      have w := subevent N l F
      rw [hit_law h l nd len.le,len] at u
      rw [hit_law g l nd len.le,len] at w
      have a := prob_pos P (fun x => hits l x && F x)
      have b := prob_pos N (fun x => hits l x && F x)
      by_cases E : (l.map Prod.fst).Nodup <;> simp only [E,↓reduceIte] at u w <;> rw [abs_le] <;> constructor <;> linarith)
    test [] (by simp) (by simp) t (by simp)
  rw [signed] at eq
  simpa [hits] using eq
end
end Research.Query
#print axioms Research.Query.bucket


