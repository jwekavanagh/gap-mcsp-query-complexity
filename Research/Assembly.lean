import Research.Foundations.B2
import Mathlib.Data.Fintype.BigOperators

namespace Research.B2
variable {n : Nat}

/-- Evaluate c once and supply its output and all previous inputs to the tail. -/
theorem chain (c : Circuit n) (k : Circuit (n+1)) :
    MCSP (fun x => k.eval (Fin.cases (c.eval x) x)) (c.cost + k.cost) := by
  induction c with
  | @output n w =>
    let σ : Fin (n+1) → Wire n := Fin.cases w Wire.input
    refine ⟨k.specialize σ, ?_, ?_⟩
    · funext x
      rw [Circuit.eval_specialize]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · simpa [Circuit.cost] using k.cost_specialize σ
  | @gate n g a b tail ih =>
    let σ : Fin (n+1) → Wire (n+2) := Fin.cases (.input 0) (fun i => .input i.succ.succ)
    obtain ⟨d,he,hc⟩ := ih (k.specialize σ)
    refine ⟨.gate g a b d, ?_, ?_⟩
    · funext x
      simp only [Circuit.eval,he,Circuit.eval_specialize]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    · have := k.cost_specialize σ
      simp only [Circuit.cost]
      omega

theorem applyGate {f g : Table n} {a b : Nat} (hf : MCSP f a) (hg : MCSP g b)
    (op : Gate) : MCSP (fun x => op (f x) (g x)) (a+b+1) := by
  obtain ⟨c,rfl,hc⟩ := hf
  obtain ⟨d,hd,bd⟩ := hg.restrict (m := n+1) (fun i => .input i.succ)
  let endGate : Circuit (n+2) := .gate op (.input (Fin.succ 0)) (.input 0) (.output (.input 0))
  obtain ⟨e,he,be⟩ := chain d endGate
  obtain ⟨p,hp,bp⟩ := chain c e
  refine ⟨p,?_,?_⟩
  · rw [hp,he,hd]
    rfl
  · have : endGate.cost = 1 := rfl
    omega

theorem constCost (b : Bool) : MCSP (n := n) (fun _ => b) 0 :=
  ⟨.output (.const b),rfl,Nat.le_refl _⟩

def eqOn (z : Fin n → Bool) (is : List (Fin n)) : Table n :=
  fun x => is.all fun i => x i == z i

theorem eqCost (z : Fin n → Bool) (is : List (Fin n)) :
    MCSP (eqOn z is) is.length := by
  induction is with
  | nil => exact constCost true
  | cons i is ih =>
    have hi : MCSP (n := n) (fun x => x i) 0 := ⟨.output (.input i),rfl,Nat.le_refl _⟩
    exact applyGate ih hi (fun bit input => (input == z i) && bit)

def sparse (points : List (Fin n → Bool)) : Table n :=
  fun x => points.any fun z => eqOn z (List.finRange n) x

theorem sparseCost (points : List (Fin n → Bool)) :
    MCSP (sparse points) (points.length * (n+1)) := by
  induction points with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact constCost false
  | cons z zs ih =>
    have h := applyGate ih (eqCost z (List.finRange n)) (fun u v => v || u)
    rw [List.length_finRange] at h
    rw [List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    exact h

theorem sparse_iff (points : List (Fin n → Bool)) (x : Fin n → Bool) :
    sparse points x = true ↔ x ∈ points := by
  simp only [sparse,List.any_eq_true,eqOn,List.all_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨z,hz,h⟩
    have eq : x = z := funext fun i => h i (by simp)
    exact eq.symm ▸ hz
  · exact fun hx => ⟨x,hx,fun _ _ => rfl⟩

def join (parts : List (Table n × Table n)) (rest : Table n) : Table n :=
  match parts with
  | [] => rest
  | (m,f)::ps => fun x => (m x && f x) || join ps rest x

theorem joinCost (parts : List (Table n × Table n)) (rest : Table n) (M L F : Nat)
    (cheap : ∀ p ∈ parts, MCSP p.1 M ∧ MCSP p.2 L) (fallback : MCSP rest F) :
    MCSP (join parts rest) (parts.length * (M+L+2) + F) := by
  induction parts with
  | nil => simpa [join] using fallback
  | cons p ps ih =>
    obtain ⟨m,f⟩ := p
    obtain ⟨hm,hf⟩ := cheap (m,f) (by simp)
    have h := applyGate (applyGate hm hf Bool.and)
      (ih (fun p hp => cheap p (List.mem_cons_of_mem _ hp))) Bool.or
    rw [List.length_cons,Nat.succ_mul]
    rw [show ps.length * (M+L+2) + (M+L+2) + F = M+L+1+(ps.length*(M+L+2)+F)+1 by omega]
    exact h

theorem assemble (x : Table n) (parts : List (Table n × Table n))
    (points : List (Fin n → Bool)) (M L : Nat)
    (cheap : ∀ p ∈ parts, MCSP p.1 M ∧ MCSP p.2 L)
    (valid : ∀ p ∈ parts, ∀ z, p.1 z = true → p.2 z = x z)
    (live : ∀ z ∈ points, x z = true)
    (cover : ∀ z, x z = true → z ∈ points ∨ ∃ p ∈ parts, p.1 z = true) :
    MCSP x (parts.length * (M+L+2) + points.length * (n+1)) := by
  have rep : join parts (sparse points) = x := by
    funext z
    have char : ∀ ps : List (Table n × Table n), join ps (sparse points) z = true ↔
        z ∈ points ∨ ∃ p ∈ ps, p.1 z = true ∧ p.2 z = true := by
      intro ps
      induction ps with
      | nil => simp [join,sparse_iff]
      | cons p ps ih =>
        obtain ⟨m,f⟩ := p
        simp only [join,Bool.or_eq_true,Bool.and_eq_true,ih,List.mem_cons]
        constructor
        · rintro (h|h|⟨p,hp,he⟩)
          · exact Or.inr ⟨(m,f),Or.inl rfl,h⟩
          · exact Or.inl h
          · exact Or.inr ⟨p,Or.inr hp,he⟩
        · rintro (h|⟨p,rfl|hp,he⟩)
          · exact Or.inr (Or.inl h)
          · exact Or.inl he
          · exact Or.inr (Or.inr ⟨p,hp,he⟩)
    apply Bool.eq_iff_iff.mpr
    rw [char]
    constructor
    · rintro (h|⟨p,hp,hm,hf⟩)
      · exact live z h
      · exact (valid p hp z hm).symm.trans hf
    · intro h
      rcases cover z h with hz | ⟨p,hp,hm⟩
      · exact Or.inl hz
      · exact Or.inr ⟨p,hp,hm,(valid p hp z hm).trans h⟩
  exact rep ▸ joinCost parts _ M L _ cheap (sparseCost points)

end Research.B2
#print axioms Research.B2.chain
#print axioms Research.B2.applyGate
#print axioms Research.B2.sparseCost
#print axioms Research.B2.assemble


