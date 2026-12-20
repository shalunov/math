module
public import SKSlots

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Matrix
def dB (e : Pair n) (f : Bonds n → ℂ) (J : Bonds n) :=
  deriv (fun t => f (shiftJ J e t)) 0

/-- Slots are consumed in list order. Repetitions are permitted. -/
noncomputable def mixed : List (Pair n) → (Bonds n → ℂ) → Bonds n → ℂ
  | [], f => f
  | e::es, f => mixed es (dB e f)

def scoreRate (b : ℝ) (r : ℕ) := b^r * r.factorial

theorem slot_iter {b : ℝ} (es : List (Pair n)) (k r : ℕ) {f : Bonds n → ℂ}
    (h : Slots b (es.length + k) (r+1) (scoreRate b r) f) :
    Slots b k (↑(r+es.length)+1) (scoreRate b (r+es.length)) (mixed es f) := by
  induction es generalizing r f with
  | nil => simpa [mixed] using h
  | cons e es ih =>
    rw [List.length_cons,Nat.succ_add,Slots] at h
    obtain ⟨g,dg,bg⟩ := h.2 e
    have de : dB e f = g := funext fun J => (dg J).deriv
    have q := ih (r+1) (f := g) (by
      rw [Nat.cast_add,Nat.cast_one,show scoreRate b (r+1) = b*(r+1)*scoreRate b r by
        simp only [scoreRate,Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one];ring]
      exact bg)
    rw [mixed,de,List.length_cons,show r+(es.length+1) = r+1+es.length by omega]
    exact q

def skTrace (Γ β : ℝ) (A : Mat (Cube n)) (J : Bonds n) :=
  trace (rho (potential J) Γ β * A)

theorem sk_block {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) (A : Mat (Cube n)) :
    skTrace Γ β A = block Γ β A [] := by
  funext J
  rw [skTrace,rho,gibbs_formula,Z_trace (basis _ _),Matrix.smul_mul,trace_smul,
    smul_eq_mul,block,trace_nil hg hb,div_eq_mul_inv,mul_comm]

theorem mixed_budget {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)}
    (ha : monUnit A) (es : List (Pair n)) (k : ℕ) :
    Slots (2*slotCost n β) k (es.length+1) (scoreRate (2*slotCost n β) es.length)
      (mixed es (skTrace Γ β A)) := by
  rw [sk_block hg hb A]
  have q := slot_iter (b := 2*slotCost n β) es k 0 (f := block Γ β A [])
    (by simpa [scoreRate] using block_slots hg hb (es.length+k) ha [])
  simpa only [zero_add] using q

theorem microscopic_slots {Γ β : ℝ} (hg : 0 ≤ Γ) (hb : 0 ≤ β) {A : Mat (Cube n)}
    (ha : stringUnit A) (es : List (Pair n)) (J : Bonds n) :
    ‖mixed es (skTrace Γ β A) J‖ ≤
      (2 * β)^es.length * es.length.factorial * (Real.sqrt n)⁻¹ ^ es.length ∧
    ∀ e, HasDerivAt (fun t => mixed es (skTrace Γ β A) (shiftJ J e t))
      (dB e (mixed es (skTrace Γ β A)) J) 0 := by
  have q := mixed_budget hg hb (string_mon ha) es 1
  rw [Slots] at q
  constructor
  · refine (q.1 J).trans_eq ?_
    rw [scoreRate,slotCost,← mul_assoc,mul_pow,mul_right_comm]
  · intro e
    obtain ⟨g,dg,_⟩ := q.2 e
    rw [dB,(dg J).deriv]
    exact dg J

-- REPORTS
end SK
end
end
#check SK.slot_iter
#print axioms SK.slot_iter
#check SK.sk_block
#print axioms SK.sk_block
#check SK.mixed_budget
#print axioms SK.mixed_budget
#check SK.microscopic_slots
#print axioms SK.microscopic_slots
