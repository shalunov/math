module

public import SeedTesting

@[expose] public section

/-! Positive tests, the failure branch and a deterministic, finite
repeat-until-success supply of unheralded pairs from independent trials. -/
open Matrix Finset
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
noncomputable section
namespace Marginal.Seed
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def State (ρ : Op X) := 0 ≤ ρ ∧ prob ρ 1 = 1

lemma trace_re {ρ : Op X} (h : State ρ) : Matrix.trace ρ = 1 := by
  apply Complex.ext
  · simpa [p_identity] using h.2
  · simpa using (Complex.nonneg_iff.mp h.1.posSemidef.trace_nonneg).2.symm

lemma prob_nonneg {ρ E : Op X} (h : 0 ≤ ρ) (e : 0 ≤ E) : 0 ≤ prob ρ E := by
  have hs : (CFC.sqrt E)ᴴ = CFC.sqrt E :=
    (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
  have ht := (h.posSemidef.conjTranspose_mul_mul_same (CFC.sqrt E)).trace_nonneg
  rw [hs,Matrix.mul_assoc,Matrix.trace_mul_comm (CFC.sqrt E),
      Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self _ e] at ht
  exact (Complex.nonneg_iff.mp ht).1

lemma prob_mono {ρ E F : Op X} (h : 0 ≤ ρ) (e : E ≤ F) : prob ρ E ≤ prob ρ F := by
  have h' := prob_nonneg h (sub_nonneg.mpr e)
  rw [prob,mul_sub,trace_sub,Complex.sub_re] at h'
  exact sub_nonneg.mp h'

lemma prob_bound {ρ : Op X} (h : State ρ) {E : Op X} (e : E ≤ 1) : prob ρ E ≤ 1 :=
  (prob_mono h.1 e).trans_eq h.2

lemma substate_nonneg {ρ : Op X} (h : State ρ) (K : Matrix Y X ℂ) :
    0 ≤ substate K ρ := (h.1.posSemidef.mul_mul_conjTranspose_same K).nonneg

lemma substate_bound {ρ : Op X} (h : State ρ) {K : Matrix Y X ℂ} (hK : Kᴴ*K ≤ 1) :
    prob (substate K ρ) 1 ≤ 1 := by
  rw [mass_relation,Matrix.mul_one]
  exact prob_bound h hK

lemma prob_add_smul (A B E : Op X) (c : ℝ) :
    prob (A + c • B) E = prob A E + c * prob B E := by
  simp [prob,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_smul]

/-- Blank product output if every attempt failed. -/
def dummy : Op Two := Matrix.single (false,false) (false,false) 1

lemma dummy_state : State dummy := by
  constructor
  · have h := (posSemidef_conjTranspose_mul_self dummy).nonneg
    simpa [dummy,Matrix.single_mul_single_same] using h
  · simp [p_identity,dummy]

/-- Here σ is a successful substate, not normalized; its trace is q.
Each new attempt keeps the good flag and otherwise discards this input
before trying the remaining independent copies. -/
def restart (σ : Op Two) : ℕ → Op Two
  | 0 => dummy
  | n+1 => σ + (1-prob σ 1) • restart σ n

lemma restart_state (σ : Op Two) (h : 0 ≤ σ) (hq : prob σ 1 ≤ 1) (n : ℕ) :
    State (restart σ n) := by
  induction n with
  | zero => exact dummy_state
  | succ n ih =>
    rw [restart]
    refine ⟨add_nonneg h (Matrix.PosSemidef.smul ih.1.posSemidef (sub_nonneg.mpr hq)).nonneg,?_⟩
    rw [prob_add_smul,ih.2]
    ring

lemma restart_bound {σ : Op Two} {p η : ℝ} (h : 0 ≤ σ) (hp : 0 < p)
    (hη : 0 < η) (hq : p ≤ prob σ 1) (hb : prob σ 1 ≤ 1)
    (hf : (1-η)*prob σ 1 ≤ prob σ Bell) (n : ℕ) :
    1-η-(1-p)^n ≤ prob (restart σ n) Bell := by
  induction n with
  | zero =>
    rw [pow_zero,restart]
    linarith [prob_nonneg dummy_state.1 Bell_valid.1]
  | succ n ih =>
    rw [restart,prob_add_smul,pow_succ]
    have h1 := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hb)
    have h2 := mul_le_mul_of_nonneg_left hq (pow_nonneg (sub_nonneg.mpr (hq.trans hb)) n)
    linarith

#print axioms restart_bound
end Marginal.Seed
end
