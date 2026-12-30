import FirstJump.Shifted.Simulation
import FirstJump.Majorants
import IUYuStageNames

/-! Feed the actual finite record simulation to the analytic majorant theorem.
Levels in the monograph start at 0, with budget 2^(-n-1). -/
open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 1400
open RR.Cube (Point)
open InvariantsUniversality.InvariantChoice.FiniteHead (actualPairEvent_ae_prod_iff)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)
open InvariantsUniversality.Chapter8.RawBudgetGame (Word rawCylinder)
open ProbabilityTheory (cond cond_apply)

def conditionCell (i : Index) := rawCylinder i.2.1
def height (i : Index) := i.2.2 + 1
def cap (i : Index) := (2 : ℝ)⁻¹ ^ height i
def E (i : Index) := Majorants.event fairHaar cylinder (run i) (cap i)
def B := Majorants.trimmedB fairHaar cylinder conditionCell height run
abbrev Parameters := Majorants.Family (fairHaar.prod fairHaar) cap B

theorem cell_pos (w : Word) : 0 < fairHaar.real (rawCylinder w) := by
  rw [word_mass]
  positivity

theorem cell_nonzero (i : Index) : fairHaar (conditionCell i) ≠ 0 := by
  intro e
  have u := cell_pos i.2.1
  change 0 < (fairHaar (conditionCell i)).toReal at u
  simp [e] at u

theorem high_iff (C : Word) (S : Set Tape) :
    High C S ↔ (99/100 : ℝ) < (cond fairHaar (rawCylinder C)).real S := by
  rw [High,← lt_div_iff₀ (cell_pos C)]
  simp only [Measure.real,cond_apply (rawCylinder_open C).measurableSet,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]

theorem raw_eq (i : Index) {z : Data} (h : Regular z.1.2 z.2.2) :
    Majorants.Trim.raw cylinder (run i) z = rowOpen i.1 (oracle z) i.2.2 := by
  ext u
  simp only [Majorants.Trim.raw,Set.mem_iUnion,Majorants.Trim.piece,Set.mem_ofPred_eq]
  exact run_raw i h u

theorem event_open (i : Index) : IsOpen (E i) :=
  Majorants.event_open fairHaar cylinder (run i) (cap i) cylinder_open (run_open i)

theorem event_exact (i : Index) {b : Tape} {p : Point} {m s : Tape} (h : Regular p s)
    (u : fairHaar (rowOpen i.1 (join (Y b p s,m)) i.2.2) ≤ fairTestBudget i.2.2) :
    {t | (((b,p),(m,t)),s) ∈ E i} = rowOpen i.1 (join (Y b p s,m)) i.2.2 := by
  let z : Data := ((b,p),m,s)
  have v := raw_eq i (z:=z) h
  have mass : fairHaar.real (Majorants.Trim.raw cylinder (run i) z) ≤ cap i := by
    rw [v]
    have k := ENNReal.toReal_mono (by simp [fairTestBudget]) u
    simpa only [fairTestBudget,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_ofNat,
      cap,height,Measure.real,oracle,z] using k
  exact (Majorants.event_eq fairHaar cylinder (run i)
    (z:=(b,p)) (m:=m) (s:=s) (run_ready i (z:=z) h) mass).trans v

theorem good_event {b : Tape} {p : Point} {r s : Tape} {a j : ℕ}
    (h : GoodRows b p r a j s) (C : Word) (n : ℕ) :
    {u | (((b,p),(minimum b p,u)),s) ∈ E (j,C,n)} =
      rowOpen j (join (Y b p s,minimum b p)) n :=
  event_exact (j,C,n) h.1 (h.2 n).2.2

theorem good_containment {b : Tape} {p : Point} {r s : Tape} {a j : ℕ}
    (h : GoodRows b p r a j s) (C : Word) (n : ℕ) :
    fairHaar (rowOpen a (join (r,s)) n \ {u | (((b,p),(minimum b p,u)),s) ∈ E (j,C,n)}) = 0 := by
  rw [good_event h]
  exact (h.2 n).2.1

theorem B_eq (i : Index) (b : Tape) (p : Point) (m u : Tape) :
    B i ((b,p),m,u) = (cond fairHaar (conditionCell i)).real {s | (((b,p),(m,u)),s) ∈ E i} := rfl

theorem majorants :
    (∀ i, LowerSemicontinuous (B i)) ∧
    (∀ i z, B i z ∈ Icc 0 1) ∧
    (∀ i z m, (∫ u, B i (z,m,u) ∂fairHaar) ≤ cap i) ∧ Nonempty Parameters :=
  Majorants.tape_majorants fairHaar cylinder conditionCell height run cell_nonzero cylinder_open run_open

end
end FirstJump.Shifted
