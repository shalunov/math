import FirstJump.MinimaBridge
import FirstJump.Estimates

/-! Apply the uniform estimate for one-based positive levels to the
zero-based oracle programs of the recovery. -/
open MeasureTheory Set Filter
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (rawCylinder rawCylinder_eq)
open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder)
open InvariantsUniversality.Chapter8.MissingMass (split)
open InvariantsUniversality.Chapter8.DegreeObstructions
open FirstJump.Attainment FirstJump.Observations
noncomputable section
namespace FirstJump.Recovery
set_option maxHeartbeats 350000
set_option maxRecDepth 4500
variable {J : ActualDegrees → ActualDegrees} {H : Coding.Field} {S : Coding.Schedule}

def pbits (p : List Bool) (i : Fin p.length) : Bool := p[i.val]

theorem pbits_eq (p : List Bool) : rawCylinder p = bitCylinder (pbits p) := by
  rw [rawCylinder_eq]
  ext x
  simp [bitCylinder,pbits]

def readTable (q : Selector) : FirstJump.Estimates.Selector := ⟨q.k,q.l,q.table⟩

def estField (D : Selection J) (n : ℕ) : FirstJump.Estimates.Field :=
  fun v w => (conditioned D.c).real {s | w.2 ∈ D.W (n-1) v s w.1}

theorem estimated_eq (D : Selection J) (S : Coding.Schedule) (p : List Bool)
    (n : ℕ) (q : Selector) (x w : Tape) :
    estimated (conditioned p) (conditioned D.c) fairHaar (fun R => (split R).1)
      (row (D.rows S x) Scalar.T w n) q =
    FirstJump.Estimates.expectation (pbits p) (readTable q) Scalar.T w
      (Coding.v S x) (estField D (n+1)) := by
  rw [estimated,conditioned,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    pbits_eq,FirstJump.Estimates.expectation]
  rfl

theorem restricted (A : Set Tape) (f : Tape → Tape → ℝ)
    (h : Continuous (fun b : Tape × A => f b.1 b.2)) :
    ContinuousOn (fun a : Tape × Tape => f a.1 a.2) (Prod.snd ⁻¹' A) := by
  let P : Set (Tape × Tape) := Prod.snd ⁻¹' A
  let g : P → Tape × A := fun a => (a.val.1,⟨a.val.2,a.property⟩)
  have cg : Continuous g := by
    have u : Continuous (fun a : P => a.val) := continuous_subtype_val
    exact u.fst.prodMk (u.snd.subtype_mk fun a => a.property)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact h.comp cg

def limitsOf (D : Selection J) (h : FirstJump.Estimates.Conclusion H S (estField D)) :
    Limits D S where
  value _ p n q a := FirstJump.Estimates.upper H S (pbits p) (n+1) (readTable q) a.1 a.2
  cont l hl p n q := restricted (Scalar.strip l)
    (FirstJump.Estimates.upper H S (pbits p) (n+1) (readTable q))
    (((h l hl _ (pbits p)).1 (n+1) (by omega) (readTable q)).2.1)
  lower l hl p n q x w hw := by
    rw [estimated_eq]
    exact ((h l hl _ (pbits p)).1 (n+1) (by omega) (readTable q)).2.2 x w hw
  separate l hl p x w z hw hz ne := by
    have g := ((h l hl _ (pbits p)).2 w hw z hz ne).1 (1/10) (by norm_num)
    obtain ⟨n,u,b⟩ := (g.and (eventually_ge_atTop 1)).exists
    refine ⟨n-1,fun q m => ?_⟩
    rw [Nat.sub_add_cancel b]
    exact (u x (readTable q) m).2
end FirstJump.Recovery
