import RR.Reading
open MeasureTheory Set Filter
open scoped Classical
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR.Transport RR.Enum RR.Cells
namespace RR.Process
noncomputable section

def len (j : ℕ) := j.unpair.1.unpair.1
def path (j : ℕ) := j.unpair.1.unpair.2
def out (j : ℕ) := j.unpair.2
def block (j : ℕ) := cell (len j) (path j).testBit

def query (k n a : ℕ) :=
  Nat.pair (Nat.pair (Nat.pair n a) k) (Nat.pair (2^(k+4)-1) (2^n*2^(k+4)))

def read (X : Record) (k : ℕ) := ∃ n a, Cube.bits X a n ∧ Nat.pair 0 (query k n a) ∈ X

theorem read_test : Test read := by
  unfold read
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold Cube.bits
    apply test_all (fun _ => projR .left)
    exact test_mem fun _ => .pair (.const 1) (.pair .right (digit_r (projR .left) .right))
  unfold query
  exact test_mem fun _ => .pair (.const 0) (.pair (.pair (.pair (projR .left) .right)
    (projL .left)) (.pair (.diff (twoPow (.sum (projL .left) (.const 4))) (.const 1))
      (product (twoPow (projR .left)) (twoPow (.sum (projL .left) (.const 4))))))

variable {I : Type} [Fintype I] {m : ℕ} [NeZero m] (P : Process I m)

def moment (j : ℕ) := P.mass (out j) (block j)

/-- The same record for every sample. Integer pairs encode strict positive mass tests. -/
def parameter : Record := {p | (p.unpair.2.unpair.1 : ℝ) <
    p.unpair.2.unpair.2 * P.moment p.unpair.1}

omit [NeZero m] in
theorem query_exact (k n a : ℕ) :
    query k n a ∈ P.parameter ↔ P.test k (cell n a.testBit) := by
  simp only [parameter,mem_ofPred_eq,query,Nat.unpair_pair,moment,block,len,path,out,
    test,cell_mass,risk]
  rw [Nat.cast_sub (by exact Nat.one_le_pow _ _ (by decide : 0 < 2))]
  push_cast
  rw [inv_pow]
  field_simp

omit [NeZero m] in
theorem read_exact (v : Tape) (k : ℕ) :
    read (columns P.parameter (graph v)) k ↔ v ∈ accept (P.test k) := by
  constructor
  · rintro ⟨n,a,t,g⟩
    have h : ∀ i < n, a.testBit i = v i := fun i hi =>
      Prediction.same_bit ((graph_pair _ _ _).mp ((col_one _ _ _).mp (t i hi)))
    exact ⟨n,(same h) ▸ (P.query_exact k n a).mp ((col_zero _ _ _).mp g)⟩
  rintro ⟨n,u⟩
  obtain ⟨a,_,h⟩ := bit_cover v n
  refine ⟨n,a,fun i hi => (col_one _ _ _).mpr ((graph_pair _ _ _).mpr
    (congrArg Bool.toNat (h i hi))),(col_zero _ _ _).mpr ((P.query_exact _ _ _).mpr ?_)⟩
  rwa [same h]

/-- Almost surely off B, the parameter and the sample enumerate the entire
appended graph. The finite list of false positives may depend on v. -/
theorem reverse : ∀ᵐ v ∂fairHaar, v ∉ P.B →
    Reduces (P.H v) (columns P.parameter (graph v)) := by
  filter_upwards [ae_all_iff.mpr P.correct_ae,P.suspect_finite] with v h z
  intro u
  obtain ⟨d,a⟩ := finite_mask z.toFinset
  have e (k : ℕ) : k ∈ mask d ↔ v ∈ P.no k ∩ accept (P.test k) := by
    rw [a,Set.Finite.coe_toFinset]
    rfl
  have q : Test (fun X k => read X k ∧ k ∉ mask d) :=
    read_test.and (test_check fun _ => (bit (.const d) .id).not)
  refine ⟨_,q,?_⟩
  ext k
  change read (columns P.parameter (graph v)) k ∧ k ∉ mask d ↔ k ∈ P.H v
  rw [P.read_exact]
  constructor
  · exact fun ⟨t,l⟩ => by_contra fun b => l ((e k).mpr ⟨⟨u,b⟩,t⟩)
  exact fun t => ⟨h k ⟨u,t⟩,fun w => ((e k).mp w).1.2 t⟩
end
end RR.Process
