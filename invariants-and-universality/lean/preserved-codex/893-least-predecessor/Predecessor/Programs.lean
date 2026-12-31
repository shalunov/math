import FirstJump.Prescribed.Literal
import FirstJump.Shifted.Density

/-! Arbitrary partial programs in the Chapter 8 presentation. Totality
is required only for the actual forward and reverse calls on a failure. -/
open Set MeasureTheory
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open FirstJump.Prescribed (OneGeneric)
open FirstJump.Shifted (High density)
noncomputable section
namespace LeastPred
variable {A G R V S : Tape} {i j k n : ℕ}
set_option maxHeartbeats 900000
set_option maxRecDepth 3500


def input (A G R : Tape) := join (join (A,G),R)
def Runs (e : ℕ) (X Y : Tape) := MatchesTape (exprAt e) X Y

theorem runs_iff (X Y : Tape) : (∃ e, Runs e X Y) ↔ ActualTuringLe Y X := by
  rw [← tape_compiler]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨_,h⟩
  rintro ⟨c,h⟩
  exact ⟨exprIndex c,by simpa only [Runs, exprAt_index] using h⟩

/-- This measurable extension is used only under a graph membership check. -/
def readBit (e : ℕ) (X : Tape) : Tape := fun n =>
  if Evaluates (tapeNat X) (exprAt e) n 1 then true else false

theorem Runs.read {X Y : Tape} (r : Runs i X Y) : readBit i X = Y := by
  funext n
  have a := r n
  change Evaluates (tapeNat X) (exprAt i) n (Y n).toNat at a
  cases h : Y n <;> rw [h] at a
  · have d : ¬ Evaluates (tapeNat X) (exprAt i) n 1 := fun p =>
      Nat.one_ne_zero (evaluates_unique p a)
    simp only [readBit,ite_eq_right d]
  · simp only [readBit,ite_eq_left (show Evaluates (tapeNat X) (exprAt i) n 1 from a)]

theorem read_measurable (e : ℕ) : Measurable (readBit e) := by
  apply Measurable.of_eval
  intro n
  have h : MeasurableSet {x : Tape | Evaluates (tapeNat x) (exprAt e) n 1} :=
    tapeNat_continuous.measurable (evaluates_borel _ _ _)
  exact Measurable.ite h measurable_const measurable_const

def Fails (A G R : Tape) (i j k : ℕ) (V S : Tape) :=
  Runs i (input A G R) V ∧ Runs j (input A G R) S ∧
  Runs k (input A V S) G ∧ MartinLofRelative (join (A,V)) S ∧ ¬ActualTuringLe G (join (A,V))

def failure (A G : Tape) (i j k : ℕ) : Set Tape :=
  {R | ∃ V S, Fails A G R i j k V S}

theorem failure_iff : R ∈ failure A G i j k ↔
    Fails A G R i j k (readBit i (input A G R)) (readBit j (input A G R)) := by
  constructor
  · rintro ⟨V,S,h⟩
    rw [h.1.read,h.2.1.read]
    exact h
  exact fun h => ⟨_,_,h⟩

theorem measurable_failure (A G : Tape) (i j k : ℕ) : MeasurableSet (failure A G i j k) := by
  let X := input A G
  let v := readBit i ∘ X
  let s := readBit j ∘ X
  have a : Measurable X := join_continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have b : Measurable v := (read_measurable i).comp a
  have c : Measurable s := (read_measurable j).comp a
  have d : Measurable (fun r => join (A,v r)) :=
    join_continuous.measurable.comp (measurable_const.prodMk b)
  have e := d.prodMk c
  have q : MeasurableSet {r | ActualTuringLe G (join (A,v r))} := by
    simp only [← tape_compiler]
    exact compilesTape_measurable _ _ measurable_const d
  rw [show failure A G i j k = {r | Fails A G r i j k (v r) (s r)} from
    Set.ext fun _ => failure_iff]
  exact (matchesTape_measurable _ _ a b (exprAt i)).inter
    ((matchesTape_measurable _ _ a c (exprAt j)).inter
    ((matchesTape_measurable _ _ (join_continuous.measurable.comp e) measurable_const
      (exprAt k)).inter ((e martinLofRelative_borel).inter q.compl)))

/-- Simultaneous recovery for all real outputs at the sample R. -/
def Recovers (A G R : Tape) :=
  ∀ V S, ActualTuringLe V (input A G R) → ActualTuringLe S (input A G R) →
    MartinLofRelative (join (A,V)) S → ActualTuringLe G (input A V S) →
      ActualTuringLe G (join (A,V))

theorem recovers_iff : Recovers A G R ↔ ∀ i j k, R ∉ failure A G i j k := by
  constructor
  · rintro h i j k ⟨V,S,p,q,r,t,n⟩
    exact n (h V S ((runs_iff _ _).mp ⟨i,p⟩) ((runs_iff _ _).mp ⟨j,q⟩) t
      ((runs_iff _ _).mp ⟨k,r⟩))
  intro h V S p q t l
  obtain ⟨i,u⟩ := (runs_iff _ _).mpr p
  obtain ⟨j,v⟩ := (runs_iff _ _).mpr q
  obtain ⟨k,w⟩ := (runs_iff _ _).mpr l
  exact Classical.byContradiction fun n => h i j k ⟨V,S,u,v,w,t,n⟩

theorem ae_recovers_iff (A G : Tape) :
    (∀ᵐ R ∂fairHaar, Recovers A G R) ↔ ∀ i j k, fairHaar (failure A G i j k) = 0 := by
  simp only [recovers_iff,ae_all_iff]
  simp only [ae_iff,not_not,Set.ofPred_mem_eq]

theorem localize (h : ¬∀ᵐ R ∂fairHaar, Recovers A G R) :
    ∃ i j k W, High W (failure A G i j k) := by
  rw [ae_recovers_iff] at h
  push Not at h
  obtain ⟨i,j,k,h⟩ := h
  obtain ⟨W,l⟩ := density (measurable_failure A G i j k) (pos_iff_ne_zero.mpr h)
  exact ⟨i,j,k,W,l⟩

end LeastPred
