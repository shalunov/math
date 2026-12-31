import Predecessor.Programs
/-! Meeting the union at each level. A successful search need only
land inside its target cylinder, not on the point witnessing termination. -/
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

open FirstJump.Prescribed (Meets Fits native_open cover)
open InvariantsUniversality.JPCube (exists_prefix)
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_at)

/-- Project any family of committed cylinders to an effective open set. -/
def EffectiveOpen (A : Tape) (U : Set Tape) :=
  ∃ p : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle A) p ∧ ∃ j, U = oracleEnumeratedLevel p j

theorem effective_meets {P : ℕ → Prop} (p : RR.Enum.Semi (tapeOracle A) P) :
    EffectiveOpen A {x | Meets P x} := by
  obtain ⟨u,h,t⟩ := native_open p
  exact ⟨u,h,0,Set.ext fun x => (t x).symm⟩

theorem meet_open (g : OneGeneric A G) {U : Set Tape} (h : EffectiveOpen A U)
    (p : ∀ l, ∃ x, x ∈ PiNat.cylinder G l ∧ x ∈ U) : G ∈ U := by
  obtain ⟨f,t,j,rfl⟩ := h
  rcases g f t j with u|⟨k,d⟩
  · exact u
  obtain ⟨x,v,w⟩ := p k
  exact (Set.disjoint_left.mp d v w).elim

theorem meet_committed (g : OneGeneric A G) {ι : Type*} {commit : ι → Prop}
    {U : ι → Set Tape} (op : EffectiveOpen A (⋃ j, ⋃ (_ : commit j), U j))
    (s : ∀ l, ∃ j, commit j ∧ (U j).Nonempty ∧ U j ⊆ PiNat.cylinder G l) :
    ∃ j, commit j ∧ G ∈ U j := by
  have p := meet_open g op (fun l => by
    obtain ⟨j,h,⟨x,t⟩,k⟩ := s l
    exact ⟨x,k t,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨h,t⟩⟩⟩)
  simpa only [mem_iUnion,exists_prop] using p

theorem meet_prefix (g : OneGeneric A G) {P : ℕ → Prop} (e : RR.Enum.Semi (tapeOracle A) P)
    (s : ∀ w, Fits G w → ∃ x, Fits x w ∧ Meets P x) : Meets P G := by
  apply meet_open g (effective_meets e)
  intro l
  obtain ⟨w,d,p⟩ := cover G l
  obtain ⟨x,r,q⟩ := s w p
  refine ⟨x,PiNat.mem_cylinder_iff.mpr ?_,q⟩
  intro a h
  rw [← d] at h
  exact FirstJump.Prescribed.tape_eq ((r a h).trans (p a h).symm)

theorem meet_or_avoid {U : Set Tape} (h : IsOpen U) :
    ∀ᶠ g in residual Tape, g ∈ U ∨ ∃ n, Disjoint (PiNat.cylinder g n) U := by
  have p : Dense (U ∪ (closure U)ᶜ) := by
    intro g
    by_cases u : g ∈ closure U
    · exact closure_mono subset_union_left u
    exact subset_closure (Or.inr u)
  filter_upwards [residual_of_dense_open (h.union isClosed_closure.isOpen_compl) p] with g v
  rcases v with t|q
  · exact Or.inl t
  obtain ⟨n,_,l⟩ := exists_prefix isClosed_closure.isOpen_compl q 0
  exact Or.inr ⟨n,Set.disjoint_left.mpr fun _ a b => l a (subset_closure b)⟩

theorem generic_residual (A : Tape) : ∀ᶠ G in residual Tape, OneGeneric A G := by
  have h : ∀ᶠ g in residual Tape, ∀ e n : ℕ,
      let U := oracleEnumeratedLevel (denote (tapeNat A) (exprAt e)) n
      g ∈ U ∨ ∃ j, Disjoint (PiNat.cylinder g j) U :=
    eventually_countable_forall.mpr fun _ => eventually_countable_forall.mpr fun _ =>
      meet_or_avoid (oracleEnumeratedLevel_open _ _)
  filter_upwards [h] with g s
  intro p v n
  obtain ⟨e,l⟩ := (tape_evaluator_exact _ _).mp v
  have eqn : p = denote (tapeNat A) (exprAt e) := by
    funext i
    apply Part.ext
    intro a
    exact (l i a).symm.trans ((tape_denotation _ _).2 i a)
  rw [eqn]
  exact s e n

end LeastPred
