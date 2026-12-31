import Predecessor.Programs
/-! Actual degrees with the join induced by the Chapter 8 interleaving.
The order instance is local to this namespace. -/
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


abbrev deg (X : Tape) : ActualDegrees := actualDegree X

theorem names (v : ActualDegrees) : ∃ X, deg X = v := actualDegree_surjective v

def Below (v w : ActualDegrees) :=
  ∃ V W, deg V = v ∧ deg W = w ∧ ActualTuringLe V W

theorem below_iff {X Y : Tape} : Below (deg X) (deg Y) ↔ ActualTuringLe X Y := by
  constructor
  · rintro ⟨V,W,v,w,l⟩
    exact ((actualDegree_eq_iff V X).mp v).2.trans
      (l.trans ((actualDegree_eq_iff W Y).mp w).1)
  exact fun l => ⟨X,Y,rfl,rfl,l⟩

def supDegree : ActualDegrees → ActualDegrees → ActualDegrees :=
  Quotient.lift₂ (s₁:=actualDegreeSetoid) (s₂:=actualDegreeSetoid)
    (fun X Y => deg (join (X,Y))) (by
      intro a b c d h k
      exact (actualDegree_eq_iff _ _).mpr ⟨join_mono h.1 k.1,join_mono h.2 k.2⟩)

scoped instance degreeOrder : SemilatticeSup ActualDegrees where
  le := Below
  le_refl v := by
    obtain ⟨x,rfl⟩ := names v
    exact below_iff.mpr (ActualTuringLe.refl x)
  le_trans v w z := by
    obtain ⟨x,rfl⟩ := names v
    obtain ⟨y,rfl⟩ := names w
    obtain ⟨u,rfl⟩ := names z
    exact fun l r => below_iff.mpr ((below_iff.mp l).trans (below_iff.mp r))
  le_antisymm v w := by
    obtain ⟨x,rfl⟩ := names v
    obtain ⟨y,rfl⟩ := names w
    exact fun l r => (actualDegree_eq_iff _ _).mpr ⟨below_iff.mp l,below_iff.mp r⟩
  sup := supDegree
  le_sup_left v w := by
    obtain ⟨x,rfl⟩ := names v
    obtain ⟨y,rfl⟩ := names w
    exact below_iff.mpr (join_projects x y).1
  le_sup_right v w := by
    obtain ⟨x,rfl⟩ := names v
    obtain ⟨y,rfl⟩ := names w
    exact below_iff.mpr (join_projects x y).2
  sup_le v w z := by
    obtain ⟨x,rfl⟩ := names v
    obtain ⟨y,rfl⟩ := names w
    obtain ⟨u,rfl⟩ := names z
    exact fun l r => below_iff.mpr (join_upper (below_iff.mp l) (below_iff.mp r))

theorem degree_le {X Y : Tape} : deg X ≤ deg Y ↔ ActualTuringLe X Y := below_iff
theorem degree_sup (X Y : Tape) : deg X ⊔ deg Y = deg (join (X,Y)) := rfl

def RandomOver (v : ActualDegrees) (S : Tape) :=
  ∃ V, deg V = v ∧ MartinLofRelative V S

theorem random_iff : RandomOver (deg V) S ↔ MartinLofRelative V S := by
  constructor
  · rintro ⟨X,d,h⟩
    have u := ((actualDegree_eq_iff X V).mp d).2
    exact fun p c => h p (recursive_oracle_mono u c)
  exact fun h => ⟨_,rfl,h⟩

def bases (a x : ActualDegrees) : Set ActualDegrees :=
  {v | a ≤ v ∧ ∃ S, RandomOver v S ∧ v ⊔ deg S = x}

theorem least_of_recovers (h : Recovers A G R) (r : MartinLofRelative (join (A,G)) R) :
    IsLeast (bases (deg A) (deg (input A G R))) (deg (join (A,G))) := by
  refine ⟨⟨degree_le.mpr (join_projects A G).1,R,random_iff.mpr r,rfl⟩,?_⟩
  rintro v ⟨l,S,rand,e⟩
  obtain ⟨V,rfl⟩ := names v
  have u := degree_le.mp l
  have p : ActualTuringLe V (input A G R) :=
    degree_le.mp (le_sup_left.trans e.le)
  have q : ActualTuringLe S (input A G R) :=
    degree_le.mp (le_sup_right.trans e.le)
  have d : ActualTuringLe (join (A,V)) V := join_upper u (ActualTuringLe.refl _)
  have t : MartinLofRelative (join (A,V)) S :=
    fun f g => random_iff.mp rand f (recursive_oracle_mono d g)
  have s : ActualTuringLe G (input A V S) := by
    apply degree_le.mp
    change deg G ≤ (deg A ⊔ deg V) ⊔ deg S
    rw [sup_eq_right.mpr l,e]
    change deg G ≤ (deg A ⊔ deg G) ⊔ deg R
    exact le_sup_right.trans le_sup_left
  exact degree_le.mpr (join_upper u ((h V S p q t s).trans d))

theorem simultaneous_least (p : ∀ᵐ R ∂fairHaar, Recovers A G R) :
    ∀ᵐ R ∂fairHaar, Recovers A G R ∧
      IsLeast (bases (deg A) (deg (input A G R))) (deg (join (A,G))) := by
  filter_upwards [p,martinLofRelative_conull (join (A,G))] with R h r
  exact ⟨h,least_of_recovers h r⟩

end LeastPred
