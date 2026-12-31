import Predecessor.Deadline

/-! Theorem 1.1 in the ordinary monograph tape presentation. -/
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

open LeastPredecessor.Upper
open Filter (frequently_atTop)
variable {b w l a : ℕ} {W : Word}
set_option maxHeartbeats 2000000


theorem covers_generic (g : OneGeneric A G) (p : High W (failure A G i j k))
    (u : rawCylinder W = cell b w) (n : ℕ) :
    G ∈ cover (exprAt k) (exprAt i) (exprAt j) A b w n := by
  obtain ⟨f,d,q⟩ := cover_ce (exprAt k) (exprAt i) (exprAt j) A b w
  apply meet_open g ⟨f,d,n,(q n).symm⟩
  intro l
  obtain ⟨r,m,t,s⟩ := address_covers G l
  obtain ⟨a,h,z⟩ := deadline (r+n) p u
  obtain ⟨v,y,sub,X,hx⟩ := search_success t s z
  exact ⟨X,PiNat.mem_cylinder_iff.mpr (Agree.trans (sub hx) s.symm),r,v,y,hx⟩

theorem no_failure (g : OneGeneric A G) (p : High W (failure A G i j k)) : False := by
  obtain ⟨b,u⟩ := cell_of_word W
  choose D sub meas cost carry using fun n => cover_carries (covers_generic g p u n)
  have large (n) : Large W (D n) := by
    unfold Large
    rw [u]
    exact ⟨sub n,meas n,by linarith [cost n]⟩
  obtain ⟨R,⟨V,S,x⟩,hits⟩ := limsup_hits (measurable_failure _ _ _ _ _) p large
  obtain ⟨l,t⟩ := upper_random (exprAt k) (exprAt i) (exprAt j) b W.length x.2.2.2.1
  obtain ⟨n,h,r⟩ := frequently_atTop.mp hits l
  exact t n h (carry n R r V S x.1 x.2.1)

theorem theorem_one (A : Tape) : Printed A := by
  apply (localization_iff A).mpr
  rintro ⟨G,i,j,k,W,g,v⟩
  exact no_failure g v

theorem prescribed (A G : Tape) (h : OneGeneric A G) :
    ∀ᵐ R ∂fairHaar, Recovers A G R ∧
      IsLeast (bases (deg A) (deg (input A G R))) (deg (join (A,G))) :=
  simultaneous_least ((theorem_one A).1 G h)

theorem recover (A G : Tape) (h : OneGeneric A G) :
    ∀ᵐ R ∂fairHaar, ∀ V S, ActualTuringLe V (join (join (A,G),R)) →
      ActualTuringLe S (join (join (A,G),R)) → MartinLofRelative (join (A,V)) S →
      ActualTuringLe G (join (join (A,V),S)) → ActualTuringLe G (join (A,V)) :=
  (theorem_one A).1 G h

theorem least (A : Tape) :
    ∀ᶠ G in residual Tape, ∀ᵐ R ∂fairHaar,
      IsLeast (bases (deg A) (deg (join (join (A,G),R)))) (deg (join (A,G))) :=
  (theorem_one A).2

theorem degree_reader (A G : Tape) (h : OneGeneric A G) :
    ∀ᵐ R ∂fairHaar, reader (deg A) (deg (input A G R)) = deg (join (A,G)) :=
  (prescribed A G h).mono fun _ p => reader_exact p.2

end LeastPred
