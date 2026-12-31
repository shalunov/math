import MartinLR.Recovery.NoConflict
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}} {F : Real M → M.obj}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600

open FirstJump Signed Hidden Triangle RR.Internal.Cubical

/-- Finite projection onto the first row of a random mark with arbitrary
internally well-ordered hidden addresses. The second test oracle can be
any real computable from the join of the base and the whole mark. -/
theorem finite_projection (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    OnCone (Minima.Internal.At F (fun y v => TLe (IU8114.jump y) v)) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,U,p,v,u⟩ := recovery_cone ad dc f growth o c
  obtain ⟨b,t⟩ := family_base (candidates_def p U)
  obtain ⟨y,q⟩ := onCone_inter u growth
  refine ⟨join b y,fun x d => ?_⟩
  obtain ⟨a,r⟩ := q x ((join_r b y).trans d)
  have h : Observations E β C τ μ i o F U x := by
    obtain ⟨z,h,n,j,m,s,w,k,e⟩ := a
    refine ⟨z,h,n,j,m,s,w,k,priced ad p v s (vanLambalgen.mp m.1).1 j,fun f l => ?_⟩
    obtain ⟨e₀,R,b₀⟩ := e f l
    obtain ⟨D,g₁,g₂,g₃,g₄⟩ := Triangle.named_observations b₀
    refine ⟨e₀,R,D,b₀,g₁,g₂,g₃,g₄,fun n k h => ?_⟩
    apply Triangle.true_price ad p (strong_clock p.grid.internal) b₀
    simpa only [Triangle.HighCut,lo_cp,hi_cp] using (g₃ _ _).mp h
  have w := alternative h (t x ((join_l b y).trans d)) r
  obtain ⟨z,l⟩ := f.2.1 x
  exact ⟨z,l,alternative_jump ad p v w z l⟩

theorem finite_projection_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    OnCone (Minima.Internal.At (pull M G) (fun y v => TLe (IU8114.jump y) v)) :=
  finite_projection ad dc (pull_degree f) growth o c

end MartinLR.Recovery
