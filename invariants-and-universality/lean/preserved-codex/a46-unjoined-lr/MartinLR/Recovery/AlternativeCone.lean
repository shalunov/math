import MartinLR.Recovery.Obstruction
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed
open FirstJump.Coding.Internal (Clock vd Later)
variable {Φ : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

open Triangle RR.Internal.Cubical
variable {D f h B : Real M} {e l p : N M}

theorem alternative_cone_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ U, ProjectionData (pull M G) o H E i g β C τ μ ∧
      Pieces C i U ∧ OnCone (Alternative E β C τ μ i o (pull M G) U) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,U,p,v,h⟩ := observation_cone_graph ad dc f growth o c
  obtain ⟨b,t⟩ := family_base (candidates_def p U)
  obtain ⟨y,q⟩ := onCone_inter h growth
  refine ⟨H,E,i,g,β,C,τ,μ,U,p,v,join b y,fun x d => ?_⟩
  obtain ⟨r,u⟩ := q x ((join_r b y).trans d)
  exact alternative r (t x ((join_l b y).trans d)) u

end MartinLR.Recovery.Hidden
