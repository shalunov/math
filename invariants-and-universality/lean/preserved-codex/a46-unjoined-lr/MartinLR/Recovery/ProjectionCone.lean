import MartinLR.Recovery.Strip
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

namespace Triangle
open RR.Internal.Rounding RR.Internal.Cubical
variable {p q u v h l L R X Y Z B : N M}
local infixl:65 " +ₙ " => plus
local infixl:70 " *ₙ " => times

open FirstJump
variable {F : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

def Located (a : Fn M) (β C τ μ : Real M → Real M) (i : N M)
    (o : AddressOrder M) (F : Real M → M.obj) (K : N M → Real M → Prop) (x : Real M) :=
  ∃ z h n j, MarkAt (Blocks LexLE o.Lex) x (join z h) ∧ Strip n z ∧ K j h ∧
    EffectivelyClosed x (fun w => Strip n (evenPart w) ∧ K j (oddPart w)) ∧
    ∀ f, F x = degree f → ∃ e w, NearFull (Success a β C τ μ i x (join z h) f e) w

theorem located (u : OnCone (OuterSuccess a β C τ μ i o F))
    (b : Budget U) {K : N M → Real M → Prop} (e : ∀ j z, K j z ↔ ¬OpenAt U j z) :
    OnCone (Located a β C τ μ i o F K) := by
  obtain ⟨y,p⟩ := u
  refine ⟨join y U,fun x g => ?_⟩
  obtain ⟨z,h,v⟩ := p x ((join_l _ _).trans g)
  obtain ⟨z,t,rfl⟩ := join_surj z
  obtain ⟨j,d,q⟩ := hidden_piece h.1 ((join_r _ _).trans g) b e
  obtain ⟨n,r⟩ := strip_exists (vanLambalgen.mp h.1).1
  let l := Reader.self x
  exact ⟨z,t,n,j,h,r,d,ec_inter (l.even.pull (strip_closed x n)) (l.odd.pull q),v⟩

def schedule (C : Real M → Real M) (i : N M) :=
  Coding.Internal.plan (Majorants.Internal.L2.grid (tables C) (chartRow i))

theorem projection_cone (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness F y m (evenPart m))) :
    ∃ H E i g β C τ μ, ProjectionData F o H E i g β C τ μ ∧
      OnCone (OuterSuccess (schedule C i) β C τ μ i o F) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,p⟩ := shifted_majorants ad dc f growth o c
  exact ⟨H,E,i,g,β,C,τ,μ,p,outer_success ad dc f growth p.source p.clock⟩

theorem projection_cone_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ, ProjectionData (pull M G) o H E i g β C τ μ ∧
      OnCone (OuterSuccess (schedule C i) β C τ μ i o (pull M G)) :=
  projection_cone ad dc (pull_degree f) growth o c
end Triangle
end MartinLR.Recovery
