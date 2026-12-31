import MartinLR.Recovery.DepthBudget
open IU16410 IU823FO IU821FO IU8111 IU8114
open Classical RR.Internal RR.Internal.Rounding FirstJump.Coding.Internal
noncomputable section
namespace MartinLR.Recovery.Signed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {s f : Fn M} {x y r t R : Real M} {n m d i j l k : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}
variable {a b c e p q u z w B : N M} {g h : Fn M}
variable {P Q : N M → Prop} {G : Γ → Fn M}
variable {H : N M → Real M → N M → Fn M}
variable {Z : N M → Real M} {Z' : Γ → N M → Real M}

open FirstJump FirstJump.Minima.Internal FirstJump.Internal.Shifted
variable {U V : Real M} {Φ : Real M → M.obj}
variable {β C τ μ : Real M → Real M} {o : AddressOrder M}

def data (C : Real M → Real M) (i : N M) :=
  Majorants.Internal.L2.grid (tables C) (chartRow i)

theorem cone (ad : AD M) (dc : DC M) (f : DegreeMap Φ)
    (growth : OnCone (Raises Φ)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness Φ y m (evenPart m))) :
    ∃ H E i g β C τ μ, ProjectionData Φ o H E i g β C τ μ ∧
      Clock (strong (data C i)) ∧
      (∀ d m, Later fun q => stretch (totalCost (data C i) d m q) (target d) ≤
        stretch (mass q) (width (strong (data C i)) d)) ∧
      OnCone (Triangle.OuterSuccess (strong (data C i)) β C τ μ i o Φ) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,p⟩ := shifted_majorants ad dc f growth o c
  have h : Majorant (data C i) := p.grid
  have k := strong_clock h.internal
  exact ⟨H,E,i,g,β,C,τ,μ,p,k,depth_budget h,Triangle.outer_success ad dc f growth p.source k⟩

theorem cone_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ, ProjectionData (pull M G) o H E i g β C τ μ ∧
      Clock (strong (data C i)) ∧
      (∀ d m, Later fun q => stretch (totalCost (data C i) d m q) (target d) ≤
        stretch (mass q) (width (strong (data C i)) d)) ∧
      OnCone (Triangle.OuterSuccess (strong (data C i)) β C τ μ i o (pull M G)) :=
  cone ad dc (pull_degree f) growth o c
end MartinLR.Recovery.Signed
