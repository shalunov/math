import MartinLR.Recovery.Vertices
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
open FirstJump.Coding.Internal (Clock vd)
variable {Φ : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

def Pieces (C : Real M → Real M) (i : N M) (U : Real M) :=
  let H := data C i
  let a := strong H
  let T := tables C
  Budget U ∧ ∀ j,
    (∀ d x r, Smooth (T (vd a d x r)) (Kept U j)) ∧
    ∀ h, Kept U j h →
      (∀ d x r, Reliable H T (vd a d x r) h) ∧
      ∀ d, S (S (S j)) ≤ d → Controlled H d h

theorem pieces (ad : AD M) (p : ProjectionData Φ o H E i g β C τ μ) :
    ∃ U, Pieces C i U :=
  vertex_pieces ad (H:=data C i) p.grid p.internal
    (fun x => (p.family x).valid) (fun x => (p.family x).coherent)
    (fun x => (p.family x).cube) (strong_clock p.grid.internal)

def Located (C β τ μ : Real M → Real M) (i : N M) (o : AddressOrder M)
    (Φ : Real M → M.obj) (U : Real M) :=
  Triangle.Located (strong (data C i)) β C τ μ i o Φ (Kept U)

theorem recovery_cone (ad : AD M) (dc : DC M) (f : DegreeMap Φ)
    (growth : OnCone (Raises Φ)) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness Φ y m (evenPart m))) :
    ∃ H E i g β C τ μ U, ProjectionData Φ o H E i g β C τ μ ∧
      Pieces C i U ∧ OnCone (Located C β τ μ i o Φ U) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,p,_,_,a⟩ := Signed.cone ad dc f growth o c
  obtain ⟨U,t⟩ := pieces ad p
  exact ⟨H,E,i,g,β,C,τ,μ,U,p,t,Triangle.located (K:=Kept U) a t.1 (fun _ _ => Iff.rfl)⟩

theorem recovery_cone_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ U, ProjectionData (pull M G) o H E i g β C τ μ ∧
      Pieces C i U ∧ OnCone (Located C β τ μ i o (pull M G) U) :=
  recovery_cone ad dc (pull_degree f) growth o c
end MartinLR.Recovery.Hidden
