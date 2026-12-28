import AdicTorBase1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace AdicTor
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}
open TorsionPairs (Tor All tor)
variable {x y z : Point G} {i j n m : V.N}
variable {K : Point G → Prop}
open Residue (multiples)
open Rational (Clear)
open Summands (Compatible)
variable {q : Cosets.Quot (multiples G n) H} {F : Point H → Point D → Prop}
open Heisenberg (Exponent)
variable {R : Point G → Point H → Prop}
open Envelope (Cong congD)
open Normalized (Regular Internal)
open Adic (Data Completion Coherent SequenceD)
variable {F : Factorial V} {R : Presentation V D.carrier}
variable {L : Completion F P₁} {d : Data P₁} {a b c : Point L.H}
variable {A₀ : Restriction (Tor (G:=L.H)) H} {B : Presentation V H.carrier}
variable {w : Bilinear G G D} {p q : Point H}
open Stitch (Late)
open TorsionPairs (killed killed_later)

def Represents (w : Bilinear H H D) :=
  ∀ X Y : GroupCode V, Abelian X → Abelian Y → All X → All Y →
    V.AtMost X.carrier (V.power V.omega) → V.AtMost Y.carrier (V.power V.omega) →
    ∀ b : Bilinear X Y D, ∃ (s : Arrow X H) (t : Arrow Y H),
      ∀ x y, w.val (s.val x) (t.val y) = b.val x y

theorem universal (S : Base F) (u : Displays V) (d : Abelian D) (l : Law R) :
    ∃ v : Bilinear S.H S.H D, v.Borel S.U S.U R ∧ Represents v := by
  obtain ⟨M,h₁,h₂⟩ := Palette.universal u S.P S.P S.A.count S.A.count l
  obtain ⟨w,b,e⟩ := M.interpolate S.B S.B S.layout S.layout d l h₁
  obtain ⟨E⟩ := evaluate S.L S.d w S.r
  refine ⟨bilinear E,borel E (fun _ h => S.induced.mp h) b,?_⟩
  intro X Y x y h k i j a
  obtain ⟨B⟩ := direct_sum S.A.comm (V.power V.omega)
  obtain ⟨P,⟨m⟩,⟨L⟩⟩ := Adic.sparse_completion F B (Charts.cantor V) S.A.comm S.A.count
  obtain ⟨r⟩ := Envelope.torsion_coordinates F S.A B x h i
  obtain ⟨t⟩ := Envelope.torsion_coordinates F S.A B y k j
  obtain ⟨p,q,_,_,v⟩ := Palette.complete S.B S.B h₂ w e _ (V.refl_bound _) B B
    (Palette.pull (B':=B) (C':=B) a r.out t.out)
  obtain ⟨f,z⟩ := along S.L S.r S.B.abelian x h L m r p
  obtain ⟨g,o⟩ := along S.L S.r S.B.abelian y k L m t q
  exact ⟨f,g,factor E h k r t p q f g z o a v⟩

end AdicTor
end Interval
end IU1636.Relative
