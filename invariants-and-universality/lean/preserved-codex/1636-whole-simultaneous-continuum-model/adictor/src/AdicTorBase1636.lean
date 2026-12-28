import AdicTorFactor1636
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

open Summands (Alphabet)
theorem torsion_sum (B : Sparse.Sum G I) (h : All G) : All B.H := by
  have b := tor B.abelian
  intro z
  exact Fold.generate B b.1 b.one (fun i _ _ k x => b.times k
    (TorsionPairs.tor_map (B.axis i) (h x))) (B.bound z) z (fun _ h => h)

theorem torsion_alphabet (A : Alphabet V) : All A.L := by
  intro x
  obtain ⟨n,h,k⟩ := Essential.all_sum (C:=A.C) A.B (A.r.val x)
  exact ⟨n,h,A.r.inj (by rw [A.r.toArrow.pow,k,A.r.toArrow.one])⟩

structure Base (F : Factorial V) where
  A : Alphabet V
  P : Presentation V A.L.carrier
  B : Sparse.Sum A.L (Tag V)
  Q : Presentation V B.H.carrier
  layout : Layout (Charts.tags V) P A.L.id Q
  d : Data (G:=B.H) Q
  L : Completion (G:=B.H) F Q
  H : GroupCode V
  r : Restriction (Tor (G:=L.H)) H
  U : Presentation V H.carrier
  law : Law U
  induced : ∀ {Z S} {x : V.obj → Point H},
    Sample U Z S x ↔ Sample L.Q Z S (fun t => r.val (x t))

theorem base (F : Factorial V) : Nonempty (Base F) := by
  obtain ⟨A⟩ := Summands.alphabet V
  obtain ⟨P⟩ := Palette.present A.count A.L.unit_mem
  obtain ⟨B,Q,_,b,_⟩ := standard_sum (Charts.tags V) A.comm (Palette.law A.count P)
  obtain ⟨d⟩ := Adic.sparse_data (B:=B) A.comm A.count b
  obtain ⟨L⟩ := Adic.completion F d
  obtain ⟨H,⟨r⟩⟩ := Cosets.restrict (tor L.swap)
  obtain ⟨U,l,h⟩ := TorsionPairs.induced L.law (TorsionPairs.tor_borel L.law) r
  exact ⟨⟨A,P,B,Q,b,d,L,H,r,U,l,fun {_ _ _} => h⟩⟩

namespace Base
variable (S : Base F)

theorem swap : Abelian S.H := (Guest.torsion S.r S.L.swap).1
theorem torsion : All S.H := (Guest.torsion S.r S.L.swap).2
theorem finite_letters : All S.B.H := torsion_sum S.B (torsion_alphabet S.A)

end Base

end AdicTor
end Interval
end IU1636.Relative
