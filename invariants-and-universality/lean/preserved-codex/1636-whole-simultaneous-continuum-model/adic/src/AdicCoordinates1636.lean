import AdicLift1636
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
namespace Adic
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
variable {F : Factorial V} {B : Sparse.Sum G I} {P : Presentation V I}
  {Q : Presentation V B.H.carrier} {C : Cube G V.omega} {W : Presentation V C.H.carrier}
open Heisenberg (BorelSet)
variable {r : Restriction (Threads F C) H}

structure Platform (F : Factorial V) (I : V.obj) where
  G : GroupCode V
  swap : Abelian G
  low : V.AtMost G.carrier V.omega
  B : Sparse.Sum G I
  P : Presentation V B.H.carrier
  d : Data (G:=B.H) P
  L : Completion (G:=B.H) F P
  standard : Realization (G:=L.H) L.Q
  accepts : ∀ H : GroupCode V, Abelian H → Envelope.Rich H G

theorem platform (F : Factorial V) (P : Presentation V I) : Nonempty (Platform F I) := by
  obtain ⟨G,g,c,v⟩ := Envelope.alphabet V
  obtain ⟨B⟩ := direct_sum g I
  obtain ⟨Q,⟨d⟩,⟨L⟩⟩ := sparse_completion F B P g c
  obtain ⟨s⟩ := Sparse.realize L.law
  exact ⟨⟨G,g,c,B,Q,d,L,s,v⟩⟩

theorem coordinates (F : Factorial V) (P : Presentation V I) :
    ∃ S : Platform F I,
      Discrete.StandardAbelian V.toSets S.standard.R S.standard.M
        (S.L.Q.put S.L.H.id) S.standard.J S.L.Q.K ∧
      ∀ H : GroupCode V, Abelian H → V.AtMost H.carrier I →
        ∃ (p : Arrow H S.L.H) (q : Arrow S.B.H H),
          ∀ x i, Cong (F.val i) x (q.val (S.L.val (p.val x) i)) := by
  obtain ⟨S⟩ := platform F P
  exact ⟨S,S.standard.abelian S.L.swap,fun H g h =>
    sparse_lift (B:=S.B) g h (S.accepts H g) S.L⟩

end Adic
end Interval
end IU1636.Relative
