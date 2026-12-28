import AdicFormsFactors1636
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
namespace AdicForms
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
  {L : Completion F P₁} {M : Completion F P₂} {N : Completion F R}
  {v : Bilinear G H N.H} {x₁ x₂ : Point L.H} {y₁ y₂ : Point M.H}

structure Source (F : Factorial V) where
  G : GroupCode V
  comm : Abelian G
  count : V.AtMost G.carrier V.omega
  rich : ∀ H : GroupCode V, Abelian H → Envelope.Rich H G
  P : Presentation V G.carrier
  B : Sparse.Sum G (Tag V)
  Q : Presentation V B.H.carrier
  layout : Layout (Charts.tags V) P G.id Q
  data : Data (G:=B.H) Q
  L : Completion (G:=B.H) F Q

theorem source (F : Factorial V) : Nonempty (Source F) := by
  obtain ⟨G,g,c,v⟩ := Envelope.alphabet V
  obtain ⟨P⟩ := Palette.present c G.unit_mem
  obtain ⟨B,Q,_,b,_⟩ := standard_sum (Charts.tags V) g (Palette.law c P)
  obtain ⟨d⟩ := Adic.sparse_data (B:=B) g c b
  obtain ⟨L⟩ := Adic.completion F d
  exact ⟨⟨G,g,c,v,P,B,Q,b,d,L⟩⟩

theorem into (S : Source F) (u : Displays V) (N : Completion F R) (d : Abelian D) :
    ∃ w : Bilinear S.L.H S.L.H N.H, w.Borel S.L.Q S.L.Q N.Q ∧ Represents w := by
  obtain ⟨M,h₁,h₂⟩ := Palette.universal u S.P S.P S.count S.count N.law
  obtain ⟨w,b,e⟩ := M.interpolate S.B S.B S.layout S.layout N.swap N.law h₁
  exact ⟨extend S.L S.L N w d,borel S.L S.L N w d b,
    universal S.L N S.B.abelian d w S.comm S.rich (Palette.complete S.B S.B h₂ w e)⟩

theorem closed (F : Factorial V) (u : Displays V) :
    ∃ (S : Source F) (r : Realization (G:=S.L.H) S.L.Q) (w : Bilinear S.L.H S.L.H S.L.H),
      Discrete.StandardAbelian V.toSets r.R r.M (S.L.Q.put S.L.H.id) r.J S.L.Q.K ∧
      w.Borel S.L.Q S.L.Q S.L.Q ∧ Represents w ∧
      ∀ (D : GroupCode V) (R : Presentation V D.carrier) (N : Completion F R), Abelian D →
        ∃ v : Bilinear S.L.H S.L.H N.H, v.Borel S.L.Q S.L.Q N.Q ∧ Represents v := by
  obtain ⟨S⟩ := source F
  obtain ⟨r⟩ := Sparse.realize S.L.law
  obtain ⟨w,b,e⟩ := into S u S.L S.B.abelian
  exact ⟨S,r,w,r.abelian S.L.swap,b,e,fun _ _ N d => into S u N d⟩

end AdicForms
end Interval
end IU1636.Relative
