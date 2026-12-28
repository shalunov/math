import NetworkMachine1636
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
namespace Network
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
open Cyclic (Arrow part partD)
open Adic (atN chart SequenceD assemble assembleD at_assemble entry samples)
open Normalized (Internal Regular)
open Summands (compose)
variable {C : Cube G V.omega} {i' j' n m : V.N} {u w v l s : V.obj}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
variable {x' y' z' : Point G} {p' : Point C.H} {T : Closure.Self V}
variable {𝒟 : Type} {𝒲 : V.Ctx 𝒟}
open FiniteForm (Axis Form Word Aligned Pool Input pooled feed)
open Discrete (Words Action)
variable {h g c b B₀ R₀ F₀ S₀ : V.obj}

namespace Machine
variable (D : Machine V A b) (R : Records D.T D.C D.P S U X M b s d p)

def label (i x w : V.obj) := Point.read D.T.H (V.ev (V.ev (V.ev R.R w) i) x)

theorem labelD {i x w : 𝒳 → V.obj} (m : DF 𝒞 i) (n : DF 𝒞 x) (r : DF 𝒞 w) :
    DG 𝒞 (fun t => D.label R (i t) (x t) (w t)) :=
  DG.read ((((DF.const _ _).ev r).ev m).ev n)

theorem labels (i x : V.obj) : InternalFn V (fun w => (D.label R i x w).v) :=
  fun r => (D.labelD R (DF.const _ _) (DF.const _ _) r).val

def embed (i x : V.obj) := pack D.B (D.label R i x)

theorem embedD {i x : 𝒳 → V.obj} (m : DF 𝒞 i) (n : DF 𝒞 x) :
    DG 𝒞 (fun z => D.embed R (i z) (x z)) :=
  packD D.B (φ:=fun z => D.label R (i z) (x z)) (fun _ => D.labels R _ _)
    (D.labelD R m.up.up n.up.up (DF.here _))

theorem embed_at (i x : V.obj) (h : V.mem w D.P.W) :
    D.B.get (D.embed R i x) w = D.label R i x w :=
  at_pack D.B (φ:=D.label R i x) (D.labels R _ _) h

theorem label_value (j : V.mem i S) (u : V.mem x (V.ev X i)) (t : V.mem w D.P.W) :
    (D.label R i x w).v = V.ev (V.ev (V.ev R.R w) i) x :=
  read_eq (ev_mem ((R.state w t).2 i j).1 u)

theorem injective (j : V.mem i S) (u : V.mem x (V.ev X i)) (v : V.mem y (V.ev X i))
    (e : D.embed R i x = D.embed R i y) : x = y := by
  apply R.faithful _ j _ _ u v
  rw [←D.label_value R j u D.P.nil,←D.label_value R j v D.P.nil,
    ←D.embed_at R _ _ D.P.nil,←D.embed_at R _ _ D.P.nil,e]

theorem times (j : V.mem i S) (u : V.mem x (V.ev X i)) (v : V.mem y (V.ev X i)) :
    D.embed R i (V.ev (V.ev M i) (V.ordered x y)) = D.embed R i x * D.embed R i y := by
  apply D.B.ext
  intro w t
  rw [D.B.times t,D.embed_at R _ _ t,D.embed_at R _ _ t,D.embed_at R _ _ t]
  unfold label
  rw [((R.state _ t).2 i j).2 _ _ u v]
  let α := D.label R i x w
  let β := D.label R i y w
  have a : α.v = _ := D.label_value R j u t
  have l : β.v = _ := D.label_value R j v t
  rw [←a,←l,←FiniteForm.atom_product,Point.read_v,Point.read_v,Point.read_v]
end Machine

end Network
end Interval
end IU1636.Relative
