import FiniteFormInput1636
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
namespace FiniteForm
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

variable (C : Cube G V.omega)

def feed (K t : V.obj) := assemble C (fun i => Point.read G (V.ev (V.ev K i.val) (V.ev t i.val)))

theorem feedD {K t : 𝒳 → V.obj} (a : DF 𝒞 K) (b : DF 𝒞 t) :
    DG 𝒞 (fun z => feed C (K z) (t z)) :=
  assembleD C (φ:=fun z i => Point.read G (V.ev (V.ev (K z) i.val) (V.ev (t z) i.val)))
    (fun _z {_ _ _} i => DG.read (((DF.const _ _).ev i).ev ((DF.const _ _).ev i)))
    (fun i => DG.read ((a.up.up.ev i).ev (b.up.up.ev i)))

theorem read_feed (K t : V.obj) (i : V.N) :
    atN C (feed C K t) i = Point.read G (V.ev (V.ev K i.val) (V.ev t i.val)) :=
  at_assemble C (φ:=fun i => Point.read G (V.ev (V.ev K i.val) (V.ev t i.val)))
    (fun j => DG.read (((DF.const _ _).ev j).ev ((DF.const _ _).ev j))) i

theorem extend_input (h : Labels G X M n.val K) (b : Input G (V.ev X n.val) (V.ev M n.val) k)
    (p : V.Map K n.val A) (q : V.mem k A) :
    Labels G X M n.next.val (plug V n.val K k) := by
  intro i l
  rcases (V.mem_succ _ _).mp l with a|rfl
  · rw [before p q a]
    exact h _ a
  rw [last p q]
  exact b

theorem extend_run (w : Bilinear G G G) (p : V.Map K n.next.val A) (q : V.mem k A)
    (u : V.Map x n.next.val U) (v : V.mem y U) :
    run C w (feed C (plug V n.next.val K k) (plug V n.next.val x y)) n.next =
      w.val (run C w (feed C K x) n) (Point.read G (V.ev k y)) := by
  rw [next,read_feed,last p q,last u v]
  apply congrArg (fun x => w.val x _)
  apply congr
  intro j h
  have a : V.mem j.val n.next.val := N.lt_next_iff.mpr h
  rw [read_feed,read_feed,before p q a,before u v a]

end FiniteForm
end Interval
end IU1636.Relative
