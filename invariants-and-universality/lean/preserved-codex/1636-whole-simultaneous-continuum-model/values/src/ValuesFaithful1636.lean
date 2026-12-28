import ValuesRows1636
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
namespace Values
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
open BorelFunctions (Roots)
open Heisenberg (Twist null row col both projections row_eq col_eq)
open Closure (Receives Supplies)
variable {L : Rational.Line V} {E : Circle V}
variable {S : Sparse.Sum L.H (V.power V.omega)} {B : Sparse.Sum E.G (V.power V.omega)}
variable {D : GroupCode V} {R : Presentation V D.carrier}
open FiniteForm (Axis Form Word Aligned Input Labels Triple run feed)
variable {O : Output V} {J : Engine O} {A₀ : Cube J.C.H V.omega}

def repeatAt (V : ZFCModel.{0}) (n x : V.obj) := vec V n (fun _ => x)
theorem repeatD (n : V.obj) : InternalFn V (repeatAt V n) :=
  fun x => vectorsDF (φ:=fun _ _ => _) (fun _ => fun _ => DF.const _ _) x.up.up

theorem at_repeat (x : V.obj) (a : V.mem i X) :
    V.ev (repeatAt V X x) i = x := by
  exact Interval.read (X:=V.singleton x) (α:=fun _ => x) (fun _ => DF.const _ _)
    (fun _ _ => (V.laws.pair_spec _ _ _).mpr (.inl rfl)) a

variable (C : Cube G V.omega) (n : V.N) (K : V.obj)
theorem row_times (a : ∀ j, V.mem j n.next.val → Input G X M (V.ev K j))
    (b : Input G X M k) (u : V.mem x X) (v : V.mem y X) :
    rowOf C n K k (V.ev M (V.ordered x y)) = rowOf C n K k x * rowOf C n K k y := by
  apply C.ext
  intro j t
  rw [C.times t,at_row C n _ _ t,at_row C n _ _ t,at_row C n _ _ t]
  apply Values.times _ u v
  unfold key
  split
  · exact a _ ‹_›
  exact b

theorem row_inj (a : V.Map k X G.carrier)
    (b : ∀ x y, V.mem x X → V.mem y X → V.ev k x = V.ev k y → x=y)
    (u : V.mem x X) (v : V.mem y X)
    (e : rowOf C n K k x = rowOf C n K k y) : x=y := by
  have z : ¬V.mem n.next.val n.next.val := lt_irrefl n.next
  have h := congrArg (fun t => (atN C t n.next).v) e
  simp only [atN,at_row C n _ _ n.next.nat,key,ite_eq_right z,
    Network.read_eq (ev_mem a u),Network.read_eq (ev_mem a v)] at h
  exact b _ _ u v h

end Values
end Interval
end IU1636.Relative
