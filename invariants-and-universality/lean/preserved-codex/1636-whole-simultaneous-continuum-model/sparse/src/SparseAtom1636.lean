import SparseRealize1636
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
namespace Sparse
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts
open IU16410 (FiniteSet)
open IU16410.Construct (sep sep_df sep_iff)
variable {P' : Presentation V X} {g h : V.obj}
open Exponents
variable {G H D' : GroupCode V} {C' : Cube G I}
variable {x' y' : Point G} {Q' : Presentation V I}
variable {u' v' : V.obj → Point G}
variable {P'' : Presentation V G.carrier}

namespace Sum
variable (B' : Sum G I)
def atom (i : V.obj) (x : Point G) :=
  Point.read B'.H (vec V I (fun j => if j = i then x.v else G.id))

theorem slot (i : V.obj) (x : Point G) :
    InternalFn V (fun j => if j = i then x.v else G.id) :=
  fun h => branch (DP.eq h.up (DF.const _ _)) (DF.const _ _) (DF.const _ _)

theorem atomD {u : 𝒳 → V.obj} {v : 𝒳 → Point G} (a : DF 𝒞 u) (b : DG 𝒞 v) :
    DG 𝒞 (fun z => B'.atom (u z) (v z)) :=
  DG.read (vectorsDF (φ:=fun z j => if j = u z then (v z).v else G.id)
    (fun _ => slot _ _) (branch (DP.eq (DF.here _).up a.up.up.up) b.val.up.up (DF.const _ _)))

theorem atom_val (i : V.obj) (x : Point G) (a : V.mem j I) :
    V.ev (B'.atom i x).v j = if j = i then x.v else G.id := by
  let φ (k) := if k = i then x.v else G.id
  have m : V.Map (vec V I φ) I G.carrier := by
    apply vector (slot _ _)
    intro k _
    unfold φ
    split
    · exact x.mem
    exact G.unit_mem
  have p (k) (b : V.mem k I) : V.ev (vec V I φ) k = φ k :=
    (ev_map m b).trans (value (slot _ _) b)
  have l : V.mem (vec V I φ) B'.H.carrier := by
    apply (B'.carrier _).mpr
    refine ⟨m,finite_sub ?_ (finite_single V i)⟩
    intro k h
    obtain ⟨u,n⟩ := support_iff.mp h
    rw [p _ u] at n
    exact (V.singleton_iff_mem _ _).mpr (Classical.byContradiction fun w => n (ite_eq_right w))
  let y : Point B'.H := ⟨_,l⟩
  have e : B'.atom i x = y := Point.read_v y
  rw [e]
  exact p _ a

theorem at_atom (i : V.obj) (x : Point G) (a : V.mem j I) :
    B'.get (B'.atom i x) j = if j = i then x else 1 := by
  apply Point.ext
  rw [B'.at_val a,B'.atom_val _ _ a]
  split <;> rfl

theorem atom_mul (i : V.obj) (x y : Point G) :
    B'.atom i (x*y) = B'.atom i x * B'.atom i y := by
  apply B'.ext
  intro j h
  rw [B'.times h,B'.at_atom _ _ h,B'.at_atom _ _ h,B'.at_atom _ _ h]
  split
  · rfl
  exact (mul_one _).symm

def axis (i : V.obj) : Cyclic.Arrow G B'.H where
  val := B'.atom i
  df := fun d => B'.atomD (DF.const _ _) d
  times := B'.atom_mul i

end Sum
end Sparse
end Interval
end IU1636.Relative
