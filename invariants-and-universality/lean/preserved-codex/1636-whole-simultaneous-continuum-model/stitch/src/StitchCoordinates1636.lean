import StitchPower1636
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
namespace Stitch
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic
open Cosets
open scoped commutatorElement
variable {R' S' F' L' P' : Point G → Point H → Prop} {u' v' w' : Point H}

namespace Power
variable (C : Power G I)

abbrev get (x : Point C.H) (i) := point G x.v i
theorem df {a : 𝒳 → Point C.H} {b : 𝒳 → V.obj} (d : DG 𝒞 a) (e : DF 𝒞 b) :
    DG 𝒞 (fun z => C.get (a z) (b z)) := DG.read (d.val.ev e)
theorem map (x : Point C.H) : V.Map x.v I G.carrier := (C.carrier _).mp x.mem
theorem ext {x y : Point C.H} (e : ∀ t, V.mem t I → C.get x t = C.get y t) : x = y :=
  Point.ext (point_ext (C.map x) (C.map y) e)
theorem times (a : V.mem i I) (x y : Point C.H) :
    C.get (x*y) i = C.get x i * C.get y i := by
  unfold get
  rw [C.law,coord (C.map x) (C.map y) a]

def eval (a : V.mem i I) : Arrow C.H G :=
  ⟨fun x => C.get x i,fun d => C.df d (DF.const _ _),C.times a⟩
theorem one (a : V.mem i I) : C.get 1 i = 1 := (C.eval a).one
theorem inv (a : V.mem i I) (x : Point C.H) : C.get x⁻¹ i = (C.get x i)⁻¹ := (C.eval a).inverse x
theorem comm (a : V.mem i I) (x y : Point C.H) : C.get ⁅x,y⁆ i = ⁅C.get x i,C.get y i⁆ := by
  simp only [commutatorElement_def,C.times a,C.inv a]

variable (s : Cosets.Layer G)

def all (x : Point C.H) := ∀ i, V.mem i I → s.K (C.get x i)

theorem central : Central (C.all s) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro _ _ x d
    apply DP.every
    exact (DP.mem (DF.here _) (DF.const _ _)).imp (s.central.sub.1 (C.df d.up (DF.here _)))
  · intro i e
    rw [C.one e]
    exact s.central.sub.one
  · intro x y a b i e
    rw [C.times e]
    exact s.central.sub.times (a i e) (b i e)
  · intro x a i e
    rw [C.inv e]
    exact s.central.sub.inv (a i e)
  · intro x a y
    apply C.ext
    intro i e
    rw [C.times e,C.times e,s.central.center _ (a _ e)]
  intro x y i e
  rw [C.comm e]
  exact s.central.small _ _

def raw (s : Cosets.Layer G) (x y : V.obj) :=
  (s.br (Point.read G x) (Point.read G y)).v

theorem rawDF : Binary V (raw s) :=
  fun a b => (s.df (DG.read a) (DG.read b)).val

def br (x y : Point C.H) : Point C.H :=
  ⟨powerOp V I (raw s) x.v y.v,(C.carrier _).mpr (vector (α:=fun t => raw s (V.ev x.v t) (V.ev y.v t)) (opFn (rawDF s) x.v y.v) (fun _ _ => Point.mem _))⟩

theorem brDF {a b : 𝒳 → Point C.H} (d : DG 𝒞 a) (e : DG 𝒞 b) :
    DG 𝒞 (fun z => C.br s (a z) (b z)) := powerBin (rawDF s) I d.val e.val

theorem br_at (a : V.mem i I) (x y : Point C.H) :
    C.get (C.br s x y) i = s.br (C.get x i) (C.get y i) := by
  apply Point.ext
  rw [get,point_v (C.map _) a,ev_map (C.map _) a]
  exact Interval.value (α:=fun t => raw s (V.ev x.v t) (V.ev y.v t)) (opFn (rawDF s) x.v y.v) a
end Power
end Stitch
end Interval
end IU1636.Relative
