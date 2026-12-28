import ExponentsProduct1636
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
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E u w z n m d e : V.obj}
namespace Exponents
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' : Point G} {i' j' k' l' : V.N}

structure Cube (G : GroupCode V) (I : V.obj) where
  H : GroupCode V
  swap : Abelian H
  carrier : ∀ x, V.mem x H.carrier ↔ V.Map x I G.carrier
  law : Represents V H.carrier H.mul (op (I:=I) G)
  zero : H.id = silent V I G.id

theorem cube (g : Abelian G) (I : V.obj) : Nonempty (Cube G I) := by
  obtain ⟨S,s⟩ := V.map_space I G.carrier
  obtain ⟨M,R,h,m⟩ := (addition g s).table
  exact ⟨Conjugation.group h,(addition g s).comm h m,s,m,rfl⟩

namespace Cube
variable (C : Cube G I)

abbrev get (x : Point C.H) (t) := point G x.v t

theorem df {a : 𝒳 → Point C.H} {b : 𝒳 → V.obj} (u : DG 𝒞 a) (v : DF 𝒞 b) :
    DG 𝒞 (fun z => C.get (a z) (b z)) := DG.read (u.val.ev v)

theorem map (x : Point C.H) : V.Map x.v I G.carrier := (C.carrier _).mp x.mem

theorem ext {x y : Point C.H} (e : ∀ t, V.mem t I → C.get x t = C.get y t) : x = y :=
  Point.ext (point_ext (C.map x) (C.map y) e)

theorem one (e : V.mem t I) : C.get 1 t = 1 := by
  apply Point.ext
  rw [get,point_v (C.map 1) e]
  change V.ev C.H.id t = G.id
  rw [C.zero,silent_at G.unit_mem e]

theorem times (e : V.mem t I) (x y : Point C.H) :
    C.get (x*y) t = C.get x t * C.get y t := by
  change point G (V.productAt C.H.mul x.v y.v) t = _
  rw [C.law.same x.mem y.mem,coord (C.map x) (C.map y) e]

theorem inverse (e : V.mem t I) (x : Point C.H) : C.get x⁻¹ t = (C.get x t)⁻¹ := by
  apply mul_left_cancel (a:=C.get x t)
  rw [←C.times e,mul_inv_cancel,mul_inv_cancel,C.one e]

theorem repeat_at (e : V.mem t I) (x : Point C.H) (n : V.N) :
    C.get (power x n) t = power (C.get x t) n :=
  natural (φ:=fun z => C.get z t) (fun d => C.df d (DF.const _ _)) (C.times e) x n

theorem assemble (φ : V.obj → Point G) (h : InternalFn V (fun t => (φ t).v)) :
    ∃ x : Point C.H, ∀ t, V.mem t I → C.get x t = φ t := by
  obtain ⟨f,m,a⟩ := V.func I G.carrier _ (h (DF.input V)) (fun _ _ => Point.mem _)
  refine ⟨⟨_,(C.carrier _).mpr m⟩,fun t e => Point.ext ?_⟩
  exact (point_v m e).trans (a _ e)

theorem extract (g : Divisible G) (d : V.N) (hd : 0 < d) (x : Point C.H) :
    ∃ y : Point C.H, power y d = x ∧
      ∀ t, V.mem t I → C.get x t = 1 → C.get y t = 1 := by
  obtain ⟨k,m,h,b⟩ := choose_root g hd
  obtain ⟨y,p⟩ := C.assemble (fun t => Point.read G (V.ev k (C.get x t).v))
    (fun a => (DG.read ((DF.const _ _).ev (C.df (DG.const _ _) a).val)).val)
  refine ⟨y,C.ext (fun t e => ?_),fun t e l => ?_⟩
  · rw [C.repeat_at e,p _ e,h]
  rw [p _ e,l]
  change Point.read G (V.ev k G.id) = _
  rw [b]
  exact Point.read_v 1

theorem divisible (g : Divisible G) : Divisible C.H := by
  intro d hd x
  obtain ⟨y,h,_⟩ := C.extract g d hd x
  exact ⟨y,h⟩
end Cube

end Exponents
end Interval
end IU1636.Relative
