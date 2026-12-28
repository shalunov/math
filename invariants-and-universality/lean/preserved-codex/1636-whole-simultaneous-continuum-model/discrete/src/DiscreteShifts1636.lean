import DiscreteRecords1636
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
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}
variable {P' : Words V A}
variable {μ : V.obj → V.obj → V.obj}
variable {s N : V.obj}

structure Shift (C : Cube G I) (A : V.obj) where
  index : V.obj → V.obj → V.obj
  df : Binary V index
  inside : ∀ ⦃a i⦄, V.mem a A → V.mem i I → V.mem (index a i) I

namespace Shift
variable {C : Cube G I} (D : Shift C A)

def run (a x) := vec V I fun t => V.ev x (D.index a t)
theorem atDF (a x : V.obj) : InternalFn V (fun t => V.ev x (D.index a t)) :=
  fun h => (DF.const _ _).ev (D.df (DF.const _ _) h)
theorem runDF : Binary V D.run := by
  intro _ _ a x i j
  exact vectorsDF (φ:=fun z t => V.ev (x z) (D.index (a z) t))
    (fun _ => D.atDF _ _) (j.up.up.ev (D.df i.up.up (DF.here _)))

theorem mem (b : V.mem a A) (c : V.mem x C.H.carrier) : V.mem (D.run a x) C.H.carrier :=
  (C.carrier _).mpr (vector (D.atDF _ _) fun _ k => ev_mem ((C.carrier _).mp c) (D.inside b k))

theorem spec (b : V.mem a A) (c : V.mem x C.H.carrier) (e : V.mem i I) :
    V.ev (D.run a x) i = V.ev x (D.index a i) :=
  read (D.atDF a x) (fun _ k => ev_mem ((C.carrier _).mp c) (D.inside b k)) e

def table (a : V.obj) := vec V C.H.carrier (D.run a)
theorem func (a : V.obj) : InternalFn V (D.run a) := fun d => D.runDF (DF.const _ a) d
theorem tableD : InternalFn V D.table := by
  intro _ _ a i
  exact vectorsDF (φ:=fun z t => D.run (a z) t) (fun _ => D.func _) (D.runDF i.up.up (DF.here _))

theorem map (b : V.mem a A) : V.Map (D.table a) C.H.carrier C.H.carrier :=
  vector (D.func _) (fun _ c => D.mem b c)

theorem listed : ∃ T, Total V.toSets A T ∧ ∀ a, V.mem a A → V.app T a = D.table a := by
  obtain ⟨R,r⟩ := V.map_space C.H.carrier C.H.carrier
  exact ⟨_,⟨R,vector D.tableD (fun _ b => (r _).mpr (D.map b))⟩,fun _ h => value D.tableD h⟩

def apply (b : V.mem a A) (x : Point C.H) : Point C.H :=
  ⟨_,((D.map b).2 _ x.mem).1⟩

theorem at_coord (b : V.mem a A) (x : Point C.H) (e : V.mem i I) :
    C.get (D.apply b x) i = C.get x (D.index a i) := by
  unfold Cube.get point
  change Point.read G (V.ev (V.app (D.table a) x.v) i) = _
  rw [table,value (D.func _) x.mem,D.spec b x.mem e]

theorem preserves (b : V.mem a A) :
    Preserves V.toSets C.H.carrier C.H.mul C.H.carrier C.H.mul (D.table a) := by
  refine ⟨D.map b,?_⟩
  intro x y h k
  let u : Point C.H := ⟨_,h⟩
  let v : Point C.H := ⟨_,k⟩
  have e : D.apply b (u*v) = D.apply b u * D.apply b v := by
    apply C.ext
    intro i l
    rw [D.at_coord b _ l,C.times l,D.at_coord b _ l,D.at_coord b _ l,C.times (D.inside b l)]
  exact congrArg Point.v e

theorem unary (b : V.mem a A) : Unary V.toSets C.H.carrier (channel C) (D.table a) := by
  refine ⟨D.map b,?_⟩
  intro Z B f _ m e k w
  obtain ⟨i,y,l,v,rfl⟩ := (cross_spec V _ _ _).mp w
  have g : Event V Z B (fun t => V.mem (V.ordered (D.index a i) y) (V.app f t)) :=
    e _ (pair_mem (D.inside b l) v)
  refine g.congr fun t h => ?_
  let x : Point C.H := ⟨_,(m.2 _ h).1⟩
  change V.mem (V.ordered (D.index a i) y) x.v ↔ V.mem (V.ordered i y) (D.apply b x).v
  rw [bit_iff C x (D.inside b l),bit_iff C _ l,D.at_coord b _ l]
end Shift

end Discrete
end Interval
end IU1636.Relative
