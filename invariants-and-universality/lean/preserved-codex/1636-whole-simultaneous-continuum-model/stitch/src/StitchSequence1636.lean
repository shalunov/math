import StitchEventual1636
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

variable {s : Cosets.Layer G} {t : Cosets.Layer H} {J' : GroupCode V}

namespace Power
variable (C : Power H V.omega) (q' : Cosets.Quot C.null J') (f : V.obj)
def follows (x : Point G) (z : Point C.H) :=
  Late (V:=V) fun i => record G H f i x (C.get z i.val)
def limit (x : Point G) (y : Point J') := ∃ z, q'.val z = y ∧ C.follows f x z

theorem formula (G : GroupCode V) : Formula (C.limit (G:=G) q' f) := by
  intro _ Ctx x y a b
  apply IU16410.DP.exG
  apply DP.both (IU16410.DP.eqG (q'.df (DG.read (DF.here _))) b.up)
  apply DP.exN
  apply DP.allN
  apply DP.imp (DP.leN (DN.read DF.here1) (DN.read (DF.here _)))
  have i := DF.valN (DN.read (DF.here (bindC (bindC Ctx))))
  exact DP.atPair ((DF.const _ f).ev i) a.up.up.up.val (C.df (DG.read DF.here2) i).val

variable {C q' f}
variable (l : ∀ n : V.N, Along s t (part G (V.ev A n.val)) (record G H f n))
include l

theorem plane (q' : Cosets.Quot C.null J') : Plane (C.limit (G:=G) q' f) := by
  refine ⟨⟨1,q'.toArrow.one,0,fun i _ => ?_⟩,?_,?_⟩
  · dsimp only;rw [C.one i.nat]
    exact (l i).plane.1
  · rintro x _ y _ ⟨a,rfl,u⟩ ⟨b,rfl,v⟩
    refine ⟨a*b,q'.times _ _,?_⟩
    apply Late.mono (Late.both u v)
    intro i h
    rw [C.times i.nat]
    exact (l i).plane.2.1 _ _ _ _ h.1 h.2
  rintro x _ ⟨a,rfl,u⟩
  refine ⟨a⁻¹,q'.toArrow.inverse _,?_⟩
  apply Late.mono u
  intro i h
  rw [C.inv i.nat]
  exact (l i).plane.2.2 _ _ h

theorem single (q' : Cosets.Quot C.null J') : Single (C.limit (G:=G) q' f) := by
  rintro _ ⟨z,rfl,h⟩
  exact (q'.kernel _).mpr (Late.mono h (fun i e => (l i).single _ e))

theorem inj (q' : Cosets.Quot C.null J') : Single (Rev (C.limit (G:=G) q' f)) := by
  rintro x ⟨z,e,h⟩
  obtain ⟨i,b,k⟩ := Late.now (Late.both ((q'.kernel _).mp e) h)
  rw [b] at k
  exact (l i).inj _ k

theorem matched (q' : Cosets.Quot C.null J') :
    Matched s (C.target q' t) (C.limit q' f) (C.limit q' f) (C.limit q' f) := by
  rintro x _ y _ ⟨a,rfl,u⟩ ⟨b,rfl,v⟩
  refine ⟨C.br t a b,((C.factor q' t).eq a b).symm,?_⟩
  apply Late.mono (Late.both u v)
  intro i h
  rw [C.br_at t i.nat]
  exact (l i).product _ _ _ _ h.1 h.2
end Power
end Stitch
end Interval
end IU1636.Relative
