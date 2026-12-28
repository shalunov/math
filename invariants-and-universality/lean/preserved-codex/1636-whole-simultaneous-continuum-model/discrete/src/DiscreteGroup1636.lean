import DiscreteEvaluation1636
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
namespace Discrete
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
open BorelHosts (Family Event)
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {D' : Tree V} {T' : Circle V}
variable {g h v R' S' : V.obj}

variable (C : Cube G I)

theorem bit_iff (x : Point C.H) (e : V.mem i I) (y : V.obj) :
    V.mem (V.ordered i y) x.v ↔ (C.get x i).v = y := by
  change V.atPair x.v i y ↔ _
  rw [pair_iff (C.map x) e,Cube.get,point_v (C.map x) e]

theorem inverse (w : V.AtMost G.carrier V.omega) :
    Unary V.toSets C.H.carrier (channel C) C.H.inv := by
  refine ⟨C.H.unary,?_⟩
  intro Z A f a m e b hb
  obtain ⟨i,y,l,k,rfl⟩ := (cross_spec V _ _ _).mp hb
  have h := observe C w (family a) m m e e l l (fun x _ => x⁻¹) (fun d _ => d.inv) y
  refine h.congr fun t ht => ?_
  let x : Point C.H := ⟨_,(m.2 _ ht).1⟩
  rw [sample_at C m ht]
  change ((C.get x i)⁻¹).v = y ↔ V.mem (V.ordered i y) (x⁻¹).v
  rw [bit_iff C x⁻¹ l y,C.inverse l]

theorem composition (w : V.AtMost G.carrier V.omega) :
    PairOp V.toSets C.H.carrier (channel C) C.H.mul := by
  intro Z A f g a m n e d b hb
  obtain ⟨i,y,l,k,rfl⟩ := (cross_spec V _ _ _).mp hb
  have h := observe C w (family a) m n e d l l (fun x z => x*z) (fun u v => u.mul v) y
  refine h.congr fun t ht => ?_
  let x : Point C.H := ⟨_,(m.2 _ ht).1⟩
  let z : Point C.H := ⟨_,(n.2 _ ht).1⟩
  rw [sample_at C m ht,sample_at C n ht]
  change (C.get x i * C.get z i).v = y ↔ V.mem (V.ordered i y) (x*z).v
  rw [bit_iff C (x*z) l y,C.times l]

theorem standard_abelian (u : V.AtMost I V.omega) (w : V.AtMost G.carrier V.omega) :
    StandardAbelian V.toSets C.H.carrier C.H.mul C.H.id C.H.inv (channel C) :=
  ⟨Conjugation.native C.H,fun _ _ a b => congrArg Point.v (C.swap ⟨_,a⟩ ⟨_,b⟩),
    standard u w C.carrier,inverse C w,composition C w⟩

def AbelianOn (M : Sets.{0}) (Y N p J : M.obj) :=
  Conjugation.GroupOn M Y N p J ∧
    ∀ x y, M.mem x Y → M.mem y Y → M.productAt N x y = M.productAt N y x

theorem abelian (m : AbelianOn V.toSets X M o J) : Abelian (Conjugation.group m.1) :=
  fun x y => Point.ext (m.2 _ _ x.mem y.mem)

def Accepts (M : Sets.{0}) (X F : M.obj) :=
  ∀ Y N p J, AbelianOn M Y N p J → M.AtMost Y (M.power M.omega) → Language.Hom M Y N X F

theorem accepts (C : Cube T'.G D'.nodes) :
    Accepts V.toSets C.H.carrier C.H.mul := by
  intro Y N p J m l
  exact (Conjugation.embedding_iff (Conjugation.group m.1) C.H).mpr (C.embed (abelian m) l)

def Additive (M : Sets.{0}) :=
  ∃ X F o J K, StandardAbelian M X F o J K ∧ Accepts M X F

theorem additive (V : ZFCModel.{0}) : Additive V.toSets := by
  obtain ⟨D⟩ := tree V
  obtain ⟨T⟩ := circle V
  obtain ⟨C⟩ := cube T.swap D.nodes
  exact ⟨_,_,_,_,_,standard_abelian C D.small T.count,accepts C⟩

end Discrete
end Interval
end IU1636.Relative
