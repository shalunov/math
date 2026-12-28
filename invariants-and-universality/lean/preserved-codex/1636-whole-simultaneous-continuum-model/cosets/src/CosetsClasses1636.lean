import CosetsTable1636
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
namespace Cosets
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}
open Cyclic

structure Classes (K : Point G → Prop) (Y : V.obj) where
  val : Point G → V.obj
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DF 𝒞 (fun t => val (u t))
  read : V.obj → Point G
  take : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → V.obj}, DF 𝒞 u → DG 𝒞 (fun t => read (u t))
  mem : ∀ x, V.mem (val x) Y
  onto : ∀ y, V.mem y Y → val (read y) = y
  kernel : ∀ x y, val x = val y ↔ Rel K x y

theorem Normal.classes (h : Normal K') :
    ∃ Y, V.AtMost Y G.carrier ∧ Nonempty (Classes K' Y) := by
  obtain ⟨Y,l,b⟩ := image_family h.fibreDF G.carrier
  obtain ⟨R,r⟩ := V.defineRel Y G.carrier (fun y x => Normal.fibre K' x = y)
    (DP.eq (h.fibreDF (DF.here _)) DF.here1)
  obtain ⟨I,m,p⟩ := select r (fun y k => (l _).mp k)
  refine ⟨Y,b,⟨⟨fun x => Normal.fibre K' x.v,fun u => h.fibreDF u.val,
    fun y => Point.read G (V.ev I y),fun u => DG.read ((DF.const _ _).ev u),
    fun x => (l _).mpr ⟨_,x.mem,rfl⟩,?_,h.fibre_eq⟩⟩⟩
  intro y k
  rw [ev_map m k,show Point.read G (V.app I y) = ⟨_,(m.2 _ k).1⟩ from Point.read_v (G:=G) ⟨_,(m.2 _ k).1⟩]
  exact p _ k

namespace Classes

variable (c : Classes K' Y)

def times (x y : V.obj) := c.val (c.read x * c.read y)
def inv (x : V.obj) := c.val (c.read x)⁻¹

theorem representative (x : Point G) : Rel K' (c.read (c.val x)) x :=
  (c.kernel _ _).mp (c.onto _ (c.mem _))

theorem prod (h : Normal K') (x y : Point G) :
    c.times (c.val x) (c.val y) = c.val (x*y) :=
  (c.kernel _ _).mpr (h.times (c.representative x) (c.representative y))

theorem neg (h : Normal K') (x : Point G) : c.inv (c.val x) = c.val x⁻¹ :=
  (c.kernel _ _).mpr (h.inv (c.representative x))

theorem cover {x : V.obj} (u : V.mem x Y) : ∃ a, c.val a = x :=
  ⟨_,c.onto _ u⟩

theorem group (h : Normal K') : Data V Y (c.val 1) c.times c.inv := by
  refine ⟨fun a b => c.df ((c.take a).mul (c.take b)),fun a => c.df (c.take a).inv,
    fun _ _ _ _ => c.mem _,fun _ _ => c.mem _,c.mem _,?_,?_,?_⟩
  · intro x y z a b d
    obtain ⟨x,rfl⟩ := c.cover a
    obtain ⟨y,rfl⟩ := c.cover b
    obtain ⟨z,rfl⟩ := c.cover d
    rw [c.prod h,c.prod h,c.prod h,c.prod h,mul_assoc]
  · intro x a
    obtain ⟨x,rfl⟩ := c.cover a
    rw [c.prod h,one_mul]
  intro x a
  obtain ⟨x,rfl⟩ := c.cover a
  rw [c.neg h,c.prod h,inv_mul_cancel]
end Classes
end Cosets
end Interval
end IU1636.Relative
