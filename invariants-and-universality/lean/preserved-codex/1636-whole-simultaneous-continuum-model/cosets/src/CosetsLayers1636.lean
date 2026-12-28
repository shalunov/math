import CosetsCentral1636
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

open scoped commutatorElement
structure Layer (G : GroupCode V) where
  K : Point G → Prop
  central : Central K
  br : Point G → Point G → Point G
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u v : 𝒳 → Point G},
    DG 𝒞 u → DG 𝒞 v → DG 𝒞 (fun z => br (u z) (v z))
  left : ∀ x y z, br (x*y) z = br x z * br y z
  right : ∀ x y z, br x (y*z) = br x y * br x z
  range : ∀ x y, K (br x y)
  kill : ∀ x, K x → ∀ y, br x y = 1 ∧ br y x = 1

def groupLayer (t : ∀ x y z : Point G, ⁅⁅x,y⁆,z⁆ = 1) : Layer G where
  K := center G
  central := central_of_class_two t
  br x y := ⁅x,y⁆
  df := (Balance.group G (fun x y => t x y y)).df
  left := by
    intro x y z
    have u := (central_of_class_two t).small y z
    have d := (Balance.group G (fun x y => t x y y)).step x y z (u x).symm
    exact d.trans (u _)
  right := by
    intro x y z
    calc
      ⁅x,y*z⁆ = ⁅x,y⁆*(y*⁅x,z⁆*y⁻¹) := by simp only [commutatorElement_def]; group
      _ = _ := by rw [←(central_of_class_two t).small x z y,mul_inv_cancel_right]
  range := (central_of_class_two t).small
  kill := fun _ a y => ⟨commutatorElement_eq_one_iff_mul_comm.mpr (a y),
    commutatorElement_eq_one_iff_mul_comm.mpr (a y).symm⟩

def ofBook (h : Conjugation.Book V.toSets X M o I E) (a : ¬Alternation.GroupCase.Failure V.toSets E) :
    Layer (Conjugation.group h.1) :=
  groupLayer (fun x y z => Point.ext (Classical.byContradiction fun l =>
    a ⟨_,_,_,_,h,_,_,_,x.mem,y.mem,z.mem,l⟩))

namespace Layer
variable (s : Layer G)
theorem zero (x : Point G) : s.br 1 x = 1 := (s.kill _ s.central.sub.one _).1
theorem unit (x : Point G) : s.br x 1 = 1 := (s.kill _ s.central.sub.one _).2
theorem neg (x y : Point G) : s.br x⁻¹ y = (s.br x y)⁻¹ :=
  (inv_eq_of_mul_eq_one_right ((s.left _ _ _).symm.trans (by rw [mul_inv_cancel,s.zero]))).symm
theorem opposite (x y : Point G) : s.br x y⁻¹ = (s.br x y)⁻¹ :=
  (inv_eq_of_mul_eq_one_right ((s.right _ _ _).symm.trans (by rw [mul_inv_cancel,s.unit]))).symm
theorem normal : Normal s.K := s.central.normal
theorem descend (a : Rel s.K x' y') (b : Rel s.K a' b') : s.br x' a' = s.br y' b' := by
  have u := (s.kill _ a a').1
  have v := (s.kill _ b y').2
  rw [s.left,s.neg,mul_inv_eq_one] at u
  rw [s.right,s.opposite,mul_inv_eq_one] at v
  exact u.trans v
end Layer
end Cosets
end Interval
end IU1636.Relative
