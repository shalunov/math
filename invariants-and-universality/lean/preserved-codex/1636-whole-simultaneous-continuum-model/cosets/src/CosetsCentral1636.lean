import CosetsRestriction1636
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

structure Central (K : Point G → Prop) : Prop where
  sub : Cyclic.Group K
  center : ∀ x, K x → ∀ y, x*y=y*x
  small : ∀ x y : Point G, K ⁅x,y⁆

theorem Central.normal (h : Central K') : Normal K' := by
  refine ⟨h.sub,fun x z a => ?_⟩
  rw [←h.center _ a,mul_inv_cancel_right]
  exact a

structure Character (K : Point G → Prop) (H : GroupCode V) where
  val : Point G → Point H
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DG 𝒞 (fun t => val (u t))
  times : ∀ x y, K x → K y → val (x*y) = val x * val y

def Faithful (c : Character K' H) := ∀ x y, K' x → K' y → c.val x = c.val y → x=y

def Receives (H : GroupCode V) :=
  ∀ G : GroupCode V, Abelian G → V.AtMost G.carrier V.omegaTwo →
    ∃ f, IU16410.Embedding G H f

theorem Central.embed (s : Central K') (l : V.AtMost G.carrier V.omegaTwo) (u : Receives H) :
    ∃ c : Character K' H, Faithful c := by
  obtain ⟨L,⟨r⟩⟩ := restrict s.sub
  have a : Abelian L := by
    intro x y
    apply r.inj
    rw [r.times,r.times,s.center _ (r.mem x)]
  obtain ⟨f,m,i⟩ := u L a (IU16410.ZFCModel.trans (sub_bound r.sub) l)
  let q := Arrow.ofMap m
  let g (x : Point G) := Point.read L x.v
  have d : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {v : 𝒳 → Point G},
      DG 𝒞 v → DG 𝒞 (fun t => q.val (g (v t))) := fun h => q.df (DG.read h.val)
  have t (x y) (b : K' x) (c : K' y) :
      q.val (g (x*y)) = q.val (g x) * q.val (g y) := by
    rw [←q.times]
    apply congrArg q.val
    apply r.inj
    unfold g
    rw [r.back (s.sub.times b c),r.times,r.back b,r.back c]
  refine ⟨⟨fun x => q.val (g x),d,t⟩,?_⟩
  intro x y b c e
  have w : g x = g y := Point.ext (i _ _ (g x).mem (g y).mem (congrArg Point.v e))
  exact (r.back b).symm.trans ((congrArg r.val w).trans (r.back c))

def center (G : GroupCode V) (x : Point G) := ∀ y, x*y=y*x

theorem central_of_class_two (t : ∀ x y z : Point G, ⁅⁅x,y⁆,z⁆ = 1) : Central (center G) := by
  refine ⟨⟨?_,?_,?_,?_⟩,fun _ h => h,fun x y z => commutatorElement_eq_one_iff_mul_comm.mp (t x y z)⟩
  · intro _ _ x d
    apply IU16410.DP.allG
    exact IU16410.DP.eqG (d.up.mul (DG.read (DF.here _))) ((DG.read (DF.here _)).mul d.up)
  · intro y
    rw [mul_one,one_mul]
  · intro x y a b z
    rw [mul_assoc,b z,←mul_assoc,a z,mul_assoc]
  intro x a z
  apply mul_left_cancel (a:=x)
  rw [←mul_assoc,mul_inv_cancel,one_mul,←mul_assoc,a z,mul_inv_cancel_right]
end Cosets
end Interval
end IU1636.Relative
