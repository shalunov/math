import BalanceSingle1636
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
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

structure Plane (G : GroupCode V) where
  C : Point G → Prop
  defn : ∀ {X : Type} {D : V.Ctx X} {f : X → Point G}, DG D f → DP D (fun x => C (f x))
  unit : C 1
  add : ∀ ⦃p q⦄, C p → C q → C (p*q)
  neg : ∀ ⦃p⦄, C p → C p⁻¹
  comm : ∀ ⦃p q⦄, C p → C q → p*q = q*p

namespace Plane
variable (c : Plane G)
abbrev In (α : V.obj → Point G) := ∀ i, V.mem i V.omegaTwo → c.C (α i)

theorem add4 {x y a b : Point G} (p : c.C y) (q : c.C a) :
    x*y*(a*b) = x*a*(y*b) := by
  rw [mul_assoc x,mul_assoc x,←mul_assoc y,c.comm p q,mul_assoc]

theorem sums (a : c.In α) (u : Sum c.C α p') (v : Sum c.C β q') :
    Sum c.C (fun i => α i * β i) (p' * q') := by
  obtain ⟨S,h⟩ := u
  obtain ⟨T,l⟩ := v
  have d (R) : DG (singleC V) (seen G R) := DG.read ((DF.const _ _).ev (DF.input V))
  apply certify ((d S).mul (d T))
  refine ⟨by dsimp only; rw [h.1,l.1,mul_one],by dsimp only; rw [h.2.1,l.2.1],?_⟩
  intro i hi
  refine ⟨c.add (h.2.2 i hi).1 (l.2.2 i hi).1,fun e => ?_⟩
  obtain ⟨r,t,j⟩ := common (ord_mem (cut V) hi) ((h.2.2 i hi).2 e) ((l.2.2 i hi).2 e)
  refine ⟨r,t,fun k hk m => ?_⟩
  dsimp only
  obtain ⟨p,q⟩ := j _ hk m
  rw [p,q,c.add4 (a _ (prior hi hk)) (l.2.2 k ((cut V).1 _ hi _ hk)).1]

theorem image {f : Point G → Point G}
    (d : ∀ {X : Type} {D : V.Ctx X} {g : X → Point G}, DG D g → DG D (fun z => f (g z)))
    (e : f 1 = 1) (l : ∀ x, c.C x → c.C (f x))
    (m : ∀ x y, c.C x → c.C y → f (x*y) = f x * f y)
    (a : c.In α) (u : Sum c.C α p') : Sum c.C (fun i => f (α i)) (f p') := by
  obtain ⟨S,h⟩ := u
  have b : DG (singleC V) (seen G S) := DG.read ((DF.const _ _).ev (DF.input V))
  apply certify (d b)
  refine ⟨by dsimp only; rw [h.1,e],by dsimp only; rw [h.2.1],?_⟩
  intro i hi
  refine ⟨l _ (h.2.2 i hi).1,fun t => ?_⟩
  obtain ⟨r,k,j⟩ := (h.2.2 i hi).2 t
  refine ⟨r,k,fun z hz n => ?_⟩
  dsimp only
  rw [j _ hz n,m _ _ (h.2.2 z ((cut V).1 _ hi _ hz)).1 (a _ (prior hi hz))]

theorem negative (a : c.In α) (u : Sum c.C α p') :
    Sum c.C (fun i => (α i)⁻¹) p'⁻¹ := by
  apply c.image (f:=fun x => x⁻¹) (fun h => h.inv) (inv_one) (fun _ h => c.neg h) _ a u
  intro x y p q
  rw [mul_inv_rev,c.comm (c.neg q) (c.neg p)]
end Plane

end Balance
end Interval
end IU1636.Relative
