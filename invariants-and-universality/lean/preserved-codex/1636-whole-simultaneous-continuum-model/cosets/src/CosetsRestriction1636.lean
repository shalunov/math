import CosetsProjection1636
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

structure Restriction (B : Point G → Prop) (H : GroupCode V) extends Arrow H G where
  inc : ∀ x, (val x).v = x.v
  sub : V.sub H.carrier G.carrier
  image : ∀ x : Point G, V.mem x.v H.carrier ↔ B x

theorem restrict (h : Cyclic.Group K') :
    ∃ H : GroupCode V, Nonempty (Restriction K' H) := by
  obtain ⟨A,b,rfl⟩ := Definable.code (B':=K') h.1
  let μ (x y) := (Point.read G x * Point.read G y).v
  let ι (x) := ((Point.read G x)⁻¹).v
  have r (x) (a : V.mem x A) : ∃ p : Point G, part G A p ∧ x = p.v :=
    ⟨⟨x,b x a⟩,a,rfl⟩
  have d : Data V A G.id μ ι := by
    refine ⟨fun a b => ((DG.read a).mul (DG.read b)).val,fun a => (DG.read a).inv.val,
      ?_,?_,h.one,?_,?_,?_⟩
    · intro x y a c
      obtain ⟨u,i,rfl⟩ := r _ a
      obtain ⟨v,j,rfl⟩ := r _ c
      simp only [μ,Point.read_v]
      exact h.times i j
    · intro x a
      obtain ⟨u,i,rfl⟩ := r _ a
      simp only [ι,Point.read_v]
      exact h.inv i
    · intro x y z a c l
      obtain ⟨u,_,rfl⟩ := r _ a
      obtain ⟨v,_,rfl⟩ := r _ c
      obtain ⟨w,_,rfl⟩ := r _ l
      simp only [μ,Point.read_v,mul_assoc]
    · intro x a
      obtain ⟨u,_,rfl⟩ := r _ a
      change μ (1 : Point G).v u.v = _
      simp only [μ,Point.read_v,one_mul]
    intro x a
    obtain ⟨u,_,rfl⟩ := r _ a
    simp only [μ,ι,Point.read_v,inv_mul_cancel]
    rfl
  obtain ⟨H,rfl,_,p,_⟩ := d.group
  let v (x : Point H) : Point G := ⟨x.v,b _ x.mem⟩
  refine ⟨H,⟨⟨⟨v,fun a => a.val,?_⟩,fun _ => rfl,b,fun _ => Iff.rfl⟩⟩⟩
  intro x y
  apply Point.ext
  change H.prod x.v y.v = (v x * v y).v
  rw [p _ _ x.mem y.mem]
  change μ (v x).v (v y).v = _
  simp only [μ,Point.read_v]

namespace Restriction
variable (r' : Restriction K' H)

theorem inj : Function.Injective r'.val := by
  intro x y h
  apply Point.ext
  rw [←r'.inc x,←r'.inc y,h]
theorem mem (x : Point H) : K' (r'.val x) := by
  apply (r'.image _).mp
  rw [r'.inc x]
  exact x.mem
theorem back (a : K' x') : r'.val (Point.read H x'.v) = x' := by
  apply Point.ext
  rw [r'.inc]
  exact congrArg Point.v (Point.read_v (G:=H) ⟨_,(r'.image _).mpr a⟩)
end Restriction
end Cosets
end Interval
end IU1636.Relative
