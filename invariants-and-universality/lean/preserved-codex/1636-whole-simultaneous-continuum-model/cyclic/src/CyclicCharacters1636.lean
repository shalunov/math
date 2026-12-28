import CyclicMaximum1636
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
namespace Cyclic
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open Exponents
variable {G H : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {a' b' c' x' y' z' : Point G} {i' j' k' l' : V.N}
variable {B' C' K' : Point G → Prop} {T' : Circle V}

structure Arrow (G H : GroupCode V) where
  val : Point G → Point H
  df : ∀ {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {u : 𝒳 → Point G}, DG 𝒞 u → DG 𝒞 (fun z => val (u z))
  times : ∀ x y, val (x*y) = val x * val y

namespace Arrow
variable (q : Arrow G H)

theorem pow (x : Point G) (i : V.N) : q.val (power x i) = power (q.val x) i :=
  natural (φ:=q.val) (fun h => q.df h) q.times x i
theorem one : q.val 1 = 1 := by simpa only [start] using q.pow 1 0
theorem inverse (x : Point G) : q.val x⁻¹ = (q.val x)⁻¹ := by
  apply mul_left_cancel (a:=q.val x)
  rw [←q.times,mul_inv_cancel,mul_inv_cancel,q.one]

def image (B : Point G → Prop) (y : Point H) := ∃ x, B x ∧ q.val x = y

theorem subgroup (s : Group B') : Group (q.image B') := by
  refine ⟨?_,⟨1,s.one,q.one⟩,?_,?_⟩
  · intro _ _ _ u
    unfold image
    apply IU16410.DP.exG
    exact (s.1 (DG.read (DF.here _))).both (IU16410.DP.eqG (q.df (DG.read (DF.here _))) u.up)
  · rintro _ _ ⟨x,a,rfl⟩ ⟨y,b,rfl⟩
    exact ⟨_,s.times a b,q.times _ _⟩
  rintro _ ⟨x,h,rfl⟩
  exact ⟨_,s.inv h,q.inverse _⟩

def ofMap (m : IU16410.Hom G H f) : Arrow G H where
  val x := ⟨_,(m.1.2 _ x.mem).1⟩
  df := fun u => DF.image u.val m.1 fun _ => Point.mem _
  times x y := Point.ext (m.2.2 _ _ x.mem y.mem)

end Arrow

theorem character (g : Abelian G) (D : Circle V) (s : Group K')
    (p : Periodic K' x' i') (a : 0 < i') :
    ∃ q : Arrow G D.G, (∀ z, K' z → q.val z = 1) ∧ q.val x' = D.mark 1 i' a := by
  let y := D.mark 1 i' a
  let R (x : Point G) (b : Point D.G) := K' x ∧ b = 1
  have d : Formula R := fun u v => (s.1 u).both (IU16410.DP.eqG v (DG.const _ _))
  have h : Plane R := by
    refine ⟨⟨s.one,rfl⟩,?_,?_⟩
    · rintro _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
      exact ⟨s.times u v,mul_one 1⟩
    rintro _ _ ⟨u,rfl⟩
    exact ⟨s.inv u,inv_one⟩
  have t : Respects R x' y := by
    rintro j b ⟨u,rfl⟩
    obtain ⟨k,rfl⟩ := p.2 j u
    rw [mul,show power y i' = 1 from (D.exact_order _ a).1,unit]
  obtain ⟨f,m,u⟩ := extend_graph g D.swap D.divisible (Adjoin.formula d x' y)
    (Adjoin.plane h g D.swap _ _) (Adjoin.single h t)
  have r (x z) (c : Adjoin R x' y x z) : (Arrow.ofMap m).val x = z :=
    Point.ext ((ev_map m.1 x.mem).symm.trans (u x z c))
  exact ⟨Arrow.ofMap m,fun z k => r z 1 (Adjoin.le x' y ⟨k,rfl⟩),r _ _ (Adjoin.new h _ _)⟩

end Cyclic
end Interval
end IU1636.Relative
