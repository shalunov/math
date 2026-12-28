import RecordsLimits1636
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
namespace Records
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
open Stitch

variable (C : Stitch.Power G I)

theorem swap (a : Abelian G) : Abelian C.H := by
  intro x y
  apply C.ext
  intro i e
  rw [C.times e,C.times e,a]

def Blend (J i : V.obj) (x : Point C.H) (y : Point G) :=
  ∃ z v w, HullAt C J z v ∧ Axis C i w ∧ x=z*w ∧ y=v*C.get w i

theorem blendD (J i : V.obj) : Formula (Blend C J i) := by
  intro _ _ x y u v
  apply IU16410.DP.exG
  apply IU16410.DP.exG
  apply IU16410.DP.exG
  apply DP.both (hullDF C J (DG.read DF.here2) (DG.read DF.here1))
  apply DP.both
  · apply DP.every
    exact (DP.mem (DF.here _) (DF.const _ _)).imp
      ((DP.eq (DF.here _) (DF.const _ i)).neg.imp
        (IU16410.DP.eqG (C.df (DG.read DF.here1) (DF.here _)) (DG.const _ _)))
  exact (IU16410.DP.eqG u.up.up.up (by expo1636)).both
    (IU16410.DP.eqG v.up.up.up ((DG.read DF.here1).mul (C.df (DG.read (DF.here _)) (DF.const _ _))))

theorem interchange (a : Abelian G) (x y z w : Point G) : x*y*(z*w) = x*z*(y*w) := by
  rw [←mul_assoc,mul_assoc x y,a y z,←mul_assoc,mul_assoc]

theorem blend (a : Abelian G) (e : V.mem i I) (J : V.obj) : Plane (Blend C J i) := by
  have r := plane C J
  refine ⟨⟨1,1,1,r.1,fun _ b _ => C.one b,(one_mul _).symm,by rw [C.one e,one_mul]⟩,?_,?_⟩
  · rintro _ _ _ _ ⟨x,y,z,u,v,rfl,rfl⟩ ⟨p,q,w,t,h,rfl,rfl⟩
    refine ⟨x*p,y*q,z*w,r.2.1 _ _ _ _ u t,?_,interchange (swap C a) _ _ _ _,?_⟩
    · intro j b l
      rw [C.times b,v _ b l,h _ b l,mul_one]
    rw [C.times e,interchange a]
  rintro _ _ ⟨x,y,z,u,v,rfl,rfl⟩
  refine ⟨x⁻¹,y⁻¹,z⁻¹,r.2.2 _ _ u,?_,?_,?_⟩
  · intro j b l
    rw [C.inv b,v _ b l,inv_one]
  · rw [mul_inv_rev,swap C a]
  rw [C.inv e,mul_inv_rev,a]

theorem extend (a : Abelian G) (e : V.mem i I) (u : ¬ V.mem i J) (b : Consistent C J) :
    Consistent C (join V J (V.singleton i)) := by
  have l : Below (HullAt C (join V J (V.singleton i))) (Blend C J i) := by
    apply Closure.le (blendD C J i) (blend C a e J)
    · rintro _ _ ⟨rfl,rfl⟩
      exact (blend C a e J).1
    rintro x y ⟨j,m,h,rfl⟩
    rw [join_iff,V.singleton_iff_mem] at m
    rcases m with d|rfl
    · exact ⟨x,_,1,Closure.seed ⟨j,d,h,rfl⟩,fun _ k _ => C.one k,(mul_one _).symm,
        by rw [C.one e,mul_one]⟩
    exact ⟨1,1,x,(plane C J).1,h,(one_mul _).symm,(one_mul _).symm⟩
  intro y p
  obtain ⟨x,v,z,r,h,w,rfl⟩ := l _ _ p
  have g := off C e u r
  have k := congrArg (fun x => C.get x i) w
  rw [C.times e,g,one_mul,C.one e] at k
  have o : z = 1 := C.ext (fun j a => by
    rw [C.one a]; by_cases c : j=i
    · rw [c,←k]
    exact h _ a c)
  rw [o,mul_one] at w
  rw [←w] at r
  rw [←k,mul_one]
  exact b _ r
end Records
end Interval
end IU1636.Relative
