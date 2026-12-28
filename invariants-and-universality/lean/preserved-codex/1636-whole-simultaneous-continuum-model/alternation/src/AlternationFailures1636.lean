import AlternationBounds1636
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
namespace Alternation
open Balance
open Multiplication Language Expansion
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj → V.obj} {v : V.obj}
open IU16410.Construct (successor_ord)
variable {G : GroupCode V} {α β γ : V.obj → Point G} {p' q' : Point G}

namespace GroupCase

def comm (V : Sets.{0}) (M I x y : V.obj) :=
  V.productAt M (V.productAt M (V.productAt M x y) (V.app I x)) (V.app I y)

def Failure (V : Sets.{0}) (E : V.obj) :=
  ∃ X M o I, Conjugation.Book V X M o I E ∧
    ∃ x y z, V.mem x X ∧ V.mem y X ∧ V.mem z X ∧ ¬comm V M I (comm V M I x y) z = o

def Negative (V : Sets.{0}) :=
  ∀ T, V.Next V.omegaTwo T → ∀ E, Failure V E → Conjugation.Minimum V E T

open scoped commutatorElement

theorem engel (a : ¬ Conjugation.Failure V.toSets E) (t : Conjugation.Models G E)
    (x y : Point G) : ⁅⁅x,y⁆,y⁆ = 1 := by
  have e : x*y*x⁻¹*y = y*(x*y*x⁻¹) := by
    apply Point.ext
    exact Classical.byContradiction (fun h => a ⟨_,_,_,_,(Conjugation.book G).mpr t,_,_,x.mem,y.mem,h⟩)
  apply commutatorElement_eq_one_iff_commute.mpr
  change ⁅x,y⁆ * y = y * ⁅x,y⁆
  rw [commutatorElement_def,inv_mul_cancel_right,←mul_assoc,←e,mul_inv_cancel_right]

theorem minimum (g : Guesses V D) (u : ScaleAt V T) (h : Failure V.toSets E) :
    Conjugation.Minimum V.toSets E T := by
  by_cases a : Conjugation.Failure V.toSets E
  · exact Conjugation.minimum g u a
  obtain ⟨X,M,o,I,k,x,y,z,hx,hy,hz,p⟩ := h
  let H := Conjugation.group k.1
  have m := (Conjugation.book H).mp k
  have b (U) (v : Conjugation.Covers V.toSets E U) : V.AtMost T U :=
    lower g u v (engel a m) ⟨z,hz⟩ ⟨x,hx⟩ ⟨y,hy⟩ (fun l => p (congrArg Point.v l)) m
  obtain ⟨U,t,r⟩ := Conjugation.upper u E
  exact ⟨⟨_,t,antisymm r (b U t)⟩,b⟩

theorem negative (g : Guesses V D) (u : ScaleAt V T) : Negative V.toSets := by
  intro W n E h
  obtain rfl := next_unique u.1 n
  exact minimum g u h
end GroupCase

namespace LieCase
def Failure (V : Sets.{0}) (K A B e L E : V.obj) :=
  ∃ X P o I M H, Derivation.Model V K A B e L E X P o I M H ∧
    ∃ x y z, V.mem x X ∧ V.mem y X ∧ V.mem z X ∧ ¬ V.productAt M (V.productAt M x y) z = o

def Negative (V : Sets.{0}) :=
  ∀ T, V.Next V.omegaTwo T → ∀ K A B z e, Field V K A B z e → V.AtMost K V.omegaTwo →
    ∃ L, Alphabet V K L ∧ ∀ E, Failure V K A B e L E → Derivation.Minimum V K A B e L E T

theorem minimum (g : Guesses V D) (u : ScaleAt V T) (f : Field V.toSets K A B z e)
    (b : V.AtMost K V.omegaTwo) (t : Alphabet V.toSets K L) (h : Failure V.toSets K A B e L E) :
    Derivation.Minimum V.toSets K A B e L E T := by
  by_cases a : Derivation.Failure V.toSets K A B e L E
  · exact Derivation.minimum g u f b t a
  obtain ⟨X,P,o,I,M,H,m,x,y,w,hx,hy,hw,p⟩ := h
  let R' := Derivation.ringOf m.1
  have eng (i j : Point R'.G) : R'.br (R'.br i j) j = 1 := by
    apply Point.ext
    exact Classical.byContradiction (fun k => a ⟨_,_,_,_,_,_,m,_,_,i.mem,j.mem,k⟩)
  have v (U) (q : Derivation.Covers V.toSets K A B e L E U) : V.AtMost T U :=
    lower g u q eng ⟨w,hw⟩ ⟨x,hx⟩ ⟨y,hy⟩ (fun l => p (congrArg Point.v l))
      (Derivation.scaled f t m) f b
  obtain ⟨U,l,r⟩ := Derivation.upper u f t E
  exact ⟨⟨_,l,antisymm r (v U l)⟩,v⟩

theorem negative (g : Guesses V D) (u : ScaleAt V T) : Negative V.toSets := by
  intro W n K A B z e f b
  obtain rfl := next_unique u.1 n
  obtain ⟨L,t⟩ := alphabet V K
  exact ⟨L,t,fun _ h => minimum g u f b t h⟩
end LieCase

end Alternation
end Interval
end IU1636.Relative
