import BalanceGenerate1636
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

variable {s : Letters G}
abbrev law (V : ZFCModel.{0}) (f I : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  desc V f I (rows V μ)

structure Guest (s : Letters G) (K E A X Y f I : V.obj)
    (μ : V.obj → V.obj → V.obj → V.obj) : Prop where
  part : Part s K X μ
  start : V.sub A X
  bound : V.AtMost Y V.omegaTwo
  classes : Classes s X Y f I
  image : Image V K X (neutral G) Y (V.ev f (neutral G)) f I (rows V μ) (law V f I μ)
  satisfies : Equations.Satisfies V K E Y (V.ev f (neutral G)) (law V f I μ)

theorem Signature.guest (a : Signature s K μ) (h : Equations.Satisfies V K E G.carrier G.id μ)
    (b : V.AtMost K V.omegaTwo) (m : ∀ x, V.mem x A → Legal s x) (l : V.AtMost A V.omegaTwo) :
    ∃ X Y f I, Guest s K E A X Y f I μ := by
  obtain ⟨X,j,u,r⟩ := a.generate b m l
  obtain ⟨Y,f,I,y,c,i,t⟩ := quotient_theory (internal a.df _) r.zero r.closed r.respect (r.theory h) u
  exact ⟨X,Y,f,I,r,j,y,c,i,t⟩

open scoped commutatorElement
def groupLetters (h : ∀ x y : Point G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : Point G) (p : ⁅⁅b,c⁆,a⁆ ≠ 1) : Letters G :=
  ⟨group G h,a,b,c,p⟩

theorem groupSignature (h : ∀ x y : Point G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : Point G) (p : ⁅⁅b,c⁆,a⁆ ≠ 1) :
    Signature (groupLetters h a b c p) V.two (Conjugation.operation G) := by
  have u : Sorts (groupLetters h a b c p) := .inl (fun _ _ => rfl)
  refine ⟨Conjugation.ternary G,Conjugation.closed G,?_⟩
  intro k hk
  rcases Conjugation.split_tag hk with rfl|rfl
  · exact ⟨_,.add u,fun x y => Conjugation.productAt G x.mem y.mem⟩
  exact ⟨_,.neg u,fun x _ => Conjugation.inverseAt G x.mem _⟩

theorem groupGuest (h : ∀ x y : Point G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : Point G) (p : ⁅⁅b,c⁆,a⁆ ≠ 1) (e : Conjugation.Models G E)
    (m : ∀ x, V.mem x A → Legal (groupLetters h a b c p) x) (l : V.AtMost A V.omegaTwo) :
    ∃ X Y f I, Guest (groupLetters h a b c p) V.two E A X Y f I (Conjugation.operation G) :=
  (groupSignature h a b c p).guest e (bit_bound (inf_two V)) m l

end Balance
end Interval
end IU1636.Relative
