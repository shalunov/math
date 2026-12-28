import BalanceBracket1636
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

namespace Guest
variable {s : Letters G} (u' : Guest s K E A X Y f I μ)

open Derivation (Ring Scaled)
variable {R' : Ring V} {s' : Letters R'.G}

theorem model (g : Guest s' L E S X Y f I μ) (w : Scaled R' K A B e L E μ)
    (b : Field V.toSets K A B z e) :
    ∃ P J N H, Derivation.Model V.toSets K A B e L E Y P (base R'.G f) J N H ∧
      Represents V Y P (law V f I μ V.one) ∧ Represents V Y N (law V f I μ V.empty) := by
  obtain ⟨P,J,N,t,p,n,j⟩ := g.lie w
  obtain ⟨H,c⟩ := make_chart (descDF g.image.df f I) g.image.stable
  have a := compare (μ:=law V f I μ) w.alphabet g.image.point (run_closed c.chart) c.atSlot
  exact ⟨P,J,N,H,⟨t,c.chart,fun x y u v =>
    ⟨(c.atSlot a.mul u v).trans (n.same u v).symm,(c.atSlot a.plus u v).trans (p.same u v).symm,
      (c.atSlot a.neg u v).trans (j x y u v).symm⟩,
    Derivation.transport a b (g.linear b w.alphabet w.laws),
    (equations (fun _ l _ _ a b => c.atSlot l a b)).mpr g.satisfies⟩,p,n⟩

open scoped commutatorElement

theorem group_quotient (h : ∀ x y : Point G, ⁅⁅x,y⁆,y⁆ = 1)
    (a b c : Point G) (p : ⁅⁅b,c⁆,a⁆ ≠ 1) (e : Conjugation.Models G E)
    (m : ∀ x, V.mem x A → Legal (groupLetters h a b c p) x) (l : V.AtMost A V.omegaTwo) :
    ∃ X Y f I P J, Guest (groupLetters h a b c p) V.two E A X Y f I (Conjugation.operation G) ∧
      Conjugation.Book V.toSets Y P (base G f) J E ∧
      Represents V Y P (law V f I (Conjugation.operation G) V.empty) := by
  obtain ⟨X,Y,f,I,g⟩ := groupGuest h a b c p e m l
  obtain ⟨P,J,t,r⟩ := g.book
  exact ⟨X,Y,f,I,P,J,g,t,r⟩

theorem lie_quotient (h : ∀ x y, R'.br (R'.br x y) y = 1)
    (a b c : Point R'.G) (p : R'.br (R'.br b c) a ≠ 1)
    (w : Scaled R' K A B e L E μ) (d : Field V.toSets K A B z e) (u : V.AtMost K V.omegaTwo)
    (m : ∀ x, V.mem x S → Legal (lieLetters h a b c p) x) (l : V.AtMost S V.omegaTwo) :
    ∃ X Y f I P J N H, Guest (lieLetters h a b c p) L E S X Y f I μ ∧
      Derivation.Model V.toSets K A B e L E Y P (base R'.G f) J N H ∧
      Represents V Y P (law V f I μ V.one) ∧ Represents V Y N (law V f I μ V.empty) := by
  obtain ⟨X,Y,f,I,g⟩ := lieGuest h a b c p w u m l
  obtain ⟨P,J,N,H,t,r,q⟩ := g.model w d
  exact ⟨X,Y,f,I,P,J,N,H,g,t,r,q⟩

end Guest
end Balance
end Interval
end IU1636.Relative
