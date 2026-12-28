import BalanceImages1636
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

abbrev desc (V : ZFCModel.{0}) (f I : V.obj) (μ : V.obj → V.obj → V.obj → V.obj)
    (k x y : V.obj) := V.ev f (μ k (V.ev I x) (V.ev I y))

theorem descDF (d : Equations.Ternary V μ) (f I : V.obj) : Equations.Ternary V (desc V f I μ) := by
  intro _ _ k x y a b c
  exact (DF.const _ f).ev (d a ((DF.const _ I).ev b) ((DF.const _ I).ev c))

def Preserves (s : Letters G) (K X : V.obj) (μ : V.obj → V.obj → V.obj → V.obj) :=
  ∀ ⦃k x y u v⦄, V.mem k K → V.mem x X → V.mem y X → V.mem u X → V.mem v X →
    Related s x u → Related s y v → Related s (μ k x y) (μ k u v)

theorem Classes.descend {s : Letters G} (a : Classes s X Y f I)
    (t : Equations.Ternary V μ) (h : V.mem o X) (c : Equations.Closed V K X μ)
    (b : Preserves s K X μ) : Image V K X o Y (V.ev f o) f I μ (desc V f I μ) := by
  refine ⟨a.toProjection,t,h,c,rfl,?_⟩
  have r (x) (hx : V.mem x X) : V.mem (V.ev I (V.ev f x)) X := ev_mem a.section_map (ev_mem a.map hx)
  have l (x) (hx : V.mem x X) : Related s x (V.ev I (V.ev f x)) :=
    (a.kernel hx (r x hx)).mp (a.onto (ev_mem a.map hx)).symm
  intro k x y u p q
  exact (a.kernel (c k u p q) (c k u (r x p) (r y q))).mpr
    (b u p q (r x p) (r y q) (l x p) (l y q))

theorem quotient_theory {s : Letters G} (t : Equations.Ternary V μ) (h : V.mem o X)
    (c : Equations.Closed V K X μ) (b : Preserves s K X μ)
    (m : Equations.Satisfies V K E X o μ) (u : V.AtMost X V.omegaTwo) :
    ∃ Y f I, V.AtMost Y V.omegaTwo ∧ Classes s X Y f I ∧
      Image V K X o Y (V.ev f o) f I μ (desc V f I μ) ∧
      Equations.Satisfies V K E Y (V.ev f o) (desc V f I μ) := by
  obtain ⟨Y,f,I,k,a⟩ := quotient s X
  have d := a.descend t h c b
  exact ⟨Y,f,I,IU16410.ZFCModel.trans k u,a,d,d.equations m⟩

end Balance
end Interval
end IU1636.Relative
