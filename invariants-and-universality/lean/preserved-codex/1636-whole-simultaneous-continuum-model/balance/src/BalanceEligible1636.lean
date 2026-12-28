import BalanceVisible1636
import BalanceScalars1636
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

abbrev coords (V : ZFCModel.{0}) := cross V V.omegaTwo (sq V V.two)
abbrev slot (V : ZFCModel.{0}) (i x y : V.obj) := V.ordered i (V.ordered x y)
def sectionAt (G : GroupCode V) (S : V.obj) : Seq G :=
  fun i => ⟨seen G S (slot V i V.empty V.empty),seen G S (slot V i V.empty V.one),
    seen G S (slot V i V.one V.empty),seen G S (slot V i V.one V.one)⟩

def Eligible (s : Letters G) (x : Seq G) :=
  ∀ T, Null s (sectionAt G T) → Null s (action s (sectionAt G T) x)

def Eqn (s : Letters G) (x y : Seq G) := Null s (x*y⁻¹)

variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳} {f g : 𝒳 → V.obj}
theorem sectionDQ (a : DF 𝒞 f) (b : DF 𝒞 g) : DQ 𝒞 (fun z => sectionAt G (f z) (g z)) := by
  constructor <;> exact seenDG a (b.ordered ((DF.const _ _).ordered (DF.const _ _)))

theorem sourceDP (s : Letters G) (p : DF 𝒞 f) : DP 𝒞 (fun z => Null s (sectionAt G (f z))) :=
  nullDP s (sectionDQ p.up (DF.here _)) (sectionDQ p.up.up.up.up (DF.here _))

theorem eligibleDP (s : Letters G) (p : DF 𝒞 f) :
    DP 𝒞 (fun z => Eligible s (sectionAt G (f z))) := by
  unfold Eligible
  apply DP.every
  apply DP.imp (sourceDP s (DF.here _))
  apply nullDP
  · exact DQ.act _ (sectionDQ (DF.here _).up (DF.here _)) (sectionDQ p.up.up (DF.here _))
  exact DQ.act _ (sectionDQ (DF.here _).up.up.up.up (DF.here _)) (sectionDQ p.up.up.up.up.up (DF.here _))

theorem eqnDP (s : Letters G) (p : DF 𝒞 f) (q : DF 𝒞 g) :
    DP 𝒞 (fun z => Eqn s (sectionAt G (f z)) (sectionAt G (g z))) :=
  nullDP s ((sectionDQ p.up (DF.here _)).mul (sectionDQ q.up (DF.here _)).inv)
    ((sectionDQ p.up.up.up.up (DF.here _)).mul (sectionDQ q.up.up.up.up (DF.here _)).inv)

namespace Eligible
variable {s : Letters G} {x y : Seq G}

theorem transfer (h : Eligible s x) (e : ∀ i, V.mem i V.omegaTwo → x i = y i) :
    Eligible s y := by
  intro T p
  exact (h T p).congr (fun _ k => congrArg (Quad.act s.toCubic _) (e _ k))

theorem one (s : Letters G) : Eligible s 1 :=
  fun _ p => p.with_zero (fun _ h => (p.1 _ h).for_unit)

theorem product (h : Eligible s x) (l : Eligible s y) : Eligible s (x*y) := by
  intro T p
  apply ((h T p).mul (l T p)).congr
  intro i hi
  obtain ⟨a,b,c,d,_⟩ := p.1 _ hi
  have e {z : Point G} (w : s.Layer z) (u v) : s.br z (u*v) = s.br z u * s.br z v := by
    have k : s.Central (s.br v z) := by rw [←s.swap z]; exact s.z_neg (w.1 _)
    rw [←s.swap (u*v),s.step _ _ _ (s.comm (k _)).symm,mul_inv_rev,s.swap,s.swap]
  change Quad.mk _ _ _ _ = Quad.mk _ _ _ _
  congr 1
  · exact (e a (x i).x (y i).x).symm
  · exact (e b (x i).y (y i).y).symm
  · exact (e c (x i).u (y i).u).symm
  exact (e d (x i).v (y i).v).symm
end Eligible

end Balance
end Interval
end IU1636.Relative
