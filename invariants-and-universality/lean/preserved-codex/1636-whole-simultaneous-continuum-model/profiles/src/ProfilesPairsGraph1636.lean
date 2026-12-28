import ProfilesPull1636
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
namespace Profiles
open IU16410 (Sets GroupCode Point DG)
open scoped Classical commutatorElement
open Cyclic Cosets Exponents Stitch
open Records (Operator Internal)
open Labelled (Tags Decoder tags_low)
variable {G H D' Z' : GroupCode V} {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {x' y' z' : Point G} {a' b' : Point H} {i' j' : V.N}
variable {s' : Cosets.Layer G} {t' : Cosets.Layer H}
variable {c' : Character s'.K D'} {d' : Character t'.K D'}
variable {δ : V.obj → V.obj → V.obj}
variable {N' : GroupCode V} {s'' : Cosets.Layer Z'} {d'' : Character s''.K D'}
variable {m' : SortKind}

def Graph (s : Cosets.Layer G) (t : Cosets.Layer H) (c : Character s.K D')
    (d : Character t.K D') (x : Point G) (y : Point H) := s.K x ∧ t.K y ∧ c.val x = d.val y

theorem base : Formula (Graph s' t' c' d') :=
  fun u v => (s'.central.sub.1 u).both ((t'.central.sub.1 v).both
    (IU16410.DP.eqG (c'.df u) (d'.df v)))

theorem plane : Plane (Graph s' t' c' d') := by
  refine ⟨⟨s'.central.sub.one,t'.central.sub.one,
    (unit _ s'.central.sub).trans (unit _ t'.central.sub).symm⟩,?_,?_⟩
  · rintro x y z w ⟨a,b,e⟩ ⟨p,q,h⟩
    refine ⟨s'.central.sub.times a p,t'.central.sub.times b q,?_⟩
    rw [c'.times _ _ a p,d'.times _ _ b q,e,h]
  rintro x y ⟨a,b,e⟩
  exact ⟨s'.central.sub.inv a,t'.central.sub.inv b,by rw [inverse c' a,inverse d' b,e]⟩

theorem single (a : Faithful d') : Single (Graph s' t' c' d') := by
  rintro y ⟨_,h,w⟩
  exact a _ _ h t'.central.sub.one (w.symm.trans
    ((unit _ s'.central.sub).trans (unit _ t'.central.sub).symm))

theorem back (a : Faithful c') : Single (Rev (Graph s' t' c' d')) := by
  rintro x ⟨h,_,w⟩
  exact a _ _ h s'.central.sub.one (w.trans
    ((unit _ t'.central.sub).trans (unit _ s'.central.sub).symm))

variable {B' P' : Point G → Prop}
def Points (w : Draw s' c' t' d') (B : Point G → Prop) (x y) := B x ∧ w.val x = y

theorem Draw.powers (w : Draw s' c' t' d') (x n) (a : s'.K (power x n)) :
    Graph s' t' c' d' (power x n) (power (w.val x) n) :=
  ⟨a,(w.member _ _).mpr a,(w.times _ _ a).symm⟩

theorem Draw.covers (w : Draw s' c' t' d') : Included s'.K (Defined (Graph s' t' c' d')) := by
  intro x a
  have b := w.powers x 1 (by rwa [first])
  exact ⟨w.val x,by simpa only [first] using b⟩
end Profiles
end Interval
end IU1636.Relative
