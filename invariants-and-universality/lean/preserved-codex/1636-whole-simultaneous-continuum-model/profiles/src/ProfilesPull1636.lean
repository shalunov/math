import ProfilesIdentity1636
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
namespace Cut
variable {B' : Point H → Prop} (r' : Restriction B' Z') (low : Included t'.K B')

def pull (w : Draw s' c' t' d') (m : ∀ x, B' (w.val x)) :
    Draw s' c' (layer r' low) (character r' low d') where
  val x := Point.read Z' (w.val x).v
  df a := DG.read (w.df a).val
  member x n := by
    change t'.K (r'.val _) ↔ _
    rw [r'.toArrow.pow,r'.back (m x),w.member]
  times x n h := by
    change d'.val (r'.val _) = _
    rw [r'.toArrow.pow,r'.back (m x),w.times x n h]
  bracket x y := by
    change d'.val (r'.val (bracket r' t' _ _)) = _
    rw [prod r' low,r'.back (m x),r'.back (m y),w.bracket]
  comm x y := by
    change d'.val (r'.val _) = _
    rw [comm,r'.back (m x),r'.back (m y),w.comm]
  separate := by
    intro x
    obtain ⟨B,b,i,h,k⟩ := w.separate x
    refine ⟨_,Cosets.Arrow.pull r'.toArrow b,fun _ a => i _ a,?_,?_⟩
    · intro y a
      rw [r'.back (m y)]
      exact h y a
    intro n
    rw [r'.toArrow.pow,r'.back (m x)]
    exact k n
end Cut
end Profiles
end Interval
end IU1636.Relative
