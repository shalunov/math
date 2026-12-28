import ProfilesSamples1636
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

theorem inverse (d : Character t'.K D') (a : t'.K a') :
    d.val a'⁻¹ = (d.val a')⁻¹ := by
  apply mul_left_cancel (a:=d.val a')
  rw [←d.times _ _ a (t'.central.sub.inv a),mul_inv_cancel,mul_inv_cancel,unit d t'.central.sub]

def Kernel (t : Cosets.Layer H) (d : Character t.K D') (x : Point H) := t.K x ∧ d.val x = 1

theorem normal (t : Cosets.Layer H) (d : Character t.K D') : Normal (Kernel t d) := by
  refine ⟨⟨fun a => (t.central.sub.1 a).both (IU16410.DP.eqG (d.df a) (DG.const _ _)),
    ⟨t.central.sub.one,unit d t.central.sub⟩,?_,?_⟩,?_⟩
  · rintro x y ⟨a,b⟩ ⟨c,e⟩
    exact ⟨t.central.sub.times a c,by rw [d.times _ _ a c,b,e,mul_one]⟩
  · rintro x ⟨a,b⟩
    exact ⟨t.central.sub.inv a,by rw [inverse d a,b,inv_one]⟩
  intro x z b
  rw [←t.central.center _ b.1,mul_inv_cancel_right]
  exact b

namespace Compress
variable (q' : Cosets.Quot (Kernel t' d') Z')

theorem factors : Image.Factors t' q' := Image.factors_of_sub (fun _ a => a.1) q'
def layer := Image.layer (factors q')

theorem on_central {B' : Point H → Prop} (b : Cyclic.Group B') (i : Included t'.K B') (x) :
    q'.toArrow.image B' (q'.val x) ↔ B' x := by
  constructor
  · rintro ⟨y,h,e⟩
    have k := b.times (i _ (((q'.eq_iff x y).mp e.symm).1)) h
    rwa [inv_mul_cancel_right] at k
  exact fun a => ⟨x,a,rfl⟩

theorem member (x : Point H) : (layer q').K (q'.val x) ↔ t'.K x :=
  on_central q' t'.central.sub (fun _ a => a) x

theorem eq (a : t'.K a') (b : t'.K b') : q'.val a' = q'.val b' ↔ d'.val a' = d'.val b' := by
  rw [q'.eq_iff,Kernel,d'.times _ _ a (t'.central.sub.inv b),inverse d' b,mul_inv_eq_one]
  exact and_iff_right (t'.central.sub.times a (t'.central.sub.inv b))

def value (x : Point Z') := d'.val (q'.sectionAt x)

theorem value_at (a : t'.K a') : value q' (q'.val a') = d'.val a' := by
  have k := (member q' _).mp (show (layer q').K (q'.val (q'.sectionAt (q'.val a'))) by
    rw [q'.back,member];exact a)
  exact (eq q' k a).mp (q'.back _)

theorem representative {x : Point Z'} (a : (layer q').K x) : ∃ y, t'.K y ∧ q'.val y = x := a

def character : Character (layer q').K D' where
  val := value q'
  df := fun a => d'.df (q'.lift_df a)
  times := by
    intro x y a b
    obtain ⟨x,ax,rfl⟩ := representative q' a
    obtain ⟨y,byy,rfl⟩ := representative q' b
    rw [←q'.times,value_at q' (t'.central.sub.times ax byy),value_at q' ax,value_at q' byy,d'.times _ _ ax byy]

theorem faithful : Faithful (character q') := by
  intro x y a b e
  obtain ⟨x,ax,rfl⟩ := representative q' a
  obtain ⟨y,byy,rfl⟩ := representative q' b
  exact (eq q' ax byy).mpr ((value_at q' ax).symm.trans (e.trans (value_at q' byy)))
end Compress
end Profiles
end Interval
end IU1636.Relative
