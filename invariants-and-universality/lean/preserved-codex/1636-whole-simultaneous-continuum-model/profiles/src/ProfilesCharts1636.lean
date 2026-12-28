import ProfilesPairsGraph1636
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

variable {B' P' : Point G → Prop}

theorem independent (w : Draw s' c' t' d') (a : Stage s'.K P' B') :
    Separate s'.K (Points w B') := by
  rintro x _ ⟨b,rfl⟩ n h
  apply a.independent x b n
  refine Cyclic.mono ?_ _ h
  rintro y (u|⟨_,⟨c,rfl⟩,e⟩)
  · exact .inl u
  exact .inr ⟨c,fun l => e ⟨l,congrArg w.val l⟩⟩

theorem other (w : Draw s' c' t' d') :
    Separate t'.K (Rev (Points w B')) := by
  rintro _ x ⟨_,rfl⟩ n h
  obtain ⟨R,p,i,g,u⟩ := w.separate x
  apply (w.member x n).mpr
  apply u n
  refine Cyclic.hull_le p ?_ _ h
  rintro _ (a|⟨y,⟨_,rfl⟩,e⟩)
  · exact i _ a
  exact g y (fun l => e ⟨congrArg w.val l,l⟩)

theorem chart (w : Draw s' c' t' d') (a : Stage s'.K P' B')
    (b : Faithful c') (e : Faithful d') :
    Match s' t' (Graph s' t' c' d') (Points w B') := by
  refine ⟨base,plane,single e,back b,fun _ _ h => ⟨h.1,h.2.1⟩,
    fun u v => (a.defined u).both (IU16410.DP.eqG (w.df u) v),?_,?_,
    independent w a,other w,?_,?_⟩
  · rintro x _ z _ ⟨_,rfl⟩ ⟨_,rfl⟩
    exact ⟨s'.central.small _ _,t'.central.small _ _,(w.comm x z).symm⟩
  · rintro x _ z _ ⟨_,rfl⟩ ⟨_,rfl⟩
    exact ⟨s'.range _ _,t'.range _ _,(w.bracket x z).symm⟩
  · rintro x _ ⟨_,rfl⟩
    exact w.powers x
  rintro _ x ⟨_,rfl⟩ n h
  exact w.powers x n ((w.member x n).mp h)

theorem Draw.charts (w : Draw s' c' t' d') (b : Faithful c') (e : Faithful d') : Charts s' t' :=
  fun _ _ a => ⟨_,_,chart w a b e,w.covers,fun _ h => ⟨_,h,rfl⟩⟩
end Profiles
end Interval
end IU1636.Relative
