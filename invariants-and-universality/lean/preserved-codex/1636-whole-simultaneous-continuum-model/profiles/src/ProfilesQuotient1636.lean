import ProfilesKernel1636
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

namespace Compress
variable (q' : Cosets.Quot (Kernel t' d') Z')

def project (w : Draw s' c' t' d') : Draw s' c' (layer q') (character q') where
  val x := q'.val (w.val x)
  df a := q'.df (w.df a)
  member x n := by rw [←q'.toArrow.pow,member,w.member]
  times x n h := by
    change value q' _ = _
    rw [←q'.toArrow.pow,value_at q' ((w.member x n).mpr h),w.times x n h]
  bracket x y := by
    change value q' (Image.br t' q' _ _) = _
    rw [(factors q').eq,value_at q' (t'.range _ _),w.bracket]
  comm x y := by
    change value q' _ = _
    rw [←q'.comm,value_at q' (t'.central.small _ _),w.comm]
  separate := by
    intro x
    obtain ⟨B,b,i,h,k⟩ := w.separate x
    refine ⟨q'.toArrow.image B,q'.toArrow.subgroup b,?_,fun y a => ⟨_,h _ a,rfl⟩,?_⟩
    · rintro _ ⟨y,a,rfl⟩
      exact ⟨_,i _ a,rfl⟩
    intro n
    rw [←q'.toArrow.pow,on_central q' b i]
    exact k n

theorem push {gen : V.obj → Point H} (s : Samples m' L E t' d' gen) :
    Samples m' L E (layer q') (character q') (fun i => q'.val (gen i)) := by
  refine ⟨SortKind.image_legal (factors q') s.legal,SortKind.descend (factors q') s.model,
    fun a => (q'.df (s.generators a)).val,?_⟩
  intro G l c h e b
  obtain ⟨w,u⟩ := s.covers G l c h e b
  refine ⟨project q' w,fun x => ?_⟩
  obtain ⟨i,j,k⟩ := u x
  exact ⟨i,j,congrArg q'.val k⟩
end Compress

theorem compressed (v : ScaleAt V T) (a : Adec V) (l : Records.GoodAlphabet V m' L)
    (ad : Abelian D') (dv : Divisible D') (b : V.AtMost D'.carrier V.omegaTwo) (E : V.obj) :
    ∃ (H : GroupCode V) (t : Cosets.Layer H) (d : Character t.K D') (gen : V.obj → Point H),
      Faithful d ∧ Samples m' L E t d gen := by
  obtain ⟨H,t,d,g,h⟩ := samples v a l ad dv b E
  obtain ⟨J,_,⟨q⟩⟩ := (normal t d).quotient
  exact ⟨J,_,_,_,Compress.faithful q,Compress.push q h⟩
end Profiles
end Interval
end IU1636.Relative
