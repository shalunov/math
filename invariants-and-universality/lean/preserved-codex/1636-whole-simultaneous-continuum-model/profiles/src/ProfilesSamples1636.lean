import ProfilesLabel1636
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
structure Samples (m : SortKind) (L E : V.obj) (t : Cosets.Layer H)
    (d : Character t.K D') (gen : V.obj → Point H) : Prop where
  legal : m.Legal t
  model : m.Models t L E
  generators : Internal gen
  covers : ∀ (G : GroupCode V) (s : Cosets.Layer G) (c : Character s.K D'), m.Legal s →
    m.Models s L E → V.AtMost G.carrier V.omegaTwo → ∃ l : Draw s c t d,
      ∀ x, ∃ i, V.mem i (Idx V) ∧ l.val x = gen i

theorem samples (v : ScaleAt V T) (a : Adec V) (l : Records.GoodAlphabet V m' L)
    (ad : Abelian D') (dv : Divisible D') (b : V.AtMost D'.carrier V.omegaTwo) (E : V.obj) :
    ∃ (H : GroupCode V) (t : Cosets.Layer H) (d : Character t.K D') (gen : V.obj → Point H),
      Samples m' L E t d gen := by
  obtain ⟨H,t,d,h,e,r⟩ := Records.universal_records l E ad dv
  obtain ⟨δ,k,y⟩ := decode v a b
  obtain ⟨u⟩ := Profiles.choose t d k
  obtain ⟨C⟩ := make_power H (Grid V)
  obtain ⟨op⟩ := Records.operator ad dv (Grid V)
  refine ⟨C.H,C.layer t,u.character C ad op,u.gen C,SortKind.power_legal C h,
    m'.power_models t C e,fun z => (u.genDF C z).val,?_⟩
  intro G s c g f w
  obtain ⟨q,p⟩ := r G s c g f w
  obtain ⟨j,a⟩ := y G s c w
  exact ⟨u.draw C a p ad op,fun x => ⟨_,a.mem x,rfl⟩⟩
end Profiles
end Interval
end IU1636.Relative
