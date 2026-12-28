import ProfilesHosts1636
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

open IU1634.Syntax

def Combined (M : Sets.{0}) :=
  Discrete.Combined M ∧ PositiveGroup M ∧ PositiveRing M

def sentence : Code (fun M _ => Combined M) :=
  Discrete.sentence.both (groupCode.both ringCode)

theorem realized (w : NamedStages) :
    ∃ M : ZFCModel.{0}, IU16410.CountableModel M ∧ Combined M.toSets := by
  obtain ⟨M,n,T,D,t,a,y,g,l⟩ := w.quotient
  have prior : Discrete.Combined M.toSets :=
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨T,t⟩,tables a,ladders l,y⟩,BorelHosts.binary_face y⟩,Language.negative g t⟩,
      Expansion.negative g t⟩,Nil.positive a⟩,Alternation.GroupCase.negative g t,
      Alternation.LieCase.negative g t⟩,Labelled.positiveAssoc a t.1,Labelled.positiveLie a t.1⟩,
      Discrete.additive M,Discrete.cycles M⟩
  exact ⟨M,n,prior,groups t a,rings t a⟩

theorem con_varieties (h : Syntax.Con Syntax.ordinary) :
    Syntax.Con (Syntax.withSentence sentence.test) := by
  obtain ⟨M,_,a⟩ := realized (named_stages h)
  exact (Syntax.con_sentence sentence).mpr ⟨M,a⟩
end Profiles
end Interval
end IU1636.Relative
