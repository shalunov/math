import IU11121RowsOrderRule
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}

open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {P : Presentation O} {G₀ : Set V.obj}

variable {κ : Measured.Kind} {φ : Formula}
open IU11121.InternalTree
variable {c₀ e₀ a₀ b₀ c₁ e₁ a₁ b₁ h₀ h₁ B₀ B₁ : V.obj}
variable {ψ : Formula}

variable {st : V.obj → Forcing.Stage V.toSets}

def ReadsHistory (V : ZFCModel.{0}) (J f : V.obj) (st : V.obj → Forcing.Stage V.toSets) :=
  ∀ i, V.mem i J → ∃ P : Presentation (V:=V) (st i).forcing,
    ∀ H B c e a b, V.atPair f i (stageRecord V H B c e a b) →
      P.carrier = c ∧ P.edges = e ∧ (st i).carrier = a ∧ (st i).relation = b

theorem stage_from_data [Countable V.obj] (fr : IterandFormula .random φ)
    (fs : IterandFormula .star ψ) (law : ValidOrder V c e) (names : NamedBy V φ ψ Z i c e a b) :
    ∃ s : Forcing.Stage V.toSets, StageMeaning V.toSets s (Forcing.kind V.toSets Z i) ∧
      ∃ P : Presentation (V:=V) s.forcing,
        P.carrier = c ∧ P.edges = e ∧ s.carrier = a ∧ s.relation = b := by
  have ex : ∃ s : Forcing.Stage V.toSets, s.forcing = decodedOrder law ∧
      s.carrier = a ∧ s.relation = b ∧ StageMeaning V.toSets s (Forcing.kind V.toSets Z i) := by
    unfold Forcing.kind
    split
    · next m => exact named_stage (decodedPresentation law) fr (names.1 m)
    · next m => exact named_stage (decodedPresentation law) fs (names.2 m)
  obtain ⟨s,h,ha,hb,sem⟩ := ex
  refine ⟨s,sem,?_⟩
  rw [h]
  exact ⟨decodedPresentation law,rfl,rfl,ha,hb⟩

theorem decode_history [Countable V.obj] (fr : IterandFormula .random φ)
    (fs : IterandFormula .star ψ) (hist : MeasureHistory V φ ψ Z J f) :
    ∃ st : V.obj → Forcing.Stage V.toSets,
      ReadsHistory V J f st ∧ ∀ i, V.mem i J →
        (st i).forcing.valid V.empty ∧ StageMeaning V.toSets (st i) (Forcing.kind V.toSets Z i) := by
  obtain ⟨_,mf⟩ := hist.1
  have get (i) (mi : V.mem i J) :
      ∃ s : Forcing.Stage V.toSets, (s.forcing.valid V.empty ∧
        StageMeaning V.toSets s (Forcing.kind V.toSets Z i)) ∧
        ∃ P : Presentation (V:=V) s.forcing, ∀ H B c e a b, V.atPair f i (stageRecord V H B c e a b) →
          P.carrier = c ∧ P.edges = e ∧ s.carrier = a ∧ s.relation = b := by
    obtain ⟨H,B,c,e,a,b,at'⟩ := hist.records i mi
    obtain ⟨r,pr⟩ := prefix_exists V f i
    obtain ⟨_,law,empty,_,names⟩ := hist.read mi pr at'
    obtain ⟨s,sem,P,ec,ee,ea,eb⟩ := stage_from_data fr fs law names
    refine ⟨s,⟨(P.valid _).mp (ec.symm ▸ empty),sem⟩,P,?_⟩
    intro H' B' c' e' a' b' m
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj ((map_at mf at').symm.trans (map_at mf m))
    exact ⟨ec,ee,ea,eb⟩
  obtain ⟨blank,_,_⟩ := next_measured_stage (trivialCode V) .random
  let : Nonempty (Forcing.Stage V.toSets) := ⟨blank⟩
  choose! st hs using get
  exact ⟨st,fun i m => (hs i m).2,fun i m => (hs i m).1⟩

theorem columns_table (ok : HasRecords V J f) (read : ReadsHistory V J f st)
    (cols : RecordColumns V J f C E A B) : Nonempty (StageTable V st J C E A B) := by
  choose P hP using read
  have col (i) (mi : V.mem i J) :
      (∀ t, V.atPair C i t ↔ t = (P i mi).carrier) ∧ (∀ t, V.atPair E i t ↔ t = (P i mi).edges) ∧
      (∀ t, V.atPair A i t ↔ t = (st i).carrier) ∧ (∀ t, V.atPair B i t ↔ t = (st i).relation) := by
    obtain ⟨H,K,c,e,a,b,m⟩ := ok i mi
    obtain ⟨ec,ee,ea,eb⟩ := hP i mi H K c e a b m
    rw [ec,ee,ea,eb]
    exact cols i mi H K c e a b m
  exact ⟨P,fun i mi => (col i mi).1,fun i mi => (col i mi).2.1,
    fun i mi => (col i mi).2.2.1,fun i mi => (col i mi).2.2.2⟩

end
end IU11121.Spectra.FreshRows
