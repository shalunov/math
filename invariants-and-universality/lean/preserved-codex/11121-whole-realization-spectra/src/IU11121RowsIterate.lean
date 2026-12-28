import IU11121RowsDecodeHistory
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

theorem segment_starts (start : ∀ i, V.mem i J → (st i).forcing.valid V.empty) (B : V.obj) :
    (smallSegment V st J B).valid V.empty := by
  have nil (t) : V.sub V.empty t := fun z h => (V.laws.empty_spec z h).elim
  have mp : V.Map V.empty V.empty B := ⟨fun z h => (V.laws.empty_spec z h).elim,
    fun z h => (V.laws.empty_spec z h).elim⟩
  refine ⟨⟨⟨_,_,nil _,sub_bound (M := V) (nil _),mp⟩,?_⟩,fun _ _ h =>
    (V.laws.empty_spec _ h).elim⟩
  intro i hi
  refine ⟨V.empty,fun t => ⟨fun m => (V.laws.empty_spec t m).elim,And.left⟩,
    start _ hi,?_⟩
  rintro ⟨x,hx⟩
  exact (V.laws.empty_spec _ hx).elim

theorem segment_equations [Countable V.obj] (cols : RecordColumns V J f C E A X)
    (tab : StageTable V st J C E A X) (P : Presentation (V:=V) (smallSegment V st J B)) :
    ExactSegment V J f B P.carrier P.edges V.omega := by
  refine ⟨C,E,A,X,cols,fun p => (P.valid p).trans (segment_valid_iff tab).symm,?_⟩
  intro p q
  rw [P.edge,P.valid,P.valid]
  exact and_congr_right fun hp => and_congr_right fun hq =>
    (segment_refinement_iff tab hp hq).symm

theorem new_room (V : ZFCModel.{0}) (f : V.obj) : ∃ H B, NameRoom V f H B := by
  obtain ⟨H,tr,m⟩ := ground_transitive_cover V f
  obtain ⟨T,prod⟩ := V.cartesian H H
  exact ⟨H,V.power T,tr,m,T,prod,V.laws.power_spec _⟩

theorem extend_record [Countable V.obj] (fr : IterandFormula .random φ)
    (fs : IterandFormula .star ψ) (hist : MeasureHistory V φ ψ Z J f) :
    ∃ y, MeasureRule V φ ψ (measureEnv V Z) J f y := by
  obtain ⟨_,mf⟩ := hist.1
  obtain ⟨st,read,ok⟩ := decode_history fr fs hist
  obtain ⟨C,E,A,R,cols⟩ := record_columns mf hist.records
  obtain ⟨tab⟩ := columns_table hist.records read cols
  obtain ⟨H,B,room⟩ := new_room V f
  obtain ⟨P⟩ := present_segment tab B
  have start := (P.valid _).mpr (segment_starts (fun i mi => (ok i mi).1) B)
  have names : ∃ a b, NamedBy V φ ψ Z J P.carrier P.edges a b := by
    by_cases m : V.mem J Z
    · obtain ⟨a,b,h⟩ := name_order P fr
      exact ⟨a,b,fun _ => h,fun no => (no m).elim⟩
    obtain ⟨a,b,h⟩ := name_order P fs
    exact ⟨a,b,fun n => (m n).elim,fun _ => h⟩
  obtain ⟨a,b,named⟩ := names
  exact ⟨_,H,B,_,_,a,b,rfl,room,valid_order P,start,segment_equations cols tab P,named⟩

theorem iterate_records [Countable V.obj] (fr : IterandFormula .random φ)
    (fs : IterandFormula .star ψ) (Z : V.obj) (ord : V.Ordinal J) :
    ∃ f, MeasureHistory V φ ψ Z J f :=
  dependent_history (measureRuleD V φ ψ) ord fun _ _ _ hist => extend_record fr fs hist

theorem prior_rows (read : ReadsHistory V J f st) (mi : V.mem i J) (ord : V.Ordinal J)
    (pre : Forcing.Prefix V.toSets f i h) : ReadsHistory V i h st := by
  intro j mj
  obtain ⟨P,hP⟩ := read j (ord.1 _ mi _ mj)
  exact ⟨P,fun _ _ _ _ _ _ at' => hP _ _ _ _ _ _ ((prefix_at pre).mp at').1⟩

theorem exact_orders [Countable V.obj] (hist : MeasureHistory V φ ψ Z J f)
    (read : ReadsHistory V J f st) (ord : V.Ordinal J) (mi : V.mem i J)
    (at' : V.atPair f i (stageRecord V H B c e a b)) :
    (∀ p, (st i).forcing.valid p ↔ (smallSegment V st i B).valid p) ∧
    (∀ p q, Forcing.Refines (st i).forcing p q ↔ Forcing.Refines (smallSegment V st i B) p q) := by
  obtain ⟨r,pre⟩ := prefix_exists V f i
  obtain ⟨_,_,_,⟨C,E,A,X,cols,val,edges⟩,_⟩ := hist.read mi pre at'
  obtain ⟨P,hP⟩ := read i mi
  obtain ⟨hc,he,_,_⟩ := hP _ _ _ _ _ _ at'
  subst c e
  have h : MeasureHistory V φ ψ Z i r := History.shorten hist ord mi pre
  obtain ⟨tab⟩ := columns_table h.records (prior_rows read mi ord pre) cols
  have v (p) := (val p).trans (segment_valid_iff (B₀:=B) tab)
  refine ⟨fun p => (P.valid p).symm.trans (v p),?_⟩
  intro p q
  rw [← P.edge,edges,v,v]
  exact and_congr_right fun hp => and_congr_right fun hq => segment_refinement_iff tab hp hq

end
end IU11121.Spectra.FreshRows
