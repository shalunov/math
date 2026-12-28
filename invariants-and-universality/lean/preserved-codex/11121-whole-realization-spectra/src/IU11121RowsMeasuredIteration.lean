import IU11121RowsPortableNames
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

/-- A set presentation with the original prefix and extension tests at every
stage. Earlier names are bounded by internal sets large enough to contain a
simultaneous representative on all generics where the requested name is valid. -/
structure MeasuredIteration (V : ZFCModel.{0}) (Z J : V.obj) where
  ord : V.Ordinal J
  randomFormula : Formula
  starFormula : Formula
  random : IterandFormula .random randomFormula
  star : IterandFormula .star starFormula
  history : V.obj
  run : MeasureHistory V randomFormula starFormula Z J history
  stages : V.obj → Forcing.Stage V.toSets
  read : ReadsHistory V J history stages
  starts : ∀ i, V.mem i J → (stages i).forcing.valid V.empty
  meanings : ∀ i, V.mem i J → StageMeaning V.toSets (stages i) (Forcing.kind V.toSets Z i)
  hull : V.obj
  names : V.obj
  room : NameRoom V history hull names
  presentation : Presentation (V:=V) (smallSegment V stages J names)

theorem measured_iteration [Countable V.obj] (Z : V.obj) (ord : V.Ordinal J) :
    Nonempty (MeasuredIteration V Z J) := by
  obtain ⟨φ,fr⟩ := uniform_iterand .random
  obtain ⟨ψ,fs⟩ := uniform_iterand .star
  obtain ⟨f,hist⟩ := iterate_records (V:=V) fr fs Z ord
  obtain ⟨st,read,ok⟩ := decode_history fr fs hist
  obtain ⟨_,mf⟩ := hist.1
  obtain ⟨C,E,A,R,cols⟩ := record_columns mf hist.records
  obtain ⟨tab⟩ := columns_table hist.records read cols
  obtain ⟨H,B,room⟩ := new_room V f
  obtain ⟨P⟩ := present_segment tab B
  exact ⟨ord,φ,ψ,fr,fs,f,hist,st,read,fun i mi => (ok i mi).1,fun i mi => (ok i mi).2,H,B,room,P⟩

abbrev MeasuredIteration.order (d : MeasuredIteration V Z J) :=
  smallSegment V d.stages J d.names

theorem MeasuredIteration.coherent [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (row : V.atPair d.history i (stageRecord V H B c e a b)) :
    (∀ p, (d.stages i).forcing.valid p ↔ (smallSegment V d.stages i B).valid p) ∧
    ∀ p q, Forcing.Refines (d.stages i).forcing p q ↔
      Forcing.Refines (smallSegment V d.stages i B) p q :=
  exact_orders d.run d.read d.ord mi row

theorem MeasuredIteration.representative (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (x : V.obj) :
    ∃ n, V.mem n d.names ∧
      (∀ j, V.mem j J → V.mem i j → ∀ H B c e a b,
        V.atPair d.history j (stageRecord V H B c e a b) → V.mem n B) ∧
      ∀ G (g : Generic (d.stages i).forcing G),
        g.mem (g.name x) (g.name (d.stages i).carrier) → g.name n = g.name x := by
  obtain ⟨H,B,c,e,a,b,row⟩ := d.run.records i mi
  obtain ⟨P,read⟩ := d.read i mi
  obtain ⟨hc,_,ha,_⟩ := read _ _ _ _ _ _ row
  subst c a
  obtain ⟨n,k,v⟩ := compact_name P (d.stages i).carrier x
  exact ⟨n,k.fits d.room row,fun _ mj ij _ _ _ _ _ _ l => k.later d.run row mj ij l,v⟩

theorem omegaTwo_extension (V : ZFCModel.{0}) [Countable V.obj] (Z : V.obj) :
    ∃ d : MeasuredIteration V Z V.omegaTwo, ∃ G, V.empty ∈ G ∧
      ∃ g : Generic d.order G, Countable (extension d.presentation g).obj ∧
        StandardApp (extension d.presentation g) ∧
        (∀ x, ∃ t, (extension d.presentation g).Val (filterObj d.presentation g)
          (check d.presentation g t) x) ∧
        ∀ s φ, Formula.holds (extension d.presentation g).mem (g.name ∘ s) φ ↔
          Forcing.Seen G (Forcing.Forces d.order s φ) := by
  obtain ⟨d⟩ := measured_iteration Z V.laws.omegaTwo_spec.1.1
  obtain ⟨G,m,g,c,_,v,t⟩ := presented_extension d.presentation (segment_starts d.starts d.names)
  exact ⟨d,G,m,g,c,normalized d.presentation g,v,t⟩

end
end IU11121.Spectra.FreshRows
