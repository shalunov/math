import IU11121RowsTraceWitness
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
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {θ : Formula}

theorem LocatedRun.in_alphabet [Countable V.obj] (fr : MoveFormula .random φ)
    (fs : MoveFormula .star ψ) (cc : AboveFormula θ)
    (alph : StemAlphabet V A) (tr : V.isTrans K) (letters : TraceAlphabet V K A L)
    (loc : LocatedRun D₀ book φ ψ θ A U R p K T b) : V.mem T L := by
  obtain ⟨Y,box,h⟩ := letters
  obtain ⟨f,X,I,wh,_,_,r⟩ := loc
  have sc := (written_iff fr fs cc book).mp wh
  obtain ⟨T',sub,sm,r'⟩ := sc.1.trace_code θ R U alph.1 tr box
  obtain rfl := V.laws.ext T T' (fun z => (r z).trans (r' z).symm)
  exact (h _).mpr ⟨sub,sm⟩

theorem plain_schedule [Countable V.obj] (inf : V.InfiniteCard J)
    (alph : StemAlphabet V A) (req : Requirements D₀ U)
    (hp : D₀.order.valid p) :
    ∃ f X I, LayerSchedule D₀ book p X A U f ∧ ScheduleSupport V f I ∧
      V.sub I J ∧ V.AtMost I V.omega := by
  obtain ⟨D,d⟩ := V.cut D₀.presentation.carrier (push D₀.presentation.edges (V.env p))
    (fun z => V.atPair (z 1) (z 0) (z 2)) (by sets16410)
  have den : DenseBelow D₀.order p D := by
    refine ⟨fun _ m => (D₀.presentation.edge _ _).mp ((d _).mp m).2,?_⟩
    intro q qp
    exact ⟨q,(d _).mpr ⟨(D₀.presentation.valid _).mpr qp.1,
      (D₀.presentation.edge _ _).mpr qp⟩,Forcing.self qp.1⟩
  obtain ⟨X,mx,rep⟩ := IU11122.repeat_value V.omega
    ((Forcing.singleton_iff V.laws D D).mpr rfl)
  obtain ⟨f,s⟩ := layer_sequence D₀ book alph req (fun _ m => internal_limit inf m) hp mx
    (fun n m => by rw [rep n m];exact den)
  obtain ⟨I,sub,sm,h⟩ := s.1.support
  exact ⟨f,X,I,s,h,sub,sm⟩

theorem LayerSchedule.locate [Countable V.obj] (sc : LayerSchedule D₀ book p X A U f)
    (fr : MoveFormula .random φ) (fs : MoveFormula .star ψ) (cc : AboveFormula θ)
    (alph : StemAlphabet V A) (tr : V.isTrans K) (letters : TraceAlphabet V K A L)
    (sup : ScheduleSupport V f I) (sub : V.sub I b) (R : V.obj) :
    ∃ T, V.mem T L ∧ LocatedRun D₀ book φ ψ θ A U R p K T b := by
  obtain ⟨Y,box,h⟩ := letters
  obtain ⟨T,s,m,t⟩ := sc.1.trace_code θ R U alph.1 tr box
  exact ⟨T,(h _).mpr ⟨s,m⟩,f,X,I,(written_iff fr fs cc book).mpr sc,sup,sub,t⟩

end
end IU11121.Spectra.FreshRows
