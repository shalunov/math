import IU11121RowsClosureReflection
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

def SmallAntichains (P : Presentation O) :=
  ∀ H, V.sub H P.carrier → ApartConditions V P.edges H → V.AtMost H V.omegaOne

theorem measured_chain_condition [Countable V.obj] (gch : V.GCH)
    (it : MeasuredIteration V Z V.omegaTwo) : SmallAntichains it.presentation := by
  intro H sub apart
  obtain ⟨book⟩ := calibration_table it
  obtain ⟨A,alph⟩ := stem_alphabet V
  obtain ⟨C,R,clock⟩ := cell_clock V
  obtain ⟨U,req⟩ := cell_requirements book clock
  obtain ⟨φ,fr⟩ := UniversalCode.moveC .random 0 1 2 3 4 5
  obtain ⟨ψ,fs⟩ := UniversalCode.moveC .star 0 1 2 3 4 5
  obtain ⟨θ,cc⟩ := UniversalCode.aboveC 0 1
  obtain ⟨f,mf,cap⟩ := trace_closure it book (φ:=φ) (ψ:=ψ) (θ:=θ) fr fs cc gch alph U R H
  obtain ⟨d,md,wide⟩ := wide_closure mf
  have od := ord_mem V.laws.omegaTwo_spec.1.1 md
  obtain ⟨L,sm,letters⟩ := trace_alphabet gch md alph.1
  obtain ⟨r,rd⟩ := V.relate H L (push d (push Z (push book.conditions (push book.edges (push book.carriers
    (push book.scales (push it.presentation.edges (push V.omegaTwo (push V.omega
    (push V.empty (push A (push U (V.env R)))))))))))))
    (fun z => TraceWitness V φ ψ θ (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) (z 10) (z 11) (z 12) (z 13) (z 14) (z 0) (z 2) (z 1) (z 2))
    (by apply witnessD)
  change V.Rel H L r (fun p T => LocatedRun it book φ ψ θ A U R p d T d) at rd
  refine ZFCModel.trans (disjoint_codes rd ?_ ?_) sm
  · intro p mp
    have hp := (it.presentation.valid p).mp (sub _ mp)
    obtain ⟨q,g,X,I,mq,sc,sup,si,t,tp,tq⟩ :=
      reflect_run it book fr fs cc gch alph clock req cap md wide hp mp
    obtain rfl := apart p q t mp mq ((it.presentation.edge _ _).mpr tp)
      ((it.presentation.edge _ _).mpr tq)
    exact sc.locate fr fs cc alph od.1 letters sup si R
  intro p q T mp mq _ l w
  obtain ⟨s,sp,sq⟩ := l.combine fr fs cc clock req (w.enlarge (V.laws.omegaTwo_spec.1.1.1 _ md))
  exact apart p q s mp mq ((it.presentation.edge _ _).mpr sp) ((it.presentation.edge _ _).mpr sq)

end
end IU11121.Spectra.FreshRows
