import IU11121RowsScheduleSupport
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

theorem Schedule.trace_code (sc : Schedule D₀ book r X V.omega f)
    (φ : Formula) (R U : V.obj) (alph : V.AtMost A V.omega)
    (tr : V.isTrans K) (box : SignalBox V K A Y) :
    ∃ T, V.sub T Y ∧ V.AtMost T V.omega ∧ TraceCode V φ J book.conditions book.edges A R U f K T := by
  obtain ⟨I,_,si,sup⟩ := sc.support
  obtain ⟨L,sm,cy⟩ := countable_signal_box si alph
  obtain ⟨T,rd⟩ := V.cut Y (push J (push book.conditions (push book.edges
    (push A (push R (push U (push f (V.env K))))))))
    (fun z => ∃ i l y t, z 0 = V.ordered i t ∧ t = V.ordered l y ∧ V.mem i (z 8) ∧
      Signal V φ (z 1) (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) i l y)
    (by repeat' first | apply signalD | apply D.orderedEq | apply D.atom | apply D.some | apply D.both)
  have h : TraceCode V φ J book.conditions book.edges A R U f K T := by
    intro z
    refine ⟨fun m => ((rd _).mp m).2,?_⟩
    rintro ⟨i,l,y,t,rfl,rfl,mi,m⟩
    exact (rd _).mpr ⟨m.contained sc sup box mi (fun _ _ h => tr _ mi _ h),
      _,_,_,_,rfl,rfl,mi,m⟩
  refine ⟨T,fun _ m => ((rd _).mp m).1,ZFCModel.trans (sub_bound ?_) sm,h⟩
  intro z mz
  obtain ⟨i,l,y,t,rfl,rfl,_,m⟩ := (h _).mp mz
  exact m.contained sc sup cy (m.inside sc sup).2.1 (fun _ m _ => m)

def TraceAlphabet (V : ZFCModel.{0}) (K A L : V.obj) :=
  ∃ Y, SignalBox V K A Y ∧ ∀ t, V.mem t L ↔ V.sub t Y ∧ V.AtMost t V.omega

theorem trace_alphabet (gch : V.GCH) (mk : V.mem K V.omegaTwo) (sa : V.AtMost A V.omega) :
    ∃ L, V.AtMost L V.omegaOne ∧ TraceAlphabet V K A L := by
  have cw := next_inf (V:=V) ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec
  obtain ⟨Y,my,h⟩ := small_signal_box gch (below_next V.laws.omegaTwo_spec cw mk) sa
  obtain ⟨L,rd⟩ := V.cut (V.power Y) (V.env V.omega)
    (fun z => V.AtMost (z 0) (z 1)) (by sets16410)
  have m (t) : V.mem t L ↔ V.sub t Y ∧ V.AtMost t V.omega :=
    (rd _).trans (and_congr (V.laws.power_spec _ _) Iff.rfl)
  exact ⟨L,countable_family cw (countable_power_one gch) my (fun _ a => (m _).mp a),Y,h,m⟩

end
end IU11121.Spectra.FreshRows
