import IU11121RowsLayerEntry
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

def LayerRule (V : ZFCModel.{0}) (φ ψ θ : Formula) : GroundStep V :=
  fun z n f y => ScheduleRule V φ ψ z n f y ∧
    ∃ p F h a S B D L Y, y = stageRecord V p F h a S B ∧ V.atPair (z 8) n D ∧
      Patterns V (z 11) F D L Y ∧ ReadCodeFor V θ (z 7) (z 1) (z 2) (z 5) p L Y ∧
      ∀ l p' F' h' a' S' B', V.atPair f l (stageRecord V p' F' h' a' S' B') →
        n = V.succ l → ∀ i, V.mem i F → ∃ H, AsksFor V (z 12) p' n i H ∧
          LayerQuery V θ (z 7) (z 1) (z 2) (z 11) F H p i

theorem layerStepD (V : ZFCModel.{0}) (φ ψ θ : Formula) :
    StepCode V (LayerRule V φ ψ θ) := by
  intro ι i f y
  unfold LayerRule
  refine D.both (scheduleStepD V φ ψ ι i f y) ?_
  unfold AsksFor
  repeat' first | apply layerD | apply patternsD | apply readForD | apply recordD |
    apply recordPairD | apply D.succEq | apply D.orderedEq | apply D.atPair | apply D.atom |
    apply D.imp | apply D.every | apply D.some | apply D.both

def layerEnv (d : MeasuredIteration V Z J) (book : ScaleBook d) (p X A R : V.obj) :=
  push Z (push book.conditions (push book.edges (push book.carriers (push book.scales
    (push d.presentation.edges (push p (push J (push X (push V.omega
      (push V.empty (push A (V.env R))))))))))))

variable {θ : Formula}

theorem layer_iff [Countable V.obj] (fr : MoveFormula .random φ)
    (fs : MoveFormula .star ψ) (cc : AboveFormula θ) (book : ScaleBook D₀) :
    LayerRule V φ ψ θ (layerEnv D₀ book r X A R) n f y ↔
      Scheduled D₀ book r X n f y ∧ Supplement D₀ book A R X n f y := by
  unfold LayerRule
  have iff : ScheduleRule V φ ψ (layerEnv D₀ book r X A R) n f y ↔
      Scheduled D₀ book r X n f y := schedule_iff fr fs book
  rw [iff]
  refine and_congr_right fun scheduled => ?_
  unfold Supplement
  refine exists_congr fun p => exists_congr fun F => exists_congr fun h =>
    exists_congr fun a => exists_congr fun S => exists_congr fun B =>
    exists_congr fun D => exists_congr fun L => exists_congr fun Y =>
      and_congr_right fun eqrec => and_congr_right fun _ => and_congr_right fun _ => ?_
  obtain ⟨p',F',h',a',S',B',_,eqrec',_,_,sf,sj,_⟩ := scheduled
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := record_inj (eqrec.symm.trans eqrec')
  refine and_congr (pattern_read_iff book cc) (forall_congr' fun l =>
    forall_congr' fun p' => forall_congr' fun F' => forall_congr' fun h' =>
    forall_congr' fun a' => forall_congr' fun S' => forall_congr' fun B' =>
    imp_congr_right fun _ => imp_congr_right fun _ => forall_congr' fun i =>
      imp_congr_right fun mi => exists_congr fun H =>
        and_congr Iff.rfl (layer_query book cc (sj _ (sf _ mi))))

end
end IU11121.Spectra.FreshRows
