import IU11121RowsCountableTrace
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

def WrittenRun (V : ZFCModel.{0}) (φ ψ θ : Formula)
    (Z C E B S e r J X w o A U f : V.obj) :=
  History V (LayerRule V φ ψ θ) (push Z (push C (push E (push B (push S (push e (push r (push J (push X (push w (push o (push A (V.env U))))))))))))) w f

theorem writtenD (V : ZFCModel.{0}) (φ ψ θ : Formula)
    (Z C E B S e r J X w o A U f : Nat) :
    V.D (fun z => WrittenRun V φ ψ θ (z Z) (z C) (z E) (z B) (z S) (z e) (z r)
      (z J) (z X) (z w) (z o) (z A) (z U) (z f)) := by
  refine (historyD (layerStepD V φ ψ θ) (push Z (push C (push E (push B (push S (push e (push r (push J (push X (push w (push o (push A (fun _ => U))))))))))))) w f).congr ?_
  intro z
  have eq : (fun n => z ((push Z (push C (push E (push B (push S (push e (push r (push J (push X (push w (push o (push A (fun _ => U))))))))))))) n)) =
      (push (z Z) (push (z C) (push (z E) (push (z B) (push (z S) (push (z e) (push (z r) (push (z J) (push (z X) (push (z w) (push (z o) (push (z A) (V.env (z U)))))))))))))) := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ n =>
            cases n with
            | zero => rfl
            | succ n =>
              cases n with
              | zero => rfl
              | succ n =>
                cases n with
                | zero => rfl
                | succ n =>
                  cases n with
                  | zero => rfl
                  | succ n =>
                    cases n with
                    | zero => rfl
                    | succ n =>
                      cases n with
                      | zero => rfl
                      | succ n =>
                        cases n with
                        | zero => rfl
                        | succ n =>
                          cases n with
                          | zero => rfl
                          | succ n => rfl
  rw [eq]
  rfl

theorem written_iff [Countable V.obj] (fr : MoveFormula .random φ)
    (fs : MoveFormula .star ψ) (cc : AboveFormula θ) (book : ScaleBook D₀) :
    WrittenRun V φ ψ θ Z book.conditions book.edges book.carriers book.scales
      D₀.presentation.edges r J X V.omega V.empty A U f ↔ LayerSchedule D₀ book r X A U f := by
  change History V (LayerRule V φ ψ θ) (layerEnv D₀ book r X A U) V.omega f ↔ _
  constructor
  · intro h
    exact ⟨⟨h.1,fun _ m _ p => ((layer_iff fr fs cc book).mp (h.step m p)).1⟩,
      fun _ m _ p => ((layer_iff fr fs cc book).mp (h.step m p)).2⟩
  intro sc
  refine ⟨sc.1.1,?_⟩
  intro n mn
  obtain ⟨v,pv⟩ := prefix_exists V f n
  exact ⟨v,_,pv,(sc.1.1.choose_spec.2 _ mn).2,(layer_iff fr fs cc book).mpr
    ⟨sc.1.2 n mn v pv,sc.2 n mn v pv⟩⟩

end
end IU11121.Spectra.FreshRows
