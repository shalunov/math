import IU11121RowsFinalTape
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {R₀ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → Prop}

variable {R₁ : ∀ M : ZFCModel.{0}, M.obj → M.obj → M.obj → M.obj → M.obj → Prop}

variable {G' : Set V.obj} {U₃ X₃ Y₃ F₃ : W.obj}

variable [Countable V.obj] {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

def SimultaneousRuns (V : ZFCModel.{0}) (G C K A I p z : V.obj) :=
  ∀ i, V.mem i I → HasRun V G C K A p i z

theorem simultaneous_trials (book : ScaleBook D₀) (mk : V.mem k J)
    (sys : TrialSystem V K L I h A)
    (later : ∀ i, V.mem i I → V.mem k i ∨ k = i)
    (hp : D₀.order.valid p) (dom : ∀ i, V.mem i I → Dom V.toSets p i)
    (τ : V.obj) :
    ∃ q, Forcing.Refines D₀.order q p ∧
      (∀ i, ¬ V.mem i I → ∀ x, V.atPair q i x ↔ V.atPair p i x) ∧
      (∀ u, Forcing.Prefix V.toSets p k u → Forcing.Prefix V.toSets q k u) ∧
      ∀ G (gen : Generic D₀.order G), q ∈ G → StageSeed book gen mk L I h τ →
        ∀ {W : ZFCModel.{0}} {ι : V.obj → W.obj} {H S : W.obj},
        BaseChange V W ι → StandardApp W → ContainsFilter V W ι G H →
        StageValue W H (ι book.conditions) (ι k) (ι τ) S →
        ∃ z, InClosure W (ι L) S z ∧
          SimultaneousRuns W H (ι book.conditions) (ι K) (ι A) (ι I) (ι p) z := by
  obtain ⟨q,f,job⟩ := tape_cycle book sys later hp dom τ
  refine ⟨q,job.ref,job.old,fun _ t => job.initial t,?_⟩
  intro G gen gq seed W ι H S bc std inside val
  obtain ⟨fr⟩ := stage_frame book gen mk bc std (visible_all gen mk) inside
  obtain rfl := fr.read.mp val
  obtain ⟨z,m,hit⟩ := job.simultaneous seed gq bc std inside (fr.available sys seed)
  refine ⟨z,m,?_⟩
  intro i mi
  obtain ⟨j,mj,rfl⟩ := (bc.members _ _).mp mi
  exact hit j mj

omit [Countable V.obj] in
theorem UniversalCode.simulC (G C K A I p z : ℕ) :
    UniversalCode (fun M s => SimultaneousRuns M (s G) (s C) (s K) (s A) (s I) (s p) (s z)) := by
  unfold SimultaneousRuns
  repeat' first | apply UniversalCode.hasRunC | apply UniversalCode.atom |
    apply UniversalCode.imp | apply UniversalCode.every

end
end IU11121.Spectra.FreshRows
