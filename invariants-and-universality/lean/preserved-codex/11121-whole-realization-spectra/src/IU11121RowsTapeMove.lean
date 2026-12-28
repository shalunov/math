import IU11121RowsEarlierTape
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

def tapeRequest (V : ZFCModel.{0}) (C J I L A h p k τ : V.obj) :=
  (V.ordered C (V.ordered J (V.ordered I (V.ordered L (V.ordered A (V.ordered h (V.ordered p (V.ordered k τ))))))))

theorem tapeRequest_inj {C' J' I' L' A' h' p' k' τ' : V.obj}
    (e : tapeRequest V C J I L A h p k τ = tapeRequest V C' J' I' L' A' h' p' k' τ') :
    C = C' ∧ J = J' ∧ I = I' ∧ L = L' ∧ A = A' ∧ h = h' ∧ p = p' ∧ k = k' ∧ τ = τ' := by
  unfold tapeRequest at e
  obtain ⟨rfl,e1⟩ := ordered_inj (M:=V) e
  obtain ⟨rfl,e2⟩ := ordered_inj (M:=V) e1
  obtain ⟨rfl,e3⟩ := ordered_inj (M:=V) e2
  obtain ⟨rfl,e4⟩ := ordered_inj (M:=V) e3
  obtain ⟨rfl,e5⟩ := ordered_inj (M:=V) e4
  obtain ⟨rfl,e6⟩ := ordered_inj (M:=V) e5
  obtain ⟨rfl,e7⟩ := ordered_inj (M:=V) e6
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,ordered_inj (M:=V) e7⟩

theorem BaseChange.request (bc : BaseChange V W ι) (C J I L A h p k τ) :
    ι (tapeRequest V C J I L A h p k τ) =
      tapeRequest W (ι C) (ι J) (ι I) (ι L) (ι A) (ι h) (ι p) (ι k) (ι τ) := by
  unfold tapeRequest
  simp only [bc.ordered]

def TapeResponse (V : ZFCModel.{0}) (G C J I L A h p k τ i f x q w : V.obj) :=
  ∃ S H t, StageValue V G C k τ S ∧ V.atPair h i H ∧ V.atPair A i t ∧
    Preferred V G C J I L A h p f i S w ∧ PlanAt V J L H t S x w q

def TapeMove (V : ZFCModel.{0}) (G Y x q w : V.obj) :=
  ∃ i f C J I L A h p k τ, Y = V.ordered i (V.ordered (tapeRequest V C J I L A h p k τ) f) ∧
    TapeResponse V G C J I L A h p k τ i f x q w

theorem tape_move_iff :
    TapeMove V G (V.ordered i (V.ordered (tapeRequest V C J I L A h p k τ) f)) x q w ↔
      TapeResponse V G C J I L A h p k τ i f x q w := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,eq,r⟩
    obtain ⟨rfl,t⟩ := ordered_inj (M:=V) eq
    obtain ⟨l,rfl⟩ := ordered_inj (M:=V) t
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := tapeRequest_inj l
    exact r
  exact fun r => ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,r⟩

theorem UniversalCode.responseC (G C J I L A h p k τ i f x q w : ℕ) :
    UniversalCode (fun M s => TapeResponse M (s G) (s C) (s J) (s I) (s L) (s A) (s h)
      (s p) (s k) (s τ) (s i) (s f) (s x) (s q) (s w)) := by
  unfold TapeResponse
  repeat' first | apply UniversalCode.preferredC | apply UniversalCode.planAtC |
    apply UniversalCode.stageValC | apply UniversalCode.entry | apply UniversalCode.both |
    apply UniversalCode.some

theorem tape_syntax : MoveSyntax TapeMove := by
  intro G Y x q w
  unfold TapeMove tapeRequest
  repeat' first | apply UniversalCode.responseC | apply UniversalCode.both |
    apply UniversalCode.some | apply UniversalCode.eqT | apply UniversalCode.index |
    apply UniversalCode.opair

end
end IU11121.Spectra.FreshRows
