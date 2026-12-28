import IU11121RowsTripleLaw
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

variable {gen : Generic D₀.order G₀}

variable {mk : V.mem k J}

open IU11121 (Ratio PosRat RatLT Inc FiniteSubset Cylinder Generated Diff UnionSeq)

open IU11121 (Probability UnionOf AE)
open IU11122 (Observed obs_congr obs_not obs_and obs_const obs_imp)
variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}

def PairLaw (V : ZFCModel.{0}) (h μ q v i j z : V.obj) :=
  ∀ k, V.mem k V.omega → TripleLaw V h μ q v i j k z

def IndexLaw (V : ZFCModel.{0}) (h μ q v i z : V.obj) :=
  ∀ j, V.mem j V.omega → PairLaw V h μ q v i j z

namespace UniversalCode
macro "pairLawCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.tripleLawC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem pairLawC (j0 j1 j2 j3 j4 j5 j6 : ℕ) :
    UniversalCode (fun M s => PairLaw M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6)) := by
  unfold PairLaw 
  pairLawCProof11121

macro "indexLawCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.pairLawC | apply UniversalCode.tripleLawC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem indexLawC (j0 j1 j2 j3 j4 j5 : ℕ) :
    UniversalCode (fun M s => IndexLaw M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5)) := by
  unfold IndexLaw 
  indexLawCProof11121


end UniversalCode

theorem FieldProgram.rule (program : FieldProgram V X b μ H h q v)
    (std : StandardApp V) (pr : Probability V.toSets X b μ) :
    Often V b μ (fun z => FieldRule V h μ q (fun i => V.mem z (V.app v i))) := by
  have da : Question V X V.omega (IndexLaw V h μ q v) :=
    V.relate _ _ (push h (push μ (push q (V.env v))))
      (fun s => IndexLaw V (s 2) (s 3) (s 4) (s 5) (s 0) (s 1))
      ((UniversalCode.indexLawC 5 6 7 8 0 1).asD std)
  have test : MassTest V X b μ (fun z => ∀ i, V.mem i V.omega → IndexLaw V h μ q v i z) := by
    apply da.mass pr
    intro i mi
    have db : Question V X V.omega (PairLaw V h μ q v i) :=
      V.relate _ _ (push h (push μ (push q (push v (V.env i)))))
        (fun s => PairLaw V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
        ((UniversalCode.pairLawC 5 6 7 8 9 0 1).asD std)
    apply db.mass pr
    intro j mj
    have dc : Question V X V.omega (TripleLaw V h μ q v i j) :=
      V.relate _ _ (push h (push μ (push q (push v (push i (V.env j))))))
        (fun s => TripleLaw V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
        ((UniversalCode.tripleLawC 5 6 7 8 9 10 0 1).asD std)
    exact dc.mass pr (fun _ m => program.triple pr mi mj m)
  exact test.2.mono fun _ t => ⟨fun _ m => (t _ m _ m _ m).1,
    fun _ _ _ a b c => (t _ a _ b _ c).2⟩

end
end IU11121.Spectra.FreshRows
