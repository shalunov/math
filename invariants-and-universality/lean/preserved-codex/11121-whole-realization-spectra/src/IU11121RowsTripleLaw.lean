import IU11121RowsOften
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

def TripleLaw (V : ZFCModel.{0}) (h μ q v i j k z : V.obj) :=
  (V.mem z (V.app v i) → ¬ V.mem q (V.app μ (V.app h i))) ∧
    (UnionOf V.toSets (V.app h i) (V.app h j) (V.app h k) →
      V.mem z (V.app v i) → V.mem z (V.app v j) → V.mem z (V.app v k))

namespace UniversalCode
macro "tripleLawCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem tripleLawC (j0 j1 j2 j3 j4 j5 j6 j7 : ℕ) :
    UniversalCode (fun M s => TripleLaw M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6) (s j7)) := by
  unfold TripleLaw UnionOf
  tripleLawCProof11121


end UniversalCode

def MassTest (V : ZFCModel.{0}) (X b μ : V.obj) (P : V.obj → Prop) :=
  IU11122.Observed V X b P ∧ Often V b μ P

theorem Question.mass (d : Question V X V.omega Q₂) (pr : Probability V.toSets X b μ)
    (ok : ∀ i, V.mem i V.omega → MassTest V X b μ (Q₂ i)) :
    MassTest V X b μ (fun z => ∀ i, V.mem i V.omega → Q₂ i z) :=
  ⟨d.all pr.1 (V.refl_bound _) (fun _ m => (ok _ m).1),
    d.often pr (fun _ m => (ok _ m).1) (fun _ m => (ok _ m).2)⟩

theorem obs_arrow (sig : IU11121.Sigma V.toSets X b)
    (a : IU11122.Observed V X b P₀) (d : IU11122.Observed V X b Q₁) :
    IU11122.Observed V X b (fun z => P₀ z → Q₁ z) :=
  obs_congr (IU11122.obs_or sig (obs_not sig a) d) (fun _ _ => imp_iff_not_or.symm)

theorem FieldProgram.triple (program : FieldProgram V X b μ H h q v)
    (pr : Probability V.toSets X b μ) (mi : V.mem i V.omega)
    (mj : V.mem j V.omega) (mk : V.mem k V.omega) :
    MassTest V X b μ (TripleLaw V h μ q v i j k) := by
  have atV (i) (m : V.mem i V.omega) :
      IU11122.Observed V X b (fun z => V.mem z (V.app v i)) :=
    ⟨_,(program.1.2 _ m).1,fun _ _ => Iff.rfl⟩
  refine ⟨obs_and pr.1 (obs_arrow pr.1 (atV _ mi) (obs_const pr.1 _))
    (obs_imp pr.1 _ (obs_arrow pr.1 (atV _ mi)
      (obs_arrow pr.1 (atV _ mj) (atV _ mk)))),?_⟩
  intro S pos
  obtain ⟨test,rule,_,read⟩ := program.2 S pos
  obtain ⟨z,mz,a,d,e⟩ := read _ _ _ mi mj mk
  exact ⟨z,mz,fun t => rule.1 _ mi (a.mp t),
    fun un x y => e.mpr (rule.2 _ _ _ mi mj mk un (a.mp x) (d.mp y))⟩

end
end IU11121.Spectra.FreshRows
