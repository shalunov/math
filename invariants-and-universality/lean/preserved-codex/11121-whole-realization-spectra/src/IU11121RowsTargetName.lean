import IU11121RowsRandomProject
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

variable {it : MeasuredIteration V Z V.omegaTwo}

open IU11121 (Meas Pre ProdSet Probability UnionOf)

variable {Z' b' c' g' μ' O₁ a' : W.obj}

variable {book' : ScaleBook it} {gi : Generic it.order G₀}

variable {D' Y' F' y' r' S' : W.obj}

def ReadsTarget (V : ZFCModel.{0}) (G C i F y : V.obj) :=
  ∃ B x, BoardAt V G C i B ∧ BoardStream V B x ∧ V.app F x = y

namespace UniversalCode
macro "boardStreamCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.atFilterC | apply UniversalCode.boardC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem boardStreamC (j0 j1 : ℕ) :
    UniversalCode (fun M s => BoardStream M (s j0) (s j1)) := by
  unfold BoardStream 
  boardStreamCProof11121

macro "readsTargetCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.boardStreamC | apply UniversalCode.atFilterC | apply UniversalCode.boardC | apply UniversalCode.iff | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem readsTargetC (j0 j1 j2 j3 j4 : ℕ) :
    UniversalCode (fun M s => ReadsTarget M (s j0) (s j1) (s j2) (s j3) (s j4)) := by
  unfold ReadsTarget BoardAt
  readsTargetCProof11121


end UniversalCode

def TargetName (book : ScaleBook D₀) (i F τ p : V.obj) :=
  ∀ {G} (gen : Generic D₀.order G), p ∈ G →
    ReadsTarget (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (finalMap gen i) (gen.name F) (gen.name τ)

theorem target_name [Countable V.obj] (book : ScaleBook D₀) (gen : Generic D₀.order G₀)
    (mi : V.mem i J) (rnd : V.mem i Z) (F : V.obj) :
    ∃ τ p, p ∈ G₀ ∧ TargetName book i F τ p := by
  let P := D₀.presentation
  obtain ⟨fr⟩ := stage_frame book gen mi (ground_change P gen) (normalized P gen)
    (visible_all gen mi) (filter_mem P gen)
  obtain ⟨B,hB⟩ := fr.board_at
  obtain ⟨a,b,m⟩ := book.complete i mi
  have cal := book.correct i mi a b m _ (prefix_generic gen mi)
  simp only [Forcing.kind,ite_eq_left rnd] at cal
  obtain ⟨x,mx⟩ := GenericMatrix.stream (normalized P gen) cal.1
    (calibrated_generic gen mi cal) fr.base (fr.on_board hB)
  obtain ⟨τ,eτ⟩ := as_name gen ((FinalModel gen).app (gen.name F) x)
  obtain ⟨c,hc⟩ := filter_label V P.carrier
  have v (G) (g : Generic D₀.order G) : g.name c = filterObj P g :=
    (hc.read P g).unique (filter_mem P g)
  obtain ⟨d,cd⟩ := labels_total V P.carrier book.conditions
  obtain ⟨u,cu⟩ := labels_total V P.carrier i
  let r := push c (push d (push u (push F (V.env τ))))
  obtain ⟨φ,t⟩ := UniversalCode.readsTargetC 0 1 2 3 4
  have spec (G) (g : Generic D₀.order G) : φ.holds g.mem (g.name ∘ r) ↔
      ReadsTarget (FinalModel g) (finalFilter g) (finalMap g book.conditions)
        (finalMap g i) (g.name F) (g.name τ) := by
    unfold finalFilter finalMap
    rw [← v G g,check_eq P g cd,check_eq P g cu]
    exact t _ (normalized P g) _
  obtain ⟨p,gp,l⟩ := (gen.truth r φ).mp ((spec _ gen).mpr ⟨B,x,hB,mx,eτ.symm⟩)
  exact ⟨τ,p,gp,fun {_} g m => (spec _ g).mp ((g.truth r φ).mpr ⟨p,m,l⟩)⟩

end
end IU11121.Spectra.FreshRows
