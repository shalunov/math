import IU11121RowsSuccessorIso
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

def WideLaw (V : ZFCModel.{0}) (J X b c f μ H : V.obj) :=
  ProductSpace.Algebra V J X b ∧ BitScore V J X c f ∧ BitExtension V b c f μ ∧
    MeetsPositive V b μ H

namespace UniversalCode
macro "wideLawCProof11121" : tactic => `(tactic|
  repeat' first | apply UniversalCode.algLawC | apply UniversalCode.bitScoreC | apply UniversalCode.bitExtensionC | apply UniversalCode.meetsPosC | apply UniversalCode.some | apply UniversalCode.every | apply UniversalCode.both | apply UniversalCode.neg | apply UniversalCode.imp | (univTree11121; done))

theorem wideLawC (j0 j1 j2 j3 j4 j5 j6 : ℕ) :
    UniversalCode (fun M s => WideLaw M (s j0) (s j1) (s j2) (s j3) (s j4) (s j5) (s j6)) := by
  unfold WideLaw 
  wideLawCProof11121


end UniversalCode

theorem full_iso {σ' : W.obj → W'.obj}
    (bc : BaseChange V W ι) (onto : Function.Surjective ι)
    (std : StandardApp V) (st : StandardApp W)
    (t : CarriesFull W W' σ' W.omega) : CarriesFull V W' (σ' ∘ ι) V.omega := by
  intro X b c f μ d H meet X' b' c' g' μ' out A pos
  obtain ⟨φ,code⟩ := UniversalCode.wideLawC 0 1 2 3 4 5 6
  let env := push V.omega (push X (push b (push c (push f (push μ (V.env H))))))
  have law : WideLaw V V.omega X b c f μ H :=
    ⟨d.alg,bitScore_iff.mpr d.led,bitExtension_iff.mpr d.ext,meet⟩
  have law' : WideLaw W (ι V.omega) (ι X) (ι b) (ι c) (ι f) (ι μ) (ι H) :=
    (code W st (ι ∘ env)).mp ((formula_onto bc onto φ env).mpr ((code V std env).mpr law))
  rw [← bc.omega] at t
  have data : Data W (ι V.omega) (ι X) (ι b) (ι c) (ι f) (ι μ) :=
    ⟨law'.1,bitScore_iff.mp law'.2.1,bitExtension_iff.mp law'.2.2.1⟩
  obtain ⟨x,mx,q,n⟩ := t _ _ _ _ _ data _ law'.2.2.2 _ _ _ _ _ out _ pos
  obtain ⟨x,hx,rfl⟩ := (bc.members _ _).mp mx
  exact ⟨x,hx,(bc.mem _ _).mp q,n⟩

variable [Countable V.obj]

theorem EmbeddedStep.full_tail (s : EmbeddedStep D₀ G₀ gen i κ)
    (std : StandardApp V) (next : ∀ i, V.mem i J → V.mem (V.succ i) J) (mi : V.mem i J) :
    CarriesFull (extension s.tree s.coordinate) (FinalModel gen) s.after
      (extension s.tree s.coordinate).omega := by
  obtain ⟨book⟩ := calibration_table D₀
  have ms := next _ mi
  obtain ⟨fr⟩ := stage_frame book gen ms (ground_change D₀.presentation gen) (normalized _ _)
    (visible_all gen ms) (H₁ := finalFilter gen) (filter_mem _ _)
  obtain ⟨j,bc,onto,eq⟩ := s.successor mi ms fr
  have e : fr.lift ∘ j = s.after := funext eq
  rw [← e]
  exact full_iso bc onto (normalized _ _) (normalized _ _) (fr.preserves_full std next)

end
end IU11121.Spectra.FreshRows
