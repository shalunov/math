import IU11121RowsNamedScales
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

def CalibrationCode (κ : Measured.Kind) (φ : Formula) :=
  ∀ M : ZFCModel.{0}, StandardApp M → ∀ s, φ.holds M.mem s ↔
    Calibrates M κ (s 2) (s 3) (s 1) (s 0)

theorem StageCalibration.change {κ : Measured.Kind} (P Q : Presentation O)
    (h : StageCalibration P κ A E x y) : StageCalibration Q κ A E x y := by
  obtain ⟨φ,code⟩ := UniversalCode.calibration κ 2 3 1 0
  intro G g
  let s := g.name ∘ push y (push x (push A (V.env E)))
  exact (code _ (normalized Q g) s).mp ((code _ (normalized P g) s).mpr (h G g))

def NamesScale (V : ZFCModel.{0}) (φ : Formula) (C E A B x y : V.obj) :=
  ∀ p, V.mem p C → Interpret V E (push y (push x (push A (V.env B)))) (stableSentence φ) p

theorem namesScaleD (V : ZFCModel.{0}) (φ : Formula) (C E A B x y : Nat) :
    V.D (fun z => NamesScale V φ (z C) (z E) (z A) (z B) (z x) (z y)) := by
  unfold NamesScale
  apply D.every
  apply D.imp (D.atom V 0 (C+1))
  refine (dInterpret V (stableSentence φ) (E+1) 0
    (push (y+1) (push (x+1) (push (A+1) (fun _ => B+1))))).congr ?_
  intro z
  have eq : (fun j => z (push (y+1) (push (x+1) (push (A+1) (fun _ => B+1))) j)) =
      push (z (y+1)) (push (z (x+1)) (push (z (A+1)) (V.env (z (B+1))))) := by
    funext j
    match j with
    | 0 | 1 | 2 | _+3 => rfl
  rw [eq]

theorem names_scale_iff [Countable V.obj] {κ : Measured.Kind}
    (P : Presentation O) (code : CalibrationCode κ φ) :
    NamesScale V φ P.carrier P.edges A B x y ↔ StageCalibration P κ A B x y := by
  let s := push y (push x (push A (V.env B)))
  constructor
  · intro h G g
    obtain ⟨p,m⟩ := g.nonempty
    have sat := (always_iff P (g.valid _ m) s φ).mp (h _ ((P.valid _).mpr (g.valid _ m))) G g m
    exact (code _ (normalized P g) (g.name ∘ s)).mp sat
  intro h p m
  exact (always_iff P ((P.valid _).mp m) s φ).mpr fun G g _ =>
    (code _ (normalized P g) (g.name ∘ s)).mpr (h G g)

end
end IU11121.Spectra.FreshRows
