import IU11121RowsTargetBits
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

variable {names : ReplyNames V}

variable [Countable V.obj] {ei : V.mem i V.omegaTwo}
  {pre : Generic (it.stages i).forcing G'}
  {l' : (GroundAt book' ei pre).obj → (FinalModel gi).obj}
  {z' : (FinalModel gi).obj}

theorem recorded_trial (gen : Generic it.order G₀)
    {pre : Generic (it.stages i).forcing (PrefixFilter it G₀ i)} (gs : s ∈ G₀)
    (pack : TrialIndex V K V.omega E b a A) (active : V.mem i E)
    (l : (GroundAt book' ei pre).obj → (FinalModel gen).obj)
    (bl : BaseChange (GroundAt book' ei pre) (FinalModel gen) l)
    (gr : ∀ x, l (fromGround book' ei pre x) = finalMap gen x)
    {z : (FinalModel gen).obj}
    (hit : HasRun (FinalModel gen) (finalFilter gen) (finalMap gen book'.conditions)
      (finalMap gen K) (finalMap gen A) (finalMap gen s) (finalMap gen i) z) :
    ∃ F, BoardAt (FinalModel gen) (finalFilter gen) (finalMap gen book'.conditions)
      (finalMap gen i) F ∧
      GenericMatrix (GroundAt book' ei pre) (CoordinateFilter it G₀ i pre)
        (FinalModel gen) l F ∧
      Recorded (FinalModel gen) (l (fromGround book' ei pre K))
        (l (fromGround book' ei pre (V.app A i))) (l (pre.name (V.app s i))) z F := by
  have bc : BaseChange V (FinalModel gen) (finalMap gen) := ground_change _ _
  obtain ⟨fr⟩ := stage_frame book' gen ei bc (normalized _ _) (visible_all gen ei)
    (filter_mem _ _)
  have el : fr.lift = l := by
    ext x
    exact lift_unique (book'.table.code i ei) pre fr.base bl
      (fun y => (fr.ground y).trans (gr y).symm) x
  obtain ⟨U,t,u,F,x,m,ht,hx,val,bd,rec'⟩ := hit
  have sp : Supported V V.omegaTwo s := (gen.valid _ gs).1.1
  obtain ⟨j,y,sy,ej,rfl⟩ := bc.entry hx
  have id := bc.inject ej
  subst j
  obtain rfl := sp.eval sy
  obtain rfl := map_at (bc.map pack.2.2.1) ht
  rw [bc.app pack.2.2.1 active] at rec'
  have board : BoardAt (FinalModel gen) (finalFilter gen) (finalMap gen book'.conditions)
      (finalMap gen i) F := ⟨U,m,bd⟩
  have st := fr.read.mp (show StageValue (FinalModel gen)
    (finalFilter gen) (finalMap gen book'.conditions) (finalMap gen i)
    (finalMap gen (V.app s i)) u from ⟨U,m,val⟩)
  refine ⟨F,board,?_,?_⟩
  · rw [← el]
    exact fr.on_board board
  rw [gr,gr,← el,st]
  exact rec'

end
end IU11121.Spectra.FreshRows
