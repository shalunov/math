import IU11121RowsCellTest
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

variable {test : V.obj → V.obj → Prop}

def BoardAt (V : ZFCModel.{0}) (G C i F : V.obj) :=
  ∃ U, AtFilter V G C i U ∧ Board V G U i F

theorem StageFrame.board_at (fr : StageFrame book gen mi W ι H₁) :
    ∃ F, BoardAt W H₁ (ι book.conditions) (ι i) F := by
  obtain ⟨x,y,m⟩ := book.complete i mi
  have cal := book.correct i mi x y m _ (prefix_generic gen mi)
  obtain ⟨F,h⟩ := fr.view.board gen mi fr.outer fr.inside fr.base fr.names cal
  exact ⟨F,_,fr.cut,h⟩

theorem StageFrame.on_board (fr : StageFrame book gen mi W ι H₁)
    (h : BoardAt W H₁ (ι book.conditions) (ι i) F₃) :
    GenericMatrix (Before book gen mi) (CoordinateFilter D₀ G₀ i (prefix_generic gen mi))
      W fr.lift F₃ := by
  obtain ⟨U,m,b⟩ := h
  have eq := fr.view.filter (U₃:=U) gen mi book fr.outer fr.inside
  obtain rfl := (eq.mp m).unique ((fr.view.filter gen mi book fr.outer fr.inside).mp fr.cut)
  exact fr.view.matrix gen (prefix_generic gen mi) _ fr.outer fr.inside fr.base fr.names b

theorem StageFrame.det (fr : StageFrame book gen mi W ι H₁)
    (h : BoardAt W H₁ (ι book.conditions) (ι i) F₃)
    (k : BoardAt W H₁ (ι book.conditions) (ι i) Y₃) : F₃ = Y₃ := by
  obtain ⟨x,y,m⟩ := book.complete i mi
  have cal := book.correct i mi x y m _ (prefix_generic gen mi)
  exact matrix_unique cal.1 (calibrated_generic gen mi cal) fr.base (fr.on_board h) (fr.on_board k)

theorem StageFrame.stem (fr : StageFrame book gen mi W ι H₁)
    (h : BoardAt W H₁ (ι book.conditions) (ι i) F₃)
    (gp : p ∈ G₀) (sees : SeesStem D₀ book p i x) : W.sub (ι x) F₃ := by
  obtain ⟨v,y,m⟩ := book.complete i mi
  let g := prefix_generic gen mi
  have cal := book.correct i mi v y m _ g
  have co := calibrated_generic gen mi cal
  obtain ⟨_,d,node⟩ := sees
  have hit : g.name (V.app p i) ∈ CoordinateFilter D₀ G₀ i g :=
    ⟨p,gp,d,(D₀.stages i).reflexive _ g _ (coordinate_value gen mi g gp d)⟩
  obtain ⟨T,r,tr,_⟩ := co.valid _ hit
  obtain ⟨u,pu⟩ := prefix_exists V p i
  have e := (above_iff tr).mp (node u pu _ g (prefix_in gen mi gp pu))
  rw [← fr.ground x]
  exact join_sub (V:=W) ((fr.base.sub _ _).mpr e)
    (matrix_root cal.1 co fr.base (fr.on_board h) hit tr)

end
end IU11121.Spectra.FreshRows
