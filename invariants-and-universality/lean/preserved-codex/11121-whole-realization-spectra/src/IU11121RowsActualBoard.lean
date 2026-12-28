import IU11121RowsFixedBoard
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

def StaticBoard (V : ZFCModel.{0}) (G D L I B F : V.obj) :=
  V.Rel I B F (BoardStem V G D L)

omit [Countable V.obj] in
theorem static_board (std : StandardApp V) (G D L I B : V.obj) :
    ∃ F, StaticBoard V G D L I B F :=
  V.relate I B (push G (push D (V.env L)))
    (fun e => BoardStem V (e 2) (e 3) (e 4) (e 0) (e 1))
    ((UniversalCode.boardStemC 5 6 7 0 1).asD std)

theorem StageFrame.actual (fr : StageFrame book gen mk W ι H₁)
    (input : ReadingInput V K V.omega J I B C R T Q E A)
    (ear : ∀ i, V.mem i I → ¬V.mem i E → V.mem i k)
    (F : (Before book gen mk).obj)
    (past : StaticBoard (Before book gen mk) (atStageFilter book gen mk)
      (earlier book gen mk book.conditions) (earlier book gen mk J)
      (earlier book gen mk I) (earlier book gen mk B) F)
    (dec : BoardDecoding W H₁ (ι book.conditions) (ι J) (ι C) (ι R) (ι T) (ι A) (ι E) X₃)
    (full : ContainsFilter V W ι G₀ H₁) :
    FinalBoard W H₁ (ι book.conditions) (ι J) (ι I) (ι B) (ι C) (ι R) (ι T) (ι E)
      (ι A) (fr.lift F) X₃ := by
  have bc := fr.outer
  refine ⟨dec,?_,?_⟩
  · intro i m u v a b
    obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp m
    have ij := input.support _ (input.later _ mi)
    obtain ⟨fr'⟩ := stage_frame book gen ij bc fr.standard (visible_all gen ij) full
    exact fr'.det a b
  intro i m notE x l
  obtain ⟨i,mi,rfl⟩ := (bc.members _ _).mp m
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp l
  have ik := ear _ mi (fun h => notE ((bc.mem _ _).mpr h))
  have pre : BaseChange V (Before book gen mk) (earlier book gen mk) := ground_change _ _
  have h := past.2 _ _ ((pre.mem _ _).mpr mi) ((pre.mem _ _).mpr mx)
  have e := (fr.base.edge F (earlier book gen mk i) (earlier book gen mk x)).trans
    (h.trans (fr.old_stem ik x))
  rw [fr.ground,fr.ground] at e
  exact e

theorem linked_board (gen : Generic D₀.order G₀)
    (book : ScaleBook D₀) (mk : V.mem k J) (g : Generic (D₀.stages k).forcing G')
    (eq : PrefixFilter D₀ G₀ k = G')
    (input : ReadingInput V K V.omega J I B C R T Q E A)
    (ear : ∀ i, V.mem i I → ¬V.mem i E → V.mem i k)
    (F : (GroundAt book mk g).obj)
    (past : StaticBoard (GroundAt book mk g) (filterObj (book.table.code k mk) g)
      (fromGround book mk g book.conditions) (fromGround book mk g J)
      (fromGround book mk g I) (fromGround book mk g B) F)
    (lift : (GroundAt book mk g).obj → (FinalModel gen).obj)
    (bc : BaseChange (GroundAt book mk g) (FinalModel gen) lift)
    (gr : ∀ x, lift (fromGround book mk g x) = finalMap gen x)
    (hf : AtFilter (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (finalMap gen k) (lift (filterObj (book.table.code k mk) g)))
    (z : (FinalModel gen).obj)
    (dec : BoardDecoding (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (finalMap gen J) (finalMap gen C) (finalMap gen R) (finalMap gen T)
      (finalMap gen A) (finalMap gen E) z) :
    FinalBoard (FinalModel gen) (finalFilter gen) (finalMap gen book.conditions)
      (lift (fromGround book mk g J)) (lift (fromGround book mk g I))
      (lift (fromGround book mk g B)) (lift (fromGround book mk g C))
      (lift (fromGround book mk g R)) (lift (fromGround book mk g T))
      (lift (fromGround book mk g E)) (lift (fromGround book mk g A)) (lift F) z := by
  subst G'
  have inside : ContainsFilter V (FinalModel gen) (finalMap gen) G₀ (finalFilter gen) := filter_mem _ _
  let fr : StageFrame book gen mk (FinalModel gen) (finalMap gen) (finalFilter gen) :=
    ⟨ground_change _ _,normalized _ _,G₀,visible_all gen mk,inside,lift,bc,gr,hf⟩
  simp only [gr]
  exact fr.actual input ear F past dec inside

end
end IU11121.Spectra.FreshRows
