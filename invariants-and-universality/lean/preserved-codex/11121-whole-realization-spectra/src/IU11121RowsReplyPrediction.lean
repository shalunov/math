import IU11121RowsStageProbe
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

variable {h₄ E₄ S₄ H₄ Y₄ b₄ c₄ g₄ μ₄ a₄ v₄ t₄ u₄ D₄ y₄ : (GroundAt book' ei pre).obj}

def ReplyPrediction (book : ScaleBook it) (ei : V.mem i V.omegaTwo)
    (pre : Generic (it.stages i).forcing G') (names : ReplyNames V)
    (Y b c μ a S h E v t : (GroundAt book ei pre).obj) :=
  let M := GroundAt book ei pre
  let j := fromGround book ei pre
  IU11121.Positive M.toSets b μ S ∧ ProductClosed M Y c S ∧ SpareMap M h ∧ M.sub E M.omega ∧
    OutputMatch M a v S t ∧ ∀ H, M.sub H S → IU11121.Positive M.toSets b μ H →
    ∃ G, ∃ gen : Generic it.order G, PrefixFilter it G i = G' ∧ HasReplies gen names ∧
    ∃ l : M.obj → (FinalModel gen).obj, (∀ x, l (j x) = finalMap gen x) ∧
    ∃ z, WindowPoint M (FinalModel gen) l M.omega H z ∧
    ∃ pt : WindowPoint M (FinalModel gen) l M.omega S z,
    ∃ x, (FinalModel gen).Map x (FinalModel gen).omega (FinalModel gen).two ∧
      ProbeBits (FinalModel gen) (l h) (l E) z x ∧ (¬ ∃ y, l y = x) ∧
      ∀ n, M.mem n M.omega → ReadsAt pt (fun w => M.mem w (M.app v n))
        ((FinalModel gen).atPair ((FinalModel gen).app (gen.name names.target) x)
          (l n) (FinalModel gen).one)

theorem TargetBits.posted (bits : TargetBits it book' names i s h τ I B C R T Q)
    (gen : Generic it.order G₀) (gs : s ∈ G₀) (bc : BaseChange V (FinalModel gen) (finalMap gen))
    (n : V.obj) (mn : V.mem n V.omega) :
    Posted (FinalModel gen) (BoardStem (FinalModel gen) (finalFilter gen)
      (finalMap gen book'.conditions) (finalMap gen V.omegaTwo)) (finalMap gen Q) (finalMap gen n) ↔
    (FinalModel gen).atPair (gen.name τ) (finalMap gen n) (FinalModel gen).one := by
  refine (bits.bits.in_model gen gs bc (normalized _ _) (filter_mem _ _) _ mn).symm.trans ?_
  change (FinalModel gen).mem (finalMap gen (V.app h n)) (gen.name τ) ↔ _
  rw [bits.digits n mn,bc.ordered,bc.one_eq]
  exact Iff.rfl

omit [Countable V.obj] in
theorem WindowPoint.enlarge (pt : WindowPoint V W ι J H H₁)
    (sub : V.sub H S) (all : ∀ x, V.mem x S → V.Map x J V.two) :
    WindowPoint V W ι J S H₁ := by
  refine ⟨pt.bc,all,pt.value,?_⟩
  intro K fin
  obtain ⟨x,m,e⟩ := pt.near _ fin
  exact ⟨_,(pt.bc.sub _ _).mpr sub _ m,e⟩

end
end IU11121.Spectra.FreshRows
