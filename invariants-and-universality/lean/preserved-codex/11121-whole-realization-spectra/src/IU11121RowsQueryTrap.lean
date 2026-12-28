import IU11121RowsQueryLift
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

theorem TapeQuery.trap (qr : TapeQuery V Y b μ a f y h E t u S)
    (bc : BaseChange V W ι) (st : StandardApp W) (eq : ι A = W.omegaOne)
    (law : Data V V.omega Y b c g μ) (law' : Data W W.omega Y' b' c' g' μ')
    (ma : V.Map a V.omega c) (ma' : W.Map a' W.omega c')
    (ag : AgreesField V W ι Y a a')
    (ans : Reply W Y' b' μ' a' (ι f) W.omegaOne F' (ι y) (ι D))
    (test : ReflectedTest V Y b μ a S D H) (pt : WindowPoint V W ι V.omega H H₁)
    (mx : W.Map x₁ W.omega W.two) (mf : W.Map F' Y' Y')
    (probe : ProbeBits W (ι h) (ι E) H₁ x₁)
    (out : OutputList W a' (ι t) H₁ (W.app F' x₁)) : ∃ x, ι x = x₁ := by
  obtain ⟨U,q⟩ := qr.lift bc st law law' ma ma' ag
  obtain ⟨w',B,fc,cb,_,_,hit⟩ := ans _ _ _ _ _ q
  obtain ⟨⟨w,fw,ch⟩,_,ph⟩ := test
  have idw := FibreSet.unique fc (fw.lift bc)
  subst w'
  have my := (law'.alg.1 _).mpr mx
  have mem : W.mem H₁ B := by
    rw [← bc.omega] at law'
    refine cb.near law' ma' ?_ ((law'.alg.1 _).mpr pt.value) pt.near
    intro z mz
    obtain ⟨x,m,rfl⟩ := (bc.members _ _).mp mz
    exact (ch.contains bc ag law.alg.1 law'.alg.1 cb (law.sub ph.1 _ m)).mpr m
  exact InAnswer.down bc eq (hit _ _ _ mem my (mf.2 _ my).2 probe out)

theorem AnswerMap.reply (ar : AnswerMap W Y' b' μ' a' (ι f) W.omegaOne F' X₃ r')
    (sp : Space W W.omega Y') (bc : BaseChange V W ι)
    (my : V.Map y V.omega V.two) (read : ι D = W.app r' (ι y)) :
    Reply W Y' b' μ' a' (ι f) W.omegaOne F' (ι y) (ι D) := by
  have m := (sp _).mpr (bc.stream my)
  rw [read]
  exact ar.2 _ _ m (ar.1.2 _ m).2

end
end IU11121.Spectra.FreshRows
