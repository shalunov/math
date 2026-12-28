import IU11121RowsReplyNames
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

theorem TapeQuery.lift (qr : TapeQuery V Y b μ a f y h E t u S)
    (bc : BaseChange V W ι) (st : StandardApp W)
    (law : Data V V.omega Y b c g μ) (law' : Data W W.omega Y' b' c' g' μ')
    (ma : V.Map a V.omega c) (ma' : W.Map a' W.omega c')
    (ag : AgreesField V W ι Y a a') :
    ∃ A, TapeQuery W Y' b' μ' a' (ι f) (ι y) (ι h) (ι E) (ι t) (ι u) A := by
  obtain ⟨ar,sp,mt,cl,pos⟩ := qr
  rw [← bc.omega] at law'
  obtain ⟨A,ds⟩ := ag.up_list bc st law law' ma' cl
  exact ⟨A,ar.lift bc,sp.lift bc,bc.omega ▸ bc.map mt,ds,
    ag.up_positive bc st law law' (V.refl_bound _) ma ma' cl ds pos⟩

theorem FirstCode.lift (fc : FirstCode V D w) (bc : BaseChange V W ι) :
    FirstCode W (ι D) (ι w) := by
  have f := FibreSet.lift fc bc
  rw [bc.ordered,bc.empty] at f
  exact f

theorem FirstCode.pull (fc : FirstCode W (ι D) x₁) (bc : BaseChange V W ι) :
    ∃ w, FirstCode V D w ∧ ι w = x₁ := by
  obtain ⟨w,rfl⟩ := fc.down bc
  unfold FirstCode at fc
  rw [← bc.empty,← bc.ordered] at fc
  refine ⟨w,?_,rfl⟩
  intro x
  exact (bc.edge _ _ _).symm.trans ((fc _).trans (bc.mem _ _))

def ReflectedTest (V : ZFCModel.{0}) (Y b μ a S D H : V.obj) :=
  (∃ w, FirstCode V D w ∧ CloseList V Y a w H) ∧ V.sub H S ∧ IU11121.Positive V.toSets b μ H

theorem TapeQuery.pull (qr : TapeQuery V Y b μ a f y h E t u S)
    (bc : BaseChange V W ι) (std : StandardApp V) (st : StandardApp W)
    (law : Data V V.omega Y b c g μ) (law' : Data W W.omega Y' b' c' g' μ')
    (ma : V.Map a V.omega c) (ma' : W.Map a' W.omega c')
    (ag : AgreesField V W ι Y a a')
    (ans : Reply W Y' b' μ' a' (ι f) W.omegaOne F' (ι y) (ι D)) :
    ∃ H, ReflectedTest V Y b μ a S D H := by
  obtain ⟨A,q⟩ := qr.lift bc st law law' ma ma' ag
  obtain ⟨w',B,fc,cb,ba,pb,_⟩ := ans _ _ _ _ _ q
  obtain ⟨w,fw,rfl⟩ := fc.pull bc
  obtain ⟨H,ch⟩ := ag.down_list bc std law ma cb
  rw [← bc.omega] at law'
  have ph := ag.down_positive bc law law' ma ma' ch cb pb
  refine ⟨H,⟨w,fw,ch⟩,?_,ph⟩
  intro x mx
  have my := law.sub ph.1 _ mx
  exact (qr.2.2.2.1.contains bc ag law.alg.1 law'.alg.1 q.2.2.2.1 my).mp
    (ba _ ((ch.contains bc ag law.alg.1 law'.alg.1 cb my).mpr mx))

end
end IU11121.Spectra.FreshRows
