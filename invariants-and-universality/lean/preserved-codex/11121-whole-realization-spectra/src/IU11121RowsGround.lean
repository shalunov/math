import SkolemTransfer16410
import ConstructibleGCH16410
import IU11121RowsContinuum
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem gch_ground (h : ConZFC) : ∃ V : ZFCModel.{0}, Countable V.obj ∧ V.GCH := by
  obtain ⟨A⟩ := h
  obtain ⟨V,⟨e,he⟩,gch⟩ := IU16410.Hull.prepare conZFC_to_consistent_gch A
  exact ⟨V,Function.Surjective.countable (f := e) he,gch⟩

theorem continuum_and_trace (h : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧ V.GCH ∧ ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W V.omegaTwo,
      Prepared R ∧ R.old V.omegaOne = W.omegaOne ∧ R.old V.omegaTwo = W.omegaTwo ∧
      W.Equinum (W.power W.omega) W.omegaTwo ∧
      ∃ i b μ p d ρ X Y F α s c, RichPair R i b μ p d ρ X Y ∧ Assigned R i F ∧
        W.Map α i W.omegaTwo ∧ W.InjOn α i ∧
        (∀ x, W.mem x i → ¬ W.mem (W.app α x) (W.app F x) ∧ W.app s x = W.app Y (W.app α x)) ∧
        TotalTrace W W.omegaOne W.omegaTwo i b μ d s c := by
  obtain ⟨V,hv,gch⟩ := gch_ground h
  exact ⟨V,hv,gch,second_product gch⟩

end
end IU11121.Spectra.FreshRows
