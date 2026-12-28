import IU11121RowsOuterTransfer
import IU11121RowsThirdModel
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


/-- Consequences of the two interval tests on one and the same ground.
Neither test is supplied by this lemma. -/
theorem linked_from_tests (V : ZFCModel.{0}) [Countable V.obj]
    {i b μ p d ρ : V.obj} (plane : Law V i b μ p d ρ)
    (test : PlaneGN V i b μ p d ρ) (read : PositiveReading V i b p d ρ) :
    First V.toSets i b μ ∧
      ∃ W : ZFCModel.{0}, Countable W.obj ∧ Nonempty (RandomOver V W V.omegaOne) ∧
        ∃ j c ν, Second W.toSets j c ν := by
  have ag := trace_reading plane test read
  have gn : PartialGN V i b μ i b p d :=
    fun _ sub _ tr _ pr mar => outer_transfer plane test sub tr pr mar
  exact ⟨first_from_agreement_and_null plane ag gn,second_from_agreement V ag⟩

/-- Assemble the three witnesses once the RS interval tests are obtained.
This implication does not establish their consistency. -/
theorem spectra_from_tests (h : ConZFC) (V : ZFCModel.{0}) [Countable V.obj]
    {i b μ p d ρ : V.obj} (plane : Law V i b μ p d ρ)
    (test : PlaneGN V i b μ p d ρ) (read : PositiveReading V i b p d ρ) : ThreeModels := by
  obtain ⟨first,W,_,random,second⟩ := linked_from_tests V plane test read
  obtain ⟨H,C,gch,large,size,third⟩ := third_model h
  exact ⟨V,W,H,C,random,gch,large,size,⟨_,_,_,first⟩,second,third⟩

end
end IU11121.Spectra.FreshRows
