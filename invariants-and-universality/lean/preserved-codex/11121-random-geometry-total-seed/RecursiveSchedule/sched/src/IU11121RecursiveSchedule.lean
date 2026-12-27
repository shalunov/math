import IU11121RecursiveOmission
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization

/-- Preserve the literal generic telescope of §11.12.2. The random
extension, its pair array and the support assignment are simultaneous. -/
theorem coordinated_product (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    ∃ j x b c f g, ∃ old : Construction V k j x b c f g,
      (∃ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∃ G : Set V.obj,
        ∃ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          Countable (extension P gen).obj ∧ Prepared (randomOver old.complete P gen) ∧
          Coordinated (randomOver old.complete P gen)) ∧
      ∀ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∀ G : Set V.obj,
        ∀ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          Prepared (randomOver old.complete P gen) ∧ Coordinated (randomOver old.complete P gen) := by
  obtain ⟨_,_,_,_,_,_,old,⟨P,_,gen,cw,prep⟩,all⟩ := prepared_product V k
  exact ⟨_,_,_,_,_,_,old,⟨P,_,gen,cw,prep,coordinate prep⟩,fun Q _ h =>
    ⟨all Q _ h,coordinate (all Q _ h)⟩⟩

/-- Scoped §11.12.1. The first remaining random-row problem is evaluation
of the omitted coordinate itself over the smaller extension. This result
does not assert that the selected graph realizes the required families. -/
theorem coordinated_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧
      (V.InfiniteCard V.omega ∧ ¬ V.AtMost V.omegaOne V.omega) ∧
      (V.InfiniteCard V.omegaOne ∧ ¬ V.AtMost V.omegaTwo V.omegaOne) ∧
      ∀ k, ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k,
        Prepared R ∧ Coordinated R := by
  obtain ⟨V,cv,fst,snd,all⟩ := supported_ground cons
  refine ⟨V,cv,fst,snd,?_⟩
  intro k
  obtain ⟨W,cw,R,prep⟩ := all k
  exact ⟨W,cw,R,prep,coordinate prep⟩

end
end IU11121.Spectra.Recursive
