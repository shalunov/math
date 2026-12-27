import IU11121ProjectedPlanes
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization

/-- Existence in the exact telescope of the public agreement donor.
No ground agreement or null embedding is assumed or asserted. -/
theorem projected_product (V : ZFCModel.{0}) [Countable V.obj] (k : V.obj) :
    ∃ j x b c f g, ∃ old : Construction V k j x b c f g,
      (∃ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∃ G : Set V.obj,
        ∃ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          Countable (extension P gen).obj ∧ PairStage (randomOver old.complete P gen)) ∧
      ∀ P : Presentation (randomOrder V.laws old.complete.2.2.2.1), ∀ G : Set V.obj,
        ∀ gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G,
          PairStage (randomOver old.complete P gen) := by
  obtain ⟨j,x,b,c,f,g,old⟩ := internal_product V k
  have pr := old.complete.2.2.2.1
  obtain ⟨P⟩ := random_code (V := V) pr
  obtain ⟨G,gen,_⟩ := Forcing.generate (randomOrder V.laws pr)
    (p := x) (full_positive (V := V) pr)
  exact ⟨j,x,b,c,f,g,old,⟨P,G,gen,extension_countable P gen,projected_stage old P gen⟩,
    fun B _ h => projected_stage old B h⟩

/-- Scoped endpoint for the random extensions in §11.12.1. This does
not prove that a new code's planar measure is preserved on restriction
or that the fresh ranks satisfy every new null and positive test. -/
theorem projected_ground (cons : ConZFC) :
    ∃ V : ZFCModel.{0}, Countable V.obj ∧
      (V.InfiniteCard V.omega ∧ ¬ V.AtMost V.omegaOne V.omega) ∧
      (V.InfiniteCard V.omegaOne ∧ ¬ V.AtMost V.omegaTwo V.omegaOne) ∧
      ∀ k, ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W k, PairStage R := by
  obtain ⟨V,h,first,second,_⟩ := evaluated_ground cons
  refine ⟨V,h,first,second,?_⟩
  intro k
  obtain ⟨_,_,_,_,_,_,old,⟨P,_,gen,cw,stage⟩,_⟩ := projected_product V k
  exact ⟨_,cw,randomOver old.complete P gen,stage⟩

end
end IU11121.Spectra
