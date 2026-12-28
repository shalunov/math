import IU11121RowsFair
import IU11122PreservationOfAgreement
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
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem preserve_same_product (old : Construction V k j x b c f g)
    (A : Presentation (randomOrder V.laws old.complete.2.2.2.1)) {G : Set V.obj}
    (gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G)
    (agree : IU11122.RealAgreement V) (embedding : IU11122.UniversallyNullEmbedding V k) :
    IU11122.RealAgreement (extension A gen) := by
  obtain ⟨_,_,_,_,fair,_,applyTo⟩ := IU11122.agreement_random_product agree embedding
  obtain ⟨rfl,rfl,rfl,rfl⟩ := fair_unique old.complete fair
  exact (applyTo A G gen).1

theorem middle_with_agreement (V : ZFCModel.{0}) [Countable V.obj]
    (agree : IU11122.RealAgreement V)
    (embedding : IU11122.UniversallyNullEmbedding V V.omegaOne) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W V.omegaOne,
      Prepared R ∧ R.old V.omegaOne = W.omegaOne ∧ IU11122.RealAgreement W ∧
        ∃ i b μ p d ρ X Y, RichPair R i b μ p d ρ X Y ∧
          PairGeometry W i b μ d (R.old V.omegaOne) X Y ∧ MiddlePositive W i b μ := by
  have big : ¬ V.AtMost V.omegaOne V.omega :=
    smaller V.laws.omegaOne_spec.1 V.laws.omegaOne_spec.2.1
  obtain ⟨_,_,_,_,_,_,old,A,G,gen,cnt,prep,i,b,μ,p,d,ρ,_,_,pair⟩ := rich_product V _ big
  exact ⟨_,cnt,_,prep,(random_aleph old A gen).1,preserve_same_product old A gen agree embedding,
    i,b,μ,p,d,ρ,_,_,pair,pair_geometry pair.1 pair.2.2.2.1,middle_positive pair⟩

end
end IU11121.Spectra.FreshRows
