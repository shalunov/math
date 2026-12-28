import IU11121RowsRankCover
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


theorem countable_ordinal_embedding (V : ZFCModel.{0}) :
    IU11122.UniversallyNullEmbedding V V.omegaOne := by
  obtain ⟨S,c,z,F,J,hs,rc,codes⟩ := rank_codes V
  have iz := codes_injective rc.1 codes
  obtain ⟨Z,_,image⟩ := bij_image codes.2.1 iz
    (show V.sub V.omegaOne V.omegaOne from fun _ m => m)
  have mz : V.Map z V.omegaOne Z := ⟨codes.2.1.1,fun a ma =>
    ⟨(image _).mpr ⟨a,ma,rfl⟩,(codes.2.1.2 _ ma).2⟩⟩
  refine ⟨S,c,Z,z,hs,rc,?_,?_,mz,iz⟩
  · intro y my
    obtain ⟨a,ma,rfl⟩ := (image _).mp my
    exact (codes.2.1.2 _ ma).1
  intro μ p na ε _ ne
  obtain ⟨a,t,ma,mt,zt,tail⟩ := rank_tail p codes
  obtain ⟨s,ms,zs,start⟩ := rank_start hs rc p na codes.2.1 ma
  obtain ⟨u,cu⟩ := union_set V s t
  obtain ⟨mu,zu⟩ := null_cup p ms mt zs zt cu
  refine ⟨u,mu,?_,?_⟩
  · intro y my
    obtain ⟨b,mb,rfl⟩ := (image _).mp my
    apply (cu _).mpr
    rcases (one_ord V).2.2 _ _ ma mb with eq|ab|ba
    · exact .inr (tail b mb ((V.mem_succ _ _).mpr (.inr eq)))
    · exact .inr (tail b mb ((V.mem_succ _ _).mpr (.inl ab)))
    exact .inl (start b ba)
  rw [zu]
  exact ⟨fun _ h => (V.laws.empty_spec _ h).elim,Ne.symm ne⟩

theorem middle_from_agreement (V : ZFCModel.{0}) [Countable V.obj]
    (agree : IU11122.RealAgreement V) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W V.omegaOne,
      Prepared R ∧ R.old V.omegaOne = W.omegaOne ∧ IU11122.RealAgreement W ∧
        ∃ i b μ p d ρ X Y, RichPair R i b μ p d ρ X Y ∧
          PairGeometry W i b μ d (R.old V.omegaOne) X Y ∧ MiddlePositive W i b μ :=
  middle_with_agreement V agree (countable_ordinal_embedding V)

end
end IU11121.Spectra.FreshRows
