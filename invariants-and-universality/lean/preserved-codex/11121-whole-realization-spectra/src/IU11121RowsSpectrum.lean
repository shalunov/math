import IU11121RowsAtom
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


theorem middle_spectrum_from_agreement (V : ZFCModel.{0}) [Countable V.obj]
    (agree : IU11122.RealAgreement V) :
    ∃ W : ZFCModel.{0}, Countable W.obj ∧ ∃ R : RandomOver V W V.omegaOne,
      Prepared R ∧ R.old V.omegaOne = W.omegaOne ∧ IU11122.RealAgreement W ∧
        ∃ i b μ p d ρ X Y, RichPair R i b μ p d ρ X Y ∧
          Leb W.toSets i b μ ∧ AllExtensions W.toSets i b μ ∧
          Spectrum W.toSets i b μ (HasAtom W.toSets) ∧
          ForGraphs W.toSets i b μ (HasExtreme W.toSets) := by
  obtain ⟨W,cW,R,prep,omega,ag,i,b,μ,p,d,ρ,X,Y,pair,_,pos⟩ := middle_from_agreement V agree
  have ex := extremes_from_agreement pair.1.1 (law_atomless pair.1) ag
  refine ⟨W,cW,R,prep,omega,ag,i,b,μ,p,d,ρ,X,Y,pair,pair.1.1,extensions_from_extremes pair.1.1 ex,?_,ex⟩
  intro y c w e Q std prod ker
  constructor
  · rintro ⟨_,real⟩
    exact realization_forces_atom pair.1 ag std prod ker real
  intro ae
  obtain ⟨g,_,out⟩ := pos _ _ _ _ _ std prod ker ae
  exact ⟨g,out⟩

end
end IU11121.Spectra.FreshRows
