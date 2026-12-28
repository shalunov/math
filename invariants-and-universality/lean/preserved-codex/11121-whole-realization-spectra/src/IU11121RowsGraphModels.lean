import IU11121RowsNondense
import IU11121RowsCommon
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


theorem large_random_realization (h : ConZFC) :
    ∃ H : ZFCModel.{0}, Countable H.obj ∧ H.GCH ∧ ∃ C : ZFCModel.{0}, Countable C.obj ∧
      ∃ R : RandomOver H C H.omegaTwo, Prepared R ∧
        R.old H.omegaOne = C.omegaOne ∧ R.old H.omegaTwo = C.omegaTwo ∧
        C.Equinum (C.power C.omega) C.omegaTwo ∧
        ∃ i b l p d ρ X Y, RichPair R i b l p d ρ X Y ∧ Leb C.toSets i b l ∧
          (∀ y c w e Q, Standard C.toSets i b y c → Product C.toSets i b y c w e →
            Kernel C.toSets i b y c Q → ∃ f, Realizes C.toSets i b y w e l Q f) ∧
          ¬ ForGraphs C.toSets i b l (HasExtreme C.toSets) ∧ CommonSeed C.toSets i b l := by
  obtain ⟨H,hH,gch,C,hC,R,prep,one,two,eq,i,b,l,p,d,ρ,X,Y,_,_,_,_,pair,_,_,_,_,tr⟩ :=
    continuum_and_trace h
  have cw : H.InfiniteCard H.omegaOne := ⟨H.laws.omegaOne_spec.1,.inr H.laws.omegaOne_spec.2.1⟩
  have nw : C.Next C.omegaOne (R.old H.omegaTwo) := by rw [two];exact C.laws.omegaTwo_spec
  rw [← two] at tr
  obtain ⟨seed,realizes⟩ := realizes_every_kernel cw H.laws.omegaTwo_spec nw pair tr
  exact ⟨H,hH,gch,C,hC,R,prep,one,two,eq,i,b,l,p,d,ρ,X,Y,pair,pair.1.1,realizes,
    diffuse_no_extreme pair.1.1 (law_atomless pair.1) realizes,seed⟩

end
end IU11121.Spectra.FreshRows
