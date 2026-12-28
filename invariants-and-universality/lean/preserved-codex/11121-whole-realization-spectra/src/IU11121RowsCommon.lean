import IU11121RowsRealizes
import IU11121RowsGround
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


theorem common_seed_model (h : ConZFC) :
    ∃ H C : ZFCModel.{0}, H.GCH ∧ Nonempty (RandomOver H C H.omegaTwo) ∧
      C.Equinum (C.power C.omega) C.omegaTwo ∧
      ∃ i b l, Leb C.toSets i b l ∧
        (∀ y c p d Q, Standard C.toSets i b y c → Product C.toSets i b y c p d →
          Kernel C.toSets i b y c Q → ∃ f, Realizes C.toSets i b y p d l Q f) ∧
        CommonSeed C.toSets i b l := by
  obtain ⟨H,_,gch,C,_,R,_,_,two,eq,i,b,l,_,_,_,_,_,_,_,_,_,pair,_,_,_,_,tr⟩ :=
    continuum_and_trace h
  have cw : H.InfiniteCard H.omegaOne := ⟨H.laws.omegaOne_spec.1,.inr H.laws.omegaOne_spec.2.1⟩
  have nw : C.Next C.omegaOne (R.old H.omegaTwo) := by rw [two];exact C.laws.omegaTwo_spec
  rw [← two] at tr
  obtain ⟨seed,realizes⟩ := realizes_every_kernel cw H.laws.omegaTwo_spec nw pair tr
  exact ⟨H,C,gch,⟨R⟩,eq,i,b,l,pair.1.1,realizes,seed⟩

end
end IU11121.Spectra.FreshRows
