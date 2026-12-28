import IU11121RowsCarlson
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


/-- The entire Carlson row, including the common seed and the countably generated
extensions, on the same extension of a GCH ground. -/
theorem third_model (h : ConZFC) :
    ∃ H C : ZFCModel.{0}, H.GCH ∧ Nonempty (RandomOver H C H.omegaTwo) ∧
      C.Equinum (C.power C.omega) C.omegaTwo ∧ ∃ i b l, Third C.toSets i b l := by
  obtain ⟨H,_,gch,C,_,R,prep,one,two,eq,i,b,l,p,d,ρ,X,Y,rich,lb,real,miss,seed⟩ :=
    large_random_realization h
  exact ⟨H,C,gch,⟨R⟩,eq,i,b,l,lb,carlson_extensions R prep gch one two rich,
    real,miss,seed⟩

end
end IU11121.Spectra.FreshRows
