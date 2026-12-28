import IU11121RowsLabelDensity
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


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

theorem label_renewal [Countable V.obj] (d : MeasuredIteration V Z J)
    (mi : V.mem i J) (P : Presentation (d.stages i).forcing) (alph : StemAlphabet V A)
    (cal : StageCalibration P κ (d.stages i).carrier (d.stages i).relation x y)
    (hp : d.order.valid p) (dp : Dom V.toSets p i) (pr : Forcing.Prefix V.toSets p i u)
    (dense : DenseBelow d.order p D) (mj : V.mem j V.omega)
    (can : CoordinateReady P κ u x y (d.stages i).carrier (V.app p i) j) :
    ∃ q T X, Forcing.Refines d.order q p ∧ Forcing.Prefix V.toSets q i u ∧
      CoordinateMove P κ u x y (d.stages i).carrier (V.app p i) (V.app q i) j ∧
      TaggedColumn V P.carrier i D T ∧ DenseBelow d.order p X ∧
      ∀ w, V.mem w X → ∀ v, Forcing.Prefix V.toSets w i v →
        BranchTable P κ A D v x y (V.app q i) T := by
  obtain ⟨q,qp,pq,mov,B,den,each⟩ := coordinate_renewal d mi P cal hp dp pr dense mj can
  obtain ⟨T,tag⟩ := tagged_column V P.carrier i D
  obtain ⟨U,col⟩ := projected_column d mi P (fun _ m => (dense.1 _ m).1)
  obtain ⟨R,dr,rd⟩ := label_density P (J:=J) (q:=V.app q i) (κ:=κ)
    (fun _ m => (dense.1 _ m).1.1.1) alph (fun _ g => (cal _ g).1) tag col den (by
      intro v mv
      obtain ⟨S,H,sub,_,proj,loc⟩ := each _ mv
      exact ⟨S,H,sub,proj,loc⟩)
  obtain ⟨X,dx,get⟩ := lift_dense_prefix d mi pr dr
  refine ⟨q,T,X,qp,pq,mov,tag,dx,?_⟩
  intro w mw v pv
  obtain ⟨t,pt,mt⟩ := get _ mw
  obtain rfl := unique_prefix V.laws pt pv
  exact rd _ mt

end
end IU11121.Spectra.FreshRows
