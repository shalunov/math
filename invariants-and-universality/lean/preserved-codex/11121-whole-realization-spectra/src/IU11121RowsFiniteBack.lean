import IU11121RowsProjectedDensity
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

theorem BaseChange.reflect_finite (bc : BaseChange V W ι) (fa : FiniteSet W (ι a)) :
    FiniteSet V a := by
  obtain ⟨n,mn,u⟩ := fa
  have fin : FiniteSet W (ι a) := ⟨n,mn,u⟩
  obtain ⟨k,mk,rfl⟩ := bc.naturals mn
  obtain ⟨f,mf,inj,onto⟩ := u
  obtain ⟨g,mg,rfl⟩ := bc.finite_map fin mf
  refine ⟨k,mk,g,mg,?_,?_⟩
  · intro x y mx my e
    exact bc.inject (inj _ _ ((bc.mem _ _).mpr mx) ((bc.mem _ _).mpr my)
      ((bc.app mg mx).trans ((congrArg ι e).trans (bc.app mg my).symm)))
  intro y my
  obtain ⟨u,mu,h⟩ := onto _ ((bc.mem _ _).mpr my)
  obtain ⟨x,mx,rfl⟩ := (bc.members _ _).mp mu
  exact ⟨x,mx,bc.inject ((bc.app mg mx).symm.trans h)⟩

theorem finite_cover_by_map (mf : V.Map f A B) (fin : FiniteSet V A) :
    ∃ U, V.sub U B ∧ FiniteSet V U ∧ ∀ x, V.mem x A → V.mem (V.app f x) U := by
  obtain ⟨U,rd⟩ := V.cut B (push A (V.env f))
    (fun z => ∃ x, V.mem x (z 1) ∧ V.atPair (z 2) x (z 0)) (by sets16410)
  refine ⟨U,fun _ m => ((rd _).mp m).1,finite_of_bound ?_ fin,fun _ m =>
    (rd _).mpr ⟨(mf.2 _ m).1,_,m,(mf.2 _ m).2⟩⟩
  apply image_small mf (V.refl_bound _)
  intro y my
  obtain ⟨x,mx,h⟩ := ((rd _).mp my).2
  exact ⟨x,mx,map_at mf h⟩

end
end IU11121.Spectra.FreshRows
