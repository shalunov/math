import IU11121RowsChainCondition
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

variable {L₀ L₁ Y₀ Y₁ : V.obj}

theorem SmallAntichains.separated (small : SmallAntichains P)
    {test : V.obj → V.obj → Prop} (rel : V.Rel T P.carrier R test)
    (total : ∀ i, V.mem i T → ∃ r, V.mem r P.carrier ∧ test i r)
    (apart : ∀ i j r s t, V.mem i T → V.mem j T → test i r → test j s →
      Forcing.Refines O t r → Forcing.Refines O t s → i = j) :
    V.AtMost T V.omegaOne := by
  obtain ⟨f,mf,e⟩ := select rel total
  obtain ⟨H,h⟩ := V.cut P.carrier (push T (V.env f))
    (fun z => ∃ i, V.mem i (z 1) ∧ V.atPair (z 2) i (z 0)) (by sets16410)
  have sub : V.sub H P.carrier := fun _ m => ((h _).mp m).1
  have val (i) (mi : V.mem i T) := (P.valid _).mp (mf.2 _ mi).1
  have inc (i) (mi : V.mem i T) : V.mem (V.app f i) H :=
    (h _).mpr ⟨(mf.2 _ mi).1,i,mi,(mf.2 _ mi).2⟩
  refine ZFCModel.trans (show V.AtMost T H from ⟨f,⟨mf.1,fun _ m =>
    ⟨inc _ m,(mf.2 _ m).2⟩⟩,?_⟩) (small H sub ?_)
  · intro i j mi mj eq
    exact apart _ _ _ _ _ mi mj (e _ mi) (e _ mj) (Forcing.self (val _ mi))
      (by rw [eq];exact Forcing.self (val _ mj))
  intro r s t mr ms tr ts
  obtain ⟨i,mi,k⟩ := ((h _).mp mr).2
  obtain ⟨j,mj,l⟩ := ((h _).mp ms).2
  change V.atPair f i r at k
  change V.atPair f j s at l
  have u := (P.edge _ _).mp tr
  have v := (P.edge _ _).mp ts
  rw [← map_at mf k] at u
  rw [← map_at mf l] at v
  obtain rfl := apart _ _ _ _ _ mi mj (e _ mi) (e _ mj) u v
  exact (map_at mf k).symm.trans (map_at mf l)

end
end IU11121.Spectra.FreshRows
