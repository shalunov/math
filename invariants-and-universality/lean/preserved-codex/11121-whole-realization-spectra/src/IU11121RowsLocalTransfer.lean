import IU11121RowsSectionThinning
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

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

variable {Z' b' c' g' μ' : W.obj}

theorem Neighborhood.least (nb : Neighborhood V Z S K U) (sz : V.sub S Z)
    (sub : V.sub S A) (ctl : Controls V Z A K) : V.sub U A := by
  intro t mt
  obtain ⟨m,x,mx,eq⟩ := (nb _).mp mt
  exact (ctl _ _ (sz _ mx) m eq).mp (sub _ mx)

theorem Neighborhood.field (nb : Neighborhood V Z S K U) (law : Data V J Z b c g μ)
    (sz : V.sub S Z) (fin : FiniteSubset V.toSets K J) : V.mem U c :=
  (law.led.1 _).mpr ⟨fun _ m => ((nb _).mp m).1,_,fin,(nb.control sz).2⟩

theorem BaseChange.local_lower (h : BaseChange V W ι)
    (P : Data V J Z b c g μ) (Q : Data W (ι J) Z' b' c' g' μ')
    (ms : V.mem S b) (ma : W.mem A₁ c') (sub : W.sub (ι S) A₁) :
    W.sub (ι (V.app μ S)) (W.app μ' A₁) := by
  obtain ⟨_,L,fin,ctl⟩ := (Q.led.1 _).mp ma
  obtain ⟨K,kj,rfl⟩ := h.finite_sub fin.1 fin.2
  have fk : FiniteSubset V.toSets K J := ⟨kj,h.reflect_finite fin.2⟩
  have sz := P.sub ms
  have sz' := h.bit_space P.alg.1 Q.alg.1 sz
  obtain ⟨U,nb⟩ := neighborhood V Z S K
  obtain ⟨D,nd⟩ := neighborhood W Z' (ι S) (ι K)
  have sd := (h.sub _ _).mpr
    (P.mono ms (P.field (nb.field P sz fk)) (nb.control sz).1)
  rw [← h.neighborhood_measure P Q sz fk nb nd] at sd
  exact join_sub (V:=W) sd
    (Q.mono (Q.field (nd.field Q sz' fin)) (Q.field ma) (nd.least sz' sub ctl))

theorem ProductClosure.contains (cl : ProductClosure V J Z S A) (sz : V.sub S Z) :
    V.sub S A := fun w m => (cl _).mpr ⟨sz _ m,fun _ _ => ⟨w,m,fun _ _ => rfl⟩⟩

theorem BaseChange.clamp (h : BaseChange V W ι)
    (mx : V.Map x J V.two) (my : V.Map y J V.two) (mz : V.Map z J V.two)
    (cl : Clamp V J H x y z) : Clamp W (ι J) (ι H) (ι x) (ι y) (ι z) := by
  intro t mt
  obtain ⟨i,mi,rfl⟩ := (h.members _ _).mp mt
  rw [h.app mx mi,h.app my mi,h.app mz mi,h.mem]
  exact ⟨fun m => congrArg ι ((cl _ mi).1 m),fun m => congrArg ι ((cl _ mi).2 m)⟩

end
end IU11121.Spectra.FreshRows
