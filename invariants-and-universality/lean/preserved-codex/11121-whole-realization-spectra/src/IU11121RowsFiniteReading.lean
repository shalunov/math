import IU11121RowsValueRequirements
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

structure FiniteReading (P : Presentation O) (K p τ q B : V.obj) : Prop where
  root : Forcing.Refines O q p
  total : NamesMap P p τ K
  rows : V.Map B V.omega (V.power P.carrier)
  labels : ∀ n, V.mem n V.omega → ∀ w, V.mem w (V.app B n) →
    ∃ y, V.mem y K ∧ Possible V P.carrier P.edges p τ n y w
  finite : ∀ n, V.mem n V.omega → FiniteSet V (V.app B n)
  pred : ∀ n, V.mem n V.omega → PredenseBelow O q (V.app B n)

theorem finite_reading [Countable V.obj] (P : Presentation O) (dec : FiniteDecisions P)
    (g₀ : Generic O G₀)
    (m : (extension P g₀).Map (g₀.name τ) (extension P g₀).omega (check P g₀ K)) :
    ∃ p q B, q ∈ G₀ ∧ FiniteReading P K p τ q B := by
  rw [← (ground_change P g₀).omega] at m
  obtain ⟨p,pg,t⟩ := map_condition P g₀ m
  obtain ⟨X,mx,h⟩ := value_requirements P K p τ
  obtain ⟨q,qg,qp,B,mb,ev⟩ := dec.met P g₀ pg mx
    (fun n mn => t.requirements mn (h n mn))
  exact ⟨p,q,B,qg,qp,t,mb,fun n mn w mw => (h n mn w).mp ((ev n mn).1 _ mw),
    fun n mn => (ev n mn).2.1,fun n mn => (ev n mn).2.2⟩

theorem FiniteReading.evaluate (rd : FiniteReading P K p τ q B)
    (g₀ : Generic O G₀) (qg : q ∈ G₀) (mn : V.mem n V.omega) :
    ∃ w ∈ G₀, V.mem w (V.app B n) ∧ ∃ y, V.mem y K ∧
      Possible V P.carrier P.edges p τ n y w ∧
      (extension P g₀).app (g₀.name τ) (check P g₀ n) = check P g₀ y := by
  have pg := g₀.weaker _ qg _ rd.root
  obtain ⟨w,wg,mw⟩ := predense_hit P g₀ qg (rd.pred _ mn)
  obtain ⟨y,my,k⟩ := rd.labels _ mn _ mw
  exact ⟨w,wg,mw,y,my,k,map_at (rd.total _ g₀ pg)
    ((possible_truth P g₀ pg).mp ⟨w,wg,k⟩)⟩

end
end IU11121.Spectra.FreshRows
