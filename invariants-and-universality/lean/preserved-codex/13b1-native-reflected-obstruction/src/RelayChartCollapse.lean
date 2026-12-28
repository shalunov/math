import RelayChartMatrix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem sigmaScene.collapse {P : act V} (h : sigmaScene V P) (d₁ : Grid V π) :
    realMatrix V (P π) := by
  obtain ⟨n,W,h,e⟩ := h
  obtain ⟨m,Z,k,b⟩ := h (fun i => i+n) (fun i => i.val)
  obtain ⟨J,j⟩ := ontoChart.exists_maps d₁ n
  obtain ⟨K,l⟩ := ontoChart.exists_maps d₁ m
  refine ⟨fun s u v => Z π (tack s (fun i => V.app (J i) u)) (fun i => V.app (K i) v),?_,?_⟩
  · intro F p f g a c
    obtain ⟨F₀,p₀,u⟩ := tack_chart j p a
    obtain ⟨F₁,p₁,v⟩ := tack_chart l p₀ c
    apply ((k (fun i => i+m) (fun i => i.val)).shows π d₁ F₁ p₁).agree
    intro t r
    rw [v _ r,u _ r,tack_back,tack_front]
  intro s
  rw [e]
  have eq (y : Fin n → V.obj) :
      W π s y ↔ ∀ w, realBlock V w → Z π (tack s y) w := by
    have a := b π (tack s y)
    dsimp only at a
    rw [tack_back,tack_front] at a
    exact a
  constructor
  · rintro ⟨y,r,a⟩
    obtain ⟨u,u₁,h₁⟩ := j.2 y r
    refine ⟨u,u₁,?_⟩
    intro v v₁
    rw [h₁]
    exact (eq y).mp a _ fun i => ((l.1 i).1.2 _ v₁).1
  rintro ⟨u,r,a⟩
  refine ⟨fun i => V.app (J i) u,fun i => ((j.1 i).1.2 _ r).1,(eq _).mpr ?_⟩
  intro y t
  obtain ⟨v,v₁,h₁⟩ := l.2 y t
  rw [← h₁]
  exact a _ v₁

end IU13B2.Dyadic.InternalTree.Loom
