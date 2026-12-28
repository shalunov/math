import RelayRangeClub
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

open IU13B1.Reflection
variable {sys : System V P L T D₀ φ ψ}
    {M₁ : Presentation (internalOrder sys.iter.orderOn)} {g₁ : Generic (internalOrder sys.iter.orderOn) G}
    {D₁ : (extension M₁ g₁).obj}

theorem ActualRows.finish_stage [Countable V.obj]
    (t : ActualRows sys M₁ g₁ R Y D₁) (hc : CH V) (d : Grid V π)
    {A F : (extension M₁ g₁).obj} (h₀ : probeStage sys M₁ g₁ A F a π)
    (h₁ : ∀ mode β, transfer (classifies mode β) (extension M₁ g₁) D₁
      ((checkInclusion M₁ g₁).j π) A ((checkInclusion M₁ g₁).j a))
    (h₂ : let E := extension M₁ g₁
          let v := checkInclusion M₁ g₁
          ∀ x, E.mem x (E.app D₁ (v.j a)) → ∃ b, E.mem b (v.j a) ∧ E.mem x (E.app D₁ b)) :
    mountedSigns (extension M₁ g₁) A := by
  obtain ⟨Q,R',s,_,j,w,_,_,_,B,_,rel,_,vert,_,k,_,_,P',L',S,K',φ',ψ',sys',
    Q',R'',s',⟨_,_,_,_,mount⟩,J,U,i,o,_,c',τ,p,r,q,trace,read,gr⟩ := h₀
  let K := s.world g₁
  let e := checkInclusion s.site (s.before g₁)
  let v := checkInclusion M₁ g₁
  have : Countable K.obj := extension_countable s.site (s.before g₁)
  have signs := trace_signs sys' c' i o s' mount (Cross.graph _) trace read vert gr
  have eq := t.at_cut hc s.here s.left s.site (s.before g₁) j w
  have init : K.mem K.empty (C K) := digit_is_real K.laws.infinity.1.1
  have hit := (j.mem _ _).mpr init
  rw [←eq] at hit
  obtain ⟨x,m,_⟩ := h₂ _ hit
  exact transfer_signs h₁ ⟨⟨x,m⟩,h₂⟩ j B eq ⟨e.j π,grid_up d e,w π⟩ rel.2 signs

theorem final_signs [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (hc : CH V) (h : probeReflection sys M g) :
    let E := extension M g
    ∀ A, ContinuousTests E A → vertical E A → mountedSigns E A := by
  intro E A tests vert
  obtain ⟨R,Y,D,t⟩ := actual_rows sys M g
  obtain ⟨π,F,d,_,B,c,_,_,probe⟩ := h A tests vert _ (whole V)
  obtain ⟨a,m,u,l,k⟩ := t.choose_stage hc d c A
  exact t.finish_stage hc d (probe a m u) l k

end IU13B2.Dyadic.InternalTree.Loom
