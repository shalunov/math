import RelayShelfTest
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

def siftedStage (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    (A F : (extension M g).obj) (a π : V.obj) :=
  ∃ Q R, ∃ s : Cross.Stage V P L T D₀ Q R a, (∃ X Y U S, Mounted s X Y U S) ∧
    let K := s.world g
    let E := extension M g
    let e := checkInclusion s.site (s.before g)
    ∃ j : Inclusion K E,
      (∀ x, j.j (e.j x) = (checkInclusion M g).j x) ∧
      CH K ∧ j.j K.omegaOne = E.omegaOne ∧ j.j K.omegaTwo = E.omegaTwo ∧
      ∃ B f, K.Rel (C K) (C K) B (fun x y => E.atPair A (j.j x) (j.j y)) ∧
        reflectedList j (e.j π) B f A F ∧ vertical K B ∧
        ∃ D k, constraints K D ∧ K.Map k (C K) D ∧
          ∃ P' L' S K' φ' ψ', ∃ sys' : System K P' L' S K' φ' ψ',
            ∃ Q' R', ∃ s' : Cross.Stage K P' L' S K' Q' R' K.empty,
              (∃ N' Y' U' S', Mounted s' N' Y' U' S') ∧
              ∃ J U, K.mem J K.omegaOne ∧ K.mem K.empty J ∧ Count K J ∧
                ∃ c : Cut K P' J U, let N := Cross.graph (cut_order sys'.iter.orderOn c)
                ∃ τ q, filteredTests sys' c N Q' R' B k τ q

theorem sifted_stage [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (M : Presentation (internalOrder sys.iter.orderOn)) (g : Generic (internalOrder sys.iter.orderOn) G)
    {A F : (extension M g).obj} (h₀ : probeStage sys M g A F a π) : siftedStage sys M g A F a π := by
  obtain ⟨Q,R,s,m,j,w,ch,h,h',B,f,v,c,b,D,k,u,t,P',L',S,K',φ',ψ',sys',Q',R',s',m',d⟩ := h₀
  have : Countable (s.world g).obj := extension_countable s.site (s.before g)
  obtain ⟨N₁,Y₂,U₂,S₂,n⟩ := m'
  obtain ⟨J,U,i,o,i',c',τ,p,r,q,h₂,t',k'⟩ := d
  exact ⟨Q,R,s,m,j,w,ch,h,h',B,f,v,c,b,D,k,u,t,P',L',S,K',φ',ψ',sys',Q',R',s',
    ⟨N₁,Y₂,U₂,S₂,n⟩,J,U,i,o,i',c',τ,q,
    stage_tests sys' c' i o s' n (Cross.graph _) h₂ t' b k'⟩

end IU13B2.Dyadic.InternalTree.Loom
