import RelayChoiceGraph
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

def offersOn (s : Cross.Stage V P L T D₀ Q R a) (b : V.obj) (θ : Formula) (ρ : Nat → V.obj) :=
  ∀ {G}, ∀ g : Generic (internalOrder s.it.orderOn) G, b ∈ G →
    ∃ i, permitted V T a (segment V G Q) i ∧
      Formula.holds (s.world g).mem ((s.before g).name ∘ push i ρ) θ

theorem offer_screen [Countable V.obj] (s : Cross.Stage V P L T D₀ Q R a)
    (e : Rise.Restricted V L Q K) (b₀ : V.mem b Q) (θ : Formula) (ρ : Nat → V.obj)
    (h : offersOn s b θ ρ) :
    ∃ U F, Screen V Q K b U ∧ V.Map F U (Rise.Choices V T) ∧
      ∀ t, V.mem t U → choicesFor V K T a θ ρ t (V.app F t) := by
  let M : Presentation (internalOrder (cut_order s.it.orderOn s.left)) := ⟨Q,K,fun _ => Iff.rfl,e⟩
  obtain ⟨_,d⟩ := choices_for_rel V Q K T a θ ρ
  apply select_screen (graph_order M) (fun _ i => ((e _ _).mp i).1) b₀ d
  intro y m l
  obtain ⟨G,g,r⟩ := generate (internalOrder s.it.orderOn) ((s.left _).mp m).1
  have hb := g.weaker _ r _ ⟨g.valid _ r,((s.left _).mp b₀).1,((e _ _).mp l).2.2⟩
  obtain ⟨i,⟨x,u,t⟩,v⟩ := h g hb
  have g' := s.before g
  obtain ⟨z,j,k⟩ := (g'.truth _ _).mp v
  obtain ⟨q,a,l₀,n⟩ := g'.directed _ j _ u
  obtain ⟨p,w,r₁,r₂⟩ := g'.directed _ a y ⟨r,m⟩
  have row := strengthen_t s.it s.here s.left u.2 w.2 (r₁.trans n).2.2 t
  exact ⟨p,i,w.2,(M.edge _ _).mpr r₂,choice_bound row,row,
    (IU11121.Extension.interpret_iff M _ _ (g'.valid _ w)).mpr
      (IU11121.Forcing.monotone _ _ _ k (r₁.trans l₀))⟩

end IU13B2.Dyadic.InternalTree.Loom
