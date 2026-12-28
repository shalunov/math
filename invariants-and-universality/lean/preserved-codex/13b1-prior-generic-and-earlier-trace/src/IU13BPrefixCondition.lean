import IU13BPrefixChoose

namespace IU13B1.Causal
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable {N : V.obj} {α γ Λ : V.obj} {φ₀ ψ₀ : Formula}

open IU11121.Forcing.Syntax
variable {F' o' i' j' v' d' E₀ K₀ : V.obj}

variable {W' K' : V.obj}


theorem ChosenAt.legal (sys : System V P L T D φ ψ) (h : V.mem t V.omegaOne)
    (a' : ChosenAt V φ P L T D E W f j d K p t q) : V.mem q P ∧ early V q t := by
  obtain ⟨B,s,m,l,_⟩ := a'
  have small := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ h
  have r : early V q t := by
    rintro i ⟨_,k⟩
    exact s _ (pair_domain m k).1
  refine ⟨from_blank sys.iter ⟨?_,?_,t,V.laws.omegaTwo_spec.1.1.1 _ small,below_one h,r⟩ ?_,r⟩
  · intro z hz
    obtain ⟨x,u,k⟩ := m.1 _ hz
    exact ⟨_,_,k⟩
  · intro i v w a b
    exact (map_at m a).symm.trans (map_at m b)
  intro x y a
  obtain ⟨_,_,_,_,_,_,_,q'⟩ := l _ (pair_domain m a).1
  rw [←map_at m a]
  exact q'.row sys

theorem ChosenAt.support (a' : ChosenAt V φ P L T D E W f j d K p t q)
    (h : V.atPair q m w) : TaskAt V φ P L T D V.omega V.empty E W f j d K p m w := by
  obtain ⟨B,_,l,u,_⟩ := a'
  rw [←map_at l h]
  exact u _ (pair_domain l h).1

include w₀ in
theorem recover_ticket [Countable V.obj] (sys : System V P L T D φ ψ)
    (o : V.Ordinal d) (space : V.Product d A K) (shape : Hulls.Packet V A d p)
    (a' : ChosenAt V φ P L T D M.carrier W f j d K p t q)
    (hi : V.mem i W) (l : V.atPair p i u) :
    ∃ w, V.atPair q (V.app j i) w ∧ Ticket V φ P L T D V.omega V.empty M.carrier W f j d K
      i (V.app j i) (V.app f u) w := by
  have k := (w₀.spine.onto.1.2 _ hi)
  have m := w₀.main.collapse.maps.1
  have b' := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ w₀.spine.short
  obtain ⟨v₀,r⟩ := ticket sys (V.laws.omegaTwo_spec.1.1.1 _ b' _ k.1)
    o m space M.carrier W j i (V.app f u)
  obtain ⟨B,_,y,task,r'⟩ := a'
  have g := r' _ _ k.1 ⟨_,_,_,hi,k.2,l,(m.2 _ (shape.location _ _ l).2.2).2,r⟩
  obtain ⟨i₀,x,y',b₀,h₀,x₀,u₀,z⟩ := task _ g
  obtain rfl := w₀.spine.inj _ _ b₀ hi (map_at w₀.spine.onto.1 h₀)
  obtain rfl := shape.single _ _ _ x₀ l
  rw [←map_at m u₀] at z
  exact ⟨_,(y.2 _ g).2,z⟩

end IU13B1.Causal
