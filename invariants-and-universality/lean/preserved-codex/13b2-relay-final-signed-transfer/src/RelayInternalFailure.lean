import RelayInternalEvery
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

theorem InnerHull.sentence (h : InnerHull V l X A U f)
    (θ : SilverLanguage.Sentence) (m : silverSentence θ ∈ l) :
    sectionHolds V U θ ↔ silverHolds V θ := by
  have i := h.sat m (r₀ := V.env V.omega) (fun _ => h.c.hull.nat)
  exact (sectionHolds_iff θ _).symm.trans (i.trans (silver_iff θ _))

theorem SampleExtension.parameter (h : SampleExtension M l forms X A U f B Y G)
    (i : V.mem x A) : V.mem (sampleName V B f x) Y :=
  (h.domain _).mpr ⟨x,i,rfl⟩

theorem SampleExtension.missing (h : SampleExtension M l forms X A U f B Y G)
    (θ : SilverLanguage.Formula (Fin 2)) (m : silverReversed θ ∈ forms)
    (i : V.mem x A) (j : p ∈ G)
    (bad : ∀ w, ¬ canOffer V (silverReversed θ) M.edges x p w) :
    ∀ z, ¬ sectionAt V Y θ ⟨_,h.parameter i⟩ z := by
  rintro ⟨z,n⟩ b
  obtain ⟨w,k,rfl⟩ := (h.domain _).mp n
  have t (a) : V.mem (Arg V w x x a) A := by
    rcases a with _|(_|_) <;> first | exact i | exact k
  have e := (sectionAt_iff θ ⟨_,h.parameter i⟩ ⟨_,n⟩
    (sampleName V B f ∘ Arg V w x x) rfl rfl).mpr b
  obtain ⟨q,r,u⟩ := (h.truth _ m _ t).mpr e
  obtain ⟨v,_,d,q₀⟩ := h.elect.localF.directed _ j _ r
  exact bad w ⟨v,d,lower_vote M ((M.edge _ _).mp q₀) u⟩

theorem internal_failure (M : Presentation O) (θ : SilverLanguage.Formula (Fin 2))
    (good : silverHolds V (silverEvery θ))
    (bad : ¬ supplies V (silverReversed θ) M.carrier M.edges)
    (l forms : List Formula) (m : Count V S) (params : List V.obj) :
    ∃ X A U f B Y G x p,
      SampleExtension M (silverSentence (silverEvery θ) :: l) (silverReversed θ :: forms)
        X A U f B Y G ∧
      V.sub S A ∧ (∀ z ∈ params, V.mem z A) ∧ V.mem x A ∧ p ∈ G ∧
      V.app f p ∈ ownFilter V A f G ∧ sectionHolds V U (silverEvery θ) ∧
      (∃ i, ∀ z, ¬ sectionAt V Y θ ⟨sampleName V B f x,i⟩ z) ∧
      ¬ sectionHolds V Y (silverEvery θ) := by
  obtain ⟨x,p,v,d,_⟩ := missing_parameter M θ bad
  obtain ⟨X,A,U,f,B,Y,G,h,b,s,t⟩ := sample_extension M
    (silverSentence (silverEvery θ) :: l) (silverReversed θ :: forms) v m (x :: params)
  have i := t x (by simp)
  have z := h.missing θ (by simp) i b d
  exact ⟨X,A,U,f,B,Y,G,x,p,h,s,fun _ k => t _ (List.mem_cons_of_mem _ k),i,b,
    (own_iff h.hull.c (h.elect.localF.inside _ b).1).mpr b,
    (h.hull.sentence _ (by simp)).mpr good,⟨h.parameter i,z⟩,fun u => by
      obtain ⟨a,r⟩ := (section_every _ _ _).mp u ⟨_,h.parameter i⟩
      exact z a r⟩

end IU13B2.Dyadic.InternalTree.Loom
