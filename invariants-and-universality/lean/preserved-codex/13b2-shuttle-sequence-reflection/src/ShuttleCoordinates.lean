import ShuttleRequests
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def slotLaw (V : ZFCModel.{0}) (A f Q₀ R₀ : V.obj) :=
  ∀ p, V.mem p A → V.mem p R₀ → ∀ t, rootSlot V (V.app f Q₀) (V.app f p) t ↔ rootSlot V Q₀ p t

theorem candidates_list (c : Collapse V H A U f forms)
    (k : slotLaw V A f Q₀ R₀) (j : V.mem R₀ A)
    (G : Set V.obj) (x y : V.obj) :
    rootValue V (V.app f Q₀) (V.app f R₀) (ownFilter V A f (segment V G R₀)) x y ↔
    ∃ p ∈ segment V G R₀, V.mem p A ∧ listed V Q₀ p x y := by
  rw [value_iff]
  constructor
  · rintro ⟨_,⟨⟨p,l,m,rfl⟩,_⟩,b,a,v,d⟩
    exact ⟨p,m,l,b,a,(k _ l m.2 _).mp v,d⟩
  rintro ⟨p,m,l,b,a,v,d⟩
  exact ⟨_,⟨(own_iff c l).mpr m,(c.reflects l j).mpr m.2⟩,b,a,(k _ l m.2 _).mpr v,d⟩

theorem primary_agreement [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (W : Stock V)
    (c : Collapse V H A U f forms) (h : V.isTrans H)
    (a : ownApp ∈ forms) (k : slotLaw V A f Q₀ R₀) (j : V.mem R₀ A)
    (closed : ∀ p, V.mem p A → V.mem p R₀ → ∀ t, rootSlot V Q₀ p t → V.mem t A)
    (d : domainMap V Q₀ R₀ w) (t : V.mem w A)
    (g : Generic (internalOrder (cut_order s.it.orderOn s.right)) (segment V G R₀))
    (b : Hits V R₀ L A (segment V G R₀)) (x₀ : V.mem x A) (u : V.mem x (C V)) :
    (∀ y, rootValue V (V.app f Q₀) (V.app f R₀) (ownFilter V A f (segment V G R₀)) x y ↔
      rootValue V Q₀ R₀ G x y) ∧
    ∃ y, V.mem y (C V) ∧ V.mem y A ∧ rootValue V Q₀ R₀ G x y := by
  obtain ⟨p,r,v,l⟩ := b _ (app_down c h a d.1 t x₀ u) (domain_dense s m W d u)
  obtain ⟨_,y,z⟩ := (d.2 _ u _).mp l
  obtain ⟨G',g',e⟩ := extend_cut s.it s.next s.right g
  have pass (y) : rootValue V Q₀ R₀ G' x y ↔ rootValue V Q₀ R₀ G x y := by
    unfold rootValue
    rw [e]
  obtain ⟨y',b',_,unique⟩ := root_total s m g' u
  have p₀ := (value_iff _ _ _ _ _ _).mpr ⟨p,r,z⟩
  have eq := unique y ((pass _).mpr p₀)
  constructor
  · intro i
    rw [candidates_list c k j]
    constructor
    · rintro ⟨q,n,_,a'⟩
      exact (value_iff _ _ _ _ _ _).mpr ⟨q,n,a'⟩
    intro i₀
    rw [(unique i ((pass _).mpr i₀)).trans eq.symm]
    exact ⟨p,r,v,z⟩
  refine ⟨y,eq.symm ▸ b',?_,p₀⟩
  obtain ⟨o,q,o',e'⟩ := z
  have o₀ := (c.unpack (closed p v r.2 _ o')).1
  have ok := (root_table s m W).2.1 _ _ r.2 o'
  obtain ⟨u₀,_,_,v₀,_,_,l₀⟩ := split_triple W ok
  obtain rfl := (ordered_inj (M := V) l₀).1
  obtain ⟨_,_,_,m₀⟩ := asMap v₀
  obtain ⟨_,d₀,t₀⟩ := m₀.1 _ e'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) t₀
  exact app_down c h a m₀ o₀ x₀ d₀

end IU13B2.Dyadic.InternalTree.Loom
