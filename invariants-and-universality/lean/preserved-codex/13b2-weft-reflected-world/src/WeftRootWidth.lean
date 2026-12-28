import WeftAllTests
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

theorem root_columns (V : ZFCModel.{0}) (Q₀ R₀ x : V.obj) :
    ∃ F, V.Rel (C V) R₀ F (fun y p => ∃ v, V.atPair p V.empty v ∧ rootLabel V Q₀ v x y) := by
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R₀
  obtain ⟨_,h,l⟩ := Read.evaluate t Q₀
  have edge (p v) (w : V.mem p R₀) (d : V.atPair p V.empty v) :
      V.atPair h v (interpret V Q₀ v) := by
    have z := (Fragment.components t (t _ (t _ i _ w) _ d)).2
    have q : V.app h v = interpret V Q₀ v := (interprets V Q₀ v).choose_spec _ _ _ l z
    exact q ▸ (l.map.2 _ z).2
  obtain ⟨F,k⟩ := V.relate (C V) R₀ (push V.empty (push h (V.env x)))
    (fun s => ∃ v z b a, V.atPair (s 1) (s 2) v ∧ V.atPair (s 3) v z ∧
      z = V.ordered b a ∧ V.atPair b (s 4) (s 0)) (by int16410)
  refine ⟨F,k.1,?_⟩
  intro y p m w
  apply (k.2 _ _ m w).trans
  constructor
  · rintro ⟨v,z,b,a,d,j,q,u⟩
    exact ⟨v,d,b,a,(map_at l.map (edge p v w d)).symm.trans ((map_at l.map j).trans q),u⟩
  rintro ⟨v,d,b,a,q,u⟩
  exact ⟨v,_,b,a,d,edge p v w d,q,u⟩

theorem first_width [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) : V.AtMost (C V) R₀ := by
  have i := blank_at s.it s.right
  obtain ⟨_,g,h⟩ := generate (internalOrder s.it.orderOn) (blank s.it)
  obtain ⟨B,c,t⟩ := free_prefix s m g ⟨h,i⟩
  obtain ⟨x,b,w⟩ : ∃ x, V.mem x (C V) ∧ ¬V.mem x B := by
    by_contra! q
    exact uncountable_reals V (trans (sub_bound q) c)
  obtain ⟨_,r⟩ := root_columns V Q₀ R₀ x
  apply disjoint_codes r
  · intro y a
    obtain ⟨_,_,j,_,l,u⟩ := t x y b w a
    exact ⟨_,j,_,l,u⟩
  intro y z p _ _ a u v
  obtain ⟨_,k,e⟩ := generate (internalOrder s.it.orderOn) ((s.right _).mp a).1
  obtain ⟨_,_,_,o⟩ := root_total s m k b
  exact (o _ ⟨p,⟨e,a⟩,u⟩).trans (o _ ⟨p,⟨e,a⟩,v⟩).symm

end IU13B2.Dyadic.InternalTree.Loom
