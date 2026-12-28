import ShuttleVisible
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

theorem pulled_value [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (z : Generic (tripleOrder W) I)
    (d : segment V G R₀ = rootPull V Q₀ R₀ I) (x y : V.obj) :
    let g := factor_first z
    rootValue V Q₀ R₀ G x y ↔ (Ext g).atPair (Dyadic.F g) (ck g x) (ck g y) := by
  intro g
  unfold rootValue
  rw [d,f_bit]
  constructor
  · rintro ⟨p,a,v,b,i,k,c,u⟩
    exact ⟨i,projects z (a.2 _ ⟨v,b,c⟩),u⟩
  rintro ⟨p,⟨q,⟨a,h⟩,k⟩,u⟩
  obtain ⟨r,t,b⟩ := (root_table s m W).1 _ (z.valid _ h)
  exact ⟨r,⟨t,fun _ l => root_unique s t b l ▸ h⟩,b.choose,b.choose_spec.1,q,a,
    b.choose_spec.2,k.2.2 _ u⟩

theorem shared_generic [Countable V.obj] (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (z : Generic (tripleOrder W) I)
    (u : V.mem J V.omegaTwo) (o : V.Ordinal J) (b : V.mem V.empty J)
    (k : Cut V P J Q) (M : Presentation (internalOrder (cut_order s.it.orderOn k))) :
    ∃ G, ∃ g : Generic (internalOrder (cut_order s.it.orderOn k)) G,
      segment V G R₀ = rootPull V Q₀ R₀ I ∧ FactorTower (checkInclusion M g) W z ∧
      let f := factor_first z
      ∀ x y, rootValue V Q₀ R₀ G x y ↔ (Ext f).atPair (Dyadic.F f) (ck f x) (ck f y) := by
  obtain ⟨H,h,a⟩ := extend_cut s.it s.next s.right (root_pull s m z)
  let g := segment_generic s.it u k h
  have d := (segment_twice (G := H) s.right k (one_sub o b)).trans a
  obtain ⟨F,w,_⟩ := segment_object M g R₀
  rw [d] at w
  obtain ⟨_,j⟩ := root_visible s m z _ w
  exact ⟨_,g,d,factor_tower W z j,pulled_value s m z d⟩

end IU13B2.Dyadic.InternalTree.Loom
