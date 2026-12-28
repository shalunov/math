import ShuttleDomain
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

theorem domain_map (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) :
    ∃ w, domainMap V Q₀ R₀ w := by
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R₀
  obtain ⟨_,g,l⟩ := Read.evaluate t Q₀
  obtain ⟨w,r⟩ := V.relate (C V) (V.power R₀) (push R₀ (push V.empty (V.env g)))
    (fun s => ∀ p, V.mem p (s 1) ↔ V.mem p (s 2) ∧
      ∃ v b a y z, V.atPair p (s 3) v ∧ V.atPair (s 4) v z ∧ z = V.ordered b a ∧ V.atPair b (s 0) y)
    (by int16410)
  have edge (p v) (d : V.mem p R₀) (m : V.atPair p V.empty v) (q) :
      V.atPair g v q ↔ interpret V Q₀ v = q := by
    have z := (Fragment.components t (t _ (t _ i _ d) _ m)).2
    have a : V.app g v = interpret V Q₀ v := (interprets V Q₀ v).choose_spec _ _ _ l z
    rw [←a]
    exact ⟨map_at l.map,fun b => b ▸ (l.map.2 _ z).2⟩
  have k : V.Rel (C V) (V.power R₀) w (fun x B => ∀ p, V.mem p B ↔ V.mem p R₀ ∧
      ∃ v b a y z, V.atPair p V.empty v ∧ V.atPair g v z ∧ z = V.ordered b a ∧ V.atPair b x y) := r
  obtain ⟨b,q⟩ := k.map (by
    intro x _
    obtain ⟨D,e⟩ := V.cut R₀ (push V.empty (push g (V.env x)))
      (fun s => ∃ v b a y z, V.atPair (s 0) (s 1) v ∧ V.atPair (s 2) v z ∧ z = V.ordered b a ∧
        V.atPair b (s 3) y) (by int16410)
    exact ⟨D,(V.laws.power_spec _ _).mpr (fun _ z => ((e _).mp z).1),e,fun _ _ d =>
      V.laws.ext _ _ fun p => (d p).trans (e p).symm⟩)
  refine ⟨w,b,?_⟩
  intro x u p
  refine (q _ u _).trans (and_congr_right fun d => ?_)
  constructor
  · rintro ⟨v,b,a,y,_,m,n,rfl,j⟩
    exact ⟨y,b,a,⟨v,m,(edge _ _ d m _).mp n⟩,j⟩
  rintro ⟨y,b,a,⟨v,m,n⟩,j⟩
  exact ⟨v,b,a,y,_,m,(edge _ _ d m _).mpr n,rfl,j⟩

end IU13B2.Dyadic.InternalTree.Loom
