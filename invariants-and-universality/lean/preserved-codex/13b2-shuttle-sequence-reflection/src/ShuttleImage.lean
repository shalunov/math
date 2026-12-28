import ShuttleTable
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

theorem root_image (V : ZFCModel.{0}) (Q₀ R₀ X D : V.obj) (b : V.sub D R₀) :
    ∃ B, ∀ x, V.mem x B ↔ V.mem x X ∧ ∃ p, V.mem p D ∧ rootSlot V Q₀ p x := by
  obtain ⟨H,t,i⟩ := ground_transitive_cover V R₀
  obtain ⟨_,h,l⟩ := Read.evaluate t Q₀
  have edge (p v) (w : V.mem p D) (d : V.atPair p V.empty v) :
      V.atPair h v (interpret V Q₀ v) := by
    have z := (Fragment.components t (t _ (t _ i _ (b _ w)) _ d)).2
    have q : V.app h v = interpret V Q₀ v := (interprets V Q₀ v).choose_spec _ _ _ l z
    exact q ▸ (l.map.2 _ z).2
  obtain ⟨B,k⟩ := V.cut X (push D (push V.empty (V.env h)))
    (fun s => ∃ p v, V.mem p (s 1) ∧ V.atPair p (s 2) v ∧ V.atPair (s 3) v (s 0)) (by int16410)
  refine ⟨B,fun x => (k x).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨p,v,w,d,j⟩
    exact ⟨p,w,v,d,(map_at l.map (edge _ _ w d)).symm.trans (map_at l.map j)⟩
  rintro ⟨p,w,v,d,rfl⟩
  exact ⟨p,v,w,d,edge _ _ w d⟩

theorem root_order (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (a : V.mem p R₀) (b : V.mem q R₀) (c : V.atPair L p q) (d : rootSlot V Q₀ q y) :
    ∃ x, rootSlot V Q₀ p x := by
  obtain ⟨v,u,_⟩ := d
  obtain ⟨w,f,_⟩ := ((s.it.order _ _ ((s.right _).mp a).1 ((s.right _).mp b).1).mp c) _ _ u
  exact ⟨_,w,f,rfl⟩

def rootPull (V : ZFCModel.{0}) (Q₀ R₀ : V.obj) (I : Set V.obj) : Set V.obj :=
  {p | V.mem p R₀ ∧ ∀ t, rootSlot V Q₀ p t → t ∈ I}

end IU13B2.Dyadic.InternalTree.Loom
