import ShuttleShared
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

def shares (W : Stock V) (z : Generic (tripleOrder W) I) (Q₀ R₀ : V.obj)
    (G : Set V.obj) (e : Inclusion V E) :=
  segment V G R₀ = rootPull V Q₀ R₀ I ∧ FactorTower e W z ∧
  ∀ x y, rootValue V Q₀ R₀ G x y ↔
    (Ext (factor_first z)).atPair (Dyadic.F (factor_first z)) (ck (factor_first z) x) (ck (factor_first z) y)

theorem signed_cut (z : Generic (tripleOrder W) I) (h : shares W z Q₀ R₀ G e)
    (b : V.Map f (C V) D) {n m : (Ext (factor_first z)).obj}
    (p : signBank (factor_first z) A D f n m) :
    ∃ ι : Inclusion (Ext (factor_first z)) E,
    (∀ x, ι.j (ck (factor_first z) x) = e.j x) ∧
    ∀ t, bothSigns E (ι.j n) (ι.j m) t E.omega ↔ GraphTrace V Q₀ R₀ A f G e t := by
  obtain ⟨_,⟨ι,u,_⟩,a⟩ := h
  refine ⟨ι,u,fun t => (assignment_law (factor_first z) b p e ι u t).trans ?_⟩
  exact and_congr_right fun _ => forall_congr' fun x => forall_congr' fun y =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr (a x y).symm Iff.rfl

theorem shared_one [Countable V.obj] (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty)
    (m : Mounted s N₀ Y₀ U₀ S₀) (z : Generic (tripleOrder W) I)
    (k : Cut V P V.omegaOne Q) (M : Presentation (internalOrder (cut_order sys.iter.orderOn k))) :
    ∃ G, ∃ g : Generic (internalOrder (cut_order sys.iter.orderOn k)) G,
      shares W z Q₀ R₀ G (checkInclusion M g) := by
  have o := V.laws.omegaOne_spec.1.1
  exact shared_generic s m z V.laws.omegaTwo_spec.2.1 o
    (o.1 _ V.laws.omegaOne_spec.2.1 _ V.laws.infinity.1.1) k M

end IU13B2.Dyadic.InternalTree.Loom
