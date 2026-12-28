import WeftAssignmentLaw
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

theorem reinterpret (g : Generic (first V) G) (b : V.Map f (C V) D)
    {n m : (Ext g).obj} (h : signBank g A D f n m)
    (e : Inclusion V E) (ι : Inclusion (Ext g) E) (w : ∀ i, ι.j (ck g i) = e.j i)
    {r v H : E.obj} (l : RealizedSeries E (ι.j (Dyadic.F g)) r v H) (t : E.obj) :
    bothSigns E (ι.j n) (ι.j m) t E.omega ↔ graphPoint V A f e v t := by
  have eq (x y) (q : (Ext g).atPair (Dyadic.F g) (ck g x) (ck g y)) :
      E.app v (e.j x) = e.j y := by
    have c := (ι.graph _ _ _).mpr q
    rw [w,w] at c
    exact map_at l.2.1.1 (l.2.2.2 _ _ c).1
  apply (assignment_law g b h e ι w t).trans
  refine and_congr_right fun _ => ?_
  constructor
  · intro a x i
    let j := checkInclusion (pres V) g
    have y : (Ext g).Map (Dyadic.F g) (j.j (C V)) (j.j (C V)) := f_total g
    obtain ⟨m₀,p⟩ := y.2 _ ((j.mem _ _).mpr i)
    obtain ⟨z,v₀,rfl₀⟩ := (j.members _ _).mp m₀
    have p' : (Ext g).atPair (Dyadic.F g) (ck g x) (ck g z) :=
      Eq.mpr (congrArg ((Ext g).atPair (Dyadic.F g) (j.j x)) rfl₀) p
    rw [eq x z p',e.graph]
    exact a x z i v₀ p'
  intro a x y i _ p
  have u := a x i
  rw [eq x y p,e.graph] at u
  exact u

end IU13B2.Dyadic.InternalTree.Loom
