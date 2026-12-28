import WeftReadSides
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

def signBank (g : Generic (first V) G) (A D f : V.obj) (n m : (Ext g).obj) :=
  let B := Ext g
  side B (ck g (C V)) (Dyadic.F g) (ck g A) (ck g f) (ck g D) True n ∧
    side B (ck g (C V)) (Dyadic.F g) (ck g A) (ck g f) (ck g D) False m ∧
    constraints B n ∧ constraints B m

theorem sign_bank (g : Generic (first V) G) (w : constraints V D) (A f : V.obj) :
    ∃ n m, signBank g A D f n m := by
  obtain ⟨n,y⟩ := take_side (Ext g) (ck g (C V)) (Dyadic.F g) (ck g A) (ck g f) (ck g D) True
  obtain ⟨m,z⟩ := take_side (Ext g) (ck g (C V)) (Dyadic.F g) (ck g A) (ck g f) (ck g D) False
  have v := constraints_up w (checkInclusion (pres V) g)
  exact ⟨n,m,y,z,side_constraints v y,side_constraints v z⟩

theorem assignment_law (g : Generic (first V) G) (b : V.Map f (C V) D)
    {n m : (Ext g).obj} (h : signBank g A D f n m)
    (e : Inclusion V E) (ι : Inclusion (Ext g) E) (w : ∀ i, ι.j (ck g i) = e.j i) (t : E.obj) :
    bothSigns E (ι.j n) (ι.j m) t E.omega ↔ E.mem t (C E) ∧
    ∀ x y, V.mem x (C V) → V.mem y (C V) → (Ext g).atPair (Dyadic.F g) (ck g x) (ck g y) →
      (V.atPair A x y ↔ testPoint E (e.j (V.app f x)) t) := by
  let j := checkInclusion (pres V) g
  have z (x) := show ι.j (j.j x) = e.j x from w _
  apply (both_assignments (lift_map j b) h.1 h.2.1 ι t).trans
  refine and_congr_right fun _ => ?_
  constructor
  · intro a x y i k q
    have l := a _ _ ((j.mem _ _).mpr i) ((j.mem _ _).mpr k) q
    rw [lift_app j b i,z] at l
    exact (j.graph A x y).symm.trans l
  intro a x y i k q
  obtain ⟨x',u,rfl⟩ := (j.members _ _).mp i
  obtain ⟨y',v,rfl⟩ := (j.members _ _).mp k
  rw [lift_app j b u,z]
  exact (j.graph A x' y').trans (a _ _ u v q)

end IU13B2.Dyadic.InternalTree.Loom
