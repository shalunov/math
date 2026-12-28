import WeftAssignSides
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

def onSide (e : Inclusion V E) (B : V.obj) (t : E.obj) (β : Prop) :=
  ∀ u, E.mem u (e.j B) → (testPoint E u t ↔ β)

theorem on_side (c : V.Map f C₀ D) (s : side V C₀ F A f D β B) (e : Inclusion V E) (t : E.obj) :
    onSide e B t β ↔ ∀ x y, V.mem x C₀ → V.mem y C₀ → V.atPair F x y →
      (V.atPair A x y ↔ β) → (testPoint E (e.j (V.app f x)) t ↔ β) := by
  constructor
  · intro a x y i j m n
    have l := c.2 _ i
    exact a _ ((e.mem _ _).mpr ((s _).mpr ⟨l.1,x,y,i,j,m,l.2,n⟩))
  intro a u m
  obtain ⟨_,r,rfl⟩ := (e.members _ _).mp m
  obtain ⟨_,x,y,i,j,b,w,v⟩ := (s _).mp r
  rw [←map_at c w]
  exact a x y i j b v

theorem both_assignments (c : V.Map f C₀ D) (p : side V C₀ F A f D True n)
    (q : side V C₀ F A f D False m) (e : Inclusion V E) (t : E.obj) :
    bothSigns E (e.j n) (e.j m) t E.omega ↔
      E.mem t (C E) ∧ ∀ x y, V.mem x C₀ → V.mem y C₀ → V.atPair F x y →
        (V.atPair A x y ↔ testPoint E (e.j (V.app f x)) t) := by
  have a : bothSigns E (e.j n) (e.j m) t E.omega ↔ E.mem t (C E) ∧
      onSide e n t True ∧ onSide e m t False := by
    unfold bothSigns onSide
    rw [show E.mem t (C E) ↔ E.sub t E.omega from E.laws.power_spec _ _]
    simp only [iff_true,iff_false]
  rw [a,on_side c p,on_side c q]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨l,r⟩ x y i j h
    by_cases b : V.atPair A x y
    · exact (iff_true_intro b).trans (l x y i j h (iff_true_intro b)).symm
    exact (iff_false_intro b).trans (r x y i j h (iff_false_intro b)).symm
  exact fun w => ⟨fun x y i j h b => (w x y i j h).symm.trans b,
    fun x y i j h b => (w x y i j h).symm.trans b⟩

end IU13B2.Dyadic.InternalTree.Loom
