import RelayResidualRebase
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

theorem pull_inclusion {J : ZFCModel.{0}} (i : Inclusion J E) (s : Function.Surjective i.j)
    (l : Inclusion V E) : ∃ k : Inclusion V J, ∀ x, i.j (k.j x) = l.j x := by
  let r (x) := (s (l.j x)).choose
  have d (x) : i.j (r x) = l.j x := (s (l.j x)).choose_spec
  refine ⟨⟨r,?_,?_⟩,d⟩
  · intro x y eq
    exact l.inj _ _ ((d x).symm.trans ((congrArg i.j eq).trans (d y)))
  intro a y
  rw [← i.mem,d,l.members]
  exact exists_congr fun x => and_congr_right fun _ =>
    ⟨fun h => i.inj _ _ ((d x).trans h),fun h => (d x).symm.trans (congrArg i.j h)⟩

theorem pull_bank {J : ZFCModel.{0}} {z : Generic (first V) G}
    (i : Inclusion J E) (s : Function.Surjective i.j)
    (u : Inclusion V J) (j : Inclusion V E) (d : ∀ x, i.j (u.j x) = j.j x)
    (l : Inclusion (Ext z) E) (h : ∀ x, l.j (ck z x) = j.j x)
    {n m : (Ext z).obj} {v : E.obj} (b : signBank z A D f n m)
    (t : bothSigns E (l.j n) (l.j m) v E.omega) :
    ∃ k : Inclusion (Ext z) J, (∀ x, i.j (k.j x) = l.j x) ∧
      (∀ x, k.j (ck z x) = u.j x) ∧
      ∃ y, i.j y = v ∧ bothSigns J (k.j n) (k.j m) y J.omega := by
  obtain ⟨k,r⟩ := pull_inclusion i s l
  obtain ⟨y,rfl⟩ := s v
  refine ⟨k,r,fun x => i.inj _ _ ((r _).trans ((h _).trans (d _).symm)),y,rfl,?_⟩
  have a := signs_absolute (constraints_up b.2.2.1 k) (constraints_up b.2.2.2 k) i y
  rw [r,r] at a
  exact a.mp t

end IU13B2.Dyadic.InternalTree.Loom
