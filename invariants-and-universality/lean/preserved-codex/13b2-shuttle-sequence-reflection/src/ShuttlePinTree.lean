import ShuttlePinned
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

theorem pin_tree (u : Count V X) (R K J : V.obj) :
    ∃ f T L, Pinned V X R K J f T L := by
  obtain ⟨f,m,h⟩ := u
  obtain ⟨Y,a⟩ := V.cartesian V.omega (V.power X)
  obtain ⟨T,b⟩ := V.cut Y (push X (push R (push K (push J (push f (V.env V.omega))))))
    (fun s => ∃ n F, s 0 = V.ordered n F ∧ V.mem n (s 6) ∧ Choices V (s 1) (s 2) (s 4) F ∧ ∀ x i, V.mem x (s 1) → V.atPair (s 5) x i → V.mem i n → CoversAt V (s 2) (s 3) F x)
    (by unfold Choices CoversAt IU16410.Sets.sub; int16410)
  obtain ⟨L,l⟩ := V.relate T T (V.env R) (fun s => PinnedStep V (s 0) (s 1))
    (by unfold PinnedStep IU16410.Sets.sub; int16410)
  refine ⟨f,T,L,m,h,?_,l.2⟩
  intro p
  refine (b p).trans ⟨And.right,fun z => ⟨?_,z⟩⟩
  obtain ⟨n,F,rfl,d⟩ := z
  exact (a _).mpr ⟨_,_,d.1,(V.laws.power_spec _ _).mpr d.2.1.1,rfl⟩

theorem Pinned.node (t : Pinned V X R K J f T L) (a : CheckedTo V X R K J f n F) :
    V.mem (V.ordered n F) T := (t.nodes _).mpr ⟨n,F,rfl,a⟩

theorem Pinned.step (t : Pinned V X R K J f T L) (a : CheckedTo V X R K J f n F)
    (b : CheckedTo V X R K J f (V.succ n) H) (d : V.sub F H) :
    V.atPair L (V.ordered n F) (V.ordered (V.succ n) H) :=
  (t.steps _ _ (t.node a) (t.node b)).mpr ⟨_,_,_,_,rfl,rfl,fun _ => V.mem_succ _ _,d⟩

end IU13B2.Dyadic.InternalTree.Loom
