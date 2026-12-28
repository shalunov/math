import ShuttleSlot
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

def testMap (V : ZFCModel.{0}) (P L X g : V.obj) :=
  V.Product P P X ∧ V.Map g X (V.power P) ∧
  ∀ p q, V.mem p P → V.mem q P → Reading.Fork V P L p q (V.app g (V.ordered p q))

theorem test_map (V : ZFCModel.{0}) (P L : V.obj) : ∃ X g, testMap V P L X g := by
  obtain ⟨X,t⟩ := V.cartesian P P
  obtain ⟨g,r⟩ := V.relate X (V.power P) (push P (V.env L))
    (fun s => ∃ p q, s 0 = V.ordered p q ∧ Reading.Fork V (s 2) (s 3) p q (s 1))
    (by unfold Reading.Fork; int16410)
  change V.Rel X (V.power P) g (fun x d => ∃ p q, x = V.ordered p q ∧ Reading.Fork V P L p q d) at r
  have l (x) (a : V.mem x X) : ∃ d, V.mem d (V.power P) ∧
      (∃ p q, x = V.ordered p q ∧ Reading.Fork V P L p q d) ∧
      ∀ z, V.mem z (V.power P) → (∃ p q, x = V.ordered p q ∧ Reading.Fork V P L p q z) → z = d := by
    obtain ⟨p,q,_,_,rfl⟩ := (t x).mp a
    obtain ⟨D,d⟩ := V.cut P (push P (push L (push p (V.env q)))) (fun s =>
      (V.atPair (s 2) (s 0) (s 3) ∧ V.atPair (s 2) (s 0) (s 4)) ∨
        ¬ ∃ a, V.mem a (s 1) ∧ V.atPair (s 2) a (s 0) ∧ V.atPair (s 2) a (s 3) ∧ V.atPair (s 2) a (s 4))
      (by int16410)
    refine ⟨D,(V.laws.power_spec _ _).mpr (fun _ w => ((d _).mp w).1),⟨p,q,rfl,d⟩,?_⟩
    rintro z _ ⟨a,b,e,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact V.laws.ext _ _ (fun y => (k y).trans (d y).symm)
  obtain ⟨m,j⟩ := r.map l
  refine ⟨X,g,t,m,?_⟩
  intro p q a b
  obtain ⟨x,y,e,k⟩ := j _ ((t _).mpr ⟨p,q,a,b,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact k

end IU13B2.Dyadic.InternalTree.Loom
