import WeftDistinctModels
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

theorem recorded_rows (d : Grid V π) (m : V.mem i V.omega)
    {u v : V.obj → V.obj → Prop} (l : V.Rel V.omega V.omega L u)
    (k : V.Rel V.omega V.omega K v) :
    ∃ z, V.mem z (C V) ∧ deck V V.omega π z V.empty V.one V.two L K i := by
  obtain ⟨z,L',K',r,w,p,q⟩ := recorded_deck d m L K
  have a : V.Rel V.omega V.omega L' u :=
    ⟨w.1.1,fun _ _ b c => (p _ _ b c).trans (l.2 _ _ b c)⟩
  have b : V.Rel V.omega V.omega K' v :=
    ⟨w.2.1.1,fun _ _ g c => (q _ _ g c).trans (k.2 _ _ g c)⟩
  obtain rfl := rel_ext a l
  obtain rfl := rel_ext b k
  exact ⟨z,r,w⟩

theorem deck_up (d : Grid V π) (h : deck V V.omega π z V.empty V.one V.two L K i)
    (e : Inclusion V E) :
    deck E E.omega (e.j π) (e.j z) E.empty E.one E.two (e.j L) (e.j K) (e.j i) := by
  have p : e.j V.one = E.one := (e.succ _).trans (congrArg E.succ e.zero)
  have v : e.j V.two = E.two := (e.succ _).trans (congrArg E.succ p)
  have a := relation_lift e h.1 (old_pair_row e d _ _)
  have b := relation_lift e h.2.1 (old_pair_row e d _ _)
  rw [e.natural,e.zero] at a
  rw [e.natural,p] at b
  refine ⟨a,b,(digit e _).mpr ⟨_,h.2.2.1,rfl⟩,?_⟩
  intro n m
  obtain ⟨_,t,rfl⟩ := (digit e _).mp m
  rw [←v,old_bit,h.2.2.2 _ t]
  exact ⟨congrArg e.j,e.inj _ _⟩

end IU13B2.Dyadic.InternalTree.Loom
