import WeftReflectedWorld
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

theorem triple_refine_up (e : Inclusion V E) (W' : Stock E)
    (l : Refines (tripleOrder W) p q) :
    Refines (tripleOrder W') (e.j p) (e.j q) := by
  refine ⟨triple_up e W' l.1,triple_up e W' l.2.1,?_⟩
  obtain ⟨x,s,H,_,m,_,rfl⟩ := split_triple W l.1
  obtain ⟨y,t,K,_,n,_,rfl⟩ := split_triple W l.2.1
  obtain ⟨i,b⟩ := (step_iff _ _ _ _ _ _ _).mp l.2.2
  rw [e.ordered,e.ordered,e.ordered,e.ordered]
  exact (step_iff _ _ _ _ _ _ _).mpr ⟨(transferSub e _ _).mpr i, compare_up e m n b⟩

def rootSlot (V : ZFCModel.{0}) (Q₀ p t : V.obj) :=
  ∃ v, V.atPair p V.empty v ∧ interpret V Q₀ v = t

theorem root_unique (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (h : V.mem p R₀)
    (a : rootSlot V Q₀ p x) (b : rootSlot V Q₀ p y) : x = y := by
  obtain ⟨v,d,rfl⟩ := a
  obtain ⟨u,j,rfl⟩ := b
  exact congrArg _ (((s.it.conditions p).mp ((s.right p).mp h).1).1.2.1 _ _ _ d j)

theorem zero_prefix (V : ZFCModel.{0}) (p : V.obj) :
    Bank13B2.Prefix V p V.empty V.empty := by
  intro x
  exact ⟨fun h => (V.laws.empty_spec _ h).elim,fun ⟨_,_,_,_,i⟩ => (V.laws.empty_spec _ i).elim⟩

theorem root_single (s : Cross.Stage V P L T D₀ Q₀ R₀ V.empty) (h : V.mem p R₀)
    (u : V.atPair p i x) : i = V.empty :=
  ((V.mem_succ _ _).mp (((s.right _).mp h).2 _ ⟨x,u⟩)).resolve_left (V.laws.empty_spec _)

end IU13B2.Dyadic.InternalTree.Loom
