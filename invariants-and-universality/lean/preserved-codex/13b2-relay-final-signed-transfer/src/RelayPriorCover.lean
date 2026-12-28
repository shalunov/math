import RelayTwoTests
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

def priorCover (V : ZFCModel.{0}) (P L A J Y Z : V.obj) (G : Set V.obj) :=
  (∀ i N, V.atPair Z i N → V.mem i A ∧ V.mem i J ∧
    ∃ Q, Cut V P i Q ∧ LocalFilter V Q L A (readsRows V Y N G)) ∧
  ∀ x, V.mem x A → V.mem x J → ∃ i N, V.atPair Z i N ∧ V.sub x i

theorem prior_le (it : Iteration V P L T D₀) (t : V.sub J V.omegaTwo)
    (r : Cut V P J R) (v : priorCover V P L A J Y Z G)
    (m : p ∈ priorRows V A R Y Z G) (a₀ : V.mem a A) (i : V.mem a J)
    (d : Bank13B2.Prefix V p a x) (w : Rise.Ready V P L A) :
    x ∈ priorRows V A R Y Z G := by
  have p₀ := ((r _).mp m.2.1).1
  have x₀ := w.2.2.2.2.2.1 _ _ _ m.1 a₀ d
  have x₁ := (it.projections.restrict _ (t _ i) _ _ p₀ d).1
  have x₂ := (r _).mpr ⟨x₁,fun _ ⟨_,e⟩ =>
    ((r _).mp m.2.1).2 _ ⟨_,((restrict_pair d _ _).mp e).1⟩⟩
  refine ⟨x₀,x₂,?_⟩
  intro b N s y u
  obtain ⟨b₀,k,Q,c,h⟩ := v.1 _ _ s
  obtain ⟨z,l⟩ := prefix_exists V p b
  have n := m.2.2 _ _ s _ l
  obtain ⟨i₀,j,_⟩ := it.projections.restrict _ (t _ k) _ _ x₁ u
  have a₁ := (it.projections.restrict _ (t _ i) _ _ p₀ d).2.1
  exact h.weak _ n _ (w.2.2.2.2.2.1 _ _ _ x₀ b₀ u)
    ((c _).mpr ⟨i₀,prefix_early u⟩)
    (restrict_edge it (ord_mem V.laws.omegaTwo_spec.1.1 (t _ k)) x₁ p₀ a₁ l u)

theorem prior_fork (o : V.Ordinal J) (it : Iteration V P L T D₀) (t : V.sub J V.omegaTwo)
    (r : Cut V P J R) (v : priorCover V P L A J Y Z G)
    (w : Rise.Ready V P L A)
    (p₀ : p ∈ priorRows V A R Y Z G) (q₀ : q ∈ priorRows V A R Y Z G)
    (h : saysYes V J R L p q) : V.atPair L q p := by
  rcases h with g|⟨a,i,_,j,_,d,b,rfl,k,no⟩
  · exact g
  have x := w.2.2.1 _ _ ((r _).mp p₀.2.1).1 p₀.1 b
  obtain ⟨β,N,e,m⟩ := v.2 _ (w.2.2.2.1 _ (t _ i) x) j
  obtain ⟨_,s,Q,c,g⟩ := v.1 _ _ e
  obtain ⟨u,l⟩ := prefix_exists V p β
  obtain ⟨z,l'⟩ := prefix_exists V q β
  obtain ⟨_,n,f,y⟩ := g.directed _ (p₀.2.2 _ _ e _ l) _ (q₀.2.2 _ _ e _ l')
  have h₀ := (g.inside _ n).2
  have y₀ := (c _).mp h₀
  have u₀ := ((c _).mp (g.inside _ (p₀.2.2 _ _ e _ l)).2).1
  have u₁ := ((r _).mp d).1
  have ud := (it.order _ _ u₀ u₁).mpr (fun _ _ a =>
    ⟨_,(restrict_pair l _ _).mpr ⟨((restrict_pair k _ _).mp a).1,
      m _ ((restrict_pair k _ _).mp a).2⟩,.inl rfl⟩)
  obtain ⟨_,b',lp,r'⟩ := (it.projections.restrict _ (t _ s) _ _ ((r _).mp q₀.2.1).1 l').2.2.2
    _ y₀.1 y₀.2 y
  exact (no (restrict_common it o r q₀.2.1 d ⟨_,b',lp,it.transitive _ _ _ b' y₀.1 u₁ r'
    (it.transitive _ _ _ y₀.1 u₀ u₁ f ud)⟩)).elim

end IU13B2.Dyadic.InternalTree.Loom
