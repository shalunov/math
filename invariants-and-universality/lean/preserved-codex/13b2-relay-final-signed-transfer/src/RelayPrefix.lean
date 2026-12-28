import RelayCut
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

theorem edgeCut.filter (d : edgeCut V L Q R)
    (g : LocalFilter V Q L A G) : LocalFilter V Q R A G := by
  refine ⟨g.inside,g.inhabited,fun p i q a b u => g.weak _ i _ a b ((d.law _ _).mp u).2.2,?_,?_⟩
  · intro p i q j
    obtain ⟨r,z,x,y⟩ := g.directed _ i _ j
    have v := (g.inside _ z).2
    exact ⟨_,z,(d.law _ _).mpr ⟨v,(g.inside _ i).2,x⟩,(d.law _ _).mpr ⟨v,(g.inside _ j).2,y⟩⟩
  intro B b w
  apply g.meets B b
  refine ⟨w.1,?_⟩
  intro p i
  obtain ⟨q,z,k⟩ := w.2 p i
  exact ⟨_,z,((d.law _ _).mp k).2.2⟩

structure ComparisonHull (V : ZFCModel.{0}) (P L H A U f : V.obj)
    (forms tests : List Formula) : Prop where
  c : Collapse V H A U f forms
  cuts : carriesCuts V P L A
  requests : prefixQueries V H tests A
  dense : ownDense ∈ forms
  oldOrder : V.mem L A

theorem agree_extension (M N : Presentation O) (g : Generic O G) (B : g.Domain)
    (s : Nat → g.Domain) (φ : Formula) :
    Sat (extension M g) B s φ ↔ Sat (extension N g) B s φ := by
  induction φ generalizing s with
  | eq | mem | bot => exact Iff.rfl
  | imp i j a b => exact imp_congr (a s) (b s)
  | all i a =>
    exact forall_congr' fun x : g.Domain => imp_congr Iff.rfl (a (push x s))

theorem ComparisonHull.at_cut {l : List Formula}
    (w : ComparisonHull V P L H A U f forms l) (h : Universe V k χ H)
    (m : V.mem a A) (c : Cut V P a Q)
    (o : OrderOn V P L) (d : V.Product U U D)
    (b : V.Product H Q B) (z : V.mem p A) (i : V.app f p ∈ ownFilter V A f G)
    (g : LocalFilter V (V.app f Q) (V.app f L) U (ownFilter V A f G))
    (vis : Visible e G₀ (ownFilter V A f G))
    (u : φ ∈ l) (r : ∀ i, V.mem (r₀ i) A)
    (N : Presentation (internalOrder (cut_order o c))) :
    E.isTrans (interpret E G₀ (e.j D)) ∧
    ∃ q ∈ G, V.mem q A ∧ Refines (internalOrder (cut_order o c)) q p ∧
      ∀ I, ∀ g' : Generic (internalOrder (cut_order o c)) I, q ∈ I →
      (Sat (extension N g') (g'.name B) (g'.name ∘ r₀) φ ↔
       Sat E (interpret E G₀ (e.j D)) (localValue e G₀ f ∘ r₀) φ) := by
  obtain ⟨j,R,v,t⟩ := w.cuts _ _ m c
  have y := (own_local w.c h.transitive w.dense j w.oldOrder).mp g
  let M := t.showOrder (cut_order o c)
  have prep := w.requests _ _ j v
  have a₀ : NameSlice M H A U f forms (Reading.Trace V A G) :=
    ⟨h.transitive,w.c,prep.1,t.filter y⟩
  have vis' : Visible e G₀ (ownFilter V A f (Reading.Trace V A G)) := by
    have s : ownFilter V A f (Reading.Trace V A G) = ownFilter V A f G := by
      ext x
      exact ⟨fun ⟨_,h,⟨_,r⟩,k⟩ => ⟨_,h,r,k⟩,fun ⟨_,h,r,k⟩ => ⟨_,h,⟨h,r⟩,k⟩⟩
    rwa [s]
  have p₀ : p ∈ Reading.Trace V A G := ⟨z,(own_iff w.c z).mp i⟩
  obtain ⟨q,x,z₀,a₁⟩ := a₀.approximate h (w.c.hull.inside _ j) b d vis' (prep.2 _ u) r p₀
  exact ⟨a₀.transitive vis' d,_,x.2,x.1,z₀,fun _ g' l =>
    (agree_extension N M g' _ _ φ).trans (a₁ _ g' l)⟩

end IU13B2.Dyadic.InternalTree.Loom
