import RelayRowDecision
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

theorem RowBoard.grab [Countable V.obj] (b : RowBoard V P L A G)
    (x : V.mem X A) (n : V.mem N A) (p₀ : p ∈ G)
    (h : ∀ I, Generic (internalOrder b.order) I → p ∈ I →
      ∃ y, V.mem y X ∧ y ∈ projectedHit V N I) :
    ∃ y, V.mem y X ∧ y ∈ projectedHit V N G := by
  rcases b.decide _ _ x n with ⟨_,k,_,i,j⟩|⟨_,t,u⟩
  · exact ⟨_,i,_,k,j⟩
  obtain ⟨q,l,d,f⟩ := b.localG.directed _ p₀ _ t
  have q₀ := (b.localG.inside _ l).2
  obtain ⟨I,g,q'⟩ := generate (internalOrder b.order) q₀
  obtain ⟨i,i₀,w,w₀,y⟩ := h I g (g.weaker _ q' _ ⟨q₀,(b.localG.inside _ p₀).2,d⟩)
  obtain ⟨_,m,v,z⟩ := g.directed _ (g.weaker _ q' _ ⟨q₀,(b.localG.inside _ t).2,f⟩) _ w₀
  exact (u ⟨_,g.valid _ m,v.2.2,w,g.valid _ w₀,z.2.2,i,i₀,y⟩).elim

theorem RowBoard.grab_one [Countable V.obj] (b : RowBoard V P L A G)
    (x₀ : V.mem x A) (n : V.mem N A) (p₀ : p ∈ G)
    (h : ∀ I, Generic (internalOrder b.order) I → p ∈ I → x ∈ projectedHit V N I) :
    x ∈ projectedHit V N G := by
  obtain ⟨_,v,l⟩ := b.points _ x₀
  obtain ⟨_,m,t⟩ := b.grab v n p₀ (fun _ g i => ⟨_,(l _).mpr rfl,h _ g i⟩)
  exact (l _).mp m ▸ t

theorem RowBoard.holds (b : RowBoard V P L A G) (m : p ∈ G) (y : x ∈ projectedHit V N G) :
    ∃ q ∈ G, ∀ I, Generic (internalOrder b.order) I → q ∈ I → p ∈ I ∧ x ∈ projectedHit V N I := by
  obtain ⟨t,u,w⟩ := y
  obtain ⟨q,l,d,f⟩ := b.localG.directed _ m _ u
  have z := (b.localG.inside _ l).2
  exact ⟨q,l,fun _ g i => ⟨g.weaker _ i _ ⟨z,(b.localG.inside _ m).2,d⟩,
    t,g.weaker _ i _ ⟨z,(b.localG.inside _ u).2,f⟩,w⟩⟩

theorem RowBoard.agreement [Countable V.obj] (b : RowBoard V P L A G)
    (s : V.sub B A) (n : V.mem N A) (k : V.mem K A)
    (v : boundedRows V B P N) (w : boundedRows V B P K) (i : p ∈ G)
    (h : ∀ I, Generic (internalOrder b.order) I → p ∈ I → agrees V Q N K I) :
    agrees V Q N K G := by
  intro x a
  constructor
  · intro j
    obtain ⟨_,l,t⟩ := b.holds i j
    exact b.grab_one (s _ (w.pair j.choose_spec.2).1) n l (fun _ g y =>
      (h _ g (t _ g y).1 x a).mp (t _ g y).2)
  intro j
  obtain ⟨_,l,t⟩ := b.holds i j
  exact b.grab_one (s _ (v.pair j.choose_spec.2).1) k l (fun _ g y =>
    (h _ g (t _ g y).1 x a).mpr (t _ g y).2)

end IU13B2.Dyadic.InternalTree.Loom
