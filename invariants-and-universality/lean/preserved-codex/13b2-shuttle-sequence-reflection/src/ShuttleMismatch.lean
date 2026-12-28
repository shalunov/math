import ShuttlePair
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

theorem test_signed (β : Prop) : Uniform (fun M s =>
    ¬ (β ↔ testPoint M (s 0) (s 1))) := by
  have u : Uniform (fun M s => testPoint M (s 0) (s 1)) := by
    unfold testPoint
    repeat first | apply description_uniform | apply lit_uniform | apply con | apply exF
  by_cases h : β
  · simp only [h,true_iff]
    exact notF u
  simp only [h,false_iff,not_not]
  exact u

theorem force_error (M : Presentation O) (g : Generic O G) (z : q ∈ G)
    (a : rootValue V Q₀ R₀ G x y) (β : Prop)
    (h : ¬(β ↔ testPoint (extension M g) ((checkInclusion M g).j u) (g.name τ))) :
    ∃ r ∈ G, Refines O r q ∧ ∀ {I}, ∀ k : Generic O I, r ∈ I →
      rootValue V Q₀ R₀ I x y ∧
      ¬ (β ↔ testPoint (extension M k) ((checkInclusion M k).j u) (k.name τ)) := by
  obtain ⟨v,m⟩ := labels_total V M.carrier u
  obtain ⟨φ,w⟩ := test_signed β
  let s := push v (V.env τ)
  have t {I} (k : Generic O I) :
      (¬ (β ↔ testPoint (extension M k) ((checkInclusion M k).j u) (k.name τ))) ↔
        Seen I (Forces O s φ) := by
    have b : (checkInclusion M k).j u = k.name v := check_eq M k m
    rw [b]
    exact (w (extension M k) (k.name ∘ s)).symm.trans (k.truth _ _)
  obtain ⟨p,j,l⟩ := (t g).mp h
  obtain ⟨v₀,⟨a₀,b₀⟩,e⟩ := a
  obtain ⟨s₀,c,k,d⟩ := g.directed _ z _ j
  obtain ⟨r₀,c₀,i,n⟩ := g.directed _ c _ a₀
  exact ⟨_,c₀,i.trans k,fun {_} y' b =>
    ⟨⟨_,⟨y'.weaker _ b _ n,b₀⟩,e⟩,(t y').mpr ⟨_,y'.weaker _ b _ (i.trans d),l⟩⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
