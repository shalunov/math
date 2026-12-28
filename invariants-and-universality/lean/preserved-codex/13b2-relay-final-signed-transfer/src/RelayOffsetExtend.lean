import RelayOffsetImage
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

theorem OffsetGraph.next (t : OffsetGraph V a f) (m : V.mem a V.omegaTwo)
    (q : V.mem i V.omegaTwo) (h : ∀ x, V.mem x i → ∃ y, V.atPair f x y) :
    ∃ y, V.atPair f i y := by
  obtain ⟨y,v,z⟩ := t.image m q h
  let g := V.adjoin f (V.ordered i y)
  have edit (x u) : V.atPair g x u ↔ V.atPair f x u ∨ x = i ∧ u = y := by
    refine (V.adjoin_iff _ _ _).trans (or_congr Iff.rfl ⟨fun a => ordered_inj (M := V) a,?_⟩)
    rintro ⟨rfl,rfl⟩
    rfl
  by_cases e : ∃ u, V.atPair f i u
  · exact e
  have safe (x u) (r : V.atPair g x u) : ¬ V.mem i x := by
    intro k
    rcases (edit x u).mp r with b|⟨rfl,rfl⟩
    · exact e ((t.good _ _ b).2.2.1 _ k)
    exact not_self k
  refine ⟨y,t.total g ?_ _ _ ((edit _ _).mpr (.inr ⟨rfl,rfl⟩))⟩
  intro x u r
  have child (b) : (∃ j, V.mem j x ∧ V.atPair g j b) ↔ ∃ j, V.mem j x ∧ V.atPair f j b := by
    refine exists_congr fun j => and_congr_right fun a₀ => ?_
    rw [edit]
    exact or_iff_left fun e' => safe _ _ r (e'.1 ▸ a₀)
  have vals (k : ∀ j, V.mem j x → ∃ u, V.atPair f j u) (j) (d : V.mem j x) :
      ∃ b, V.atPair g j b := by
    obtain ⟨b,y⟩ := k _ d
    exact ⟨b,(edit _ _).mpr (.inl y)⟩
  rcases (edit _ _).mp r with b|⟨rfl,rfl⟩
  · obtain ⟨j,k,l,n⟩ := t.good _ _ b
    exact ⟨j,k,vals l,fun b => (n b).trans (or_congr Iff.rfl (child b).symm)⟩
  exact ⟨q,v,vals h,fun b => (z b).trans (or_congr Iff.rfl (child b).symm)⟩

theorem OffsetGraph.whole (t : OffsetGraph V a f) (m : V.mem a V.omegaTwo) :
    ∀ i, V.mem i V.omegaTwo → ∃ y, V.atPair f i y := by
  intro i q
  by_contra n
  obtain ⟨B,r⟩ := V.cut V.omegaTwo (V.env f)
    (fun s => ¬∃ y, V.atPair (s 1) (s 0) y) (by int16410)
  change ∀ x, V.mem x B ↔ V.mem x V.omegaTwo ∧ ¬∃ y, V.atPair f x y at r
  obtain ⟨x,j,h⟩ := V.laws.foundation B (fun w => V.laws.empty_spec i (w ▸ (r _).mpr ⟨q,n⟩))
  obtain ⟨l,k⟩ := (r _).mp j
  exact k (t.next m l (fun y d => Classical.byContradiction fun b => h _ d
    ((r _).mpr ⟨V.laws.omegaTwo_spec.1.1.1 _ l _ d,b⟩)))

end IU13B2.Dyadic.InternalTree.Loom
