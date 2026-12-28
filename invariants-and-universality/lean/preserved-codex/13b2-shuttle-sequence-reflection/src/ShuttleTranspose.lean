import ShuttleRenaming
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

theorem Renames.transpose (r : Renames V X L K Y L' K' g) :
    ∃ v, Renames V Y L' K' X L K v ∧ ∀ i j, V.mem i X → V.mem j Y →
      (V.atPair v j i ↔ V.atPair g i j) := by
  obtain ⟨v,k⟩ := V.relate Y X (V.env g) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  have d (i j) (a : V.mem i X) (b : V.mem j Y) : V.atPair v j i ↔ V.atPair g i j :=
    k.2 _ _ b a
  refine ⟨v,⟨?_,?_,?_,?_,?_,?_⟩,d⟩
  · intro i b
    obtain ⟨_,a,l⟩ := r.onto _ b
    exact ⟨_,a,(d _ _ a b).mpr l⟩
  · intro i a
    obtain ⟨_,b,l⟩ := r.total _ a
    exact ⟨_,b,(d _ _ a b).mpr l⟩
  · exact fun _ _ _ b a c l m => r.exactPair _ _ _ a c b ((d _ _ a b).mp l) ((d _ _ c b).mp m)
  · exact fun _ _ _ b a c l m => r.unique _ _ _ c b a ((d _ _ c b).mp l) ((d _ _ c a).mp m)
  · exact fun _ _ _ _ a b c e l m => (r.edge _ _ _ _ c e a b
      ((d _ _ c a).mp l) ((d _ _ e b).mp m)).symm
  exact fun _ _ _ a b c l => (r.bit _ _ _ b a c ((d _ _ b a).mp l)).symm

theorem Renames.copy (r : Renames V X L K Y L' K' g) (B : V.obj) :
    ∃ D, V.sub D Y ∧ ∀ i j, V.mem i X → V.mem j Y → V.atPair g i j →
      (V.mem i B ↔ V.mem j D) := by
  obtain ⟨D,k⟩ := V.cut Y (push X (push g (V.env B)))
    (fun s => ∃ i, V.mem i (s 1) ∧ V.atPair (s 2) i (s 0) ∧ V.mem i (s 3)) (by int16410)
  refine ⟨D,fun _ h => ((k _).mp h).1,?_⟩
  intro i j a b l
  refine ⟨fun w => (k _).mpr ⟨b,i,a,l,w⟩,?_⟩
  intro u
  obtain ⟨_,_,h,e,q⟩ := (k _).mp u
  exact r.exactPair _ _ _ h a b e l ▸ q

end IU13B2.Dyadic.InternalTree.Loom
