import RelayShortWord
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

def castsVote (V : ZFCModel.{0}) (H X R K t i : V.obj) (β : Prop) :=
  ∃ F, V.mem F H ∧ (∀ x, V.mem x X → (V.mem x F ↔ Dark V X R K t F x)) ∧
    (V.mem i F ↔ β)

theorem ciDark (X R K t F x : Nat) :
    codesIn (fun V _ s => Dark V (s X) (s R) (s K) (s t) (s F) (s x)) :=
  ciAnd (ciNot (ciBex t (ciEntry (K+1) (x+1) 0)))
    (ciNot (ciBex X (ciAnd (ciEntry (R+1) (x+1) 0) (ciMem 0 (F+1)))))

theorem ciConstant (β : Prop) : codesIn (fun _ _ _ => β) := by
  by_cases h : β
  · exact ciChange (ciEq 0 0) (fun _ _ _ _ _ => iff_of_true rfl h)
  exact ciChange (ciNot (ciEq 0 0)) (fun _ _ _ _ _ => iff_of_false (fun k => k rfl) h)

theorem ciCasts (β : Prop) : codesIn
    (fun V H r => castsVote V H (r 0) (r 1) (r 2) (r 3) (r 4) β) :=
  ciSome (ciAnd (ciBall 1 (ciIff (ciMem 0 1) (ciDark 2 3 4 5 1 0)))
    (ciIff (ciMem 5 0) (ciConstant β)))

theorem ambient_vote (d : Circuit V X R B g) (m : V.mem i X)
    (u : V.mem X H) (v : allSubsets V H) :
    castsVote V H X R K t i β ↔ (Lit V X R K t i ↔ β) := by
  constructor
  · rintro ⟨F,_,h,k⟩
    have j : Settled V X R K t X F := ⟨⟨refl _,fun _ _ _ a _ => a⟩,h⟩
    exact (settled_iff d j m).symm.trans k
  intro w
  obtain ⟨F,u',l⟩ := solved d K t
  exact ⟨F,v _ u _ (fun _ z => ((l _).mp z).1),u'.2,(settled_iff d u' m).trans w⟩

end IU13B2.Dyadic.InternalTree.Loom
