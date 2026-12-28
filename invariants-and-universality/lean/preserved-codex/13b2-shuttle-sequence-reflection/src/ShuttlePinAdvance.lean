import ShuttlePinTruth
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

theorem CoversAt.more (c : CoversAt V R K F x) (l : V.sub F H) : CoversAt V R K H x := by
  rcases c with v|⟨v,y,a,b⟩
  · exact .inl (l _ v)
  exact .inr ⟨v,_,l _ a,b⟩

theorem Pinned.advance {Y' : E.obj} (t : Pinned V X R K J f T L)
    (b : Solved E (e.j X) (e.j R) (e.j K) (e.j J) Y')
    (i : ∀ x, V.mem x F → E.mem (e.j x) Y') (d : CheckedTo V X R K J f n F) :
    ∃ H, CheckedTo V X R K J f (V.succ n) H ∧ V.sub F H ∧
      ∀ x, V.mem x H → E.mem (e.j x) Y' := by
  have p : ∃ H, V.sub F H ∧ (∀ x, V.mem x H → E.mem (e.j x) Y') ∧
      ∀ x, V.mem x X → V.atPair f x n → CoversAt V R K H x := by
    by_cases z : ∃ x, V.mem x X ∧ V.atPair f x n
    · obtain ⟨x,a,k⟩ := z
      obtain ⟨H,m,v,w⟩ := pin_add b i a
      refine ⟨H,m,v,?_⟩
      intro y c u
      have eq := t.inj x y a c ((map_at t.seq k).trans (map_at t.seq u).symm)
      exact eq ▸ w
    exact ⟨F,refl _,i,fun _ a k => (z ⟨_,a,k⟩).elim⟩
  obtain ⟨H,m,v,w⟩ := p
  refine ⟨H,⟨V.laws.infinity.1.2 _ d.1,pin_choices b v,?_⟩,m,v⟩
  intro x j a u r
  rcases (V.mem_succ _ _).mp r with k|rfl
  · exact (d.2.2 _ _ a u k).more m
  exact w _ a u

end IU13B2.Dyadic.InternalTree.Loom
