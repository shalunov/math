import RelayLimitAdvance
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

theorem Reindex.to_coordinate [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (j₀ : V.mem J V.omegaTwo) (j₁ : V.mem J A) (r : spanBelow V P L A J f)
    (i₀ : V.mem i A) (l : V.sub i J) (i₁ : V.mem i V.omegaTwo) : advance V P L A f i J := by
  have c := V.laws.omegaTwo_spec.1.1
  have o := ord_mem c j₀
  have s := c.1 _ j₀
  rcases c.2.2 _ _ i₁ j₀ with rfl|ij|ji
  · exact w.identity_advance sys.iter _
  · rcases split_ord o s with d|⟨k,u,rfl⟩
    · exact w.limit_advance sys req o s (.inl j₀) j₁ d r ij i₀
    have k₀ := s _ u
    have k₁ := w.basic.2.2.2.2.1 _ k₀ j₁
    have ik : V.sub i k := ((V.mem_succ _ _).mp ij).elim
      (c.2.1 _ k₀ _) (fun g => g ▸ refl _)
    exact w.advance_trans sys.iter i₀ k₁ k₀ ik (r _ _ ij i₀ u k₁ ik)
      (w.successor_advance sys k₁ k₀)
  exact (not_self (l _ ji)).elim

def failedStep (V : ZFCModel.{0}) (P L A Ω f j : V.obj) :=
  V.mem j A ∧ ∃ i, V.mem i Ω ∧ V.mem i A ∧ V.sub i j ∧ ¬ advance V P L A f i j

theorem Reindex.all_below [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms) :
    spanBelow V P L A V.omegaTwo f := by
  obtain ⟨B,p⟩ := V.cut V.omegaTwo (push P (push L (push A (push V.omegaTwo (V.env f)))))
    (fun s => failedStep V (s 1) (s 2) (s 3) (s 4) (s 5) (s 0)) (by
      unfold failedStep
      repeat first | apply dAdvance | apply ZFCModel.D.atom | apply ZFCModel.D.sub |
                     apply ZFCModel.D.neg | apply ZFCModel.D.both | apply ZFCModel.D.some)
  change ∀ j, V.mem j B ↔ V.mem j V.omegaTwo ∧ failedStep V P L A V.omegaTwo f j at p
  intro i j i₀ i₁ j₀ j₁ h
  by_contra no
  obtain ⟨x,y,min⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨j₀,j₁,i,i₀,i₁,h,no⟩))
  obtain ⟨x₀,x₁,z,v,z₁,l,n⟩ := (p _).mp y
  apply n
  have s := V.laws.omegaTwo_spec.1.1.1 _ x₀
  exact w.to_coordinate sys req x₀ x₁ (fun _ _ z' a b c d => Classical.byContradiction
    fun u => min _ b ((p _).mpr ⟨s _ b,c,_,s _ z',a,d,u⟩)) z₁ l v

theorem Reindex.all_the_way [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (i₀ : V.mem i V.omegaTwo) (i₁ : V.mem i A) :
    advance V P L A f i V.omegaTwo :=
  w.limit_advance sys req V.laws.omegaTwo_spec.1.1 (refl _) (.inr rfl) w.height
    (fun _ u => next_coord u) (w.all_below sys req) i₀ i₁

end IU13B2.Dyadic.InternalTree.Loom
