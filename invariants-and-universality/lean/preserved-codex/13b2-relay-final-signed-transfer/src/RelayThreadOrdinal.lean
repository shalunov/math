import RelayThreadAdvance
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

theorem Reindex.thread_to [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (cl : Clock V A Ω ρ δ) (o : V.Ordinal δ) (sub : V.sub δ V.omegaTwo)
    (j₀ : V.mem J δ) (j₁ : V.mem J A) (r : reaches V P L A U f ρ J)
    (i₀ : V.mem i A) (l : V.sub i J) (i₁ : V.mem i δ) : thread V P L A U f ρ i J := by
  have c := o.1 _ j₀
  have d := ord_mem o j₀
  have s : V.sub J V.omegaTwo := fun _ x => sub _ (c _ x)
  rcases o.2.2 _ _ i₁ j₀ with rfl|ij|ji
  · exact cl.thread_identity sys.iter _ _ _
  · rcases split_ord d s with h|⟨k,u,rfl⟩
    · exact w.thread_limit (cl.below o j₀) sys (.inl (cl.inside _ j₁ j₀)) req d s
        (.inl (sub _ j₀)) j₁ h r ij i₀
    have k₀ := s _ u
    have k₁ := w.basic.2.2.2.2.1 _ k₀ j₁
    have ik : V.sub i k := ((V.mem_succ _ _).mp ij).elim
      (V.laws.omegaTwo_spec.1.1.2.1 _ k₀ _) (fun g => g ▸ refl _)
    exact cl.join sys.iter sub i₀ k₁ (c _ u) i₁ ik (r _ _ ij i₀ u k₁ ik)
      (w.thread_next sys cl sub k₁ (c _ u))
  exact (not_self (l _ ji)).elim

def threadGap (V : ZFCModel.{0}) (P L A U f ρ w z δ j : V.obj) :=
  V.mem j A ∧ ∃ i, V.mem i δ ∧ V.mem i A ∧ V.sub i j ∧ ¬ traverse V P L A U f ρ w z i j

theorem Reindex.all_threads [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (req : ∀ θ ∈ priorRequests, θ ∈ forms)
    (cl : Clock V A Ω ρ δ) (o : V.Ordinal δ) (sub : V.sub δ V.omegaTwo) :
    reaches V P L A U f ρ δ := by
  obtain ⟨B,p⟩ := V.cut δ (push P (push L (push A (push U (push f (push ρ (push V.omega
    (push V.empty (V.env δ)))))))))
    (fun s => threadGap V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 0)) (by
      unfold threadGap
      apply ZFCModel.D.both
      · apply ZFCModel.D.atom
      apply ZFCModel.D.some
      exact ZFCModel.D.both (ZFCModel.D.atom V 0 10) (ZFCModel.D.both (ZFCModel.D.atom V 0 4)
        (ZFCModel.D.both (ZFCModel.D.sub V 0 1) (ZFCModel.D.neg (dTraverse V 2 3 4 5 6 7 8 9 0 1)))))
  change ∀ j, V.mem j B ↔ V.mem j δ ∧ threadGap V P L A U f ρ V.omega V.empty δ j at p
  intro i j i₀ i₁ j₀ j₁ h
  by_contra no
  obtain ⟨x,y,min⟩ := V.laws.foundation _ (nonempty_set ((p _).mpr ⟨j₀,j₁,i,i₀,i₁,h,no⟩))
  obtain ⟨x₀,x₁,z,v,z₁,l,n⟩ := (p _).mp y
  apply n
  have s := o.1 _ x₀
  exact w.thread_to sys req cl o sub x₀ x₁ (fun _ _ z' a b c d => Classical.byContradiction
    fun u => min _ b ((p _).mpr ⟨s _ b,c,_,s _ z',a,d,u⟩)) z₁ l v

end IU13B2.Dyadic.InternalTree.Loom
