import IU13BPairItinerary

namespace IU13B1.PairedCuts
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

variable {B₁ D₀ g₁ h : V.obj}
variable (it : Iteration V P L T D₀)
    (oJ : V.Ordinal J) (sJ : V.sub J V.omegaTwo)
    (progress : Advances V P L A J) (ret : Retrieval V P L A)
    (pa : V.mem P A) (nw : V.Map w V.omega A)

include it oJ in
theorem preserve_times
    (tr : Trail V P L A J w f g₁ h B) (onto : V.Onto w V.omega A)
    (prep : ∀ n, V.mem n V.omega → Prepared V P L A (V.app f n) (V.app g₁ n))
    (ag : ∀ n, V.mem n V.omega → Bank13B2.Prefix V q (V.app f n) (V.app g₁ n))
    (ct : Cut V P J R) (mq : V.mem q R) (finalTime : Timely V R L A q J) :
    Prepared V P L A J q := by
  intro i l ia h₀ S ci x pr
  rcases l with ij|rfl
  · obtain ⟨n,v,a₀⟩ := onto _ ia
    have vn := V.laws.infinity.1.2 _ v
    have s := (tr.step _ v).2.1
    rw [a₀] at s
    have sub := s ij
    have y := (tr.tile _ vn).1
    have le : V.mem i (V.app f (V.succ n)) ∨ i = V.app f (V.succ n) := by
      rcases oJ.2.2 _ _ ij y with k|k|k
      · exact .inr k
      · exact .inl k
      exact (not_self (sub _ k)).elim
    exact prep _ vn _ le ia h₀ S ci x ((Bank13B2.shorten (ag _ vn) sub).mpr pr)
  obtain rfl := cut_unique ct ci
  obtain ⟨mp,ep⟩ := (ct _).mp mq
  obtain rfl := eq_pre pr (earlier_prefix it mp ep)
  exact finalTime

end IU13B1.PairedCuts
