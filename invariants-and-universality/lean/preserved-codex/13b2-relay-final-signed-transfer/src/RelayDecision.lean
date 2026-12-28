import RelayDefeat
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

theorem ciDecision : codesIn (fun V H r =>
    relativeReject V H (r 1) (r 2) (r 3) (r 4) (r 0) ∨
    ¬ ∃ b, BinaryNames.Below V (r 5) b (r 0) ∧ relativeReject V H (r 1) (r 2) (r 3) (r 4) b) :=
  ciOr (ciRelativeReject 1 2 3 4 0) (ciNot (ciPossible 5 0 (ciRelativeReject 2 3 4 5 0)))

noncomputable def decisionRequests : List Formula := [request ciDecision,request ciTrim]

theorem PrefixView.rejects [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (m : ∀ φ ∈ decisionRequests, φ ∈ l) : RejectCut E (readDomain e D G₀) := by
  have h := v.realized.1
  have c : trims E (readDomain e D G₀) := fun _ J a j =>
    v.accept ciTrim (m _ (by simp [decisionRequests])) _ a (E.env J) (fun _ => j)
  intro P X Q B p x q b
  obtain ⟨_,r,u⟩ := v.accept ciDecision (m _ (by simp [decisionRequests])) _ p
    (push E.omega (push X (push Q (push B (E.env P)))))
    (in_push _ (in_push _ (in_push _ (in_push _ (fun _ => p) b) q) x) v.realized.2.2.1)
  refine ⟨_,r,fun a => (u _).trans (and_congr_right fun i => ?_)⟩
  exact or_congr (reject_exact h c (h _ p _ i) q) (not_congr
    (exists_congr fun _ => and_congr_right fun j => reject_exact h c (h _ p _ j.1) q))

noncomputable def liftRequests : List Formula :=
  packetRequests ++ (nameRequests ++ (countRequests ++ (pinRequests ++ decisionRequests)))

theorem PrefixView.candidate [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (j : ∀ φ ∈ liftRequests, φ ∈ l) :
    CandidateOps E (readDomain e D G₀) ∧ CoveredCut E (readDomain e D G₀) := by
  have r := v.name_ops sp b (fun _ m =>
    j _ (List.mem_append_left _ (List.mem_append_right _ m)))
    (fun _ m => j _ (List.mem_append_right _ (List.mem_append_left _ m)))
  have t := fun {φ} m => j φ (List.mem_append_right _ (List.mem_append_right _ m))
  obtain ⟨u,y⟩ := v.count_ops sp b (fun _ m => t (List.mem_append_left _ m))
  obtain ⟨x,a,d⟩ := v.controls sp b (fun _ m => t
    (List.mem_append_right _ (List.mem_append_left _ m)))
  exact ⟨⟨⟨r,u,x,y,a⟩,v.rejects (fun _ m => t (List.mem_append_right _ (List.mem_append_right _ m)))⟩,d⟩

end IU13B2.Dyadic.InternalTree.Loom
