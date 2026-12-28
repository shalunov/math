import RelayBasis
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

theorem PrefixView.basis [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (j : codeOf necessities_code ∈ l) : Basis E (readDomain e D G₀) :=
  exact_basis (v.fragment sp b) (v.strengthen necessities_code j
    (fun _ _ h p m a => ⟨ambient_choices h p m a,ambient_sections h p,ambient_placement h p m⟩))

def reflectsTrees (V : ZFCModel.{0}) (U : V.obj) :=
  Basis V U ∧ ∀ t e, V.mem t U → V.mem e U →
    ((∃ b, Branch V t e b) ↔ ∃ b, V.mem b U ∧ Branch V t e b) ∧
      ((¬∃ b, V.mem b U ∧ Branch V t e b) →
        ∃ R f, V.mem R U ∧ V.mem f U ∧ Rank V t e R f)

noncomputable def rankRequests : List Formula := secondRequests ++ [codeOf necessities_code]

theorem simultaneous_ranks [Countable V.obj]
    (w : Rise.Ready V P L A) (s : selectedChecks V P L H A U f forms (rankRequests ++ l))
    (h : Universe V k χ H) (d₀ : V.Product U U D)
    (t : towerPool V P B 8) (t₀ : V.mem B H)
    (i : LocalFilter V (V.app f P) (V.app f L) U I) (vis : Visible e G₀ I)
    (st : Cross.Stage V P L T D₀ Q R a) (m : V.mem a A) :
    ∃ F, Visible e F (segment V I (V.app f Q)) ∧
      hasStages E (readDomain e D F) ∧ reflectsTrees E (readDomain e D F) := by
  obtain ⟨F,z,v⟩ := candidate_view w s h st m d₀ i vis
  have g := v.basis s.2.2 (fun _ a => List.mem_append_left _ a)
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)))
  exact ⟨F,z,v.shelves_value s.2.2 (fun _ a => List.mem_append_left _ a)
    (fun _ a => List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ a))) t t₀,
    g,fun _ _ x y => ⟨InternalTree.reflect_branch g x y,local_rank g x y⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
