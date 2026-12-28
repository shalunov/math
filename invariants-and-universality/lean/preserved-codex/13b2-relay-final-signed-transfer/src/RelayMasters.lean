import RelayWeak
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

noncomputable def firstRequests : List Formula :=
  [codeOf (P := assignmentBank) assignment_code,codeOf start_code]

def hasFirstMasters (V : ZFCModel.{0}) (U : V.obj) :=
  ∃ X P, FirstTrace.Roster V U X P ∧ (∃ p, V.mem p P) ∧
    ∀ p, V.mem p P → ∃ F f, Walk V P U p f ∧ FirstMaster V U X P p F f (V.sUnion F) ∧
    ∀ G, ∀ _ : Generic (first V) G, V.sUnion F ∈ G ↔ RestrictsTo V P F G

theorem PrefixView.masters [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms (fragmentList ++ (firstRequests ++ l)) e G G₀)
    (sp : splitData V A) (t : towerPool V P B 4) (t₀ : V.mem B H) :
    hasFirstMasters E (readDomain e D G₀) := by
  obtain ⟨X,P,r⟩ := v.roster sp (fun _ m => List.mem_append_left _ m)
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self))) t t₀
  have z := v.pass start_code (List.mem_append_right _ (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self))) t t₀ (fun _ _ => start_ambient)
  refine ⟨_,_,r,entry_start r z,?_⟩
  intro p i
  obtain ⟨F,w,d,m⟩ := first_coordinate_master r v.realized.2.2.2.1 i
  exact ⟨_,_,d,m,fun _ g => m.trace_iff g⟩

theorem simultaneous_masters [Countable V.obj]
    (w : Rise.Ready V P L A) (s : selectedChecks V P L H A U f forms (firstRequests ++ l))
    (h : Universe V k χ H) (d₀ : V.Product U U D)
    (t : towerPool V P B 4) (t₀ : V.mem B H)
    (i : LocalFilter V (V.app f P) (V.app f L) U I) (vis : Visible e G₀ I)
    (st : Cross.Stage V P L T D₀ Q R a) (m : V.mem a A) :
    ∃ F, Visible e F (segment V I (V.app f Q)) ∧
      hasFirstMasters E (readDomain e D F) := by
  obtain ⟨F,z,v⟩ := candidate_view w s h st m d₀ i vis
  exact ⟨F,z,v.masters s.2.2 t t₀⟩

end IU13B2.Dyadic.InternalTree.Loom
