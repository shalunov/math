import RelayParametersFixed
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

def portableLaw (P : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop) :=
  codesIn (fun V H r => P V H (r 0) (r 1))

noncomputable def codeOf {P : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop} (p : portableLaw P) :=
  Classical.choose p

theorem PrefixView.pass [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    {J : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop}
    (j : portableLaw J) (u : codeOf j ∈ l) {n : Nat}
    (t : towerPool V P B n) (t₀ : V.mem B H)
    (k₀ : ∀ V : ZFCModel.{0}, ∀ H, SetAlgebra V H → allSubsets V H →
      V.mem (omegaTower V n) H → J V H V.omega V.empty) :
    J E (readDomain e D G₀) E.omega E.empty := by
  obtain ⟨r,m,w,z,b⟩ := v.parameters
  have eq : ∀ V : ZFCModel.{0}, ∀ H, V.isTrans H → ∀ r : Nat → V.obj,
      (∀ n, V.mem (r n) H) → (Sat V H r (codeOf j) ↔ J V H (r 0) (r 1)) :=
    Classical.choose_spec j
  have dom := v.realized.2.2.2.2.2
  rw [←w,←z]
  apply (eq E _ v.realized.1 (localValue e G₀ f ∘ r)
    (fun a => (dom _).mpr ⟨_,m a,rfl⟩)).mp
  apply v.transfer u m
  intro Z i I g
  let a := s₁.before g
  let N := s₁.site
  have h := ambient_algebra N a v.large v.carrier i
  have d := (ambient_semantics N a i).domain
  have s : V.sub N.carrier P := by
    have c : N.carrier = Q := graph_carrier _
    rw [c]
    exact fun _ l => ((s₁.left _).mp l).1
  obtain ⟨x,i₀,y⟩ := t N s a
  apply (eq _ _ h.trans (a.name ∘ r)
    (fun m' => (d _).mpr ⟨_,v.w.c.hull.inside _ (m m'),rfl⟩)).mpr
  have q : (a.name ∘ r) 0 = (extension N a).omega := (b I g).1
  have q' : (a.name ∘ r) 1 = (extension N a).empty := (b I g).2
  exact (congrArg₂ (J (extension N a) (a.name Z)) q q').mpr
    (k₀ _ _ h (ambient_subsets N a v.large v.carrier i)
      ((d _).mpr ⟨_,v.large.transitive _ t₀ _ i₀,y⟩))

theorem PrefixView.roster [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l)
    (u : codeOf (P := assignmentBank) assignment_code ∈ l)
    (t : towerPool V P B 4) (t₀ : V.mem B H) :
    ∃ X P, FirstTrace.Roster E (readDomain e D G₀) X P :=
  (assignment_roster (v.fragment sp b)).mp
    (v.pass (J := assignmentBank) assignment_code u t t₀ (fun _ _ => bank_ambient))

end IU13B2.Dyadic.InternalTree.Loom
