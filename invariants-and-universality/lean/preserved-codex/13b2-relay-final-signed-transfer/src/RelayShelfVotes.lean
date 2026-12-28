import RelayHonestSound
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem Elector.from_generic [Countable V.obj] (h : Elector M A G)
    (s : ∀ i, V.mem (r₀ i) A) (d : askCut V (choosable V φ) A)
    (u : ∀ {I}, ∀ g : Generic O I, φ.holds (extension M g).mem (g.name ∘ r₀)) :
    atVote M G r₀ φ := by
  obtain ⟨p,i,a|a⟩ := h.decide s d
  · exact ⟨p,i,a⟩
  have k := (M.valid p).mp (h.localF.inside _ i).2
  obtain ⟨I,g,y⟩ := generate O k
  obtain ⟨q,j,t⟩ := (satisfaction M g φ r₀).mp (u g)
  obtain ⟨w,_,v,b⟩ := g.directed _ y _ j
  exact (a _ ((M.edge _ _).mpr v) (lower_vote M b t)).elim

def universalVotes (V : ZFCModel.{0}) (l : List Formula) (A : V.obj) :=
  (∀ φ ∈ l, askCut V (choosable V φ) A) ∧
    ∀ P, V.mem P A → (∃ N, V.mem N A ∧ genericLabel V P N) ∧
      ∃ a, V.mem a A ∧ Checked V P V.omega a

theorem asks_all (V : ZFCModel.{0}) (l : List Formula) :
    Needs V (fun A => ∀ φ ∈ l, askCut V (choosable V φ) A) := by
  induction l with
  | nil => exact ⟨[],fun _ _ _ i => (List.not_mem_nil i).elim⟩
  | cons φ l ih =>
    apply ((ask_decide V φ).both ih).gives
    intro A h ψ i
    rcases List.mem_cons.mp i with rfl|k
    · exact h.1
    exact h.2 _ k

theorem needsVotes (V : ZFCModel.{0}) (l : List Formula) :
    Needs V (fun A => V.mem V.omega A → universalVotes V l A) := by
  have x := needsFour (V := V) (fun P _ _ _ N => genericLabel V P N) (dGenericLabel V 1 0)
  have y := needsFour (V := V) (fun P X _ _ a => Checked V P X a) (dChecked V 1 2 0)
  apply ((asks_all V l).both (x.both y)).gives
  rintro A ⟨i,j,k⟩ h
  exact ⟨i,fun P p => ⟨j _ _ _ _ p p p p (generic_label V P),
    k _ _ _ _ p h p p (labels_total V P V.omega)⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
