import RelayComposition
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

def diffCode : Formula := .imp (.mem 0 1) .bot

def fragmentList : List Formula :=
  [algebraSentence,cutSentence diffCode,cutSentence (subset 1 0),
    cutSentence (subset 0 1),cutSentence joinGraph]

theorem read_subset (h : V.isTrans H) (r : Nat → V.obj) (i j : Nat) (m : V.mem (r i) H) :
    Sat V H r (subset i j) ↔ V.sub (r i) (r j) :=
  ⟨fun q x l => q x (h _ m _ l) l,fun q x _ l => q x l⟩

theorem witnessed_fragment (h : SetAlgebra V H) (ω : V.mem V.omega H) (z : splitData V H)
    (k : ∀ φ, cutSentence φ ∈ fragmentList → admitsCut V H φ) :
    FirstTrace.Fragment V H := by
  refine ⟨h.trans,ω,h.pair,h.join,?_,h.product,?_,?_,comp_closed h
    (k joinGraph (by simp [fragmentList])),z⟩
  · intro a b i j
    obtain ⟨d,m,u⟩ := k diffCode (by simp [fragmentList]) _ i (V.env b) (fun _ => j)
    exact ⟨d,m,u⟩
  · intro a b i j
    obtain ⟨d,m,u⟩ := k (subset 1 0) (by simp [fragmentList]) _ i (V.env b) (fun _ => j)
    exact ⟨_,m,fun x => (u _).trans (and_congr_right fun _ =>
      read_subset h.trans (push x (V.env b)) 1 0 j)⟩
  intro a b i j
  obtain ⟨d,m,u⟩ := k (subset 0 1) (by simp [fragmentList]) _ i (V.env b) (fun _ => j)
  exact ⟨_,m,fun x => (u _).trans (and_congr_right fun w =>
    read_subset h.trans (push x (V.env b)) 0 1 (h.trans _ i _ w))⟩

theorem PrefixView.fragment [Countable V.obj]
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (sp : splitData V A) (b : ∀ φ ∈ fragmentList, φ ∈ l) :
    FirstTrace.Fragment E (readDomain e D G₀) :=
  witnessed_fragment (v.algebra (b _ (by simp [fragmentList])))
    v.realized.2.2.1 (split_up e v.w.c sp v.realized.2.1)
    (fun _ m => v.separates (b _ m))

end IU13B2.Dyadic.InternalTree.Loom
