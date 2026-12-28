import WeftPositions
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

theorem select_edges (V : ZFCModel.{0}) (A₁ L₁ K₁ δ X Y g : V.obj) :
    ∃ D, selected V A₁ L₁ K₁ δ X Y g D :=
  V.relate X Y (push A₁ (push L₁ (push K₁ (push δ (push V.omega (V.env g))))))
    (fun s => couple V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 0) (s 1))
    (by unfold couple; int16410)

theorem chosen_edge (p : Positions V A₁ L₁ δ X g) (h : selected V A₁ L₁ K₁ δ X Y g D)
    (m : V.mem i A₁) (r : V.mem d Y) :
    V.atPair D (V.app g i) d ↔
      (∃ j, V.mem j A₁ ∧ V.atPair g j d ∧ V.atPair L₁ i j) ∨
      ∃ n, V.mem n V.omega ∧ d = V.ordered δ n ∧ V.atPair K₁ i n := by
  apply (h.2 _ _ (p.graph.2 _ m).1 r).trans
  refine ⟨?_,fun w => ⟨_,m,(p.graph.2 _ m).2,w⟩⟩
  rintro ⟨k,l,e,b⟩
  obtain rfl := p.distinct _ _ l m (map_at p.graph e)
  exact b

def copyBack (V : ZFCModel.{0}) (A₁ F₁ g F : V.obj) :=
  ∀ i, V.mem i A₁ → (V.mem i F₁ ↔ V.mem (port V (V.app g i)) F)

theorem copy_back (m : V.Map g A₁ X) (F : V.obj) :
    ∃ F₁, copyBack V A₁ F₁ g F := by
  obtain ⟨F₁,q⟩ := V.cut A₁ (push g (push V.empty (V.env F)))
    (fun s => ∃ p, V.atPair (s 1) (s 0) p ∧ V.atPair (s 3) (s 2) p) (by int16410)
  refine ⟨F₁,?_⟩
  intro i a
  refine (q _).trans ⟨?_,fun w => ⟨a,_,(m.2 _ a).2,w⟩⟩
  rintro ⟨_,p,l,b⟩
  change V.atPair g i p at l
  rw [map_at m l]
  exact b

end IU13B2.Dyadic.InternalTree.Loom
