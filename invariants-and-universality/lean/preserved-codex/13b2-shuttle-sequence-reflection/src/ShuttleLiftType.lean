import ShuttleGenericLabel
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

def overNames (V : ZFCModel.{0}) (φ : Formula) (s : Nat → V.obj) :=
  ∃ N u, genericLabel V (s 2) N ∧ Checked V (s 2) (s 3) u ∧
    Interpret V (s 1) (push N (push u (fun n => s (n+4)))) φ (s 0)

theorem dOverNames (V : ZFCModel.{0}) (φ : Formula) : V.D (overNames V φ) := by
  unfold overNames
  apply ZFCModel.D.some
  apply ZFCModel.D.some
  apply ZFCModel.D.both (dGenericLabel V 4 1)
  apply ZFCModel.D.both (dChecked V 4 5 0)
  apply (dInterpret V φ 3 2 (fun | 0 => 1 | 1 => 0 | n+2 => n+6)).congr
  intro s
  have r : (fun i => s ((fun | 0 => 1 | 1 => 0 | n+2 => n+6) i)) =
      push (s 1) (push (s 0) (fun n => s (n+6))) := by
    funext i
    rcases i with _|_|i <;> rfl
  rw [r]

def nameEnvironment (M : Presentation O) (p x : V.obj) (s : Nat → V.obj) :=
  push p (push M.edges (push M.carrier (push x s)))

theorem name_truth (M : Presentation O) (g : Generic O G) (φ : Formula)
    (x : V.obj) (s : Nat → V.obj) :
    φ.holds (extension M g).mem
      (push (filterObj M g) (push ((checkInclusion M g).j x) (g.name ∘ s))) ↔
    ∃ p ∈ G, overNames V φ (nameEnvironment M p x s) := by
  have truth (N u) (m : genericLabel V M.carrier N) (a : Checked V M.carrier x u) :
      φ.holds (extension M g).mem
        (push (filterObj M g) (push ((checkInclusion M g).j x) (g.name ∘ s))) ↔
      ∃ p ∈ G, Interpret V M.edges (push N (push u s)) φ p := by
    have t := satisfaction M g φ (push N (push u s))
    rw [on_push,on_push,label_interpretation M m g,←check_eq M g a] at t
    exact t
  constructor
  · intro h
    obtain ⟨N,m⟩ := generic_label V M.carrier
    obtain ⟨u,a⟩ := labels_total V M.carrier x
    obtain ⟨p,i,k⟩ := (truth _ _ m a).mp h
    exact ⟨p,i,N,u,m,a,k⟩
  rintro ⟨p,i,N,u,m,a,k⟩
  exact (truth _ _ m a).mpr ⟨p,i,k⟩

end IU13B2.Dyadic.InternalTree.Loom
