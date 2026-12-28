import RelayCompare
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

def keepsChecks (V : ZFCModel.{0}) (H A : V.obj) :=
  ∀ P, V.mem P A →
    (∀ x, V.mem x A → ∃ a, V.mem a A ∧ Checked V P x a) ∧
    Finds3 V H (CheckDown V P) A ∧ Finds V H (GroundChild V P) A

theorem check_requests (h : Universe V k χ H) : Enough V H (keepsChecks V H) := by
  have r := find2 V H (fun _ p x a => Checked V p x a) H (fun _ => dChecked V)
  have l := selects_four V H (fun _ => CheckDown V) (by
    intro _ p u y t w
    exact (dChecked V p y w).both (D.atPair V u w t))
  have j := find3 V H (fun _ => GroundChild V) H (by
    intro _ p x w y
    exact (D.atom V y x).both (dChecked V p y w))
  apply (((tuples h).both r).both (l.both j)).apply
  intro A s w P i
  refine ⟨?_,fun t a b c => w.2.1 t _ a b c i,fun a b => w.2.2 w.1.1 _ a b i⟩
  intro x m
  obtain ⟨T,u,k,a,y⟩ := regular_pool h _ _ (s _ i) (s _ m)
  exact w.1.2 _ _ i m ⟨a,(Fragment.components h.transitive (h.transitive _ u _ y)).2,T,k,y⟩

theorem check_relation (V : ZFCModel.{0}) (P A : V.obj) :
    ∃ R, V.Rel A A R (Checked V P) := by
  obtain ⟨R,r⟩ := V.relate A A (V.env P) (fun s => Checked V (s 2) (s 0) (s 1))
    (by apply dChecked)
  exact ⟨R,r⟩

theorem collapse_members (d : Collapse V H A U f forms) (e : Inclusion V E)
    (i : V.mem x A) (z : E.obj) :
    E.mem z (collapsed e f x) ↔ ∃ y, V.mem y A ∧ V.mem y x ∧ collapsed e f y = z := by
  unfold collapsed
  rw [e.members]
  constructor
  · rintro ⟨b,j,rfl⟩
    obtain ⟨a,k,l,rfl⟩ := (d.graph.image i).mp j
    exact ⟨a,k,l,rfl⟩
  rintro ⟨_,j,k,rfl⟩
  exact ⟨_,(d.graph.image i).mpr ⟨_,j,k,rfl⟩,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
