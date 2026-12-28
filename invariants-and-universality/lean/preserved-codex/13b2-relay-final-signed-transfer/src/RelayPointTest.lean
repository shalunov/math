import RelayPointPatch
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

def pointRows (V : ZFCModel.{0}) (π X₁ Y₁ T₁ S π₀ d r X Y v n t a b : V.obj) :=
  Computed V V.omega V.empty V.one π X₁ Y₁ T₁ S t V.omega a ∧
  OnTrace V π₀ d r X Y n (SetOf V a) ∧ V.mem b (C V) ∧
    ∀ i, V.mem i V.omega → (V.mem i b ↔ Scan V π₀ v (SetOf V a) i)

theorem patch_test (h : OutputTest V π X₁ Y₁ T S k d r X Y v n K g)
    (m : V.mem t (C V)) (u : pointRows V π X₁ Y₁ T S k d r X Y v n t a b) :
    ∃ K' g', OutputTest V π X₁ Y₁ T S k d r X Y v n K' g' ∧ V.mem t K' ∧ V.app g' t = b := by
  obtain ⟨o,l,f,m₀,z⟩ := h
  obtain ⟨f',l',w,q⟩ := patch_map m₀.1 m ((V.laws.power_spec _ _).mpr u.1.1)
  obtain ⟨g',j',w',q'⟩ := patch_map l m u.2.2.1
  have old : Event V (fun x => V.mem x K) := ⟨K,o,fun _ _ => Iff.rfl⟩
  obtain ⟨K',o',k'⟩ := patch_event m old True
  refine ⟨K',g',⟨o',j',f',⟨l',?_⟩,?_⟩,(k' _ m).mpr ⟨fun _ => trivial,fun h => False.elim (h rfl)⟩,w'⟩
  · intro x h
    by_cases e : x = t
    · rw [e,w]; exact u.1
    rw [q x h e]; exact m₀.2 _ h
  intro x h
  by_cases e : x = t
  · rw [e,w,w',k' _ m]
    exact ⟨iff_of_true ⟨fun _ => trivial,fun h => False.elim (h rfl)⟩ u.2.1,u.2.2.2⟩
  rw [q x h e,q' x h e,k' _ h]
  exact ⟨(by simpa [e] using (z x h).1),(z _ h).2⟩

end IU13B2.Dyadic.InternalTree.Loom
