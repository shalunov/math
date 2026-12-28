import LoomTrueTest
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}
variable {T₁ π₀ Z J : V.obj} {forms : List Formula}

variable {X₁ Y₁ : V.obj} {M : Presentation O}

def OutputTest (V : ZFCModel.{0}) (π X₁ Y₁ T₁ S π₀ d r X Y v n K g : V.obj) :=
  BorelC V K ∧ BorelMap V g ∧ ∃ f, Machine V π X₁ Y₁ T₁ S f ∧
    ∀ t, V.mem t (C V) →
      (V.mem t K ↔ OnTrace V π₀ d r X Y n (SetOf V (V.app f t))) ∧
      ∀ i, V.mem i V.omega → (V.mem i (V.app g t) ↔ Scan V π₀ v (SetOf V (V.app f t)) i)

theorem output_test (z : ∃ f, Machine V π X₁ Y₁ T₁ S f) (a : V.mem d (C V))
    (π₀ r X Y v n : V.obj) : ∃ K g, OutputTest V π X₁ Y₁ T₁ S π₀ d r X Y v n K g := by
  obtain ⟨l,j⟩ := z
  obtain ⟨K,k,y⟩ := pull_event j.1 (event_trace π₀ r X Y n a)
  obtain ⟨g,t,u⟩ := scanner V π₀ v
  obtain ⟨s,z,e⟩ := compose j.1 (borel_map t)
  refine ⟨K,s,k,z,l,j,fun _ i => ⟨y _ i,?_⟩⟩
  rw [e _ i]
  exact u _ (j.1.1.2 _ i).1

end IU13B2.Dyadic.InternalTree.Loom
