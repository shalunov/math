import RelayConesLaws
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

open IU11121.Hull

structure StrongSection (V : ZFCModel.{0}) (U H π : V.obj) (l : List Formula) : Prop where
  small : Count V U
  outer : FirstTrace.Fragment V U
  inner : InnerModel V U H (strongLaws l)
  grid : Grid V π
  carries : V.mem π H

theorem StrongSection.size (s : StrongSection V U H π l) : Count V H :=
  ZFCModel.trans (sub_bound (s.outer.transitive _ s.inner.inside)) s.small

theorem StrongSection.basic (s : StrongSection V U H π l) :
    FirstTrace.Fragment V H ∧ ∀ θ ∈ l, admitsCut V H θ :=
  basicLaws.section l s.inner.transitive s.inner.omega s.carries s.grid
    (fun _ i => s.inner.axioms _ (List.mem_append_right _ i))

theorem StrongSection.use (s : StrongSection V U H π l)
    {J : (V : ZFCModel.{0}) → V.obj → V.obj → V.obj → Prop} (a : portableLaw J)
    (i : codeOf a ∈ highLaws) : J V H V.omega V.empty :=
  s.inner.law a (List.mem_append_left _ i)

theorem StrongSection.basis (s : StrongSection V U H π l) : Basis V H :=
  exact_basis s.basic.1 (s.use necessities_code (by simp [highLaws]))

theorem StrongSection.first (s : StrongSection V U H π l) : hasFirstMasters V H := by
  obtain ⟨X,P,r⟩ := (assignment_roster s.basic.1).mp
    (s.use (J := assignmentBank) assignment_code (by simp [highLaws]))
  refine ⟨X,P,r,entry_start r (s.use start_code (by simp [highLaws])),?_⟩
  intro p i
  obtain ⟨F,f,w,d⟩ := first_coordinate_master r s.size i
  exact ⟨F,f,w,d,fun _ g => d.trace_iff g⟩

theorem StrongSection.stages (s : StrongSection V U H π l) : hasStages V H := by
  have m := s.first
  refine ⟨m,?_⟩
  obtain ⟨_,_,r,_⟩ := m
  intro W
  exact inside_carrier W r (s.use shelves_code (by simp [highLaws]))

theorem StrongSection.points (s : StrongSection V U H π l) (m : FirstTrace.Roster V H X P) :
    ∀ x, V.mem x X ↔ V.mem x U ∧ V.mem x (C V) := by
  intro x
  rw [m.points]
  exact ⟨fun p => ⟨s.outer.transitive _ s.inner.inside _ p.1,p.2⟩,
    fun p => ⟨s.inner.reals _ p.1 p.2,p.2⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
