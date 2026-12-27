import GroupTuple1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

open Cardinal UniformSpace IU1794 IU1796.WordHost IU1796.Selector
attribute [local instance] realSpace restricted codedSpace

/-- The body of the existing SameField existential, with its model visible. -/
def FieldAt (b : Model G K fixedTheta) :=
  ∃ (sl : Slots M C.{u}) (h : Selector.Closed M) (k : ClosedWords M)
    (F : Subfield ℝ) (hf : ∀ x : ℝ, x ∈ F ↔ RealIn G x) (pw : PowClosed G),
    (∀ w, SingleCut b sl w ↔ ∃ x : F, repr b sl hf x = w) ∧
    (∀ x y : F, x ≤ y ↔ ∀ z, Belongs z (repr b sl hf x) → Belongs z (repr b sl hf y)) ∧
    (∀ w, ArrayCut b sl w → ∃ s, Cells b sl w s ∧
      (RatCauchy s → ∃! x : F, Tendsto s atTop (𝓝 x.val))) ∧
    Suprema G ∧ FieldGraphs b sl hf pw ∧
    ∀ (p : F) (hp : 2 < p),
      RealizedFamily.{u,u} b sl h hf pw p hp ∧
      RealizedFamily.{u,u+1} b sl h hf pw p hp ∧
      StreamExclusion.{u,u+1} G F p ∧ Avoidance b sl h k hf pw p hp ∧
      ShortNames G b sl h k hf pw p hp ∧ ExactDiagrams b sl h hf pw p hp ∧
      OrdinalBanach b sl h hf pw p hp

theorem field_at : SameField G ↔ ∃ b : Model G K fixedTheta, FieldAt b := Iff.rfl

def JointOrdinary (H : FilterOn M Cube.Condition.{u}) :=
  ∃ (R : Generic M (CohenAlgebra K)) (G : Generic M C),
    Projects (regular _) H R ∧ Projects Cube.cube H G ∧
    Readout.{u,u+1} R ∧ Extended G ∧ CommonField G ∧ AllGroups G ∧
    (∃ b : Model G K fixedTheta, FieldAt b ∧ SameGround H G b ∧ Results H G) ∧
    ∀ i : Color K, ∀ n : N, In G (checked _ n) (Cube.real i) ↔
      In R (checked _ n) (Power.bits (κ := ℵ₀) (fun j => IU1637Cohen.bit ℵ₀ (i,j)))

theorem previous (p : JointOrdinary H) : JointLists H := by
  obtain ⟨R,G,u,v,r,x,c,a,⟨b,f,_⟩,e⟩ := p
  exact ⟨R,G,u,v,r,x,c,a,field_at.mpr ⟨b,f⟩,e⟩

theorem strengthen :
    ∀ᶠ M in club, ∀ H : FilterOn M Cube.Condition.{u}, JointLists H → JointOrdinary H := by
  filter_upwards [same_ground.{u},realize_on_link.{u}] with M t k H p
  obtain ⟨R,G,u,v,r,x,c,a,f,e⟩ := p
  obtain ⟨b,bf⟩ := field_at.mp f
  have w := t H G b v
  refine ⟨R,G,u,v,r,x,c,a,⟨b,bf,w,?_⟩,e⟩
  obtain ⟨m,_,l,_⟩ := w
  exact k H G m l x a

/-- The represented group direction of §17.9.6 in the same ordinary extension.
The ordinal lists concern represented packages only. -/
theorem ordinary_groups_17_9_6 (h : GCH.{u}) :
    (∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
      ∀ H : FilterOn M Cube.Condition, JointOrdinary H) ∧
    ∀ s : Hull.{u}, s.Countable → ∃ M : Hull.{u}, M.Countable ∧ s ⊆ M ∧
      ∃ H : FilterOn M Cube.Condition, JointOrdinary H := by
  have a : ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
      ∀ H : FilterOn M Cube.Condition, JointOrdinary H := by
    filter_upwards [joint_lists h,strengthen.{u}] with M k t
    exact ⟨k.1,fun H => t H (k.2 H)⟩
  refine ⟨a,fun s hs => ?_⟩
  obtain ⟨M,hc,sub,p⟩ := cofinal a hs
  obtain ⟨H⟩ := p.1 hc
  exact ⟨M,hc,sub,H,p.2 H⟩

end IU1796.OrdinaryGroups
