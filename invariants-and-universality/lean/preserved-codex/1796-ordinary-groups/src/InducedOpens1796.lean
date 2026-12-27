import RelationTraces1796

noncomputable section
namespace IU1796.OrdinaryGroups
open Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Groups
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {H : FilterOn M Cube.Condition.{u}}
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
variable {m : Interpretation G K fixedTheta} {D A : WTests.{u}} {d : Local M D} {a : Local M A}

def Matches (X F V W : SetObj.{u}) :=
  ∀ x ∈ X, ∀ y, pairSet x y ∈ F → (x ∈ V ↔ y ∈ W)

def Subspace (X S T F : SetObj.{u}) :=
  (∀ W ∈ T, ∃ V ∈ S, Matches X F V W) ∧
  (∀ V ∈ S, ∃ W ∈ T, Matches X F V W)

def SetEmbedding (X S R Y T P F : SetObj.{u}) :=
  SetFunction X Y F ∧
  (∀ x x' y, pairSet x y ∈ F → pairSet x' y ∈ F → PSet.Equiv x x') ∧
  (∀ x y z x' y' z', MulAt R x y z → pairSet x x' ∈ F → pairSet y y' ∈ F →
    pairSet z z' ∈ F → MulAt P x' y' z') ∧ Subspace X S T F

def OpenTraces (H : FilterOn M Cube.Condition.{u}) (f : Points G a →* Points G d) :=
  (∀ W ∈ opens H D, ∃ V ∈ opens H A, pull H G a V = f ⁻¹' pull H G d W) ∧
  (∀ V ∈ opens H A, ∃ W ∈ opens H D, pull H G a V = f ⁻¹' pull H G d W)

theorem image_complement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (i : IsInducing f) {V : Set X} (o : IsOpen V) :
    V = f ⁻¹' interior {y | ∀ x, f x = y → x ∈ V} := by
  obtain ⟨W,hw,rfl⟩ := i.isOpen_iff.mp o
  have e : W ⊆ {y | ∀ x, f x = y → x ∈ f ⁻¹' W} := by
    intro y hy x h
    exact Set.mem_preimage.mpr (h.symm ▸ hy)
  exact Set.Subset.antisymm (Set.preimage_mono (interior_maximal e hw))
    fun x hx => (show f x ∈ {y | ∀ z, f z = y → z ∈ f ⁻¹' W} from interior_subset hx) x rfl

theorem open_traces (l : Linked H m) (s : Base G a) (t : Base G d)
    (ra : ReadsOpen G A) (rd : ReadsOpen G D) (k : Relations G) (ho : Own M D)
    (u : Interiors G) {f : Points G a →* Points G d} {F : W.{u}} (c : Codes f F) :
    letI := s.basis.topology
    letI := t.basis.topology
    IsEmbedding f → OpenTraces H f := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  intro h
  obtain ⟨hf,hb⟩ := k.1 _ c.1
  constructor
  · intro W hw
    obtain ⟨w,_,op⟩ := (topology_iff l t rd _).mp hw
    have v := trace_relation l k a d _ hf (fun x y => f x = y) c.at w
    have eq : {x | ∀ y, f x = y → pt H y ∈ W} = f ⁻¹' pull H G d W := by
      ext x
      exact ⟨fun e => e _ rfl,fun e y p => p ▸ (show pt H (f x) ∈ W from e)⟩
    rw [eq] at v
    exact open_of_trace l s ra v (op.preimage h.continuous)
  · intro V hv
    obtain ⟨w,_,op⟩ := (topology_iff l s ra _).mp hv
    have v := trace_relation l k d a _ hb (fun y x => f x = y)
      (fun y x z r e g => c.at x y r z g e) w
    obtain ⟨W,hw,b⟩ := named_interior_of l t ho u rd v
    exact ⟨_,hw,by rw [b]; exact image_complement h.isInducing op⟩

end IU1796.OrdinaryGroups
