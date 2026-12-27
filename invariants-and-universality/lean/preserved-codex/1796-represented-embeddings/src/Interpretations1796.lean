import RestrictStreams1796

/-! Common generic interpretation of the named presentation results.
This does not identify the presentation classes with every internally
eligible host or prove a syntactic consistency transfer. -/
noncomputable section
namespace IU1796
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open InvariantsUniversality.ModelHistory FixedCardinal FixedCardinal.SectionHost Groups
universe u
variable {M : Hull.{u}}

def DenseDiagrams (G : Generic M C.{u}) : Prop :=
  GroupDiagram.Bound.{u,u+1} fixedK_uncountable.le G ∧
  (∀ A : WTests.{u}, Own M A → ∀ (a : Local M A) (s : Base G a),
    letI := s.basis.topology
    GroupDiagram.ReadsGroup G K Points.raw (multGraph A) (IU1631.graph A.U) (Points.U G a)) ∧
  ∀ (X : Type (u+1)) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    (D : Type (u+1)) [Group D] [TopologicalSpace D] (raw : X → W.{u})
    (p b : W.{u}) (V : Trace M Label.{u} → Set X)
    (f : D →* X) (d : Trace M Label.{u} → D) (L : W.{u}),
    GroupDiagram.ReadsGroup G K raw p b V → GroupDiagram.ReadsDense G K raw f d L →
    (∃ P : GroupDiagram.Data G K D, P.d = d ∧ ∀ i, P.U i = f ⁻¹' V i) ∧
    ∀ T : Set GroupIdentity, SatisfiesGroupIdentities D T ↔ SatisfiesGroupIdentities X T

def Extended (G : Generic M C.{u}) : Prop :=
  Readout.{u,u+1} G ∧ PackageResults.{u,u+1} G ∧ DenseDiagrams G ∧
  Diagram.IndexBound.{u,u+1} fixedK_uncountable.le G ∧ StreamExtent.{u,u+1} G ∧
  (∀ T, InternalLaws G T → NontrivialVariety.{u} T →
    Minimum G (fun A => CountableBased A ∧ Laws T A)) ∧
  (∀ p, RealIn G p → 2 < p → Minimum G (Presents p)) ∧
  ∀ F : Subfield ℝ, ∀ p : F, 2 < p → StreamExclusion.{u,u+1} G F p

def Joint (H : FilterOn M Cube.Condition.{u}) : Prop :=
  ∃ (R : Generic M (CohenAlgebra K)) (G : Generic M C),
    Projects (regular _) H R ∧ Projects Cube.cube H G ∧
    Readout.{u,u+1} R ∧ Extended G ∧
    ∀ i : Color K, ∀ n : N, In G (checked _ n) (Cube.real i) ↔
      In R (checked _ n) (Power.bits (κ := ℵ₀) (fun j => IU1637Cohen.bit ℵ₀ (i,j)))

theorem joint_case (h : GCH.{u}) :
    ∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
      ∀ H : FilterOn M Cube.Condition, Joint H := by
  filter_upwards [Diagram.enriched.{u,u+1} h,GroupDiagram.group_names,
    GroupDiagram.readback.{u,u+1,u+1} (B := C) K,
    GroupDiagram.bound.{u,u+1} (B := C) (θ := fixedTheta) fixedK_uncountable.le,
    stream_extent.{u,u+1},new_varieties h,new_exponents h,stream_exclusion.{u,u+1} h]
    with M p n d b s v e z
  refine ⟨p.1,fun H => ?_⟩
  obtain ⟨R,G,a,c,r,g,m,y,k⟩ := p.2 H
  exact ⟨R,G,a,c,r,⟨g,m,⟨b G g.2.2.1,n G,d G⟩,y,s G,v G,e G,z G⟩,k⟩

/-- Simultaneous result on actual generics, with the two original ordinary
implications kept in their own universe. The ambient continuum and
FaceNumbers assumptions in the second conjunct are explicit. -/
theorem interpreted_presentations_17_9_6 :
    (GCH.{u} → FixedCardinal.Positive K.{u} ∧
      (∀ᶠ M in club, (M.Countable → Nonempty (FilterOn M Cube.Condition.{u})) ∧
        ∀ H : FilterOn M Cube.Condition, Joint H) ∧
      ∀ s : Hull.{u}, s.Countable → ∃ M : Hull.{u}, M.Countable ∧ s ⊆ M ∧
        ∃ H : FilterOn M Cube.Condition, Joint H) ∧
    (K.{u} = 𝔠 → IU179.FaceNumbers K.{u} fixedTheta → Negative K.{u} ∧ ExactLists K.{u}) ∧
    ∀ κ : Cardinal.{u}, ℵ₀ ≤ κ →
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H),
      CompleteSpace H ∧ (∃ S : Set H, _root_.Dense S ∧ #↥S ≤ κ) ∧ ClarksonHost.RealClarkson 2 H ∧
      ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D],
        (∃ S : Set D, _root_.Dense S ∧ #↥S ≤ κ) → ClarksonHost.RealClarkson 2 D →
          Nonempty (D →ₗᵢ[ℝ] H) := by
  refine ⟨fun h => ⟨(ground_and_named h).1,joint_case h,?_⟩,ordinary_shkarin.{u}.2⟩
  intro s hs
  obtain ⟨M,hc,sub,p⟩ := cofinal (joint_case h) hs
  obtain ⟨H⟩ := p.1 hc
  exact ⟨M,hc,sub,H,p.2 H⟩

end IU1796
