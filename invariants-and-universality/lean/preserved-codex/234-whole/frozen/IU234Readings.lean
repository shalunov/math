import IU234Fusion
import IU231Versions
import IUPrimeExtensionCategoryTests

/-! Common weighted copy for countably many literal Baire readings, including the empty list. -/
open Set Filter Topology Function TopologicalSpace
open InvariantsUniversality.PrimeExtension InvariantsUniversality.Resampling
noncomputable section
namespace IU234
universe u v

theorem baire_piece {Y : Type u} [TopologicalSpace Y] [SecondCountableTopology Y]
    {f : Tape → Y} (hf : BaireMap f) :
    ∃ D ∈ residual Tape, ContinuousOn f D := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨g,mg,eq⟩ := hf.version
  obtain ⟨D,hD,hg⟩ := measurable_baire_continuity mg
  exact ⟨D ∩ {x | f x = g x}, inter_mem hD eq,
    (hg.mono inter_subset_left).congr (fun _ hx => hx.2)⟩

/-- Borel postcomposition on the original map. Its Borel version is used only
to establish regularity, so the pointwise homomorphism is retained. -/
theorem baire_post {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {Y : Type v} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : Tape → X} (hf : BaireMap f)
    {g : X → Y} (mg : Measurable g) : BaireMap (g ∘ f) := by
  obtain ⟨a,ma,eq⟩ := hf.version
  intro S hS
  refine ((mg.comp ma) hS.measurableSet).baireMeasurableSet.congr ?_
  filter_upwards [eq] with x hx
  simp only [mem_preimage,comp_apply,hx]

variable {w : Weights}

def Regular (r : Reading w) : Prop :=
  ∀ n, SecondCountableTopology (r.Y n) ∧ BaireMap (fun x => r.read x n)

private theorem fuse_seq (u : ℕ → Reading w) (hu : ∀ r, Regular (u r))
    (C : Set Tape) (hC : C ∈ residual Tape) :
    ∃ h, Copy (Ew w) C h ∧ ∀ r x y, Tendsto (fun n => (u r).d n (h x) (h y)) atTop (𝓝 0) := by
  have reg (r n : ℕ) : ∃ D ∈ residual Tape, ContinuousOn (fun x => (u r).read x n) D := by
    let := (hu r n).1
    exact baire_piece (hu r n).2
  choose D hd hc using reg
  have tests : ∀ᶠ x in residual Tape, ∀ r n, x ∈ D r n :=
    eventually_countable_forall.mpr fun r => eventually_countable_forall.mpr fun n => hd r n
  obtain ⟨G,sub,hg,dg⟩ := mem_residual.mp (inter_mem hC tests)
  have gc : Good u G := fun r n => (hc r n).mono fun _ hx => (sub hx).2 r n
  obtain ⟨h,⟨cont,inj,red,ran⟩,out⟩ := fuse_dense u hg dg gc
  exact ⟨h,⟨cont,inj,red,fun x => (sub (ran x)).1⟩,out⟩

private def dummy (w : Weights) : Reading w where
  Y := fun _ => ℝ
  met := fun _ => inferInstance
  read := fun _ _ => 0
  hom := by
    intro x y _
    simp only [dist_self]
    exact tendsto_const_nhds

/-- No rank, density, collision, or selection premise enters this construction. -/
theorem weighted_common_copy {I : Type u} [Countable I] (u : I → Reading.{v} w)
    (hu : ∀ r, Regular (u r)) (C : Set Tape) (hC : C ∈ residual Tape) :
    ∃ h, Copy (Ew w) C h ∧ ∀ r x y, Tendsto (fun n => (u r).d n (h x) (h y)) atTop (𝓝 0) := by
  cases isEmpty_or_nonempty I with
  | inl empty =>
    have ok : Regular (dummy w) := by
      intro n
      change SecondCountableTopology ℝ ∧ BaireMap (fun _ : Tape => (0 : ℝ))
      exact ⟨inferInstance, fun _ ho => (continuous_const.isOpen_preimage _ ho).baireMeasurableSet⟩
    obtain ⟨h,hc,_⟩ := fuse_seq (fun _ => dummy w) (fun _ => ok) C hC
    exact ⟨h,hc,fun i => isEmptyElim i⟩
  | inr ne =>
    obtain ⟨e,onto⟩ := exists_surjective_nat I
    obtain ⟨h,hc,out⟩ := fuse_seq (u ∘ e) (fun n => hu (e n)) C hC
    refine ⟨h,hc,fun i => ?_⟩
    obtain ⟨n,rfl⟩ := onto i
    exact out n

end IU234
