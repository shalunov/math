import IU13BAgreement
import IU13BTwoWadgeFinish

/-! §13.B.1. No reduction can have its sequence of values on the ordinal
trees at a ground of the indicated kind with an R-generic. No assumption
of agreement, perfect sets, or analytic boundedness is used. -/
noncomputable section
namespace IU13B.Rank
open Set MeasureTheory InvariantsUniversality.BT13B InvariantsUniversality.BorelWadge
open IUActualGroundForcing IU13B.First.Ground IU13B.Internal IU13B.Height

structure Stage where
  M : Z
  P : InternalForcing M
  A : Assigned P
  B : ModelsGround M
  H : ModelsCuts M
  U : SequenceFragment M
  V : ModelsRead M
  sep : relationSep.Realize M []
  enc : Stem ↪ ℕ
  hc : carrier enc (stock A B U V) ∈ M
  ho : order enc (stock A B U V) ∈ M
  G : Set (poset enc P hc ho).Conditions
  hg : Generic (poset enc P hc ho) G

structure Traces (D : Set Square) : Prop where
  section_test : ∀ z : C, MeasurableSet {y | (z,y) ∈ D}
  piece : ∀ r : Stream, (∀ x, E x → g r x = fun _ => false) →
    ∀ j, MeasurableSet {x | x ∈ K r j ∧ (x,g r x) ∈ D}

theorem cantor {D : Set Square} (hs : ∀ z : C, MeasurableSet {y | (z,y) ∈ D})
    (ht : ∀ v : C → C, Continuous v → MeasurableSet {x | (x, v x) ∈ D}) :
    Traces D := by
  refine ⟨hs,fun r _ j => ?_⟩
  apply ((K_closed r j).measurableSet.inter (ht _ (h_continuous r j))).congr
  ext x
  exact and_congr_right fun hx => by simp only [mem_ofPred_eq,h_eq_g hx]

theorem line {D : Set (ℝ × ℝ)} (hs : ∀ z : ℝ, MeasurableSet {y | (z,y) ∈ D})
    (ht : ∀ v : ℝ → ℝ, Continuous v → MeasurableSet {x | (x, v x) ∈ D}) (n : ℕ) :
    Traces (Line.realPull D n) :=
  ⟨Line.realPull_sections D hs n, fun r he j =>
    Line.realPull_trace D ht n _ (K_closed r j) _ (g_continuousOn r j) (fun x _ => he x)⟩

variable {D : Set Square} {f : C → Square}

theorem Traces.compl (d : Traces D) : Traces Dᶜ := by
  refine ⟨fun x => (d.section_test x).compl,fun r he j => ?_⟩
  apply ((K_closed r j).measurableSet.diff (d.piece r he j)).congr
  ext x
  simp only [mem_sdiff,mem_ofPred_eq,mem_compl_iff]
  exact and_congr_right fun hx => by simp [hx]

variable (e : List ℕ ≃ ℕ)

theorem member (i : Index) : Height.code e i ∈ cantorWF e :=
  (mem_cantorWF_iff _ _).mpr ⟨hereditary e i,no_branch e i⟩

theorem thin {S : Set C} (m : MeasurableSet S) (h : S ⊆ cantorWF e) :
    {i | Height.code e i ∈ S}.Countable := by
  have : PolishSpace Bool := inferInstance
  exact bounded e m.analyticSet fun c hc => ((mem_cantorWF_iff e c).mp (h hc)).2

def x (f : C → Square) (i : Index) := (f (Height.code e i)).1
def y (f : C → Square) (i : Index) := (f (Height.code e i)).2

theorem fibers (d : Traces D) (hf : Continuous f) (eq : cantorWF e = f ⁻¹' D) (z : C) :
    {i | x e f i = z}.Countable := by
  let S := {c | (f c).1 = z ∧ (z,(f c).2) ∈ D}
  have m : MeasurableSet S :=
    (hf.fst.measurable (measurableSet_singleton z)).inter (hf.snd.measurable (d.section_test z))
  have sub : S ⊆ cantorWF e := by
    rw [eq]
    rintro c ⟨rfl,k⟩
    exact k
  apply (thin e (S := S) m sub).mono
  intro i h
  refine ⟨h,?_⟩
  have k := member e i
  rw [eq] at k
  rw [← show (f (Height.code e i)).1 = z from h]
  exact k

theorem slice (d : Traces D) (hf : Continuous f) (eq : cantorWF e = f ⁻¹' D)
    (r : Stream) (he : ∀ x, E x → g r x = fun _ => false) (j : ℕ) :
    {i | x e f i ∈ K r j ∧ y e f i = g r (x e f i)}.Countable := by
  let S := {c | ((f c).1 ∈ K r j ∧ ((f c).1,g r (f c).1) ∈ D) ∧ (f c).2 = h r j (f c).1}
  have gm : Continuous (fun c => h r j (f c).1) := (h_continuous r j).comp hf.fst
  have m : MeasurableSet S :=
    (hf.fst.measurable (d.piece r he j)).inter (isClosed_eq hf.snd gm).measurableSet
  have sub : S ⊆ cantorWF e := by
    rw [eq]
    rintro c ⟨⟨hx,k⟩,l⟩
    rw [h_eq_g hx] at l
    rw [← l] at k
    exact k
  apply (thin e (S := S) m sub).mono
  intro i k
  refine ⟨⟨k.1,?_⟩,k.2.trans (h_eq_g k.1).symm⟩
  have l := member e i
  rw [eq] at l
  rw [← show (f (Height.code e i)).2 = g r (f (Height.code e i)).1 from k.2]
  exact l

def table (f : C → Square) := sequenceSet (x e f) (y e f)

theorem excludes (d : Traces D) (hf : Continuous f) (eq : cantorWF e = f ⁻¹' D)
    (s : Stage) : table e f ∉ s.M := by
  intro hm
  let F := generic_meets s.B s.H s.U.omega_mem s.hg
  obtain ⟨j,k⟩ := one_piece s.H s.sep s.hg hm (fibers e d hf eq)
  exact k (slice e d hf eq F.stream F.fixed j)

/-- No such table can appear even if the stage is chosen separately
for each reduction. The ground is not required to be countable. -/
theorem both (d : Traces D) (hf : Continuous f) (s : Stage) (hm : table e f ∈ s.M) :
    cantorWF e ≠ f ⁻¹' D ∧ cantorWF e ≠ f ⁻¹' Dᶜ :=
  ⟨fun eq => excludes e d hf eq s hm, fun eq => excludes e d.compl hf eq s hm⟩

end IU13B.Rank
