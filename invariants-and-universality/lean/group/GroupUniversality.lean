import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.UniformSpace.Pi
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Data.Rat.Encodable
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Skolem
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Basic
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace InvariantsUniversality.LeftCompletion
open Set Function UniformSpace

variable {A : Type*} [PseudoMetricSpace A] [Monoid A]

def LeftInvariant : Prop := ∀ a b c : A, dist (a*b) (a*c) = dist b c

def RightUniform : Prop := ∀ a : A, UniformContinuous (fun b : A => b*a)

noncomputable def extendRight (a : A) (x : Completion A) : Completion A :=
  Completion.map (fun b : A => b*a) x

theorem continuous_extendRight (a : A) : Continuous (extendRight a) :=
  Completion.continuous_map

theorem extendRight_coe (hu : RightUniform (A := A)) (a b : A) :
    extendRight a (b : Completion A) = ((b*a : A) : Completion A) :=
  Completion.map_coe (hu a) b

theorem extendRight_dist (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))
    (x : Completion A) (a b : A) :
    dist (extendRight a x) (extendRight b x) = dist a b := by
  refine Completion.induction_on x
    (isClosed_eq (continuous_extendRight a |>.dist (continuous_extendRight b)) continuous_const) ?_
  intro c
  rw [extendRight_coe hu,extendRight_coe hu,Completion.dist_eq,hl]

theorem uniformContinuous_leftSection (hl : LeftInvariant (A := A))
    (hu : RightUniform (A := A)) (x : Completion A) :
    UniformContinuous (fun a : A => extendRight a x) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ⟨ε,hε,?_⟩
  intro a b h
  rwa [extendRight_dist hl hu]

noncomputable def completedMul (x y : Completion A) : Completion A :=
  Completion.extension (fun a : A => extendRight a x) y

theorem continuous_completedMul_right (x : Completion A) : Continuous (completedMul x) :=
  Completion.continuous_extension

theorem completedMul_coe_right (hl : LeftInvariant (A := A))
    (hu : RightUniform (A := A)) (x : Completion A) (a : A) :
    completedMul x (a : Completion A) = extendRight a x :=
  Completion.extension_coe (uniformContinuous_leftSection hl hu x) a

theorem completedMul_coe (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))
    (a b : A) :
    completedMul (a : Completion A) (b : Completion A) = ((a*b : A) : Completion A) := by
  rw [completedMul_coe_right hl hu,extendRight_coe hu]

theorem isometry_completedMul (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))
    (x : Completion A) : Isometry (completedMul x) := by
  apply Isometry.of_dist_eq
  intro y z
  refine Completion.induction_on₂ y z
    (isClosed_eq (((continuous_completedMul_right x).comp continuous_fst).dist
      ((continuous_completedMul_right x).comp continuous_snd)) (continuous_fst.dist continuous_snd)) ?_
  intro a b
  rw [completedMul_coe_right hl hu,completedMul_coe_right hl hu,extendRight_dist hl hu,
    Completion.dist_eq]

theorem continuous_completedMul (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A)) :
    Continuous (fun p : Completion A × Completion A => completedMul p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨a,ha⟩ := (Metric.denseRange_iff.mp (Completion.denseRange_coe (α := A))) y (ε/4) (by positivity)
  have hR : ContinuousAt (extendRight a) x := (continuous_extendRight a).continuousAt
  obtain ⟨δ,hδ,hδr⟩ := (Metric.continuousAt_iff.mp hR) (ε/4) (by positivity)
  refine ⟨min δ (ε/4),lt_min hδ (by positivity),?_⟩
  rintro ⟨u,v⟩ huv
  have hm : max (dist u x) (dist v y) < min δ (ε/4) := by simpa only [Prod.dist_eq] using huv
  have hu' : dist u x < δ := (lt_of_le_of_lt (le_max_left _ _) hm).trans_le (min_le_left _ _)
  have hv' : dist v y < ε/4 := (lt_of_le_of_lt (le_max_right _ _) hm).trans_le (min_le_right _ _)
  have hs := dist_triangle4 (completedMul u v) (completedMul u (a : Completion A))
      (completedMul x (a : Completion A)) (completedMul x y)
  rw [(isometry_completedMul hl hu u).dist_eq,(isometry_completedMul hl hu x).dist_eq,
    completedMul_coe_right hl hu,completedMul_coe_right hl hu] at hs
  have hb := dist_triangle v y (a : Completion A)
  have hn := hδr hu'
  rw [dist_comm (a : Completion A) y] at hs
  change dist (completedMul u v) (completedMul x y) < ε
  linarith

theorem completedMul_associative (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))
    (x y z : Completion A) :
    completedMul (completedMul x y) z = completedMul x (completedMul y z) := by
  have hg := continuous_completedMul hl hu
  refine Completion.induction_on₃ x y z (isClosed_eq ?_ ?_) ?_
  · exact hg.comp ((hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  · exact hg.comp (continuous_fst.prodMk (hg.comp continuous_snd))
  · intro a b c
    simp only [completedMul_coe hl hu,mul_assoc]

theorem completedMul_leftId (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))
    (x : Completion A) : completedMul ((1 : A) : Completion A) x = x := by
  refine Completion.induction_on x (isClosed_eq (continuous_completedMul_right _) continuous_id) ?_
  intro a
  rw [completedMul_coe hl hu,one_mul]

theorem completedMul_rightId (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))
    (x : Completion A) : completedMul x ((1 : A) : Completion A) = x := by
  rw [completedMul_coe_right hl hu]
  exact Completion.ext' (continuous_extendRight _) continuous_id
    (fun a => by rw [extendRight_coe hu,mul_one]; rfl) x

end InvariantsUniversality.LeftCompletion



namespace InvariantsUniversality.LeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology

variable {A : Type*} [PseudoMetricSpace A] [Monoid A]

@[instance_reducible] noncomputable def completedMonoid (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A)) :
    Monoid (Completion A) where
  one := ((1 : A) : Completion A)
  mul := completedMul
  mul_assoc := completedMul_associative hl hu
  one_mul := completedMul_leftId hl hu
  mul_one := completedMul_rightId hl hu

variable (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))

theorem completedMonoid_continuous :
    letI := completedMonoid hl hu
    ContinuousMul (Completion A) := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  exact ⟨continuous_completedMul hl hu⟩

theorem completedMonoid_dist (x y z : Completion A) :
    letI := completedMonoid hl hu
    dist (x*y) (x*z) = dist y z :=
  (isometry_completedMul hl hu x).dist_eq y z

/-- The inverse-value coordinate is continuous already for the topology
induced by the value coordinate; this is stronger than the tautological
continuity for Mathlib's two-coordinate topology on units. -/
theorem inverse_value_continuous_of_value {S : Type*} [TopologicalSpace S] :
    letI := completedMonoid hl hu
    ∀ (f : S → (Completion A)ˣ), Continuous (fun x => (f x : Completion A)) →
      Continuous (fun x => ((f x)⁻¹ : (Completion A)ˣ).val) := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  letI : ContinuousMul (Completion A) := completedMonoid_continuous hl hu
  intro f hf
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Continuous (fun y => (f y : Completion A) * ((f x)⁻¹ : (Completion A)ˣ).val) :=
    hf.mul continuous_const
  have hb : Continuous (fun y => dist (1 : Completion A)
      ((f y : Completion A) * ((f x)⁻¹ : (Completion A)ˣ).val)) :=
    continuous_const.dist ht
  have hval : ∀ y,
      dist ((f y)⁻¹ : (Completion A)ˣ).val ((f x)⁻¹ : (Completion A)ˣ).val =
      dist (1 : Completion A) ((f y : Completion A) * ((f x)⁻¹ : (Completion A)ˣ).val) := by
    intro y
    rw [← completedMonoid_dist hl hu (f y : Completion A),Units.mul_inv]
  simp only [hval]
  simpa only [Units.mul_inv,dist_self] using hb.continuousAt.tendsto (x := x)

theorem units_induced :
    letI := completedMonoid hl hu
    IsInducing (Units.val : (Completion A)ˣ → Completion A) := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  let U := (Completion A)ˣ
  let τ : TopologicalSpace U := inferInstance
  let σ : TopologicalSpace U := TopologicalSpace.induced Units.val inferInstance
  refine @IsInducing.mk U (Completion A) τ (inferInstance : TopologicalSpace (Completion A)) Units.val ?_
  change τ = σ
  refine le_antisymm ?_ ?_
  · exact continuous_id_iff_le.mp (continuous_induced_rng.mpr Units.continuous_val)
  · apply continuous_id_iff_le.mp
    letI : TopologicalSpace U := σ
    have hVal : @Continuous U (Completion A) σ inferInstance Units.val := continuous_induced_dom
    exact Units.continuous_iff.mpr ⟨hVal,inverse_value_continuous_of_value hl hu id hVal⟩

theorem units_topologicalGroup :
    letI := completedMonoid hl hu
    IsTopologicalGroup (Completion A)ˣ := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  letI : ContinuousMul (Completion A) := completedMonoid_continuous hl hu
  infer_instance

end InvariantsUniversality.LeftCompletion



namespace InvariantsUniversality.LeftCompletion
open Set Function Filter UniformSpace Topology

variable {A : Type*} [PseudoMetricSpace A] [Monoid A]
variable (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))

noncomputable def completedCoe :
    letI := completedMonoid hl hu
    A →* Completion A := by
  letI := completedMonoid hl hu
  exact {
    toFun := fun a => (a : Completion A)
    map_one' := rfl
    map_mul' := fun a b => (completedMul_coe hl hu a b).symm
  }

/-- Full metric-guest extension into the subspace group of units. The source
need not be complete, and the ambient metric on the target completion need
not be complete after restriction to the units. -/
theorem exists_metricGuest_extension {G : Type*} [PseudoMetricSpace G] [Group G]
    [IsTopologicalGroup G] (D : Subgroup G) (hd : Dense (D : Set G))
    (f : D →* A) (hf : Isometry f) :
    letI := completedMonoid hl hu
    ∃ q : G →* (Completion A)ˣ, Continuous q ∧
      (∀ x y, dist (q x : Completion A) (q y : Completion A) = dist x y) ∧
      ∀ x : D, (q x : Completion A) = (f x : Completion A) := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  letI : ContinuousMul (Completion A) := completedMonoid_continuous hl hu
  let f₀ := (completedCoe hl hu).comp f
  have hf₀ : Isometry f₀ := Isometry.of_dist_eq fun x y =>
    (Completion.dist_eq (f x) (f y)).trans (hf.dist_eq x y)
  let g := hd.extend f₀
  have hg : Continuous g := (hd.uniformContinuous_extend hf₀.uniformContinuous).continuous
  have hgr (x : D) : g x = f₀ x := hd.extend_of_ind hf₀.uniformContinuous x
  have hzero : g 1 = 1 :=
    (hgr ⟨1,D.one_mem⟩).trans f₀.map_one
  have hlift (x y : G) : g (x*y) = g x * g y := by
    have hh : IsClosed {p : G × G | g (p.1*p.2) = g p.1*g p.2} :=
      isClosed_eq (hg.comp continuous_mul) ((hg.comp continuous_fst).mul (hg.comp continuous_snd))
    exact isClosed_property (hd.denseRange_val.prodMap hd.denseRange_val) hh
      (fun p : D × D => by
        change g ((p.1 : G) * (p.2 : G)) = g (p.1 : G) * g (p.2 : G)
        exact (hgr (p.1*p.2)).trans ((f₀.map_mul _ _).trans
          (congrArg₂ (·*·) (hgr p.1).symm (hgr p.2).symm))) (x,y)
  let q : G →* (Completion A)ˣ := {
    toFun := fun x => {
      val := g x
      inv := g x⁻¹
      val_inv := (hlift x x⁻¹).symm.trans (by rw [mul_inv_cancel,hzero])
      inv_val := (hlift x⁻¹ x).symm.trans (by rw [inv_mul_cancel,hzero])
    }
    map_one' := Units.ext hzero
    map_mul' := fun x y => Units.ext (hlift x y)
  }
  refine ⟨q,Units.continuous_iff.mpr ⟨hg,hg.comp continuous_inv⟩,?_,hgr⟩
  intro x y
  have hh : IsClosed {p : G × G | dist (g p.1) (g p.2) = dist p.1 p.2} :=
    isClosed_eq ((hg.comp continuous_fst).dist (hg.comp continuous_snd))
      (continuous_fst.dist continuous_snd)
  exact isClosed_property (hd.denseRange_val.prodMap hd.denseRange_val) hh
    (fun p : D × D => by
      change dist (g (p.1 : G)) (g (p.2 : G)) = dist p.1 p.2
      rw [hgr,hgr,hf₀.dist_eq]) (x,y)

end InvariantsUniversality.LeftCompletion


namespace InvariantsUniversality.LeftCompletion
open Set Function Filter UniformSpace Topology

variable {A : Type*} [PseudoMetricSpace A] [Group A]
variable (hl : LeftInvariant (A := A)) (hu : RightUniform (A := A))

noncomputable def unitsCoe :
    letI := completedMonoid hl hu
    A →* (Completion A)ˣ := by
  letI := completedMonoid hl hu
  exact (completedCoe hl hu).toHomUnits

theorem dense_unitsCoe :
    letI := completedMonoid hl hu
    DenseRange (unitsCoe hl hu) := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  apply (units_induced hl hu).dense_iff.mpr
  intro u
  have he : Units.val '' range (unitsCoe hl hu) = range (fun a : A => (a : Completion A)) := by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨unitsCoe hl hu a,mem_range_self _,rfl⟩
  rw [he,Completion.denseRange_coe.closure_range]
  exact mem_univ _

inductive GroupWord (ι : Type*) where
  | letter : ι → GroupWord ι
  | one : GroupWord ι
  | inv : GroupWord ι → GroupWord ι
  | mul : GroupWord ι → GroupWord ι → GroupWord ι

def GroupWord.eval {ι H : Type*} [Group H] (v : ι → H) : GroupWord ι → H
  | .letter i => v i
  | .one => 1
  | .inv t => (t.eval v)⁻¹
  | .mul s t => s.eval v * t.eval v

theorem GroupWord.continuous_eval {ι H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (w : GroupWord ι) : Continuous (fun v : ι → H => w.eval v) := by
  induction w with
  | letter i => exact continuous_apply i
  | one => exact continuous_const
  | inv _ h => exact h.inv
  | mul _ _ h k => exact h.mul k

theorem GroupWord.map_eval {ι H K : Type*} [Group H] [Group K]
    (f : H →* K) (v : ι → H) (w : GroupWord ι) :
    f (w.eval v) = w.eval (f ∘ v) := by
  induction w with
  | letter _ => rfl
  | one => exact f.map_one
  | inv _ h => simp only [GroupWord.eval,map_inv,h]
  | mul _ _ h k => simp only [GroupWord.eval,map_mul,h,k]

theorem units_preserve_identities {ι : Type*} {w v : GroupWord ι}
    (he : ∀ f : ι → A, w.eval f = v.eval f) :
    letI := completedMonoid hl hu
    ∀ f : ι → (Completion A)ˣ, w.eval f = v.eval f := by
  letI : Monoid (Completion A) := completedMonoid hl hu
  letI : IsTopologicalGroup (Completion A)ˣ := units_topologicalGroup hl hu
  have hd : DenseRange (Pi.map (fun _ : ι => unitsCoe hl hu)) :=
    DenseRange.piMap (fun _ => dense_unitsCoe hl hu)
  intro f
  apply isClosed_property hd (isClosed_eq w.continuous_eval v.continuous_eval) _ f
  intro g
  change w.eval (unitsCoe hl hu ∘ g) = v.eval (unitsCoe hl hu ∘ g)
  rw [← GroupWord.map_eval,← GroupWord.map_eval,he g]

end InvariantsUniversality.LeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology Uniformity

variable {A ι : Type*} [UniformSpace A] [Monoid A]
variable {B : ι → Type*} [∀ i, MetricSpace (B i)] [∀ i, CompleteSpace (B i)]

def LeftStable (g : ∀ i, A → B i) : Prop :=
  ∀ i a x y, dist (g i (a*x)) (g i (a*y)) = dist (g i x) (g i y)

def Joint (g : ∀ i, A → B i) : Prop :=
  IsUniformInducing (fun (a : A) i => g i a)

noncomputable def observation (g : ∀ i, A → B i) (x : Completion A) (i : ι) : B i :=
  Completion.extension (fun (a : A) i => g i a) x i

theorem observation_inducing {g : ∀ i, A → B i} (h : Joint g) :
    IsUniformInducing (observation g) :=
  Completion.isUniformInducing_extension h

theorem observation_coe {g : ∀ i, A → B i} (h : Joint g) (i : ι) (a : A) :
    observation g (a : Completion A) i = g i a :=
  congrFun (Completion.extension_coe h.uniformContinuous a) i

theorem observation_continuous (g : ∀ i, A → B i) (i : ι) :
    Continuous (fun x : Completion A => observation g x i) :=
  (continuous_apply i).comp Completion.continuous_extension

noncomputable def extendRight (a : A) (x : Completion A) : Completion A :=
  Completion.map (fun b : A => b*a) x

theorem continuous_extendRight (a : A) : Continuous (extendRight a) :=
  Completion.continuous_map

def RightUniform (A : Type*) [Monoid A] [UniformSpace A] : Prop :=
  ∀ a : A, UniformContinuous (fun b : A => b*a)

theorem extendRight_coe (hu : RightUniform A) (a b : A) :
    extendRight a (b : Completion A) = ((b*a : A) : Completion A) :=
  Completion.map_coe (hu a) b

theorem extendRight_gauge {g : ∀ i, A → B i} (h : Joint g) (hl : LeftStable g)
    (hu : RightUniform A) (i : ι) (x : Completion A) (a b : A) :
    dist (observation g (extendRight a x) i) (observation g (extendRight b x) i) =
      dist (g i a) (g i b) := by
  refine Completion.induction_on x
    (isClosed_eq (((observation_continuous g i).comp (continuous_extendRight a)).dist
      ((observation_continuous g i).comp (continuous_extendRight b))) continuous_const) ?_
  intro c
  rw [extendRight_coe hu,extendRight_coe hu,observation_coe h,observation_coe h,hl]

theorem uniformContinuous_leftSection {g : ∀ i, A → B i} (h : Joint g) (hl : LeftStable g)
    (hu : RightUniform A) (x : Completion A) :
    UniformContinuous (fun a : A => extendRight a x) := by
  apply (observation_inducing h).uniformContinuous_iff.mpr
  apply uniformContinuous_pi.mpr
  intro i
  have hg : UniformContinuous (fun a : A => g i a) :=
    (uniformContinuous_pi.mp h.uniformContinuous) i
  rw [uniformContinuous_def] at hg ⊢
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_uniformity_dist.mp hs
  have hsmall : {ab : A × A | dist (g i ab.1) (g i ab.2) < ε} ∈ 𝓤 A :=
    hg {ab : B i × B i | dist ab.1 ab.2 < ε} (Metric.dist_mem_uniformity hε)
  apply mem_of_superset hsmall
  intro ab hab
  apply hsub
  show dist (observation g (extendRight ab.1 x) i) (observation g (extendRight ab.2 x) i) < ε
  rwa [extendRight_gauge h hl hu]

noncomputable def completedMul (x y : Completion A) : Completion A :=
  Completion.extension (fun a : A => extendRight a x) y

theorem continuous_completedMul_right (x : Completion A) : Continuous (completedMul x) :=
  Completion.continuous_extension

theorem completedMul_coe_right {g : ∀ i, A → B i} (h : Joint g) (hl : LeftStable g)
    (hu : RightUniform A) (x : Completion A) (a : A) :
    completedMul x (a : Completion A) = extendRight a x :=
  Completion.extension_coe (uniformContinuous_leftSection h hl hu x) a

theorem completedMul_coe {g : ∀ i, A → B i} (h : Joint g) (hl : LeftStable g)
    (hu : RightUniform A) (a b : A) :
    completedMul (a : Completion A) (b : Completion A) = ((a*b : A) : Completion A) := by
  rw [completedMul_coe_right h hl hu,extendRight_coe hu]

theorem gauge_left {g : ∀ i, A → B i} (h : Joint g) (hl : LeftStable g)
    (hu : RightUniform A) (i : ι) (x y z : Completion A) :
    dist (observation g (completedMul x y) i) (observation g (completedMul x z) i) =
      dist (observation g y i) (observation g z i) := by
  have hf := (observation_continuous g i).comp (continuous_completedMul_right x)
  have hg := observation_continuous g i
  refine Completion.induction_on₂ y z
    (isClosed_eq ((hf.comp continuous_fst).dist (hf.comp continuous_snd))
      ((hg.comp continuous_fst).dist (hg.comp continuous_snd))) ?_
  intro a b
  rw [completedMul_coe_right h hl hu,completedMul_coe_right h hl hu,
    extendRight_gauge h hl hu,observation_coe h,observation_coe h]

theorem continuous_completedMul {g : ∀ i, A → B i} (h : Joint g) (hl : LeftStable g)
    (hu : RightUniform A) :
    Continuous (fun p : Completion A × Completion A => completedMul p.1 p.2) := by
  apply (observation_inducing h).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  have hy := (observation_continuous g i).continuousAt (x := y)
  have hy' := Metric.continuousAt_iff'.mp hy (ε/4) (by positivity)
  obtain ⟨a,ha⟩ := Completion.denseRange_coe.mem_nhds hy'
  have hv : Continuous (fun p : Completion A × Completion A => observation g p.2 i) :=
    (observation_continuous g i).comp continuous_snd
  have hr : Continuous (fun p : Completion A × Completion A => observation g (extendRight a p.1) i) :=
    ((observation_continuous g i).comp (continuous_extendRight a)).comp continuous_fst
  have hv' := Metric.continuousAt_iff'.mp (hv.continuousAt (x := (x,y))) (ε/4) (by positivity)
  have hr' := Metric.continuousAt_iff'.mp (hr.continuousAt (x := (x,y))) (ε/4) (by positivity)
  filter_upwards [hv',hr'] with uv hvx hux
  rcases uv with ⟨u,v⟩
  have hs := dist_triangle4 (observation g (completedMul u v) i)
    (observation g (completedMul u (a : Completion A)) i)
    (observation g (completedMul x (a : Completion A)) i) (observation g (completedMul x y) i)
  rw [gauge_left h hl hu,gauge_left h hl hu,
    completedMul_coe_right h hl hu,completedMul_coe_right h hl hu] at hs
  have hb := dist_triangle (observation g v i) (observation g y i) (observation g (a : Completion A) i)
  change dist (observation g (a : Completion A) i) (observation g y i) < ε/4 at ha
  change dist (observation g (completedMul u v) i) (observation g (completedMul x y) i) < ε
  simp only at hvx hux
  rw [dist_comm (observation g y i) (observation g (a : Completion A) i)] at hb
  linarith

end InvariantsUniversality.FamilyLeftCompletion


namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology Uniformity

variable {A ι : Type*} [UniformSpace A] [Monoid A]
variable {B : ι → Type*} [∀ i, MetricSpace (B i)] [∀ i, CompleteSpace (B i)]
variable {g : ∀ i, A → B i}
variable (h : Joint g) (hl : LeftStable g) (hu : RightUniform A)

include h hl hu

theorem completedMul_associative (x y z : Completion A) :
    completedMul (completedMul x y) z = completedMul x (completedMul y z) := by
  have hg := continuous_completedMul h hl hu
  refine Completion.induction_on₃ x y z (isClosed_eq ?_ ?_) ?_
  · exact hg.comp ((hg.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
  · exact hg.comp (continuous_fst.prodMk (hg.comp continuous_snd))
  · intro a b c
    simp only [completedMul_coe h hl hu,mul_assoc]

theorem completedMul_leftId (x : Completion A) : completedMul ((1 : A) : Completion A) x = x := by
  refine Completion.induction_on x (isClosed_eq (continuous_completedMul_right _) continuous_id) ?_
  intro a
  rw [completedMul_coe h hl hu,one_mul]

theorem completedMul_rightId (x : Completion A) : completedMul x ((1 : A) : Completion A) = x := by
  rw [completedMul_coe_right h hl hu]
  exact Completion.ext' (continuous_extendRight _) continuous_id
    (fun a => by rw [extendRight_coe hu,mul_one]; rfl) x

omit h hl hu

@[instance_reducible] noncomputable def completedMonoid (h : Joint g) (hl : LeftStable g) (hu : RightUniform A) : Monoid (Completion A) where
  one := ((1 : A) : Completion A)
  mul := completedMul
  mul_assoc := completedMul_associative h hl hu
  one_mul := completedMul_leftId h hl hu
  mul_one := completedMul_rightId h hl hu

include h hl hu

theorem completedMonoid_continuous :
    letI := completedMonoid h hl hu
    ContinuousMul (Completion A) := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  exact ⟨continuous_completedMul h hl hu⟩

theorem completedMonoid_gauge (i : ι) (x y z : Completion A) :
    letI := completedMonoid h hl hu
    dist (observation g (x*y) i) (observation g (x*z) i) =
      dist (observation g y i) (observation g z i) :=
  gauge_left h hl hu i x y z

theorem inverse_value_continuous_of_value {S : Type*} [TopologicalSpace S] :
    letI := completedMonoid h hl hu
    ∀ (f : S → (Completion A)ˣ), Continuous (fun x => (f x : Completion A)) →
      Continuous (fun x => ((f x)⁻¹ : (Completion A)ˣ).val) := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  letI : ContinuousMul (Completion A) := completedMonoid_continuous h hl hu
  intro f hf
  apply (observation_inducing h).isInducing.continuous_iff.mpr
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have ht : Continuous (fun y => (f y : Completion A) * ((f x)⁻¹ : (Completion A)ˣ).val) :=
    hf.mul continuous_const
  have hb : Continuous (fun y => dist (observation g 1 i)
      (observation g ((f y : Completion A) * ((f x)⁻¹ : (Completion A)ˣ).val) i)) :=
    continuous_const.dist ((observation_continuous g i).comp ht)
  have hval : ∀ y,
      dist (observation g ((f y)⁻¹ : (Completion A)ˣ).val i)
          (observation g ((f x)⁻¹ : (Completion A)ˣ).val i) =
      dist (observation g 1 i)
        (observation g ((f y : Completion A) * ((f x)⁻¹ : (Completion A)ˣ).val) i) := by
    intro y
    rw [← completedMonoid_gauge h hl hu i (f y : Completion A),Units.mul_inv]
  change Tendsto (fun y => dist (observation g ((f y)⁻¹ : (Completion A)ˣ).val i)
    (observation g ((f x)⁻¹ : (Completion A)ˣ).val i)) (𝓝 x) (𝓝 0)
  simp only [hval]
  simpa only [Units.mul_inv,dist_self] using hb.continuousAt.tendsto (x := x)

theorem units_induced :
    letI := completedMonoid h hl hu
    IsInducing (Units.val : (Completion A)ˣ → Completion A) := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  let U := (Completion A)ˣ
  let τ : TopologicalSpace U := inferInstance
  let σ : TopologicalSpace U := TopologicalSpace.induced Units.val inferInstance
  refine @IsInducing.mk U (Completion A) τ (inferInstance : TopologicalSpace (Completion A)) Units.val ?_
  change τ = σ
  refine le_antisymm ?_ ?_
  · exact continuous_id_iff_le.mp (continuous_induced_rng.mpr Units.continuous_val)
  · apply continuous_id_iff_le.mp
    letI : TopologicalSpace U := σ
    have hVal : @Continuous U (Completion A) σ inferInstance Units.val := continuous_induced_dom
    exact Units.continuous_iff.mpr ⟨hVal,inverse_value_continuous_of_value h hl hu id hVal⟩

theorem units_topologicalGroup :
    letI := completedMonoid h hl hu
    IsTopologicalGroup (Completion A)ˣ := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  letI : ContinuousMul (Completion A) := completedMonoid_continuous h hl hu
  infer_instance

noncomputable def completedCoe :
    letI := completedMonoid h hl hu
    A →* Completion A := by
  letI := completedMonoid h hl hu
  exact {
    toFun := fun a => (a : Completion A)
    map_one' := rfl
    map_mul' := fun a b => (completedMul_coe h hl hu a b).symm
  }

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology Uniformity

/-- A family of pseudometrics without choosing any of their underlying
uniformities as the joint one. -/
structure GaugeFamily (A I : Type*) where
  d : I → A → A → ℝ
  self : ∀ i x, d i x x = 0
  comm : ∀ i x y, d i x y = d i y x
  triangle : ∀ i x y z, d i x z ≤ d i x y + d i y z

def GaugeSpace {A I : Type*} (_ : GaugeFamily A I) (_ : I) := A

instance {A I : Type*} (P : GaugeFamily A I) (i : I) :
    PseudoMetricSpace (GaugeSpace P i) where
  dist := P.d i
  dist_self := P.self i
  dist_comm := P.comm i
  dist_triangle := P.triangle i

abbrev GaugeCompletion {A I : Type*} (P : GaugeFamily A I) (i : I) :=
  Completion (GaugeSpace P i)

def gaugeCoordinate {A I : Type*} (P : GaugeFamily A I) (i : I) (a : A) :
    GaugeCompletion P i := @Completion.coe' (GaugeSpace P i)
      (inferInstance : UniformSpace (GaugeSpace P i)) a

theorem gaugeCoordinate_dist {A I : Type*} (P : GaugeFamily A I) (i : I) (a b : A) :
    dist (gaugeCoordinate P i a) (gaugeCoordinate P i b) = P.d i a b :=
  @Completion.dist_eq (GaugeSpace P i) (inferInstance : PseudoMetricSpace (GaugeSpace P i)) a b

def GaugeJoint {A I : Type*} [UniformSpace A] (P : GaugeFamily A I) : Prop :=
  𝓤 A = ⨅ i : I, ⨅ r > (0 : ℝ), 𝓟 {p : A × A | P.d i p.1 p.2 < r}

theorem toJoint {A I : Type*} [UniformSpace A] {P : GaugeFamily A I} (h : GaugeJoint P) :
    Joint (gaugeCoordinate P) := by
  rw [Joint,isUniformInducing_iff,Pi.uniformity]
  simp only [Filter.comap_iInf,Filter.comap_comap]
  rw [h]
  congr 1
  funext i
  rw [Completion.uniformity_dist]
  simp only [Filter.comap_iInf,Filter.comap_principal]
  congr 1
  funext r
  congr 1
  funext _
  congr 1
  ext p
  change dist (gaugeCoordinate P i p.1) (gaugeCoordinate P i p.2) < r ↔ P.d i p.1 p.2 < r
  rw [gaugeCoordinate_dist]

theorem gaugeLeftStable {A I : Type*} [Monoid A] {P : GaugeFamily A I}
    (h : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y) :
    LeftStable (gaugeCoordinate P) := by
  intro i a x y
  rw [gaugeCoordinate_dist,gaugeCoordinate_dist,h]

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology Uniformity
open LeftCompletion (GroupWord)

variable {A ι : Type*} [UniformSpace A] [Group A]
variable {B : ι → Type*} [∀ i, MetricSpace (B i)] [∀ i, CompleteSpace (B i)]
variable {g : ∀ i, A → B i}
variable (h : Joint g) (hl : LeftStable g) (hu : RightUniform A)

noncomputable def unitsCoe :
    letI := completedMonoid h hl hu
    A →* (Completion A)ˣ := by
  letI := completedMonoid h hl hu
  exact (completedCoe h hl hu).toHomUnits

theorem dense_unitsCoe :
    letI := completedMonoid h hl hu
    DenseRange (unitsCoe h hl hu) := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  apply (units_induced h hl hu).dense_iff.mpr
  intro u
  have he : Units.val '' range (unitsCoe h hl hu) = range (fun a : A => (a : Completion A)) := by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨unitsCoe h hl hu a,mem_range_self _,rfl⟩
  rw [he,Completion.denseRange_coe.closure_range]
  exact mem_univ _

theorem units_preserve_identities {J : Type*} {w v : GroupWord J}
    (he : ∀ f : J → A, w.eval f = v.eval f) :
    letI := completedMonoid h hl hu
    ∀ f : J → (Completion A)ˣ, w.eval f = v.eval f := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  letI : IsTopologicalGroup (Completion A)ˣ := units_topologicalGroup h hl hu
  have hd : DenseRange (Pi.map (fun _ : J => unitsCoe h hl hu)) :=
    DenseRange.piMap (fun _ => dense_unitsCoe h hl hu)
  intro f
  apply isClosed_property hd (isClosed_eq w.continuous_eval v.continuous_eval) _ f
  intro p
  change w.eval (unitsCoe h hl hu ∘ p) = v.eval (unitsCoe h hl hu ∘ p)
  rw [← GroupWord.map_eval,← GroupWord.map_eval,he p]

section Guest

variable {G : Type*} [UniformSpace G] [Group G] [IsLeftUniformGroup G]

include h in
theorem uniformContinuous_of_pullback (D : Subgroup G) (f : D →* A)
    (Q : GaugeFamily G ι)
    (hQc : ∀ i, Continuous (fun p : G × G => Q.d i p.1 p.2))
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (hPf : ∀ i x y, dist (g i (f x)) (g i (f y)) = Q.d i x.val y.val) :
    UniformContinuous f := by
  apply (IsUniformInducing.uniformContinuous_iff h).mpr
  apply uniformContinuous_pi.mpr
  intro i
  rw [uniformContinuous_def]
  intro s hs
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_uniformity_dist.mp hs
  let N : Set G := {x | Q.d i 1 x < ε}
  have hN : N ∈ 𝓝 (1 : G) := by
    have hc := (hQc i).comp (continuous_const.prodMk continuous_id :
      Continuous (fun y : G => ((1 : G),y)))
    apply (isOpen_lt hc continuous_const).mem_nhds
    change Q.d i 1 1 < ε
    rwa [Q.self]
  have hV : {p : G × G | Q.d i p.1 p.2 < ε} ∈ 𝓤 G := by
    rw [IsLeftUniformGroup.uniformity_eq]
    apply mem_of_superset (preimage_mem_comap hN)
    intro p hp
    have he := hQl i p.1⁻¹ p.1 p.2
    rw [inv_mul_cancel] at he
    change Q.d i 1 (p.1⁻¹*p.2) < ε at hp
    change Q.d i p.1 p.2 < ε
    rwa [← he]
  have huD := (isUniformInducing_val (D : Set G)).uniformContinuous
  have hVD := uniformContinuous_def.mp huD _ hV
  refine mem_of_superset hVD fun p hp => hsub ?_
  change dist (g i (f p.1)) (g i (f p.2)) < ε
  rw [hPf]
  exact hp

/-- Dense guest extension for the full joint left-uniform setting. The
pullback pseudometrics need not themselves generate the guest topology. -/
theorem exists_guest_extension (D : Subgroup G) (hd : Dense (D : Set G)) (f : D →* A)
    (Q : GaugeFamily G ι)
    (hQc : ∀ i, Continuous (fun p : G × G => Q.d i p.1 p.2))
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (hPf : ∀ i x y, dist (g i (f x)) (g i (f y)) = Q.d i x.val y.val) :
    letI := completedMonoid h hl hu
    ∃ q : G →* (Completion A)ˣ, Continuous q ∧
      (∀ i x y, dist (observation g (q x : Completion A) i)
        (observation g (q y : Completion A) i) = Q.d i x y) ∧
      ∀ x : D, (q x : Completion A) = (f x : Completion A) := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  letI : ContinuousMul (Completion A) := completedMonoid_continuous h hl hu
  let f₀ := (completedCoe h hl hu).comp f
  have hf := uniformContinuous_of_pullback h D f Q hQc hQl hPf
  have hf₀ : UniformContinuous f₀ := (Completion.uniformContinuous_coe A).comp hf
  let f₁ := hd.extend f₀
  have hg : Continuous f₁ := (hd.uniformContinuous_extend hf₀).continuous
  have hgr (x : D) : f₁ x = f₀ x := hd.extend_of_ind hf₀ x
  have hzero : f₁ 1 = 1 :=
    (hgr ⟨1,D.one_mem⟩).trans f₀.map_one
  have hlift (x y : G) : f₁ (x*y) = f₁ x * f₁ y := by
    have hh : IsClosed {p : G × G | f₁ (p.1*p.2) = f₁ p.1*f₁ p.2} :=
      isClosed_eq (hg.comp continuous_mul) ((hg.comp continuous_fst).mul (hg.comp continuous_snd))
    exact isClosed_property (hd.denseRange_val.prodMap hd.denseRange_val) hh
      (fun p : D × D => by
        change f₁ ((p.1 : G) * (p.2 : G)) = f₁ (p.1 : G) * f₁ (p.2 : G)
        exact (hgr (p.1*p.2)).trans ((f₀.map_mul _ _).trans
          (congrArg₂ (·*·) (hgr p.1).symm (hgr p.2).symm))) (x,y)
  let q : G →* (Completion A)ˣ := {
    toFun := fun x => {
      val := f₁ x
      inv := f₁ x⁻¹
      val_inv := (hlift x x⁻¹).symm.trans (by rw [mul_inv_cancel,hzero])
      inv_val := (hlift x⁻¹ x).symm.trans (by rw [inv_mul_cancel,hzero])
    }
    map_one' := Units.ext hzero
    map_mul' := fun x y => Units.ext (hlift x y)
  }
  refine ⟨q,Units.continuous_iff.mpr ⟨hg,hg.comp continuous_inv⟩,?_,hgr⟩
  intro i x y
  have hObs := (observation_continuous g i).comp hg
  have hh : IsClosed {p : G × G | dist (observation g (f₁ p.1) i)
      (observation g (f₁ p.2) i) = Q.d i p.1 p.2} :=
    isClosed_eq ((hObs.comp continuous_fst).dist (hObs.comp continuous_snd)) (hQc i)
  exact isClosed_property (hd.denseRange_val.prodMap hd.denseRange_val) hh
    (fun p : D × D => by
      change dist (observation g (f₁ (p.1 : G)) i) (observation g (f₁ (p.2 : G)) i) =
        Q.d i p.1.val p.2.val
      rw [hgr,hgr]
      change dist (observation g (f p.1 : Completion A) i) (observation g (f p.2 : Completion A) i) =
        Q.d i p.1.val p.2.val
      rw [observation_coe h,observation_coe h,hPf]) (x,y)

end Guest

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology

variable {A I : Type*} [UniformSpace A] [Monoid A]
variable {B : I → Type*} [∀ i, MetricSpace (B i)] [∀ i, CompleteSpace (B i)]
variable {g : ∀ i, A → B i}

theorem completedMul_unique {m : Completion A → Completion A → Completion A}
    (h : Joint g) (hl : LeftStable g) (hu : RightUniform A)
    (hm : Continuous (fun p : Completion A × Completion A => m p.1 p.2))
    (he : ∀ a b : A, m a b = ((a*b : A) : Completion A)) :
    m = completedMul := by
  funext x y
  refine Completion.induction_on₂ x y (isClosed_eq hm (continuous_completedMul h hl hu)) ?_
  intro a b
  exact (he a b).trans (completedMul_coe h hl hu a b).symm

theorem guest_extension_unique {G : Type*} [TopologicalSpace G] [Group G] {D : Subgroup G}
    (hd : Dense (D : Set G)) (h : Joint g) (hl : LeftStable g) (hu : RightUniform A) :
    letI := completedMonoid h hl hu
    ∀ q₀ q₁ : G →* (Completion A)ˣ, Continuous q₀ → Continuous q₁ →
      (∀ x : D, (q₀ x : Completion A) = (q₁ x : Completion A)) → q₀ = q₁ := by
  letI : Monoid (Completion A) := completedMonoid h hl hu
  intro q₀ q₁ h₀ h₁ h0
  ext x
  have hClosed := isClosed_eq (Units.continuous_val.comp h₀) (Units.continuous_val.comp h₁)
  exact isClosed_property hd.denseRange_val hClosed h0 x

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology Cardinal
open scoped Topology

variable {I X : Type*} [TopologicalSpace X]
variable {B : I → Type*} [∀ i, MetricSpace (B i)]

def rationalBox (obs : X → ∀ i, B i) (x : X) (l : List (I × ℚ)) : Set X :=
  {y | ∀ r ∈ l, dist (obs y r.1) (obs x r.1) < (r.2 : ℝ)}

def allPositive (l : List (I × ℚ)) : Prop :=
  ∀ r ∈ l, 0 < r.2

theorem rationalBox_isOpen {obs : X → ∀ i, B i} (h : Continuous obs)
    (x : X) (l : List (I × ℚ)) : IsOpen (rationalBox obs x l) := by
  induction l with
  | nil => simp [rationalBox]
  | cons a as ih =>
    have he : rationalBox obs x (a :: as) =
        ((fun y => obs y a.1) ⁻¹' Metric.ball (obs x a.1) a.2) ∩ rationalBox obs x as := by
      ext y
      simp [rationalBox,or_imp,forall_and]
    rw [he]
    exact (Metric.isOpen_ball.preimage ((continuous_apply a.1).comp h)).inter ih

theorem rationalBox_self {obs : X → ∀ i, B i} {x : X} {l : List (I × ℚ)}
    (h : allPositive l) : x ∈ rationalBox obs x l := by
  intro a ha
  rw [dist_self]
  exact_mod_cast h a ha

theorem rational_metric_basis {Y : Type*} [MetricSpace Y] (y : Y) :
    (𝓝 y).HasBasis (fun q : ℚ => 0 < q) (fun q => Metric.ball y q) := by
  apply Metric.nhds_basis_ball.to_hasBasis
  · intro ε hε
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hε
    exact ⟨q,by exact_mod_cast hq,Metric.ball_subset_ball hq'.le⟩
  · intro q hq
    exact ⟨q,by exact_mod_cast hq,Subset.rfl⟩

theorem rationalBox_basis {obs : X → ∀ i, B i} (h : IsInducing obs) (x : X) :
    (𝓝 x).HasBasis allPositive (rationalBox obs x) := by
  classical
  have hb := Filter.hasBasis_pi (fun i => rational_metric_basis (obs x i))
  rw [← nhds_pi] at hb
  have hb' := hb.comap obs
  rw [← h.nhds_eq_comap x] at hb'
  refine hb'.to_hasBasis ?_ ?_
  · rintro ⟨S,q⟩ ⟨hS,hq⟩
    let l := hS.toFinset.toList.map (fun i => (i,q i))
    refine ⟨l,?_,?_⟩
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact hq i (hS.mem_toFinset.mp (Finset.mem_toList.mp hi))
    · intro y hy
      change ∀ i ∈ S, obs y i ∈ Metric.ball (obs x i) (q i)
      intro i hi
      exact hy (i,q i) (List.mem_map.mpr
        ⟨i,Finset.mem_toList.mpr (hS.mem_toFinset.mpr hi),rfl⟩)
  · intro l hl
    exact hb'.mem_iff.mp ((rationalBox_isOpen h.continuous x l).mem_nhds (rationalBox_self hl))

def shrinkList (l : List (I × ℚ)) (r : ℚ) : List (I × ℚ) :=
  l.map (fun a => (a.1,a.2/r))

theorem shrinkList_pos {l : List (I × ℚ)} (hl : allPositive l) (r : ℚ) (hr : r > 0) :
    allPositive (shrinkList l r) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact div_pos (hl b hb) hr

theorem rationalBox_rebase {obs : X → ∀ i, B i} {x a : X} {l : List (I × ℚ)}
    (ha : a ∈ rationalBox obs x (shrinkList l 4)) :
    x ∈ rationalBox obs a (shrinkList l 2) ∧
      rationalBox obs a (shrinkList l 2) ⊆ rationalBox obs x l := by
  have hsmall (r : I × ℚ) (hr : r ∈ l) :
      dist (obs a r.1) (obs x r.1) < (r.2 : ℝ)/4 := by
    have he := ha (r.1,r.2/4) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    simpa using he
  constructor
  · intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have he := hsmall s hs
    rw [dist_comm] at he
    have hn := dist_nonneg (x := obs x s.1) (y := obs a s.1)
    change dist (obs x s.1) (obs a s.1) < ((s.2/2 : ℚ) : ℝ)
    push_cast
    linarith
  · intro y hy r hr
    have h := hy (r.1,r.2/2) (List.mem_map.mpr ⟨r,hr,rfl⟩)
    have hh : dist (obs y r.1) (obs a r.1) < (r.2 : ℝ)/2 := by simpa using h
    have hsmall := hsmall r hr
    have htri := dist_triangle (obs y r.1) (obs a r.1) (obs x r.1)
    have hn := dist_nonneg (x := obs a r.1) (y := obs x r.1)
    linarith

/-- Explicit character and weight witnesses for an initial topology of a
family of metric-valued maps. No size bound on any individual metric target
is needed. -/
theorem rationalBox_dense_basis {S : Type*} {c : S → X} (hd : DenseRange c)
    {obs : X → ∀ i, B i} (h : IsInducing obs) :
    TopologicalSpace.IsTopologicalBasis (range (fun p : S × List (I × ℚ) =>
      rationalBox obs (c p.1) p.2)) := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨⟨a,l⟩,rfl⟩
    exact rationalBox_isOpen h.continuous _ l
  · intro x V hxV hV
    obtain ⟨l,hl,hsub⟩ := (rationalBox_basis h x).mem_iff.mp (hV.mem_nhds hxV)
    have hShr := shrinkList_pos hl 4 (by norm_num)
    obtain ⟨s,hs⟩ := hd.mem_nhds
      ((rationalBox_isOpen h.continuous x _).mem_nhds (rationalBox_self hShr))
    have ⟨hx,hsub'⟩ := rationalBox_rebase hs
    exact ⟨_,⟨⟨s,shrinkList l 2⟩,rfl⟩,hx,hsub'.trans hsub⟩

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology Cardinal
open scoped Topology Cardinal

universe u

def CharacterBound (X : Type u) [TopologicalSpace X] (ν : Cardinal.{u}) : Prop :=
  ∀ x : X, ∃ S : Set (Set X), #S ≤ ν ∧
    (𝓝 x).HasBasis (fun _ : S => True) (fun s => s.val)

def WeightBound (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∃ S : Set (Set X), #S ≤ κ ∧ TopologicalSpace.IsTopologicalBasis S

theorem card_rationalBox_indices (I : Type u) {ν : Cardinal.{u}}
    (hν : ℵ₀ ≤ ν) (hI : #I ≤ ν) : #(List (I × ℚ)) ≤ ν := by
  apply (mk_list_le_max (I × ℚ)).trans
  apply max_le hν
  rw [mk_prod,lift_uzero]
  have hq : lift.{u,0} #ℚ ≤ ℵ₀ := by
    have h := (Cardinal.lift_le.{u,0}).mpr (Cardinal.mk_le_aleph0 (α := ℚ))
    rwa [Cardinal.lift_aleph0.{u,0}] at h
  calc
    #I * lift.{u,0} #ℚ ≤ ν * ν := mul_le_mul' hI (hq.trans hν)
    _ = ν := Cardinal.mul_eq_left hν le_rfl (ne_of_gt (aleph0_pos.trans_le hν))

theorem rationalBox_character {I X : Type u} [TopologicalSpace X] {B : I → Type u}
    [∀ i, MetricSpace (B i)] {obs : X → ∀ i, B i} (h : IsInducing obs)
    {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hI : #I ≤ ν) : CharacterBound X ν := by
  intro x
  let T := {l : List (I × ℚ) // allPositive l}
  let C : T → Set X := fun l => rationalBox obs x l.val
  have hcard : #(range C) ≤ ν :=
    Cardinal.mk_range_le.trans ((Cardinal.mk_subtype_le _).trans (card_rationalBox_indices I hν hI))
  refine ⟨range C,hcard,Filter.hasBasis_iff.mpr ?_⟩
  intro W
  constructor
  · intro hW
    obtain ⟨l,hl,hs⟩ := (rationalBox_basis h x).mem_iff.mp hW
    exact ⟨⟨C ⟨l,hl⟩,mem_range_self _⟩,trivial,hs⟩
  · rintro ⟨⟨V,⟨⟨l,hl⟩,rfl⟩⟩,_,hsub⟩
    exact (rationalBox_basis h x).mem_iff.mpr ⟨l,hl,hsub⟩

theorem rationalBox_weight {I X S : Type u} [TopologicalSpace X] {B : I → Type u}
    [∀ i, MetricSpace (B i)] {obs : X → ∀ i, B i} (h : IsInducing obs)
    {c : S → X} (hd : DenseRange c) {ν κ : Cardinal.{u}}
    (hν : ℵ₀ ≤ ν) (hνκ : ν ≤ κ) (hI : #I ≤ ν) (hS : #S ≤ κ) : WeightBound X κ := by
  let f (p : S × List (I × ℚ)) := rationalBox obs (c p.1) p.2
  refine ⟨range f,Cardinal.mk_range_le.trans ?_,rationalBox_dense_basis hd h⟩
  rw [mk_prod,lift_id,lift_id]
  calc
    #S * #(List (I × ℚ)) ≤ κ * κ :=
      mul_le_mul' hS ((card_rationalBox_indices I hν hI).trans hνκ)
    _ = κ := Cardinal.mul_eq_left (hν.trans hνκ) le_rfl
      (ne_of_gt (aleph0_pos.trans_le (hν.trans hνκ)))

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology Uniformity

@[instance_reducible] def gaugeUniformSpace {A I : Type*} (P : GaugeFamily A I) : UniformSpace A :=
  ⨅ i : I, (show UniformSpace A from
    (inferInstance : PseudoMetricSpace (GaugeSpace P i)).toUniformSpace)

theorem gaugeJoint_of_gaugeUniform {A I : Type*} (P : GaugeFamily A I) :
    letI := gaugeUniformSpace P
    GaugeJoint P := by
  letI := gaugeUniformSpace P
  change @uniformity A (gaugeUniformSpace P) =
    ⨅ i : I, ⨅ r > (0 : ℝ), 𝓟 {p : A × A | P.d i p.1 p.2 < r}
  rw [gaugeUniformSpace,iInf_uniformity]
  congr 1

def FiniteConjugateModulus {A I : Type*} [Group A] (P : GaugeFamily A I) (a : A) : Prop :=
  ∀ i (q : ℚ), 0 < q → ∃ l : List (I × ℚ), allPositive l ∧
    ∀ x : A, (∀ p ∈ l, P.d p.1 1 x < (p.2 : ℝ)) →
      P.d i 1 (a⁻¹*x*a) < (q : ℝ)

theorem finiteEntourage_mem {A I : Type*} [UniformSpace A] {P : GaugeFamily A I}
    (h : GaugeJoint P) (l : List (I × ℚ)) (hl : allPositive l) :
    {z : A × A | ∀ p ∈ l, P.d p.1 z.1 z.2 < (p.2 : ℝ)} ∈ 𝓤 A := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp : 0 < (p.2 : ℝ) := by exact_mod_cast hl p List.mem_cons_self
    have hm : {z : A × A | P.d p.1 z.1 z.2 < (p.2 : ℝ)} ∈ 𝓤 A := by
      rw [h]
      exact mem_iInf_of_mem p.1 (mem_iInf_of_mem (p.2 : ℝ)
        (mem_iInf_of_mem hp (mem_principal_self _)))
    have htail := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
    filter_upwards [hm,htail] with z h₁ h₂
    exact fun t ht => (List.mem_cons.mp ht).elim (fun e => e.symm ▸ h₁) (h₂ t)

theorem uniformContinuous_right_of_finiteModulus {A I : Type*} [UniformSpace A] [Group A]
    {P : GaugeFamily A I} (h : GaugeJoint P)
    (hl : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y)
    {a : A} (ha : FiniteConjugateModulus P a) :
    UniformContinuous (fun x : A => x*a) := by
  apply (IsUniformInducing.uniformContinuous_iff (toJoint h)).mpr
  apply uniformContinuous_pi.mpr
  intro i
  rw [uniformContinuous_def]
  intro s hs
  obtain ⟨ε,he,hsub⟩ := Metric.mem_uniformity_dist.mp hs
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn he
  obtain ⟨l,hl₀,hL⟩ := ha i q (by exact_mod_cast hq)
  apply mem_of_superset (finiteEntourage_mem h l hl₀)
  intro z hz
  apply hsub
  change dist (gaugeCoordinate P i (z.1*a)) (gaugeCoordinate P i (z.2*a)) < ε
  rw [gaugeCoordinate_dist]
  have hHead (j : I) (x y : A) : P.d j 1 (x⁻¹*y) = P.d j x y := by
    simpa only [inv_mul_cancel] using hl j x⁻¹ x y
  rw [← hHead]
  apply lt_trans _ hq'
  simpa only [mul_inv_rev,mul_assoc] using hL (z.1⁻¹*z.2) (fun p hp => (hHead _ _ _).trans_lt (hz p hp))

theorem uniformContinuous_right_of_generators {A I : Type*} [UniformSpace A] [Group A]
    {P : GaugeFamily A I} (h : GaugeJoint P)
    (hl : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y)
    (S : Set A) (hS : Submonoid.closure S = ⊤)
    (hm : ∀ a ∈ S, FiniteConjugateModulus P a) : RightUniform A := by
  intro a
  have ha : a ∈ Submonoid.closure S := hS.symm ▸ Submonoid.mem_top a
  induction ha using Submonoid.closure_induction with
  | mem x hx => exact uniformContinuous_right_of_finiteModulus h hl (hm x hx)
  | one =>
    rw [show (fun b : A => b*1) = id from funext mul_one]
    exact uniformContinuous_id
  | mul x y hx hy h₁ h₂ => simpa only [Function.comp_def,mul_assoc] using h₂.comp h₁

theorem joint_of_leftUniform_topology {G I : Type*} [UniformSpace G] [Group G] [IsLeftUniformGroup G]
    {P : GaugeFamily G I} (h : IsInducing (fun (a : G) i => gaugeCoordinate P i a))
    (hl : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y) :
    GaugeJoint P := by
  have hnhds : 𝓝 (1 : G) = ⨅ i : I, ⨅ r > (0 : ℝ), 𝓟 {x : G | P.d i 1 x < r} := by
    rw [h.nhds_eq_comap,nhds_pi,Filter.pi]
    simp only [Filter.comap_iInf,Filter.comap_comap]
    congr 1
    funext i
    rw [(Metric.nhds_basis_ball (x := gaugeCoordinate P i 1)).eq_biInf]
    simp only [Filter.comap_iInf,Filter.comap_principal]
    congr 1
    funext r
    congr 1
    funext hr
    congr 1
    ext x
    change dist (gaugeCoordinate P i x) (gaugeCoordinate P i 1) < r ↔ P.d i 1 x < r
    rw [gaugeCoordinate_dist,P.comm]
  change 𝓤 G = _
  rw [IsLeftUniformGroup.uniformity_eq,hnhds]
  simp only [Filter.comap_iInf,Filter.comap_principal]
  congr 1
  funext i
  congr 1
  funext r
  congr 1
  funext hr
  congr 1
  ext x
  change P.d i 1 (x.1⁻¹*x.2) < r ↔ P.d i x.1 x.2 < r
  rw [show P.d i 1 (x.1⁻¹*x.2) = P.d i x.1 x.2 by simpa only [inv_mul_cancel] using hl i x.1⁻¹ x.1 x.2]

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology Cardinal
open scoped Topology Uniformity Cardinal

universe u

theorem isUniformInducing_of_preserved_gauges {X I : Type*} [UniformSpace X]
    {Q : GaugeFamily X I} (h : GaugeJoint Q)
    {B : I → Type*} [∀ i, MetricSpace (B i)] {f : X → ∀ i, B i}
    (he : ∀ i x y, dist (f x i) (f y i) = Q.d i x y) :
    IsUniformInducing f := by
  rw [isUniformInducing_iff,Pi.uniformity]
  simp only [Filter.comap_iInf,Filter.comap_comap]
  rw [h]
  congr 1
  funext i
  rw [(Metric.uniformity_basis_dist (α := B i)).eq_biInf]
  simp only [Filter.comap_iInf,Filter.comap_principal]
  congr 1
  funext r
  congr 1
  funext hr
  congr 1
  ext x
  change dist (f x.1 i) (f x.2 i) < r ↔ Q.d i x.1 x.2 < r
  rw [he]

/-- The bounded-character group produced by the last stage of the printed
uni:character proof. The rational conjugation moduli need only hold for
the given generators, as they do after the elementary-model transfer. -/
theorem character_completion_host {A I : Type u} [Group A]
    (P : GaugeFamily A I) (hl : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y)
    (S : Set A) (hS : Submonoid.closure S = ⊤)
    (hm : ∀ a ∈ S, FiniteConjugateModulus P a)
    {ν κ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνκ : ν ≤ κ) (hI : #I ≤ ν) (hA : #A ≤ κ) :
    letI := gaugeUniformSpace P
    let h := toJoint (gaugeJoint_of_gaugeUniform P)
    let hL := gaugeLeftStable hl
    let hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P) hl S hS hm
    letI := completedMonoid h hL hR
    IsTopologicalGroup (Completion A)ˣ ∧ CharacterBound (Completion A)ˣ ν ∧
      WeightBound (Completion A)ˣ κ := by
  letI := gaugeUniformSpace P
  let h := toJoint (gaugeJoint_of_gaugeUniform P)
  let hL := gaugeLeftStable hl
  let hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P) hl S hS hm
  letI := completedMonoid h hL hR
  have hi := (observation_inducing h).isInducing.comp (units_induced h hL hR)
  exact ⟨units_topologicalGroup h hL hR,rationalBox_character hi hν hI,
    rationalBox_weight hi (dense_unitsCoe h hL hR) hν hνκ hI hA⟩

/-- A guest whose ordinary topology is generated by the indicated gauges
embeds topologically in the constructed units, with no metrizability
hypothesis on the guest or on the family. -/
theorem character_guest_embedding {A G I : Type*} [Group A] [UniformSpace G]
    [Group G] [IsLeftUniformGroup G] [T0Space G]
    (P : GaugeFamily A I) (hl : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y)
    (S : Set A) (hS : Submonoid.closure S = ⊤)
    (hm : ∀ a ∈ S, FiniteConjugateModulus P a)
    (D : Subgroup G) (hd : Dense (D : Set G)) (f : D →* A)
    (Q : GaugeFamily G I)
    (hTop : IsInducing (fun (a : G) i => gaugeCoordinate Q i a))
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (hPf : ∀ i x y, P.d i (f x) (f y) = Q.d i x.val y.val) :
    letI := gaugeUniformSpace P
    let h := toJoint (gaugeJoint_of_gaugeUniform P)
    let hL := gaugeLeftStable hl
    let hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P) hl S hS hm
    letI := completedMonoid h hL hR
    ∃ q : G →* (Completion A)ˣ, IsEmbedding q ∧
      (∀ i x y, dist (observation (gaugeCoordinate P) (q x : Completion A) i)
        (observation (gaugeCoordinate P) (q y : Completion A) i) = Q.d i x y) ∧
      ∀ x : D, (q x : Completion A) = (f x : Completion A) := by
  letI := gaugeUniformSpace P
  let h := toJoint (gaugeJoint_of_gaugeUniform P)
  let hL := gaugeLeftStable hl
  let hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P) hl S hS hm
  letI := completedMonoid h hL hR
  have hQ : GaugeJoint Q := joint_of_leftUniform_topology hTop hQl
  have hQc (i : I) : Continuous (fun p : G × G => Q.d i p.1 p.2) := by
    have ht : Continuous (fun x : G => gaugeCoordinate Q i x) :=
      (continuous_apply i).comp hTop.continuous
    convert (ht.comp continuous_fst).dist (ht.comp continuous_snd) using 1
    funext p
    exact (gaugeCoordinate_dist Q i p.1 p.2).symm
  have hFit (i : I) (x y : D) :
      dist (gaugeCoordinate P i (f x)) (gaugeCoordinate P i (f y)) = Q.d i x.val y.val :=
    (gaugeCoordinate_dist P i _ _).trans (hPf i x y)
  obtain ⟨q,hq,hp,hqD⟩ := exists_guest_extension h hL hR D hd f Q hQc hQl hFit
  have hi := (observation_inducing h).isInducing.comp (units_induced h hL hR)
  have heObs : IsUniformInducing
      (fun (x : G) i => observation (gaugeCoordinate P) (q x : Completion A) i) :=
    isUniformInducing_of_preserved_gauges hQ hp
  have heq : IsInducing q := hi.of_comp_iff.mp heObs.isInducing
  exact ⟨q,⟨heq,heq.injective⟩,hp,hqD⟩

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology
open scoped Topology

structure RationalBallSystem (A I : Type*) [Group A] where
  test : I → ℚ → A → Prop
  monotone_radius : ∀ i q r x, q < r → test i q x → test i r x
  one : ∀ i q, 0 < q → test i q 1
  inv : ∀ i q x, test i q x⁻¹ ↔ test i q x
  mul : ∀ i q r x y, 0 < q → 0 < r → test i q x → test i r y →
    test i (q+r) (x*y)

variable {A I : Type*} [Group A] (P : RationalBallSystem A I)

def radii (i : I) (x : A) : Set ℝ :=
  ((↑) : ℚ → ℝ) '' {q : ℚ | 0 < q ∧ P.test i q x}

theorem radii_bddBelow (i : I) (x : A) : BddBelow (radii P i x) := by
  refine ⟨0,?_⟩
  rintro _ ⟨q,⟨hq,_⟩,rfl⟩
  exact (Rat.cast_pos.mpr hq).le

def finitePart : Subgroup A where
  carrier := {x | ∀ i, (radii P i x).Nonempty}
  one_mem' := by
    intro i
    exact ⟨1,⟨1,⟨by norm_num,P.one i 1 (by norm_num)⟩,by norm_num⟩⟩
  mul_mem' h₁ h₂ := by
    intro i
    obtain ⟨_,q,⟨hq,hx⟩,rfl⟩ := h₁ i
    obtain ⟨_,r,⟨hr,hy⟩,rfl⟩ := h₂ i
    exact ⟨(q+r : ℚ),⟨q+r,⟨add_pos hq hr,P.mul i q r _ _ hq hr hx hy⟩,rfl⟩⟩
  inv_mem' h := by
    intro i
    obtain ⟨_,q,⟨hq,hq'⟩,rfl⟩ := h i
    exact ⟨q,⟨q,⟨hq,(P.inv _ _ _).mpr hq'⟩,rfl⟩⟩

theorem finitePart_contains_generated (S : Set A) :
    (∀ x ∈ S, ∀ i, ∃ q > 0, P.test i q x) →
      Subgroup.closure S ≤ finitePart P := by
  intro h
  apply (Subgroup.closure_le _).mpr
  intro x hx i
  obtain ⟨q,hq,hq'⟩ := h x hx i
  exact ⟨q,⟨q,⟨hq,hq'⟩,rfl⟩⟩

noncomputable def ballLength (i : I) (x : finitePart P) : ℝ :=
  sInf (radii P i x.val)

theorem ballLength_nonneg (i : I) (x : finitePart P) : 0 ≤ ballLength P i x := by
  apply le_csInf (x.property i)
  rintro _ ⟨q,⟨hq,_⟩,rfl⟩
  exact (Rat.cast_pos.mpr hq).le

theorem ballLength_le_of_test (i : I) (x : finitePart P) (q : ℚ) (hq : 0 < q)
    (ht : P.test i q x.val) : ballLength P i x ≤ q :=
  csInf_le (radii_bddBelow P i x.val) ⟨q,⟨hq,ht⟩,rfl⟩

theorem exists_test_lt (i : I) (x : finitePart P) {r : ℝ} (h : ballLength P i x < r) :
    ∃ q : ℚ, 0 < q ∧ P.test i q x.val ∧ (q : ℝ) < r := by
  obtain ⟨_,⟨q,⟨hq,hq'⟩,rfl⟩,hr⟩ :=
    (csInf_lt_iff (radii_bddBelow P i x.val) (x.property i)).mp h
  exact ⟨q,hq,hq',hr⟩

theorem test_of_ballLength_lt (i : I) (x : finitePart P) {q : ℚ} (h : ballLength P i x < q) :
    P.test i q x.val := by
  obtain ⟨r,hr,hT,hlt⟩ := exists_test_lt P i x h
  exact P.monotone_radius i r q x.val (Rat.cast_lt.mp hlt) hT

theorem ballLength_one (i : I) : ballLength P i 1 = 0 := by
  apply le_antisymm _ (ballLength_nonneg P i 1)
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr
  exact (ballLength_le_of_test P i 1 q (Rat.cast_pos.mp hq) (P.one i q (Rat.cast_pos.mp hq))).trans hqr.le

theorem ballLength_inv (i : I) (x : finitePart P) :
    ballLength P i x⁻¹ = ballLength P i x := by
  unfold ballLength radii
  congr 1
  ext r
  apply exists_congr
  intro q
  simp only [mem_ofPred_eq,Subgroup.coe_inv,P.inv]

theorem ballLength_subadd (i : I) (x y : finitePart P) :
    ballLength P i (x*y) ≤ ballLength P i x + ballLength P i y := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨q,hq,hx,hq'⟩ := exists_test_lt P i x
    (lt_add_of_pos_right _ (half_pos he))
  obtain ⟨r,hr,hy,hr'⟩ := exists_test_lt P i y
    (lt_add_of_pos_right _ (half_pos he))
  have hB := ballLength_le_of_test P i (x*y) (q+r) (add_pos hq hr) (P.mul _ _ _ _ _ hq hr hx hy)
  push_cast at hB
  linarith

noncomputable def gaugesOfBalls : GaugeFamily (finitePart P) I where
  d i x y := ballLength P i (x⁻¹*y)
  self i x := by rw [inv_mul_cancel,ballLength_one]
  comm i x y := by rw [← ballLength_inv P i (y⁻¹*x),mul_inv_rev,inv_inv]
  triangle i x y z := by
    have hx : x⁻¹*z = (x⁻¹*y)*(y⁻¹*z) := by simp [mul_assoc]
    rw [hx]
    exact ballLength_subadd P i _ _

theorem gaugesOfBalls_left (i : I) (a x y : finitePart P) :
    (gaugesOfBalls P).d i (a*x) (a*y) = (gaugesOfBalls P).d i x y := by
  change ballLength P i ((a*x)⁻¹*(a*y)) = ballLength P i (x⁻¹*y)
  simp [mul_inv_rev,mul_assoc]

/-- Exact rational tests on an original guest recover its real length,
despite possibly non-realized rational cuts elsewhere in the model. -/
theorem ballLength_eq_of_exact (i : I) (x : finitePart P) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ q > 0, P.test i q x.val ↔ t < (q : ℝ)) : ballLength P i x = t := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨q,hq,hqr⟩ := exists_rat_btwn hr
    have hp : 0 < q := Rat.cast_pos.mp (ht.trans_lt hq)
    exact (ballLength_le_of_test P i x q hp ((h q hp).mpr hq)).trans hqr.le
  · by_contra! he
    obtain ⟨q,hq,hq',hr⟩ := exists_test_lt P i x he
    exact (not_lt_of_ge hr.le) ((h q hq).mp hq')

def ModelModulus (a : A) : Prop :=
  ∀ i (r : ℚ), 0 < r → ∃ l : List (I × ℚ), allPositive l ∧
    ∀ x : A, (∀ p ∈ l, P.test p.1 p.2 x) → P.test i r (a⁻¹*x*a)

/-- A literal transferred finite implication in the ball predicates gives
the required uniform conjugation modulus after taking infima. -/
theorem finiteModulus_of_ballModel (a : finitePart P) (ha : ModelModulus P a.val) :
    FiniteConjugateModulus (gaugesOfBalls P) a := by
  intro i q hq
  obtain ⟨r,hr,hrq⟩ := exists_between hq
  obtain ⟨l,hl,hL⟩ := ha i r hr
  refine ⟨l,hl,?_⟩
  intro x hx
  have ht : ∀ p ∈ l, P.test p.1 p.2 x.val := by
    intro p hp
    apply test_of_ballLength_lt P p.1 x
    simpa only [gaugesOfBalls,inv_one,one_mul] using hx p hp
  have hb : P.test i r (a⁻¹*x*a : finitePart P).val := hL x.val ht
  change ballLength P i ((1 : finitePart P)⁻¹*(a⁻¹*x*a)) < (q : ℝ)
  rw [inv_one,one_mul]
  exact (ballLength_le_of_test P i _ r hr hb).trans_lt (Rat.cast_lt.mpr hrq)

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology Cardinal
open scoped Topology Uniformity Cardinal Pointwise

universe u

def gaugePullback {A X I : Type*} (P : GaugeFamily X I) (f : A → X) : GaugeFamily A I where
  d i x y := P.d i (f x) (f y)
  self i x := P.self i (f x)
  comm i x y := P.comm i (f x) (f y)
  triangle i x y z := P.triangle i (f x) (f y) (f z)

variable {M I : Type u} [Group M] (B : RationalBallSystem M I)

def liftedGenerators (S : Set M) : Set (Subgroup.closure S) :=
  (fun a : Subgroup.closure S => a.val) ⁻¹' S

theorem liftedGenerators_generate {S : Set M} (hInv : ∀ a ∈ S, a⁻¹ ∈ S) :
    Submonoid.closure (liftedGenerators S) = ⊤ := by
  have hmon : (Subgroup.closure S).toSubmonoid = Submonoid.closure S := by
    rw [Subgroup.closure_toSubmonoid,union_eq_left.mpr]
    intro x hx
    have he : x⁻¹ ∈ S := hx
    simpa only [inv_inv] using hInv (x⁻¹) he
  let D := Subgroup.closure S
  let r := Submonoid.closure (liftedGenerators S)
  have hr : Submonoid.closure S ≤ r.map D.subtype := by
    apply Submonoid.closure_le.mpr
    intro x hx
    let p : D := ⟨x,Subgroup.subset_closure hx⟩
    exact ⟨p,Submonoid.subset_closure (show p ∈ liftedGenerators S from hx),rfl⟩
  have ht : (⊤ : Submonoid D) ≤ r := by
    intro x hx
    have hx' : x.val ∈ Submonoid.closure S := hmon ▸ x.property
    obtain ⟨p,hp,he⟩ := hr hx'
    exact Subtype.ext he ▸ hp
  exact le_antisymm le_top ht

def generatedIntoFinite (S : Set M) (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x) :
    Subgroup.closure S →* finitePart B :=
  Subgroup.inclusion (finitePart_contains_generated B S hFinite)

noncomputable def generatedGauges (S : Set M)
    (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x) : GaugeFamily (Subgroup.closure S) I :=
  gaugePullback (gaugesOfBalls B) (generatedIntoFinite B S hFinite)

theorem generatedGauges_left (S : Set M)
    (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x) :
    ∀ i a x y, (generatedGauges B S hFinite).d i (a*x) (a*y) =
      (generatedGauges B S hFinite).d i x y := by
  intro i a x y
  let f := generatedIntoFinite B S hFinite
  change (gaugesOfBalls B).d i (f (a*x)) (f (a*y)) = (gaugesOfBalls B).d i (f x) (f y)
  rw [map_mul,map_mul,gaugesOfBalls_left]

theorem generatedModuli (S : Set M)
    (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x)
    (hMod : ∀ a ∈ S, ModelModulus B a) :
    ∀ a ∈ liftedGenerators S, FiniteConjugateModulus (generatedGauges B S hFinite) a := by
  intro a ha
  let f := generatedIntoFinite B S hFinite
  intro i q hq
  obtain ⟨l,hl,hA⟩ := finiteModulus_of_ballModel B (f a) (hMod a.val ha) i q hq
  refine ⟨l,hl,?_⟩
  intro x hx
  have he := hA (f x) (fun p hp => by
    have hh := hx p hp
    change (gaugesOfBalls B).d p.1 (f 1) (f x) < (p.2 : ℝ) at hh
    simpa only [map_one] using hh)
  change (gaugesOfBalls B).d i (f 1) (f (a⁻¹*x*a)) < (q : ℝ)
  simpa only [map_one,map_mul,map_inv] using he

theorem generatedModel_host {S : Set M}
    (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x)
    (hInv : ∀ a ∈ S, a⁻¹ ∈ S) (hMod : ∀ a ∈ S, ModelModulus B a)
    {ν κ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνκ : ν ≤ κ) (hI : #I ≤ ν) (hM : #M ≤ κ) :
    let A := Subgroup.closure S
    let P := generatedGauges B S hFinite
    letI := gaugeUniformSpace P
    let hs := gaugeJoint_of_gaugeUniform P
    let hl := generatedGauges_left B S hFinite
    let h := toJoint hs
    let hL := gaugeLeftStable hl
    let hR := uniformContinuous_right_of_generators hs hl (liftedGenerators S)
      (liftedGenerators_generate hInv) (generatedModuli B S hFinite hMod)
    letI := completedMonoid h hL hR
    IsTopologicalGroup (Completion A)ˣ ∧ CharacterBound (Completion A)ˣ ν ∧
      WeightBound (Completion A)ˣ κ :=
  character_completion_host _ (generatedGauges_left B S hFinite) _ (liftedGenerators_generate hInv)
    (generatedModuli B S hFinite hMod) hν hνκ hI ((Cardinal.mk_subtype_le _).trans hM)

theorem generatedModel_gauge_of_guest {G : Type*} [Group G] (Q : GaugeFamily G I)
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (S : Set M) (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x)
    (D : Subgroup G) (f : D →* Subgroup.closure S)
    (hExact : ∀ i x (q : ℚ), 0 < q → (B.test i q (f x).val ↔ Q.d i 1 x.val < (q : ℝ))) :
    ∀ i x y, (generatedGauges B S hFinite).d i (f x) (f y) = Q.d i x.val y.val := by
  intro i x y
  let e := generatedIntoFinite B S hFinite
  change ballLength B i ((e (f x))⁻¹ * e (f y)) = Q.d i x.val y.val
  rw [← map_inv,← map_mul,← map_inv,← map_mul]
  change ballLength B i (e (f (x⁻¹*y))) = Q.d i x.val y.val
  have hq : Q.d i 1 (x.val⁻¹*y.val) = Q.d i x.val y.val := by
    simpa only [inv_mul_cancel] using hQl i x.val⁻¹ x.val y.val
  rw [← hq]
  apply ballLength_eq_of_exact B
  · have hp := Q.triangle i 1 (x.val⁻¹*y.val) 1
    rw [Q.self,Q.comm i (x.val⁻¹*y.val) 1] at hp
    linarith
  · intro q hq
    simpa only [Subgroup.coe_mul,Subgroup.coe_inv,generatedIntoFinite,Subgroup.coe_inclusion,e]
      using hExact i (x⁻¹*y) q hq

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter UniformSpace Topology Cardinal
open scoped Topology Uniformity Cardinal

universe u v

/-- The post-model implication for uni:character with precisely the
rational test data delivered on the selected guest images. The existence
of a common elementary model is not an assumption concealed inside the
host construction. -/
theorem generatedModel_guest {M I : Type u} {G : Type v}
    [Group M] [UniformSpace G] [Group G] [IsLeftUniformGroup G] [T0Space G]
    (B : RationalBallSystem M I) {S : Set M}
    (hFinite : ∀ x ∈ S, ∀ i, ∃ q > 0, B.test i q x)
    (hInv : ∀ a ∈ S, a⁻¹ ∈ S) (hMod : ∀ a ∈ S, ModelModulus B a)
    (D : Subgroup G) (hd : Dense (D : Set G))
    (f : D →* Subgroup.closure S) (Q : GaugeFamily G I)
    (hTop : IsInducing (fun (a : G) i => gaugeCoordinate Q i a))
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (hExact : ∀ i x (q : ℚ), 0 < q → (B.test i q (f x).val ↔ Q.d i 1 x.val < (q : ℝ))) :
    let A := Subgroup.closure S
    let P := generatedGauges B S hFinite
    letI := gaugeUniformSpace P
    let hs := gaugeJoint_of_gaugeUniform P
    let hl := generatedGauges_left B S hFinite
    let h := toJoint hs
    let hL := gaugeLeftStable hl
    let hR := uniformContinuous_right_of_generators hs hl (liftedGenerators S)
      (liftedGenerators_generate hInv) (generatedModuli B S hFinite hMod)
    letI := completedMonoid h hL hR
    ∃ q : G →* (Completion A)ˣ, IsEmbedding q ∧
      (∀ i x y, dist (observation (gaugeCoordinate P) (q x : Completion A) i)
        (observation (gaugeCoordinate P) (q y : Completion A) i) = Q.d i x y) ∧
      ∀ x : D, (q x : Completion A) = (f x : Completion A) :=
  character_guest_embedding _ (generatedGauges_left B S hFinite) _
    (liftedGenerators_generate hInv) (generatedModuli B S hFinite hMod) D hd f Q hTop hQl
    (generatedModel_gauge_of_guest B Q hQl S hFinite D f hExact)

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter
open scoped Topology

universe u

variable {J I : Type u} {G : J → Type u} [∀ j, Group (G j)]

def nonunitSupport (x : ∀ j, G j) : Set J := {j | x j ≠ 1}

def restrictedGroup (G : J → Type u) [∀ j, Group (G j)] : Subgroup (∀ j, G j) where
  carrier := {x | (nonunitSupport x).Finite}
  one_mem' := by
    change (nonunitSupport 1).Finite
    simp [nonunitSupport]
  mul_mem' {x y} hx hy := by
    exact (Set.Finite.union hx hy).subset fun j hj => by
      by_contra h
      have hx : x j = 1 := Classical.not_not.mp (fun hn => h (Or.inl hn))
      have hy : y j = 1 := Classical.not_not.mp (fun hn => h (Or.inr hn))
      exact hj (show x j*y j = 1 by rw [hx,hy,mul_one])
  inv_mem' {x} hx := by
    change (nonunitSupport x⁻¹).Finite
    have he : nonunitSupport x⁻¹ = nonunitSupport x := by
      ext j
      change (x j)⁻¹ ≠ 1 ↔ x j ≠ 1
      simp
    rw [he]
    exact hx

noncomputable def restrictedGuest (j : J) : G j →* restrictedGroup G := by
  classical
  exact (MonoidHom.mulSingle G j).codRestrict _ (fun x =>
    (Set.finite_singleton j).subset (fun i hi => by
      by_contra h
      exact hi (Pi.mulSingle_eq_of_ne h x)))

theorem restrictedGuest_at (j : J) (x : G j) :
    (restrictedGuest (G := G) j x).val j = x := by
  classical
  exact Pi.mulSingle_eq_same j x

theorem restrictedGuest_off (j k : J) (x : G j) (h : k ≠ j) :
    (restrictedGuest (G := G) j x).val k = 1 := by
  classical
  exact Pi.mulSingle_eq_of_ne h x

variable (Q : ∀ j, GaugeFamily (G j) I)

def restrictedLengthValues (i : I) (x : restrictedGroup G) : Set ℝ :=
  insert 0 (range (fun j => (Q j).d i 1 (x.val j)))

theorem gaugeNonneg {A : Type*} (P : GaugeFamily A I) (i : I) (x y : A) : 0 ≤ P.d i x y := by
  have h := P.triangle i x y x
  rw [P.self,P.comm i y x] at h
  linarith

theorem restrictedLengthValues_finite (i : I) (x : restrictedGroup G) :
    (restrictedLengthValues Q i x).Finite := by
  refine (Set.Finite.insert 0 ((x.property : (nonunitSupport x.val).Finite).image
    (fun j => (Q j).d i 1 (x.val j)))).subset ?_
  rintro t (rfl | ⟨j,rfl⟩)
  · exact Or.inl rfl
  · by_cases h : x.val j = 1
    · apply Or.inl
      change (Q j).d i 1 (x.val j) = 0
      rw [h,(Q j).self]
    · exact Or.inr ⟨j,h,rfl⟩

noncomputable def restrictedLength (i : I) (x : restrictedGroup G) : ℝ :=
  sSup (restrictedLengthValues Q i x)

theorem restrictedLength_nonneg (i : I) (x : restrictedGroup G) : 0 ≤ restrictedLength Q i x :=
  le_csSup (restrictedLengthValues_finite Q i x).bddAbove (Or.inl rfl)

theorem coordinateLength_le (i : I) (x : restrictedGroup G) (j : J) :
    (Q j).d i 1 (x.val j) ≤ restrictedLength Q i x :=
  le_csSup (restrictedLengthValues_finite Q i x).bddAbove (Or.inr (mem_range_self _))

theorem restrictedLength_le_of_all (i : I) (x : restrictedGroup G) {r : ℝ}
    (h0 : 0 ≤ r) (h : ∀ j, (Q j).d i 1 (x.val j) ≤ r) : restrictedLength Q i x ≤ r := by
  apply csSup_le (show (restrictedLengthValues Q i x).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro a (rfl | ⟨j,rfl⟩)
  · exact h0
  · exact h j

theorem restrictedLength_mem (i : I) (x : restrictedGroup G) :
    restrictedLength Q i x ∈ restrictedLengthValues Q i x := by
  classical
  let hF := restrictedLengthValues_finite Q i x
  let S := hF.toFinset
  have hS : S.Nonempty := ⟨0,hF.mem_toFinset.mpr (Or.inl rfl)⟩
  let m := S.max' hS
  have hm : m ∈ restrictedLengthValues Q i x := hF.mem_toFinset.mp (Finset.max'_mem _ _)
  have he : restrictedLength Q i x = m := by
    apply le_antisymm _ (le_csSup hF.bddAbove hm)
    exact csSup_le ⟨m,hm⟩ (fun j hj => Finset.le_max' _ _ (hF.mem_toFinset.mpr hj))
  exact he.symm ▸ hm

theorem restrictedLength_lt_iff (i : I) (x : restrictedGroup G) (r : ℝ) :
    restrictedLength Q i x < r ↔ 0 < r ∧ ∀ j, (Q j).d i 1 (x.val j) < r := by
  constructor
  · exact fun h => ⟨(restrictedLength_nonneg Q i x).trans_lt h,
      fun j => (coordinateLength_le Q i x j).trans_lt h⟩
  · rintro ⟨hr,hj⟩
    rcases restrictedLength_mem Q i x with h0 | ⟨j,hEq⟩
    · exact h0.symm ▸ hr
    · exact hEq ▸ hj j

theorem restrictedLength_one (i : I) : restrictedLength Q i 1 = 0 :=
  le_antisymm (restrictedLength_le_of_all Q i 1 le_rfl (fun j => ((Q j).self i 1).le))
    (restrictedLength_nonneg Q i 1)

variable (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)

include hQl

theorem coordLength_inv (i : I) (j : J) (x : G j) :
    (Q j).d i 1 x⁻¹ = (Q j).d i 1 x := by
  simpa only [mul_one,mul_inv_cancel,(Q j).comm i x 1] using (hQl j i x 1 x⁻¹).symm

theorem restrictedLength_inv (i : I) (x : restrictedGroup G) :
    restrictedLength Q i x⁻¹ = restrictedLength Q i x := by
  have hs : (fun j => (Q j).d i 1 ((x⁻¹ : restrictedGroup G).val j)) =
    fun j => (Q j).d i 1 (x.val j) :=
    funext fun j => coordLength_inv Q hQl i j (x.val j)
  unfold restrictedLength restrictedLengthValues
  rw [hs]

theorem coordLength_subadd (i : I) (j : J) (x y : G j) :
    (Q j).d i 1 (x*y) ≤ (Q j).d i 1 x + (Q j).d i 1 y := by
  have he : (Q j).d i x (x*y) = (Q j).d i 1 y := by
    simpa only [mul_one] using hQl j i x 1 y
  exact ((Q j).triangle i 1 x (x*y)).trans_eq (by rw [he])

theorem restrictedLength_subadd (i : I) (x y : restrictedGroup G) :
    restrictedLength Q i (x*y) ≤ restrictedLength Q i x + restrictedLength Q i y :=
  restrictedLength_le_of_all Q i _ (add_nonneg (restrictedLength_nonneg Q i x)
    (restrictedLength_nonneg Q i y)) fun j =>
    (coordLength_subadd Q hQl i j (x.val j) (y.val j)).trans
      (add_le_add (coordinateLength_le Q i x j) (coordinateLength_le Q i y j))

omit hQl

noncomputable def restrictedGauges (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y) : GaugeFamily (restrictedGroup G) I where
  d i x y := restrictedLength Q i (x⁻¹*y)
  self i x := by rw [inv_mul_cancel,restrictedLength_one]
  comm i x y := by rw [← restrictedLength_inv Q hQl i (y⁻¹*x),mul_inv_rev,inv_inv]
  triangle i x y z := by
    have hq : x⁻¹*z = (x⁻¹*y)*(y⁻¹*z) := by simp [mul_assoc]
    rw [hq]
    exact restrictedLength_subadd Q hQl i _ _

include hQl

theorem restrictedGauges_left (i : I) (a x y : restrictedGroup G) :
    (restrictedGauges Q hQl).d i (a*x) (a*y) = (restrictedGauges Q hQl).d i x y := by
  change restrictedLength Q i ((a*x)⁻¹*(a*y)) = restrictedLength Q i (x⁻¹*y)
  simp [mul_inv_rev,mul_assoc]

omit hQl

theorem restrictedLength_guest (i : I) (j : J) (x : G j) :
    restrictedLength Q i (restrictedGuest j x) = (Q j).d i 1 x := by
  apply le_antisymm
  · apply restrictedLength_le_of_all Q i _ (gaugeNonneg (Q j) i 1 x)
    intro k
    by_cases hk : k = j
    · subst k
      rw [restrictedGuest_at]
    · rw [restrictedGuest_off _ _ _ hk,(Q k).self]
      exact gaugeNonneg (Q j) i 1 x
  · simpa only [restrictedGuest_at] using coordinateLength_le Q i (restrictedGuest j x) j

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology UniformSpace
open scoped Topology

universe u
variable {J I : Type u} {G : J → Type u} [∀ j, Group (G j)]
variable (Q : ∀ j, GaugeFamily (G j) I)
variable (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)

def restrictedBalls : RationalBallSystem (restrictedGroup G) I where
  test i q x := restrictedLength Q i x < (q : ℝ)
  monotone_radius _ _ _ _ h₁ h₂ := h₂.trans (Rat.cast_lt.mpr h₁)
  one i q h := (restrictedLength_one Q i).trans_lt (Rat.cast_pos.mpr h)
  inv i _ x := by rw [restrictedLength_inv Q hQl i x]
  mul i q r x y _ _ hx hy := by
    push_cast
    exact (restrictedLength_subadd Q hQl i x y).trans_lt (add_lt_add hx hy)

theorem finiteModulus_of_gaugeTopology {A : Type*} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] {P : GaugeFamily A I}
    (hTop : IsInducing (fun (a : A) i => gaugeCoordinate P i a)) (a : A) :
    FiniteConjugateModulus P a := by
  intro i q hq
  let V : Set A := {x | P.d i 1 (a⁻¹*x*a) < (q : ℝ)}
  have hopen : IsOpen V := by
    let f (x : A) := gaugeCoordinate P i (a⁻¹*x*a)
    have hf : Continuous f := ((continuous_apply i).comp hTop.continuous).comp
      ((continuous_id.const_mul a⁻¹).mul_const a)
    have he : V = f ⁻¹' Metric.ball (gaugeCoordinate P i 1) q := by
      ext x
      change P.d i 1 (a⁻¹*x*a) < (q : ℝ) ↔
        dist (gaugeCoordinate P i (a⁻¹*x*a)) (gaugeCoordinate P i 1) < (q : ℝ)
      rw [gaugeCoordinate_dist,P.comm i 1 (a⁻¹*x*a)]
    rw [he]
    exact Metric.isOpen_ball.preimage hf
  have h1 : (1 : A) ∈ V := by
    change P.d i 1 (a⁻¹*1*a) < (q : ℝ)
    rw [mul_one,inv_mul_cancel,P.self]
    exact Rat.cast_pos.mpr hq
  obtain ⟨l,hl,hsub⟩ := (rationalBox_basis hTop 1).mem_iff.mp (hopen.mem_nhds h1)
  refine ⟨l,hl,fun x hx => hsub ?_⟩
  intro b hb
  change dist (gaugeCoordinate P b.1 x) (gaugeCoordinate P b.1 1) < (b.2 : ℝ)
  rw [gaugeCoordinate_dist,P.comm b.1 x 1]
  exact hx b hb

/-- In the actual restricted product, only the finitely many nontrivial
coordinates of the conjugator need specific tests; the output test itself
controls all other coordinates. -/
theorem restricted_modelModulus {G : J → Type u} [∀ j, Group (G j)]
    (Q : ∀ j, GaugeFamily (G j) I)
    (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)
    [∀ j, TopologicalSpace (G j)] [∀ j, IsTopologicalGroup (G j)]
    (hTop : ∀ j, IsInducing (fun (a : G j) i => gaugeCoordinate (Q j) i a))
    (a : restrictedGroup G) :
    ModelModulus (restrictedBalls Q hQl) a := by
  classical
  intro i r hr
  have hm (j : J) := finiteModulus_of_gaugeTopology (hTop j) (a.val j) i r hr
  choose l hl hm using hm
  let S := a.property.toFinset
  let L := (i,r) :: (S.toList.flatMap l)
  refine ⟨L,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · exact hp.symm ▸ hr
    · obtain ⟨j,hj,hjp⟩ := List.mem_flatMap.mp hp
      exact hl j p hjp
  · intro x hx
    apply (restrictedLength_lt_iff Q i _ _).mpr
    refine ⟨Rat.cast_pos.mpr hr,?_⟩
    intro j
    by_cases hj : a.val j = 1
    · have hv := (restrictedLength_lt_iff Q i x _).mp (hx (i,r) List.mem_cons_self)
      change (Q j).d i 1 ((a.val j)⁻¹ * x.val j * a.val j) < (r : ℝ)
      simpa only [hj,inv_one,one_mul,mul_one] using hv.2 j
    · have hj' : j ∈ S.toList := Finset.mem_toList.mpr (a.property.mem_toFinset.mpr hj)
      have hGet (p : I × ℚ) (hp : p ∈ l j) : (Q j).d p.1 1 (x.val j) < (p.2 : ℝ) :=
        ((restrictedLength_lt_iff Q p.1 x _).mp
          (hx p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj',hp⟩)))).2 j
      exact hm j (x.val j) hGet

end InvariantsUniversality.FamilyLeftCompletion

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder

universe u v w q t
variable {L : Language.{u,v}} {D : Type w}

structure Clause (L : Language.{u,v}) (D : Type w) where
  vars : Finset D
  formula : L.Formula vars

def Clause.Holds {M : Type q} [L.Structure M] (c : Clause L D) (a : D → M) : Prop :=
  c.formula.Realize (fun x => a x.val)

theorem Clause.holds_congr {M : Type q} [L.Structure M] (c : Clause L D) {a b : D → M}
    (h : ∀ x ∈ c.vars, a x = b x) :
    c.Holds a ↔ c.Holds b := by
  unfold Clause.Holds
  rw [show (fun x : c.vars => a x.val) = fun x : c.vars => b x.val from
    funext fun x => h x.val x.property]

noncomputable def Clause.merge (a b : Clause L D) : Clause L D := by
  classical
  refine ⟨a.vars ∪ b.vars,?_⟩
  exact a.formula.relabel (fun x => ⟨x.val,Finset.mem_union_left _ x.property⟩) ⊓
    b.formula.relabel (fun x => ⟨x.val,Finset.mem_union_right _ x.property⟩)

theorem Clause.merge_vars (a b : Clause L D) :
    ((a.merge b).vars : Set D) = (↑a.vars : Set D) ∪ ↑b.vars := by
  classical
  simp [Clause.merge]

theorem Clause.merge_holds {M : Type q} [L.Structure M] (a b : Clause L D) (w : D → M) :
    (a.merge b).Holds w ↔ a.Holds w ∧ b.Holds w := by
  classical
  unfold Clause.Holds Clause.merge
  rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
  rfl

noncomputable def Clause.splitAlong (c : Clause L D) (s : Finset D) :
    c.vars → s ⊕ {x : c.vars // x.val ∉ s} := by
  classical
  exact fun x => if h : x.val ∈ s then Sum.inl ⟨x.val,h⟩ else Sum.inr ⟨x,h⟩

noncomputable def Clause.project (c : Clause L D) (s : Finset D) :
    Clause L D := by
  classical
  exact ⟨s,(c.formula.relabel (c.splitAlong s)).iExs {x : c.vars // x.val ∉ s}⟩

theorem Clause.project_vars (c : Clause L D) (s : Finset D) : (c.project s).vars = s := rfl

theorem Clause.project_holds {M : Type q} [L.Structure M] (c : Clause L D) (s : Finset D)
    (a : D → M) :
    (c.project s).Holds a ↔ ∃ b : D → M, c.Holds b ∧
      ∀ x ∉ (↑c.vars : Set D) \ ↑s, b x = a x := by
  classical
  unfold Clause.Holds Clause.project
  rw [Formula.realize_iExs]
  constructor
  · rintro ⟨p,hp⟩
    let b (x : D) := if h : x ∈ (↑c.vars : Set D) \ ↑s then p ⟨⟨x,h.1⟩,h.2⟩ else a x
    refine ⟨b,?_,fun x hx => dite_eq_right hx⟩
    have hp' := Formula.realize_relabel.mp hp
    convert hp' using 1
    funext x
    by_cases h : x.val ∈ s
    · have h' : x.val ∉ (↑c.vars : Set D) \ ↑s := fun he => he.2 h
      simp [b,h',Clause.splitAlong,h,Function.comp_def]
    · have h' : x.val ∈ (↑c.vars : Set D) \ ↑s := ⟨x.property,h⟩
      simp [b,h',Clause.splitAlong,h,Function.comp_def]
  · rintro ⟨b,hb,he⟩
    refine ⟨fun x => b x.val.val,Formula.realize_relabel.mpr ?_⟩
    convert hb using 1
    funext x
    by_cases h : x.val ∈ s
    · have hh := he x.val (fun hm => hm.2 h)
      simpa [Clause.splitAlong,h,Function.comp_def] using hh.symm
    · simp [Clause.splitAlong,h,Function.comp_def]

def Clause.sentence (c : Clause L D) : L[[D]].Sentence :=
  Formula.equivSentence (c.formula.relabel Subtype.val)

theorem Clause.realize_sentence {M : Type q} [L.Structure M] (c : Clause L D) (a : D → M) :
    letI := constantsOn.structure a
    M ⊨ c.sentence ↔ c.Holds a := by
  letI := constantsOn.structure a
  have h := Formula.realize_equivSentence_symm M c.sentence a
  exact h.symm.trans (by simpa only [Clause.sentence,Equiv.symm_apply_apply,Clause.Holds,Function.comp_def] using
    (Formula.realize_relabel (φ := c.formula) (g := Subtype.val) (v := a)))

end InvariantsUniversality.ModelHistory




namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function
open scoped FirstOrder
universe u r
variable {L : Language.{u,u}} {D M₀ : Type u} {R : Type r} [L.Structure M₀]

structure Family (L : Language.{u,u}) (M₀ : Type u) [L.Structure M₀] (R : Type r) (D : Type u) where
  model : R → (L.completeTheory M₀).ModelType.{u,u,u}
  visible : R → Set D
  value : (i : R) → D → model i

namespace Family

variable (F : Family L M₀ R D)

def AgreeOn (s : Finset D) (i j : R) : Prop :=
  ∀ c : Clause L D, c.vars = s → (c.Holds (F.value i) ↔ c.Holds (F.value j))

/-- Finite intersection condition genuinely supplied by choosing the
last-born common name in a history; it mentions actual formula truth. -/
def Amalgamates : Prop :=
  ∀ (i : R) (rows : List R) (s : Finset D), s.Nonempty →
    (∀ x ∈ s, x ∈ F.visible i ∧ ∃ j ∈ rows, x ∈ F.visible j) →
    ∃ j ∈ rows, (↑s : Set D) ⊆ F.visible j ∧ F.AgreeOn s i j

structure RowClause where
  row : R
  clause : Clause L D
  visible : (↑clause.vars : Set D) ⊆ F.visible row
  trueHere : clause.Holds (F.value row)

noncomputable def usedNames (rows : List F.RowClause) : Finset D := by
  classical
  exact rows.foldr (fun c s => c.clause.vars ∪ s) ∅

theorem mem_usedNames {rows : List F.RowClause} (x : D) :
    x ∈ F.usedNames rows ↔ ∃ c ∈ rows, x ∈ c.clause.vars := by
  classical
  induction rows with
  | nil => simp [usedNames]
  | cons a l ih =>
    rw [show F.usedNames (a::l) = a.clause.vars ∪ F.usedNames l from rfl]
    simp [ih,or_and_right,exists_or]

noncomputable def RowClause.add (c : F.RowClause) (p : Clause L D)
    (hvisible : (↑p.vars : Set D) ⊆ F.visible c.row)
    (hp : p.Holds (F.value c.row)) : F.RowClause :=
  ⟨c.row,c.clause.merge p,by
      rw [Clause.merge_vars]
      exact union_subset c.visible hvisible,
    (Clause.merge_holds _ _ _).mpr ⟨c.trueHere,hp⟩⟩

theorem emptyClause_transfer (i : R) (c : Clause L D)
    (he : c.vars = ∅) (hc : c.Holds (F.value i)) (a : D → M₀) :
    c.Holds a := by
  let f (x : c.vars) : Empty := by
    let y : D := x.val
    have hx : y ∈ c.vars := x.property
    have hye : y ∈ (∅ : Finset D) := he ▸ hx
    exact (Finset.notMem_empty _ hye).elim
  let φ : L.Sentence := c.formula.relabel f
  have hC : F.model i ⊨ φ := by
    apply Formula.realize_relabel.mpr
    have heq : (default : Empty → F.model i) ∘ f = fun x => F.value i x.val :=
      funext fun x => (f x).elim
    rw [heq]
    exact hc
  have hBase : M₀ ⊨ φ := (realize_iff_of_model_completeTheory M₀ (F.model i) φ).mp hC
  have hT := Formula.realize_relabel.mp hBase
  have heq : (default : Empty → M₀) ∘ f = fun x => a x.val := funext fun x => (f x).elim
  rw [heq] at hT
  exact hT

theorem transfer_survivors (c : F.RowClause) (l : List F.RowClause)
    (S : Finset D) (hS : (↑S : Set D) = ↑c.clause.vars ∩ ↑(F.usedNames l))
    {a b : D → M₀}
    (hb : ∀ x ∉ (↑c.clause.vars : Set D) \ ↑S, b x = a x)
    (ha : ∀ p ∈ l, p.clause.Holds a) :
    ∀ p ∈ l, p.clause.Holds b := by
  intro p hp
  refine (p.clause.holds_congr fun x hx => hb x ?_).mpr (ha p hp)
  rintro ⟨hx',hn⟩
  apply hn
  rw [hS]
  exact ⟨hx',(F.mem_usedNames x).mpr ⟨p,hp,hx⟩⟩

/-- The shared-constant elimination proves actual simultaneous finite
realizability in the base model. May enlarge one surviving formula, but
strictly decreases the number of listed row clauses. -/
theorem finite_history_realizes [Nonempty M₀] (hF : F.Amalgamates) (l : List F.RowClause) :
    ∃ a : D → M₀, ∀ c ∈ l, c.clause.Holds a := by
  classical
  have core : ∀ n (l : List F.RowClause), l.length = n →
      ∃ a : D → M₀, ∀ c ∈ l, c.clause.Holds a := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro rows hn
      cases rows with
      | nil => exact ⟨fun _ => Classical.choice inferInstance,by simp⟩
      | cons c l =>
        let S := c.clause.vars ∩ F.usedNames l
        have hS : (↑S : Set D) = ↑c.clause.vars ∩ ↑(F.usedNames l) := by simp [S]
        let p := c.clause.project S
        have hp : p.Holds (F.value c.row) :=
          (c.clause.project_holds S _).mpr ⟨F.value c.row,c.trueHere,fun _ _ => rfl⟩
        have hlt : l.length < n := by
          rw [← hn,List.length_cons]
          exact Nat.lt_succ_self _
        have help (a : D → M₀) (hm : ∀ d ∈ l, d.clause.Holds a) (ha : p.Holds a) :
            ∃ a : D → M₀, ∀ d ∈ c::l, d.clause.Holds a := by
          obtain ⟨b,hb,hc⟩ := (c.clause.project_holds S a).mp ha
          exact ⟨b,fun d hd => (List.mem_cons.mp hd).elim (fun e => e.symm ▸ hb)
            (F.transfer_survivors c l S hS hc hm d)⟩
        by_cases hEmpty : S = ∅
        · obtain ⟨a,ha⟩ := ih l.length hlt l rfl
          exact help a ha (F.emptyClause_transfer c.row p hEmpty hp a)
        · have hnon : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
          have hs (x : D) (hx : x ∈ S) :
              x ∈ F.visible c.row ∧ ∃ j ∈ l.map RowClause.row, x ∈ F.visible j := by
            have hx' : x ∈ (↑S : Set D) := hx
            rw [hS] at hx'
            obtain ⟨r,hr,hxr⟩ := (F.mem_usedNames x).mp hx'.2
            exact ⟨c.visible hx'.1,r.row,List.mem_map.mpr ⟨r,hr,rfl⟩,r.visible hxr⟩
          obtain ⟨j,hj,hvis,hAgree⟩ := hF c.row (l.map RowClause.row) S hnon hs
          obtain ⟨r,hr,hrow⟩ := List.mem_map.mp hj
          have hpj : p.Holds (F.value j) := (hAgree p rfl).mp hp
          let mod (d : F.RowClause) : F.RowClause :=
            if hd : d.row = j then RowClause.add F d p (by rw [hd]; exact hvis) (by rw [hd]; exact hpj) else d
          have hmLen : (l.map mod).length < n := by simpa only [List.length_map] using hlt
          obtain ⟨a,ha⟩ := ih (l.map mod).length hmLen (l.map mod) rfl
          have hTake (d : F.RowClause) (hd : d ∈ l) : (mod d).clause.Holds a :=
            ha (mod d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
          have hj' : (r.clause.merge p).Holds a := by
            simpa only [mod,dite_eq_left hrow,RowClause.add] using hTake r hr
          refine help a (fun d hd => ?_) ((Clause.merge_holds _ _ _).mp hj').2
          have hx := hTake d hd
          by_cases he : d.row = j
          · exact ((Clause.merge_holds d.clause p a).mp (by
              simpa only [mod,dite_eq_left he,RowClause.add] using hx)).1
          · simpa only [mod,dite_eq_right he] using hx
  exact core l.length l rfl

end Family
end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u r
variable {L : Language.{u,u}} {D M₀ : Type u} {R : Type r} [L.Structure M₀]
namespace Family
variable (F : Family L M₀ R D)

def baseTheory (_F : Family L M₀ R D) : L[[D]].Theory :=
  (L.lhomWithConstants D).onTheory (L.completeTheory M₀)

def historyTheory : L[[D]].Theory :=
  F.baseTheory ∪ range (fun c : F.RowClause => c.clause.sentence)

theorem finiteCover (K : Finset L[[D]].Sentence) (hK : (↑K : Set L[[D]].Sentence) ⊆ F.historyTheory) :
    ∃ l : List F.RowClause, ∀ φ ∈ K, φ ∈ F.baseTheory ∨
      ∃ c ∈ l, c.clause.sentence = φ := by
  classical
  induction K using Finset.induction_on with
  | empty => exact ⟨[],by simp⟩
  | insert φ K hφ ih =>
    obtain ⟨l,hl⟩ := ih fun p hp => hK (Finset.mem_insert_of_mem hp)
    rcases hK (Finset.mem_insert_self φ K) with hBase | ⟨d,hd⟩
    · exact ⟨l,fun p hp => (Finset.mem_insert.mp hp).elim (fun he => Or.inl (he.symm ▸ hBase)) (hl p)⟩
    · refine ⟨d::l,fun p hp => ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | he
      · exact Or.inr ⟨d,List.mem_cons_self,hd⟩
      · rcases hl p he with hh | ⟨e,hem,her⟩
        · exact Or.inl hh
        · exact Or.inr ⟨e,List.mem_cons_of_mem d hem,her⟩

theorem historyTheory_satisfiable [Nonempty M₀] (hF : F.Amalgamates) :
    F.historyTheory.IsSatisfiable := by
  apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
  intro K hK
  obtain ⟨l,hl⟩ := F.finiteCover K hK
  obtain ⟨a,ha⟩ := F.finite_history_realizes hF l
  letI := constantsOn.structure a
  letI : L[[D]].Structure M₀ := L.withConstantsStructure D
  have hM : M₀ ⊨ (K : L[[D]].Theory) := by
    constructor
    intro φ hφ
    rcases hl φ hφ with hb | ⟨d,hd,rfl⟩
    · obtain ⟨ψ,hψ,he⟩ := hb
      rw [← he]
      exact (LHom.realize_onSentence M₀ (L.lhomWithConstants D) ψ).mpr hψ
    · exact (d.clause.realize_sentence a).mpr (ha d hd)
  exact Theory.Model.isSatisfiable M₀

theorem smallHistoryModel [Nonempty M₀] (hF : F.Amalgamates) (κ : Cardinal.{u})
    (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (hD : #D ≤ κ) :
    ∃ N : F.historyTheory.ModelType.{u,u,u}, #N ≤ κ := by
  classical
  let N := (F.historyTheory_satisfiable hF).some
  by_cases h : #N ≤ κ
  · exact ⟨N,h⟩
  · have hN : κ ≤ #N := (lt_of_not_ge h).le
    have hLang : (L[[D]]).card ≤ κ := by
      rw [card_withConstants,Cardinal.lift_id,Cardinal.lift_id]
      exact (add_le_add hL hD).trans_eq (by simpa only [max_self] using
        (Cardinal.add_eq_max hκ : κ+κ = max κ κ))
    obtain ⟨S,_,hS⟩ := exists_elementarySubstructure_card_eq L[[D]] (M := N)
      ∅ κ hκ (by simp) (by simpa only [Cardinal.lift_id] using hLang)
        (by simpa only [Cardinal.lift_id] using hN)
    refine ⟨S.toModel F.historyTheory,?_⟩
    change #S ≤ κ
    simpa only [Cardinal.lift_id] using hS.le

theorem history_realizes_of_model (N : F.historyTheory.ModelType.{u,u,u}) :
    letI : L.Structure N := (L.lhomWithConstants D).reduct N
    ∀ c : F.RowClause, c.clause.Holds (fun d => (L.con d : N)) := by
  letI : L.Structure N := (L.lhomWithConstants D).reduct N
  letI : (L.lhomWithConstants D).IsExpansionOn N := inferInstance
  intro c
  have h : N ⊨ c.clause.sentence :=
    Theory.realize_sentence_of_mem _ (show c.clause.sentence ∈ F.historyTheory from Or.inr (mem_range_self _))
  exact Formula.realize_relabel.mp ((Formula.realize_equivSentence N _).mp h)

end Family
end InvariantsUniversality.ModelHistory




namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal

universe u r
variable {L : Language.{u,u}} {W M₀ : Type u} {R : Type r} [L.Structure M₀] [LinearOrder W]

abbrev SingletonName (L : Language.{u,u}) (W : Type u) [LinearOrder W] :=
  (i : W) × Set (L.Formula (Iic i))

variable (M : R → (L.completeTheory M₀).ModelType.{u,u,u})
variable (v : (r : R) → W → M r)

def prefixType (r : R) (i : W) : Set (L.Formula (Iic i)) :=
  {φ | φ.Realize (fun j : Iic i => v r j.val)}

def singletonName (r : R) (i : W) : SingletonName L W :=
  ⟨i,prefixType M v r i⟩

def singletonFamily : Family L M₀ R (SingletonName L W) where
  model := M
  visible r := range (singletonName M v r)
  value r x := v r x.1

theorem name_of_visible {r : R} {x : SingletonName L W}
    (hx : x ∈ (singletonFamily M v).visible r) :
    singletonName M v r x.1 = x := by
  obtain ⟨i,rfl⟩ := hx
  rfl

theorem prefixType_restrict {r t : R} {i k : W} (hi : i ≤ k)
    (he : prefixType M v r k = prefixType M v t k) :
    prefixType M v r i = prefixType M v t i := by
  let f (j : Iic i) : Iic k := ⟨j.val,j.property.trans hi⟩
  ext φ
  have hh : φ.relabel f ∈ prefixType M v r k ↔ φ.relabel f ∈ prefixType M v t k := by rw [he]
  simpa only [prefixType,Set.mem_ofPred_eq,Formula.realize_relabel,Function.comp_def,f] using hh

theorem name_restrict {r t : R} {i k : W} (hi : i ≤ k)
    (he : prefixType M v r k = prefixType M v t k) :
    singletonName M v r i = singletonName M v t i :=
  congrArg (Sigma.mk i) (prefixType_restrict M v hi he)

/-- Actual singleton histories from complete prefix types satisfy the
finite shared-name transport condition. The maximum is over a finite
set of used names, not the possibly singular stage order. -/
theorem singleton_amalgamates : (singletonFamily M v).Amalgamates := by
  classical
  intro r rows s hs hseen
  let t := s.image Sigma.fst
  have ht : t.Nonempty := hs.image _
  let k := t.max' ht
  have hk : k ∈ t := Finset.max'_mem _ _
  obtain ⟨b,hb,hbk⟩ := Finset.mem_image.mp hk
  have hbr : singletonName M v r b.1 = b := name_of_visible M v (hseen b hb).1
  obtain ⟨j,hjr,hbj⟩ := (hseen b hb).2
  have hbj' : singletonName M v j b.1 = b := name_of_visible M v hbj
  have htypeb : prefixType M v r b.1 = prefixType M v j b.1 :=
    eq_of_heq (Sigma.mk.inj_iff.mp (hbr.trans hbj'.symm)).2
  have htype : prefixType M v r k = prefixType M v j k := (hbk : b.1 = k) ▸ htypeb
  have hle (x : s) : x.val.1 ≤ k := Finset.le_max' t _ (Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩)
  refine ⟨j,hjr,?_,?_⟩
  · intro x hx
    have hr := name_of_visible M v (hseen x hx).1
    exact ⟨x.1,(name_restrict M v (hle ⟨x,hx⟩) htype).symm.trans hr⟩
  · intro c hc
    have hcle (x : c.vars) : x.val.1 ≤ k := hle ⟨x.val,by
      let b := x.val
      have hB : b ∈ c.vars := x.property
      exact hc ▸ hB⟩
    let f (x : c.vars) : Iic k := ⟨x.val.1,hcle x⟩
    have hh : c.formula.relabel f ∈ prefixType M v r k ↔
        c.formula.relabel f ∈ prefixType M v j k := by rw [htype]
    change c.formula.Realize (fun x : c.vars => v r x.val.1) ↔
      c.formula.Realize (fun x : c.vars => v j x.val.1)
    simpa only [prefixType,Set.mem_ofPred_eq,Formula.realize_relabel,Function.comp_def,f] using hh

end InvariantsUniversality.ModelHistory


namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
universe u r
variable {L : Language.{u,u}} {W M₀ : Type u} {R : Type r}
variable [L.Structure M₀] [LinearOrder W]
variable (M : R → (L.completeTheory M₀).ModelType.{u,u,u})
variable (v : (r : R) → W → M r)

theorem Singleton_preserves_formula (N : (singletonFamily M v).historyTheory.ModelType.{u,u,u})
    (r : R) {n : ℕ} (φ : L.Formula (Fin n)) (a : Fin n → W) :
    letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
    φ.Realize (fun i => (L.con (singletonName M v r (a i)) : N)) ↔
      φ.Realize (fun i => v r (a i)) := by
  classical
  letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
  let F := singletonFamily M v
  let t (i : Fin n) := singletonName M v r (a i)
  let S := Finset.univ.image t
  let f (i : Fin n) : S := ⟨t i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have go (ψ : L.Formula (Fin n)) (hψ : ψ.Realize (fun i => v r (a i))) :
      ψ.Realize (fun i => (L.con (t i) : N)) := by
    let c : Clause L (SingletonName L W) := ⟨S,ψ.relabel f⟩
    have hv : (↑S : Set (SingletonName L W)) ⊆ F.visible r := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨a i,rfl⟩
    have hc : c.Holds (F.value r) := Formula.realize_relabel.mpr hψ
    exact Formula.realize_relabel.mp (F.history_realizes_of_model N ⟨r,c,hv,hc⟩)
  constructor
  · intro hh
    by_contra h
    have hNot := (Formula.realize_not (φ := φ) (v := fun i => v r (a i))).mpr h
    exact (Formula.realize_not.mp (go φ.not hNot)) hh
  · exact go φ

noncomputable def singletonElementary (N : (singletonFamily M v).historyTheory.ModelType.{u,u,u})
    (r : R) (hr : Surjective (v r)) :
    letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
    M r ↪ₑ[L] N := by
  letI : L.Structure N := (L.lhomWithConstants (SingletonName L W)).reduct N
  let pick (x : M r) := Classical.choose (hr x)
  have hPick (x : M r) : v r (pick x) = x := Classical.choose_spec (hr x)
  refine ⟨fun x => (L.con (singletonName M v r (pick x)) : N),?_⟩
  intro n φ xs
  have h := Singleton_preserves_formula M v N r φ (pick ∘ xs)
  simpa only [Function.comp_def,hPick] using h

end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal Ordinal
open scoped FirstOrder Cardinal Ordinal

universe u
variable {L : Language.{u,u}}

theorem card_Iic_ord_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (i : κ.ord.ToType) :
    #(Iic i) < κ := by
  classical
  have hio : #(Iio i) < κ := by
    letI : IsWellOrder κ.ord.ToType (· < ·) := isWellOrder_lt
    calc
      #(Iio i) = (Ordinal.typein ((· < ·) : κ.ord.ToType → κ.ord.ToType → Prop) i).card :=
        (Ordinal.card_typein (r := (· < ·)) i).symm
      _ < κ := Cardinal.lt_ord.mp (by simpa only [Ordinal.type_toType] using
        (Ordinal.typein_lt_type (· < ·) i))
  let f (j : Iic i) : Option (Iio i) := if h : j.val < i then some ⟨j.val,h⟩ else none
  have hf : Injective f := by
    intro x y h
    by_cases hx : x.val < i <;> by_cases hy : y.val < i
    · have he : some (⟨x.val,hx⟩ : Iio i) = some ⟨y.val,hy⟩ := by
        simpa only [f,dite_eq_left hx,dite_eq_left hy] using h
      exact Subtype.ext (congrArg (fun t : Iio i => t.val) (Option.some.inj he))
    · simp [f,hx,hy] at h
    · simp [f,hx,hy] at h
    · exact Subtype.ext ((le_antisymm x.property (le_of_not_gt hx)).trans
        (le_antisymm y.property (le_of_not_gt hy)).symm)
  exact (Cardinal.mk_le_of_injective hf).trans_lt
    (by rw [Cardinal.mk_option]; exact Cardinal.add_lt_of_lt hκ.le hio (one_lt_aleph0.trans hκ))

theorem card_formulas_le (A : Type u) : #(L.Formula A) ≤ max ℵ₀ (#A + L.card) := by
  let f (φ : L.Formula A) : Σ n, L.BoundedFormula A n := ⟨0,φ⟩
  have hf : Injective f := fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (Cardinal.mk_le_of_injective hf).trans
    (by simpa only [Cardinal.lift_id] using
      (FirstOrder.Language.BoundedFormula.card_le (L := L) (α := A)))

theorem singletonName_card {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) :
    #(SingletonName L κ.ord.ToType) ≤ κ := by
  have hty (i : κ.ord.ToType) : #(Set (L.Formula (Iic i))) ≤ κ := by
    rw [Cardinal.mk_set]
    exact (Cardinal.le_powerlt 2 ((card_formulas_le _).trans_lt (max_lt_iff.mpr
      ⟨hκ,Cardinal.add_lt_of_lt hκ.le (card_Iic_ord_lt hκ i) hL⟩))).trans_eq hpow
  rw [SingletonName,Cardinal.mk_sigma]
  refine (Cardinal.sum_le_sum _ (fun _ => κ) hty).trans ?_
  rw [Cardinal.sum_const',Cardinal.mk_toType,Cardinal.card_ord]
  exact (Cardinal.mul_eq_left hκ.le le_rfl (ne_of_gt (aleph0_pos.trans hκ))).le

/-- Singleton history universality, at the exact cardinal-arithmetic
hypothesis of the book. No regularity or cofinality assumption on κ. -/
theorem exists_elementarilyUniversal_model (M₀ : Type u) [L.Structure M₀] [Nonempty M₀]
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hL : L.card < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ N : (L.completeTheory M₀).ModelType.{u,u,u}, #N ≤ κ ∧
      ∀ M : (L.completeTheory M₀).ModelType.{u,u,u}, #M ≤ κ →
        Nonempty (M ↪ₑ[L] N) := by
  classical
  let R := {M : (L.completeTheory M₀).ModelType.{u,u,u} // #M ≤ κ}
  let W := κ.ord.ToType
  let M (r : R) := r.val
  have hEmb (r : R) : Nonempty ((M r).Carrier ↪ W) := by
    apply (Cardinal.le_def _ _).mp
    rw [Cardinal.mk_toType,Cardinal.card_ord]
    exact r.property
  let f (r : R) := Classical.choice (hEmb r)
  let v (r : R) : W → M r := Function.invFun (f r)
  have hv (r : R) : Surjective (v r) :=
    (Function.leftInverse_invFun (f r).injective).surjective
  let F := singletonFamily M v
  obtain ⟨N,hN⟩ := F.smallHistoryModel (singleton_amalgamates M v) κ hκ.le hL.le
    (singletonName_card hκ hL hpow)
  let D := SingletonName L W
  let N₀ : (L.completeTheory M₀).ModelType :=
    (N.subtheoryModel (show F.baseTheory ⊆ F.historyTheory from subset_union_left)).reduct
      (L.lhomWithConstants D)
  refine ⟨N₀,hN,?_⟩
  intro A hA
  exact ⟨singletonElementary M v N ⟨A,hA⟩ (hv ⟨A,hA⟩)⟩

end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal

universe u x y

inductive GroupSymbol : ℕ → Type u where
  | one : GroupSymbol 0
  | inv : GroupSymbol 1
  | mul : GroupSymbol 2

inductive BallSymbol (I : Type u) : ℕ → Type u where
  | cut : I → ℚ → BallSymbol I 1

abbrev BallLanguage (I : Type u) : Language.{u,u} :=
  ⟨GroupSymbol,BallSymbol I⟩

@[instance_reducible] def ballStructure {I : Type u} {A : Type y} [Group A] (test : I → ℚ → A → Prop) :
    (BallLanguage I).Structure A where
  funMap := fun {_n} f x => match f with
    | .one => 1
    | .inv => (x 0)⁻¹
    | .mul => x 0 * x 1
  RelMap := fun {_n} r x => match r with
    | .cut i q => test i q (x 0)

def readOne {I : Type u} {A : Type y} [(BallLanguage I).Structure A] : A :=
  Structure.funMap (L := BallLanguage I) GroupSymbol.one Fin.elim0

def readInv {I : Type u} {A : Type y} [(BallLanguage I).Structure A] (a : A) : A :=
  Structure.funMap (L := BallLanguage I) GroupSymbol.inv (fun _ => a)

def readMul {I : Type u} {A : Type y} [(BallLanguage I).Structure A] (a b : A) : A :=
  Structure.funMap (L := BallLanguage I) GroupSymbol.mul ![a,b]

def readBall {I : Type u} {A : Type y} [(BallLanguage I).Structure A] (i : I) (q : ℚ) (a : A) : Prop :=
  Structure.RelMap (L := BallLanguage I) (BallSymbol.cut i q) (fun _ => a)

def groupOneTerm {I : Type u} {X : Type x} : (BallLanguage I).Term X :=
  .func GroupSymbol.one Fin.elim0

def groupInvTerm {I : Type u} {X : Type x} (φ : (BallLanguage I).Term X) : (BallLanguage I).Term X :=
  .func GroupSymbol.inv (fun _ => φ)

def groupMulTerm {I : Type u} {X : Type x} (p q : (BallLanguage I).Term X) : (BallLanguage I).Term X :=
  .func GroupSymbol.mul ![p,q]

def ballFormula {I : Type u} {X : Type x} (i : I) (q : ℚ) (t : (BallLanguage I).Term X) :
    (BallLanguage I).Formula X :=
  Relations.formula (L := BallLanguage I) (BallSymbol.cut i q) (fun _ => t)

@[simp] theorem realize_groupOneTerm {I : Type u} {X : Type x} {A : Type y} [(BallLanguage I).Structure A]
    (a : X → A) : (groupOneTerm (I := I)).realize a = readOne (I := I) := by
  change Structure.funMap (L := BallLanguage I) GroupSymbol.one (fun i => Term.realize a (Fin.elim0 i)) =
    Structure.funMap (L := BallLanguage I) GroupSymbol.one Fin.elim0
  congr 1
  funext i
  exact Fin.elim0 i

@[simp] theorem realize_groupInvTerm {I : Type u} {X : Type x} {A : Type y} [(BallLanguage I).Structure A]
    (a : X → A) (t : (BallLanguage I).Term X) :
    (groupInvTerm t).realize a = readInv (I := I) (t.realize a) := rfl

@[simp] theorem realize_groupMulTerm {I : Type u} {X : Type x} {A : Type y} [(BallLanguage I).Structure A]
    (a : X → A) (t s : (BallLanguage I).Term X) :
    (groupMulTerm t s).realize a = readMul (I := I) (t.realize a) (s.realize a) := by
  change Structure.funMap (L := BallLanguage I) GroupSymbol.mul
    (fun i => Term.realize a (![t,s] i)) = Structure.funMap (L := BallLanguage I) GroupSymbol.mul
      ![t.realize a,s.realize a]
  congr 1
  funext i
  fin_cases i <;> rfl

@[simp] theorem realize_ballFormula {I : Type u} {X : Type x} {A : Type y} [(BallLanguage I).Structure A]
    (a : X → A) (i : I) (q : ℚ) (t : (BallLanguage I).Term X) :
    (ballFormula i q t).Realize a ↔ readBall i q (t.realize a) :=
  Formula.realize_rel

@[simp] theorem interpreted_one {I : Type u} {A : Type y} [Group A] (P : I → ℚ → A → Prop) :
    @readOne I A (ballStructure P) = 1 := rfl
@[simp] theorem interpreted_inv {I : Type u} {A : Type y} [Group A] (P : I → ℚ → A → Prop) (a : A) :
    @readInv I A (ballStructure P) a = a⁻¹ := rfl
@[simp] theorem interpreted_mul {I : Type u} {A : Type y} [Group A] (P : I → ℚ → A → Prop) (a b : A) :
    @readMul I A (ballStructure P) a b = a*b := rfl
@[simp] theorem interpreted_ball {I : Type u} {A : Type y} [Group A] (P : I → ℚ → A → Prop) (i : I) (q : ℚ) (a : A) :
    @readBall I A (ballStructure P) i q a ↔ P i q a := Iff.rfl

noncomputable def finiteUniversal {L : Language.{u,u}} {X : Type x} [Finite X] (φ : L.Formula X) :
    L.Sentence :=
  (φ.relabel (fun x => Sum.inr x : X → Empty ⊕ X)).iAlls X

theorem realize_finiteUniversal {L : Language.{u,u}} {X : Type x} {A : Type u} [L.Structure A]
    [Finite X] (φ : L.Formula X) :
    A ⊨ finiteUniversal φ ↔ ∀ a : X → A, φ.Realize a := by
  simp only [finiteUniversal,Sentence.Realize,Formula.realize_iAlls,
    Formula.realize_relabel,Function.comp_def,Sum.elim_inr]

theorem realize_all_transfer {L : Language.{u,u}} {X : Type x} {A M : Type u} [L.Structure A]
    [L.Structure M] [M ⊨ L.completeTheory A] [Finite X] (φ : L.Formula X)
    (h : ∀ a : X → A, φ.Realize a) : ∀ m : X → M, φ.Realize m := by
  exact (realize_finiteUniversal φ).mp ((realize_iff_of_model_completeTheory A M _).mpr
    ((realize_finiteUniversal φ).mpr h))

section Group

variable {I A M : Type u} [Group A] (P : I → ℚ → A → Prop)
variable [(BallLanguage I).Structure M]

local notation "INV" => groupInvTerm
local notation "MUL" => groupMulTerm

@[instance_reducible] noncomputable def groupOfBallModel (h : @Theory.Model (BallLanguage I) M
    inferInstance (@Language.completeTheory (BallLanguage I) A (ballStructure P))) : Group M := by
  letI : (BallLanguage I).Structure A := ballStructure P
  letI : M ⊨ (BallLanguage I).completeTheory A := h
  have homAssoc (a b c : M) : readMul (I := I) (readMul (I := I) a b) c =
      readMul (I := I) a (readMul (I := I) b c) := by
    let w (i : Fin 3) : (BallLanguage I).Term (Fin 3) := Term.var i
    have ht := realize_all_transfer
      ((MUL (MUL (w 0) (w 1)) (w 2)).equal (MUL (w 0) (MUL (w 1) (w 2)))) (A := A) (M := M)
    have hb := ht (fun z => by
      simp only [Formula.realize_equal,realize_groupMulTerm,w,Term.realize_var,interpreted_mul,mul_assoc]) ![a,b,c]
    simp only [Formula.realize_equal,realize_groupMulTerm,w,Term.realize_var] at hb
    exact hb
  have leftId (a : M) : readMul (I := I) (readOne (I := I)) a = a := by
    let w : (BallLanguage I).Term (Fin 1) := Term.var 0
    have hb := realize_all_transfer ((MUL (groupOneTerm (I := I)) w).equal w) (A := A) (M := M) (fun z => by
      simp only [Formula.realize_equal,realize_groupMulTerm,realize_groupOneTerm,w,Term.realize_var,
        interpreted_mul,interpreted_one,one_mul]) (fun _ => a)
    simpa only [Formula.realize_equal,realize_groupMulTerm,realize_groupOneTerm,w,Term.realize_var] using hb
  have rightId (a : M) : readMul (I := I) a (readOne (I := I)) = a := by
    let w : (BallLanguage I).Term (Fin 1) := Term.var 0
    have hb := realize_all_transfer ((MUL w (groupOneTerm (I := I))).equal w) (A := A) (M := M) (fun z => by
      simp only [Formula.realize_equal,realize_groupMulTerm,realize_groupOneTerm,w,Term.realize_var,
        interpreted_mul,interpreted_one,mul_one]) (fun _ => a)
    simpa only [Formula.realize_equal,realize_groupMulTerm,realize_groupOneTerm,w,Term.realize_var] using hb
  have leftInv (a : M) : readMul (I := I) (readInv (I := I) a) a = readOne (I := I) := by
    let w : (BallLanguage I).Term (Fin 1) := Term.var 0
    have hb := realize_all_transfer ((MUL (INV w) w).equal (groupOneTerm (I := I))) (A := A) (M := M) (fun z => by
      simp only [Formula.realize_equal,realize_groupMulTerm,realize_groupOneTerm,realize_groupInvTerm,
        w,Term.realize_var,interpreted_mul,interpreted_inv,interpreted_one,inv_mul_cancel]) (fun _ => a)
    simpa only [Formula.realize_equal,realize_groupMulTerm,realize_groupOneTerm,realize_groupInvTerm,
      w,Term.realize_var] using hb
  exact {
    one := readOne (I := I)
    inv := readInv (I := I)
    mul := readMul (I := I)
    mul_assoc := homAssoc
    one_mul := leftId
    mul_one := rightId
    inv_mul_cancel := leftInv
  }

end Group
end InvariantsUniversality.ModelHistory



namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
open FamilyLeftCompletion

universe u x y

section Laws
variable {I A M : Type u} [Group A] [(BallLanguage I).Structure M]
variable (P : RationalBallSystem A I)
variable (h : @Theory.Model (BallLanguage I) M
  inferInstance (@Language.completeTheory (BallLanguage I) A (ballStructure P.test)))

noncomputable def ballSystemOfModel :
    @RationalBallSystem M I (groupOfBallModel P.test h) := by
  letI : (BallLanguage I).Structure A := ballStructure P.test
  letI : M ⊨ (BallLanguage I).completeTheory A := h
  letI : Group M := groupOfBallModel P.test h
  refine {
    test := readBall
    monotone_radius := ?_
    one := ?_
    inv := ?_
    mul := ?_
  }
  · intro i q r a hqr
    let w : (BallLanguage I).Term Unit := Term.var ()
    have ht := realize_all_transfer ((ballFormula i q w).imp (ballFormula i r w))
      (A := A) (M := M) (fun z => by
        simpa only [Formula.realize_imp,realize_ballFormula,w,Term.realize_var,interpreted_ball]
          using P.monotone_radius i q r (z ()) hqr) (fun _ => a)
    simpa only [Formula.realize_imp,realize_ballFormula,w,Term.realize_var] using ht
  · intro i q hq
    have ht := realize_all_transfer (ballFormula i q (groupOneTerm (X := Unit)))
      (A := A) (M := M) (fun z => by
        simpa only [realize_ballFormula,realize_groupOneTerm,interpreted_one,interpreted_ball]
          using P.one i q hq) (fun _ => (1 : M))
    change readBall i q (readOne (I := I) (A := M))
    simpa only [realize_ballFormula,realize_groupOneTerm] using ht
  · intro i q a
    let w : (BallLanguage I).Term Unit := Term.var ()
    have ht := realize_all_transfer ((ballFormula i q (groupInvTerm w)).iff (ballFormula i q w))
      (A := A) (M := M) (fun z => by
        simpa only [Formula.realize_iff,realize_ballFormula,realize_groupInvTerm,w,Term.realize_var,
          interpreted_ball,interpreted_inv] using P.inv i q (z ())) (fun _ => a)
    change readBall i q (readInv (I := I) a) ↔ readBall i q a
    simpa only [Formula.realize_iff,realize_ballFormula,realize_groupInvTerm,w,Term.realize_var] using ht
  · intro i q r a b hq hr
    let w (j : Fin 2) : (BallLanguage I).Term (Fin 2) := Term.var j
    have ht := realize_all_transfer (((ballFormula i q (w 0)) ⊓ (ballFormula i r (w 1))).imp
      (ballFormula i (q+r) (groupMulTerm (w 0) (w 1))))
      (A := A) (M := M) (fun z => by
        simp only [Formula.realize_inf,Formula.realize_imp,realize_ballFormula,
          realize_groupMulTerm,w,Term.realize_var,interpreted_ball,interpreted_mul]
        exact fun hz => P.mul i q r _ _ hq hr hz.1 hz.2) ![a,b]
    simp only [Formula.realize_inf,Formula.realize_imp,realize_ballFormula,
      realize_groupMulTerm,w,Term.realize_var] at ht
    exact fun ha hb => ht ⟨ha,hb⟩
end Laws

def allBallsFormula {I : Type u} {X : Type x} (w : (BallLanguage I).Term X) :
    List (I × ℚ) → (BallLanguage I).Formula X
  | [] => ⊤
  | p :: l => ballFormula p.1 p.2 w ⊓ allBallsFormula w l

theorem realize_allBallsFormula {I : Type u} {X : Type x} {A : Type y} [(BallLanguage I).Structure A]
    (w : (BallLanguage I).Term X) (a : X → A) (l : List (I × ℚ)) :
    (allBallsFormula w l).Realize a ↔ ∀ p ∈ l, readBall p.1 p.2 (w.realize a) := by
  induction l with
  | nil => simp [allBallsFormula]
  | cons p l ih => simp [allBallsFormula,ih]

noncomputable def conjugacyFormula {I : Type u} (i : I) (q : ℚ) (l : List (I × ℚ)) :
    (BallLanguage I).Formula Unit :=
  let a : (BallLanguage I).Term (Unit ⊕ Unit) := Term.var (.inl ())
  let x : (BallLanguage I).Term (Unit ⊕ Unit) := Term.var (.inr ())
  ((allBallsFormula x l).imp
      (ballFormula i q (groupMulTerm (groupMulTerm (groupInvTerm a) x) a))).iAlls Unit

theorem realize_conjugacyFormula {I : Type u} {A : Type y} [(BallLanguage I).Structure A]
    (a : A) (i : I) (q : ℚ) (l : List (I × ℚ)) :
    (conjugacyFormula i q l).Realize (fun _ => a) ↔
      ∀ x : A, (∀ p ∈ l, readBall p.1 p.2 x) →
        readBall i q (readMul (I := I) (readMul (I := I) (readInv (I := I) a) x) a) := by
  simp only [conjugacyFormula,Formula.realize_iAlls,Formula.realize_imp,realize_allBallsFormula,
    realize_ballFormula,realize_groupMulTerm,realize_groupInvTerm,Term.realize_var,
    Sum.elim_inr,Sum.elim_inl]
  constructor
  · intro h x
    exact h (fun _ => x)
  · intro h w
    exact h (w ())

end InvariantsUniversality.ModelHistory




namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
open FamilyLeftCompletion

universe u

theorem ballLanguage_card_lt {I : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hI : #I < κ) :
    (BallLanguage I).card < κ := by
  have hF : Countable (Σ n, GroupSymbol.{u} n) := by
    refine ⟨⟨fun p => p.1, ?_⟩⟩
    rintro ⟨_,a⟩ ⟨_,b⟩ hab
    cases a <;> cases b <;> first | rfl | contradiction
  let f : (Σ n, BallSymbol I n) → I × ℚ := fun ⟨_,p⟩ => match p with
    | .cut i q => (i,q)
  have hf : Injective f := by
    rintro ⟨_,⟨i,q⟩⟩ ⟨_,⟨i',q'⟩⟩ h
    have hi : i = i' := congrArg Prod.fst h
    have hq : q = q' := congrArg Prod.snd h
    subst i'; subst q'; rfl
  rw [Language.card_eq_card_functions_add_card_relations]
  simp only [Cardinal.lift_id,← Cardinal.mk_sigma]
  change #(Σ n, GroupSymbol.{u} n) + #(Σ n, BallSymbol I n) < κ
  exact Cardinal.add_lt_of_lt hκ.le (Cardinal.mk_le_aleph0.trans_lt hκ)
    (Cardinal.mk_le_of_injective hf |>.trans_lt (by
      rw [Cardinal.mk_prod]
      apply Cardinal.mul_lt_of_lt hκ.le
      · simpa using hI
      · exact ((Cardinal.lift_le.mpr (show #ℚ ≤ ℵ₀ from Cardinal.mk_le_aleph0))).trans_lt (by simpa using hκ)))

theorem small_model_containing {L : Language.{u,u}} {A : Type u} [L.Structure A]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hL : L.card ≤ κ) (T : Set A) (hT : #↥T ≤ κ) :
    ∃ S : L.ElementarySubstructure A, T ⊆ ↑S ∧ #↥S ≤ κ := by
  by_cases ha : #A ≤ κ
  · refine ⟨⊤, by simp, (Cardinal.mk_subtype_le _).trans ha⟩
  · obtain ⟨S,hS,he⟩ := L.exists_elementarySubstructure_card_eq T κ hκ
      (by simpa only [Cardinal.lift_id] using hT)
      (by simpa only [Cardinal.lift_id] using hL)
      (by simpa only [Cardinal.lift_id] using (le_of_not_ge ha))
    exact ⟨S,hS,(by simpa only [Cardinal.lift_id] using he.le)⟩

/-- Elementary transfer of the complete finite implication, with the
conjugating point kept as the free variable. -/
theorem transported_modulus {I A M N : Type u} [Group A] (P : RationalBallSystem A I)
    [sA : (BallLanguage I).Structure A] [sM : (BallLanguage I).Structure M]
    [sN : (BallLanguage I).Structure N] (hA : sA = ballStructure P.test)
    (hN : @Theory.Model (BallLanguage I) N sN (@Language.completeTheory (BallLanguage I) A (ballStructure P.test)))
    (m : M ↪ₑ[BallLanguage I] A) (n : M ↪ₑ[BallLanguage I] N) (a : M)
    (ha : ModelModulus P (m a)) :
    @ModelModulus N I (groupOfBallModel P.test hN) (ballSystemOfModel P hN) (n a) := by
  subst sA
  letI : (BallLanguage I).Structure A := ballStructure P.test
  intro i q hq
  obtain ⟨l,hl,hmain⟩ := ha i q hq
  refine ⟨l,hl,?_⟩
  have ha' : (conjugacyFormula i q l).Realize (fun _ => m a) := by
    rw [realize_conjugacyFormula]
    simpa only [interpreted_ball,interpreted_mul,interpreted_inv] using hmain
  have hm : (conjugacyFormula i q l).Realize (fun _ => a) :=
    (m.map_formula (conjugacyFormula i q l) (fun _ => a)).mp ha'
  have hn : (conjugacyFormula i q l).Realize (fun _ => n a) :=
    (n.map_formula (conjugacyFormula i q l) (fun _ => a)).mpr hm
  exact (realize_conjugacyFormula _ _ _ _).mp hn

end InvariantsUniversality.ModelHistory





namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
open FamilyLeftCompletion

universe u

theorem exists_transferredBalls
    {I A J : Type u} [Group A] (P : RationalBallSystem A I)
    {G : J → Type u} [∀ j, Group (G j)] (e : ∀ j, G j →* A) (he : ∀ j, Injective (e j))
    (hm : ∀ j x, ModelModulus P (e j x)) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) (hI : #I < κ) (hG : ∀ j, #(G j) ≤ κ) :
    ∃ (M : Type u) (gM : Group M) (B : @RationalBallSystem M I gM),
      #M ≤ κ ∧
        ∃ f : ∀ j, @MonoidHom (G j) M (by infer_instance) gM.toMulOneClass.toMulOne,
          (∀ j, Injective (f j)) ∧
          (∀ j i q x, B.test i q (f j x) ↔ P.test i q (e j x)) ∧
          (∀ j x, @ModelModulus M I gM B (f j x)) := by
  classical
  let L := BallLanguage I
  letI : L.Structure A := ballStructure P.test
  have hL : L.card < κ := ballLanguage_card_lt hκ hI
  obtain ⟨N,hN,hUniversal⟩ := exists_elementarilyUniversal_model (L := L) A hκ hL hpow
  letI : Group N := groupOfBallModel P.test (inferInstance : N ⊨ L.completeTheory A)
  let B := ballSystemOfModel P (inferInstance : N ⊨ L.completeTheory A)
  refine ⟨N,inferInstance,B,hN,?_⟩
  have hj (j : J) :
      ∃ f : G j →* N, Injective f ∧
        (∀ i q x, B.test i q (f x) ↔ P.test i q (e j x)) ∧
        ∀ x, ModelModulus B (f x) := by
    let T : Set A := Set.range (e j)
    obtain ⟨S,hS,hcard⟩ := small_model_containing (L := L) hκ.le hL.le T
      (Cardinal.mk_range_le.trans (hG j))
    let l (x : G j) : S := ⟨e j x, hS ⟨x,rfl⟩⟩
    letI : Nonempty S := ⟨l 1⟩
    letI : S ⊨ L.completeTheory A :=
      (S.subtype.theory_model_iff (L.completeTheory A)).mpr inferInstance
    let M := Theory.ModelType.of (L.completeTheory A) S
    obtain ⟨n'⟩ := hUniversal M hcard
    let n : S ↪ₑ[L] N := n'
    have hOne : n (l 1) = (1 : N) := by
      have hl : l 1 = Structure.funMap (L := L) GroupSymbol.one Fin.elim0 := by
        apply Subtype.ext
        change e j 1 = (1 : A)
        exact map_one (e j)
      change n (l 1) = readOne (I := I)
      refine (congrArg n hl).trans ((n.map_fun (GroupSymbol.one : L.Functions 0) Fin.elim0).trans ?_)
      unfold readOne
      congr 1
      funext i
      exact Fin.elim0 i
    have hMul (x y : G j) : n (l (x*y)) = n (l x) * n (l y) := by
      have hl : l (x*y) = Structure.funMap (L := L) GroupSymbol.mul ![l x,l y] := by
        apply Subtype.ext
        change e j (x*y) = (e j x)*(e j y)
        exact map_mul (e j) x y
      change n (l (x*y)) = readMul (I := I) (n (l x)) (n (l y))
      refine (congrArg n hl).trans ((n.map_fun (GroupSymbol.mul : L.Functions 2) ![l x,l y]).trans ?_)
      unfold readMul
      congr 1
      funext i
      fin_cases i <;> rfl
    let f : G j →* N := ⟨⟨fun x => n (l x),hOne⟩,hMul⟩
    refine ⟨f,?_ ,?_ ,?_⟩
    · intro x y heq
      apply he j
      exact congrArg Subtype.val (n.injective (show n (l x) = n (l y) from heq))
    · intro i q x
      change readBall i q (n (l x)) ↔ readBall i q (S.subtype (l x))
      have hf := n.map_formula (ballFormula i q (Term.var () : L.Term Unit)) (fun _ => l x)
      have hs := S.subtype.map_formula (ballFormula i q (Term.var () : L.Term Unit)) (fun _ => l x)
      exact (by simpa only [realize_ballFormula,Term.realize_var,Function.comp_apply] using hf.trans hs.symm)
    · intro x
      exact transported_modulus P rfl inferInstance S.subtype n (l x) (hm j x)
  let f (j : J) := Classical.choose (hj j)
  exact ⟨f,fun j => (Classical.choose_spec (hj j)).1,
    fun j => (Classical.choose_spec (hj j)).2.1,fun j => (Classical.choose_spec (hj j)).2.2⟩

end InvariantsUniversality.ModelHistory


namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology UniformSpace
open scoped Topology
universe u
variable {J I : Type u}
/-- In the actual restricted product, only the finitely many nontrivial
coordinates of the conjugator need specific tests; the output test itself
controls all other coordinates. -/
theorem restricted_modelModulus_from_local {G : J → Type u} [∀ j, Group (G j)]
    (Q : ∀ j, GaugeFamily (G j) I)
    (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)
    (hLocal : ∀ j (a : G j), FiniteConjugateModulus (Q j) a)
    (a : restrictedGroup G) :
    ModelModulus (restrictedBalls Q hQl) a := by
  classical
  intro i r hr
  have hm (j : J) := hLocal j (a.val j) i r hr
  choose l hl hm using hm
  let S := a.property.toFinset
  let L := (i,r) :: (S.toList.flatMap l)
  refine ⟨L,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with hp | hp
    · exact hp.symm ▸ hr
    · obtain ⟨j,hj,hjp⟩ := List.mem_flatMap.mp hp
      exact hl j p hjp
  · intro x hx
    apply (restrictedLength_lt_iff Q i _ _).mpr
    refine ⟨Rat.cast_pos.mpr hr,?_⟩
    intro j
    by_cases hj : a.val j = 1
    · have hv := (restrictedLength_lt_iff Q i x _).mp (hx (i,r) List.mem_cons_self)
      change (Q j).d i 1 ((a.val j)⁻¹ * x.val j * a.val j) < (r : ℝ)
      simpa only [hj,inv_one,one_mul,mul_one] using hv.2 j
    · have hj' : j ∈ S.toList := Finset.mem_toList.mpr (a.property.mem_toFinset.mpr hj)
      have hGet (p : I × ℚ) (hp : p ∈ l j) : (Q j).d p.1 1 (x.val j) < (p.2 : ℝ) :=
        ((restrictedLength_lt_iff Q p.1 x _).mp
          (hx p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj',hp⟩)))).2 j
      exact hm j (x.val j) hGet

end InvariantsUniversality.FamilyLeftCompletion

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal Topology UniformSpace
open scoped FirstOrder Cardinal Topology Uniformity
open FamilyLeftCompletion

universe u

/-- The common bounded-weight, bounded-character host for an arbitrary
set family already equipped with its left-invariant generating gauges.
Only the selected dense subgroups, not the guests, need small cardinality. -/
theorem smallerCharacter_host_of_templates
    {I J : Type u} {G : J → Type u} [∀ j, Group (G j)]
    (Q : ∀ j, GaugeFamily (G j) I)
    (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)
    (hLocal : ∀ j (a : G j), FiniteConjugateModulus (Q j) a)
    {ν κ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνκ : ν < κ) (hI : #I ≤ ν)
    (hpow : (2 : Cardinal) ^< κ = κ) (hG : ∀ j, #(G j) ≤ κ) :
    ∃ (H : Type u) (gH : Group H) (tH : TopologicalSpace H),
      letI := gH
      letI := tH
      IsTopologicalGroup H ∧ T0Space H ∧ CharacterBound H ν ∧ WeightBound H κ ∧
        ∀ (X : Type u) [Group X] [UniformSpace X] [IsLeftUniformGroup X] [T0Space X]
          (R : GaugeFamily X I) (_hRl : ∀ i a x y, R.d i (a*x) (a*y) = R.d i x y)
          (_hTop : IsInducing (fun (a : X) i => gaugeCoordinate R i a))
          (D : Subgroup X) (_hd : Dense (D : Set X)) (j : J) (c : D →* G j)
          (_hExact : ∀ i x y, (Q j).d i (c x) (c y) = R.d i x.val y.val),
          ∃ f : X →* H, IsEmbedding f := by
  classical
  -- Transfer the entire dense coordinate subgroup via its elementary hull.
  -- A conjugating generator acts inside its ambient full guest, so the
  -- restricted product first uses the full gauges to read the implications.
  let B₀ := restrictedBalls Q hQl
  let e (j : J) : G j →* restrictedGroup G := restrictedGuest j
  have he (j : J) : Injective (e j) := by
    intro x y hxy
    have hh := congrArg (fun a : restrictedGroup G => a.val j) hxy
    simpa only [e,restrictedGuest_at] using hh
  obtain ⟨M,gM,B,hM,f,hf,hTest,hMod⟩ := exists_transferredBalls B₀ e he
    (fun j x => restricted_modelModulus_from_local Q hQl hLocal (e j x))
    (hν.trans_lt hνκ) hpow (hI.trans_lt hνκ) hG
  letI := gM
  let S := ⋃ j, Set.range (f j)
  have hS (j : J) (x : G j) : f j x ∈ S := Set.mem_iUnion.mpr ⟨j,x,rfl⟩
  have hFin (a : M) (ha : a ∈ S) (i : I) : ∃ q > 0, B.test i q a := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨q,hq⟩ := exists_rat_gt ((Q j).d i 1 x)
    have hp : 0 < q := Rat.cast_pos.mp ((gaugeNonneg (Q j) i 1 x).trans_lt hq)
    refine ⟨q,hp,(hTest j i q x).mpr ?_⟩
    change restrictedLength Q i (restrictedGuest j x) < (q : ℝ)
    rwa [restrictedLength_guest]
  have hInv (a : M) (ha : a ∈ S) : a⁻¹ ∈ S := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp ha
    rw [← map_inv]
    exact hS j x⁻¹
  have hMod' (a : M) (ha : a ∈ S) : ModelModulus B a := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp ha
    exact hMod j x
  let A := Subgroup.closure S
  let P := generatedGauges B S hFin
  letI := gaugeUniformSpace P
  let hs := gaugeJoint_of_gaugeUniform P
  let hl := generatedGauges_left B S hFin
  let h := toJoint hs
  let hL := gaugeLeftStable hl
  let hR := uniformContinuous_right_of_generators hs hl (liftedGenerators S)
    (liftedGenerators_generate hInv) (generatedModuli B S hFin hMod')
  letI := completedMonoid h hL hR
  let H := (Completion A)ˣ
  have hHost := generatedModel_host B hFin hInv hMod' hν hνκ.le hI hM
  refine ⟨H,inferInstance,inferInstance,hHost.1,(inferInstance : T0Space ((Completion A)ˣ)),hHost.2.1,hHost.2.2,?_⟩
  intro X _ _ _ _ R hRl hTop D hd j c hExact
  let fi : G j →* A := {
    toFun x := ⟨f j x,Subgroup.subset_closure (hS j x)⟩
    map_one' := Subtype.ext (map_one (f j))
    map_mul' x y := Subtype.ext (map_mul (f j) x y)
  }
  have hg (i : I) (x : D) (q : ℚ) (_hq : 0 < q) :
      B.test i q ((fi.comp c) x).val ↔ R.d i 1 x.val < (q : ℝ) := by
    change B.test i q (f j (c x)) ↔ _
    rw [hTest]
    change restrictedLength Q i (restrictedGuest j (c x)) < (q : ℝ) ↔ _
    rw [restrictedLength_guest]
    have hm := hExact i (1 : D) x
    rw [map_one,Subgroup.coe_one] at hm
    rw [hm]
  obtain ⟨u,hu,_⟩ := generatedModel_guest B hFin hInv hMod' D hd (fi.comp c) R hTop hRl hg
  exact ⟨u,hu⟩

end InvariantsUniversality.ModelHistory


namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Cardinal

universe u
variable {I A B : Type u} [Group A] [Group B]

theorem finiteConjugateModulus_pullback (Q : GaugeFamily B I) (f : A →* B) (a : A)
    (h : FiniteConjugateModulus Q (f a)) :
    FiniteConjugateModulus (gaugePullback Q f) a := by
  intro i q hq
  obtain ⟨l,hl,hr⟩ := h i q hq
  refine ⟨l,hl,?_⟩
  intro x hx
  have he := hr (f x) (fun p hp => by simpa only [gaugePullback,map_one] using hx p hp)
  simpa only [gaugePullback,map_one,map_mul,map_inv] using he

theorem leftGauges_pullback (Q : GaugeFamily B I) (f : A →* B)
    (h : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y) :
    ∀ i a x y, (gaugePullback Q f).d i (a*x) (a*y) = (gaugePullback Q f).d i x y := by
  intro i a x y
  simp only [gaugePullback,map_mul,h]

/-- A set roster: all gauge presentations on subsets of one cardinal,
not a collection of types from a larger universe. -/
structure GaugeTemplate (W I : Type u) where
  carrier : Set W
  group : Group carrier
  gauge : GaugeFamily carrier I
  left : letI := group
         ∀ i a x y, gauge.d i (a*x) (a*y) = gauge.d i x y
  conjugacy : letI := group
              ∀ a, FiniteConjugateModulus gauge a

theorem GaugeTemplate.exists_gaugedCode {W G I : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Q : GaugeFamily G I)
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (hTop : IsInducing (fun (a : G) i => gaugeCoordinate Q i a))
    (D : Subgroup G) (hD : #(D : Set G) ≤ #W) :
    ∃ (T : GaugeTemplate W I) (p : @MonoidHom D T.carrier (by infer_instance)
        T.group.toMulOneClass.toMulOne),
      ∀ i x y, T.gauge.d i (p x) (p y) = Q.d i x.val y.val := by
  classical
  let e₀ : D ↪ W := Classical.choice ((Cardinal.le_def _ _).mp hD)
  let e := Equiv.ofInjective e₀ e₀.injective
  letI : Group (Set.range e₀) := e.symm.group
  let d : (Set.range e₀) ≃* D := e.symm.mulEquiv
  let t : (Set.range e₀) →* G := D.subtype.comp d.toMonoidHom
  let P := gaugePullback Q t
  have hPl := leftGauges_pullback Q t hQl
  have hPm (a : Set.range e₀) : FiniteConjugateModulus P a :=
    finiteConjugateModulus_pullback Q t a (finiteModulus_of_gaugeTopology hTop (t a))
  refine ⟨⟨Set.range e₀,inferInstance,P,hPl,hPm⟩,d.symm.toMonoidHom,?_⟩
  intro i x y
  change Q.d i ((d (d.symm x)).val) ((d (d.symm y)).val) = Q.d i x.val y.val
  simp only [MulEquiv.apply_symm_apply]

end InvariantsUniversality.FamilyLeftCompletion

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
open LeftCompletion FamilyLeftCompletion

universe u v

/-- A word identity has a finite variable alphabet. The allowed set of
identities is arbitrary, with no cardinal or countability restriction. -/
abbrev GroupIdentity := Σ n : ℕ, GroupWord (Fin n) × GroupWord (Fin n)

def SatisfiesGroupIdentities (A : Type u) [Group A] (T : Set GroupIdentity) : Prop :=
  ∀ w ∈ T, ∀ a : Fin w.1 → A, w.2.1.eval a = w.2.2.eval a

theorem groupIdentities_of_injective_family {A : Type u} [Group A] {J : Type v}
    {G : J → Type u} [∀ j, Group (G j)] (f : ∀ j, A →* G j)
    (hf : Function.Injective (fun a j => f j a)) {T : Set GroupIdentity}
    (hG : ∀ j, SatisfiesGroupIdentities (G j) T) : SatisfiesGroupIdentities A T := by
  intro w hw a
  apply hf
  funext j
  change f j (w.2.1.eval a) = f j (w.2.2.eval a)
  rw [GroupWord.map_eval,GroupWord.map_eval]
  exact hG j w hw (f j ∘ a)

theorem groupIdentities_of_injective {A B : Type u} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) {T : Set GroupIdentity}
    (hB : SatisfiesGroupIdentities B T) : SatisfiesGroupIdentities A T := by
  intro w hw a
  apply hf
  rw [GroupWord.map_eval,GroupWord.map_eval]
  exact hB w hw (f ∘ a)

def GroupWord.asBallTerm {I : Type u} {X : Type v} :
    GroupWord X → (BallLanguage I).Term X
  | .letter i => Term.var i
  | .one => groupOneTerm
  | .inv x => groupInvTerm (GroupWord.asBallTerm x)
  | .mul x y => groupMulTerm (GroupWord.asBallTerm x) (GroupWord.asBallTerm y)

theorem realize_word_original {I A : Type u} {X : Type v} [Group A]
    (P : I → ℚ → A → Prop) (a : X → A) (w : GroupWord X) :
    @Term.realize (BallLanguage I) A (ballStructure P) X a (GroupWord.asBallTerm w) = w.eval a := by
  letI : (BallLanguage I).Structure A := ballStructure P
  change (GroupWord.asBallTerm (I := I) w).realize a = w.eval a
  induction w with
  | letter _ => rfl
  | one => simp only [GroupWord.asBallTerm,GroupWord.eval,realize_groupOneTerm,interpreted_one]
  | inv w hw => simp only [GroupWord.asBallTerm,GroupWord.eval,realize_groupInvTerm,interpreted_inv,hw]
  | mul w v hw hv =>
    simp only [GroupWord.asBallTerm,GroupWord.eval,realize_groupMulTerm,interpreted_mul,hw,hv]

theorem realize_word_model {I A M : Type u} {X : Type v} [Group A] [(BallLanguage I).Structure M]
    (P : I → ℚ → A → Prop)
    (h : @Theory.Model (BallLanguage I) M inferInstance
      (@Language.completeTheory (BallLanguage I) A (ballStructure P)))
    (a : X → M) (w : GroupWord X) :
    (GroupWord.asBallTerm (I := I) w).realize a =
      @GroupWord.eval X M (groupOfBallModel P h) a w := by
  letI : Group M := groupOfBallModel P h
  induction w with
  | letter _ => rfl
  | one => exact realize_groupOneTerm a
  | inv w hw =>
    change (groupInvTerm (GroupWord.asBallTerm (I := I) w)).realize a = readInv (I := I) (w.eval a)
    rw [realize_groupInvTerm,hw]
  | mul w v hw hv =>
    change (groupMulTerm (GroupWord.asBallTerm (I := I) w) (GroupWord.asBallTerm v)).realize a =
      readMul (I := I) (w.eval a) (v.eval a)
    rw [realize_groupMulTerm,hw,hv]

theorem groupIdentities_elementary_ball {I A M : Type u} [Group A] [(BallLanguage I).Structure M]
    (P : I → ℚ → A → Prop)
    (h : @Theory.Model (BallLanguage I) M inferInstance
      (@Language.completeTheory (BallLanguage I) A (ballStructure P)))
    {T : Set GroupIdentity} (hA : SatisfiesGroupIdentities A T) :
    @SatisfiesGroupIdentities M (groupOfBallModel P h) T := by
  letI : (BallLanguage I).Structure A := ballStructure P
  letI : M ⊨ (BallLanguage I).completeTheory A := h
  intro w hw m
  have hReal := realize_all_transfer (A := A) (M := M)
      ((GroupWord.asBallTerm (I := I) w.2.1).equal (GroupWord.asBallTerm w.2.2))
      (fun a => by simpa only [Formula.realize_equal,realize_word_original] using hA w hw a) m
  simpa only [Formula.realize_equal,realize_word_model P h] using hReal

end InvariantsUniversality.ModelHistory


namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal
open scoped FirstOrder Cardinal
open FamilyLeftCompletion

universe u

theorem exists_transferredBalls_identities
    {I A J : Type u} [Group A] (P : RationalBallSystem A I)
    (T : Set GroupIdentity) (hA : SatisfiesGroupIdentities A T)
    {G : J → Type u} [∀ j, Group (G j)] (e : ∀ j, G j →* A) (he : ∀ j, Injective (e j))
    (hm : ∀ j x, ModelModulus P (e j x)) {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) (hI : #I < κ) (hG : ∀ j, #(G j) ≤ κ) :
    ∃ (M : Type u) (gM : Group M) (B : @RationalBallSystem M I gM),
      #M ≤ κ ∧ @SatisfiesGroupIdentities M gM T ∧
        ∃ f : ∀ j, @MonoidHom (G j) M (by infer_instance) gM.toMulOneClass.toMulOne,
          (∀ j, Injective (f j)) ∧
          (∀ j i q x, B.test i q (f j x) ↔ P.test i q (e j x)) ∧
          (∀ j x, @ModelModulus M I gM B (f j x)) := by
  classical
  let L := BallLanguage I
  letI : L.Structure A := ballStructure P.test
  have hL : L.card < κ := ballLanguage_card_lt hκ hI
  obtain ⟨N,hN,hUniversal⟩ := exists_elementarilyUniversal_model (L := L) A hκ hL hpow
  letI : Group N := groupOfBallModel P.test (inferInstance : N ⊨ L.completeTheory A)
  let B := ballSystemOfModel P (inferInstance : N ⊨ L.completeTheory A)
  refine ⟨N,inferInstance,B,hN,groupIdentities_elementary_ball P.test
    (inferInstance : N ⊨ L.completeTheory A) hA,?_⟩
  have hj (j : J) :
      ∃ f : G j →* N, Injective f ∧
        (∀ i q x, B.test i q (f x) ↔ P.test i q (e j x)) ∧
        ∀ x, ModelModulus B (f x) := by
    let T : Set A := Set.range (e j)
    obtain ⟨S,hS,hcard⟩ := small_model_containing (L := L) hκ.le hL.le T
      (Cardinal.mk_range_le.trans (hG j))
    let l (x : G j) : S := ⟨e j x, hS ⟨x,rfl⟩⟩
    letI : Nonempty S := ⟨l 1⟩
    letI : S ⊨ L.completeTheory A :=
      (S.subtype.theory_model_iff (L.completeTheory A)).mpr inferInstance
    let M := Theory.ModelType.of (L.completeTheory A) S
    obtain ⟨n'⟩ := hUniversal M hcard
    let n : S ↪ₑ[L] N := n'
    have hOne : n (l 1) = (1 : N) := by
      have hl : l 1 = Structure.funMap (L := L) GroupSymbol.one Fin.elim0 := by
        apply Subtype.ext
        change e j 1 = (1 : A)
        exact map_one (e j)
      change n (l 1) = readOne (I := I)
      refine (congrArg n hl).trans ((n.map_fun (GroupSymbol.one : L.Functions 0) Fin.elim0).trans ?_)
      unfold readOne
      congr 1
      funext i
      exact Fin.elim0 i
    have hMul (x y : G j) : n (l (x*y)) = n (l x) * n (l y) := by
      have hl : l (x*y) = Structure.funMap (L := L) GroupSymbol.mul ![l x,l y] := by
        apply Subtype.ext
        change e j (x*y) = (e j x)*(e j y)
        exact map_mul (e j) x y
      change n (l (x*y)) = readMul (I := I) (n (l x)) (n (l y))
      refine (congrArg n hl).trans ((n.map_fun (GroupSymbol.mul : L.Functions 2) ![l x,l y]).trans ?_)
      unfold readMul
      congr 1
      funext i
      fin_cases i <;> rfl
    let f : G j →* N := ⟨⟨fun x => n (l x),hOne⟩,hMul⟩
    refine ⟨f,?_ ,?_ ,?_⟩
    · intro x y heq
      apply he j
      exact congrArg Subtype.val (n.injective (show n (l x) = n (l y) from heq))
    · intro i q x
      change readBall i q (n (l x)) ↔ readBall i q (S.subtype (l x))
      have hf := n.map_formula (ballFormula i q (Term.var () : L.Term Unit)) (fun _ => l x)
      have hs := S.subtype.map_formula (ballFormula i q (Term.var () : L.Term Unit)) (fun _ => l x)
      exact (by simpa only [realize_ballFormula,Term.realize_var,Function.comp_apply] using hf.trans hs.symm)
    · intro x
      exact transported_modulus P rfl inferInstance S.subtype n (l x) (hm j x)
  let f (j : J) := Classical.choose (hj j)
  exact ⟨f,fun j => (Classical.choose_spec (hj j)).1,
    fun j => (Classical.choose_spec (hj j)).2.1,fun j => (Classical.choose_spec (hj j)).2.2⟩

end InvariantsUniversality.ModelHistory


namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Uniformity Cardinal

universe u v

abbrev OneGaugeIndex := PUnit.{u+1}

def oneMetricGauge (G : Type u) [MetricSpace G] : GaugeFamily G OneGaugeIndex.{v} where
  d _ := dist
  self _ := dist_self
  comm _ := dist_comm
  triangle _ := dist_triangle

theorem oneMetricGauge_inducing (G : Type u) [MetricSpace G] :
    IsInducing (fun (x : G) (i : OneGaugeIndex.{v}) => gaugeCoordinate (oneMetricGauge G) i x) := by
  let Q : GaugeFamily G OneGaugeIndex.{v} := oneMetricGauge G
  let o (x : G) := fun i => gaugeCoordinate Q i x
  let i : OneGaugeIndex.{v} := PUnit.unit
  have hIso : Isometry (fun x => o x i) :=
    Isometry.of_dist_eq (gaugeCoordinate_dist Q i)
  let h := Homeomorph.piUnique (fun i => GaugeCompletion Q i)
  have ho : IsInducing (h ∘ o) := hIso.isEmbedding.isInducing
  exact h.isInducing.of_comp_iff.mp ho

/-- Pull back the genuine scalar observer of a one-gauge completion.
The distance generates the already constructed units topology and is left
invariant; this does not replace or truncate the observer distance. -/
theorem unitMetric_of_singleObserver {A : Type u} [Group A]
    (P : GaugeFamily A OneGaugeIndex.{v})
    (hl : ∀ i a x y, P.d i (a*x) (a*y) = P.d i x y)
    (S : Set A) (hS : Submonoid.closure S = ⊤)
    (hm : ∀ a ∈ S, FiniteConjugateModulus P a) :
    letI := gaugeUniformSpace P
    let h := toJoint (gaugeJoint_of_gaugeUniform P)
    let hL := gaugeLeftStable hl
    let hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P) hl S hS hm
    letI := completedMonoid h hL hR
    ∃ M : MetricSpace (Completion A)ˣ,
      M.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace (Completion A)ˣ) ∧
      (∀ x y, @dist _ M.toPseudoMetricSpace.toDist x y =
        dist (observation (gaugeCoordinate P) (x : Completion A) PUnit.unit)
          (observation (gaugeCoordinate P) (y : Completion A) PUnit.unit)) ∧
      ∀ a x y, @dist _ M.toPseudoMetricSpace.toDist (a*x) (a*y) = @dist _ M.toPseudoMetricSpace.toDist x y := by
  letI := gaugeUniformSpace P
  let h := toJoint (gaugeJoint_of_gaugeUniform P)
  let hL := gaugeLeftStable hl
  let hR := uniformContinuous_right_of_generators (gaugeJoint_of_gaugeUniform P) hl S hS hm
  letI := completedMonoid h hL hR
  let H := (Completion A)ˣ
  let o (x : H) := observation (gaugeCoordinate P) (x : Completion A) PUnit.unit
  let eq := Homeomorph.piUnique (fun i => GaugeCompletion P i)
  have ho : IsInducing o := eq.isInducing.comp
    ((observation_inducing h).isInducing.comp (units_induced h hL hR))
  let m := MetricSpace.induced o ho.injective inferInstance
  refine ⟨m,ho.eq_induced.symm,fun _ _ => rfl,?_⟩
  intro a x y
  exact completedMonoid_gauge h hL hR PUnit.unit (a : Completion A) (x : Completion A) (y : Completion A)

end InvariantsUniversality.FamilyLeftCompletion
#print axioms InvariantsUniversality.FamilyLeftCompletion.unitMetric_of_singleObserver

namespace InvariantsUniversality.ModelHistory
open FirstOrder FirstOrder.Language Set Function Cardinal Topology UniformSpace
open scoped FirstOrder Cardinal Topology Uniformity
open FamilyLeftCompletion

universe u

/-- The common bounded-weight, bounded-character host for an arbitrary
set family already equipped with its left-invariant generating gauges.
Only the selected dense subgroups, not the guests, need small cardinality. -/
theorem metricHost_of_templates
    {J : Type u} {G : J → Type u} [∀ j, Group (G j)]
    (Q : ∀ j, GaugeFamily (G j) OneGaugeIndex.{u})
    (hQl : ∀ j i a x y, (Q j).d i (a*x) (a*y) = (Q j).d i x y)
    (hLocal : ∀ j (a : G j), FiniteConjugateModulus (Q j) a)
    (T : Set GroupIdentity) (hLaws : ∀ j, SatisfiesGroupIdentities (G j) T)
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) (hG : ∀ j, #(G j) ≤ κ) :
    ∃ (H : Type u) (gH : Group H) (mH : MetricSpace H),
      letI := gH
      letI := mH
      IsTopologicalGroup H ∧ (∀ a x y : H, dist (a*x) (a*y) = dist x y) ∧
      WeightBound H κ ∧ SatisfiesGroupIdentities H T ∧
        ∀ (X : Type u) [Group X] [UniformSpace X] [IsLeftUniformGroup X] [T0Space X]
          (R : GaugeFamily X OneGaugeIndex.{u}) (_hRl : ∀ i a x y, R.d i (a*x) (a*y) = R.d i x y)
          (_hTop : IsInducing (fun (a : X) i => gaugeCoordinate R i a))
          (D : Subgroup X) (_hd : Dense (D : Set X)) (j : J) (c : D →* G j)
          (_hExact : ∀ i x y, (Q j).d i (c x) (c y) = R.d i x.val y.val),
          ∃ f : X →* H, ∀ x y, dist (f x) (f y) = R.d PUnit.unit x y := by
  classical
  let I := OneGaugeIndex.{u}
  have hI : #I ≤ ℵ₀ := Cardinal.mk_le_aleph0
  -- Transfer the entire dense coordinate subgroup via its elementary hull.
  -- A conjugating generator acts inside its ambient full guest, so the
  -- restricted product first uses the full gauges to read the implications.
  let B₀ := restrictedBalls Q hQl
  let e (j : J) : G j →* restrictedGroup G := restrictedGuest j
  have he (j : J) : Injective (e j) := by
    intro x y hxy
    have hh := congrArg (fun a : restrictedGroup G => a.val j) hxy
    simpa only [e,restrictedGuest_at] using hh
  let proj (j : J) : restrictedGroup G →* G j :=
    (Pi.evalMonoidHom G j).comp (restrictedGroup G).subtype
  have hProj : Injective (fun (a : restrictedGroup G) j => proj j a) := by
    intro a b hab
    exact Subtype.ext hab
  have hLaw₀ : SatisfiesGroupIdentities (restrictedGroup G) T :=
    groupIdentities_of_injective_family proj hProj hLaws
  obtain ⟨M,gM,B,hM,hLaw,f,hf,hTest,hMod⟩ := exists_transferredBalls_identities B₀ T hLaw₀ e he
    (fun j x => restricted_modelModulus_from_local Q hQl hLocal (e j x))
    hκ hpow (hI.trans_lt hκ) hG
  letI := gM
  let S := ⋃ j, Set.range (f j)
  have hS (j : J) (x : G j) : f j x ∈ S := Set.mem_iUnion.mpr ⟨j,x,rfl⟩
  have hFin (a : M) (ha : a ∈ S) (i : I) : ∃ q > 0, B.test i q a := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp ha
    obtain ⟨q,hq⟩ := exists_rat_gt ((Q j).d i 1 x)
    have hp : 0 < q := Rat.cast_pos.mp ((gaugeNonneg (Q j) i 1 x).trans_lt hq)
    refine ⟨q,hp,(hTest j i q x).mpr ?_⟩
    change restrictedLength Q i (restrictedGuest j x) < (q : ℝ)
    rwa [restrictedLength_guest]
  have hInv (a : M) (ha : a ∈ S) : a⁻¹ ∈ S := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp ha
    rw [← map_inv]
    exact hS j x⁻¹
  have hMod' (a : M) (ha : a ∈ S) : ModelModulus B a := by
    obtain ⟨j,x,rfl⟩ := Set.mem_iUnion.mp ha
    exact hMod j x
  let A := Subgroup.closure S
  let P := generatedGauges B S hFin
  letI := gaugeUniformSpace P
  let hs := gaugeJoint_of_gaugeUniform P
  let hl := generatedGauges_left B S hFin
  let h := toJoint hs
  let hL := gaugeLeftStable hl
  let hR := uniformContinuous_right_of_generators hs hl (liftedGenerators S)
    (liftedGenerators_generate hInv) (generatedModuli B S hFin hMod')
  letI := FamilyLeftCompletion.completedMonoid h hL hR
  let H := (Completion A)ˣ
  have hHost := generatedModel_host B hFin hInv hMod' (ν := ℵ₀) le_rfl hκ.le hI hM
  have hLawA : SatisfiesGroupIdentities A T := groupIdentities_of_injective A.subtype Subtype.val_injective hLaw
  have hLawH : SatisfiesGroupIdentities H T := fun w hw =>
    FamilyLeftCompletion.units_preserve_identities h hL hR (hLawA w hw)
  obtain ⟨m, hTopo, hDist, hLeft⟩ := unitMetric_of_singleObserver P hl (liftedGenerators S)
    (liftedGenerators_generate hInv) (generatedModuli B S hFin hMod')
  let m' : MetricSpace H := m.replaceTopology hTopo.symm
  refine ⟨H,inferInstance,m',hHost.1,hLeft,hHost.2.2,hLawH,?_⟩
  intro X _ _ _ _ R hRl hTop D hd j c hExact
  let fi : G j →* A := {
    toFun x := ⟨f j x,Subgroup.subset_closure (hS j x)⟩
    map_one' := Subtype.ext (map_one (f j))
    map_mul' x y := Subtype.ext (map_mul (f j) x y)
  }
  have hg (i : I) (x : D) (q : ℚ) (_hq : 0 < q) :
      B.test i q ((fi.comp c) x).val ↔ R.d i 1 x.val < (q : ℝ) := by
    change B.test i q (f j (c x)) ↔ _
    rw [hTest]
    change restrictedLength Q i (restrictedGuest j (c x)) < (q : ℝ) ↔ _
    rw [restrictedLength_guest]
    have hm := hExact i (1 : D) x
    rw [map_one,Subgroup.coe_one] at hm
    rw [hm]
  obtain ⟨u,_hu,heq,_⟩ := generatedModel_guest B hFin hInv hMod' D hd (fi.comp c) R hTop hRl hg
  exact ⟨u,fun x y => (hDist (u x) (u y)).trans (heq PUnit.unit x y)⟩

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.metricHost_of_templates

namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Metric List
open scoped Pointwise NNReal Uniformity Topology

universe u
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

structure SmallBallChain (A : Type u) [Group A] [TopologicalSpace A] where
  V : ℕ → Set A
  near : ∀ n, V n ∈ 𝓝 (1 : A)
  symm : ∀ n, (V n)⁻¹ = V n
  triple : ∀ n, V (n+1) * (V (n+1) * V (n+1)) ⊆ V n

variable (C : SmallBallChain A)

theorem smallBallChain_step (U : Set A) (hU : U ∈ 𝓝 (1 : A)) :
    ∃ V ∈ 𝓝 (1 : A), V⁻¹ = V ∧ V * (V * V) ⊆ U := by
  obtain ⟨W,hW,_,_,hWW⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  obtain ⟨V,hV,_,hinv,hVV⟩ := exists_closed_nhds_one_inv_eq_mul_subset hW
  have hVW : V ⊆ W := fun v hv => hVV (Set.mem_mul.mpr
    ⟨v,hv,1,mem_of_mem_nhds hV,mul_one _⟩)
  exact ⟨V,hV,hinv,(Set.mul_subset_mul hVW hVV).trans hWW⟩

noncomputable def smallBallChainOf (U : Set A) (hU : U ∈ 𝓝 (1 : A)) : SmallBallChain A := by
  let F := {V : Set A // V ∈ 𝓝 (1 : A) ∧ V⁻¹ = V}
  have hc (V : Set A) (h : V ∈ 𝓝 (1 : A)) := smallBallChain_step V h
  let next (W : F) : F :=
    ⟨Classical.choose (hc W.val W.property.1),
      (Classical.choose_spec (hc W.val W.property.1)).1,
      (Classical.choose_spec (hc W.val W.property.1)).2.1⟩
  let start : F := ⟨Classical.choose (hc U hU),(Classical.choose_spec (hc U hU)).1,
    (Classical.choose_spec (hc U hU)).2.1⟩
  let V : ℕ → F := Nat.rec start (fun _ w => next w)
  exact ⟨fun n => (V n).val,fun n => (V n).property.1,fun n => (V n).property.2,
    fun n => (Classical.choose_spec (hc (V n).val (V n).property.1)).2.2⟩

theorem smallBallChainOf_zero_subset (U : Set A) (hU : U ∈ 𝓝 (1 : A)) :
    (smallBallChainOf U hU).V 0 ⊆ U := by
  intro a ha
  let V := Classical.choose (smallBallChain_step U hU)
  have h := Classical.choose_spec (smallBallChain_step U hU)
  have hone : (1 : A) ∈ V := mem_of_mem_nhds h.1
  exact h.2.2 (Set.mem_mul.mpr ⟨a,ha,1,Set.mem_mul.mpr ⟨1,hone,1,hone,one_mul _⟩,mul_one _⟩)

theorem smallBallChain_antitone : Antitone C.V := by
  apply antitone_nat_of_succ_le
  intro n a ha
  have hone : (1 : A) ∈ C.V (n+1) := mem_of_mem_nhds (C.near _)
  exact C.triple n (Set.mem_mul.mpr
    ⟨a,ha,1,Set.mem_mul.mpr ⟨1,hone,1,hone,one_mul _⟩,mul_one _⟩)

noncomputable def dyadicPredDist (p : ℕ → Prop) : ℝ≥0 := by
  classical
  exact if h : ∃ n, p n then (1 / 2) ^ Nat.find h else 0

noncomputable def dyadicPreDist (x y : A) : ℝ≥0 :=
  dyadicPredDist (fun n => x⁻¹*y ∉ C.V n)

theorem dyadicPreDist_zero (x : A) : dyadicPreDist C x x = 0 := by
  have h : ¬ ∃ n, x⁻¹*x ∉ C.V n := by
    simp only [inv_mul_cancel,not_exists,not_not]
    exact fun n => mem_of_mem_nhds (C.near n)
  exact dite_eq_right h

theorem dyadicPreDist_symm (x y : A) : dyadicPreDist C x y = dyadicPreDist C y x := by
  have hs (n : ℕ) : x⁻¹*y ∈ C.V n ↔ y⁻¹*x ∈ C.V n := by
    calc
      x⁻¹*y ∈ C.V n ↔ x⁻¹*y ∈ (C.V n)⁻¹ := by rw [C.symm]
      _ ↔ y⁻¹*x ∈ C.V n := by simp [Set.mem_inv,mul_inv_rev]
  have he : (fun n => x⁻¹*y ∉ C.V n) = (fun n => y⁻¹*x ∉ C.V n) :=
    funext (fun n => propext (not_congr (hs n)))
  exact congrArg dyadicPredDist he

theorem dyadicPreDist_left (a x y : A) :
    dyadicPreDist C (a*x) (a*y) = dyadicPreDist C x y := by
  unfold dyadicPreDist
  congr 1
  funext n
  simp [mul_inv_rev,mul_assoc]

theorem dyadicPreDist_code (x y : A) (n : ℕ) :
    (1 / 2 : ℝ≥0)^n ≤ dyadicPreDist C x y ↔ x⁻¹*y ∉ C.V n := by
  classical
  have hr : (1 / 2 : ℝ≥0) ∈ Ioo (0 : ℝ≥0) 1 :=
    ⟨half_pos one_pos, NNReal.half_lt_self one_ne_zero⟩
  dsimp only [dyadicPreDist,dyadicPredDist]
  split_ifs with h
  · rw [(pow_right_strictAnti₀ hr.1 hr.2).le_iff_ge]
    rw [@Nat.find_le_iff _ (fun _ => Classical.propDecidable _) h n]
    exact ⟨fun ⟨m,hmn,hm⟩ hn => hm (smallBallChain_antitone C hmn hn),
      fun hz => ⟨n,le_rfl,hz⟩⟩
  · push Not at h
    simp only [h,not_true,(pow_pos hr.1 _).not_ge]

theorem dyadicPreDist_le_one (x y : A) : dyadicPreDist C x y ≤ 1 := by
  classical
  unfold dyadicPreDist dyadicPredDist
  split_ifs with h
  · exact pow_le_one₀ (by positivity) (NNReal.half_le_self 1)
  · exact zero_le_one

theorem dyadicPreDist_chain (x₁ x₂ x₃ x₄ : A) :
    dyadicPreDist C x₁ x₄ ≤
      2 * max (dyadicPreDist C x₁ x₂) (max (dyadicPreDist C x₂ x₃) (dyadicPreDist C x₃ x₄)) := by
  classical
  by_cases H : ∃ n, x₁⁻¹*x₄ ∉ C.V n
  · rw [show dyadicPreDist C x₁ x₄ =
        (1/2 : ℝ≥0) ^ @Nat.find _ (fun _ => Classical.propDecidable _) H from dite_eq_left H]
    rw [← div_le_iff₀' zero_lt_two, ← mul_one_div (_ ^ _), ← pow_succ]
    simp only [le_max_iff,dyadicPreDist_code,← not_and_or]
    rintro ⟨h₁₂,h₂₃,h₃₄⟩
    refine @Nat.find_spec _ (fun _ => Classical.propDecidable _) H (C.triple _ ?_)
    refine ⟨x₁⁻¹*x₂,h₁₂,(x₂⁻¹*x₃)*(x₃⁻¹*x₄),⟨_,h₂₃,_,h₃₄,rfl⟩,?_⟩
    simp [mul_assoc]
  · rw [show dyadicPreDist C x₁ x₄ = 0 from dite_eq_right H]
    exact zero_le

@[instance_reducible] noncomputable def dyadicGroupPseudometric : PseudoMetricSpace A :=
  PseudoMetricSpace.ofPreNNDist (dyadicPreDist C) (dyadicPreDist_zero C) (dyadicPreDist_symm C)

theorem dyadicGroupDist_left (a x y : A) :
    @dist A (dyadicGroupPseudometric C).toDist (a*x) (a*y) =
      @dist A (dyadicGroupPseudometric C).toDist x y := by
  change (↑(⨅ l : List A, (zipWith (dyadicPreDist C) (a*x::l) (l ++ [a*y])).sum : ℝ≥0) : ℝ) =
    ↑(⨅ l : List A, (zipWith (dyadicPreDist C) (x::l) (l ++ [y])).sum : ℝ≥0)
  apply NNReal.coe_inj.mpr
  have hm : Surjective (List.map (a * ·) : List A → List A) := fun l =>
    ⟨l.map (a⁻¹ * ·), by simp [List.map_map,Function.comp_def,mul_assoc]⟩
  symm
  refine hm.iInf_congr _ ?_
  intro l
  have same (s t : List A) : zipWith (dyadicPreDist C) (s.map (a * ·)) (t.map (a * ·)) =
      zipWith (dyadicPreDist C) s t := by
    induction s generalizing t with
    | nil => simp
    | cons s ss ih => cases t <;> simp [dyadicPreDist_left,ih]
  exact congrArg List.sum (by simpa using same (x::l) (l++[y]))

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Metric List
open scoped Pointwise NNReal Uniformity Topology

universe u v
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable (C : SmallBallChain A)

theorem dyadicGroupDist_le (x y : A) :
    @dist A (dyadicGroupPseudometric C).toDist x y ≤ (dyadicPreDist C x y : ℝ) :=
  PseudoMetricSpace.dist_ofPreNNDist_le _ _ _ _ _

theorem dyadicPreDist_le_two (x y : A) :
    (dyadicPreDist C x y : ℝ) ≤ 2 * @dist A (dyadicGroupPseudometric C).toDist x y :=
  PseudoMetricSpace.le_two_mul_dist_ofPreNNDist _ _ _ (dyadicPreDist_chain C) _ _

theorem dyadicGroupDist_controls (x y : A)
    (h : @dist A (dyadicGroupPseudometric C).toDist x y < 1/2) : x⁻¹*y ∈ C.V 0 := by
  by_contra he
  have hg : (1 : ℝ≥0) ≤ dyadicPreDist C x y := by
    simpa using (dyadicPreDist_code C x y 0).mpr he
  have hq := dyadicPreDist_le_two C x y
  have hs : (1 : ℝ) ≤ (dyadicPreDist C x y : ℝ) := by exact_mod_cast hg
  linarith

theorem dyadicGroupDist_small {x y : A} {n : ℕ} (h : x⁻¹*y ∈ C.V n) :
    @dist A (dyadicGroupPseudometric C).toDist x y < (1/2 : ℝ)^n := by
  apply (dyadicGroupDist_le C x y).trans_lt
  have he : dyadicPreDist C x y < (1/2 : ℝ≥0)^n :=
    lt_of_not_ge (fun hh => (dyadicPreDist_code C x y n).mp hh h)
  exact_mod_cast he

variable {I : Type v}

noncomputable def dyadicGauges (C : I → SmallBallChain A) : GaugeFamily A I := {
  d i := @dist A (dyadicGroupPseudometric (C i)).toDist
  self i x := @dist_self A (dyadicGroupPseudometric (C i)) x
  comm i x y := @dist_comm A (dyadicGroupPseudometric (C i)) x y
  triangle i x y z := @dist_triangle A (dyadicGroupPseudometric (C i)) x y z
}

theorem dyadicGauges_left (C : I → SmallBallChain A) :
    ∀ i a x y, (dyadicGauges C).d i (a*x) (a*y) = (dyadicGauges C).d i x y :=
  fun i => dyadicGroupDist_left (C i)

theorem dyadicGauges_bounded (C : I → SmallBallChain A) :
    ∀ i x y, (dyadicGauges C).d i x y ≤ 1 := by
  intro i x y
  refine (dyadicGroupDist_le (C i) x y).trans ?_
  exact_mod_cast dyadicPreDist_le_one (C i) x y

theorem continuous_dyadicGauges (C : I → SmallBallChain A) :
    Continuous (fun (a : A) i => gaugeCoordinate (dyadicGauges C) i a) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
  have ht : Continuous (fun y : A => x⁻¹*y) := continuous_id.const_mul _
  have hw : (fun y : A => x⁻¹*y) ⁻¹' (C i).V n ∈ 𝓝 x := by
    apply ht.continuousAt.preimage_mem_nhds
    simpa only [inv_mul_cancel] using (C i).near n
  filter_upwards [hw] with y hy
  rw [gaugeCoordinate_dist,(dyadicGauges C).comm i y x]
  exact (dyadicGroupDist_small (C i) hy).trans hn

theorem exists_generating_leftGauges (V : I → Set A) (hV : ∀ i, V i ∈ 𝓝 (1 : A))
    (hb : ∀ S ∈ 𝓝 (1 : A), ∃ i, V i ⊆ S) :
    ∃ Q : GaugeFamily A I,
      (∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y) ∧
      (∀ i x y, Q.d i x y ≤ 1) ∧
      IsInducing (fun (a : A) i => gaugeCoordinate Q i a) := by
  let C i := smallBallChainOf (V i) (hV i)
  let Q := dyadicGauges C
  let F (x : A) := fun i => gaugeCoordinate Q i x
  have hF : Continuous F := continuous_dyadicGauges C
  refine ⟨Q,dyadicGauges_left C,dyadicGauges_bounded C,isInducing_iff_nhds.mpr ?_⟩
  intro x
  refine le_antisymm (hF.continuousAt.tendsto.le_comap) ?_
  intro U hU
  have h1 : (fun y : A => x*y) ⁻¹' U ∈ 𝓝 (1 : A) := by
    have hc : Continuous (fun y : A => x*y) := continuous_id.const_mul _
    apply hc.continuousAt.preimage_mem_nhds
    simpa only [mul_one] using hU
  obtain ⟨i,hi⟩ := hb _ h1
  let W : Set (∀ j, _) := (fun z => z i) ⁻¹' ball (F x i) (1/2)
  have hW : W ∈ 𝓝 (F x) := ((continuous_apply i).continuousAt).preimage_mem_nhds
    (Metric.ball_mem_nhds _ (by norm_num))
  refine mem_of_superset (preimage_mem_comap hW) ?_
  intro y hy
  have hh : Q.d i x y < 1/2 := by
    have h := Metric.mem_ball.mp hy
    rwa [gaugeCoordinate_dist,Q.comm i y x] at h
  have hv : x⁻¹*y ∈ V i :=
    smallBallChainOf_zero_subset _ _ (dyadicGroupDist_controls (C i) x y hh)
  have hh := hi hv
  simpa [mul_assoc] using hh

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Metric List Cardinal
open scoped Pointwise NNReal Uniformity Topology Cardinal

universe u
variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem characterBound_leftGauges {ν : Cardinal.{u}} (hν : CharacterBound A ν) :
    ∃ Q : GaugeFamily A ν.ord.ToType,
      (∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y) ∧
      (∀ i x y, Q.d i x y ≤ 1) ∧
      IsInducing (fun (a : A) i => gaugeCoordinate Q i a) := by
  classical
  obtain ⟨S,hS,hB⟩ := hν 1
  let I := ν.ord.ToType
  have hE : Nonempty (S ↪ I) := (Cardinal.le_def _ _).mp (by
    rw [show #I = ν by simp [I,Cardinal.mk_toType]]
    exact hS)
  let E := Classical.choice hE
  let V (i : I) : Set A := if h : i ∈ Set.range E then (Classical.choose h).val else Set.univ
  refine exists_generating_leftGauges V ?_ ?_
  · intro i
    unfold V
    split_ifs with h
    · exact hB.mem_iff.mpr ⟨Classical.choose h,trivial,subset_rfl⟩
    · exact univ_mem
  · intro U hU
    obtain ⟨s,_,hs⟩ := hB.mem_iff.mp hU
    refine ⟨E s,?_⟩
    let h : E s ∈ Set.range E := ⟨s,rfl⟩
    have he : Classical.choose h = s := E.injective (Classical.choose_spec h)
    simpa only [V,dite_eq_left h,he] using hs

theorem subgroupClosure_card_le (S : Set A) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hS : #S ≤ κ) :
    #(Subgroup.closure S) ≤ κ := by
  classical
  let T : Set A := S ∪ S⁻¹
  let U := Subgroup.closure S
  have he : (U : Set A) = (Submonoid.closure T : Set A) := by
    exact congrArg (fun V : Submonoid A => (V : Set A)) (Subgroup.closure_toSubmonoid S)
  have hs : #T ≤ κ := by
    let p : S ⊕ S → T := Sum.elim
      (fun x => ⟨x.val, Or.inl x.property⟩)
      (fun x => ⟨x.val⁻¹, Or.inr (by simpa only [Set.mem_inv,inv_inv] using x.property)⟩)
    have hp : Surjective p := by
      rintro ⟨a,ha | ha⟩
      · exact ⟨.inl ⟨a,ha⟩,rfl⟩
      · exact ⟨.inr ⟨a⁻¹,ha⟩,Subtype.ext (inv_inv _)⟩
    exact (Cardinal.mk_le_of_surjective hp).trans (by
      rw [Cardinal.mk_sum,Cardinal.lift_id]
      exact (add_le_add hS hS).trans_eq (Cardinal.add_eq_left hκ le_rfl))
  let W : List T → U := fun l =>
    ⟨(l.map Subtype.val).prod, by
      rw [← SetLike.mem_coe,he,Submonoid.closure_eq_image_prod]
      refine ⟨l.map Subtype.val,?_ ,rfl⟩
      intro t ht
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
      exact x.property⟩
  have hW : Surjective W := by
    rintro ⟨a,ha⟩
    rw [← SetLike.mem_coe,he,Submonoid.closure_eq_image_prod] at ha
    obtain ⟨l,hl,rfl⟩ := ha
    refine ⟨l.attach.map (fun x => ⟨x.val,hl _ x.property⟩),Subtype.ext ?_⟩
    change (((l.attach.map _) : List T).map Subtype.val).prod = l.prod
    simp [List.map_map,Function.comp_def]
  exact (Cardinal.mk_le_of_surjective hW).trans ((Cardinal.mk_list_le_max _).trans (max_le hκ hs))

theorem weightBound_small_denseSubgroup {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hW : WeightBound A κ) :
    ∃ D : Subgroup A, Dense (D : Set A) ∧ #D ≤ κ := by
  classical
  obtain ⟨B,hB,hbasis⟩ := hW
  let pick (V : B) : A := if h : V.val.Nonempty then Classical.choose h else 1
  let S := Set.range pick
  let D := Subgroup.closure S
  refine ⟨D,?_ ,subgroupClosure_card_le S hκ (Cardinal.mk_range_le.trans hB)⟩
  apply Dense.mono Subgroup.subset_closure
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x,hx⟩ := hUne
  obtain ⟨V,hV,hxV,hsub⟩ := hbasis.exists_subset_of_mem_open hx hU
  let V' : B := ⟨V,hV⟩
  have hn : V'.val.Nonempty := ⟨x,hxV⟩
  have hp : pick V' ∈ V := by
    rw [show pick V' = Classical.choose hn from dite_eq_left hn]
    exact Classical.choose_spec hn
  exact ⟨pick V',hsub hp,⟨V',rfl⟩⟩

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Cardinal
universe u
theorem GaugeTemplate.exists_gaugedCode_surj {W G I : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (Q : GaugeFamily G I)
    (hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y)
    (hTop : IsInducing (fun (a : G) i => gaugeCoordinate Q i a))
    (D : Subgroup G) (hD : #(D : Set G) ≤ #W) :
    ∃ (T : GaugeTemplate W I) (p : @MonoidHom D T.carrier (by infer_instance)
        T.group.toMulOneClass.toMulOne),
      Surjective p ∧ ∀ i x y, T.gauge.d i (p x) (p y) = Q.d i x.val y.val := by
  classical
  let e₀ : D ↪ W := Classical.choice ((Cardinal.le_def _ _).mp hD)
  let e := Equiv.ofInjective e₀ e₀.injective
  letI : Group (Set.range e₀) := e.symm.group
  let d : (Set.range e₀) ≃* D := e.symm.mulEquiv
  let t : (Set.range e₀) →* G := D.subtype.comp d.toMonoidHom
  let P := gaugePullback Q t
  have hPl := leftGauges_pullback Q t hQl
  have hPm (a : Set.range e₀) : FiniteConjugateModulus P a :=
    finiteConjugateModulus_pullback Q t a (finiteModulus_of_gaugeTopology hTop (t a))
  refine ⟨⟨Set.range e₀,inferInstance,P,hPl,hPm⟩,d.symm.toMonoidHom,d.symm.surjective,?_⟩
  intro i x y
  change Q.d i ((d (d.symm x)).val) ((d (d.symm y)).val) = Q.d i x.val y.val
  simp only [MulEquiv.apply_symm_apply]

end InvariantsUniversality.FamilyLeftCompletion

namespace InvariantsUniversality.ModelHistory
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Cardinal
open FamilyLeftCompletion LeftCompletion

universe u

theorem groupIdentities_of_surjective {A B : Type u} [Group A] [Group B] (f : A →* B)
    (hf : Surjective f) {T : Set GroupIdentity}
    (hA : SatisfiesGroupIdentities A T) : SatisfiesGroupIdentities B T := by
  classical
  intro w hw a
  have h (i : Fin w.1) := hf (a i)
  choose b hb using h
  have he : f ∘ b = a := funext hb
  rw [← he,← GroupWord.map_eval,← GroupWord.map_eval,hA w hw b]

/-- All prescribed identities share one host. This retains the supplied
metrics exactly, with no boundedness assumption. -/
theorem metricUniversal_in_identities (T : Set GroupIdentity) {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (H : Type u) (gH : Group H) (mH : MetricSpace H),
      letI := gH
      letI := mH
      IsTopologicalGroup H ∧ (∀ a x y : H, dist (a*x) (a*y) = dist x y) ∧
      WeightBound H κ ∧ SatisfiesGroupIdentities H T ∧
      ∀ (X : Type u) [Group X] [MetricSpace X] [IsTopologicalGroup X],
        (∀ a x y : X, dist (a*x) (a*y) = dist x y) → WeightBound X κ →
        SatisfiesGroupIdentities X T → ∃ f : X →* H, Isometry f := by
  classical
  let W := κ.ord.ToType
  let I := OneGaugeIndex.{u}
  let J := {j : GaugeTemplate W I // @SatisfiesGroupIdentities j.carrier j.group T}
  let G (j : J) : Type u := j.val.carrier
  letI (j : J) : Group (G j) := j.val.group
  have hW : #W = κ := by simp [W,Cardinal.mk_toType]
  have hG (j : J) : #(G j) ≤ κ := (Cardinal.mk_subtype_le _).trans_eq hW
  obtain ⟨H,gH,mH,hGroup,hLeft,hWeight,hLaw,huniv⟩ :=
    metricHost_of_templates (J := J) (G := G) (fun j => j.val.gauge)
      (fun j => j.val.left) (fun j => j.val.conjugacy) T (fun j => j.property) hκ hpow hG
  refine ⟨H,gH,mH,hGroup,hLeft,hWeight,hLaw,?_⟩
  intro X _ _ _ hXLeft hXWeight hXLaw
  obtain ⟨D,hd,hD⟩ := weightBound_small_denseSubgroup hκ.le hXWeight
  let Q : GaugeFamily X I := oneMetricGauge X
  have hQl : ∀ i a x y, Q.d i (a*x) (a*y) = Q.d i x y := fun _ => hXLeft
  have hQtop := (oneMetricGauge_inducing X : IsInducing
    (fun (x : X) (i : I) => gaugeCoordinate Q i x))
  obtain ⟨B,p,hp,hFit⟩ := GaugeTemplate.exists_gaugedCode_surj Q hQl hQtop D (hD.trans_eq hW.symm)
  have hLawD := groupIdentities_of_injective D.subtype Subtype.val_injective hXLaw
  have hLawB : @SatisfiesGroupIdentities B.carrier B.group T := by
    letI := B.group
    exact groupIdentities_of_surjective p hp hLawD
  let j : J := ⟨B,hLawB⟩
  letI : UniformSpace X := IsTopologicalGroup.leftUniformSpace X
  letI : IsLeftUniformGroup X := ⟨rfl⟩
  obtain ⟨f,hFit'⟩ := huniv X Q hQl hQtop D hd j p hFit
  exact ⟨f,Isometry.of_dist_eq hFit'⟩

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.metricUniversal_in_identities

namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Cardinal
open scoped Topology Cardinal

universe u

theorem cardinal_sigma_bound {I : Type u} (X : I → Type u) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ) (hX : ∀ i, #(X i) ≤ κ) :
    #(Σ i, X i) ≤ κ := by
  classical
  let K := κ.out
  have hEmb (i : I) : Nonempty (X i ↪ K) :=
    (Cardinal.le_def _ _).mp ((Cardinal.mk_out κ).symm ▸ hX i)
  let e (i : I) := Classical.choice (hEmb i)
  let f (p : Σ i, X i) : I × K := (p.1,e p.1 p.2)
  have hf : Injective f := by
    intro ⟨i,x⟩ ⟨j,y⟩ he
    have hij : i = j := congrArg Prod.fst he
    subst j
    exact congrArg (Sigma.mk i) ((e i).injective (congrArg Prod.snd he))
  calc
    #(Σ i, X i) ≤ #(I × K) := Cardinal.mk_le_of_injective hf
    _ = #I * κ := by rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]
    _ ≤ κ * κ := mul_le_mul' hI le_rfl
    _ = κ := Cardinal.mul_eq_left hκ le_rfl (ne_of_gt (aleph0_pos.trans_le hκ))

/-- The arbitrary κ-fold product bound used by the final universal-group
assembly. It preserves literal topological weight rather than just density. -/
theorem weightBound_pi {I : Type u} {X : I → Type u} [∀ i, TopologicalSpace (X i)]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : #I ≤ κ)
    (hX : ∀ i, WeightBound (X i) κ) : WeightBound (∀ i, X i) κ := by
  classical
  choose B hcard hBasis using hX
  let T := Σ i, B i
  let box (l : List T) : Set (∀ i, X i) := {x | ∀ j ∈ l, x j.1 ∈ j.2.val}
  have hopen (l : List T) : IsOpen (box l) := by
    induction l with
    | nil => simp [box]
    | cons a l ih =>
      have he : box (a :: l) = (fun x : ∀ i, X i => x a.1) ⁻¹' a.2.val ∩ box l := by
        ext x
        simp [box,or_imp,forall_and]
      rw [he]
      exact ((hBasis a.1).isOpen a.2.property).preimage (continuous_apply a.1) |>.inter ih
  have hTop : TopologicalSpace.IsTopologicalBasis (range box) := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨l,rfl⟩
      exact hopen l
    · intro x U hx hU
      have h := Filter.hasBasis_pi (fun i => (hBasis i).nhds_hasBasis (a := x i))
      rw [← nhds_pi] at h
      obtain ⟨⟨S,U'⟩,⟨hS,hU'⟩,hsub⟩ := h.mem_iff.mp (hU.mem_nhds hx)
      let L : List T := hS.toFinset.attach.toList.map
        (fun i => ⟨i.val,⟨U' i.val,(hU' i.val (hS.mem_toFinset.mp i.property)).1⟩⟩)
      refine ⟨box L,⟨L,rfl⟩,?_,?_⟩
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        exact (hU' i.val (hS.mem_toFinset.mp i.property)).2
      · intro y hy
        apply hsub
        intro i hi
        let ia : hS.toFinset.attach := ⟨⟨i,hS.mem_toFinset.mpr hi⟩,Finset.mem_attach _ _⟩
        let p : T := ⟨i,⟨U' i,(hU' i hi).1⟩⟩
        have hp : p ∈ L := List.mem_map.mpr ⟨ia.val,Finset.mem_toList.mpr ia.property,rfl⟩
        exact hy p hp
  exact ⟨range box,Cardinal.mk_range_le.trans ((Cardinal.mk_list_le_max T).trans
    (max_le hκ (cardinal_sigma_bound (fun i => B i) hκ hI hcard))),hTop⟩

theorem weightBound_of_inducing {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (h : IsInducing f) {κ : Cardinal.{u}} (hw : WeightBound Y κ) :
    WeightBound X κ := by
  obtain ⟨B,hcard,hB⟩ := hw
  let V (W : B) := f ⁻¹' W.val
  have hb : TopologicalSpace.IsTopologicalBasis (range V) := by
    apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨W,rfl⟩
      exact (hB.isOpen W.property).preimage h.continuous
    · intro x U hx hU
      obtain ⟨W,hW,rfl⟩ := h.isOpen_iff.mp hU
      obtain ⟨V',hV',hx',hsub⟩ := hB.isOpen_iff.mp hW (f x) hx
      exact ⟨V ⟨V',hV'⟩,mem_range_self _,hx',fun _ hmem => hsub hmem⟩
  exact ⟨range V,Cardinal.mk_range_le.trans hcard,hb⟩

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Cardinal
open scoped Topology Cardinal
universe u

/-- At most κ coordinates suffice to induce a topology of weight κ, with
no restriction on the size of the initial family of coordinate maps. -/
theorem thin_initial_coordinates {I X : Type u} {Y : I → Type u}
    [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]
    {f : X → ∀ i, Y i} (hf : IsInducing f) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hX : WeightBound X κ) :
    ∃ J : Set I, #J ≤ κ ∧ IsInducing (fun x (i : J) => f x i.val) := by
  classical
  obtain ⟨B,hB,hBasis⟩ := hX
  let Good (p : B × B) : Prop := ∃ (S : Set I) (U : ∀ i, Set (Y i)),
    S.Finite ∧ (∀ i ∈ S, IsOpen (U i)) ∧ p.2.val ⊆ f ⁻¹' S.pi U ∧ f ⁻¹' S.pi U ⊆ p.1.val
  let T := {p : B × B // Good p}
  have hWitness (p : T) := p.property
  choose S U hS hU hLeft hRight using hWitness
  let J : Set I := {i | ∃ p : T, i ∈ S p}
  have hT : #T ≤ κ := by
    refine (Cardinal.mk_subtype_le _).trans ?_
    simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hB hB).trans_eq (Cardinal.mul_eq_left hκ le_rfl
      (ne_of_gt (aleph0_pos.trans_le hκ)))
  have hJ : #J ≤ κ := by
    let k (p : Σ p : T, S p) : J := ⟨p.2.val,⟨p.1,p.2.property⟩⟩
    have hk : Surjective k := by
      rintro ⟨i,⟨p,hp⟩⟩
      exact ⟨⟨p,⟨i,hp⟩⟩,rfl⟩
    refine (Cardinal.mk_le_of_surjective hk).trans (cardinal_sigma_bound (fun p => S p) hκ hT ?_)
    intro p
    haveI : Finite (S p) := (hS p).to_subtype
    exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans hκ
  let r (x : X) (i : J) := f x i.val
  refine ⟨J,hJ,?_⟩
  have hc : Continuous r := continuous_pi fun i => (continuous_apply i.val).comp hf.continuous
  refine ⟨le_antisymm (continuous_id_iff_le.mp (continuous_induced_rng.mpr hc)) ?_⟩
  apply continuous_id_iff_le.mp
  apply (@continuous_def X X (TopologicalSpace.induced r inferInstance) inferInstance id).mpr
  intro W hW
  change @IsOpen X (TopologicalSpace.induced r inferInstance) W
  apply (@isOpen_iff_mem_nhds X (TopologicalSpace.induced r inferInstance) W).mpr
  intro x hxW
  obtain ⟨V,hV,hxV,hVW⟩ := hBasis.isOpen_iff.mp hW x hxW
  obtain ⟨O,hO,hOeq⟩ := hf.isOpen_iff.mp (hBasis.isOpen hV)
  have hpi := Filter.hasBasis_pi (fun i => nhds_basis_opens (f x i))
  rw [← nhds_pi] at hpi
  have hxo : x ∈ f ⁻¹' O := hOeq.symm ▸ hxV
  obtain ⟨⟨F,U₀⟩,⟨hF,hFou⟩,hFO⟩ := hpi.mem_iff.mp (hO.mem_nhds hxo)
  have hFO' : f ⁻¹' F.pi U₀ ⊆ V :=
    fun z hz => hOeq ▸ (show z ∈ f ⁻¹' O from hFO hz)
  have hProd : IsOpen (f ⁻¹' F.pi U₀) :=
    (isOpen_set_pi hF (fun i hi => (hFou i hi).2)).preimage hf.continuous
  have hxP : x ∈ f ⁻¹' F.pi U₀ := fun i hi => (hFou i hi).1
  obtain ⟨V₀,hV₀,hx₀,hsub⟩ := hBasis.isOpen_iff.mp hProd x hxP
  let p : T := ⟨(⟨V,hV⟩,⟨V₀,hV₀⟩),⟨F,U₀,hF,fun i hi => (hFou i hi).2,hsub,hFO'⟩⟩
  let S' := (fun i : J => i.val) ⁻¹' S p
  let O' := S'.pi (fun i : J => U p i.val)
  have hSet : r ⁻¹' O' = f ⁻¹' (S p).pi (U p) := by
    ext y
    constructor
    · intro hmem i hi
      exact hmem ⟨i,⟨p,hi⟩⟩ hi
    · intro hmem i hi
      exact hmem i.val hi
  have hO' : IsOpen O' := isOpen_set_pi
    ((hS p).preimage Subtype.val_injective.injOn) (fun i hi => hU p i.val hi)
  have ht : @IsOpen X (TopologicalSpace.induced r inferInstance) (r ⁻¹' O') := ⟨O',hO',rfl⟩
  have hx : x ∈ r ⁻¹' O' := hSet.symm ▸ hLeft p hx₀
  apply Filter.mem_of_superset (@IsOpen.mem_nhds X (TopologicalSpace.induced r inferInstance) x _ ht hx)
  exact fun _ hv => hVW (hRight p (hSet ▸ hv))

end InvariantsUniversality.FamilyLeftCompletion


namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Cardinal
open scoped Topology Cardinal

universe u

theorem power_host_weight {J : Type u} {H : J → Type u}
    [∀ j, TopologicalSpace (H j)] {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hJ : #J ≤ κ) (hH : ∀ j, WeightBound (H j) κ) :
    WeightBound (κ.out → ∀ j, H j) κ :=
  weightBound_pi hκ ((Cardinal.mk_out κ).le) (fun _ => weightBound_pi hκ hJ hH)

/-- The literal κth power of the product of the small-character hosts
receives any weight-κ group initially presented by homomorphisms into their
guests. No separability or local compactness of the factors is assumed. -/
theorem initial_groups_into_power_host {G I J : Type u} {Y : I → Type u} {H : J → Type u}
    [Group G] [TopologicalSpace G] [T0Space G] [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hG : WeightBound G κ)
    (f : ∀ i, G →* Y i) (hf : IsInducing (fun x i => f i x))
    (t : I → J) (m : ∀ i, Y i →* H (t i)) (hm : ∀ i, IsEmbedding (m i)) :
    ∃ e : G →* (κ.out → ∀ j, H j), IsEmbedding e := by
  classical
  obtain ⟨Q,hQ,hq⟩ := thin_initial_coordinates hf hκ hG
  have hInc : Nonempty (Q ↪ κ.out) :=
    (Cardinal.le_def _ _).mp ((Cardinal.mk_out κ).symm ▸ hQ)
  let h := Classical.choice hInc
  let embed (i : Q) : G →* (∀ j, H j) :=
    (MonoidHom.mulSingle H (t i.val)).comp ((m i.val).comp (f i.val))
  let member (k : κ.out) (hk : k ∈ range h) : Q := Classical.choose hk
  have hmem (k : κ.out) (hk : k ∈ range h) : h (member k hk) = k := Classical.choose_spec hk
  let col (k : κ.out) : G →* (∀ j, H j) :=
    if hk : k ∈ range h then embed (member k hk) else 1
  let e := MonoidHom.pi col
  have hc (k : κ.out) : Continuous (col k) := by
    unfold col
    split
    · rename_i hk
      have hc' : Continuous (fun z => f (member k hk).val z) :=
        (continuous_apply _).comp hf.continuous
      exact (continuous_mulSingle _).comp ((hm (member k hk).val).continuous.comp hc')
    · exact continuous_const
  have he : Continuous e := continuous_pi hc
  let read (u : κ.out → ∀ j, H j) (i : Q) := u (h i) (t i.val)
  have hRead : Continuous read :=
    continuous_pi fun i => (continuous_apply (t i.val)).comp (continuous_apply (h i))
  have hRead_eq : read ∘ e = fun x (i : Q) => m i.val (f i.val x) := by
    funext x i
    change col (h i) x (t i.val) = _
    have hi : h i ∈ range h := mem_range_self _
    rw [show col (h i) = embed (member (h i) hi) from dite_eq_left hi]
    have hmi : member (h i) hi = i := h.injective (hmem (h i) hi)
    rw [hmi]
    exact Pi.mulSingle_eq_same _ _
  have hInd : IsInducing (read ∘ e) := by
    rw [hRead_eq]
    exact (IsInducing.piMap (fun i : Q => (hm i.val).isInducing)).comp hq
  have hE := IsInducing.of_comp he hRead hInd
  exact ⟨e,⟨hE,hE.injective⟩⟩

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Cardinal
open scoped Topology Cardinal

def PointDiscrete (X : Type*) := X
instance {X : Type*} : TopologicalSpace (PointDiscrete X) := ⊥
instance {X : Type*} : DiscreteTopology (PointDiscrete X) := ⟨rfl⟩

def PointPerm (X : Type*) := Equiv.Perm X

instance {X : Type*} : Group (PointPerm X) := inferInstanceAs (Group (Equiv.Perm X))

def readPerm {X : Type*} (p : PointPerm X) (x : X) : PointDiscrete X :=
  (show Equiv.Perm X from p) x

instance {X : Type*} : TopologicalSpace (PointPerm X) :=
  TopologicalSpace.induced readPerm inferInstance

theorem readPerm_inducing {X : Type*} :
    IsInducing (readPerm (X := X)) := ⟨rfl⟩

theorem continuous_readPerm {X : Type*} (x : X) :
    Continuous (fun p : PointPerm X => readPerm p x) :=
  (continuous_apply x).comp readPerm_inducing.continuous

theorem continuous_pointPerm_of_read {X Y : Type*} [TopologicalSpace Y]
    {f : Y → PointPerm X} (hf : ∀ x : X, Continuous (fun y => readPerm (f y) x)) :
    Continuous f :=
  readPerm_inducing.continuous_iff.mpr (continuous_pi hf)

theorem pointPerm_topologicalGroup (X : Type*) : IsTopologicalGroup (PointPerm X) := by
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · apply continuous_pointPerm_of_read
    intro x
    apply continuous_iff_continuousAt.mpr
    intro p
    have hc := (continuous_readPerm x).comp (continuous_snd :
      Continuous (fun q : PointPerm X × PointPerm X => q.2))
    have he : ∀ᶠ q in 𝓝 p, readPerm q.2 x = readPerm p.2 x :=
      hc.continuousAt ((isOpen_discrete _).mem_nhds (mem_singleton _))
    refine ((continuous_readPerm (readPerm p.2 x)).comp continuous_fst).continuousAt.congr ?_
    filter_upwards [he] with q hq
    change readPerm q.1 (readPerm p.2 x) = readPerm q.1 (readPerm q.2 x)
    rw [hq]
  · apply continuous_pointPerm_of_read
    intro x
    apply continuous_iff_continuousAt.mpr
    intro p
    let y : X := ((show Equiv.Perm X from p).symm) x
    have he : ∀ᶠ q in 𝓝 p, readPerm q y = (show PointDiscrete X from x) :=
      (continuous_readPerm y).continuousAt ((isOpen_discrete _).mem_nhds
        (show readPerm p y ∈ ({x} : Set (PointDiscrete X)) from
          (show Equiv.Perm X from p).apply_symm_apply x))
    have hconst : Continuous (fun _ : PointPerm X => (show PointDiscrete X from y)) := continuous_const
    refine hconst.continuousAt.congr ?_
    filter_upwards [he] with q hq
    change y = (show Equiv.Perm X from q).symm x
    exact ((Equiv.symm_apply_eq (e := (show Equiv.Perm X from q))).mpr hq.symm).symm

theorem discrete_weightBound {X : Type u} {κ : Cardinal.{u}} (hX : #X ≤ κ) :
    WeightBound (PointDiscrete X) κ := by
  let f (x : PointDiscrete X) : Set (PointDiscrete X) := {x}
  refine ⟨range f,Cardinal.mk_range_le.trans hX,?_⟩
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · intro _ _
    exact isOpen_discrete _
  · intro x V hx hV
    exact ⟨f x,mem_range_self _,rfl,singleton_subset_iff.mpr hx⟩

theorem pointPerm_weightBound {X : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : #X ≤ κ) :
    WeightBound (PointPerm X) κ :=
  weightBound_of_inducing readPerm_inducing
    (weightBound_pi hκ hX (fun _ => discrete_weightBound hX))

theorem cardinal_of_openFibers {X Y : Type u} [TopologicalSpace X]
    {f : X → Y} (hf : Surjective f) (ho : ∀ y, IsOpen (f ⁻¹' {y})) {κ : Cardinal.{u}}
    (hw : WeightBound X κ) : #Y ≤ κ := by
  classical
  obtain ⟨B,hcard,hBasis⟩ := hw
  have he (y : Y) : ∃ V ∈ B, V.Nonempty ∧ V ⊆ f ⁻¹' {y} := by
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨V,hV,hxV,hSub⟩ := hBasis.isOpen_iff.mp (ho (f x)) x (mem_singleton _)
    exact ⟨V,hV,⟨x,hxV⟩,hSub⟩
  choose V hV hNE hSub using he
  let e (y : Y) : B := ⟨V y,hV y⟩
  refine (Cardinal.mk_le_of_injective (f := e) ?_).trans hcard
  intro x y hxy
  obtain ⟨p,hp⟩ := hNE x
  have hfx : f p = x := hSub x hp
  have hv : V x = V y := congrArg Subtype.val hxy
  have hfy : f p = y := hSub y (hv ▸ hp)
  exact hfx.symm.trans hfy

end InvariantsUniversality.FamilyLeftCompletion



namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Cardinal
open scoped Topology Cardinal

universe u

theorem cosetFibersOpen {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) (x : G ⧸ U) :
    IsOpen ((fun g : G => (g : G ⧸ U)) ⁻¹' {x}) := by
  have he : (fun g : G => (g : G ⧸ U)) ⁻¹' {x} =
      (fun g : G => (Quotient.out x)⁻¹*g) ⁻¹' (U : Set G) := by
    ext y
    change (y : G ⧸ U) = x ↔ (Quotient.out x)⁻¹*y ∈ U
    rw [← QuotientGroup.eq,QuotientGroup.out_eq',eq_comm]
  rw [he]
  exact hU.preimage (continuous_id.const_mul _)

theorem continuous_coset {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (U : Subgroup G) (hU : IsOpen (U : Set G)) :
    Continuous (fun g : G => (show PointDiscrete (G ⧸ U) from (g : G ⧸ U))) := by
  apply continuous_def.mpr
  intro s hs
  have he :
      (fun g : G => (show PointDiscrete (G ⧸ U) from (g : G ⧸ U))) ⁻¹' s =
        ⋃ q : s, (fun g : G => (g : G ⧸ U)) ⁻¹' {q.val} := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨⟨(x : G ⧸ U),hx⟩,rfl⟩
    · intro hx
      obtain ⟨⟨q,hq⟩,hq'⟩ := mem_iUnion.mp hx
      change (x : G ⧸ U) ∈ s
      rw [show (x : G ⧸ U) = q from hq']
      exact hq
  rw [he]
  exact isOpen_iUnion fun q => cosetFibersOpen U hU q.val

@[instance_reducible] def cosetSigmaAction {G J : Type*} [Group G] (U : J → Subgroup G) :
    MulAction G (Σ i, G ⧸ U i) where
  smul a p := ⟨p.1,a • p.2⟩
  one_smul p := by
    rcases p with ⟨i,x⟩
    change (⟨i,(1 : G) • x⟩ : Σ i, G ⧸ U i) = ⟨i,x⟩
    rw [one_smul]
  mul_smul a b p := by
    rcases p with ⟨i,x⟩
    change (⟨i,(a*b) • x⟩ : Σ i, G ⧸ U i) = ⟨i,a • (b • x)⟩
    rw [mul_smul]

noncomputable def extendPointPerm {S K : Type*} (b : S ↪ K) : Equiv.Perm S →* PointPerm K := by
  classical
  let e := Equiv.ofInjective b b.injective
  exact (Equiv.Perm.ofSubtype (p := (· ∈ range b))).comp e.permCongrHom.toMonoidHom

theorem extendPointPerm_at {S K : Type*} (b : S ↪ K) (a : Equiv.Perm S) (x : S) :
    readPerm (extendPointPerm b a) (b x) = (show PointDiscrete K from b (a x)) := by
  classical
  let e := Equiv.ofInjective b b.injective
  change (Equiv.Perm.ofSubtype (p := (· ∈ range b)) (e.permCongr a)) (b x) = _
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ (mem_range_self x)]
  change ((e.permCongr a) (e x)).val = b (a x)
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  rfl

theorem extendPointPerm_off {S K : Type*} (b : S ↪ K) (a : Equiv.Perm S) {x : K}
    (hx : x ∉ range b) : readPerm (extendPointPerm b a) x = (show PointDiscrete K from x) := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := (· ∈ range b)) _ hx

def OpenSubgroupBasis (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ V : Set G, V ∈ 𝓝 (1 : G) → ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ V

/-- The literal coset action, with the unused permutation coordinates fixed,
embeds every Hausdorff non-Archimedean weight-κ group into Sym(κ). -/
theorem nonArchimedean_into_pointPerm {G : Type u} [Group G] [TopologicalSpace G]
    [T0Space G] [IsTopologicalGroup G] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hG : WeightBound G κ) (hN : OpenSubgroupBasis G) :
    ∃ e : G →* PointPerm κ.out, IsEmbedding e := by
  classical
  obtain ⟨B,hB,hBasis⟩ := hG
  let J := {V : B // (1 : G) ∈ V.val}
  have hJ : #J ≤ κ := (Cardinal.mk_subtype_le _).trans hB
  have hPick (i : J) : ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ i.val.val :=
    hN i.val.val ((hBasis.isOpen i.val.property).mem_nhds i.property)
  choose U hU hSub using hPick
  let C := Σ i, G ⧸ U i
  have hC : #C ≤ κ := cardinal_sigma_bound (fun i => G ⧸ U i) hκ hJ fun i =>
    cardinal_of_openFibers QuotientGroup.mk_surjective (cosetFibersOpen (U i) (hU i))
      ⟨B,hB,hBasis⟩
  let b : C ↪ κ.out := Classical.choice ((Cardinal.le_def _ _).mp ((Cardinal.mk_out κ).symm ▸ hC))
  letI : MulAction G C := cosetSigmaAction U
  let e := (extendPointPerm b).comp (MulAction.toPermHom G C)
  have he (x : G) (p : C) : readPerm (e x) (b p) = (show PointDiscrete κ.out from b (x • p)) :=
    extendPointPerm_at b ((MulAction.toPermHom G C) x) p
  have hec : Continuous e := by
    apply continuous_pointPerm_of_read
    intro v
    by_cases hv : v ∈ range b
    · obtain ⟨⟨i,q⟩,rfl⟩ := hv
      have heval (x : G) : readPerm (e x) (b ⟨i,q⟩) =
          (show PointDiscrete κ.out from b ⟨i,((x*q.out : G) : G ⧸ U i)⟩) := by
        rw [he]
        change b ⟨i,x • q⟩ = b ⟨i,((x*q.out : G) : G ⧸ U i)⟩
        exact congrArg (fun p : G ⧸ U i => b (Sigma.mk i p))
          (MulAction.Quotient.mk_smul_out (U i) x q).symm
      simp_rw [heval]
      exact (continuous_of_discreteTopology
        (f := fun z : PointDiscrete (G ⧸ U i) => (show PointDiscrete κ.out from b ⟨i,z⟩))).comp
        ((continuous_coset (U i) (hU i)).comp (continuous_id.mul_const q.out))
    · have heval (x : G) : readPerm (e x) v = (show PointDiscrete κ.out from v) :=
        extendPointPerm_off b _ hv
      simp_rw [heval]
      exact continuous_const
  have hInd : IsInducing e := by
    let ρ (x : G) := e x
    refine ⟨le_antisymm (continuous_id_iff_le.mp (continuous_induced_rng.mpr hec)) ?_⟩
    apply continuous_id_iff_le.mp
    apply (@continuous_def G G (TopologicalSpace.induced ρ inferInstance) inferInstance id).mpr
    intro W hW
    change @IsOpen G (TopologicalSpace.induced ρ inferInstance) W
    apply (@isOpen_iff_mem_nhds G (TopologicalSpace.induced ρ inferInstance) W).mpr
    intro x hx
    have hb : (1 : G) ∈ (fun y : G => x*y) ⁻¹' W := by simpa using hx
    have hOpen : IsOpen ((fun y : G => x*y) ⁻¹' W) := hW.preimage (continuous_id.const_mul x)
    obtain ⟨V,hV,h1,hVW⟩ := hBasis.isOpen_iff.mp hOpen 1 hb
    let i : J := ⟨⟨V,hV⟩,h1⟩
    let p : C := ⟨i,((1 : G) : G ⧸ U i)⟩
    let O : Set (PointPerm κ.out) := {q | readPerm q (b p) = readPerm (e x) (b p)}
    have hO : IsOpen O := (isOpen_discrete ({readPerm (e x) (b p)} : Set (PointDiscrete κ.out))).preimage
      (continuous_readPerm (b p))
    have hOpen' : @IsOpen G (TopologicalSpace.induced ρ inferInstance) (ρ ⁻¹' O) := ⟨O,hO,rfl⟩
    have hxO : x ∈ ρ ⁻¹' O := rfl
    apply Filter.mem_of_superset
      (@IsOpen.mem_nhds G (TopologicalSpace.induced ρ inferInstance) x _ hOpen' hxO)
    intro y hy
    change readPerm (e y) (b p) = readPerm (e x) (b p) at hy
    rw [he,he] at hy
    have hSigma : (x • p) = (y • p) := b.injective hy.symm
    change (⟨i,x • ((1 : G) : G ⧸ U i)⟩ : C) = ⟨i,y • ((1 : G) : G ⧸ U i)⟩ at hSigma
    have hCos : (x • ((1 : G) : G ⧸ U i)) = (y • ((1 : G) : G ⧸ U i)) :=
      eq_of_heq (Sigma.mk.inj_iff.mp hSigma).2
    simp only [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one] at hCos
    have hm : x⁻¹*y ∈ U i := QuotientGroup.eq.mp hCos
    have hmW : x * (x⁻¹*y) ∈ W := hVW (hSub i hm)
    simpa only [mul_inv_cancel_left] using hmW
  exact ⟨e,⟨hInd,hInd.injective⟩⟩

end InvariantsUniversality.FamilyLeftCompletion


namespace InvariantsUniversality.FamilyLeftCompletion
open Set Function Filter Topology Cardinal
open scoped Topology Cardinal

universe u

theorem weightBound_prod {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hX : WeightBound X κ) (hY : WeightBound Y κ) :
    WeightBound (X × Y) κ := by
  obtain ⟨BX,hBX,h₁⟩ := hX
  obtain ⟨BY,hBY,h₂⟩ := hY
  let f (q : BX × BY) := q.1.val ×ˢ q.2.val
  refine ⟨range f,Cardinal.mk_range_le.trans ?_,?_⟩
  · simp only [Cardinal.mk_prod,Cardinal.lift_id]
    exact (mul_le_mul' hBX hBY).trans_eq (Cardinal.mul_eq_left hκ le_rfl
      (ne_of_gt (aleph0_pos.trans_le hκ)))
  · apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨⟨U,V⟩,rfl⟩
      exact (h₁.isOpen U.property).prod (h₂.isOpen V.property)
    · rintro ⟨x,y⟩ W hW hOpen
      have hbb := (h₁.nhds_hasBasis (a := x)).prod (h₂.nhds_hasBasis (a := y))
      rw [← nhds_prod_eq] at hbb
      obtain ⟨⟨U,V⟩,⟨⟨hU,hx⟩,⟨hV,hy⟩⟩,h⟩ := hbb.mem_iff.mp (hOpen.mem_nhds hW)
      exact ⟨_,⟨⟨⟨U,hU⟩,⟨V,hV⟩⟩,rfl⟩,⟨hx,hy⟩,h⟩

abbrev FinalCharacterHost (κ : Cardinal.{u}) {J : Type u} (H : J → Type u) :=
  (κ.out → ∀ j, H j) × PointPerm κ.out

theorem finalCharacterHost_topologicalGroup {J : Type u} {H : J → Type u}
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] [∀ j, IsTopologicalGroup (H j)]
    (κ : Cardinal.{u}) : IsTopologicalGroup (FinalCharacterHost κ H) := by
  letI := pointPerm_topologicalGroup κ.out
  infer_instance

theorem finalCharacterHost_weight {J : Type u} {H : J → Type u}
    [∀ j, TopologicalSpace (H j)] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hJ : #J ≤ κ) (hH : ∀ j, WeightBound (H j) κ) :
    WeightBound (FinalCharacterHost κ H) κ :=
  weightBound_prod hκ (power_host_weight hκ hJ hH) (pointPerm_weightBound hκ ((Cardinal.mk_out κ).le))

theorem finalCharacterHost_exact_weight {J : Type u} {H : J → Type u}
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] {κ mu : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hw : WeightBound (FinalCharacterHost κ H) mu) : κ ≤ mu := by
  classical
  have hn : Nonempty κ.out := Cardinal.mk_ne_zero_iff.mp (by
    rw [Cardinal.mk_out]
    exact ne_of_gt (aleph0_pos.trans_le hκ))
  let x := hn.some
  let f (p : FinalCharacterHost κ H) := readPerm p.2 x
  have hc : Continuous f := (continuous_readPerm x).comp continuous_snd
  have hSur : Surjective f := by
    intro y
    exact ⟨⟨1,Equiv.swap x y⟩,Equiv.swap_apply_left x y⟩
  have h := cardinal_of_openFibers hSur (fun _ => (isOpen_discrete _).preimage hc) hw
  change #κ.out ≤ mu at h
  rwa [Cardinal.mk_out] at h

theorem finalCharacterHost_initial {G I J : Type u} {Y : I → Type u} {H : J → Type u}
    [Group G] [TopologicalSpace G] [T0Space G] [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)]
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hG : WeightBound G κ)
    (f : ∀ i, G →* Y i) (hf : IsInducing (fun x i => f i x))
    (t : I → J) (m : ∀ i, Y i →* H (t i)) (hm : ∀ i, IsEmbedding (m i)) :
    ∃ e : G →* FinalCharacterHost κ H, IsEmbedding e := by
  obtain ⟨e,he⟩ := initial_groups_into_power_host hκ hG f hf t m hm
  let E : G →* FinalCharacterHost κ H := e.prod 1
  have hcE : Continuous E := he.continuous.prodMk continuous_const
  have hInd : IsInducing E := IsInducing.of_comp hcE continuous_fst he.isInducing
  exact ⟨E,⟨hInd,hInd.injective⟩⟩

theorem finalCharacterHost_nonArchimedean {G J : Type u} {H : J → Type u}
    [Group G] [TopologicalSpace G] [T0Space G] [IsTopologicalGroup G]
    [∀ j, Group (H j)] [∀ j, TopologicalSpace (H j)] {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hG : WeightBound G κ) (hN : OpenSubgroupBasis G) :
    ∃ e : G →* FinalCharacterHost κ H, IsEmbedding e := by
  obtain ⟨e,he⟩ := nonArchimedean_into_pointPerm hκ hG hN
  let E : G →* FinalCharacterHost κ H := MonoidHom.prod 1 e
  have hcE : Continuous E := continuous_const.prodMk he.continuous
  have hInd : IsInducing E := IsInducing.of_comp hcE continuous_snd he.isInducing
  exact ⟨E,⟨hInd,hInd.injective⟩⟩

end InvariantsUniversality.FamilyLeftCompletion




namespace InvariantsUniversality.ModelHistory
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Cardinal
open FamilyLeftCompletion

universe u

/-- Distance one between any distinct elements, with the designated
discrete topology. Applies to any carrier, without countability. -/
@[instance_reducible] noncomputable def unitDiscreteMetric (A : Type u) : MetricSpace A := by
  classical
  letI : TopologicalSpace A := ⊥
  letI : DiscreteTopology A := ⟨rfl⟩
  let d (x y : A) : ℝ := if x = y then 0 else 1
  refine MetricSpace.ofDistTopology d (fun x => ite_eq_left rfl) ?_ ?_ ?_ ?_
  · intro x y
    simp only [d,eq_comm]
  · intro x y z
    by_cases hx : x = y
    · subst y
      simp [d]
    by_cases hy : y = z
    · subst z
      simp [d]
    by_cases hz : x = z
    · subst z
      norm_num [d,hx,hy]
    · norm_num [d,hx,hy,hz]
  · intro S
    refine ⟨fun _ x hx => ⟨1,zero_lt_one,?_⟩,fun _ => isOpen_discrete S⟩
    intro y h
    by_cases he : x = y
    · exact he ▸ hx
    · simp only [d,ite_eq_right he,lt_self_iff_false] at h
  · intro x y h
    by_contra he
    simp only [d,ite_eq_right he,one_ne_zero] at h

theorem unitDiscreteMetric_topology (A : Type u) :
    (unitDiscreteMetric A).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = ⊥ := rfl

theorem unitDiscreteMetric_left (A : Type u) [Group A] :
    letI := unitDiscreteMetric A
    ∀ a x y : A, dist (a*x) (a*y) = dist x y := by
  letI := unitDiscreteMetric A
  classical
  intro a x y
  change (if a*x = a*y then (0 : ℝ) else 1) = (if x = y then 0 else 1)
  rw [mul_left_cancel_iff]

theorem weightBound_discrete_of_card {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    {κ : Cardinal.{u}} (hA : #A ≤ κ) : WeightBound A κ := by
  let sing (a : A) : Set A := {a}
  refine ⟨range sing,Cardinal.mk_range_le.trans hA,?_⟩
  convert isTopologicalBasis_singletons A using 1
  ext s
  exact exists_congr (fun a => eq_comm)

theorem card_le_weightBound_of_discrete {A : Type u} [TopologicalSpace A] [DiscreteTopology A]
    {κ : Cardinal.{u}} (hA : WeightBound A κ) : #A ≤ κ :=
  cardinal_of_openFibers Function.surjective_id (fun a => isOpen_discrete (id ⁻¹' {a})) hA

/-- The unrestricted assertion of simultaneous preservation of left
metrics. A discrete group of size κ forces the weight of the common
host to be exactly κ. -/
theorem metricUniversal_exact_weight {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (H : Type u) (gH : Group H) (mH : MetricSpace H),
      letI := gH
      letI := mH
      IsTopologicalGroup H ∧ (∀ a x y : H, dist (a*x) (a*y) = dist x y) ∧ WeightBound H κ ∧
      (∀ μ, WeightBound H μ → κ ≤ μ) ∧
      ∀ (X : Type u) [Group X] [MetricSpace X] [IsTopologicalGroup X],
        (∀ a x y : X, dist (a*x) (a*y) = dist x y) → WeightBound X κ →
        ∃ f : X →* H, Isometry f := by
  obtain ⟨H,gH,mH,hTop,hLeft,hWeight,_hLaw,hUniv⟩ := metricUniversal_in_identities ∅ hκ hpow
  letI : Group H := gH
  letI : MetricSpace H := mH
  have hUniv' (X : Type u) [Group X] [MetricSpace X] [IsTopologicalGroup X]
      (hl : ∀ a x y : X, dist (a*x) (a*y) = dist x y) (hw : WeightBound X κ) :
      ∃ f : X →* H, Isometry f := hUniv X hl hw (by simp [SatisfiesGroupIdentities])
  let G := Multiplicative (κ.out →₀ ℤ)
  letI : Infinite κ.out := Cardinal.aleph0_le_mk_iff.mp ((Cardinal.mk_out κ).symm ▸ hκ.le)
  have hCard : #G = κ := by
    change #(κ.out →₀ ℤ) = κ
    rw [Cardinal.mk_finsupp_lift_of_infinite,Cardinal.lift_uzero,Cardinal.mk_out,
      Cardinal.mk_int,Cardinal.lift_aleph0,max_eq_left hκ.le]
  letI : MetricSpace G := unitDiscreteMetric G
  letI : DiscreteTopology G := ⟨unitDiscreteMetric_topology G⟩
  letI : IsTopologicalGroup G := isTopologicalGroup_of_discreteTopology
  obtain ⟨f,hf⟩ := hUniv' G (unitDiscreteMetric_left G) (weightBound_discrete_of_card hCard.le)
  refine ⟨H,gH,mH,hTop,hLeft,hWeight,?_ ,hUniv'⟩
  intro μ hμ
  have hw : WeightBound G μ := weightBound_of_inducing hf.isEmbedding.isInducing hμ
  exact hCard ▸ card_le_weightBound_of_discrete hw

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.metricUniversal_exact_weight

namespace InvariantsUniversality.ModelHistory
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Cardinal
open FamilyLeftCompletion
universe u

/-- The first assertion of the printed smaller-character corollary,
with no initial presentation or small carrier assumed for the guests. -/
theorem smallerCharacter_universal
    {ν κ : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (hνκ : ν < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (H : Type u) (gH : Group H) (tH : TopologicalSpace H),
      letI := gH
      letI := tH
      IsTopologicalGroup H ∧ T0Space H ∧ CharacterBound H ν ∧ WeightBound H κ ∧
        ∀ (X : Type u) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T0Space X],
          WeightBound X κ → CharacterBound X ν → ∃ f : X →* H, IsEmbedding f := by
  classical
  let W := κ.ord.ToType
  let I := ν.ord.ToType
  let J := GaugeTemplate W I
  let G (j : J) : Type u := j.carrier
  letI (j : J) : Group (G j) := j.group
  have hI : #I ≤ ν := by simp [I,Cardinal.mk_toType]
  have hW : #W = κ := by simp [W,Cardinal.mk_toType]
  have hG (j : J) : #(G j) ≤ κ := (Cardinal.mk_subtype_le _).trans_eq hW
  obtain ⟨H,gH,tH,hgroup,hSep,hC,hweight,huniv⟩ :=
    smallerCharacter_host_of_templates (I := I) (J := J) (G := G) (fun j => j.gauge) (fun j => j.left)
      (fun j => j.conjugacy) hν hνκ hI hpow hG
  refine ⟨H,gH,tH,hgroup,hSep,hC,hweight,?_⟩
  intro X _ _ _ _ hWeight hCharacter
  obtain ⟨Q,hQl,_,hTop⟩ := characterBound_leftGauges hCharacter
  obtain ⟨D,hd,hcard⟩ := weightBound_small_denseSubgroup (hν.trans hνκ.le) hWeight
  obtain ⟨T,c,hc⟩ := GaugeTemplate.exists_gaugedCode Q hQl hTop D (hcard.trans_eq hW.symm)
  letI : UniformSpace X := IsTopologicalGroup.leftUniformSpace X
  letI : IsLeftUniformGroup X := ⟨rfl⟩
  exact huniv X Q hQl hTop D hd T c hc

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.smallerCharacter_universal

namespace InvariantsUniversality.ModelHistory
open Set Function Filter Topology UniformSpace Cardinal
open scoped Topology Cardinal
open FamilyLeftCompletion
universe u

structure FixedCharacterUniversal (ν κ : Cardinal.{u}) where
  carrier : Type u
  group : Group carrier
  topology : TopologicalSpace carrier
  topoGroup : letI := group
              letI := topology
              IsTopologicalGroup carrier
  separated : @T0Space carrier topology
  weight : @WeightBound carrier topology κ
  character : @CharacterBound carrier topology ν
  universal : letI := group
              letI := topology
              ∀ (X : Type u) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T0Space X],
                WeightBound X κ → CharacterBound X ν → ∃ f : X →* carrier, IsEmbedding f

noncomputable def fixedCharacterUniversal {ν κ : Cardinal.{u}}
    (hν : ℵ₀ ≤ ν) (hνκ : ν < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    FixedCharacterUniversal ν κ :=
  let h := smallerCharacter_universal hν hνκ hpow
  let H := Classical.choose h
  let g := Classical.choose (Classical.choose_spec h)
  let t := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  let C := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  ⟨H,g,t,C.1,C.2.1,C.2.2.2.1,C.2.2.1,C.2.2.2.2⟩

noncomputable abbrev characterRank {κ : Cardinal.{u}} (j : κ.ord.ToType) : Cardinal.{u} :=
  (Ordinal.ToType.toOrd j).val.card

def CharacterIndex (κ : Cardinal.{u}) : Type u :=
  {i : κ.ord.ToType // ℵ₀ ≤ characterRank i}

theorem characterIndex_card_le (κ : Cardinal.{u}) : #(CharacterIndex κ) ≤ κ :=
  (Cardinal.mk_subtype_le _).trans_eq (by simp [Cardinal.mk_toType])

theorem characterRank_lt {κ : Cardinal.{u}} (j : CharacterIndex κ) : characterRank j.val < κ :=
  Cardinal.lt_ord.mp (Ordinal.ToType.toOrd j.val).property

noncomputable def characterIndex_for {ν κ : Cardinal.{u}} (h : ℵ₀ ≤ ν) (hl : ν < κ) :
    CharacterIndex κ :=
  ⟨Ordinal.ToType.mk ⟨ν.ord,Cardinal.ord_lt_ord.mpr hl⟩,by
    change ℵ₀ ≤ ((Ordinal.ToType.mk.symm (Ordinal.ToType.mk _)).val).card
    simpa only [OrderIso.symm_apply_apply,Cardinal.card_ord] using h⟩

theorem characterRank_for {ν κ : Cardinal.{u}} (h : ℵ₀ ≤ ν) (hl : ν < κ) :
    characterRank (characterIndex_for h hl).val = ν := by
  simp [characterIndex_for,characterRank,Ordinal.ToType.toOrd]

def IsInitialSmallCharacter {X : Type u} [Group X] [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (Y : I → Type u) (g : ∀ i, Group (Y i)) (t : ∀ i, TopologicalSpace (Y i)),
    letI := g
    letI := t
    (∀ i, IsTopologicalGroup (Y i)) ∧ (∀ i, T0Space (Y i)) ∧
    (∀ i, WeightBound (Y i) κ) ∧ (∀ i, ∃ ν, ℵ₀ ≤ ν ∧ ν < κ ∧ CharacterBound (Y i) ν) ∧
      ∃ f : ∀ i, X →* Y i, IsInducing (fun x i => f i x)

/-- One Hausdorff weight-κ host for all three printed types of guests. -/
theorem smallerCharacter_final_exists {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (F : Type u) (gF : Group F) (tF : TopologicalSpace F),
      letI := gF
      letI := tF
      IsTopologicalGroup F ∧ T0Space F ∧ WeightBound F κ ∧
      (∀ μ, WeightBound F μ → κ ≤ μ) ∧
      ∀ (X : Type u) [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T0Space X],
        WeightBound X κ →
        ((∃ ν, ℵ₀ ≤ ν ∧ ν < κ ∧ CharacterBound X ν) ∨ IsInitialSmallCharacter κ (X := X) ∨
          OpenSubgroupBasis X) → ∃ f : X →* F, IsEmbedding f := by
  classical
  let Host (j : CharacterIndex κ) := fixedCharacterUniversal j.property (characterRank_lt j) hpow
  let H (j : CharacterIndex κ) : Type u := (Host j).carrier
  letI (j : CharacterIndex κ) : Group (H j) := (Host j).group
  letI (j : CharacterIndex κ) : TopologicalSpace (H j) := (Host j).topology
  letI (j : CharacterIndex κ) : IsTopologicalGroup (H j) := (Host j).topoGroup
  letI (j : CharacterIndex κ) : T0Space (H j) := (Host j).separated
  letI : T0Space (PointPerm κ.out) :=
    (show IsEmbedding (readPerm (X := κ.out)) from ⟨readPerm_inducing,fun p q h =>
      Equiv.ext (fun x => congrFun h x)⟩).t0Space
  let F := FinalCharacterHost κ H
  refine ⟨F,inferInstance,inferInstance,?_ ,?_ ,?_ ,?_ ,?_⟩
  · exact finalCharacterHost_topologicalGroup (H := H) κ
  · exact (inferInstance : T0Space (FinalCharacterHost κ H))
  · exact finalCharacterHost_weight hκ.le (characterIndex_card_le κ) (fun j => (Host j).weight)
  · intro μ hμ
    exact finalCharacterHost_exact_weight hκ.le hμ
  · intro X _ _ _ _ hW hCases
    have fromInitial (hin : IsInitialSmallCharacter κ (X := X)) :
        ∃ f : X →* F, IsEmbedding f := by
      obtain ⟨I,Y,g,t,hTG,hT0,hWt,hChar,f,hf⟩ := hin
      letI := g
      letI := t
      letI := hTG
      letI := hT0
      choose ν hν hlt hC using hChar
      let j (i : I) := characterIndex_for (hν i) (hlt i)
      have hEach (i : I) : ∃ m : Y i →* H (j i), IsEmbedding m := by
        apply (Host (j i)).universal (Y i) (hWt i)
        simpa [Host,j,characterRank_for] using hC i
      choose m hm using hEach
      exact finalCharacterHost_initial hκ.le hW f hf j m hm
    rcases hCases with hSmall | hInit | hNon
    · apply fromInitial
      let U := PUnit.{u+1}
      refine ⟨U,(fun _ => X),(fun _ => inferInstance),(fun _ => inferInstance),
        (fun _ => inferInstance),(fun _ => inferInstance),(fun _ => hW),(fun _ => hSmall),
        (fun _ => MonoidHom.id X),?_⟩
      let u (x : X) : U → X := fun _ => x
      have hu : Continuous u := continuous_pi fun _ => continuous_id
      exact IsInducing.of_comp hu (continuous_apply (PUnit.unit : U))
        (show IsInducing ((fun y : U → X => y PUnit.unit) ∘ u) from IsInducing.id)
    · exact fromInitial hInit
    · exact finalCharacterHost_nonArchimedean hκ.le hW hNon

end InvariantsUniversality.ModelHistory
#print axioms InvariantsUniversality.ModelHistory.smallerCharacter_final_exists

