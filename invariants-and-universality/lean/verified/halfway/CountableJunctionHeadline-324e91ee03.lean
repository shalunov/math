module
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Composition.MeasureComp

public import PrintedJunctionQuotaEntropy
public import Mathlib.Order.OrderIsoNat
import all PrintedJunctionQuotaEntropy
import all SharpRepairFrontierMaps
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

public section
section


open MeasureTheory Set Function Finset Preorder MeasurableSpace ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
abbrev Head (X : ℕ → Type*) (a : ℕ) := ∀ i : Finset.Iic a, X i

variable (κ : (n : ℕ) → Kernel (Head X n) (X (n+1))) [∀ n, IsMarkovKernel (κ n)]

noncomputable def tailExtend {a : ℕ} (ν : Measure (Head X a)) : Measure (∀ i, X i) :=
  Kernel.traj κ a ∘ₘ ν

theorem tailExtend_finiteHead {a : ℕ} (ν : Measure (Head X a)) (b : ℕ) :
    (tailExtend κ ν).map (frestrictLe b) = Kernel.partialTraj κ a b ∘ₘ ν := by
  rw [tailExtend, Measure.map_comp _ _ (measurable_frestrictLe b), Kernel.traj_map_frestrictLe]

theorem tailExtend_head_exact {a : ℕ} (ν : Measure (Head X a)) :
    (tailExtend κ ν).map (frestrictLe a) = ν := by
  rw [tailExtend_finiteHead, Kernel.partialTraj_self, Measure.id_comp]

theorem tailExtend_finiteHead_then_tail {a b : ℕ} (ν : Measure (Head X a)) (h : a ≤ b) :
    tailExtend κ ((tailExtend κ ν).map (frestrictLe b)) = tailExtend κ ν := by
  rw [tailExtend_finiteHead, tailExtend, Measure.comp_assoc, Kernel.traj_comp_partialTraj h]
  rfl

theorem tailExtend_finiteHead_next {a : ℕ} (ν : Measure (Head X a)) [IsFiniteMeasure ν]
    {n : ℕ} (h : a ≤ n) :
    ((tailExtend κ ν).map (frestrictLe n)) ⊗ₘ κ n =
      (tailExtend κ ν).map (fun x ↦ (frestrictLe n x, x (n+1))) := by
  let : IsFiniteMeasure (tailExtend κ ν) := by unfold tailExtend; infer_instance
  rw [Measure.compProd_eq_comp_prod, tailExtend, Measure.map_comp _ _ (by fun_prop),
    Kernel.traj_map_frestrictLe, Measure.comp_assoc, Measure.map_comp _ _ (by fun_prop)]
  congr with x₀ : 1
  rw [Kernel.comp_apply, ← Measure.compProd_eq_comp_prod, Kernel.map_apply _ (by fun_prop),
    Kernel.partialTraj_compProd_eq_map_traj h]

theorem tailExtend_add {a : ℕ} (ν ρ : Measure (Head X a)) :
    tailExtend κ (ν+ρ) = tailExtend κ ν + tailExtend κ ρ :=
  Measure.comp_add

theorem tailExtend_smul {a : ℕ} (m : ℝ≥0∞) (ν : Measure (Head X a)) :
    tailExtend κ (m • ν) = m • tailExtend κ ν :=
  Measure.comp_smul m

theorem tailExtend_preserves_smallSets {a : ℕ} {ν ρ : Measure (Head X a)} (h : ν ≪ ρ) :
    tailExtend κ ν ≪ tailExtend κ ρ :=
  h.comp_right _

theorem tailExtend_mono {a : ℕ} {ν ρ : Measure (Head X a)} (h : ν ≤ ρ) :
    tailExtend κ ν ≤ tailExtend κ ρ := by
  apply Measure.le_iff.2
  intro A hA
  rw [tailExtend, tailExtend, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact lintegral_mono' h le_rfl

theorem tailExtend_preserves_head_restrict {a : ℕ} (ν : Measure (Head X a))
    (D : Set (Head X a)) (hD : MeasurableSet D) :
    tailExtend κ (ν.restrict D) = (tailExtend κ ν).restrict (frestrictLe a ⁻¹' D) := by
  have m := measurable_frestrictLe (X := X) a
  apply Measure.ext
  intro A hA
  rw [tailExtend, Measure.bind_apply hA (Kernel.aemeasurable _),
    Measure.restrict_apply hA, tailExtend,
    Measure.bind_apply (hA.inter (m hD)) (Kernel.aemeasurable _), ← lintegral_indicator hD]
  apply lintegral_congr
  intro x
  have hm : (Kernel.traj κ a x).map (frestrictLe a) = Measure.dirac x := by
    rw [Kernel.traj_map_frestrictLe_apply, Kernel.partialTraj_self, Kernel.id_apply]
  have hE : ∀ᵐ z ∂Kernel.traj κ a x, frestrictLe a z ∈ D ↔ x ∈ D := by
    by_cases h : x∈D
    · have hAE : ∀ᵐ y ∂(Kernel.traj κ a x).map (frestrictLe a), y∈D := by
        rw [hm]
        exact (ae_dirac_iff hD).2 h
      filter_upwards [ae_of_ae_map m.aemeasurable hAE] with z hz using iff_of_true hz h
    · have hAE : ∀ᵐ y ∂(Kernel.traj κ a x).map (frestrictLe a), y∈Dᶜ := by
        rw [hm]
        exact (ae_dirac_iff hD.compl).2 h
      filter_upwards [ae_of_ae_map m.aemeasurable hAE] with z hz using iff_of_false hz h
  by_cases hx : x∈D
  · rw [indicator_of_mem hx]
    apply measure_congr
    filter_upwards [hE] with z hz
    exact propext ⟨fun h ↦ ⟨h,hz.2 hx⟩,fun h ↦ h.1⟩
  · rw [indicator_of_notMem hx]
    apply Eq.symm
    rw [← measure_empty (μ := Kernel.traj κ a x)]
    apply measure_congr
    filter_upwards [hE] with z hz
    exact propext ⟨fun hz' ↦ (hx (hz.1 hz'.2)).elim,fun he ↦ (notMem_empty _ he).elim⟩

#print axioms tailExtend_head_exact
#print axioms tailExtend_finiteHead_then_tail
#print axioms tailExtend_finiteHead_next
#print axioms tailExtend_preserves_head_restrict

end InvariantsUniversality.Transport.CountableJunction


open MeasureTheory Set Function Finset Preorder MeasurableSpace ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

structure SeparatorReadouts (X S : ℕ → Type*) [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (S i)] where
  parent : (n : ℕ) → Finset.Iic n
  fromParent : (n : ℕ) → X (parent n) → S n
  fromChild : (n : ℕ) → X (n+1) → S n
  parentMeasurable : ∀ n, Measurable (fromParent n)
  childMeasurable : ∀ n, Measurable (fromChild n)

variable {X S : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, MeasurableSpace (S i)]
variable (R : SeparatorReadouts X S)

def SeparatorReadouts.readHead (n : ℕ) (x : Head X n) : S n :=
  R.fromParent n (x (R.parent n))

theorem SeparatorReadouts.measurable_readHead (n : ℕ) : Measurable (R.readHead n) :=
  (R.parentMeasurable n).comp (measurable_pi_apply _)

variable [∀ i, StandardBorelSpace (X i)] [∀ i, Nonempty (X i)]
variable (μ : (i : ℕ) → Measure (X i)) [∀ i, IsFiniteMeasure (μ i)]

noncomputable def SeparatorReadouts.localKernel (n : ℕ) : Kernel (S n) (X (n+1)) :=
  condDistrib id (R.fromChild n) (μ (n+1))

instance (n : ℕ) : IsMarkovKernel (R.localKernel μ n) := by
  unfold SeparatorReadouts.localKernel
  infer_instance

noncomputable def SeparatorReadouts.transition (n : ℕ) : Kernel (Head X n) (X (n+1)) :=
  (R.localKernel μ n).comap (R.readHead n) (R.measurable_readHead n)

instance (n : ℕ) : IsMarkovKernel (R.transition μ n) := by
  unfold SeparatorReadouts.transition
  infer_instance

theorem compProd_map_readout_left {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (ν : Measure A) [IsFiniteMeasure ν] (g : A → B) (mg : Measurable g)
    (η : Kernel B C) [IsMarkovKernel η] :
    (ν ⊗ₘ η.comap g mg).map (Prod.map g id) = ν.map g ⊗ₘ η := by
  apply Measure.ext
  intro D hD
  rw [Measure.map_apply (mg.prodMap measurable_id) hD,
    Measure.compProd_apply ((mg.prodMap measurable_id) hD), Measure.compProd_apply hD,
    MeasureTheory.lintegral_map _ mg]
  · rfl
  · exact (Kernel.measurable_kernel_prodMk_left hD : Measurable fun x : B ↦ η x (Prod.mk x ⁻¹' D))

/-- The actual conditional successor law on the parent separator and child clique,
not just its two marginal laws. -/
theorem edgeLaw_of_countable_tail {a n : ℕ} (han : a ≤ n)
    (ν : Measure (Head X a)) [IsFiniteMeasure ν]
    (hParent : (tailExtend (R.transition μ) ν).map (fun x ↦ x (R.parent n)) =
      μ (R.parent n))
    (hSep : (μ (R.parent n)).map (R.fromParent n) = (μ (n+1)).map (R.fromChild n)) :
    (tailExtend (R.transition μ) ν).map
      (fun x ↦ (R.fromParent n (x (R.parent n)), x (n+1))) =
      (μ (n+1)).map (fun x ↦ (R.fromChild n x,x)) := by
  let ρ := tailExtend (R.transition μ) ν
  let η := R.localKernel μ n
  let g := R.readHead n
  have hg := R.measurable_readHead n
  have m₀ : Measurable (fun x : (∀ i, X i) ↦ (frestrictLe n x,x (n+1))) := by fun_prop
  have h₀ : (ρ.map (frestrictLe n)).map g = (μ (n+1)).map (R.fromChild n) := by
    rw [Measure.map_map hg (measurable_frestrictLe n)]
    change ρ.map (R.fromParent n ∘ fun x ↦ x (R.parent n)) = _
    rw [← Measure.map_map (R.parentMeasurable n) (measurable_pi_apply _), hParent, hSep]
  let : IsFiniteMeasure ρ := by unfold ρ tailExtend; infer_instance
  calc
    _ = (ρ.map (fun x ↦ (frestrictLe n x,x (n+1)))).map (Prod.map g id) := by
      rw [Measure.map_map (hg.prodMap measurable_id) m₀]
      rfl
    _ = ((ρ.map (frestrictLe n)) ⊗ₘ η.comap g hg).map (Prod.map g id) := by
      exact congrArg (Measure.map (Prod.map g id))
        (tailExtend_finiteHead_next (R.transition μ) ν han).symm
    _ = ((ρ.map (frestrictLe n)).map g) ⊗ₘ η := compProd_map_readout_left _ g hg η
    _ = _ := by
      rw [h₀]
      exact compProd_map_condDistrib (R.childMeasurable n).aemeasurable measurable_id.aemeasurable

theorem cliqueLaw_of_countable_tail {a : ℕ} (ν : Measure (Head X a)) [IsFiniteMeasure ν]
    (hHead : ∀ i : Finset.Iic a, ν.map (fun x ↦ x i) = μ i)
    (hSep : ∀ n, (μ (R.parent n)).map (R.fromParent n) = (μ (n+1)).map (R.fromChild n)) :
    ∀ j, (tailExtend (R.transition μ) ν).map (fun x ↦ x j) = μ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases haj : j≤a
    · let i : Finset.Iic a := ⟨j,mem_Iic.2 haj⟩
      change (tailExtend (R.transition μ) ν).map ((fun x : Head X a ↦ x i) ∘ frestrictLe a) = _
      rw [← Measure.map_map (measurable_pi_apply i) (measurable_frestrictLe a),
        tailExtend_head_exact, hHead i]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      have hP := ih (R.parent n) (Nat.lt_succ_of_le (mem_Iic.1 (R.parent n).property))
      have h := edgeLaw_of_countable_tail R μ (by omega : a≤n) ν hP (hSep n)
      have mh : Measurable (fun x : (∀ i, X i) ↦
        (R.fromParent n (x (R.parent n)),x (n+1))) :=
        ((R.parentMeasurable n).comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _)
      have hh := congrArg (Measure.map Prod.snd) h
      have mc : Measurable (fun x : X (n+1) ↦ (R.fromChild n x,x)) :=
        (R.childMeasurable n).prodMk measurable_id
      rw [Measure.map_map measurable_snd mh, Measure.map_map measurable_snd mc] at hh
      exact hh.trans Measure.map_id

theorem coherent_of_countable_tail {a : ℕ} [∀ i, MeasurableEq (S i)]
    (ν : Measure (Head X a)) [IsFiniteMeasure ν]
    (hHead : ∀ i : Finset.Iic a, ν.map (fun x ↦ x i) = μ i)
    (hHeadCoherent : ∀ n (hn : n<a), ∀ᵐ x ∂ν,
      R.fromParent n (x ⟨R.parent n,mem_Iic.2
        ((mem_Iic.1 (R.parent n).property).trans (Nat.le_of_lt hn))⟩) =
      R.fromChild n (x ⟨n+1,mem_Iic.2 hn⟩))
    (hSep : ∀ n, (μ (R.parent n)).map (R.fromParent n) = (μ (n+1)).map (R.fromChild n)) :
    ∀ᵐ x ∂tailExtend (R.transition μ) ν, ∀ n,
      R.fromParent n (x (R.parent n)) = R.fromChild n (x (n+1)) := by
  rw [ae_all_iff]
  intro n
  by_cases hna : n<a
  · have h := hHeadCoherent n hna
    rw [← tailExtend_head_exact (R.transition μ) ν] at h
    exact ae_of_ae_map (measurable_frestrictLe a).aemeasurable h
  · have hP := cliqueLaw_of_countable_tail R μ ν hHead hSep (R.parent n)
    have h := edgeLaw_of_countable_tail R μ (Nat.le_of_not_gt hna) ν hP (hSep n)
    have mg : Measurable (fun x : (∀ i, X i) ↦
      (R.fromParent n (x (R.parent n)),x (n+1))) :=
        ((R.parentMeasurable n).comp (measurable_pi_apply _)).prodMk (measurable_pi_apply _)
    have mf : Measurable (fun x : X (n+1) ↦ (R.fromChild n x,x)) :=
      (R.childMeasurable n).prodMk measurable_id
    have mD : MeasurableSet {z : S n × X (n+1) | z.1 = R.fromChild n z.2} :=
      measurableSet_eq_fun measurable_fst ((R.childMeasurable n).comp measurable_snd)
    have hm : ∀ᵐ z ∂(μ (n+1)).map (fun x ↦ (R.fromChild n x,x)),
      z ∈ {z : S n × X (n+1) | z.1 = R.fromChild n z.2} :=
      (ae_map_iff mf.aemeasurable mD).2 (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [← h] at hm
    exact ae_of_ae_map mg.aemeasurable hm

#print axioms edgeLaw_of_countable_tail
#print axioms cliqueLaw_of_countable_tail
#print axioms coherent_of_countable_tail

end InvariantsUniversality.Transport.CountableJunction


open MeasureTheory Set Function Finset Preorder MeasurableSpace ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {V : Type*} {X : V → Type*}

structure CoordinateTree (V : Type*) where
  C : ℕ → Set V
  parent : (n : ℕ) → Finset.Iic n
  cover : ∀ v, ∃ n, v ∈ C n
  overlap : ∀ {n i v}, i ≤ n → v ∈ C i → v ∈ C (n+1) → v ∈ C (parent n)

variable (T : CoordinateTree V)

def CoordinateTree.headSet (n : ℕ) : Set V := ⋃ i : Finset.Iic n, T.C i

theorem CoordinateTree.clique_subset_head {n : ℕ} (i : Finset.Iic n) :
    T.C i ⊆ T.headSet n :=
  Set.subset_iUnion (fun j : Finset.Iic n ↦ T.C j) i

noncomputable def CoordinateTree.firstIndex (v : V) : ℕ := by
  classical exact Nat.find (T.cover v)

theorem CoordinateTree.firstIndex_mem (v : V) : v ∈ T.C (T.firstIndex v) := by
  classical exact Nat.find_spec (T.cover v)

theorem CoordinateTree.firstIndex_le {v : V} {n : ℕ} (hn : v ∈ T.C n) :
    T.firstIndex v ≤ n := by
  classical exact Nat.find_min' (T.cover v) hn

theorem CoordinateTree.firstIndex_le_head {v : V} {n : ℕ} (hn : v ∈ T.headSet n) :
    T.firstIndex v ≤ n := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hn
  exact (T.firstIndex_le hi).trans (mem_Iic.1 i.property)

def CoordinateTree.separator (n : ℕ) : Set V := T.C (T.parent n) ∩ T.C (n+1)

abbrev CoordinateTree.Clique (n : ℕ) := CoordinateRecord (T.C n) X
abbrev CoordinateTree.HeadRecord (n : ℕ) := CoordinateRecord (T.headSet n) X

def CoordinateTree.cliqueTape (z : ∀ v,X v) : ∀ j, T.Clique (X := X) j := fun j ↦ staticCliqueRead T.C j z

def CoordinateTree.headProjection (n : ℕ) (z : ∀ v,X v) : T.HeadRecord (X := X) n :=
  fun v ↦ z v.1

def CoordinateTree.encodeHead (n : ℕ) (z : T.HeadRecord (X := X) n) : Head (T.Clique (X := X)) n :=
  fun i ↦ restrictRecord (T.clique_subset_head i) z

noncomputable def CoordinateTree.decodeFull (x : ∀ j, T.Clique (X := X) j) : ∀ v,X v :=
  fun v ↦ x (T.firstIndex v) ⟨v,T.firstIndex_mem v⟩

noncomputable def CoordinateTree.decodeHead (n : ℕ) (x : Head (T.Clique (X := X)) n) :
    T.HeadRecord (X := X) n :=
  fun v ↦ x ⟨T.firstIndex v,mem_Iic.2 (T.firstIndex_le_head v.property)⟩
    ⟨v,T.firstIndex_mem v⟩

theorem CoordinateTree.decodeHead_encodeHead (n : ℕ) (x : T.HeadRecord (X := X) n) :
    T.decodeHead n (T.encodeHead n x) = x := by rfl

theorem CoordinateTree.decodeHead_restrict (n : ℕ) (x : ∀ j,T.Clique (X := X) j) :
    T.decodeHead n (frestrictLe n x) = T.headProjection n (T.decodeFull x) := by rfl

variable [∀ v, MeasurableSpace (X v)]

def CoordinateTree.separatorReads :
    SeparatorReadouts (T.Clique (X := X)) (fun n ↦ CoordinateRecord (T.separator n) X) where
  parent := T.parent
  fromParent := fun _ ↦ restrictRecord inter_subset_left
  fromChild := fun _ ↦ restrictRecord inter_subset_right
  parentMeasurable := fun _ ↦ measurable_restrictRecord inter_subset_left
  childMeasurable := fun _ ↦ measurable_restrictRecord inter_subset_right

theorem CoordinateTree.measurable_cliqueTape : Measurable (T.cliqueTape (X := X)) :=
  measurable_pi_iff.2 (measurable_staticCliqueRead T.C)

theorem CoordinateTree.measurable_headProjection (n : ℕ) :
    Measurable (T.headProjection (X := X) n) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1

theorem CoordinateTree.measurable_encodeHead (n : ℕ) :
    Measurable (T.encodeHead (X := X) n) :=
  measurable_pi_iff.2 fun i ↦ measurable_restrictRecord (T.clique_subset_head i)

theorem CoordinateTree.measurable_decodeHead (n : ℕ) :
    Measurable (T.decodeHead (X := X) n) :=
  measurable_pi_iff.2 fun _i ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)

theorem CoordinateTree.measurable_decodeFull :
    Measurable (T.decodeFull (X := X)) :=
  measurable_pi_iff.2 fun _i ↦ (measurable_pi_apply _).comp (measurable_pi_apply _)

def CoordinateTree.Coherent (x : ∀ j,T.Clique (X := X) j) : Prop :=
  ∀ n, T.separatorReads.fromParent n (x (T.parent n)) =
    T.separatorReads.fromChild n (x (n+1))

theorem CoordinateTree.encoded_is_coherent (z : ∀ v,X v) :
    T.Coherent (T.cliqueTape z) := fun _ ↦ rfl

omit [∀ v, MeasurableSpace (X v)] in
theorem CoordinateTree.decodeFull_cliqueTape (z : ∀ v,X v) :
    T.decodeFull (T.cliqueTape z) = z := by rfl

theorem CoordinateTree.cliqueTape_decodeFull {x : ∀ j,T.Clique (X := X) j}
    (hx : T.Coherent x) : T.cliqueTape (T.decodeFull x) = x := by
  have h : ∀ j (v : T.C j), T.decodeFull x v = x j v := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro v
      by_cases hEq : T.firstIndex v = j
      · unfold CoordinateTree.decodeFull
        generalize T.firstIndex_mem v = hv
        revert hv
        rw [hEq]
        intro hv
        rfl
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (by have p := T.firstIndex_le v.property; omega : j≠0)
        have hlt : T.firstIndex v ≤ n := by
          have p := T.firstIndex_le v.property
          omega
        have hv : v.1 ∈ T.C (T.parent n) := T.overlap hlt (T.firstIndex_mem v) v.property
        have hp : (T.parent n : ℕ) < n+1 := Nat.lt_succ_of_le (mem_Iic.1 (T.parent n).property)
        exact (ih _ hp ⟨v.1,hv⟩).trans
          (congrFun (hx n) ⟨v.1,hv,v.property⟩)
  funext j v
  exact h j v

omit [∀ v, MeasurableSpace (X v)] in
theorem CoordinateTree.encodeHead_headProjection (n : ℕ) (x : ∀ v, X v) :
    T.encodeHead n (T.headProjection n x) = frestrictLe n (T.cliqueTape x) := by rfl

theorem CoordinateTree.encodeHead_decodeHead_of_coherent
    (n : ℕ) {x : ∀ j, T.Clique (X := X) j} (hx : T.Coherent x) :
    T.encodeHead n (T.decodeHead n (frestrictLe n x)) = frestrictLe n x := by
  rw [T.decodeHead_restrict, T.encodeHead_headProjection, T.cliqueTape_decodeFull hx]

#print axioms CoordinateTree.cliqueTape_decodeFull
#print axioms CoordinateTree.encodeHead_decodeHead_of_coherent

end InvariantsUniversality.Transport.CountableJunction


open Set Function Finset
namespace InvariantsUniversality.Transport.CountableJunction

structure HeadExhaustion (I : Type*) where
  head : ℕ → Finset I
  mono : Monotone head
  covers : ∀ i, ∃ n, i∈head n

variable {I : Type*} (H : HeadExhaustion I)

noncomputable def HeadExhaustion.stage (i : I) : ℕ := by
  classical exact Nat.find (H.covers i)

theorem HeadExhaustion.mem_head_iff (i : I) (n : ℕ) :
    i ∈ H.head n ↔ H.stage i ≤ n := by
  classical
  exact ⟨fun h ↦ Nat.find_min' (H.covers i) h,
     fun h ↦ H.mono h (Nat.find_spec (H.covers i))⟩

section Ordered

variable [Encodable I] (depth : I → ℕ)

def HeadExhaustion.blockWidth (n : ℕ) : ℕ :=
  (H.head n).sup (fun i ↦ max (depth i) (Encodable.encode i)) + 1

theorem HeadExhaustion.insideWidth {n : ℕ} {i : I} (hi : i∈H.head n) :
    depth i < H.blockWidth depth n ∧ Encodable.encode i < H.blockWidth depth n := by
  have h : max (depth i) (Encodable.encode i) ≤
      (H.head n).sup (fun i ↦ max (depth i) (Encodable.encode i)) := Finset.le_sup (f := fun i ↦ max (depth i) (Encodable.encode i)) hi
  have h₁ := le_max_left (depth i) (Encodable.encode i)
  have h₂ := le_max_right (depth i) (Encodable.encode i)
  dsimp [HeadExhaustion.blockWidth]
  omega

private def offsets (width : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => offsets width n + (width n)^2

def HeadExhaustion.blockOffset : ℕ → ℕ := offsets (H.blockWidth depth)

theorem HeadExhaustion.blockOffset_mono : Monotone (H.blockOffset depth) := by
  apply monotone_nat_of_le_succ
  intro n
  change H.blockOffset depth n ≤ H.blockOffset depth n + (H.blockWidth depth n)^2
  exact Nat.le_add_right _ _

noncomputable def HeadExhaustion.rank (i : I) : ℕ :=
  H.blockOffset depth (H.stage i) +
    (depth i * H.blockWidth depth (H.stage i) + Encodable.encode i)

theorem HeadExhaustion.rank_lt_blockEnd (i : I) :
    H.rank depth i < H.blockOffset depth (H.stage i+1) := by
  have h := H.insideWidth depth ((H.mem_head_iff i (H.stage i)).2 le_rfl)
  simp only [HeadExhaustion.rank, HeadExhaustion.blockOffset, offsets]
  apply Nat.add_lt_add_left
  have e : depth i * H.blockWidth depth (H.stage i) + H.blockWidth depth (H.stage i) =
      (depth i + 1) * H.blockWidth depth (H.stage i) := by rw [Nat.add_mul,one_mul]
  calc
    _ < depth i * H.blockWidth depth (H.stage i) + H.blockWidth depth (H.stage i) :=
      Nat.add_lt_add_left h.2 _
    _ = _ := e
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_right _ h.1

theorem HeadExhaustion.rank_lt_of_stage {i j : I} (h : H.stage i < H.stage j) :
    H.rank depth i < H.rank depth j :=
  (H.rank_lt_blockEnd depth i).trans_le
    ((H.blockOffset_mono depth h).trans (Nat.le_add_right _ _))

theorem HeadExhaustion.rank_lt_of_stage_eq_depth_lt {i j : I}
    (h : H.stage i = H.stage j) (hd : depth i < depth j) :
    H.rank depth i < H.rank depth j := by
  have h₁ := (H.insideWidth depth ((H.mem_head_iff i (H.stage i)).2 le_rfl)).2
  unfold HeadExhaustion.rank
  rw [← h]
  apply Nat.add_lt_add_left
  calc
    _ < depth i * H.blockWidth depth (H.stage i) + H.blockWidth depth (H.stage i) :=
      Nat.add_lt_add_left h₁ _
    _ = (depth i+1)*H.blockWidth depth (H.stage i) := by rw [Nat.add_mul, one_mul]
    _ ≤ depth j*H.blockWidth depth (H.stage i) := Nat.mul_le_mul_right _ hd
    _ ≤ _ := Nat.le_add_right _ _

theorem HeadExhaustion.stage_le_of_rank {i j : I}
    (h : H.rank depth i ≤ H.rank depth j) : H.stage i ≤ H.stage j :=
  le_of_not_gt fun hn ↦ (not_lt_of_ge h) (H.rank_lt_of_stage depth hn)

theorem HeadExhaustion.depth_le_of_rank_eq_stage {i j : I}
    (h : H.rank depth i ≤ H.rank depth j) (hs : H.stage i = H.stage j) :
    depth i ≤ depth j :=
  le_of_not_gt fun hn ↦ (not_lt_of_ge h) (H.rank_lt_of_stage_eq_depth_lt depth hs.symm hn)

theorem HeadExhaustion.rank_injective : Injective (H.rank depth) := by
  intro i j h
  have hs := le_antisymm (H.stage_le_of_rank depth h.le) (H.stage_le_of_rank depth h.ge)
  have hd := le_antisymm (H.depth_le_of_rank_eq_stage depth h.le hs)
    (H.depth_le_of_rank_eq_stage depth h.ge hs.symm)
  apply Encodable.encode_injective
  unfold HeadExhaustion.rank at h
  rw [hs,hd] at h
  omega

variable [Infinite I]

noncomputable def HeadExhaustion.sorted : ℕ ≃ I := by
  let f := H.rank depth
  letI : Infinite (Set.range f) := (Set.infinite_range_of_injective (H.rank_injective depth)).to_subtype
  exact (Nat.Subtype.orderIsoOfNat (Set.range f)).toEquiv.trans
    (Equiv.ofInjective f (H.rank_injective depth)).symm

theorem HeadExhaustion.sorted_rank : StrictMono (H.rank depth ∘ H.sorted depth) := by
  classical
  let f := H.rank depth
  let : Infinite (Set.range f) := (Set.infinite_range_of_injective (H.rank_injective depth)).to_subtype
  let e := Nat.Subtype.orderIsoOfNat (Set.range f)
  have h (n : ℕ) : H.rank depth (H.sorted depth n) = (e n).1 := by
    change f ((Equiv.ofInjective f (H.rank_injective depth)).symm (e n)) = (e n).1
    exact congrArg Subtype.val ((Equiv.ofInjective f (H.rank_injective depth)).apply_symm_apply (e n))
  intro a b hab
  change H.rank depth (H.sorted depth a) < H.rank depth (H.sorted depth b)
  rw [h,h]
  exact e.strictMono hab

theorem HeadExhaustion.sorted_head (n : ℕ) (hNonempty : (H.head n).Nonempty) :
    ∃ a : ℕ, ∀ j, H.sorted depth j ∈ H.head n ↔ j ≤ a := by
  let L := (H.head n).map (H.sorted depth).symm.toEmbedding
  have hL : L.Nonempty := hNonempty.map
  let a := L.max' hL
  have ha : a ∈ L := Finset.max'_mem _ _
  have memL (j : ℕ) : j ∈ L ↔ H.sorted depth j∈H.head n := by
    simp [L]
  refine ⟨a,fun j ↦ ⟨fun hj ↦ Finset.le_max' L _ ((memL j).2 hj),fun hj ↦ ?_⟩⟩
  have r : H.rank depth (H.sorted depth j) ≤ H.rank depth (H.sorted depth a) :=
    (H.sorted_rank depth).monotone hj
  exact (H.mem_head_iff _ n).2
    ((H.stage_le_of_rank depth r).trans ((H.mem_head_iff _ n).1 ((memL a).1 ha)))

#print axioms HeadExhaustion.sorted_head

end Ordered

end InvariantsUniversality.Transport.CountableJunction


open Set Function Finset
open InvariantsUniversality.Transport.JunctionGeometry
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I}

theorem closer_neighbor_in_connected_head (hG : G.IsTree) {D : Set I}
    (hD : (G.induce D).Preconnected) {root parent child : I}
    (hr : root ∈ D) (hc : child ∈ D) (hA : G.Adj parent child)
    (hDist : G.dist root parent+1 = G.dist root child) :
    parent ∈ D := by
  obtain ⟨p,hp⟩ := hG.connected.exists_walk_length_eq_dist root parent
  have hlen : (p.concat hA).length = G.dist root child := by
    rw [SimpleGraph.Walk.length_concat,hp,hDist]
  exact induced_connected_tree_path_stays hG.isAcyclic hD hr hc
    (p.concat hA) ((p.concat hA).isPath_of_length_eq_dist hlen) parent
    (p.support_subset_support_concat hA p.end_mem_support)

theorem intersection_parent_of_earlier_connected_head (hG : G.IsTree)
    {root parent child other : I} (hA : G.Adj parent child)
    (hDist : G.dist root parent+1 = G.dist root child)
    {D : Set I} (hD : (G.induce D).Preconnected) (hr : root ∈ D)
    (ho : other ∈ D) (hc : child ∉ D)
    (C : I → Set V) (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    {d : V} (hd : d∈C child) (he : d∈C other) :
    d∈C parent := by
  have hne : child≠other := fun e ↦ hc (e ▸ ho)
  obtain ⟨p,hp,_⟩ := (hG.connected child other).exists_path_of_dist
  have hAdj : G.Adj child p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne)
  have eq : p.snd = parent := by
    obtain h | h := hG.dist_eq_dist_add_one_of_adj root hAdj
    · exact unique_tree_closer_neighbor hG root child hAdj.symm hA h.symm hDist
    · exfalso
      have heq := tree_path_strict_away hG root p hp h p.length le_rfl
      rw [p.getVert_length] at heq
      obtain ⟨q,hq⟩ := hG.connected.exists_walk_length_eq_dist root child
      have hb : (q.append p).length = G.dist root other := by
        rw [SimpleGraph.Walk.length_append,hq,← heq]
      exact hc (induced_connected_tree_path_stays hG.isAcyclic hD hr ho
        (q.append p) ((q.append p).isPath_of_length_eq_dist hb) child
        (q.support_subset_support_append_left p q.end_mem_support))
  rw [← eq]
  exact induced_connected_tree_path_stays hG.isAcyclic (hRI d) hd he p hp _
    (p.getVert_mem_support 1)

structure EnumeratedJunction (G : SimpleGraph I) (C : I → Set V) (root : I)
    (H : HeadExhaustion I) where
  e : ℕ ≃ I
  T : CoordinateTree V
  root_eq : e 0 = root
  clique_eq : ∀ j, T.C j = C (e j)
  parent_adj : ∀ n, G.Adj (e (T.parent n)) (e (n+1))
  parent_depth : ∀ n, G.dist root (e (T.parent n))+1 = G.dist root (e (n+1))
  head_exact : ∀ n, ∃ a, ∀ j, e j ∈ H.head n ↔ j ≤ a

theorem enumerate_countable_junction [Countable I] [Infinite I] (hG : G.IsTree)
    (C : I → Set V) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ v, ∃ i, v∈C i) (root : I) (H : HeadExhaustion I)
    (hRoot : ∀ n, root∈H.head n)
    (hConn : ∀ n, (G.induce (H.head n : Set I)).Preconnected) :
    Nonempty (EnumeratedJunction G C root H) := by
  classical
  let _ : Encodable I := Encodable.ofCountable I
  let depth := G.dist root
  let e := H.sorted depth
  have hRank : StrictMono (H.rank depth ∘ e) := H.sorted_rank depth
  have stage_root : H.stage root = 0 :=
    Nat.eq_zero_of_le_zero ((H.mem_head_iff _ _).1 (hRoot 0))
  have eRoot : e 0 = root := by
    have hle : H.rank depth (e 0) ≤ H.rank depth root := by
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hRank.monotone (Nat.zero_le (e.symm root))
    have hs : H.stage (e 0) = H.stage root :=
      Nat.eq_zero_of_le_zero ((H.stage_le_of_rank depth hle).trans_eq stage_root) |>.trans stage_root.symm
    have hzero := H.depth_le_of_rank_eq_stage depth hle hs
    have he : G.dist root (e 0) = 0 :=
      Nat.eq_zero_of_le_zero (hzero.trans_eq G.dist_self)
    exact (hG.connected.dist_eq_zero_iff.1 he).symm
  have hExist (n : ℕ) : ∃ p : Finset.Iic n,
      G.Adj (e p) (e (n+1)) ∧ G.dist root (e p)+1 = G.dist root (e (n+1)) := by
    have hne : root ≠ e (n+1) := fun he ↦ by
      have t := e.injective (eRoot.trans he)
      omega
    obtain ⟨p,hA,hDist⟩ := existence_tree_closer_neighbor hG hne
    have hMem : p∈H.head (H.stage (e (n+1))) :=
      closer_neighbor_in_connected_head hG (hConn _) (hRoot _)
        ((H.mem_head_iff _ _).2 le_rfl) hA hDist
    have hs := (H.mem_head_iff _ _).1 hMem
    have hr : H.rank depth p < H.rank depth (e (n+1)) := by
      rcases lt_or_eq_of_le hs with h | h
      · exact H.rank_lt_of_stage depth h
      · exact H.rank_lt_of_stage_eq_depth_lt depth h (by dsimp [depth]; omega)
    have hlo : e.symm p < n+1 := by
      apply hRank.lt_iff_lt.1
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hr
    exact ⟨⟨e.symm p,mem_Iic.2 (by omega)⟩, by simpa only [Equiv.apply_symm_apply] using And.intro hA hDist⟩
  let parent := fun n ↦ Classical.choose (hExist n)
  have hParent (n : ℕ) : G.Adj (e (parent n)) (e (n+1)) ∧
      G.dist root (e (parent n))+1 = G.dist root (e (n+1)) := Classical.choose_spec (hExist n)
  let T : CoordinateTree V := {
    C := fun j ↦ C (e j)
    parent := parent
    cover := fun v ↦ by
      obtain ⟨j,hj⟩ := cov v
      exact ⟨e.symm j, by simpa only [Equiv.apply_symm_apply]⟩
    overlap := by
      intro n i v hin hi hn
      have hir : H.rank depth (e i) ≤ H.rank depth (e (n+1)) := hRank.monotone (by omega)
      have hs := H.stage_le_of_rank depth hir
      rcases lt_or_eq_of_le hs with hs | hs
      · have hmem : e i∈H.head (H.stage (e i)) := (H.mem_head_iff _ _).2 le_rfl
        have hnot : e (n+1)∉H.head (H.stage (e i)) :=
          fun h ↦ (not_le_of_gt hs) ((H.mem_head_iff _ _).1 h)
        exact intersection_parent_of_earlier_connected_head hG (hParent n).1 (hParent n).2
          (hConn _) (hRoot _) hmem hnot C hRI hn hi
      · have hd := H.depth_le_of_rank_eq_stage depth hir hs
        let D : Set I := {e i}
        have hne : e (n+1) ∉ D := fun h ↦ by
          have t := e.injective (Set.mem_singleton_iff.1 h)
          omega
        have hD (j : I) (hj : j ∈ D) : G.dist root j ≤ G.dist root (e (n+1)) := by
          have eq := Set.mem_singleton_iff.1 hj
          exact eq.symm ▸ hd
        exact tree_runningIntersection_earlier_overlap hG C hRI root (e (n+1))
          (e (parent n)) (hParent n).1 (hParent n).2 hne hD
          ⟨Set.mem_iUnion.2 ⟨e i, Set.mem_iUnion.2 ⟨Set.mem_singleton _,hi⟩⟩,hn⟩
  }
  exact ⟨⟨e,T,eRoot,fun _ ↦ rfl,fun n ↦ (hParent n).1,fun n ↦ (hParent n).2,
    fun n ↦ H.sorted_head depth n ⟨root,hRoot n⟩⟩⟩

#print axioms enumerate_countable_junction

end InvariantsUniversality.Transport.CountableJunction


open Set Function
open InvariantsUniversality.Transport.JunctionGeometry
namespace InvariantsUniversality.Transport.CountableJunction

variable {I : Type*} {G : SimpleGraph I}

theorem induced_tree_dist_eq (hG : G.IsTree) {A : Set I}
    (hA : (G.induce A).Preconnected) (x y : A) :
    (G.induce A).dist x y = G.dist x.1 y.1 := by
  obtain ⟨p,hp,hlen⟩ := (hG.connected x.1 y.1).exists_path_of_dist
  have hstay := induced_connected_tree_path_stays hG.isAcyclic hA x.property y.property p hp
  let q := p.induce A hstay
  have h₁ := (G.induce A).dist_le q
  have he : q.length = p.length := by
    have eq := congrArg SimpleGraph.Walk.length (p.map_induce hstay)
    rwa [SimpleGraph.Walk.length_map] at eq
  have h₁' : (G.induce A).dist x y ≤ G.dist x.1 y.1 := h₁.trans_eq (he.trans hlen)
  obtain ⟨r,_,hr⟩ := (hA x y).exists_path_of_dist
  have h₂ := G.dist_le (r.map (SimpleGraph.Embedding.induce (G := G) A).toHom)
  rw [SimpleGraph.Walk.length_map,hr] at h₂
  exact le_antisymm h₁' h₂

theorem junctionCutSide_induced_iff (hG : G.IsTree) {A : Set I}
    (hA : (G.induce A).Connected) (x u v : A) (h : (G.induce A).Adj u v) :
    x∈junctionCutSide (G.induce A) u v ↔ x.val∈junctionCutSide G u.val v.val := by
  let htree : (G.induce A).IsTree := ⟨hA,hG.isAcyclic.induce A⟩
  rw [root_on_cut_final_side_iff htree x h,root_on_cut_final_side_iff hG x.val (show G.Adj u.val v.val from h),
    induced_tree_dist_eq hG hA.preconnected x u,induced_tree_dist_eq hG hA.preconnected x v]

/-- Projection of any vertex onto an actual finite connected head preserves
all internal cut choices at the same vertex, simultaneously. -/
theorem project_finite_head_same_cut (hG : G.IsTree) {A : Finset I}
    (hA : (G.induce (A : Set I)).Connected) (x : I) :
    ∃ y : (A : Set I), ∀ u v : (A : Set I), (G.induce (A : Set I)).Adj u v →
      (y.val∈junctionCutSide G u.val v.val ↔ x∈junctionCutSide G u.val v.val) := by
  classical
  obtain ⟨r⟩ := hA.nonempty
  obtain ⟨m,hm,hmin⟩ := A.exists_min_image (G.dist x) ⟨r.1,r.property⟩
  refine ⟨⟨m,hm⟩,fun u v huv ↦ ?_⟩
  change m∈junctionCutSide G u.val v.val ↔ x∈junctionCutSide G u.val v.val
  have forward (a b : (A : Set I)) (_ha : (G.induce (A : Set I)).Adj a b)
      (hx : x∈junctionCutSide G a.val b.val) :
      m∈junctionCutSide G a.val b.val := by
    obtain ⟨p,hp,_⟩ := (hG.connected x b.val).exists_path_of_dist
    have hmp := tree_subtree_closest_on_root_path hG x hA.preconnected
      (show m∈(A : Set I) from hm) b.property
      (fun j hj ↦ hmin j hj) p hp
    exact induced_connected_tree_path_stays hG.isAcyclic
      (junctionCutSide_connected (G := G) a.val b.val).preconnected
      hx (junctionCutSide_contains_final a.val b.val) p hp m hmp
  refine ⟨fun hy ↦ ?_,forward u v huv⟩
  by_contra hn
  have hx : x∈junctionCutSide G v.val u.val := by
    rw [← junctionCutSide_complement hG (show G.Adj u.val v.val from huv)]
    exact hn
  have h := forward v u huv.symm hx
  rw [← junctionCutSide_complement hG (show G.Adj u.val v.val from huv)] at h
  exact h hy

theorem disjoint_head_cuts_disjoint_global (hG : G.IsTree) {A : Finset I}
    (hA : (G.induce (A : Set I)).Connected)
    (u v a b : (A : Set I)) (huv : (G.induce (A : Set I)).Adj u v)
    (hab : (G.induce (A : Set I)).Adj a b)
    (hD : Disjoint (junctionCutSide (G.induce (A : Set I)) u v)
      (junctionCutSide (G.induce (A : Set I)) a b)) :
    Disjoint (junctionCutSide G u.val v.val) (junctionCutSide G a.val b.val) := by
  rw [Set.disjoint_left]
  intro x hx h'x
  obtain ⟨y,hy⟩ := project_finite_head_same_cut hG hA x
  exact Set.disjoint_left.mp hD
    ((junctionCutSide_induced_iff hG hA y u v huv).2 ((hy u v huv).2 hx))
    ((junctionCutSide_induced_iff hG hA y a b hab).2 ((hy a b hab).2 h'x))

/-- A connected head that meets both cut sides must contain every
boundary endpoint of these two disjoint outward branches. -/
theorem two_cut_edges_inside_head (hG : G.IsTree) {A : Set I}
    (hA : (G.induce A).Preconnected) {u v a b : I}
    (huv : G.Adj u v) (hab : G.Adj a b)
    (hD : Disjoint (junctionCutSide G u v) (junctionCutSide G a b))
    (hx : (A∩junctionCutSide G u v).Nonempty)
    (hy : (A∩junctionCutSide G a b).Nonempty) :
    u∈A ∧ v∈A ∧ a∈A ∧ b∈A := by
  obtain ⟨x,hx,hL⟩ := hx
  obtain ⟨y,hy,hR⟩ := hy
  obtain ⟨p,hp,_⟩ := (hG.connected x y).exists_path_of_dist
  have hstay := induced_connected_tree_path_stays hG.isAcyclic hA hx hy p hp
  have cross {c d : I} (_had : G.Adj c d) (hC : x∈junctionCutSide G c d)
      (hE : y∉junctionCutSide G c d) : c∈A ∧ d∈A := by
    have hn : ¬ (G.deleteEdges {s(c,d)}).Reachable x y := fun hr ↦
      hE ((show (G.deleteEdges {s(c,d)}).Reachable d x from hC).trans hr)
    have hs := p.mem_edges_of_not_reachable_deleteEdges hn
    have h₁ := p.fst_mem_support_of_mem_edges hs
    have h₂ := p.snd_mem_support_of_mem_edges hs
    exact ⟨hstay _ h₁,hstay _ h₂⟩
  have h₁ := cross huv hL (fun h ↦ Set.disjoint_left.mp hD h hR)
  have hx' : x∈junctionCutSide G b a := by
    rw [← junctionCutSide_complement hG hab]
    exact fun h ↦ Set.disjoint_left.mp hD hL h
  have hy' : y∉junctionCutSide G b a := junctionCutSide_complement hG hab ▸ fun h ↦ h hR
  have h₂ := cross hab.symm hx' hy'
  exact ⟨h₁.1,h₁.2,h₂.2,h₂.1⟩

#print axioms project_finite_head_same_cut
#print axioms disjoint_head_cuts_disjoint_global
#print axioms two_cut_edges_inside_head

end InvariantsUniversality.Transport.CountableJunction


open MeasureTheory Set Function
open InvariantsUniversality.Transport.JunctionGeometry
open scoped Classical ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

section Program
variable {A Ω : Type*} [MeasurableSpace Ω]

theorem state_program_eq_of_two_orders
    (K : A → Ω → Measure Ω) (R : A → A → Prop)
    (hComm : ∀ a b, ¬R a b → ¬R b a → ∀ P : Measure Ω,
      (P.bind (K a)).bind (K b) = (P.bind (K b)).bind (K a))
    {l m : List A} (hNo : l.Nodup) (hp : l.Perm m)
    (hL : l.Pairwise (fun a b ↦ ¬R b a)) (hM : m.Pairwise (fun a b ↦ ¬R b a)) :
    ∀ P : Measure Ω, runStateProgram K l P = runStateProgram K m P := by
  induction l generalizing m with
  | nil =>
    have hm : m=[] := hp.nil_eq.symm
    subst m
    intro P
    rfl
  | cons a l ih =>
    have ha : a∈m := hp.mem_iff.1 (List.mem_cons_self)
    obtain ⟨u,v,he⟩ := List.append_of_mem ha
    subst m
    have hOrder := (List.pairwise_cons.1 hL).1
    have hAcross := (List.pairwise_append.1 hM).2.2
    have hComm' (b : A) (hb : b∈u) (P : Measure Ω) :
        (P.bind (K a)).bind (K b) = (P.bind (K b)).bind (K a) := by
      have hb' : b∈a::l := hp.mem_iff.2 (List.mem_append_left _ hb)
      have hNe : b≠a := by
        intro eq
        subst b
        have hNo' : (u++a::v).Nodup := (List.Perm.nodup_iff hp).1 hNo
        exact (List.nodup_append.1 hNo').2.2 a hb a List.mem_cons_self rfl
      have hbl : b∈l := (List.mem_cons.1 hb').resolve_left hNe
      exact hComm a b (hAcross b hb a List.mem_cons_self) (hOrder b hbl) P
    have hp' : l.Perm (u++v) := List.Perm.cons_inv (hp.trans List.perm_middle)
    have hm : (u++v).Pairwise (fun a b ↦ ¬R b a) := by
      have hS : (u++v).Sublist (u++a::v) :=
        (List.Sublist.cons a (List.Sublist.refl v)).append_left _
      exact hM.sublist hS
    intro P
    rw [runStateProgram_cons,ih (List.nodup_cons.1 hNo).2 hp' (List.pairwise_cons.1 hL).2 hm]
    simp only [runStateProgram,List.foldl_append,List.foldl_cons]
    have eq := runStateProgram_slide_one K a u hComm' P
    exact congrArg (fun Q ↦ runStateProgram K v Q) eq

end Program

section Geometry
variable {I V : Type*} {G : SimpleGraph I}

theorem oriented_cut_child_on_root_path (hG : G.IsTree) {r u v x : I}
    (huv : G.Adj u v) (hOrder : G.dist r u<G.dist r v)
    (hx : x∈junctionCutSide G u v) (p : G.Walk r x) :
    v∈p.support := by
  have hr : r∉junctionCutSide G u v := fun h ↦
    (not_lt_of_gt hOrder) ((root_on_cut_final_side_iff hG r huv).1 h)
  have hn : ¬ (G.deleteEdges {s(u,v)}).Reachable r x := fun h ↦
    hr ((show (G.deleteEdges {s(u,v)}).Reachable v x from hx).trans h.symm)
  exact p.snd_mem_support_of_mem_edges (p.mem_edges_of_not_reachable_deleteEdges hn)

theorem oriented_cut_child_strict_ancestor (hG : G.IsTree) {r u v x : I}
    (huv : G.Adj u v) (hOrder : G.dist r u<G.dist r v)
    (hx : x∈junctionCutSide G u v) (hn : v≠x) :
    G.dist r v<G.dist r x := by
  obtain ⟨p,hp,hlen⟩ := (hG.connected r x).exists_path_of_dist
  have hv := oriented_cut_child_on_root_path hG huv hOrder hx p
  have hL : (p.takeUntil v hv).length = G.dist r v :=
    SimpleGraph.length_eq_dist_of_subwalk hlen (p.isSubwalk_takeUntil hv)
  have hLo := p.length_takeUntil_lt_length hv hn
  rwa [hL,hlen] at hLo

theorem oriented_cut_child_in_connected_head (hG : G.IsTree) {r u v x : I}
    (huv : G.Adj u v) (hOrder : G.dist r u<G.dist r v)
    (hx : x∈junctionCutSide G u v) {A : Set I}
    (hA : (G.induce A).Preconnected) (hr : r∈A) (hxa : x∈A) :
    v∈A := by
  obtain ⟨p,hp,_⟩ := (hG.connected r x).exists_path_of_dist
  exact induced_connected_tree_path_stays hG.isAcyclic hA hr hxa p hp v
    (oriented_cut_child_on_root_path hG huv hOrder hx p)

end Geometry


section ActualFiniteLaw
variable {I V : Type*} [Fintype I] [Countable V] {G : SimpleGraph I}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

/-- The finite Markov snapshot does not depend on the order in which
incomparable outward edges are processed. The comparison is of
literal physical states, including any unvisited default coordinates. -/
theorem finite_rooted_law_of_parent_first
    (hG : G.IsTree) (C : I → Set V)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) (default : ∀ v,X v)
    (r : I) (l : List (I×I)) (hl : l.Perm (rootEdgeList G r))
    (hL : l.Pairwise (fun a b ↦ a.2∉junctionCutSide G b.1 b.2)) :
    rootedProgramPrefixLaw C μ default r l = rootedJunctionPhysicalLaw G C μ default r := by
  let K (e : I×I) := actualSeparatorStateStep (Set.inter_subset_right : C e.1∩C e.2⊆C e.2) (μ e.2)
  let Rel (a b : I×I) := ¬G.Adj a.1 a.2 ∨ ¬G.Adj b.1 b.2 ∨ b.2∈junctionCutSide G a.1 a.2
  have hAdj (e : I×I) (h : e∈rootEdgeList G r) : G.Adj e.1 e.2 := (mem_rootEdgeList.1 h).1
  have hComm (a b : I×I) (h₁ : ¬ Rel a b) (h₂ : ¬ Rel b a) (P : Measure (∀ v,X v)) :
      (P.bind (K a)).bind (K b) = (P.bind (K b)).bind (K a) := by
    have ha₀ : G.Adj a.1 a.2 := not_not.1 fun h ↦ h₁ (Or.inl h)
    have hb₀ : G.Adj b.1 b.2 := not_not.1 fun h ↦ h₁ (Or.inr (Or.inl h))
    have ha := private_child_coordinate_not_on_opposite_edge_side hG C hRI ha₀
    have hb := private_child_coordinate_not_on_opposite_edge_side hG C hRI hb₀
    have hs₁ : C b.2 ⊆ coordinatesOfCliques C (junctionCutSide G a.1 a.2)ᶜ :=
      fun v hv ↦ mem_coordinatesOfCliques.2 ⟨b.2,fun h ↦ h₁ (Or.inr (Or.inr h)),hv⟩
    have hs₂ : C a.2 ⊆ coordinatesOfCliques C (junctionCutSide G b.1 b.2)ᶜ :=
      fun v hv ↦ mem_coordinatesOfCliques.2 ⟨a.2,fun h ↦ h₂ (Or.inr (Or.inr h)),hv⟩
    exact actual_state_steps_commute (μ a.2) (μ b.2) (ha.mono_right hs₁) (hb.mono_right hs₂) P
  have hOld : (rootEdgeList G r).Pairwise (fun a b ↦ ¬Rel b a) := by
    have hW : (rootEdgeList G r).Pairwise (fun a b ↦ rootEdgeRank G r a≤rootEdgeRank G r b ∧ a≠b) :=
      (rootEdgeList_pairwise G r).and (rootEdgeList_nodup G r)
    refine List.Pairwise.imp_of_mem ?_ hW
    intro a b ha hb hRank bad
    have eB := (mem_rootEdgeList.1 hb).2
    change G.dist r b.1 < G.dist r b.2 at eB
    rcases bad with bad | bad | bad
    · exact bad (hAdj b hb)
    · exact bad (hAdj a ha)
    have hLt : G.dist r a.2≤G.dist r b.2 := le_of_not_gt (fun h ↦
      (not_lt_of_ge hRank.1) (rootEdgeRank_lt_of_dist_lt h))
    by_cases he : b.2=a.2
    · have hv : b.2≠r := by
        intro eq
        rw [eq,SimpleGraph.dist_self] at eB
        exact (Nat.not_lt_zero _) eB
      obtain ⟨p,_,hp⟩ := rootEdgeList_contains_parent_once hG r hv
      have ha' : (a.1,b.2)∈rootEdgeList G r := by
        rw [he]
        exact ha
      have e : b.1=a.1 := (hp b.1 hb).trans (hp a.1 ha').symm
      exact hRank.2 (Prod.ext e he).symm
    · exact (not_lt_of_ge hLt) (oriented_cut_child_strict_ancestor hG (hAdj b hb) eB bad he)
  have hL' : l.Pairwise (fun a b ↦ ¬Rel b a) := by
    refine List.Pairwise.imp_of_mem ?_ hL
    intro a b ha hb h bad
    rcases bad with bad | bad | bad
    · exact bad (hAdj b (hl.mem_iff.1 hb))
    · exact bad (hAdj a (hl.mem_iff.1 ha))
    · exact h bad
  exact state_program_eq_of_two_orders K Rel hComm
    ((List.Perm.nodup_iff hl).2 (rootEdgeList_nodup G r)) hl hL' hOld (actualRootState default (μ r))

end ActualFiniteLaw

#print axioms finite_rooted_law_of_parent_first
#print axioms state_program_eq_of_two_orders
#print axioms oriented_cut_child_strict_ancestor

end InvariantsUniversality.Transport.CountableJunction


open Set Function
open InvariantsUniversality.Transport.JunctionGeometry
open scoped Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I} {C : I → Set V}
    {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

theorem EnumeratedJunction.has_ancestor_path (_hG : G.IsTree) (j : ℕ) :
    ∃ p : G.Walk r (E.e j), p.length=G.dist r (E.e j) ∧ ∀ z∈p.support, E.e.symm z≤j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j=0
    · subst j
      let p : G.Walk r (E.e 0) :=
        (SimpleGraph.Walk.nil : G.Walk r r).copy rfl E.root_eq.symm
      refine ⟨p,by simp [p,E.root_eq],fun z hz ↦ ?_⟩
      have e : z=r := by simpa [p] using hz
      exact (congrArg E.e.symm (e.trans E.root_eq.symm) |>.trans (E.e.symm_apply_apply 0)).le
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
      have hp₀ := Finset.mem_Iic.1 (E.T.parent n).property
      obtain ⟨p,hp,hs⟩ := ih _ (Nat.lt_succ_of_le hp₀)
      refine ⟨p.concat (E.parent_adj n),?_ ,?_⟩
      · rw [SimpleGraph.Walk.length_concat,hp,E.parent_depth n]
      · intro z hz
        rw [SimpleGraph.Walk.support_concat,List.mem_append,List.mem_singleton] at hz
        rcases hz with hz|he
        · exact (hs z hz).trans (hp₀.trans (Nat.le_succ _))
        · subst z
          rw [Equiv.symm_apply_apply]

noncomputable def EnumeratedJunction.vertexInHead {n a : ℕ}
    (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a)
    (j : ℕ) : (H.head n : Set I) :=
  if hj : j≤a then ⟨E.e j,(ha j).2 hj⟩ else ⟨r,hr⟩

theorem EnumeratedJunction.vertexInHead_value {n a : ℕ}
    (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a)
    {j : ℕ} (h : j≤a) : (E.vertexInHead hr ha j).val=E.e j := by
  simp only [EnumeratedJunction.vertexInHead,dite_eq_left h]

noncomputable def EnumeratedJunction.headEdge {n a : ℕ}
    (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a) (i : ℕ) :
    ↥(H.head n : Set I) × ↥(H.head n : Set I) :=
  (E.vertexInHead hr ha (E.T.parent i),E.vertexInHead hr ha (i+1))

theorem EnumeratedJunction.headEdges_are_rooted_order
    (hG : G.IsTree) {n a : ℕ}
    (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a)
    (hc : (G.induce (H.head n : Set I)).Connected) :
    let root : (H.head n : Set I) := ⟨r,hr⟩
    let l := (List.range a).map (E.headEdge hr ha)
    l.Perm (rootEdgeList (G.induce (H.head n : Set I)) root) ∧
      l.Pairwise (fun x y ↦ x.2∉junctionCutSide (G.induce (H.head n : Set I)) y.1 y.2) := by
  let g := G.induce (H.head n : Set I)
  let hTree : g.IsTree := ⟨hc,hG.isAcyclic.induce _⟩
  let root : (H.head n : Set I) := ⟨r,hr⟩
  let key := E.headEdge hr ha
  let l := (List.range a).map key
  have hPar (i : ℕ) (hi : i<a) : (key i).1.val=E.e (E.T.parent i) :=
    E.vertexInHead_value hr ha ((Finset.mem_Iic.1 (E.T.parent i).property).trans hi.le)
  have hChi (i : ℕ) (hi : i<a) : (key i).2.val=E.e (i+1) :=
    E.vertexInHead_value hr ha hi
  have hA (i : ℕ) (hi : i<a) : g.Adj (key i).1 (key i).2 := by
    change G.Adj (key i).1.val (key i).2.val
    rw [hPar i hi,hChi i hi]
    exact E.parent_adj i
  have hD (i : ℕ) (hi : i<a) : g.dist root (key i).1+1 = g.dist root (key i).2 := by
    rw [induced_tree_dist_eq hG hc.preconnected,induced_tree_dist_eq hG hc.preconnected,hPar i hi,hChi i hi]
    exact E.parent_depth i
  have hKey (i : ℕ) (hi : i<a) : key i∈rootEdgeList g root :=
    mem_rootEdgeList.2 ⟨hA i hi,by have eq := hD i hi; exact eq ▸ Nat.lt_succ_self _⟩
  have hNodup : l.Nodup := List.Nodup.map_on (fun i hi j hj e ↦ by
    have eq := congrArg (fun z : ↥(H.head n : Set I) × ↥(H.head n : Set I) ↦ z.2.val) e
    rw [hChi i (List.mem_range.1 hi),hChi j (List.mem_range.1 hj)] at eq
    exact Nat.add_right_cancel (E.e.injective eq)) List.nodup_range
  change l.Perm (rootEdgeList g root) ∧ _
  refine ⟨(List.perm_ext_iff_of_nodup hNodup (rootEdgeList_nodup g root)).2 fun z ↦ ?_,?_⟩
  · constructor
    · intro hz
      obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hz
      exact hKey i (List.mem_range.1 hi)
    · intro hz
      let k := E.e.symm z.2.val
      have hk : k≤a := (ha k).1 (by simp [k])
      have hn : k≠0 := by
        intro h
        have eq : z.2=root := by
          apply Subtype.ext
          change z.2.val=r
          rw [← E.root_eq,← h,Equiv.apply_symm_apply]
        have e := (mem_rootEdgeList.1 hz).2
        rw [eq,SimpleGraph.dist_self] at e
        exact (Nat.not_lt_zero _) e
      obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hi : i<a := by omega
      have eq : (key i).2=z.2 := by
        apply Subtype.ext
        rw [hChi i hi,← show k=i+1 from ei,Equiv.apply_symm_apply]
      have hz' : (z.1,(key i).2)∈rootEdgeList g root := eq.symm ▸ hz
      have hne : (key i).2≠root := fun h ↦ by
        have e := (mem_rootEdgeList.1 (hKey i hi)).2
        rw [h,SimpleGraph.dist_self] at e
        exact (Nat.not_lt_zero _) e
      obtain ⟨p,_,hp⟩ := rootEdgeList_contains_parent_once hTree root hne
      have ep : (key i).1=z.1 := (hp _ (hKey i hi)).trans (hp _ hz').symm
      exact List.mem_map.2 ⟨i,List.mem_range.2 hi,Prod.ext ep eq⟩
  · apply List.pairwise_map.2
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro i j hi hj hij bad
    have hi' := List.mem_range.1 hi
    have hj' := List.mem_range.1 hj
    have hCut := (junctionCutSide_induced_iff hG hc (key i).2 (key j).1 (key j).2 (hA j hj')).1 bad
    have hAj : G.Adj (E.e (E.T.parent j)) (E.e (j+1)) := E.parent_adj j
    have hOrd : G.dist r (E.e (E.T.parent j))<G.dist r (E.e (j+1)) := by
      rw [← E.parent_depth j]
      exact Nat.lt_succ_self _
    obtain ⟨p,_,hp⟩ := E.has_ancestor_path hG (i+1)
    rw [hChi i hi',hPar j hj',hChi j hj'] at hCut
    have hh := hp _ (oriented_cut_child_on_root_path hG hAj hOrd hCut p)
    rw [Equiv.symm_apply_apply] at hh
    omega

#print axioms EnumeratedJunction.headEdges_are_rooted_order

end InvariantsUniversality.Transport.CountableJunction




open MeasureTheory Set Function Finset Preorder MeasurableSpace ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {V : Type*} [Countable V] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (T : CoordinateTree V)
variable (μ : ∀ j, Measure (T.Clique (X := X) j)) [∀ j, IsFiniteMeasure (μ j)]

noncomputable abbrev CoordinateTree.cliqueTransitions :=
  T.separatorReads.transition μ

def CoordinateTree.SeparatorConsistent : Prop :=
  ∀ n, (μ (T.parent n)).map (T.separatorReads.fromParent n) =
    (μ (n+1)).map (T.separatorReads.fromChild n)

def CoordinateTree.Feasible (ρ : Measure (∀ v, X v)) : Prop :=
  ∀ j, ρ.map (staticCliqueRead T.C j) = μ j

def CoordinateTree.HeadFeasible {a : ℕ} (ν : Measure (T.HeadRecord (X := X) a)) : Prop :=
  ∀ i : Finset.Iic a, ν.map (restrictRecord (T.clique_subset_head i)) = μ i

noncomputable def CoordinateTree.physicalTailKernel (a : ℕ) :
    Kernel (T.HeadRecord (X := X) a) (∀ v,X v) :=
  ((Kernel.traj (T.cliqueTransitions μ) a).map T.decodeFull).comap
     (T.encodeHead a) (T.measurable_encodeHead a)

instance (a : ℕ) : IsMarkovKernel (T.physicalTailKernel μ a) := by
  unfold CoordinateTree.physicalTailKernel
  let := IsMarkovKernel.map (Kernel.traj (T.cliqueTransitions μ) a) T.measurable_decodeFull
  infer_instance

noncomputable def CoordinateTree.physicalTail {a : ℕ} (ν : Measure (T.HeadRecord (X := X) a)) :
    Measure (∀ v,X v) :=
  T.physicalTailKernel μ a ∘ₘ ν

noncomputable def CoordinateTree.physicalReplay (a : ℕ) (ρ : Measure (∀ v, X v)) :
    Measure (∀ v, X v) :=
  T.physicalTail μ (ρ.map (T.headProjection a))

theorem CoordinateTree.physicalTail_eq_raw {a : ℕ} (ν : Measure (T.HeadRecord (X := X) a)) :
    T.physicalTail μ ν =
      (tailExtend (T.cliqueTransitions μ) (ν.map (T.encodeHead a))).map T.decodeFull := by
  rw [CoordinateTree.physicalTail, CoordinateTree.physicalTailKernel,
    ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, tailExtend, Measure.map_comp _ _ T.measurable_decodeFull]

theorem CoordinateTree.physicalTail_preserves_mass {a : ℕ}
    (ν : Measure (T.HeadRecord (X := X) a)) :
    T.physicalTail μ ν univ = ν univ := by simp [CoordinateTree.physicalTail]

theorem CoordinateTree.physicalTail_preserves_head {a : ℕ}
    (ν : Measure (T.HeadRecord (X := X) a)) :
    (T.physicalTail μ ν).map (T.headProjection a) = ν := by
  rw [T.physicalTail_eq_raw, Measure.map_map (T.measurable_headProjection a) T.measurable_decodeFull]
  have h : T.headProjection (X := X) a ∘ T.decodeFull = T.decodeHead a ∘ frestrictLe a := rfl
  rw [h, ← Measure.map_map (T.measurable_decodeHead a) (measurable_frestrictLe a),
    tailExtend_head_exact, Measure.map_map (T.measurable_decodeHead a) (T.measurable_encodeHead a)]
  have e : T.decodeHead (X := X) a ∘ T.encodeHead a = id := funext (T.decodeHead_encodeHead a)
  rw [e, Measure.map_id]

theorem CoordinateTree.physicalTail_preserves_head_restrict {a : ℕ}
    (ν : Measure (T.HeadRecord (X := X) a)) {D : Set (T.HeadRecord (X := X) a)}
    (mD : MeasurableSet D) :
    T.physicalTail μ (ν.restrict D) =
      (T.physicalTail μ ν).restrict (T.headProjection a ⁻¹' D) := by
  rw [T.physicalTail_eq_raw,T.physicalTail_eq_raw,Measure.restrict_map T.measurable_decodeFull
    ((T.measurable_headProjection a) mD)]
  let D' := T.decodeHead a ⁻¹' D
  have mD' : MeasurableSet D' := T.measurable_decodeHead a mD
  have p : T.encodeHead a ⁻¹' D' = D := Set.ext fun x ↦ by
    change T.decodeHead a (T.encodeHead a x) ∈ D ↔ x ∈ D
    rw [T.decodeHead_encodeHead]
  rw [← p, ← Measure.restrict_map (T.measurable_encodeHead a) mD',
    tailExtend_preserves_head_restrict _ _ _ mD']
  rfl

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [∀ j, IsFiniteMeasure (μ j)] in
theorem CoordinateTree.head_map_budget {a : ℕ} (ν : Measure (T.HeadRecord (X := X) a))
    (hν : T.HeadFeasible μ ν) :
    ∀ i : Finset.Iic a, (ν.map (T.encodeHead a)).map (fun x ↦ x i) = μ i := by
  intro i
  rw [Measure.map_map (measurable_pi_apply i) (T.measurable_encodeHead a)]
  exact hν i

theorem CoordinateTree.coherent_tape_of_physical_head {a : ℕ}
    (ν : Measure (T.HeadRecord (X := X) a)) [IsFiniteMeasure ν]
    (hν : T.HeadFeasible μ ν) (hSep : T.SeparatorConsistent μ) :
    ∀ᵐ x ∂tailExtend (T.cliqueTransitions μ) (ν.map (T.encodeHead a)),
      T.Coherent x := by
  apply coherent_of_countable_tail (T.separatorReads (X := X)) μ _ (T.head_map_budget μ ν hν) _ hSep
  intro n hn
  exact (ae_map_iff (T.measurable_encodeHead a).aemeasurable
    (measurableSet_eq_fun
      ((T.separatorReads.parentMeasurable n).comp (measurable_pi_apply _))
      ((T.separatorReads.childMeasurable n).comp (measurable_pi_apply _)))).2
      (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem CoordinateTree.physicalTail_feasible {a : ℕ}
    (ν : Measure (T.HeadRecord (X := X) a)) [IsFiniteMeasure ν]
    (hν : T.HeadFeasible μ ν) (hSep : T.SeparatorConsistent μ) :
    T.Feasible μ (T.physicalTail μ ν) := by
  intro j
  rw [T.physicalTail_eq_raw, Measure.map_map (measurable_staticCliqueRead T.C j) T.measurable_decodeFull]
  have e : (staticCliqueRead T.C j ∘ T.decodeFull) =ᵐ[
    tailExtend (T.cliqueTransitions μ) (ν.map (T.encodeHead a))] (fun x ↦ x j) :=
    (T.coherent_tape_of_physical_head μ ν hν hSep).mono
      (fun _ h ↦ congrFun (T.cliqueTape_decodeFull h) j)
  rw [Measure.map_congr e]
  exact cliqueLaw_of_countable_tail T.separatorReads μ _ (T.head_map_budget μ ν hν) hSep j

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [∀ j, IsFiniteMeasure (μ j)] in
theorem CoordinateTree.feasible_headProjection (ρ : Measure (∀ v,X v))
    (hρ : T.Feasible μ ρ) (a : ℕ) :
    T.HeadFeasible μ (ρ.map (T.headProjection a)) := by
  intro i
  rw [Measure.map_map (measurable_restrictRecord _) (T.measurable_headProjection a)]
  exact hρ i

theorem CoordinateTree.physicalReplay_feasible (ρ : Measure (∀ v,X v)) [IsFiniteMeasure ρ]
    (hρ : T.Feasible μ ρ) (hSep : T.SeparatorConsistent μ) (a : ℕ) :
    T.Feasible μ (T.physicalReplay μ a ρ) :=
  T.physicalTail_feasible μ _ (T.feasible_headProjection μ ρ hρ a) hSep

theorem CoordinateTree.physicalTail_then_replay {a b : ℕ} (hab : a ≤ b)
    (ν : Measure (T.HeadRecord (X := X) a)) [IsFiniteMeasure ν]
    (hν : T.HeadFeasible μ ν) (hSep : T.SeparatorConsistent μ) :
    T.physicalReplay μ b (T.physicalTail μ ν) = T.physicalTail μ ν := by
  let ρ := tailExtend (T.cliqueTransitions μ) (ν.map (T.encodeHead a))
  have main : ((T.physicalTail μ ν).map (T.headProjection b)).map (T.encodeHead b) =
      ρ.map (frestrictLe b) := by
    rw [T.physicalTail_eq_raw, Measure.map_map (T.measurable_headProjection b) T.measurable_decodeFull,
      Measure.map_map (T.measurable_encodeHead b)
        ((T.measurable_headProjection b).comp T.measurable_decodeFull)]
    apply Measure.map_congr
    filter_upwards [T.coherent_tape_of_physical_head μ ν hν hSep] with x hx
    exact T.encodeHead_decodeHead_of_coherent b hx
  rw [CoordinateTree.physicalReplay,T.physicalTail_eq_raw,main,
    (show tailExtend (T.cliqueTransitions μ) (ρ.map (frestrictLe b)) = ρ from
      tailExtend_finiteHead_then_tail (T.cliqueTransitions μ) _ hab), T.physicalTail_eq_raw]

#print axioms CoordinateTree.physicalTail_preserves_head
#print axioms CoordinateTree.physicalTail_preserves_head_restrict
#print axioms CoordinateTree.physicalTail_feasible
#print axioms CoordinateTree.physicalTail_then_replay

end InvariantsUniversality.Transport.CountableJunction




open MeasureTheory Set Function Finset Preorder MeasurableSpace ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {V : Type*} [Countable V] {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (T : CoordinateTree V)
variable (μ : ∀ j, Measure (T.Clique (X := X) j)) [∀ j, IsFiniteMeasure (μ j)]

omit [Countable V] in
theorem CoordinateTree.headSet_zero : T.headSet 0 = T.C 0 := by
  ext v
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 h
    have e : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (mem_Iic.1 i.property)
    rwa [e] at hi
  · intro h
    exact T.clique_subset_head (⟨0, mem_Iic.2 le_rfl⟩ : Finset.Iic 0) h

noncomputable def CoordinateTree.canonical : Measure (∀ v, X v) :=
  T.physicalTail μ ((μ 0).map (restrictRecord T.headSet_zero.le))

theorem CoordinateTree.canonical_root_mass :
    T.canonical μ univ = μ 0 univ := by
  rw [CoordinateTree.canonical,T.physicalTail_preserves_mass,
    Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ, preimage_univ]

instance : IsFiniteMeasure (T.canonical μ) :=
  ⟨T.canonical_root_mass μ ▸ measure_lt_top (μ 0) univ⟩

theorem CoordinateTree.canonical_isProbability [IsProbabilityMeasure (μ 0)] :
    IsProbabilityMeasure (T.canonical μ) :=
  ⟨(T.canonical_root_mass μ).trans measure_univ⟩

theorem CoordinateTree.canonical_feasible (hSep : T.SeparatorConsistent μ) :
    T.Feasible μ (T.canonical μ) := by
  apply T.physicalTail_feasible μ _ _ hSep
  intro i
  have q : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (mem_Iic.1 i.property)
  have e : i = (⟨0,mem_Iic.2 le_rfl⟩ : Finset.Iic 0) := Subtype.ext q
  subst i
  rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _)]
  rw [show restrictRecord (T.clique_subset_head (⟨0,mem_Iic.2 le_rfl⟩ : Finset.Iic 0)) ∘
    restrictRecord (X := X) T.headSet_zero.le = id from funext fun _ ↦ rfl,Measure.map_id]

theorem CoordinateTree.canonical_replay (hSep : T.SeparatorConsistent μ) (a : ℕ) :
    T.physicalReplay μ a (T.canonical μ) = T.canonical μ := by
  change T.physicalReplay μ a (T.physicalTail μ ((μ 0).map (restrictRecord T.headSet_zero.le))) = _
  apply T.physicalTail_then_replay μ (Nat.zero_le a) _ _ hSep
  intro i
  have q : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (mem_Iic.1 i.property)
  have e : i = (⟨0,mem_Iic.2 le_rfl⟩ : Finset.Iic 0) := Subtype.ext q
  subst i
  rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _)]
  rw [show restrictRecord (T.clique_subset_head (⟨0,mem_Iic.2 le_rfl⟩ : Finset.Iic 0)) ∘
    restrictRecord (X := X) T.headSet_zero.le = id from funext fun _ ↦ rfl,Measure.map_id]

noncomputable def CoordinateTree.projectBudgets (ρ : Measure (∀ v, X v)) :
    ∀ j, Measure (T.Clique (X := X) j) :=
  fun j ↦ ρ.map (staticCliqueRead T.C j)

instance (ρ : Measure (∀ v,X v)) [IsFiniteMeasure ρ] (j : ℕ) :
    IsFiniteMeasure (T.projectBudgets ρ j) := by
  unfold CoordinateTree.projectBudgets
  infer_instance

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem CoordinateTree.projectBudgets_consistent (ρ : Measure (∀ v,X v)) :
    T.SeparatorConsistent (T.projectBudgets ρ) := by
  intro n
  unfold CoordinateTree.projectBudgets
  change (ρ.map (staticCliqueRead T.C (T.parent n))).map
    (restrictRecord (inter_subset_left : T.separator n ⊆ T.C (T.parent n))) =
    (ρ.map (staticCliqueRead T.C (n+1))).map
      (restrictRecord (inter_subset_right : T.separator n ⊆ T.C (n+1)))
  rw [Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead T.C _),
    Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead T.C _)]
  rfl

omit [∀ j, IsFiniteMeasure (μ j)] in
/-- Keep the actual physical fragment and replace the original remaining
mass with the entire countable canonical Markov fill, using exactly its
projected budgets, without an assumed existence of any residual law. -/
theorem CoordinateTree.physical_complement_fill (π : Measure (∀ v,X v)) [IsFiniteMeasure π]
    (hπ : T.Feasible μ π) (D : Set (∀ v,X v)) (hD : MeasurableSet D) :
    let ρ := T.canonical (T.projectBudgets (π.restrict Dᶜ))
    ρ univ = π Dᶜ ∧ T.Feasible μ (π.restrict D + ρ) ∧
    (∀ A : Set (∀ v,X v), π.restrict D A ≤ (π.restrict D + ρ) A) ∧
    (∀ A : Set (∀ v,X v), (π.restrict D + ρ) A ≤ π A + π Dᶜ ∧ π A ≤ (π.restrict D + ρ) A + π Dᶜ) := by
  dsimp only
  let η := π.restrict Dᶜ
  let ρ := T.canonical (T.projectBudgets η)
  have hm : ρ univ = π Dᶜ := by
    change T.canonical (T.projectBudgets (π.restrict Dᶜ)) univ = _
    rw [T.canonical_root_mass,CoordinateTree.projectBudgets,
      Measure.map_apply (measurable_staticCliqueRead T.C _) MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
  refine ⟨hm,?_,?_,?_⟩
  · intro j
    rw [Measure.map_add _ _ (measurable_staticCliqueRead T.C j),
      T.canonical_feasible _ (T.projectBudgets_consistent η) j]
    change _+(π.restrict Dᶜ).map (staticCliqueRead T.C j) = _
    rw [← Measure.map_add _ _ (measurable_staticCliqueRead T.C j),
      Measure.restrict_add_restrict_compl hD, hπ j]
  · intro A
    rw [Measure.add_apply]
    exact le_self_add
  · intro A
    rw [Measure.add_apply]
    constructor
    · exact add_le_add (Measure.restrict_le_self (s := D) (μ := π) A)
        ((measure_mono (subset_univ A)).trans_eq hm)
    · have e := congrArg (fun m : Measure (∀ v,X v) ↦ m A)
        (Measure.restrict_add_restrict_compl (μ := π) hD)
      rw [Measure.add_apply] at e
      calc
        π A = π.restrict D A + π.restrict Dᶜ A := e.symm
        _ ≤ π.restrict D A + π Dᶜ := add_le_add le_rfl
          ((measure_mono (subset_univ A)).trans_eq (Measure.restrict_apply_univ _))
        _ ≤ (π.restrict D A + ρ A) + π Dᶜ := add_le_add le_self_add le_rfl

#print axioms CoordinateTree.canonical_feasible
#print axioms CoordinateTree.canonical_replay
#print axioms CoordinateTree.physical_complement_fill

end InvariantsUniversality.Transport.CountableJunction




open MeasureTheory Set Function Finset ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I}

theorem exists_rooted_finite_head_exhaustion [Countable I]
    (hG : G.Connected) (root : I) :
    ∃ H : HeadExhaustion I, (∀ n, root∈H.head n) ∧
      ∀ n, (G.induce (H.head n : Set I)).Preconnected := by
  classical
  let _ : Nonempty I := ⟨root⟩
  obtain ⟨e,he⟩ := exists_surjective_nat I
  let w (n : ℕ) := (hG root (e n)).some
  let D (n : ℕ) := (Finset.range (n+1)).biUnion (fun j ↦ (w j).support.toFinset)
  have hm (n : ℕ) (i : I) : i∈D n ↔ ∃ j ≤ n, i∈(w j).support := by
    simp [D]
  have hr (n : ℕ) : root∈D n := (hm n root).2 ⟨0,Nat.zero_le n,(w 0).start_mem_support⟩
  have hReach (n : ℕ) (i : (D n : Set I)) :
      (G.induce (D n : Set I)).Reachable ⟨root,hr n⟩ i := by
    obtain ⟨j,hj,hi⟩ := (hm n i).1 i.property
    exact ((w j).takeUntil i hi |>.induce (D n : Set I)
      (fun v hv ↦ (hm n v).2 ⟨j,hj,(w j).support_takeUntil_subset_support hi hv⟩)).reachable
  refine ⟨⟨D,?_,?_⟩,hr,fun n a b ↦ (hReach n a).symm.trans (hReach n b)⟩
  · intro a b hab i hi
    obtain ⟨j,hj,hi'⟩ := (hm a i).1 hi
    exact (hm b i).2 ⟨j,hj.trans hab,hi'⟩
  · intro i
    obtain ⟨j,rfl⟩ := he i
    exact ⟨j,(hm j _).2 ⟨j,le_rfl,(w j).end_mem_support⟩⟩

variable {X : V → Type*} [Countable V] [∀ v, MeasurableSpace (X v)]
    [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

noncomputable abbrev EnumeratedJunction.onOriginalCliques {C : I → Set V}
    {root : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C root H) : CoordinateTree V where
  C j := C (E.e j)
  parent := E.T.parent
  cover v := by
    obtain ⟨j,hj⟩ := E.T.cover v
    exact ⟨j,E.clique_eq j ▸ hj⟩
  overlap hin hi hn := by
    exact E.clique_eq _ ▸ E.T.overlap hin ((E.clique_eq _).symm ▸ hi) ((E.clique_eq _).symm ▸ hn)

omit [Countable V] in
theorem EnumeratedJunction.headCoordinates {C : I → Set V} {root : I}
    {H : HeadExhaustion I} (E : EnumeratedJunction G C root H) {n a : ℕ}
    (ha : ∀ j, E.e j∈H.head n ↔ j≤a) :
    E.onOriginalCliques.headSet a = coordinatesOfCliques C (H.head n : Set I) := by
  ext v
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 h
    exact mem_coordinatesOfCliques.2 ⟨E.e i,(ha i).2 (Finset.mem_Iic.1 i.property),hi⟩
  · intro h
    obtain ⟨i,hi,hv⟩ := mem_coordinatesOfCliques.1 h
    let j := E.e.symm i
    have eq : E.e j = i := E.e.apply_symm_apply i
    have hj : j≤a := (ha j).1 (eq.symm ▸ hi)
    refine Set.mem_iUnion.2 ⟨⟨j,Finset.mem_Iic.2 hj⟩,?_⟩
    change v∈C (E.e j)
    rwa [eq]

set_option backward.isDefEq.respectTransparency false in
/-- The countable counterpart of finite_tree_clique_law_completion.
It includes finite total mass, original dependent coordinates, and
all fixed clique marginals, not just any sequence of abstract couplings. -/
theorem countable_tree_clique_law_completion [Countable I]
    (hG : G.IsTree) (C : I → Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))) :
    ∃ π : Measure (CoordinateRecord (⋃ i,C i) X), IsFiniteMeasure π ∧
      ∀ i, π.map (restrictRecord (Set.subset_iUnion C i)) = μ i := by
  classical
  by_cases hi : Finite I
  · let _ := Fintype.ofFinite I
    exact finite_tree_clique_law_completion hG C hRI μ hSep
  let _ : Infinite I := not_finite_iff_infinite.mp hi
  let root : I := hG.connected.nonempty.some
  obtain ⟨H,hr,hc⟩ := exists_rooted_finite_head_exhaustion hG.connected root
  let A := ⋃ i,C i
  let C' (i : I) : Set A := {v | v.1 ∈ C i}
  have hI' (d : A) : (G.induce {v | d∈C' v}).Preconnected := hRI d.1
  have cover : ∀ v : A, ∃ i, v∈C' i := fun v ↦
    show ∃ i, v.1∈C i from Set.mem_iUnion.1 v.property
  obtain ⟨E⟩ := enumerate_countable_junction hG C' hI' cover root H hr hc
  let T := E.onOriginalCliques
  let iso (i : I) : CoordinateRecord (C i) X ≃ᵐ CoordinateRecord (C' i) (fun v : A ↦ X v.1) := by
    refine ⟨⟨fun x v ↦ x ⟨v.1.1,v.property⟩,
      fun x v ↦ x ⟨⟨v.1,Set.mem_iUnion.2 ⟨i,v.property⟩⟩,v.property⟩,
      fun _ ↦ rfl,fun _ ↦ rfl⟩,?_ ,?_⟩
    · exact measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    · exact measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
  let m (j : ℕ) : Measure (T.Clique (X := fun v : A ↦ X v.1) j) := (μ (E.e j)).map (iso _)
  let _ (j : ℕ) : IsFiniteMeasure (m j) := Measure.isFiniteMeasure_map _ _
  have hS : T.SeparatorConsistent m := by
    intro n
    let i := E.e (T.parent n)
    let j := E.e (n+1)
    let p (x : CoordinateRecord (C i∩C j) X) : CoordinateRecord (T.separator n) (fun v : A ↦ X v.1) :=
      fun v ↦ x ⟨v.1.1,v.property⟩
    have mp : Measurable p := measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _
    have h := congrArg (Measure.map p) (hSep i j (E.parent_adj n))
    rw [Measure.map_map mp (measurable_restrictRecord _),
      Measure.map_map mp (measurable_restrictRecord _)] at h
    change ((μ i).map (iso i)).map (restrictRecord Set.inter_subset_left) =
      ((μ j).map (iso j)).map (restrictRecord Set.inter_subset_right)
    rw [Measure.map_map (measurable_restrictRecord _) (iso i).measurable,
      Measure.map_map (measurable_restrictRecord _) (iso j).measurable]
    exact h
  let π := T.canonical m
  refine ⟨π,inferInstance,fun i ↦ ?_⟩
  let j := E.e.symm i
  have eJ : E.e j = i := E.e.apply_symm_apply i
  have h := T.canonical_feasible m hS j
  change π.map (staticCliqueRead T.C j) = (μ (E.e j)).map (iso (E.e j)) at h
  have h' := congrArg (Measure.map (iso (E.e j)).symm) h
  rw [Measure.map_map (iso (E.e j)).symm.measurable (measurable_staticCliqueRead T.C j),
    Measure.map_map (iso (E.e j)).symm.measurable (iso (E.e j)).measurable] at h'
  rw [show (iso (E.e j)).symm ∘ iso (E.e j) = id from
    funext fun x ↦ (iso (E.e j)).symm_apply_apply x,Measure.map_id] at h'
  change π.map (restrictRecord (Set.subset_iUnion C (E.e j))) = μ (E.e j) at h'
  rwa [eJ] at h'

theorem countable_tree_connected_subtree_clique_completion [Countable I]
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (hSep : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    {U : Set I} (hU : (G.induce U).Connected) :
    ∃ π : Measure (CoordinateRecord (coordinatesOfCliques C U) X), IsFiniteMeasure π ∧
      ∀ i (hi : i∈U), π.map (restrictRecord (show C i⊆coordinatesOfCliques C U from
        fun _ hx => mem_coordinatesOfCliques.2 ⟨i,hi,hx⟩))=μ i := by
  classical
  let K (i : U) := C i.val
  let A := coordinatesOfCliques C U
  have hA : (⋃ i : U,K i)=A := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_coordinatesOfCliques.2 ⟨i.val,i.property,hi⟩
    · intro h
      obtain ⟨i,hi,hx⟩ := mem_coordinatesOfCliques.mp h
      exact mem_iUnion.2 ⟨⟨i,hi⟩,hx⟩
  have ht : (G.induce U).IsTree := ⟨hU,hG.isAcyclic.induce U⟩
  obtain ⟨π,hπ,hLaw⟩ := countable_tree_clique_law_completion ht K
    (tree_runningIntersection_induced_subtree hG.isAcyclic C hRI hU.preconnected)
    (fun i : U => μ i.val) (fun i j h => hSep i.val j.val h)
  let P := π.map (restrictRecord (X := X) (hA.symm.subset))
  refine ⟨P,inferInstance,fun i hi => ?_⟩
  change (π.map (restrictRecord hA.symm.subset)).map (restrictRecord _)=_
  rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
  exact hLaw ⟨i,hi⟩

#print axioms exists_rooted_finite_head_exhaustion
#print axioms countable_tree_clique_law_completion

end InvariantsUniversality.Transport.CountableJunction




open MeasureTheory Set Function Filter Finset Preorder ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.ConditionalRead
open InvariantsUniversality.Transport.Transfer
open scoped Classical ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {V : Type*} [Countable V] {X : V → Type*}
  [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (T : CoordinateTree V) (μ : ∀ j, Measure (T.Clique (X := X) j))
variable [∀ j, IsFiniteMeasure (μ j)]

noncomputable def CoordinateTree.canonicalStartingHead : Measure (T.HeadRecord (X := X) 0) :=
  (μ 0).map (restrictRecord T.headSet_zero.le)

instance : IsFiniteMeasure (T.canonicalStartingHead μ) :=
  Measure.isFiniteMeasure_map _ _

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [∀ j, IsFiniteMeasure (μ j)] in
theorem CoordinateTree.startingHead_feasible :
    T.HeadFeasible μ (T.canonicalStartingHead μ) := by
  intro i
  have q : (i : ℕ) = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.1 i.property)
  have e : i = (⟨0,Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic 0) := Subtype.ext q
  subst i
  rw [CoordinateTree.canonicalStartingHead,Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _)]
  rw [show restrictRecord (T.clique_subset_head (⟨0,Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic 0)) ∘
    restrictRecord (X := X) T.headSet_zero.le = id from funext fun _ ↦ rfl,Measure.map_id]

noncomputable def CoordinateTree.canonicalTape : Measure (∀ i,T.Clique (X := X) i) :=
  tailExtend (T.cliqueTransitions μ) ((T.canonicalStartingHead μ).map (T.encodeHead 0))

instance : IsFiniteMeasure (T.canonicalTape μ) := by
  unfold CoordinateTree.canonicalTape tailExtend
  infer_instance

theorem CoordinateTree.canonicalTape_realizes :
    (T.canonicalTape μ).map T.decodeFull = T.canonical μ :=
  (T.physicalTail_eq_raw μ _).symm

theorem CoordinateTree.canonicalTape_coherent (hS : T.SeparatorConsistent μ) :
    ∀ᵐ x ∂T.canonicalTape μ, T.Coherent x :=
  T.coherent_tape_of_physical_head μ _ (T.startingHead_feasible μ) hS

theorem CoordinateTree.canonicalTape_marginal (hS : T.SeparatorConsistent μ) (j : ℕ) :
    (T.canonicalTape μ).map (fun x ↦ x j)=μ j :=
  cliqueLaw_of_countable_tail T.separatorReads μ _
    (T.head_map_budget μ _ (T.startingHead_feasible μ)) hS j

omit [Countable V] in
theorem CoordinateTree.headSet_succ (n : ℕ) :
    T.headSet (n+1) = T.headSet n ∪ T.C (n+1) := by
  ext v
  constructor
  · intro h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 h
    have hm := Finset.mem_Iic.1 i.property
    by_cases hle : (i : ℕ) ≤ n
    · exact Or.inl (Set.mem_iUnion.2 ⟨⟨i,Finset.mem_Iic.2 hle⟩,hi⟩)
    · right
      have e : (i : ℕ)=n+1 := by omega
      rwa [e] at hi
  · rintro (h|h)
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.1 h
      exact Set.mem_iUnion.2 ⟨⟨i,Finset.mem_Iic.2 ((Finset.mem_Iic.1 i.property).trans (Nat.le_succ _))⟩,hi⟩
    · exact T.clique_subset_head (⟨n+1,Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic (n+1)) h

omit [Countable V] in
theorem CoordinateTree.headOverlap (n : ℕ) :
    T.headSet n ∩ T.C (n+1) = T.separator n := by
  apply subset_antisymm
  · intro v h
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 h.1
    exact ⟨T.overlap (Finset.mem_Iic.1 i.property) hi h.2,h.2⟩
  · exact fun v h ↦ ⟨T.clique_subset_head (T.parent n) h.1,h.2⟩

theorem map_childConditional_private_ae {B S : Set V} (hS : S⊆B)
    (μ : Measure (CoordinateRecord B X)) [IsFiniteMeasure μ] :
    let f := restrictRecord (X := X) hS
    let g := restrictRecord (X := X) (Set.sdiff_subset : B\S⊆B)
    (condDistrib id f μ).map g =ᵐ[μ.map f] stdCondKernel (μ.map (boundaryChildRead hS)) := by
  let f := restrictRecord (X := X) hS
  let g := restrictRecord (X := X) (sdiff_subset : B\S⊆B)
  let κ := (condDistrib id f μ).map g
  let _ : IsMarkovKernel κ := IsMarkovKernel.map _ (measurable_restrictRecord _)
  have mF : Measurable f := measurable_restrictRecord _
  have mG : Measurable g := measurable_restrictRecord _
  have hK : μ.map f ⊗ₘ κ = μ.map (boundaryChildRead hS) := by
    rw [Measure.compProd_map mG,compProd_map_condDistrib mF.aemeasurable measurable_id.aemeasurable,
      Measure.map_map (measurable_id.prodMap mG) (mF.prodMk measurable_id)]
    rfl
  change κ =ᵐ[μ.map f] (fun y ↦ conditionalStandard (μ.map (boundaryChildRead hS)) y)
  rw [← hK]
  exact Filter.EventuallyEq.symm (compProd_conditionalStandard_actual (μ.map f) κ)

set_option backward.isDefEq.respectTransparency false in
/-- Every actual finite snapshot of the countable reference is produced
by exactly the printed state step, including the stock conditional
version and the private record which is written. -/
theorem CoordinateTree.canonical_snapshot_step (hS : T.SeparatorConsistent μ)
    (default : ∀ v,X v) (n : ℕ) :
    ((T.canonical μ).map (truncateState default (T.headSet n))).bind
      (actualSeparatorStateStep (show T.separator n⊆T.C (n+1) by exact Set.inter_subset_right) (μ (n+1))) =
    (T.canonical μ).map (truncateState default (T.headSet (n+1))) := by
  let ρ := T.canonicalTape μ
  let H := T.headSet n
  let B := T.C (n+1)
  let S := T.separator n
  let hS' : S⊆B := Set.inter_subset_right
  let priv := restrictRecord (X := X) (sdiff_subset : B\S⊆B)
  let f (x : Head (T.Clique (X := X)) n) : ∀ v,X v :=
    stateOverwrite H (default,T.decodeHead n x)
  have mF : Measurable f := (stateOverwrite_measurable _).comp
    (measurable_const.prodMk (T.measurable_decodeHead n))
  let s : Head (T.Clique (X := X)) n → CoordinateRecord S X := stateRead S ∘ f
  have ms : Measurable s := (stateRead_measurable _).comp mF
  let R := ρ.map (frestrictLe n)
  let κ := (T.cliqueTransitions μ n).map priv
  have mPriv : Measurable priv := measurable_restrictRecord _
  let _ : IsMarkovKernel κ := IsMarkovKernel.map _ mPriv
  let ℓ := stdCondKernel ((μ (n+1)).map (boundaryChildRead hS'))
  let K := ℓ.comap (stateRead S) (stateRead_measurable S)
  let κ' := K.comap f mF
  have eF : f ∘ frestrictLe n = truncateState default H ∘ T.decodeFull := rfl
  have hRead : (s ∘ frestrictLe n) =ᵐ[ρ]
    (fun x ↦ T.separatorReads.fromParent n (x (T.parent n))) := by
    filter_upwards [T.canonicalTape_coherent μ hS] with x hx
    have e := congrFun (T.cliqueTape_decodeFull hx) (T.parent n)
    have hSub : S⊆H := Set.inter_subset_left.trans (T.clique_subset_head (T.parent n))
    change stateRead S (truncateState default H (T.decodeFull x)) = _
    rw [truncateState_read default hSub]
    exact congrArg (restrictRecord (X := X) (Set.inter_subset_left : S⊆T.C (T.parent n))) e
  have hR : R.map s = (μ (n+1)).map (T.separatorReads.fromChild n) := by
    rw [Measure.map_map ms (measurable_frestrictLe n),Measure.map_congr hRead]
    change ρ.map (restrictRecord (X := X) (Set.inter_subset_left : S⊆T.C (T.parent n)) ∘
      fun x ↦ x (T.parent n)) = _
    rw [← Measure.map_map (measurable_restrictRecord _) (measurable_pi_apply _),
      T.canonicalTape_marginal μ hS]
    exact hS n
  have hKeq : κ =ᵐ[R] κ' := by
    have hE : (s : Head (T.Clique (X := X)) n → CoordinateRecord S X) =ᵐ[R] T.separatorReads.readHead n := by
      apply (ae_map_iff (measurable_frestrictLe n).aemeasurable
        (measurableSet_eq_fun ms (T.separatorReads.measurable_readHead n))).2
      exact hRead
    have ha := map_childConditional_private_ae hS' (μ (n+1))
    change ((T.separatorReads.localKernel μ n).map priv) =ᵐ[
      (μ (n+1)).map (T.separatorReads.fromChild n)] ℓ at ha
    rw [← hR] at ha
    filter_upwards [hE,ae_of_ae_map ms.aemeasurable ha] with x hx ha'
    change (((T.separatorReads.localKernel μ n).comap _ _).map priv) x = ℓ (s x)
    rw [Kernel.map_apply _ mPriv,Kernel.comap_apply,← hx,← Kernel.map_apply _ mPriv]
    exact ha'
  let p (x : ∀ i,T.Clique (X := X) i) := (frestrictLe n x,priv (x (n+1)))
  have mp : Measurable p := (measurable_frestrictLe n).prodMk (mPriv.comp (measurable_pi_apply _))
  have hJoint : R ⊗ₘ κ' = ρ.map p := by
    rw [Measure.compProd_congr hKeq.symm]
    change R ⊗ₘ ((T.cliqueTransitions μ n).map priv) = _
    have hJ : R ⊗ₘ T.cliqueTransitions μ n = ρ.map (fun x ↦ (frestrictLe n x,x (n+1))) :=
      tailExtend_finiteHead_next (T.cliqueTransitions μ) ((T.canonicalStartingHead μ).map
        (T.encodeHead 0)) (Nat.zero_le n)
    rw [Measure.compProd_map mPriv,hJ,
      Measure.map_map (measurable_id.prodMap mPriv) (by fun_prop)]
    rfl
  have hr : R.map f = (T.canonical μ).map (truncateState default H) := by
    rw [Measure.map_map mF (measurable_frestrictLe n),eF,
      ← Measure.map_map (truncateState_measurable _ _) T.measurable_decodeFull,T.canonicalTape_realizes]
  let w := stateOverwrite (X := X) (B\S)
  have mw : Measurable w := stateOverwrite_measurable _
  have hSt := stateAttach_map_compProd R κ' f mF w mw K (fun _ ↦ rfl)
  have mw' : Measurable (fun z : Head (T.Clique (X := X)) n × CoordinateRecord (B\S) X ↦ w (f z.1,z.2)) :=
    mw.comp (mF.prodMap measurable_id)
  rw [hr,hJoint,Measure.map_map mw' mp] at hSt
  change ((T.canonical μ).map (truncateState default H)).bind (stateAttach K w) = _
  rw [hSt,T.headSet_succ,← T.canonicalTape_realizes μ,Measure.map_map
    (truncateState_measurable _ _) T.measurable_decodeFull]
  apply Measure.map_congr
  filter_upwards [T.canonicalTape_coherent μ hS] with x hx
  have e := congrFun (T.cliqueTape_decodeFull hx) (n+1)
  change stateOverwrite (B\S) (truncateState default H (T.decodeFull x),priv (x (n+1))) =
    truncateState default (H∪B) (T.decodeFull x)
  rw [← e]
  exact truncateState_attach default (T.headOverlap n) _

#print axioms CoordinateTree.canonical_snapshot_step

end InvariantsUniversality.Transport.CountableJunction




open MeasureTheory Set Function Finset ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)
  (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 420000 in
theorem EnumeratedJunction.canonical_snapshot_legacy
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (hCons : ∀ ⦃i j⦄, G.Adj i j →
      (μ i).map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    {n a : ℕ} (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a)
    (hc : (G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d) :
    ((E.onOriginalCliques.canonical (fun j ↦ μ (E.e j))).map
      (truncateState default (coordinatesOfCliques C (H.head n : Set I)))) =
    rootedJunctionPhysicalLaw (G.induce (H.head n : Set I)) (fun i ↦ C i.val)
      (fun i ↦ μ i.val) default ⟨r,hr⟩ := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := μ (E.e j)
  let _ : ∀ j, IsFiniteMeasure (m j) := fun j ↦ show IsFiniteMeasure (μ (E.e j)) from inferInstance
  let K := T.canonical m
  let s : (H.head n : Set I) := ⟨r,hr⟩
  let c (i : (H.head n : Set I)) : Set V := C i.val
  let p (i : (H.head n : Set I)) : Measure (CoordinateRecord (c i) X) := μ i.val
  have hS : T.SeparatorConsistent m := fun j ↦ hCons (E.parent_adj j)
  have hWhen (b : ℕ) (hb : b≤a) :
      K.map (truncateState default (T.headSet b)) =
        rootedProgramPrefixLaw c p default s ((List.range b).map (E.headEdge hr ha)) := by
    induction b with
    | zero =>
      change K.map (truncateState default (T.headSet 0)) = actualRootState default (μ r)
      rw [T.headSet_zero]
      have he := T.canonical_feasible m hS 0
      change K.map (stateRead (T.C 0)) = m 0 at he
      let F (a : CoordinateRecord (T.C 0) X) : ∀ d,X d := stateOverwrite (T.C 0) (default,a)
      have hF : Measurable F := (stateOverwrite_measurable (T.C 0)).comp
        (measurable_const.prodMk measurable_id)
      change K.map (F ∘ stateRead (T.C 0)) = _
      rw [← Measure.map_map hF (stateRead_measurable _),he]
      exact congrArg (fun i ↦ actualRootState default (μ i)) E.root_eq
    | succ b ih =>
      let l := (List.range b).map (E.headEdge hr ha)
      have hstep := T.canonical_snapshot_step m hS default b
      change (K.map (truncateState default (T.headSet b))).bind _ =
        K.map (truncateState default (T.headSet (b+1))) at hstep
      clear_value K
      rw [List.range_succ,List.map_append,List.map_singleton,rootedProgramPrefixLaw_snoc]
      rw [← hstep,ih (Nat.le_of_succ_le hb)]
      apply congrArg (fun q ↦ (rootedProgramPrefixLaw c p default s
        ((List.range b).map (E.headEdge hr ha))).bind q)
      let k (i j : I) := actualSeparatorStateStep (inter_subset_right : C i∩C j⊆C j) (μ j)
      change k (E.e (T.parent b)) (E.e (b+1)) =
        k (E.headEdge hr ha b).1.val (E.headEdge hr ha b).2.val
      have hp : ((E.headEdge hr ha b).1 : (H.head n : Set I)).val = E.e (E.T.parent b) :=
        E.vertexInHead_value hr ha ((Finset.mem_Iic.1 (E.T.parent b).property).trans (Nat.le_of_succ_le hb))
      have hq : ((E.headEdge hr ha b).2 : (H.head n : Set I)).val = E.e (b+1) :=
        E.vertexInHead_value hr ha hb
      rw [hp,hq]
  have ho := E.headEdges_are_rooted_order hG hr ha hc
  have hFin : (G.induce (H.head n : Set I)).IsTree := ⟨hc,hG.isAcyclic.induce _⟩
  have hR : ∀ d : V, ((G.induce (H.head n : Set I)).induce {i | d∈c i}).Preconnected := by
    intro d
    exact tree_runningIntersection_induced_subtree hG.isAcyclic C hRI hc.preconnected d
  rw [← E.headCoordinates ha]
  exact (hWhen a le_rfl).trans (finite_rooted_law_of_parent_first hFin c hR p default s _ ho.1 ho.2)

#print axioms EnumeratedJunction.canonical_snapshot_legacy

end InvariantsUniversality.Transport.CountableJunction


end
section


namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory Quotas
open InvariantsUniversality.Transport.ConditionalRead InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.InvariantEntropy
open InvariantsUniversality.Transport.EntropyEnvelope
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

omit [Countable V] in
/-- The all-clique output coordinates of a finite connected piece, without
requiring its cliques to exhaust the ambient coordinate tape. -/
theorem finiteProgramHeadCoordinates_eq (hG : G.IsTree) (C : I → Set V) (r : I) :
    stateHeadCoordinates C r (rootEdgeList G r) = coordinatesOfCliques C univ := by
  unfold stateHeadCoordinates
  rw [rootEdgeList_all_cliques_visited hG]

theorem finite_root_atomic_domination_on_coordinates
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
    (default : ∀ v,X v) (r : I)
    (ρ : Measure (∀ v,X v)) [IsFiniteMeasure ρ]
    (η : ℝ≥0∞) (hη : η≠0) (hFin : η≠∞)
    (hRoot : ρ.map (stateRead (C r))≤μ r)
    (hAtoms : ∀ e∈rootEdgeList G r,
      ∀ᵐ x ∂ρ, η≤conditionalStandard
        ((μ e.2).map (boundaryChildRead (inter_subset_right : C e.1∩C e.2⊆C e.2)))
        (stateRead (C e.1∩C e.2) x) {stateRead (C e.2\(C e.1∩C e.2)) x}) :
    ρ.map (truncateState default (coordinatesOfCliques C univ)) ≤
      η⁻¹^(Fintype.card I-1) • rootedJunctionPhysicalLaw G C μ default r := by
  have hI : ∀ pre post : List (I×I), rootEdgeList G r=pre++post →
      ρ.map (truncateState default (stateHeadCoordinates C r pre))≤
        η⁻¹^pre.length • rootedProgramPrefixLaw C μ default r pre := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro post h'
      change _ ≤ η⁻¹^0 • actualRootState default (μ r)
      rw [pow_zero,one_smul,stateHeadCoordinates_nil]
      unfold actualRootState truncateState
      have hW : Measurable (fun z => stateOverwrite (C r) (default,z)) :=
        (stateOverwrite_measurable _).comp (measurable_const.prodMk measurable_id)
      have hM := Measure.map_mono hRoot hW
      rw [Measure.map_map hW (stateRead_measurable _)] at hM
      exact hM
    | append_singleton pre e ih =>
      intro post h
      have h' : rootEdgeList G r=pre++e::post := by simpa only [List.append_assoc,List.singleton_append] using h
      have hm : e∈rootEdgeList G r := by rw [h']; exact List.mem_append_right _ (List.mem_cons_self ..)
      obtain ⟨_,hO⟩ := rootEdgeList_parent_first_overlap hG C hRI h'
      let P := rootedProgramPrefixLaw C μ default r pre
      have : IsFiniteMeasure P := ⟨(rootedProgramPrefixLaw_mass C μ default r pre).trans_lt
        (measure_lt_top (μ r) univ)⟩
      have hh := physical_state_atomic_attachment hO
        (inter_subset_right : C e.1∩C e.2⊆C e.2) default (μ e.2) ρ P η (η⁻¹^pre.length)
        hη hFin (ih _ h') (hAtoms e hm)
      rw [rootedProgramPrefixLaw_snoc,stateHeadCoordinates_snoc]
      simpa only [List.length_append,List.length_singleton,pow_succ] using hh
  change _ ≤ _ • rootedProgramPrefixLaw C μ default r (rootEdgeList G r)
  simpa only [finiteProgramHeadCoordinates_eq hG C r,rootEdgeList_length hG] using
    hI (rootEdgeList G r) [] (List.append_nil _).symm

theorem actual_finite_residual_KL_on_coordinates
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (μ ν : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ i j, G.Adj i j →
      (μ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    (hν : ∀ i j, G.Adj i j →
      (ν i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (ν j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ v,X v) (r : I) (K : ℝ) (hK : 1≤K)
    (hDom : ∀ i, ν i≤ENNReal.ofReal K • μ i) :
    let P := (rootedJunctionPhysicalLaw G C μ default r).map
      (stateRead (coordinatesOfCliques C univ))
    let Q := (rootedJunctionPhysicalLaw G C ν default r).map
      (stateRead (coordinatesOfCliques C univ))
    Q≪P ∧ Integrable (fun x => Real.log (Q.rnDeriv P x).toReal) Q ∧
      probabilityRelativeEntropy Q P≤ENNReal.ofReal ((Fintype.card I : ℝ)*Real.log K) := by
  let P (pre : List (I×I)) := rootedProgramPrefixLaw C μ default r pre
  let Q (pre : List (I×I)) := rootedProgramPrefixLaw C ν default r pre
  let H (pre : List (I×I)) := stateHeadCoordinates C r pre
  let Pm (pre : List (I×I)) := (P pre).map (stateRead (H pre))
  let Qm (pre : List (I×I)) := (Q pre).map (stateRead (H pre))
  have hp (pre : List (I×I)) : IsProbabilityMeasure (P pre) :=
    ⟨(rootedProgramPrefixLaw_mass C μ default r pre).trans measure_univ⟩
  have hq (pre : List (I×I)) : IsProbabilityMeasure (Q pre) :=
    ⟨(rootedProgramPrefixLaw_mass C ν default r pre).trans measure_univ⟩
  let _ : ∀ pre, IsProbabilityMeasure (Pm pre) := fun pre => prefixHeadLaw_isProbability C μ default r pre
  let _ : ∀ pre, IsProbabilityMeasure (Qm pre) := fun pre => prefixHeadLaw_isProbability C ν default r pre
  have hlog : 0≤Real.log K := Real.log_nonneg hK
  have hB : ∀ pre post : List (I×I), rootEdgeList G r=pre++post →
      Qm pre≪Pm pre ∧ Integrable (fun x => Real.log ((Qm pre).rnDeriv (Pm pre) x).toReal) (Qm pre) ∧
      probabilityRelativeEntropy (Qm pre) (Pm pre)≤ENNReal.ofReal ((pre.length+1 : ℝ)*Real.log K) := by
    intro pre
    induction pre using List.reverseRecOn with
    | nil =>
      intro post _
      have ez : H []=C r := stateHeadCoordinates_nil C r
      have eqP : Pm []=(μ r).map (restrictRecord (X := X) ez.subset) := by
        have e : stateRead (X := X) (H []) = restrictRecord ez.subset ∘ stateRead (C r) := rfl
        change (P []).map (stateRead (H []))=_
        rw [e,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _)]
        have h := actualRootState_root_law default (μ r)
        exact congrArg (fun z : Measure (CoordinateRecord (C r) X) => z.map (restrictRecord ez.subset)) h
      have eqQ : Qm []=(ν r).map (restrictRecord (X := X) ez.subset) := by
        have e : stateRead (X := X) (H []) = restrictRecord ez.subset ∘ stateRead (C r) := rfl
        change (Q []).map (stateRead (H []))=_
        rw [e,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _)]
        have h := actualRootState_root_law default (ν r)
        exact congrArg (fun z : Measure (CoordinateRecord (C r) X) => z.map (restrictRecord ez.subset)) h
      have hd : Qm []≤ENNReal.ofReal K • Pm [] := by
        rw [eqP,eqQ,← Measure.map_smul _ (measurable_restrictRecord _).aemeasurable]
        exact Measure.map_mono (hDom r) (measurable_restrictRecord _)
      refine ⟨Measure.absolutelyContinuous_of_le_smul hd,
        dominated_integrable_logRN _ _ K hK hd,?_⟩
      simpa using Quotas.probabilityRelativeEntropy_le_log_of_dominated _ _ K hK hd
    | append_singleton pre e ih =>
      intro post he
      have hf : rootEdgeList G r=pre++e::post := by simpa only [List.append_assoc,List.singleton_append] using he
      have hAdj : G.Adj e.1 e.2 := (mem_rootEdgeList.1 (by rw [hf]; exact List.mem_append_right _ (List.mem_cons_self ..))).1
      obtain ⟨hPar,ho⟩ := rootEdgeList_parent_first_overlap hG C hRI hf
      obtain ⟨hAC,hInt,hBound⟩ := ih _ hf
      let S := C e.1∩C e.2
      let B := C e.2
      let hS : S⊆B := inter_subset_right
      let A := H pre
      have hh : A∩B=S := ho
      let t := restrictRecord (X := X) (hh.symm.subset.trans inter_subset_left)
      have mt : Measurable t := measurable_restrictRecord _
      let L := (μ e.2).map (boundaryChildRead hS)
      let R := (ν e.2).map (boundaryChildRead hS)
      let _ : IsProbabilityMeasure L := ⟨by
        change ((μ e.2).map (boundaryChildRead hS)) univ=1
        rw [Measure.map_apply (measurable_boundaryChildRead hS) MeasurableSet.univ,preimage_univ,measure_univ]⟩
      let _ : IsProbabilityMeasure R := ⟨by
        change ((ν e.2).map (boundaryChildRead hS)) univ=1
        rw [Measure.map_apply (measurable_boundaryChildRead hS) MeasurableSet.univ,preimage_univ,measure_univ]⟩
      have hD : R≤ENNReal.ofReal K • L := by
        change (ν e.2).map (boundaryChildRead hS)≤ENNReal.ofReal K • (μ e.2).map (boundaryChildRead hS)
        rw [← Measure.map_smul _ (measurable_boundaryChildRead hS).aemeasurable]
        exact Measure.map_mono (hDom _) (measurable_boundaryChildRead hS)
      have hS₀ : (Pm pre).map t=L.fst := by
        have hp' := rootedProgramPrefixLaw_keeps_cliques hG C hRI μ default hμ r pre (e::post) hf e.1 hPar
        change (P pre).map (stateRead (C e.1))=μ e.1 at hp'
        change ((P pre).map (stateRead A)).map t=L.fst
        rw [Measure.map_map mt (stateRead_measurable A)]
        have hT : t ∘ stateRead A=restrictRecord (X := X) (inter_subset_left : S⊆C e.1) ∘
            stateRead (C e.1) := rfl
        rw [hT,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _),
          hp',hμ e.1 e.2 hAdj]
        change (μ e.2).map (restrictRecord hS)=((μ e.2).map (boundaryChildRead hS)).map Prod.fst
        rw [Measure.map_map measurable_fst (measurable_boundaryChildRead hS)]
        rfl
      have hR₀ : (Qm pre).map t=R.fst := by
        have hp' := rootedProgramPrefixLaw_keeps_cliques hG C hRI ν default hν r pre (e::post) hf e.1 hPar
        change (Q pre).map (stateRead (C e.1))=ν e.1 at hp'
        change ((Q pre).map (stateRead A)).map t=R.fst
        rw [Measure.map_map mt (stateRead_measurable A)]
        have hT : t ∘ stateRead A=restrictRecord (X := X) (inter_subset_left : S⊆C e.1) ∘
            stateRead (C e.1) := rfl
        rw [hT,← Measure.map_map (measurable_restrictRecord _) (stateRead_measurable _),
          hp',hν e.1 e.2 hAdj]
        change (ν e.2).map (restrictRecord hS)=((ν e.2).map (boundaryChildRead hS)).map Prod.fst
        rw [Measure.map_map measurable_fst (measurable_boundaryChildRead hS)]
        rfl
      have hDr : R.fst≤ENNReal.ofReal K • L.fst :=
        (Measure.map_mono hD measurable_fst).trans_eq (Measure.map_smul _ measurable_fst.aemeasurable)
      have step := parent_attach_residual_entropy (Pm pre) (Qm pre) t mt L R hS₀ hR₀ hAC
        (Measure.absolutelyContinuous_of_le_smul hD) hInt (dominated_integrable_logRN _ _ K hK hD)
        (dominated_integrable_logRN _ _ K hK hDr)
      let l := pre++[e]
      have eqH : H l=A∪B := stateHeadCoordinates_snoc C r pre e
      let φ : CoordinateRecord (H l) X ≃ᵐ CoordinateRecord A X × CoordinateRecord (B\S) X :=
        (restrictRecordEquiv (X := X) eqH).trans (actualHeadSplit hh)
      have hφP : (Pm l).map φ=(Pm pre) ⊗ₘ (stdCondKernel L).comap t mt := by
        change ((P l).map (stateRead (H l))).map φ=_
        rw [show P l=(P pre).bind (actualSeparatorStateStep hS (μ e.2)) from
          rootedProgramPrefixLaw_snoc C μ default r pre e,
          Measure.map_map φ.measurable (stateRead_measurable _)]
        have hComp : φ ∘ stateRead (X := X) (H l)=actualHeadSplit hh ∘ stateRead (A∪B) := by
          funext z
          change actualHeadSplit hh (restrictRecord eqH.symm.subset (stateRead (H l) z)) = _
          rfl
        rw [hComp,← Measure.map_map (actualHeadSplit hh).measurable (stateRead_measurable _)]
        exact actual_head_attachment_compProd hh hS (μ e.2) (P pre)
      have hφQ : (Qm l).map φ=(Qm pre) ⊗ₘ (stdCondKernel R).comap t mt := by
        change ((Q l).map (stateRead (H l))).map φ=_
        rw [show Q l=(Q pre).bind (actualSeparatorStateStep hS (ν e.2)) from
          rootedProgramPrefixLaw_snoc C ν default r pre e,
          Measure.map_map φ.measurable (stateRead_measurable _)]
        have hComp : φ ∘ stateRead (X := X) (H l)=actualHeadSplit hh ∘ stateRead (A∪B) := by
          funext z
          change actualHeadSplit hh (restrictRecord eqH.symm.subset (stateRead (H l) z)) = _
          rfl
        rw [hComp,← Measure.map_map (actualHeadSplit hh).measurable (stateRead_measurable _)]
        exact actual_head_attachment_compProd hh hS (ν e.2) (Q pre)
      have mac : (Qm l).map φ≪(Pm l).map φ := by rw [hφP,hφQ]; exact step.1
      have ac : Qm l≪Pm l := by
        have H := mac.map φ.symm.measurable
        simpa only [MeasurableEquiv.map_symm_map] using H
      have hent := logRN_measurableEmbedding φ φ.measurableEmbedding (Pm l) (Qm l) ac
      rw [hφP,hφQ] at hent
      have hi := hent.1.1 step.2.1
      have hEq := step.2.2
      rw [hent.2 hi] at hEq
      refine ⟨ac,hi,?_⟩
      calc
        _≤probabilityRelativeEntropy (Qm l) (Pm l)+probabilityRelativeEntropy R.fst L.fst := le_self_add
        _=probabilityRelativeEntropy (Qm pre) (Pm pre)+probabilityRelativeEntropy R L := hEq
        _≤ENNReal.ofReal ((pre.length+1 : ℝ)*Real.log K)+ENNReal.ofReal (Real.log K) :=
          add_le_add hBound (Quotas.probabilityRelativeEntropy_le_log_of_dominated L R K hK hD)
        _=_ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hlog) hlog]
          congr 1
          simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one]
          ring
  let f := rootEdgeList G r
  have hE : H f=coordinatesOfCliques C univ := finiteProgramHeadCoordinates_eq hG C r
  let e := restrictRecordEquiv (X := X) hE
  have eP : (Pm f).map e=(P f).map (stateRead (coordinatesOfCliques C univ)) := by
    rw [Measure.map_map e.measurable (stateRead_measurable _)]
    rfl
  have eQ : (Qm f).map e=(Q f).map (stateRead (coordinatesOfCliques C univ)) := by
    rw [Measure.map_map e.measurable (stateRead_measurable _)]
    rfl
  obtain ⟨hAC,hI,hU⟩ := hB f [] (List.append_nil _).symm
  have he := logRN_measurableEmbedding e e.measurableEmbedding (Pm f) (Qm f) hAC
  have hn := he.1.2 hI
  have ht := hU
  rw [← he.2 hI,eP,eQ] at ht
  rw [eP,eQ] at hn
  have hac := hAC.map e.measurable
  rw [eP,eQ] at hac
  refine ⟨hac,hn,ht.trans_eq ?_⟩
  rw [show f.length=Fintype.card I-1 from rootEdgeList_length hG r]
  have hp0 : 0<Fintype.card I := Fintype.card_pos_iff.2 ⟨r⟩
  have hN : (Fintype.card I-1)+1=Fintype.card I := Nat.sub_add_cancel hp0
  have hC := congrArg (fun n : ℕ => (n : ℝ)) hN
  push_cast at hC
  rw [hC]

theorem finite_junction_root_tiers_on_coordinates
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I)
    (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈actualJunctionFamily C μ)
    (η : ℝ≥0∞) (hη : 0<η) (hη₁ : η≤1) :
    let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
    let P₀ := rootedJunctionPhysicalLaw G C m default r₀
    let H := actualJunctionThreshold G C m η
    let read := stateRead (X := X) (coordinatesOfCliques C univ)
    ((π : Measure (∀ v,X v)).restrict H).map read ≤
      (↑(Fintype.card I)*η⁻¹^(Fintype.card I-1)) • (P₀.map read) ∧
    (π : Measure (∀ v,X v)) ((junctionBadEvent G C m)ᶜ\H)≤actualJunctionThin G C m η := by
  classical
  let _ := Fintype.ofFinite (JunctionArc G)
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let M := η⁻¹^(Fintype.card I-1)
  let P₀ := rootedJunctionPhysicalLaw G C m default r₀
  let A₀ := coordinatesOfCliques C univ
  let read := stateRead (X := X) A₀
  have mr : Measurable read := stateRead_measurable _
  let D (r : I) := {x : ∀ v,X v | ∀ e∈rootEdgeList G r,
    η≤junctionAtomOnChild C m e.1 e.2 (staticCliqueRead C e.2 x)}
  have mD (r : I) : MeasurableSet (D r) := by
    have eq : D r=⋂ (e : I×I) (_ : e∈rootEdgeList G r),
      {x : ∀ v,X v | η≤junctionAtomOnChild C m e.1 e.2 (staticCliqueRead C e.2 x)} := by
      ext x; simp [D]
    rw [eq]
    exact MeasurableSet.iInter (fun e => MeasurableSet.iInter (fun _ =>
      measurableSet_le measurable_const ((measurable_junctionAtomOnChild C m e.1 e.2).comp
        (measurable_staticCliqueRead C e.2))))
  have hD : actualJunctionThreshold G C m η=⋃ r,D r := by
    ext x
    rw [mem_iUnion]
    change (∃ r, ∀ e∈junctionOutward G r, η≤junctionPhysicalArcMass C m e x) ↔ _
    constructor
    · rintro ⟨r,hr⟩
      exact ⟨r,fun e he => hr ⟨e,(mem_rootEdgeList.1 he).1⟩ (mem_rootEdgeList.1 he).2⟩
    · rintro ⟨r,hr⟩
      exact ⟨r,fun e he => hr e.val (mem_rootEdgeList.2 ⟨e.property,he⟩)⟩
  have hUpper (r : I) : ((π : Measure (∀ v,X v)).restrict (D r)).map read ≤ M • P₀.map read := by
    have hd := finite_root_atomic_domination_on_coordinates hG C hRI m default r
      ((π : Measure (∀ v,X v)).restrict (D r)) η hη.ne' (ne_top_of_le_ne_top ENNReal.one_ne_top hη₁)
    rw [actual_canonical_root_independent hG C hRI m default hSep r r₀] at hd
    have hd' := Measure.map_mono (hd ?_ ?_) mr
    rw [Measure.map_smul _ mr.aemeasurable,Measure.map_map mr (truncateState_measurable default _)] at hd'
    have eq : read ∘ truncateState default A₀ = read :=
      funext (truncateState_read default (le_refl A₀))
    rwa [eq] at hd'
    · have hρ := congrArg (fun ν : ProbabilityMeasure (CoordinateRecord (C r) X) =>
        (ν : Measure (CoordinateRecord (C r) X))) (hπ r)
      change (π : Measure (∀ v,X v)).map (stateRead (C r))=m r at hρ
      rw [← hρ]
      exact Measure.map_mono Measure.restrict_le_self (stateRead_measurable _)
    · intro e he
      have h : ∀ᵐ x ∂(π : Measure (∀ v,X v)).restrict (D r), x∈D r :=
        (ae_restrict_iff' (mD r)).2 (Eventually.of_forall (fun _ hx => hx))
      exact h.mono (fun x hx => hx e he)
  refine ⟨?_,?_⟩
  · rw [hD]
    apply Measure.le_iff.2
    intro A hA
    rw [Measure.map_apply mr hA,Measure.restrict_apply (mr hA),Measure.smul_apply,smul_eq_mul,mul_assoc]
    have eq : read⁻¹' A∩(⋃ r,D r)=⋃ r,read⁻¹' A∩D r := Set.inter_iUnion (read⁻¹' A) D
    rw [eq]
    calc
      _ ≤ ∑' r, (π : Measure (∀ v,X v)) (read⁻¹' A∩D r) := measure_iUnion_le _
      _ = ∑ r, (((π : Measure (∀ v,X v)).restrict (D r)).map read) A := by
        rw [tsum_fintype]
        simp_rw [Measure.map_apply mr hA,Measure.restrict_apply (mr hA)]
      _ ≤ ∑ _r : I, M*(P₀.map read) A := Finset.sum_le_sum (fun r _ => by
        have H := Measure.le_iff'.1 (hUpper r) A
        rwa [Measure.smul_apply,smul_eq_mul] at H)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · have hh := quantitativeRootGood_thin_bound (junctionOutward G) (junctionPhysicalArcMass C m) η
      (π : Measure (∀ v,X v))
    rw [actualJunctionGood_eq hG C m,actualJunctionThin_fixed_marginals (G := G) C μ π hπ η] at hh
    exact hh

#print axioms finite_junction_root_tiers_on_coordinates
#print axioms finite_root_atomic_domination_on_coordinates
#print axioms actual_finite_residual_KL_on_coordinates

end InvariantsUniversality.Transport.JunctionGeometry

end
section


namespace InvariantsUniversality.Transport.JunctionGeometry
open MeasureTheory Set Filter Function ProbabilityTheory Quotas
open scoped MeasureTheory ProbabilityTheory Classical ENNReal BigOperators Topology

variable {I V : Type*} [Fintype I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)] {G : SimpleGraph I}

theorem finite_junction_retained_smallCaps_on_coordinates
    (hG : G.IsTree) (C : I→Set V) (hRI : ∀ d, (G.induce {i | d∈C i}).Preconnected)
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hSep : ∀ i j, G.Adj i j →
      ((μ i : Measure (CoordinateRecord (C i) X)).map (restrictRecord (inter_subset_left : C i∩C j⊆C i))) =
      ((μ j : Measure (CoordinateRecord (C j) X)).map (restrictRecord (inter_subset_right : C i∩C j⊆C j))))
    (default : ∀ v,X v) (r₀ : I)
    (ε : ℝ≥0∞) (he : 0<ε) :
    let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
    let B := junctionBadEvent G C m
    let read := stateRead (X := X) (coordinatesOfCliques C univ)
    let P₀ := (rootedJunctionPhysicalLaw G C m default r₀).map read
    ∃ d : ℝ≥0∞, 0<d ∧ ∀ π∈actualJunctionFamily C μ,
      ∀ A, MeasurableSet A → P₀ A≤d → ((π : Measure (∀ v,X v)).restrict Bᶜ).map read A≤ε := by
  let m (i : I) : Measure (CoordinateRecord (C i) X) := μ i
  let B := junctionBadEvent G C m
  let read := stateRead (X := X) (coordinatesOfCliques C univ)
  let P₀ := (rootedJunctionPhysicalLaw G C m default r₀).map read
  change ∃ d : ℝ≥0∞, 0<d ∧ ∀ π∈actualJunctionFamily C μ,
      ∀ A, MeasurableSet A → P₀ A≤d → ((π : Measure (∀ v,X v)).restrict Bᶜ).map read A≤ε
  by_cases h : (actualJunctionFamily C μ).Nonempty
  · obtain ⟨π₀,hπ₀⟩ := h
    let t (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((1/2:ℝ)^n)
    have ht (n : ℕ) : 0<t n := ENNReal.ofReal_pos.2 (pow_pos (by norm_num) _)
    have ht₁ (n : ℕ) : t n≤1 := by
      simpa [t] using ENNReal.ofReal_le_ofReal (pow_le_one₀ (by norm_num : 0≤(1/2:ℝ)) (by norm_num) (n := n))
    have hAnt : Antitone t := by
      intro a b hab
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hab)
    have hT : Tendsto t atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      change Tendsto (ENNReal.ofReal ∘ fun n : ℕ ↦ ((1/2:ℝ)^n)) atTop (𝓝 (ENNReal.ofReal 0))
      exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num))
    have htThin := actualJunctionThin_tendsto_zero (G := G) C μ π₀ hπ₀ t hAnt hT
    have hdε : 0<ε/2 := ENNReal.half_pos he.ne'
    obtain ⟨n,hn⟩ := (htThin.eventually (gt_mem_nhds hdε)).exists
    let M : ℝ≥0∞ := ↑(Fintype.card I)*(t n)⁻¹^(Fintype.card I-1)
    have hMf : M≠∞ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (ht n).ne'))
    refine ⟨(ε/2)/(M+1),ENNReal.div_pos hdε.ne' (ENNReal.add_ne_top.2 ⟨hMf,ENNReal.one_ne_top⟩),?_⟩
    intro π hπ A hA hPA
    let H := actualJunctionThreshold G C m (t n)
    obtain ⟨h1,h2⟩ := finite_junction_root_tiers_on_coordinates hG C hRI μ hSep default r₀ π hπ _ (ht n) (ht₁ n)
    have mr : Measurable read := stateRead_measurable _
    have hI : read⁻¹' A ∩ Bᶜ ⊆ (read⁻¹' A∩H) ∪ (Bᶜ\H) := by
      intro x hx
      by_cases hx' : x∈H
      · exact Or.inl ⟨hx.1,hx'⟩
      · exact Or.inr ⟨hx.2,hx'⟩
    have hB : (π : Measure (∀ v,X v)) (read⁻¹' A∩H)≤M*P₀ A := by
      have eq := Measure.le_iff'.1 h1 A
      change (((π : Measure (∀ v,X v)).restrict H).map read) A≤(M • P₀) A at eq
      rwa [Measure.map_apply mr hA,Measure.restrict_apply (mr hA),Measure.smul_apply,smul_eq_mul] at eq
    rw [Measure.map_apply mr hA,Measure.restrict_apply (mr hA)]
    calc
      _≤(π : Measure (∀ v,X v)) (read⁻¹' A∩H)+(π : Measure (∀ v,X v)) (Bᶜ\H) :=
        (measure_mono hI).trans (measure_union_le _ _)
      _≤M*P₀ A+ε/2 := add_le_add hB (h2.trans hn.le)
      _≤ε/2+ε/2 := add_le_add ((mul_le_mul' (show M≤M+1 from le_self_add) hPA).trans ENNReal.mul_div_le) le_rfl
      _=ε := ENNReal.add_halves _
  · exact ⟨1,zero_lt_one,fun π hπ ↦ (h ⟨π,hπ⟩).elim⟩

#print axioms finite_junction_retained_smallCaps_on_coordinates

end InvariantsUniversality.Transport.JunctionGeometry

end
section


open MeasureTheory Set Function
open InvariantsUniversality.Transport.JunctionGeometry
open scoped Classical ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I} {X : V → Type*} [Countable V]
  [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (C : I → Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]

abbrev HeadFlags (A : Finset I) := JunctionFlagVector (A : Set I)

noncomputable def observedHeadFlags (A : Finset I) : (∀ v,X v) → HeadFlags A :=
  junctionFullFlags (fun i : (A : Set I) ↦ C i.1) (fun i ↦ μ i.1)

def headBad (G : SimpleGraph I) (A : Finset I) : Set (∀ v,X v) :=
  observedHeadFlags C μ A ⁻¹' junctionBadFlags (G.induce (A : Set I))

theorem measurable_observedHeadFlags (A : Finset I) :
    Measurable (observedHeadFlags C μ A) := measurable_junctionFullFlags _ _

theorem measurableSet_headBad (G : SimpleGraph I) (A : Finset I) :
    MeasurableSet (headBad C μ G A) := measurableSet_junctionBadEvent _ _ _

abbrev headProjection (C : I → Set V) (A : Finset I) (x : ∀ v,X v) :
    CoordinateRecord (coordinatesOfCliques C (A : Set I)) X :=
  fun v ↦ x v.1

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem measurable_headProjection (A : Finset I) :
    Measurable (headProjection (X := X) C A) :=
  measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1

theorem headBad_iff_actual_edges (hG : G.IsTree) (A : Finset I)
    (hA : (G.induce (A : Set I)).Connected) (x : ∀ v,X v) :
    x∈headBad C μ G A ↔
      ∃ u v a b : (A : Set I), G.Adj u.1 v.1 ∧ G.Adj a.1 b.1 ∧
        observedHeadFlags C μ A x ⟨v,u⟩=true ∧ observedHeadFlags C μ A x ⟨b,a⟩=true ∧
        Disjoint (junctionCutSide G u.1 v.1) (junctionCutSide G a.1 b.1) := by
  change (∃ u v a b : (A : Set I), (G.induce (A : Set I)).Adj u v ∧
    (G.induce (A : Set I)).Adj a b ∧ _ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨u,v,a,b,hu,hb,hv,ha,hd⟩
    exact ⟨u,v,a,b,hu,hb,hv,ha,disjoint_head_cuts_disjoint_global hG hA u v a b hu hb hd⟩
  · rintro ⟨u,v,a,b,hu,hb,hv,ha,hd⟩
    refine ⟨u,v,a,b,hu,hb,hv,ha,Set.disjoint_left.2 fun z hz hz' ↦ ?_⟩
    exact Set.disjoint_left.1 hd ((junctionCutSide_induced_iff hG hA z u v hu).1 hz)
      ((junctionCutSide_induced_iff hG hA z a b hb).1 hz')

theorem headBad_mono (hG : G.IsTree) {A D : Finset I} (hAD : A⊆D)
    (hA : (G.induce (A : Set I)).Connected) (hD : (G.induce (D : Set I)).Connected) :
    headBad C μ G A ⊆ headBad C μ G D := by
  intro x hx
  obtain ⟨u,v,a,b,hu,hb,hv,ha,hd⟩ := (headBad_iff_actual_edges C μ hG A hA x).1 hx
  exact (headBad_iff_actual_edges C μ hG D hD x).2
    ⟨⟨u,hAD u.property⟩,⟨v,hAD v.property⟩,⟨a,hAD a.property⟩,⟨b,hAD b.property⟩,
      hu,hb,hv,ha,hd⟩

theorem head_bad_iff_no_allowed (hG : G.IsTree) (A : Finset I)
    (hA : (G.induce (A : Set I)).Connected) (x : ∀ v,X v) :
    x∈headBad C μ G A ↔
    ¬∃ root : (A : Set I), ∀ u v : (A : Set I), G.Adj u.1 v.1 →
      G.dist root.1 u.1 < G.dist root.1 v.1 →
        0 < junctionAtomOnChild C μ u.1 v.1 (staticCliqueRead C v.1 x) := by
  let htree : (G.induce (A : Set I)).IsTree := ⟨hA,hG.isAcyclic.induce _⟩
  have h := actual_bad_event_iff_no_allowed_root htree
    (fun i : (A : Set I) ↦ C i.1) (fun i ↦ μ i.1) x
  simp_rw [induced_tree_dist_eq hG hA.preconnected] at h
  exact h

/-- A finite head whose literal flags allow a root cannot see both
outward branches of an actual pair of disjoint forbidden cuts. -/
theorem headCoordinates_of_good_obstruction_pair (hG : G.IsTree)
    (A : Finset I) (hA : (G.induce (A : Set I)).Connected) (x : ∀ v,X v)
    (hx : x∉headBad C μ G A) {u v a b : I} (hu : G.Adj u v) (ha : G.Adj a b)
    (hD : Disjoint (junctionCutSide G u v) (junctionCutSide G a b))
    (hv : junctionZeroFlag C μ v u (staticCliqueRead C v x)=true)
    (hb : junctionZeroFlag C μ b a (staticCliqueRead C b x)=true) :
    coordinatesOfCliques C (A : Set I) ⊆ coordinatesOfCliques C (junctionCutSide G u v)ᶜ ∨
      coordinatesOfCliques C (A : Set I) ⊆ coordinatesOfCliques C (junctionCutSide G a b)ᶜ := by
  by_cases hL : ((A : Set I) ∩ junctionCutSide G u v).Nonempty
  · right
    have hR : ¬((A : Set I) ∩ junctionCutSide G a b).Nonempty := by
      intro hr
      obtain ⟨hu,hw,ha,hb'⟩ := two_cut_edges_inside_head hG hA.preconnected hu ha hD hL hr
      exact hx ((headBad_iff_actual_edges C μ hG A hA x).2
        ⟨⟨u,hu⟩,⟨v,hw⟩,⟨a,ha⟩,⟨b,hb'⟩,‹G.Adj u v›,‹G.Adj a b›,hv,hb,hD⟩)
    intro d hd
    obtain ⟨j,hj,hc⟩ := mem_coordinatesOfCliques.1 hd
    exact mem_coordinatesOfCliques.2 ⟨j,fun h ↦ hR ⟨j,hj,h⟩,hc⟩
  · left
    intro d hd
    obtain ⟨j,hj,hc⟩ := mem_coordinatesOfCliques.1 hd
    exact mem_coordinatesOfCliques.2 ⟨j,fun h ↦ hL ⟨j,hj,h⟩,hc⟩

#print axioms head_bad_iff_no_allowed
#print axioms headCoordinates_of_good_obstruction_pair

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Transfer
open scoped Classical ENNReal
namespace InvariantsUniversality.Transport.CountableJunction

variable {Ω : Type*} [MeasurableSpace Ω]

abbrev BorelEvent (Ω : Type*) [MeasurableSpace Ω] := {A : Set Ω // MeasurableSet A}

noncomputable def replayExcess (T : Set (ProbabilityMeasure Ω))
    (K : ProbabilityMeasure Ω → Measure Ω) (M : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (π : T) (A : BorelEvent Ω), ((π.val : Measure Ω) A.val - M * K π.val A.val)

theorem replayExcess_test (T : Set (ProbabilityMeasure Ω))
    (K : ProbabilityMeasure Ω → Measure Ω) (M : ℝ≥0∞)
    (π : ProbabilityMeasure Ω) (hπ : π∈T) {A : Set Ω} (mA : MeasurableSet A) :
    (π : Measure Ω) A - M * K π A ≤ replayExcess T K M := by
  exact le_trans
    (le_iSup (fun A : BorelEvent Ω ↦ (π : Measure Ω) A.val - M * K π A.val) ⟨A,mA⟩)
    (le_iSup (fun p : T ↦ ⨆ A : BorelEvent Ω,
      (p.val : Measure Ω) A.val - M * K p.val A.val) ⟨π,hπ⟩)

theorem replayExcess_rearrange (T : Set (ProbabilityMeasure Ω))
    (K : ProbabilityMeasure Ω → Measure Ω) (M : ℝ≥0∞)
    (π : ProbabilityMeasure Ω) (hπ : π∈T) {A : Set Ω} (mA : MeasurableSet A) :
    (π : Measure Ω) A ≤ replayExcess T K M + M * K π A :=
  tsub_le_iff_right.1 (replayExcess_test T K M π hπ mA)

theorem fixed_replay_phase_lower (T : Set (ProbabilityMeasure Ω))
    (K : ProbabilityMeasure Ω → Measure Ω) (M : ℝ≥0∞)
    (A : Stream → Set Ω) (mA : ∀ t, MeasurableSet (A t))
    (hDis : Pairwise (Disjoint on A))
    (π : Stream → ProbabilityMeasure Ω) (hπ : ∀ t, π t∈T)
    (τ : Measure Ω) [IsFiniteMeasure τ] (hK : ∀ t, K (π t)=τ)
    (b : ℝ≥0∞) (hb : ∀ t, b≤(π t : Measure Ω) (A t)) :
    b≤replayExcess T K M := by
  obtain ⟨t,ht⟩ := phase_event_null_for_any_reference A mA hDis τ
  have h := replayExcess_test T K M (π t) (hπ t) (mA t)
  rw [hK t,ht,mul_zero,tsub_zero] at h
  exact (hb t).trans h

theorem finite_witness_tail_from_phase (T : Set (ProbabilityMeasure Ω))
    (K : ProbabilityMeasure Ω → Measure Ω) (M : ℝ≥0∞)
    (B : ℕ → Set Ω) (hB : Monotone B) (n : ℕ)
    (hphase : ∀ π∈T, ∀ m≥n, ∃ A : Stream → Set Ω, ∃ γ : Stream → ProbabilityMeasure Ω,
      ∃ τ : Measure Ω, IsFiniteMeasure τ ∧
      (∀ t, MeasurableSet (A t)) ∧ Pairwise (Disjoint on A) ∧
      (∀ t, γ t∈T ∧ K (γ t)=τ ∧ (π : Measure Ω) (B m\B n)≤(γ t : Measure Ω) (A t))) :
    ∀ π∈T, (π : Measure Ω) ((⋃ m, B m)\B n)≤replayExcess T K M := by
  intro π hπ
  rw [Set.iUnion_sdiff, (show Monotone (fun m ↦ B m\B n) from
    fun _ _ h ↦ Set.sdiff_subset_sdiff_left (hB h)).measure_iUnion]
  apply iSup_le
  intro m
  by_cases hn : n≤m
  · obtain ⟨A,γ,τ,hτ,mA,hDis,h⟩ := hphase π hπ m hn
    exact fixed_replay_phase_lower T K M A mA hDis γ (fun t ↦ (h t).1) τ
      (fun t ↦ (h t).2.1) _ (fun t ↦ (h t).2.2)
  · rw [Set.sdiff_eq_empty.2 (hB (Nat.le_of_not_ge hn)),measure_empty]
    exact zero_le

#print axioms replayExcess_rearrange
#print axioms finite_witness_tail_from_phase

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function
open scoped ENNReal
namespace InvariantsUniversality.Transport.CountableJunction

variable {Ω : Type*} [MeasurableSpace Ω]

def UniformSmallOn (P : Measure Ω) (T : Set (ProbabilityMeasure Ω))
    (F : ProbabilityMeasure Ω → Measure Ω) : Prop :=
  ∀ ε : ℝ≥0∞, 0<ε → ∃ δ : ℝ≥0∞, 0<δ ∧
    ∀ π∈T, ∀ A : BorelEvent Ω, P A.val ≤ δ → F π A.val ≤ ε

theorem uniformSmallOn_restrict_retained_from_replay
    (T : Set (ProbabilityMeasure Ω)) (P : Measure Ω)
    (G : Set Ω) (Gₙ : ℕ → Set Ω) (mGₙ : ∀ n, MeasurableSet (Gₙ n))
    (hG : ∀ n, G⊆Gₙ n)
    (K : ℕ → Measure Ω → Measure Ω)
    (hRes : ∀ n (π : ProbabilityMeasure Ω), K n ((π : Measure Ω).restrict (Gₙ n)) =
      (K n π).restrict (Gₙ n))
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), M≠∞ ∧
      replayExcess T (fun π ↦ K n π) M≤ε)
    (hHead : ∀ n, UniformSmallOn P T (fun π ↦ K n ((π : Measure Ω).restrict (Gₙ n)))) :
    UniformSmallOn P T (fun π ↦ (π : Measure Ω).restrict G) := by
  intro ε hε
  have hε' : 0<ε/2 := ENNReal.half_pos hε.ne'
  obtain ⟨n,M,hM,hEx⟩ := hCut (ε/2) hε'
  have hN : M+1≠∞ := ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩
  have hd : 0<(ε/2)/(M+1) := ENNReal.div_pos hε'.ne' hN
  obtain ⟨δ,hδ,hh⟩ := hHead n _ hd
  refine ⟨δ,hδ,fun π hπ A hA ↦ ?_⟩
  have hK : K n ((π : Measure Ω).restrict (Gₙ n)) A.val ≤ (ε/2)/(M+1) := hh π hπ A hA
  have hK' : M * K n ((π : Measure Ω).restrict (Gₙ n)) A.val ≤ ε/2 :=
    (mul_le_mul' (show M≤M+1 from le_self_add) hK).trans ENNReal.mul_div_le
  have hTest := replayExcess_rearrange T (fun π ↦ K n π) M π hπ
    (A.property.inter (mGₙ n))
  rw [← Measure.restrict_apply A.property,← Measure.restrict_apply A.property,← hRes n π] at hTest
  exact ((Measure.restrict_mono (hG n) le_rfl) A.val).trans
    (hTest.trans ((add_le_add hEx hK').trans_eq (ENNReal.add_halves ε)))

theorem uniformSmallOn_physical_repair_from_replay
    (T : Set (ProbabilityMeasure Ω)) (P : Measure Ω)
    (G : Set Ω) (Gₙ : ℕ → Set Ω) (mGₙ : ∀ n, MeasurableSet (Gₙ n))
    (hG : ∀ n, G⊆Gₙ n)
    (K : ℕ → Measure Ω → Measure Ω)
    (hRes : ∀ n (π : ProbabilityMeasure Ω), K n ((π : Measure Ω).restrict (Gₙ n)) =
      (K n π).restrict (Gₙ n))
    (hAdd : ∀ n (ν ξ : Measure Ω), K n (ν+ξ) = K n ν+K n ξ)
    (hMono : ∀ n, Monotone (K n))
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), M≠∞ ∧
      replayExcess T (fun π ↦ K n π) M≤ε)
    (hHead : ∀ n, UniformSmallOn P T (fun π ↦ K n ((π : Measure Ω).restrict (Gₙ n))))
    (ρ : ProbabilityMeasure Ω → Measure Ω)
    (repair : ProbabilityMeasure Ω → ProbabilityMeasure Ω)
    (hPhysical : ∀ π∈T, repair π∈T ∧ (repair π : Measure Ω)=(π : Measure Ω).restrict G+ρ π)
    (hFill : ∀ n, UniformSmallOn P T (fun π ↦ K n (ρ π))) :
    UniformSmallOn P T (fun π ↦ (repair π : Measure Ω)) := by
  have hRet := uniformSmallOn_restrict_retained_from_replay T P G Gₙ mGₙ hG K hRes hCut hHead
  intro ε hε
  let e := ε/2
  have he : 0<e := ENNReal.half_pos hε.ne'
  have he₂ : 0<e/2 := ENNReal.half_pos he.ne'
  have he₄ : 0<e/2/2 := ENNReal.half_pos he₂.ne'
  obtain ⟨n,M,hM,hEx⟩ := hCut (e/2) he₂
  have hN : M+1≠∞ := ENNReal.add_ne_top.2 ⟨hM, ENNReal.one_ne_top⟩
  have hd : 0<(e/2/2)/(M+1) := ENNReal.div_pos he₄.ne' hN
  obtain ⟨δ₁,hδ₁,h₁⟩ := hRet e he
  obtain ⟨δ₂,hδ₂,h₂⟩ := hHead n _ hd
  obtain ⟨δ₃,hδ₃,h₃⟩ := hFill n _ hd
  let δ := min δ₁ (min δ₂ δ₃)
  refine ⟨δ,lt_min hδ₁ (lt_min hδ₂ hδ₃),fun π hπ A hA ↦ ?_⟩
  have hTail₁ : K n ((π : Measure Ω).restrict G) A.val ≤ (e/2/2)/(M+1) :=
    ((hMono n (Measure.restrict_mono (hG n) le_rfl)) A.val).trans
      (h₂ π hπ A (hA.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hTail₂ : K n (ρ π) A.val ≤ (e/2/2)/(M+1) :=
      h₃ π hπ A (hA.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have cap {t : ℝ≥0∞} (ht : t ≤ (e/2/2)/(M+1)) : M * t ≤ e/2/2 :=
    (mul_le_mul' (show M≤M+1 from le_self_add) ht).trans ENNReal.mul_div_le
  obtain ⟨hR,hR'⟩ := hPhysical π hπ
  have hs := replayExcess_rearrange T (fun π ↦ K n π) M (repair π) hR A.property
  simp only [hR',hAdd,Measure.add_apply, mul_add] at hs
  have hUpper : ρ π A.val ≤ e :=
    (show ρ π A.val≤((π : Measure Ω).restrict G+ρ π) A.val from
      by rw [Measure.add_apply]; exact le_add_self).trans
      (hs.trans ((add_le_add hEx (add_le_add (cap hTail₁) (cap hTail₂))).trans_eq
        (by rw [ENNReal.add_halves, ENNReal.add_halves])))
  change (repair π : Measure Ω) A.val ≤ ε
  rw [hR',Measure.add_apply]
  exact (add_le_add (h₁ π hπ A (hA.trans (min_le_left _ _))) hUpper).trans_eq (ENNReal.add_halves ε)

#print axioms uniformSmallOn_restrict_retained_from_replay
#print axioms uniformSmallOn_physical_repair_from_replay

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open scoped ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

def UniformSmallFamily (P : Measure A) (S : Set (Measure A)) : Prop :=
  ∀ ε : ℝ≥0∞,0<ε → ∃ d : ℝ≥0∞,0<d ∧
    ∀ ν∈S, ∀ A : BorelEvent A, P A.val≤d → ν A.val≤ε

/-- For a fixed physical Markov kernel, uniform small-cap control
passes from head sublaws to their actual canonical tail extensions. -/
theorem uniformSmallOn_bind_markov_kernel
    (P : Measure A) (S : Set (Measure A))
    (κ : Kernel A B) [IsMarkovKernel κ]
    (hMass : ∀ ν∈S, ν univ ≤ 1)
    (hCap : UniformSmallFamily P S) :
    UniformSmallFamily (κ ∘ₘ P) ((fun ν ↦ κ ∘ₘ ν) '' S) := by
  intro ε hε
  let t := min (ε/2) 1
  have ht : 0<t := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
  have ht' : t≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have ht₂ : t≤ε/2 := min_le_left _ _
  obtain ⟨d,hd,hh⟩ := hCap (ε/2) (ENNReal.half_pos hε.ne')
  refine ⟨d*t,ENNReal.mul_pos hd.ne' ht.ne',?_⟩
  rintro _ ⟨ν,hν,rfl⟩ E hE
  let f (a : A) := κ a E.val
  have mf : Measurable f := κ.measurable_coe E.property
  have hE' : (∫⁻ x,f x ∂P)≤d*t := by
    rwa [Measure.bind_apply E.property κ.aemeasurable] at hE
  let D := {a | t≤f a}
  have mD : MeasurableSet D := measurableSet_le measurable_const mf
  have hD : P D≤d :=
    calc P D ≤ (∫⁻ x,f x ∂P)/t := meas_ge_le_lintegral_div mf.aemeasurable ht.ne' ht'
      _ ≤ (d*t)/t := ENNReal.div_le_div_right hE' t
      _ = d := ENNReal.mul_div_cancel_right ht.ne' ht'
  have hOne (a : A) : f a≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  have hOn : (∫⁻ x in D,f x ∂ν) ≤ ε/2 := by
    calc
      _ ≤ ∫⁻ _ in D,(1 : ℝ≥0∞) ∂ν := lintegral_mono hOne
      _ = ν D := by rw [lintegral_const,Measure.restrict_apply_univ,one_mul]
      _ ≤ _ := hh ν hν ⟨D,mD⟩ hD
  have hOff : (∫⁻ x in Dᶜ,f x ∂ν) ≤ ε/2 := by
    have he : ∀ᵐ a ∂(ν).restrict Dᶜ, f a≤t :=
      (ae_restrict_iff' mD.compl).2 (Filter.Eventually.of_forall fun _ h ↦ le_of_not_ge h)
    calc
      _ ≤ ∫⁻ _ in Dᶜ,t ∂ν := lintegral_mono_ae he
      _ = t*ν Dᶜ := by rw [lintegral_const,Measure.restrict_apply_univ]
      _ ≤ t*1 := mul_le_mul' le_rfl ((measure_mono (subset_univ _)).trans (hMass ν hν))
      _ ≤ _ := by simpa only [mul_one] using ht₂
  change (κ ∘ₘ ν) E.val ≤ ε
  rw [Measure.bind_apply E.property κ.aemeasurable, ← lintegral_add_compl f mD]
  exact (add_le_add hOn hOff).trans_eq (ENNReal.add_halves ε)

#print axioms uniformSmallOn_bind_markov_kernel

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function Finset ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

omit [Countable V] in
theorem inducedHeadCoordinates_eq {A : Set I} :
    coordinatesOfCliques (fun i : A ↦ C i.val) univ = coordinatesOfCliques C A := by
  ext v
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := mem_coordinatesOfCliques.1 h
    exact mem_coordinatesOfCliques.2 ⟨i.val,i.property,hi⟩
  · intro h
    obtain ⟨i,hi,hv⟩ := mem_coordinatesOfCliques.1 h
    exact mem_coordinatesOfCliques.2 ⟨⟨i,hi⟩,mem_univ _,hv⟩

variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))

set_option backward.isDefEq.respectTransparency false in
theorem EnumeratedJunction.retainedReplay_finite_caps
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (hCons : ∀ ⦃i j⦄, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    {n a : ℕ} (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a)
    (hc : (G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d) :
    let T := E.onOriginalCliques
    let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
    let P₀ := T.canonical m
    let Gₙ := (headBad C (fun j ↦ (μ j).toMeasure) G (H.head n))ᶜ
    UniformSmallFamily P₀
      ((fun π : ProbabilityMeasure (∀ v,X v) ↦ T.physicalReplay m a (π.toMeasure.restrict Gₙ)) ''
        actualJunctionFamily C μ) := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
  let _ : ∀ j, IsFiniteMeasure (m j) := fun j ↦ show IsFiniteMeasure (μ (E.e j)).toMeasure from inferInstance
  let P₀ := T.canonical m
  let D := (headBad C (fun j ↦ (μ j).toMeasure) G (H.head n))ᶜ
  let U (i : (H.head n : Set I)) : Set V := C i.val
  let v (i : (H.head n : Set I)) : ProbabilityMeasure (CoordinateRecord (U i) X) := μ i.val
  let g := G.induce (H.head n : Set I)
  let s : (H.head n : Set I) := ⟨r,hr⟩
  let q : Measure (∀ d,X d) := rootedJunctionPhysicalLaw g U (fun i ↦ (v i).toMeasure) default s
  have hS : T.SeparatorConsistent m := fun j ↦ hCons (E.parent_adj j)
  have hHead : T.headSet a=coordinatesOfCliques C (H.head n : Set I) := E.headCoordinates ha
  let A₀ := coordinatesOfCliques U univ
  let f := stateRead (X := X) A₀
  let e : CoordinateRecord A₀ X ≃ᵐ T.HeadRecord (X := X) a :=
    restrictRecordEquiv (X := X) (inducedHeadCoordinates_eq.trans hHead.symm)
  have mf : Measurable f := stateRead_measurable _
  have hproj : e ∘ f = T.headProjection (X := X) a := by rfl
  have hAlias : ∀ ρ : Measure (∀ d,X d), (ρ.map f).map e=ρ.map (T.headProjection a) := by
    intro ρ
    rw [Measure.map_map e.measurable mf,hproj]
  have hTF : g.IsTree := ⟨hc,hG.isAcyclic.induce _⟩
  have hRun : ∀ d : V, (g.induce {i | d∈U i}).Preconnected :=
    tree_runningIntersection_induced_subtree hG.isAcyclic C hRI hc.preconnected
  have hQ : P₀.map f=q.map f := by
    have hSnap := E.canonical_snapshot_legacy (fun j ↦ (μ j).toMeasure) hG hRI
      (by intro i j hij; exact hCons hij) hr ha hc default
    change P₀.map (truncateState default (coordinatesOfCliques C (H.head n : Set I))) = q at hSnap
    rw [← hSnap,Measure.map_map mf (truncateState_measurable _ _)]
    congr 1
    exact (funext (truncateState_read default inducedHeadCoordinates_eq.le)).symm
  let N : Set (Measure (T.HeadRecord (X := X) a)) :=
    (fun π : ProbabilityMeasure (∀ d,X d) ↦ (π.toMeasure.restrict D).map (T.headProjection a)) ''
      actualJunctionFamily C μ
  have hCap : UniformSmallFamily (P₀.map (T.headProjection a)) N := by
    intro ε he
    obtain ⟨d,hd,hh⟩ := finite_junction_retained_smallCaps_on_coordinates hTF U hRun v
      (fun i j h ↦ hCons h) default s ε he
    refine ⟨d,hd,?_⟩
    rintro ρ ⟨π,hπ,rfl⟩ A hA
    have hπ' : π∈actualJunctionFamily U v := fun i ↦ hπ i.val
    have hE : q.map f (e ⁻¹' A.val)≤d := by
      rw [← hQ,← Measure.map_apply e.measurable A.property,hAlias]
      exact hA
    have hz := hh π hπ' _ (e.measurable A.property) hE
    change ((π.toMeasure.restrict D).map f) (e ⁻¹' A.val)≤ε at hz
    rwa [← Measure.map_apply e.measurable A.property,hAlias] at hz
  have hMass : ∀ ρ∈N, ρ univ≤1 := by
    rintro ρ ⟨π,hπ,rfl⟩
    rw [Measure.map_apply (T.measurable_headProjection a) MeasurableSet.univ,Set.preimage_univ]
    exact (Measure.le_iff'.1 Measure.restrict_le_self _).trans_eq measure_univ
  have res := uniformSmallOn_bind_markov_kernel (P₀.map (T.headProjection a)) N
    (T.physicalTailKernel m a) hMass hCap
  have eq : T.physicalTailKernel m a ∘ₘ (P₀.map (T.headProjection a))=P₀ :=
    T.canonical_replay m hS a
  rw [eq,Set.image_image] at res
  exact res

#print axioms EnumeratedJunction.retainedReplay_finite_caps

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

structure DiscardedCliqueSubbudget
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X)) where
  law : Measure (∀ d,X d)
  subprob : law univ ≤ 1
  subbudget : ∀ i, law.map (staticCliqueRead C i) ≤ (μ i).toMeasure

variable {μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X)}

instance (η : DiscardedCliqueSubbudget μ) : IsFiniteMeasure η.law :=
  ⟨η.subprob.trans_lt ENNReal.one_lt_top⟩

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem DiscardedCliqueSubbudget.mass_map (η : DiscardedCliqueSubbudget μ) (i : I) :
    (η.law.map (staticCliqueRead C i)) univ=η.law univ := by
  rw [Measure.map_apply (measurable_staticCliqueRead _ _) MeasurableSet.univ,Set.preimage_univ]

noncomputable def DiscardedCliqueSubbudget.normClique
    (η : DiscardedCliqueSubbudget μ) (hη : η.law univ≠0) (i : I) :
    ProbabilityMeasure (CoordinateRecord (C i) X) :=
  normalizeJunctionPart (η.law.map (staticCliqueRead C i)) ((η.mass_map i).trans_ne hη)

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem DiscardedCliqueSubbudget.normClique_eq
    (η : DiscardedCliqueSubbudget μ) (hη : η.law univ≠0) (i : I) :
    (η.normClique hη i).toMeasure=(η.law univ)⁻¹ • η.law.map (staticCliqueRead C i) := by
  change ((η.law.map (staticCliqueRead C i)) univ)⁻¹ • η.law.map (staticCliqueRead C i)=_
  rw [η.mass_map]

omit [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem DiscardedCliqueSubbudget.normClique_consistent
    (η : DiscardedCliqueSubbudget μ) (hη : η.law univ≠0) (i j : I) :
    (η.normClique hη i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
    (η.normClique hη j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)) := by
  rw [η.normClique_eq,η.normClique_eq,
    Measure.map_smul _ (measurable_restrictRecord _).aemeasurable,
    Measure.map_smul _ (measurable_restrictRecord _).aemeasurable,
    Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead _ _),
    Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead _ _)]
  rfl

variable {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

noncomputable def EnumeratedJunction.residualFill (η : DiscardedCliqueSubbudget μ) : Measure (∀ v,X v) :=
  if hη : η.law univ=0 then 0 else
    η.law univ • E.onOriginalCliques.canonical (fun j ↦ (η.normClique hη (E.e j)).toMeasure)

theorem EnumeratedJunction.residualFill_eq_zero (η : DiscardedCliqueSubbudget μ)
    (hη : η.law univ=0) : E.residualFill η=0 := by
  rw [EnumeratedJunction.residualFill,dite_eq_left hη]

theorem EnumeratedJunction.residualFill_eq_scaled (η : DiscardedCliqueSubbudget μ)
    (hη : η.law univ≠0) :
    E.residualFill η=η.law univ •
      E.onOriginalCliques.canonical (fun j ↦ (η.normClique hη (E.e j)).toMeasure) := by
  rw [EnumeratedJunction.residualFill,dite_eq_right hη]

theorem EnumeratedJunction.residualFill_univ (η : DiscardedCliqueSubbudget μ) :
    E.residualFill η univ=η.law univ := by
  unfold EnumeratedJunction.residualFill
  split
  · simp_all
  · rw [Measure.smul_apply,smul_eq_mul,E.onOriginalCliques.canonical_root_mass,
      show (η.normClique _ (E.e 0)).toMeasure univ=1 from measure_univ,mul_one]

theorem EnumeratedJunction.residualFill_cliques (η : DiscardedCliqueSubbudget μ) (i : I) :
    (E.residualFill η).map (staticCliqueRead C i) = η.law.map (staticCliqueRead C i) := by
  obtain ⟨j,rfl⟩ := E.e.surjective i
  by_cases hη : η.law univ=0
  · rw [EnumeratedJunction.residualFill,dite_eq_left hη,
      show η.law=0 from Measure.measure_univ_eq_zero.1 hη]
  · rw [EnumeratedJunction.residualFill,dite_eq_right hη]
    have hS : E.onOriginalCliques.SeparatorConsistent
        (fun j ↦ (η.normClique hη (E.e j)).toMeasure) :=
      fun j ↦ η.normClique_consistent hη _ _
    rw [Measure.map_smul _ (measurable_staticCliqueRead _ _).aemeasurable]
    change η.law univ • (E.onOriginalCliques.canonical (fun k ↦ (η.normClique hη (E.e k)).toMeasure)).map
      (staticCliqueRead E.onOriginalCliques.C j) = η.law.map (staticCliqueRead C (E.e j))
    rw [E.onOriginalCliques.canonical_feasible _ hS]
    change η.law univ • (η.normClique hη (E.e j)).toMeasure = _
    rw [η.normClique_eq,smul_smul,ENNReal.mul_inv_cancel hη (measure_ne_top _ _),one_smul]

#print axioms EnumeratedJunction.residualFill_cliques

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))

set_option backward.isDefEq.respectTransparency false in
theorem EnumeratedJunction.residualReplay_finite_caps
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    {n a : ℕ} (hr : r∈H.head n) (ha : ∀ j, E.e j∈H.head n ↔ j≤a)
    (hc : (G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d) :
    let T := E.onOriginalCliques
    let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
    let P₀ := T.canonical m
    UniformSmallFamily P₀
      (Set.range (fun η : DiscardedCliqueSubbudget μ ↦ T.physicalReplay m a (E.residualFill η))) := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
  let _ : ∀ j, IsFiniteMeasure (m j) := fun j ↦ show IsFiniteMeasure (μ (E.e j)).toMeasure from inferInstance
  let P₀ := T.canonical m
  let U (i : (H.head n : Set I)) : Set V := C i.val
  let v (i : (H.head n : Set I)) : Measure (CoordinateRecord (U i) X) := (μ i.val).toMeasure
  let g := G.induce (H.head n : Set I)
  let s : (H.head n : Set I) := ⟨r,hr⟩
  let q : Measure (∀ d,X d) := rootedJunctionPhysicalLaw g U v default s
  have hS : T.SeparatorConsistent m := fun j ↦ hCons _ _ (E.parent_adj j)
  have hHead : T.headSet a=coordinatesOfCliques C (H.head n : Set I) := E.headCoordinates ha
  let A₀ := coordinatesOfCliques U univ
  let f := stateRead (X := X) A₀
  let e : CoordinateRecord A₀ X ≃ᵐ T.HeadRecord (X := X) a :=
    restrictRecordEquiv (X := X) (inducedHeadCoordinates_eq.trans hHead.symm)
  have mf : Measurable f := stateRead_measurable _
  have heq : e ∘ f=T.headProjection (X := X) a := rfl
  have hAlias : ∀ ρ : Measure (∀ d,X d), (ρ.map f).map e=ρ.map (T.headProjection a) := by
    intro ρ
    rw [Measure.map_map e.measurable mf,heq]
  have hTF : g.IsTree := ⟨hc,hG.isAcyclic.induce _⟩
  have hRun : ∀ d : V, (g.induce {i | d∈U i}).Preconnected :=
    tree_runningIntersection_induced_subtree hG.isAcyclic C hRI hc.preconnected
  have hSnap (w : ∀ j, ProbabilityMeasure (CoordinateRecord (C j) X))
      (hW : ∀ i j, G.Adj i j →
        (w i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
        (w j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j))) :
      (T.canonical (fun j ↦ (w (E.e j)).toMeasure)).map f =
        (rootedJunctionPhysicalLaw g U (fun i ↦ (w i.val).toMeasure) default s).map f := by
    have eq := E.canonical_snapshot_legacy (fun j ↦ (w j).toMeasure) hG hRI
      (by intro i j hij; exact hW i j hij) hr ha hc default
    change (T.canonical (fun j ↦ (w (E.e j)).toMeasure)).map
      (truncateState default (coordinatesOfCliques C (H.head n : Set I))) =
        rootedJunctionPhysicalLaw g U (fun i ↦ (w i.val).toMeasure) default s at eq
    rw [← eq,Measure.map_map mf (truncateState_measurable _ _)]
    congr 1
    exact (funext (truncateState_read default inducedHeadCoordinates_eq.le)).symm
  have hQ : P₀.map f=q.map f := hSnap μ hCons
  let _ : ∀ i, IsProbabilityMeasure (v i) := fun i ↦ (μ i.val).prop
  let _ : IsProbabilityMeasure (q.map f) := ⟨by
    rw [Measure.map_apply mf MeasurableSet.univ,Set.preimage_univ]
    exact (rootedProgramPrefixLaw_mass U v default s (rootEdgeList g s)).trans measure_univ⟩
  let N : Set (Measure (T.HeadRecord (X := X) a)) :=
    Set.range (fun η : DiscardedCliqueSubbudget μ ↦ (E.residualFill η).map (T.headProjection a))
  have hCap : UniformSmallFamily (P₀.map (T.headProjection a)) N := by
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := unnormalized_residual_entropic_smallCap (q.map f)
      (Fintype.card (H.head n : Set I) : ℝ) (by positivity) ε hε
    refine ⟨δ,hδ,?_⟩
    rintro ρ ⟨η,rfl⟩ A hA
    have hE : q.map f (e ⁻¹' A.val)≤δ := by
      rw [← hQ,← Measure.map_apply e.measurable A.property,hAlias]
      exact hA
    change ((E.residualFill η).map (T.headProjection a)) A.val≤ε
    by_cases hη : η.law univ=0
    · simp [E.residualFill_eq_zero η hη]
    let z := η.law univ
    have hz : z≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top η.subprob
    have hzr : 0<z.toReal := ENNReal.toReal_pos hη hz
    have hzr₁ : z.toReal≤1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top η.subprob
    let w := η.normClique hη
    let wV (i : (H.head n : Set I)) := (w i.val).toMeasure
    let _ : ∀ i, IsProbabilityMeasure (wV i) := fun i ↦ (w i.val).prop
    let R : Measure (∀ d,X d) := rootedJunctionPhysicalLaw g U wV default s
    let Q : ProbabilityMeasure (CoordinateRecord A₀ X) := ⟨R.map f,⟨by
      rw [Measure.map_apply mf MeasurableSet.univ,Set.preimage_univ]
      exact (rootedProgramPrefixLaw_mass U wV default s (rootEdgeList g s)).trans measure_univ⟩⟩
    have hK_eq : ENNReal.ofReal (1/z.toReal)=z⁻¹ := by
      rw [one_div,← ENNReal.toReal_inv,ENNReal.ofReal_toReal (ENNReal.inv_ne_top.2 hη)]
    have hDom (i : (H.head n : Set I)) : wV i≤ENNReal.ofReal (1/z.toReal) • v i := by
      change (η.normClique hη i.val).toMeasure≤_
      rw [η.normClique_eq,hK_eq]
      exact smul_mono_right z⁻¹ (η.subbudget i.val)
    have hKL := (actual_finite_residual_KL_on_coordinates hTF U hRun v wV
      (fun i j h ↦ hCons _ _ h)
      (fun i j _ ↦ η.normClique_consistent hη i.val j.val) default s _
      ((le_div_iff₀ hzr).2 (by simpa using hzr₁)) hDom).2.2
    have hSmall := hh Q z.toReal ENNReal.toReal_nonneg hzr₁ (fun _ ↦ hKL)
      ⟨e ⁻¹' A.val,e.measurable A.property⟩ hE
    change (ENNReal.ofReal z.toReal • R.map f) (e ⁻¹' A.val)≤ε at hSmall
    rw [ENNReal.ofReal_toReal hz,← hSnap w (fun i j _ ↦ η.normClique_consistent hη i j),
      ← Measure.map_smul _ mf.aemeasurable,← Measure.map_apply e.measurable A.property,hAlias] at hSmall
    rw [E.residualFill_eq_scaled η hη]
    exact hSmall
  have hMass : ∀ ρ∈N, ρ univ≤1 := by
    rintro ρ ⟨η,rfl⟩
    rw [Measure.map_apply (T.measurable_headProjection a) MeasurableSet.univ,Set.preimage_univ,E.residualFill_univ]
    exact η.subprob
  have res := uniformSmallOn_bind_markov_kernel (P₀.map (T.headProjection a)) N
    (T.physicalTailKernel m a) hMass hCap
  have eq : T.physicalTailKernel m a ∘ₘ (P₀.map (T.headProjection a))=P₀ :=
    T.canonical_replay m hS a
  rw [eq] at res
  change UniformSmallFamily P₀ (Set.range
    (fun η : DiscardedCliqueSubbudget μ ↦ T.physicalReplay m a (E.residualFill η)))
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := res ε hε
  refine ⟨δ,hδ,?_⟩
  rintro ρ ⟨η,rfl⟩
  exact hh _ ⟨_,⟨η,rfl⟩,rfl⟩

#print axioms EnumeratedJunction.residualReplay_finite_caps

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

variable (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]

theorem observedHeadFlags_eq_of_agreement (A : Finset I)
    (x y : ∀ d,X d)
    (hxy : ∀ d∈coordinatesOfCliques C (A : Set I), x d=y d) :
    observedHeadFlags C μ A x=observedHeadFlags C μ A y := by
  unfold observedHeadFlags junctionFullFlags
  funext j
  congr 1
  funext d
  exact hxy d.val (mem_coordinatesOfCliques.2 ⟨j.1.val,j.1.property,d.property⟩)

set_option backward.isDefEq.respectTransparency false in
theorem EnumeratedJunction.headGood_factors
    {n a : ℕ} (ha : ∀ j, E.e j∈H.head n ↔ j≤a) (default : ∀ d,X d) :
    let T := E.onOriginalCliques
    ∃ B : Set (T.HeadRecord (X := X) a), MeasurableSet B ∧
      T.headProjection a ⁻¹' B=(headBad C μ G (H.head n))ᶜ := by
  let T := E.onOriginalCliques
  let W := stateOverwrite (X := X) (T.headSet a) ∘ fun z ↦ (default,z)
  have mW : Measurable W := (stateOverwrite_measurable _).comp (measurable_const.prodMk measurable_id)
  let D := (headBad C μ G (H.head n))ᶜ
  refine ⟨W ⁻¹' D,mW (measurableSet_headBad C μ G _).compl,?_⟩
  ext x
  have he := observedHeadFlags_eq_of_agreement μ (H.head n)
    (W (T.headProjection a x)) x (fun d hd ↦ by
      have h' : d∈T.headSet a := (E.headCoordinates ha).symm ▸ hd
      simp [W,stateOverwrite,CoordinateTree.headProjection,h'])
  change observedHeadFlags C μ (H.head n) (W (T.headProjection a x))∉
      junctionBadFlags (G.induce (H.head n : Set I)) ↔
    observedHeadFlags C μ (H.head n) x∉junctionBadFlags (G.induce (H.head n : Set I))
  rw [he]

set_option backward.isDefEq.respectTransparency false in
theorem EnumeratedJunction.replay_headGood_restriction
    {n a : ℕ} (ha : ∀ j, E.e j∈H.head n ↔ j≤a) (default : ∀ d,X d)
    (π : Measure (∀ d,X d)) :
    let T := E.onOriginalCliques
    let m (j : ℕ) : Measure (T.Clique (X := X) j) := μ (E.e j)
    let D := (headBad C μ G (H.head n))ᶜ
    T.physicalReplay m a (π.restrict D) = (T.physicalReplay m a π).restrict D := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := μ (E.e j)
  obtain ⟨B,mB,hB⟩ := E.headGood_factors μ ha default
  change T.physicalTail m ((π.restrict _).map (T.headProjection a)) =
    (T.physicalTail m (π.map (T.headProjection a))).restrict _
  rw [← hB,← Measure.restrict_map (T.measurable_headProjection a) mB,
    T.physicalTail_preserves_head_restrict m _ mB]

#print axioms EnumeratedJunction.replay_headGood_restriction

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))

noncomputable def EnumeratedJunction.discardedPart (D : Set (∀ v,X v))
    (π : actualJunctionFamily C μ) : DiscardedCliqueSubbudget μ where
  law := π.val.toMeasure.restrict D
  subprob := ((Measure.le_iff'.1 Measure.restrict_le_self) univ).trans_eq measure_univ
  subbudget i := by
    have h := congrArg ProbabilityMeasure.toMeasure (π.property i)
    change π.val.toMeasure.map (staticCliqueRead C i)=(μ i).toMeasure at h
    rw [← h]
    exact Measure.map_mono Measure.restrict_le_self (measurable_staticCliqueRead _ _)

noncomputable def EnumeratedJunction.repairOf
    (D : Set (∀ v,X v)) (mD : MeasurableSet D) (π : actualJunctionFamily C μ) :
    ProbabilityMeasure (∀ v,X v) :=
  let η := EnumeratedJunction.discardedPart μ D π
  let keep := π.val.toMeasure.restrict Dᶜ
  ⟨keep+E.residualFill η,⟨by
    rw [Measure.add_apply,E.residualFill_univ]
    change keep univ+(π.val.toMeasure.restrict D) univ=1
    rw [← Measure.add_apply,add_comm,Measure.restrict_add_restrict_compl mD]
    exact measure_univ⟩⟩

theorem EnumeratedJunction.repairOf_feasible
    (D : Set (∀ v,X v)) (mD : MeasurableSet D) (π : actualJunctionFamily C μ) :
    E.repairOf μ D mD π∈actualJunctionFamily C μ := by
  intro i
  apply Subtype.ext
  change (π.val.toMeasure.restrict Dᶜ+E.residualFill (EnumeratedJunction.discardedPart μ D π)).map
    (staticCliqueRead C i) = (μ i).toMeasure
  rw [Measure.map_add _ _ (measurable_staticCliqueRead C i),E.residualFill_cliques]
  change (π.val.toMeasure.restrict Dᶜ).map (staticCliqueRead C i)+
    (π.val.toMeasure.restrict D).map (staticCliqueRead C i) = (μ i).toMeasure
  rw [add_comm,← Measure.map_add _ _ (measurable_staticCliqueRead C i),
    Measure.restrict_add_restrict_compl mD]
  exact congrArg ProbabilityMeasure.toMeasure (π.property i)

theorem EnumeratedJunction.repairOf_fragment
    (D : Set (∀ v,X v)) (mD : MeasurableSet D) (π : actualJunctionFamily C μ) :
    Quotas.FragmentRepair (π.val.toMeasure D) π.val (E.repairOf μ D mD π) := by
  refine ⟨π.val.toMeasure.restrict Dᶜ,(EnumeratedJunction.discardedPart μ D π).law,
    E.residualFill (EnumeratedJunction.discardedPart μ D π),?_,rfl,?_,?_⟩
  · change π.val.toMeasure=π.val.toMeasure.restrict Dᶜ+π.val.toMeasure.restrict D
    rw [add_comm,Measure.restrict_add_restrict_compl mD]
  · exact (Measure.restrict_apply_univ _).le
  · rw [E.residualFill_univ]
    exact (Measure.restrict_apply_univ _).le

#print axioms EnumeratedJunction.repairOf_fragment
#print axioms EnumeratedJunction.repairOf_feasible

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)

noncomputable def EnumeratedJunction.headIndex (n : ℕ) := Classical.choose (E.head_exact n)

omit [Countable V] in
theorem EnumeratedJunction.headIndex_spec (n j : ℕ) : E.e j∈H.head n ↔ j≤E.headIndex n :=
  Classical.choose_spec (E.head_exact n) j

variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 380000 in
/-- Exact compact physical radius upper endpoint, using the actual
countable canonical law and all the original fixed clique budgets. -/
theorem EnumeratedJunction.compact_physical_repair
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (hr : ∀ n, r∈H.head n) (hc : ∀ n, (G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d)
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), M≠∞ ∧
      replayExcess (actualJunctionFamily C μ)
        (fun π ↦ E.onOriginalCliques.physicalReplay
          (fun j ↦ (μ (E.e j)).toMeasure) (E.headIndex n) π) M≤ε) :
    let P₀ := E.onOriginalCliques.canonical (fun j ↦ (μ (E.e j)).toMeasure)
    let S := actualJunctionFamily C μ
    let B := ⋃ n, headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
    let b := ⨆ π : S, π.val.toMeasure B
    ∃ U : Set (ProbabilityMeasure (∀ d,X d)), U⊆S ∧
      (∀ π∈U, π.toMeasure≪P₀) ∧
      (∀ π∈S, ∃ ν∈U, FragmentRepair b π ν) ∧
      let K := (fun π : ProbabilityMeasure (∀ d,X d) ↦
        toWeakSpace ℝ (Lp ℝ 1 P₀) (actualL1Density P₀ π.toMeasure)) '' U
      IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
  let _ : ∀ j, IsProbabilityMeasure (m j) := fun j ↦ show IsProbabilityMeasure (μ (E.e j)).toMeasure from inferInstance
  let P₀ := T.canonical m
  let _ : IsProbabilityMeasure P₀ := T.canonical_isProbability m
  let S := actualJunctionFamily C μ
  let D (n : ℕ) := headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
  let B := ⋃ n,D n
  let b := ⨆ π : S, π.val.toMeasure B
  let K (n : ℕ) := T.physicalReplay m (E.headIndex n)
  have mD (n : ℕ) : MeasurableSet (D n) := measurableSet_headBad C _ G (H.head n)
  have mB : MeasurableSet B := MeasurableSet.iUnion mD
  have hG' (n : ℕ) : Bᶜ⊆(D n)ᶜ := Set.compl_subset_compl.2 (subset_iUnion D n)
  let R (π : ProbabilityMeasure (∀ d,X d)) : ProbabilityMeasure (∀ d,X d) :=
    if hπ : π∈S then E.repairOf μ B mB ⟨π,hπ⟩ else π
  let F (π : ProbabilityMeasure (∀ d,X d)) : Measure (∀ d,X d) :=
    if hπ : π∈S then E.residualFill (EnumeratedJunction.discardedPart μ B ⟨π,hπ⟩) else 0
  have hRes (n : ℕ) (π : ProbabilityMeasure (∀ d,X d)) :
      K n (π.toMeasure.restrict (D n)ᶜ)=(K n π.toMeasure).restrict (D n)ᶜ :=
    E.replay_headGood_restriction (fun j ↦ (μ j).toMeasure)
      (E.headIndex_spec n) default π.toMeasure
  have hAdd (n : ℕ) (p q : Measure (∀ d,X d)) : K n (p+q)=K n p+K n q := by
    change T.physicalTail m ((p+q).map (T.headProjection _)) = _
    rw [Measure.map_add _ _ (T.measurable_headProjection _)]
    exact Measure.comp_add
  have hMono (n : ℕ) : Monotone (K n) := by
    intro p q hpq
    let κ := T.physicalTailKernel m (E.headIndex n)
    have h := Measure.map_mono hpq (T.measurable_headProjection (E.headIndex n))
    refine Measure.le_iff.2 (fun A hA ↦ ?_)
    change (κ ∘ₘ (p.map (T.headProjection _))) A ≤ (κ ∘ₘ (q.map (T.headProjection _))) A
    rw [Measure.bind_apply hA κ.aemeasurable,Measure.bind_apply hA κ.aemeasurable]
    exact lintegral_mono' h le_rfl
  have hHead (n : ℕ) : UniformSmallOn P₀ S (fun π ↦ K n (π.toMeasure.restrict (D n)ᶜ)) := by
    have hh := E.retainedReplay_finite_caps μ hG hRI
      (by intro i j hij; exact hCons i j hij) (hr n) (E.headIndex_spec n) (hc n) default
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hh ε hε
    exact ⟨δ,hδ,fun π hπ ↦ h _ ⟨π,hπ,rfl⟩⟩
  have hPhys (π : ProbabilityMeasure (∀ d,X d)) (hπ : π∈S) :
      R π∈S ∧ (R π).toMeasure=π.toMeasure.restrict Bᶜ+F π := by
    rw [show R π=E.repairOf μ B mB ⟨π,hπ⟩ from dite_eq_left hπ,
      show F π=E.residualFill (EnumeratedJunction.discardedPart μ B ⟨π,hπ⟩) from dite_eq_left hπ]
    exact ⟨E.repairOf_feasible μ B mB ⟨π,hπ⟩,rfl⟩
  have hFill (n : ℕ) : UniformSmallOn P₀ S (fun π ↦ K n (F π)) := by
    have hz := E.residualReplay_finite_caps μ hG hRI hCons
      (hr n) (E.headIndex_spec n) (hc n) default
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hz ε hε
    refine ⟨δ,hδ,fun π hπ A hA ↦ ?_⟩
    change K n (F π) A.val≤ε
    rw [show F π=E.residualFill (EnumeratedJunction.discardedPart μ B ⟨π,hπ⟩) from dite_eq_left hπ]
    exact h _ ⟨EnumeratedJunction.discardedPart μ B ⟨π,hπ⟩,rfl⟩ A hA
  have hSmall := uniformSmallOn_physical_repair_from_replay S P₀ Bᶜ (fun n ↦ (D n)ᶜ)
    (fun n ↦ (mD n).compl) hG' K hRes hAdd hMono hCut hHead F R hPhys hFill
  let S' := R '' S
  have hS' : S'⊆S := by
    rintro ν ⟨π,hπ,rfl⟩
    exact (hPhys π hπ).1
  have hCap : SmallCap P₀ (eventRead ∘ ProbabilityMeasure.toMeasure '' S') := by
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := hSmall ε hε
    refine ⟨δ,hδ,?_⟩
    rintro _ ⟨ν,⟨π,hπ,rfl⟩,rfl⟩ A hA
    exact h π hπ ⟨A.val,A.property⟩ hA
  let p := staticCliqueRead (X := X) C
  let budget (j : I) := (μ j).toMeasure
  have hFamily : S= FixedBudgets p budget := actualJunctionFamily_fixedBudget_eq C μ
  have mf (j : I) : Measurable (p j) := measurable_staticCliqueRead C j
  have fsub : S'⊆FixedBudgets p budget := hFamily ▸ hS'
  obtain ⟨hIn,hAC,hK,hMet,hConv⟩ :=
    fixedBudget_weakCompact_convex_envelope P₀ p mf budget S' fsub hCap
  let U := FixedBudgets p budget ∩ {ν : ProbabilityMeasure (∀ d,X d) |
    ∀ A : Quotas.Event (∀ d,X d), ν.toMeasure A.val≤⨆ σ∈S',σ.toMeasure A.val}
  refine ⟨U,?_,hAC,?_,hK,hMet,hConv⟩
  · intro ν hν
    change ν∈S
    rw [hFamily]
    exact hν.1
  intro π hπ
  refine ⟨R π,hIn ⟨π,hπ,rfl⟩,?_⟩
  rw [show R π=E.repairOf μ B mB ⟨π,hπ⟩ from dite_eq_left hπ]
  exact JunctionFragmentRepair_mono (le_iSup (fun x : S ↦ x.val.toMeasure B) ⟨π,hπ⟩)
    (E.repairOf_fragment μ B mB ⟨π,hπ⟩)

#print axioms EnumeratedJunction.compact_physical_repair

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Filter
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
open scoped MeasureTheory ProbabilityTheory Classical

namespace InvariantsUniversality.Transport.CountableJunction
variable {I V : Type*} [Countable I] [Countable V]
    {X : V→Type*} [∀ v, MeasurableSpace (X v)] [∀ v, StandardBorelSpace (X v)]
    [∀ v, Nonempty (X v)]

theorem two_original_nonatom_branches_with_fixed_sides
    {J : Type*} (C : J→Set V) (w : ∀ i, Measure (CoordinateRecord (C i) X))
    {M U W : Set V} (hI : (M∪U)∩(M∪W)⊆M)
    (cover : ∀ v, v∈(M∪U)∪(M∪W))
    (P : Measure (CoordinateRecord M X)) [IsFiniteMeasure P]
    (L : Measure (CoordinateRecord U X)) [IsFiniteMeasure L]
    (R : Measure (CoordinateRecord W X)) [IsFiniteMeasure R]
    (hML : P.map (restrictRecord (inter_subset_left : M∩U⊆M))=
      L.map (restrictRecord (inter_subset_right : M∩U⊆U)))
    (hMR : P.map (restrictRecord (inter_subset_left : M∩W⊆M))=
      R.map (restrictRecord (inter_subset_right : M∩W⊆W)))
    (j k : J) (hJU : C j⊆U) (hKW : C k⊆W) (hOJ : M∩U⊆C j) (hOK : M∩W⊆C k)
    (origJ : Measure (CoordinateRecord (C j) X)) [IsFiniteMeasure origJ]
    (origK : Measure (CoordinateRecord (C k) X)) [IsFiniteMeasure origK]
    (hDomJ : L.map (restrictRecord hJU)≤origJ) (hDomK : R.map (restrictRecord hKW)≤origK)
    (hZeroJ : original_nonatom_child_slice hOJ origJ (L.map (restrictRecord hJU)))
    (hZeroK : original_nonatom_child_slice hOK origK (R.map (restrictRecord hKW)))
    (side : ∀ i, (∃ h : C i⊆M, P.map (restrictRecord h)=w i) ∨
      (∃ h : C i⊆U, L.map (restrictRecord h)=w i) ∨
      (∃ h : C i⊆W, R.map (restrictRecord h)=w i)) :
    ∃ Θ : (∀ v,X v)→Stream, ∃ γ : Stream→Measure (∀ v,X v),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (∀ i, (γ t).map (fun (z : ∀ v,X v) (p : C i) => z p.1)=w i) ∧
        (γ t) univ=P univ ∧ (∀ᵐ x ∂γ t, Θ x=t) ∧
      (∀ s, (γ t).map (fun (z : ∀ v, X v) (i : (M∪U : Set V)) ↦ z i.1) =
        (γ s).map (fun (z : ∀ v, X v) (i : (M∪U : Set V)) ↦ z i.1)) ∧
      (∀ s, (γ t).map (fun (z : ∀ v, X v) (i : (M∪W : Set V)) ↦ z i.1) =
        (γ s).map (fun (z : ∀ v, X v) (i : (M∪W : Set V)) ↦ z i.1)) := by
  obtain ⟨L',hLF,hLP,hLL,hDL⟩ := physical_screened_side_from_local_flag hJU hOJ
    P L origJ hML hDomJ hZeroJ
  obtain ⟨R',hRF,hRP,hRR,hDR⟩ := physical_screened_side_from_local_flag hKW hOK
    P R origK hMR hDomK hZeroK
  have hdL : ∀ᵐ z ∂L'.map (restrictRecord (subset_union_left : M⊆M∪U)),
    NullSingletonClass (conditionalStandard
      (observationLaw L' (restrictRecord (subset_union_left : M⊆M∪U))) z) := hLP.symm ▸ hDL
  have hdR : ∀ᵐ z ∂R'.map (restrictRecord (subset_union_left : M⊆M∪W)),
    NullSingletonClass (conditionalStandard
      (observationLaw R' (restrictRecord (subset_union_left : M⊆M∪W))) z) := hRP.symm ▸ hDR
  have hSides (i : J) :
      (∃ h : C i⊆M∪U, L'.map (restrictRecord h)=w i) ∨
      (∃ h : C i⊆M∪W, R'.map (restrictRecord h)=w i) := by
    obtain ⟨h,hw⟩ | ⟨h,hw⟩ | ⟨h,hw⟩ := side i
    · refine Or.inl ⟨h.trans subset_union_left,?_⟩
      have e := restrictRecord_compose (X := X) (subset_union_left : M⊆M∪U) h
      rw [← e,← Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),hLP,hw]
    · refine Or.inl ⟨h.trans subset_union_right,?_⟩
      have e := restrictRecord_compose (X := X) (subset_union_right : U⊆M∪U) h
      rw [← e,← Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),hLL,hw]
    · refine Or.inr ⟨h.trans subset_union_right,?_⟩
      have e := restrictRecord_compose (X := X) (subset_union_right : W⊆M∪W) h
      rw [← e,← Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),hRR,hw]
  let C' : J ⊕ Bool → Set V := Sum.elim C (fun s ↦ if s then M∪U else M∪W)
  let w' (i : J ⊕ Bool) : Measure (CoordinateRecord (C' i) X) :=
    match i with
    | .inl i => w i
    | .inr true => L'
    | .inr false => R'
  have hSides' (i : J ⊕ Bool) :
      (∃ h : C' i⊆M∪U, L'.map (restrictRecord h)=w' i) ∨
      (∃ h : C' i⊆M∪W, R'.map (restrictRecord h)=w' i) := by
    rcases i with i | i
    · exact hSides i
    · cases i
      · exact Or.inr ⟨Subset.rfl,Measure.map_id⟩
      · exact Or.inl ⟨Subset.rfl,Measure.map_id⟩
  obtain ⟨Θ,γ,hm,hγ,h⟩ := global_phase_of_screened_sides C' w'
    (subset_union_left : M⊆M∪U) (subset_union_left : M⊆M∪W) hI cover
    L' R' (hLP.trans hRP.symm) hdL hdR hSides'
  refine ⟨Θ,γ,hm,hγ,fun t => ⟨fun i ↦ (h t).1 (.inl i),(h t).2.1.trans ?_,
    (h t).2.2,fun s ↦ ((h t).1 (.inr true)).trans (((h s).1 (.inr true)).symm),
    fun s ↦ ((h t).1 (.inr false)).trans (((h s).1 (.inr false)).symm)⟩⟩
  rw [← hLP,Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,Set.preimage_univ]

theorem actual_countable_tree_conflicting_slice_phase
    {G : SimpleGraph I} (hG : G.IsTree) (C : I→Set V)
    (hRI : ∀ d : V, (G.induce {v | d∈C v}).Preconnected)
    (covers : ∀ d : V, ∃ i, d∈C i)
    (μ σ : ∀ i, Measure (CoordinateRecord (C i) X))
    [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (σ i)]
    (hDom : ∀ i, σ i≤μ i)
    (hSep : ∀ i j, G.Adj i j →
      (σ i).map (restrictRecord (inter_subset_left : C i∩C j⊆C i)) =
      (σ j).map (restrictRecord (inter_subset_right : C i∩C j⊆C j)))
    {u v a b : I} (hu : G.Adj u v) (ha : G.Adj a b)
    (hdis : Disjoint (junctionCutSide G u v) (junctionCutSide G a b))
    (hZeroL : original_nonatom_child_slice (inter_subset_right : C u∩C v⊆C v) (μ v) (σ v))
    (hZeroR : original_nonatom_child_slice (inter_subset_right : C a∩C b⊆C b) (μ b) (σ b)) :
    ∃ Θ : (∀ v,X v)→Stream, ∃ γ : Stream→Measure (∀ v,X v),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (∀ i, (γ t).map (fun (z : ∀ v,X v) (p : C i) => z p.1)=σ i) ∧
        (γ t) univ=(σ v) univ ∧ (∀ᵐ z ∂γ t, Θ z=t) ∧
      (∀ D : Set V, (D⊆coordinatesOfCliques C (junctionCutSide G u v)ᶜ ∨
        D⊆coordinatesOfCliques C (junctionCutSide G a b)ᶜ) → ∀ s,
        (γ t).map (fun (z : ∀ x,X x) (d : D) ↦ z d.1) =
          (γ s).map (fun (z : ∀ x,X x) (d : D) ↦ z d.1)) := by
  classical
  let L := junctionCutSide G u v
  let R := junctionCutSide G a b
  let U := coordinatesOfCliques C L
  let W := coordinatesOfCliques C R
  have inc {D : Set I} {i : I} (h : i∈D) : C i⊆coordinatesOfCliques C D :=
    fun _ hx => mem_coordinatesOfCliques.2 ⟨i,h,hx⟩
  have hv : v∈L := junctionCutSide_contains_final u v
  have hb : b∈R := junctionCutSide_contains_final a b
  obtain ⟨PL,hPL,hwL⟩ := countable_tree_connected_subtree_clique_completion hG C hRI σ hSep
    (junctionCutSide_connected (G := G) u v)
  obtain ⟨PR,hPR,hwR⟩ := countable_tree_connected_subtree_clique_completion hG C hRI σ hSep
    (junctionCutSide_connected (G := G) a b)
  have hwLv : PL.map (restrictRecord (inc hv))=σ v := hwL v hv
  have hwRb : PR.map (restrictRecord (inc hb))=σ b := hwR b hb
  suffices hMid :
      ∃ (M : Set V) (P : Measure (CoordinateRecord M X)),
        IsFiniteMeasure P ∧
        ((M∪U)∩(M∪W)⊆M) ∧ (∀ x, x∈(M∪U)∪(M∪W)) ∧
        M∩U=C u∩C v ∧ M∩W=C a∩C b ∧
        coordinatesOfCliques C Lᶜ ⊆ M∪W ∧ coordinatesOfCliques C Rᶜ ⊆ M∪U ∧
        P.map (restrictRecord (inter_subset_left : M∩U⊆M)) =
          PL.map (restrictRecord (inter_subset_right : M∩U⊆U)) ∧
        P.map (restrictRecord (inter_subset_left : M∩W⊆M)) =
          PR.map (restrictRecord (inter_subset_right : M∩W⊆W)) ∧
        (∀ i, i∈L ∨ i∈R ∨ ∃ h : C i⊆M, P.map (restrictRecord h)=σ i) by
    obtain ⟨M,P,hP,hI,hCov,hOL,hOR,hLW,hRU,hML,hMR,hSide⟩ := hMid
    have hCJ : M∩U⊆C v := hOL.subset.trans inter_subset_right
    have hCK : M∩W⊆C b := hOR.subset.trans inter_subset_right
    have hZeroJ : original_nonatom_child_slice hCJ (μ v) (PL.map (restrictRecord (inc hv))) := by
      rw [hwLv]
      exact original_nonatom_child_slice_eq hOL hCJ inter_subset_right (μ v) (σ v) hZeroL
    have hZeroK : original_nonatom_child_slice hCK (μ b) (PR.map (restrictRecord (inc hb))) := by
      rw [hwRb]
      exact original_nonatom_child_slice_eq hOR hCK inter_subset_right (μ b) (σ b) hZeroR
    obtain ⟨Θ,γ,hm,hγ,hs⟩ := two_original_nonatom_branches_with_fixed_sides C σ hI hCov
      P PL PR hML hMR v b (inc hv) (inc hb) hCJ hCK (μ v) (μ b)
      (hwLv.symm ▸ hDom v) (hwRb.symm ▸ hDom b) hZeroJ hZeroK (by
        intro i
        obtain h | h | h := hSide i
        · exact Or.inr (Or.inl ⟨inc h,hwL i h⟩)
        · exact Or.inr (Or.inr ⟨inc h,hwR i h⟩)
        · exact Or.inl h)
    have hp : P univ=(σ v) univ := calc
      P univ=PL univ := by
        have h := congrArg (fun ρ : Measure (CoordinateRecord (M∩U) X) => ρ univ) hML
        simpa only [Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,Set.preimage_univ] using h
      _=(σ v) univ := by
        have h := congrArg (fun ρ : Measure (CoordinateRecord (C v) X) => ρ univ) hwLv
        simpa only [Measure.map_apply (measurable_restrictRecord _) MeasurableSet.univ,Set.preimage_univ] using h
    refine ⟨Θ,γ,hm,hγ,fun t => ⟨(hs t).1,(hs t).2.1.trans hp,(hs t).2.2.1,?_⟩⟩
    intro D hD s
    rcases hD with hL | hR
    · let h := hL.trans hLW
      have e := congrArg (Measure.map (restrictRecord h)) ((hs t).2.2.2.2 s)
      rw [Measure.map_map (measurable_restrictRecord h) (measurable_pi_iff.2 (fun _ ↦ measurable_pi_apply _)),
        Measure.map_map (measurable_restrictRecord h) (measurable_pi_iff.2 (fun _ ↦ measurable_pi_apply _))] at e
      exact e
    · let h := hR.trans hRU
      have e := congrArg (Measure.map (restrictRecord h)) ((hs t).2.2.2.1 s)
      rw [Measure.map_map (measurable_restrictRecord h) (measurable_pi_iff.2 (fun _ ↦ measurable_pi_apply _)),
        Measure.map_map (measurable_restrictRecord h) (measurable_pi_iff.2 (fun _ ↦ measurable_pi_apply _))] at e
      exact e
  by_cases hEdge : s(u,v)=s(a,b)
  · obtain ⟨e₁,e₂⟩ := disjoint_cut_same_edge_opposite hdis hEdge
    have hRC : R=Lᶜ := by
      change junctionCutSide G a b=(junctionCutSide G u v)ᶜ
      rw [← e₁,← e₂,junctionCutSide_complement hG hu]
    have hWU : U∩W=C u∩C v := by
      change coordinatesOfCliques C L ∩ coordinatesOfCliques C R=_
      rw [hRC]
      exact junctionCutSide_coordinate_overlap hG C hRI hu
    let M := C u∩C v
    have hMU : M⊆U := hWU.symm.subset.trans inter_subset_left
    have hMW : M⊆W := hWU.symm.subset.trans inter_subset_right
    have hMU' : M∩U=M := inter_eq_left.2 hMU
    have hMW' : M∩W=M := inter_eq_left.2 hMW
    let P := (σ v).map (restrictRecord (inter_subset_right : M⊆C v))
    have huR : u∈R := by
      rw [hRC]
      exact junctionCutSide_excludes_initial hG hu
    have hwu : PR.map (restrictRecord (inc huR))=σ u := hwR u huR
    have hPR' : PR.map (restrictRecord hMW)=P := by
      rw [record_map_via_clique (inc huR) (inter_subset_left : M⊆C u) hwu]
      exact hSep u v hu
    have hPL' : PL.map (restrictRecord hMU)=P :=
      record_map_via_clique (inc hv) (inter_subset_right : M⊆C v) hwLv
    refine ⟨M,P,inferInstance,?_,?_,hMU',?_,?_,?_,?_,?_,?_⟩
    · rw [union_eq_right.2 hMU,union_eq_right.2 hMW,hWU]
    · intro x
      obtain ⟨i,hi⟩ := covers x
      by_cases h : i∈L
      · exact Or.inl (Or.inr (inc h hi))
      · have h' : i∈R := hRC.symm ▸ h
        exact Or.inr (Or.inr (inc h' hi))
    · exact hMW'.trans (by change C u∩C v=C a∩C b; rw [e₁,e₂,inter_comm])
    · rw [← hRC]; exact subset_union_right
    · rw [hRC,compl_compl]; exact subset_union_right
    · calc
        P.map (restrictRecord (inter_subset_left : M∩U⊆M)) =
            (PL.map (restrictRecord hMU)).map (restrictRecord (inter_subset_left : M∩U⊆M)) :=
          congrArg (fun ρ : Measure (CoordinateRecord M X) =>
            ρ.map (restrictRecord (inter_subset_left : M∩U⊆M))) hPL'.symm
        _=PL.map (restrictRecord (inter_subset_right : M∩U⊆U)) := by
          rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
    · calc
        P.map (restrictRecord (inter_subset_left : M∩W⊆M)) =
            (PR.map (restrictRecord hMW)).map (restrictRecord (inter_subset_left : M∩W⊆M)) :=
          congrArg (fun ρ : Measure (CoordinateRecord M X) =>
            ρ.map (restrictRecord (inter_subset_left : M∩W⊆M))) hPR'.symm
        _=PR.map (restrictRecord (inter_subset_right : M∩W⊆W)) := by
          rw [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),restrictRecord_compose]
    · intro i
      by_cases h : i∈L
      · exact Or.inl h
      · exact Or.inr (Or.inl (hRC.symm ▸ h))
  · let D := (L∪R)ᶜ
    let M := coordinatesOfCliques C D
    obtain ⟨huD,haD,hc,hDU,hDW,_,_,ho⟩ := disjoint_cut_middle_certificate hG C hRI hu ha hdis hEdge
    obtain ⟨P,hP,hPcl⟩ := countable_tree_connected_subtree_clique_completion hG C hRI σ hSep hc
    have hOL : M∩U=C u∩C v := by
      have hop := junctionCutSide_coordinate_overlap hG C hRI hu
      apply subset_antisymm
      · intro x hx
        rw [← hop]
        refine ⟨hx.2,?_⟩
        obtain ⟨i,hi,hix⟩ := mem_coordinatesOfCliques.mp hx.1
        exact inc (show i∈Lᶜ from fun h => hi (Or.inl h)) hix
      · exact fun _ hx => ⟨inc huD hx.1,inc hv hx.2⟩
    have hOR : M∩W=C a∩C b := by
      have hop := junctionCutSide_coordinate_overlap hG C hRI ha
      apply subset_antisymm
      · intro x hx
        rw [← hop]
        refine ⟨hx.2,?_⟩
        obtain ⟨i,hi,hix⟩ := mem_coordinatesOfCliques.mp hx.1
        exact inc (show i∈Rᶜ from fun h => hi (Or.inr h)) hix
      · exact fun _ hx => ⟨inc haD hx.1,inc hb hx.2⟩
    refine ⟨M,P,hP,?_,?_,hOL,hOR,?_,?_,?_,?_,?_⟩
    · rw [← coordinatesOfCliques_union,← coordinatesOfCliques_union]
      exact ho.subset
    · intro x
      obtain ⟨i,hi⟩ := covers x
      by_cases hL : i∈L
      · exact Or.inl (Or.inr (inc hL hi))
      by_cases hR : i∈R
      · exact Or.inr (Or.inr (inc hR hi))
      exact Or.inl (Or.inl (inc (show i∈D from fun h => h.elim hL hR) hi))
    · rw [← hDW,← coordinatesOfCliques_union]
    · rw [← hDU,← coordinatesOfCliques_union]
    · have hh := congrArg (fun ρ : Measure (CoordinateRecord (C u∩C v) X) =>
        ρ.map (restrictRecord (X := X) hOL.subset)) (hSep u v hu)
      simpa only [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),
        restrictRecord_compose,← record_map_via_clique (inc huD) _ (hPcl u huD),
        ← record_map_via_clique (inc hv) _ hwLv] using hh
    · have hh := congrArg (fun ρ : Measure (CoordinateRecord (C a∩C b) X) =>
        ρ.map (restrictRecord (X := X) hOR.subset)) (hSep a b ha)
      simpa only [Measure.map_map (measurable_restrictRecord _) (measurable_restrictRecord _),
        restrictRecord_compose,← record_map_via_clique (inc haD) _ (hPcl a haD),
        ← record_map_via_clique (inc hb) _ hwRb] using hh
    · intro i
      by_cases hL : i∈L
      · exact Or.inl hL
      by_cases hR : i∈R
      · exact Or.inr (Or.inl hR)
      have hD : i∈D := fun h => h.elim hL hR
      exact Or.inr (Or.inr ⟨inc hD,hPcl i hD⟩)

#print axioms actual_countable_tree_conflicting_slice_phase

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
open scoped Classical ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I} [Countable V]
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (C : I → Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
variable (H : ℕ → Finset I)

abbrev FirstFailurePattern (G : SimpleGraph I) :=
  Σ n : ℕ, {s : HeadFlags (H n) // ∃ x : (∀ v,X v),
    observedHeadFlags C μ (H n) x=s ∧ x∈headBad C μ G (H n) ∧
      ∀ j < n, x∉headBad C μ G (H j)}

instance (G : SimpleGraph I) : Countable (FirstFailurePattern C μ H G) := by
  unfold FirstFailurePattern
  infer_instance

def firstFailureSlice (G : SimpleGraph I) (i : FirstFailurePattern C μ H G) : Set (∀ v,X v) :=
  observedHeadFlags C μ (H i.1) ⁻¹' {i.2.val}

theorem measurableSet_firstFailureSlice (G : SimpleGraph I)
    (i : FirstFailurePattern C μ H G) : MeasurableSet (firstFailureSlice C μ H G i) :=
  (measurable_observedHeadFlags C μ (H i.1)) (measurableSet_singleton _)

theorem headBad_same_later_flags (G : SimpleGraph I) {A B : Finset I}
    (hAB : A⊆B) {x y : ∀ v,X v}
    (h : observedHeadFlags C μ B x=observedHeadFlags C μ B y) :
    x∈headBad C μ G A ↔ y∈headBad C μ G A := by
  have e : observedHeadFlags C μ A x=observedHeadFlags C μ A y := by
    funext d
    exact congrFun h ⟨⟨d.1,hAB d.1.property⟩,⟨d.2,hAB d.2.property⟩⟩
  change observedHeadFlags C μ A x∈junctionBadFlags _ ↔
    observedHeadFlags C μ A y∈junctionBadFlags _
  rw [e]

theorem actual_firstFailure_of_slice (G : SimpleGraph I) (hH : Monotone H)
    {i : FirstFailurePattern C μ H G} {x : ∀ v,X v}
    (hx : x∈firstFailureSlice C μ H G i) :
    x∈headBad C μ G (H i.1) ∧ ∀ j < i.1, x∉headBad C μ G (H j) := by
  obtain ⟨y,hy,hY,hBad⟩ := i.2.property
  have e : observedHeadFlags C μ (H i.1) x=observedHeadFlags C μ (H i.1) y :=
    (show _=i.2.val from hx).trans hy.symm
  exact ⟨(headBad_same_later_flags C μ G (Finset.Subset.rfl) e).2 hY,
    fun j hj h ↦ hBad j hj ((headBad_same_later_flags C μ G (hH hj.le) e).1 h)⟩

theorem firstFailureSlices_pairwise (G : SimpleGraph I) (hH : Monotone H) :
    Pairwise (Disjoint on firstFailureSlice C μ H G) := by
  intro i j hij
  apply Set.disjoint_left.2
  intro x hx hy
  obtain ⟨hm,hOld⟩ := actual_firstFailure_of_slice C μ H G hH hx
  obtain ⟨hn,hAnc⟩ := actual_firstFailure_of_slice C μ H G hH hy
  obtain hlt | he | hgt := lt_trichotomy i.1 j.1
  · exact hAnc i.1 hlt hm
  · rcases i with ⟨k,i⟩
    rcases j with ⟨l,j⟩
    dsimp at he
    subst l
    apply hij
    congr 1
    apply Subtype.ext
    exact (show _=i.val from hx).symm.trans (show _=j.val from hy)
  · exact hOld j.1 hgt hn

theorem firstFailureSlices_cover (G : SimpleGraph I) (hH : Monotone H) :
    (⋃ i : FirstFailurePattern C μ H G,firstFailureSlice C μ H G i) =
      ⋃ n,headBad C μ G (H n) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i.1,(actual_firstFailure_of_slice C μ H G hH hi).1⟩
  · intro hx
    have h : ∃ n, x∈headBad C μ G (H n) := Set.mem_iUnion.1 hx
    let n := Nat.find h
    let i : FirstFailurePattern C μ H G :=
      ⟨n,⟨observedHeadFlags C μ (H n) x,x,rfl,Nat.find_spec h,fun j hj hJ ↦
        (not_le_of_gt hj) (Nat.find_min' h hJ)⟩⟩
    exact Set.mem_iUnion.2 ⟨i,rfl⟩

theorem firstFailureSlices_cover_difference (G : SimpleGraph I) (hH : Monotone H)
    (hm : Monotone (fun n ↦ headBad C μ G (H n))) (n m : ℕ) :
    (⋃ i : {i : FirstFailurePattern C μ H G // n < i.1 ∧ i.1 ≤ m},
      firstFailureSlice C μ H G i.val) =
      headBad C μ G (H m) \ headBad C μ G (H n) := by
  ext x
  constructor
  · rintro hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨h,hr⟩ := actual_firstFailure_of_slice C μ H G hH hi
    exact ⟨hm i.property.2 h,hr n i.property.1⟩
  · intro hx
    have h : ∃ n, x∈headBad C μ G (H n) := ⟨m,hx.1⟩
    let k := Nat.find h
    have hk : x∈headBad C μ G (H k) := Nat.find_spec h
    have he : n < k := lt_of_not_ge fun hn ↦ hx.2 (hm hn hk)
    let i : FirstFailurePattern C μ H G :=
      ⟨k,⟨observedHeadFlags C μ (H k) x,x,rfl,hk,fun j hj hJ ↦
        (not_le_of_gt hj) (Nat.find_min' h hJ)⟩⟩
    exact Set.mem_iUnion.2 ⟨⟨i,he,Nat.find_min' h hx.1⟩,rfl⟩

theorem phase_one_firstFailureSlice [Countable I]
    (hG : G.IsTree) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ v, ∃ i, v∈C i)
    (hc : ∀ n, (G.induce (H n : Set I)).Connected)
    (π : Measure (∀ v,X v)) [IsFiniteMeasure π] (hπ : ∀ i, π.map (staticCliqueRead C i)=μ i)
    (i : FirstFailurePattern C μ H G) :
    let B := firstFailureSlice C μ H G i
    ∃ Θ : (∀ v,X v) → Stream, ∃ γ : Stream → Measure (∀ v,X v),
      Measurable Θ ∧ Measurable γ ∧ ∀ t,
        (∀ v, (γ t).map (staticCliqueRead C v)=(π.restrict B).map (staticCliqueRead C v)) ∧
        (γ t) univ=π B ∧ (∀ᵐ x ∂γ t, x∈B ∧ Θ x=t) ∧
        ∀ n < i.1, ∀ s, (γ t).map (headProjection C (H n))=(γ s).map (headProjection C (H n)) := by
  let B := firstFailureSlice C μ H G i
  have mB : MeasurableSet B := measurableSet_firstFailureSlice C μ H G i
  obtain ⟨x,hx,hm,hold⟩ := i.2.property
  obtain ⟨u,v,a,b,hu,ha,hv,hb,hd⟩ := (headBad_iff_actual_edges C μ hG _ (hc i.1) x).1 hm
  let ρ := π.restrict B
  let σ (j : I) := ρ.map (staticCliqueRead C j)
  let _ : ∀ j, IsFiniteMeasure (σ j) := fun _ ↦ inferInstance
  have hDom (j : I) : σ j ≤ μ j := by
    rw [← hπ j]
    exact Measure.map_mono Measure.restrict_le_self (measurable_staticCliqueRead C j)
  have hSep (j k : I) :
      (σ j).map (restrictRecord (inter_subset_left : C j∩C k⊆C j)) =
      (σ k).map (restrictRecord (inter_subset_right : C j∩C k⊆C k)) := by
    dsimp only [σ]
    rw [Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead C _),
      Measure.map_map (measurable_restrictRecord _) (measurable_staticCliqueRead C _)]
    rfl
  have hPat : ∀ᵐ z ∂ρ, observedHeadFlags C μ (H i.1) z = i.2.val :=
    (ae_restrict_iff' mB).2 (Eventually.of_forall fun _ hz ↦ hz)
  have hZero (v u : (H i.1 : Set I)) (h : observedHeadFlags C μ (H i.1) x ⟨v,u⟩=true) :
      original_nonatom_child_slice (inter_subset_right : C u.1∩C v.1⊆C v.1) (μ v.1) (σ v.1) := by
    let hS : C u.1∩C v.1⊆C v.1 := inter_subset_right
    let R := boundaryChildRead (X := X) hS
    let κ := conditionalStandard ((μ v.1).map R)
    show ∀ᵐ q ∂(σ v.1).map R, κ q.1 {q.2}=0
    rw [Measure.map_map (measurable_boundaryChildRead hS) (measurable_staticCliqueRead _ _)]
    have hA : ∀ᵐ z ∂ρ, junctionAtomOnChild C μ u.1 v.1 (staticCliqueRead C v.1 z)=0 := by
      filter_upwards [hPat] with z hz
      have xx := congrFun (hz.trans hx.symm) (⟨v,u⟩ : Σ _ : (H i.1 : Set I),(H i.1 : Set I))
      rw [h] at xx
      have hZ : junctionZeroFlag C μ v.1 u.1 (staticCliqueRead C v.1 z)=true := xx
      simpa [junctionZeroFlag] using hZ
    have hM := conditional_point_mass_measurable ((μ v.1).map R)
    apply (ae_map_iff ((measurable_boundaryChildRead hS).comp
      (measurable_staticCliqueRead _ _)).aemeasurable (measurableSet_eq_fun hM measurable_const)).2
    exact hA
  obtain ⟨Θ,γ,hΘ,hγ,hba⟩ := actual_countable_tree_conflicting_slice_phase hG C hRI
    cov
    μ σ hDom (fun i j _ ↦ hSep i j) hu ha hd (hZero v u hv) (hZero b a hb)
  refine ⟨Θ,γ,hΘ,hγ,fun t ↦ ⟨(hba t).1,?_,?_,?_⟩⟩
  · rw [(hba t).2.1,show σ v.1=ρ.map (staticCliqueRead C v.1) from rfl,
      Measure.map_apply (measurable_staticCliqueRead C v.1) MeasurableSet.univ,Set.preimage_univ]
    exact Measure.restrict_apply_univ _
  · have hFlag (f : Σ _ : (H i.1 : Set I),(H i.1 : Set I)) :
        ∀ᵐ z ∂γ t, observedHeadFlags C μ (H i.1) z f = i.2.val f := by
      let v : I := f.1.1
      let u : I := f.2.1
      have hMe : MeasurableSet {y | junctionZeroFlag C μ v u y=i.2.val f} :=
        measurableSet_eq_fun (measurable_junctionZeroFlag C μ v u) measurable_const
      apply (ae_map_iff (measurable_staticCliqueRead C v).aemeasurable hMe).1
      rw [(hba t).1 v]
      exact (ae_map_iff (measurable_staticCliqueRead C v).aemeasurable hMe).2
        (hPat.mono fun z hz ↦ congrFun hz f)
    have hF := ae_all_iff.2 hFlag
    exact (hF.and (hba t).2.2.1).mono fun z hz ↦ ⟨funext hz.1,hz.2⟩
  · intro n hn s
    exact (hba t).2.2.2 _ (headCoordinates_of_good_obstruction_pair C μ hG (H n) (hc n)
      x (hold n hn) hu ha hd hv hb) s

#print axioms firstFailureSlices_cover_difference
#print axioms phase_one_firstFailureSlice

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function
open scoped Classical ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {I W Z : Type*} [Countable I] [MeasurableSpace W] [MeasurableSpace Z]

noncomputable def patternDecoder (B : I → Set W) (θ : I → W → Z) (x : W) : Unit ⊕ Z :=
  if h : ∃ i, x∈B i then Sum.inr (θ (Classical.choose h) x) else Sum.inl ()

omit [Countable I] [MeasurableSpace W] [MeasurableSpace Z] in
theorem patternDecoder_eq_some_of_mem (B : I → Set W) (θ : I → W → Z)
    (hB : Pairwise (Disjoint on B)) {i : I} {x : W} (hx : x∈B i) :
    patternDecoder B θ x = Sum.inr (θ i x) := by
  have h : ∃ j, x∈B j := ⟨i,hx⟩
  have eq : Classical.choose h = i := by
    by_contra e
    exact Set.disjoint_left.mp (hB e) (Classical.choose_spec h) hx
  rw [patternDecoder,dite_eq_left h,eq]

omit [Countable I] [MeasurableSpace W] [MeasurableSpace Z] in
theorem patternDecoder_eq_none_of_notMem (B : I → Set W) (θ : I → W → Z)
    {x : W} (hx : x∉⋃ i,B i) : patternDecoder B θ x = Sum.inl () :=
  dite_eq_right (fun h ↦ hx (Set.mem_iUnion.2 h))

theorem measurable_patternDecoder (B : I → Set W) (θ : I → W → Z)
    (mB : ∀ i, MeasurableSet (B i)) (mθ : ∀ i, Measurable (θ i))
    (hB : Pairwise (Disjoint on B)) :
    Measurable (patternDecoder B θ) := by
  intro A hA
  let D := ⋃ i,B i
  have mD : MeasurableSet D := MeasurableSet.iUnion mB
  let F (i : I) := B i ∩ (fun x ↦ Sum.inr (θ i x)) ⁻¹' A
  have mF (i : I) : MeasurableSet (F i) :=
    (mB i).inter ((measurable_inr.comp (mθ i)) hA)
  have eq : patternDecoder B θ ⁻¹' A = (⋃ i,F i) ∪ (if Sum.inl ()∈A then Dᶜ else ∅) := by
    ext x
    by_cases hx : x∈D
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
      have e := patternDecoder_eq_some_of_mem B θ hB hi
      constructor
      · intro h
        left
        exact Set.mem_iUnion.2 ⟨i,hi,by simpa only [Set.mem_preimage,e] using h⟩
      · rintro (h|h)
        · obtain ⟨j,hj,ha⟩ := Set.mem_iUnion.1 h
          change Sum.inr (θ j x)∈A at ha
          change patternDecoder B θ x∈A
          rwa [patternDecoder_eq_some_of_mem B θ hB hj]
        · by_cases he : Sum.inl ()∈A
          · rw [ite_eq_left he] at h
            exact (h hx).elim
          · simp only [ite_eq_right he,Set.mem_empty_iff_false] at h
    · have e := patternDecoder_eq_none_of_notMem B θ hx
      have hF : x∉⋃ i,F i := fun h ↦ by
        obtain ⟨i,hi,_⟩ := Set.mem_iUnion.1 h
        exact hx (Set.mem_iUnion.2 ⟨i,hi⟩)
      by_cases he : Sum.inl ()∈A
      · simp [Set.mem_preimage,e,he,hF,hx]
      · simp [Set.mem_preimage,e,he,hF]
  rw [eq]
  have hD' : MeasurableSet (if Sum.inl ()∈A then Dᶜ else ∅) := by
    split
    · exact mD.compl
    · exact MeasurableSet.empty
  exact (MeasurableSet.iUnion mF).union hD'

variable {J : Type*} {Y : J → Type*} [∀ j, MeasurableSpace (Y j)]
variable [MeasurableSingletonClass Z]

local instance : MeasurableSingletonClass (Unit ⊕ Z) where
  measurableSet_singleton x := by
    apply measurableSet_sum_iff.2
    rcases x with x | x
    · constructor
      · simp
      · have e : (@Sum.inr Unit Z) ⁻¹' {Sum.inl x} = ∅ := by ext y; simp
        rw [e]; exact MeasurableSet.empty
    · constructor
      · simp
      · have e : (@Sum.inr Unit Z) ⁻¹' {Sum.inr x} = {x} := by ext y; simp
        rw [e]; exact measurableSet_singleton x

/-- Countable first-failure patterns: use their actual disjoint Borel
domains, preserving every specified law and exact label (not merely
a lower bound on the probability of one label). -/
theorem countable_phase_pattern_assembly
    (π : Measure W) (B : I → Set W) (mB : ∀ i, MeasurableSet (B i))
    (hB : Pairwise (Disjoint on B)) (p : ∀ v, W → Y v) (mp : ∀ v, Measurable (p v))
    (θ : I → W → Z) (mθ : ∀ i, Measurable (θ i))
    (η : I → Z → Measure W) (mη : ∀ i, Measurable (η i))
    (hBud : ∀ i t v, (η i t).map (p v) = (π.restrict (B i)).map (p v))
    (hMass : ∀ i t, η i t univ = π (B i))
    (hPhase : ∀ i t, ∀ᵐ x ∂η i t, x∈B i ∧ θ i x=t) :
    let D := ⋃ i,B i
    let A (t : Z) := patternDecoder B θ ⁻¹' {Sum.inr t}
    let bank (t : Z) := Measure.sum (fun i ↦ η i t)
    let γ (t : Z) := π.restrict Dᶜ + bank t
    Measurable (patternDecoder B θ) ∧ (∀ t, MeasurableSet (A t)) ∧
      Pairwise (Disjoint on A) ∧ Measurable γ ∧
      ∀ t, (∀ v, (γ t).map (p v) = π.map (p v)) ∧
        γ t univ = π univ ∧ bank t univ = π D ∧ γ t (A t) = π D ∧
        γ t (patternDecoder B θ ⁻¹' {Sum.inl ()}) = π Dᶜ := by
  let D := ⋃ i,B i
  let A (t : Z) := patternDecoder B θ ⁻¹' {Sum.inr t}
  let bank (t : Z) := Measure.sum (fun i ↦ η i t)
  let γ (t : Z) := π.restrict Dᶜ + bank t
  have mD : MeasurableSet D := MeasurableSet.iUnion mB
  have mθ' := measurable_patternDecoder B θ mB mθ hB
  have mA (t : Z) : MeasurableSet (A t) := mθ' (measurableSet_singleton _)
  have hDis : Pairwise (Disjoint on A) := by
    intro t u htu
    exact (Set.disjoint_singleton.2 (by simpa using htu : (Sum.inr t : Unit ⊕ Z) ≠ Sum.inr u)).preimage _
  have mγ : Measurable γ := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    have e : (fun t => γ t U) = (fun t => π.restrict Dᶜ U + ∑' i, η i t U) := by
      funext t
      simp only [γ,bank,Measure.add_apply,Measure.sum_apply _ hU]
    rw [e]
    exact measurable_const.add (Measurable.tsum fun i ↦ (Measure.measurable_coe hU).comp (mη i))
  have hSlice : π.restrict D = Measure.sum (fun i ↦ π.restrict (B i)) :=
    Measure.restrict_iUnion hB mB
  have hNone : patternDecoder B θ ⁻¹' {Sum.inl ()} = Dᶜ := by
    ext x
    by_cases hx : x∈D
    · have hn : x∉Dᶜ := fun h ↦ h hx
      obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
      simp [patternDecoder_eq_some_of_mem B θ hB hi,hn]
    · have hn : x∈Dᶜ := hx
      simp [patternDecoder_eq_none_of_notMem B θ hx,hn]
  have hSum (t : Z) : bank t univ = π D := by
    rw [← show π.restrict D univ=π D from Measure.restrict_apply_univ D, hSlice]
    simp only [bank,Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hMass,Measure.restrict_apply_univ]
  refine ⟨mθ',mA,hDis,mγ,fun t => ⟨?_,?_,hSum t,?_,?_⟩⟩
  · intro v
    change (π.restrict Dᶜ + bank t).map (p v) = _
    simp only [Measure.map_add _ _ (mp v),bank,Measure.map_sum (mp v).aemeasurable]
    simp_rw [hBud]
    rw [← Measure.map_sum (mp v).aemeasurable,← hSlice,← Measure.map_add _ _ (mp v),
      Measure.restrict_compl_add_restrict mD]
  · change (π.restrict Dᶜ + bank t) univ = _
    rw [Measure.add_apply,hSum,Measure.restrict_apply_univ,add_comm,measure_add_measure_compl mD]
  · have hU (i : I) : η i t (A t)=π (B i) := by
      have ht : ∀ᵐ x ∂η i t, x∈ A t := (hPhase i t).mono (fun x hx ↦ by
        change patternDecoder B θ x = Sum.inr t
        rw [patternDecoder_eq_some_of_mem B θ hB hx.1,hx.2])
      have hn : η i t (A t)ᶜ = 0 := ae_iff.1 ht
      rw [← hMass i t,← measure_add_measure_compl (mA t),hn,add_zero]
    have hZero : π.restrict Dᶜ (A t)=0 := by
      rw [Measure.restrict_apply (mA t)]
      suffices ee : A t∩Dᶜ = ∅ by rw [ee,measure_empty]
      apply Set.eq_empty_iff_forall_notMem.2
      intro x hx
      have e := patternDecoder_eq_none_of_notMem B θ hx.2
      simpa only [A,Set.mem_preimage,Set.mem_singleton_iff,e,Sum.inl_ne_inr] using hx.1
    change (π.restrict Dᶜ + bank t) (A t) = π D
    simp only [Measure.add_apply,hZero,zero_add,bank,Measure.sum_apply _ (mA t)]
    simp_rw [hU,← hMass _ t]
    simpa only [bank,Measure.sum_apply _ MeasurableSet.univ] using hSum t
  · have hZero (i : I) : η i t Dᶜ = 0 := by
      have h : ∀ᵐ x ∂η i t, x∈D := (hPhase i t).mono (fun x hx ↦ Set.mem_iUnion.2 ⟨i,hx.1⟩)
      exact ae_iff.1 h
    change (π.restrict Dᶜ + bank t) (patternDecoder B θ ⁻¹' {Sum.inl ()}) = π Dᶜ
    simp only [hNone,Measure.add_apply,bank,Measure.sum_apply _ mD.compl,
      Measure.restrict_apply mD.compl,inter_self]
    simp_rw [hZero,tsum_zero,add_zero]

omit [Countable I] [MeasurableSpace Z] [MeasurableSingletonClass Z] in
theorem countable_phase_same_extra_readout {H : Type*} [MeasurableSpace H]
    (π : Measure W) (D : Set W) (η : I → Z → Measure W)
    (r : W → H) (mr : Measurable r)
    (hsame : ∀ i t s, (η i t).map r = (η i s).map r) (t s : Z) :
    (π.restrict Dᶜ + Measure.sum (fun i ↦ η i t)).map r =
      (π.restrict Dᶜ + Measure.sum (fun i ↦ η i s)).map r := by
  simp only [Measure.map_add _ _ mr, Measure.map_sum mr.aemeasurable,hsame _ t s]

#print axioms countable_phase_pattern_assembly
#print axioms countable_phase_same_extra_readout

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Transfer
open scoped Classical ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I} [Countable I] [Countable V]
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (C : I → Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
variable (H : ℕ → Finset I)

theorem countable_actual_phase_readout
    (hG : G.IsTree) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ v, ∃ i, v∈C i)
    (hH : Monotone H) (hc : ∀ n, (G.induce (H n : Set I)).Connected)
    (π : Measure (∀ v,X v)) [IsFiniteMeasure π] (hπ : ∀ i, π.map (staticCliqueRead C i)=μ i)
    (P : Set (FirstFailurePattern C μ H G)) :
    let D := ⋃ i : P, firstFailureSlice C μ H G i.val
    ∃ Θ : (∀ v,X v) → Unit ⊕ Stream, ∃ η : Stream → Measure (∀ v,X v),
      Measurable Θ ∧ Measurable η ∧
      (∀ x, Θ x = Sum.inl () ↔ x∉D) ∧
      ∀ t, let ν := π.restrict Dᶜ+η t
        ν univ=π univ ∧
        (∀ j, ν.map (staticCliqueRead C j)=μ j) ∧
        η t univ=π D ∧
        ν (Θ ⁻¹' {Sum.inr t})=π D ∧ ν (Θ ⁻¹' {Sum.inl ()})=π Dᶜ ∧
        (∀ n, (∀ i : P, n < i.val.1) → ∀ s,
          ν.map (headProjection C (H n))=
            (π.restrict Dᶜ+η s).map (headProjection C (H n))) := by
  have ex (i : P) := phase_one_firstFailureSlice C μ H hG hRI cov hc π hπ i.val
  choose θ γ mθ mγ hh using ex
  let B (i : P) := firstFailureSlice C μ H G i.val
  let D := ⋃ i,B i
  let Θ := patternDecoder B θ
  let η (t : Stream) := Measure.sum (fun i ↦ γ i t)
  have hD : Pairwise (Disjoint on B) := fun i j hn ↦
    firstFailureSlices_pairwise C μ H G hH (fun h ↦ hn (Subtype.ext h))
  have hpart := countable_phase_pattern_assembly π B
    (fun i ↦ measurableSet_firstFailureSlice C μ H G i.val) hD
    (staticCliqueRead C) (measurable_staticCliqueRead C) θ mθ γ mγ
    (fun i t ↦ (hh i t).1) (fun i t ↦ (hh i t).2.1) (fun i t ↦ (hh i t).2.2.1)
  dsimp only at hpart
  obtain ⟨mΘ,_,hPair,mΝ,h⟩ := hpart
  have mη : Measurable η := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simp only [η,Measure.sum_apply _ hA]
    exact Measurable.tsum fun i ↦ (Measure.measurable_coe hA).comp (mγ i)
  refine ⟨Θ,η,mΘ,mη,?_,fun t ↦ ?_⟩
  · intro x
    by_cases hx : x∈D
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.1 hx
      change patternDecoder B θ x = Sum.inl () ↔ ¬x∈D
      simp [patternDecoder_eq_some_of_mem B θ hD hi,hx]
    · change patternDecoder B θ x = Sum.inl () ↔ ¬x∈D
      simp [patternDecoder_eq_none_of_notMem B θ hx,hx]
  · obtain ⟨hv,hn,hr,hS,hE⟩ := h t
    refine ⟨hn,fun j ↦ (hv j).trans (hπ j),hr,hS,hE,fun n hz s ↦ ?_⟩
    exact countable_phase_same_extra_readout π D γ (headProjection C (H n))
      (measurable_headProjection C (H n)) (fun i t s ↦ (hh i t).2.2.2 n (hz i) s) t s

#print axioms countable_actual_phase_readout

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function
open InvariantsUniversality.Transport.JunctionGeometry
open InvariantsUniversality.Transport.Transfer
open scoped Classical ENNReal ProbabilityTheory
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I} [Countable I] [Countable V]
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (C : I → Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]
variable (H : ℕ → Finset I)

theorem measurableSet_stream_label (t : Stream) : MeasurableSet ({Sum.inr t} : Set (Unit ⊕ Stream)) := by
  apply measurableSet_sum_iff.2
  constructor
  · simp
  · have e : (@Sum.inr Unit Stream) ⁻¹' {Sum.inr t} = {t} := by ext y; simp
    rw [e]
    exact measurableSet_singleton _

def fullCliqueFamily : Set (ProbabilityMeasure (∀ v,X v)) :=
  {π | ∀ i, (π : Measure (∀ v,X v)).map (staticCliqueRead C i)=μ i}

/-- The exact first finite-witness tail bound. In fact it holds for any
fixed Markov replay reading only the specified head; the canonical
kernels constructed above are a special case. -/
theorem actual_countable_witness_tail_bound
    (hG : G.IsTree) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ v, ∃ i, v∈C i)
    (hH : Monotone H) (hc : ∀ n, (G.induce (H n : Set I)).Connected)
    (n : ℕ)
    (L : ProbabilityTheory.Kernel (CoordinateRecord (coordinatesOfCliques C (H n : Set I)) X)
      (∀ v, X v)) [ProbabilityTheory.IsMarkovKernel L] (M : ℝ≥0∞) :
    let T := fullCliqueFamily C μ
    let K (π : ProbabilityMeasure (∀ v, X v)) := L ∘ₘ ((π : Measure (∀ v,X v)).map (headProjection C (H n)))
    let B (m : ℕ) := headBad C μ G (H m)
    ∀ π∈T, (π : Measure (∀ v,X v)) ((⋃ m,B m)\B n)≤replayExcess T K M := by
  let T := fullCliqueFamily C μ
  let K (π : ProbabilityMeasure (∀ v, X v)) := L ∘ₘ ((π : Measure (∀ v,X v)).map (headProjection C (H n)))
  let B (m : ℕ) := headBad C μ G (H m)
  have hB : Monotone B := fun _ _ h ↦ headBad_mono C μ hG (hH h) (hc _) (hc _)
  change ∀ π∈T, (π : Measure (∀ v,X v)) ((⋃ m,B m)\B n)≤replayExcess T K M
  apply finite_witness_tail_from_phase T K M B hB n
  intro π hπ m _hn
  let P : Set (FirstFailurePattern C μ H G) := {i | n < i.1 ∧ i.1 ≤ m}
  let D := ⋃ i : P, firstFailureSlice C μ H G i.val
  have eD : D=B m\B n := firstFailureSlices_cover_difference C μ H G hH hB n m
  obtain ⟨Θ,η,mΘ,_mη,_hΘ,hη⟩ :=
    countable_actual_phase_readout C μ H hG hRI cov hH hc (π : Measure (∀ v, X v)) hπ P
  let A (t : Stream) := Θ ⁻¹' {Sum.inr t}
  let γ (t : Stream) : ProbabilityMeasure (∀ v,X v) :=
    ⟨(π : Measure (∀ v,X v)).restrict Dᶜ+η t,
      ⟨(hη t).1.trans measure_univ⟩⟩
  let t₀ : Stream := fun _ ↦ false
  let τ := K (γ t₀)
  have hτ : IsFiniteMeasure τ := by
    unfold τ K
    infer_instance
  refine ⟨A,γ,τ,hτ,fun t ↦ mΘ (measurableSet_stream_label t),?_,?_⟩
  · intro a b hn
    exact (Set.disjoint_singleton.2 (fun h ↦ hn (Sum.inr.inj h))).preimage Θ
  · intro t
    change (∀ i, ((γ t : Measure (∀ v,X v)).map (staticCliqueRead C i)=μ i)) ∧ _ ∧ _
    refine ⟨(hη t).2.1,?_,?_⟩
    · change L ∘ₘ (((π : Measure (∀ v,X v)).restrict Dᶜ+η t).map (headProjection C (H n))) =
        L ∘ₘ (((π : Measure (∀ v,X v)).restrict Dᶜ+η t₀).map (headProjection C (H n)))
      rw [(hη t).2.2.2.2.2 n (fun i ↦ i.property.1) t₀]
    · rw [← eD]
      exact (hη t).2.2.2.1.ge

#print axioms actual_countable_witness_tail_bound

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function Filter
open InvariantsUniversality.Transport.JunctionGeometry
open scoped Classical ENNReal Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {I : Type*} {X : I → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]

def countableCliqueCouplingBody (μ : ∀ i, ProbabilityMeasure (X i)) :
    Set (ProbabilityMeasure (∀ i, X i)) :=
  {π | ∀ i, π.map (fun x ↦ x i) = μ i}

theorem countableCliqueCouplingBody_isCompact [Countable I]
    (μ : ∀ i, ProbabilityMeasure (X i)) :
    IsCompact (countableCliqueCouplingBody μ) := by
  let _ : Encodable I := Encodable.ofCountable I
  let T := countableCliqueCouplingBody μ
  have hClosed : IsClosed T := by
    have hT : T = ⋂ i, {π : ProbabilityMeasure (∀ i,X i) | π.map (fun x => x i)=μ i} := by
      ext π
      simp [T,countableCliqueCouplingBody]
    rw [hT]
    apply isClosed_iInter
    intro i
    exact isClosed_eq (ProbabilityMeasure.continuous_map (continuous_apply i)) continuous_const
  change IsCompact T
  rw [← hClosed.closure_eq]
  apply isCompact_closure_of_isTightMeasureSet
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2
  intro ε hε
  let δ (i : I) := (ε/2)*(2⁻¹ : ℝ≥0∞)^(Encodable.encode i)
  have hδ (i : I) : 0<δ i := ENNReal.mul_pos (ENNReal.half_pos hε.ne').ne'
      (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
  have hk (i : I) : ∃ K : Set (X i), IsCompact K ∧ (μ i : Measure (X i)) Kᶜ ≤ δ i := by
    obtain ⟨K,hK,hμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
      (isTightMeasureSet_singleton (μ := (μ i : Measure (X i)))) _ (hδ i)
    exact ⟨K,hK,hμ _ (mem_singleton _)⟩
  choose K hK hμ using hk
  refine ⟨univ.pi K,isCompact_univ_pi hK,?_⟩
  rintro _ ⟨π,hπ,rfl⟩
  have e : (univ.pi K)ᶜ = ⋃ i, (fun x : ∀ i, X i => x i) ⁻¹' (K i)ᶜ := by
    ext x
    simp [Classical.not_forall]
  rw [e]
  refine (measure_iUnion_le _).trans ?_
  have hb i : (π : Measure (∀ i,X i)) ((fun x : ∀ i, X i => x i) ⁻¹' (K i)ᶜ) ≤ δ i := by
    rw [← Measure.map_apply (measurable_pi_apply i) (hK i).isClosed.measurableSet.compl]
    have h := congrArg (fun ζ : ProbabilityMeasure (X i) => (ζ : Measure (X i))) (hπ i)
    change (π : Measure (∀ i,X i)).map (fun x => x i) = (μ i : Measure (X i)) at h
    rw [h]
    exact hμ i
  refine (ENNReal.tsum_le_tsum hb).trans ?_
  simp only [δ,ENNReal.tsum_mul_left]
  exact (mul_le_mul' le_rfl ENNReal.tsum_geometric_two_encode_le_two).trans
    (by rw [mul_comm,ENNReal.mul_div_cancel (by norm_num) (by simp)])

section UniformLimit

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

/-- On a compact physical family, uniformly small unobserved tails
make the actual union-event payoff continuous and attained. -/
theorem increasing_clopen_mass_max (T : Set (ProbabilityMeasure Ω))
    (hT : IsCompact T) (hN : T.Nonempty) (B : ℕ → Set Ω)
    (hB : Monotone B) (mc : ∀ n, IsClopen (B n))
    (hTail : ∀ ε : ℝ≥0∞, 0<ε → ∃ n, ∀ π∈T,
      (π : Measure Ω) ((⋃ k,B k)\B n) ≤ ε) :
    ∃ π∈T, ∀ ξ∈T, (ξ : Measure Ω) (⋃ k,B k) ≤ (π : Measure Ω) (⋃ k,B k) := by
  let f (n : ℕ) (π : ProbabilityMeasure Ω) := (π : Measure Ω).real (B n)
  let g (π : ProbabilityMeasure Ω) := (π : Measure Ω).real (⋃ k,B k)
  have hLim : TendstoUniformlyOn f g atTop T := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let d := ENNReal.ofReal (ε/2)
    have hd : 0<d := ENNReal.ofReal_pos.2 (half_pos hε)
    obtain ⟨n,hn⟩ := hTail d hd
    refine eventually_atTop.2 ⟨n,fun m hm π hπ ↦ ?_⟩
    let S := ⋃ k,B k
    have hi : B m⊆S := Set.subset_iUnion B m
    have hs : (π : Measure Ω) (S\B m) ≤ d :=
      (measure_mono (Set.sdiff_subset_sdiff_right (hB hm))).trans (hn π hπ)
    have hg : f m π≤g π :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).2 (measure_mono hi)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hg)]
    have eq : (π : Measure Ω).real (S\B m) = g π - f m π := by
      rw [measureReal_def,measure_sdiff hi (mc m).2.measurableSet.nullMeasurableSet
        (measure_ne_top _ _),ENNReal.toReal_sub_of_le (measure_mono hi) (measure_ne_top _ _)]
      rfl
    rw [← eq]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq
      (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)
  have hCont : ContinuousOn g T :=
    hLim.continuousOn ((Filter.Eventually.of_forall fun n ↦
      (clopen_probability_readout_continuous (mc n)).continuousOn).frequently)
  obtain ⟨π,hπ,hM⟩ := hT.exists_isMaxOn hN hCont
  exact ⟨π,hπ,fun ξ hξ ↦
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (hM hξ)⟩

end UniformLimit

#print axioms countableCliqueCouplingBody_isCompact
#print axioms increasing_clopen_mass_max

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function Filter
open InvariantsUniversality.Transport.JunctionGeometry
open scoped Classical ENNReal Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {I J D : Type*} [Countable I] [Countable J] [Countable D]
    {X : I → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]

def countableCliqueBorelBody (μ : ∀ i, ProbabilityMeasure (X i))
    (consistent : Set (∀ i,X i)) : Set (ProbabilityMeasure (∀ i, X i)) :=
  {π | (∀ i, π.map (fun x => x i)=μ i) ∧ (∀ᵐ x ∂(π : Measure (∀ i,X i)), x∈consistent)}

/-- Compactness with countably many exact Borel tail observations,
adding only Polish topologies with the same original measurable field. -/
theorem countableCliqueBorelBody_attains_limit
    (μ : ∀ i, ProbabilityMeasure (X i))
    (r : ∀ i, J → X i → Bool) (hr : ∀ i j, Measurable (r i j))
    (ι₀ ι₁ : D → I) (j₀ j₁ : D → J)
    {F : ℕ → Type*} [∀ n, Finite (F n)]
    (ιf : ∀ n, F n → I) (jf : ∀ n, F n → J) (S : ∀ n, Set (F n → Bool)) :
    let A (d : D) := {x : ∀ i,X i | r (ι₀ d) (j₀ d) (x (ι₀ d)) = r (ι₁ d) (j₁ d) (x (ι₁ d))}
    let B (n : ℕ) := (fun (x : ∀ i,X i) (f : F n) => r (ιf n f) (jf n f) (x (ιf n f))) ⁻¹' S n
    let T := countableCliqueBorelBody μ (⋂ d, A d)
    T.Nonempty → Monotone B →
      (∀ ε : ℝ≥0∞, 0<ε → ∃ n, ∀ π∈T, (π : Measure (∀ i,X i)) ((⋃ k,B k)\B n)≤ε) →
      ∃ π∈T, ∀ η∈T, (η : Measure (∀ i,X i)) (⋃ k,B k) ≤ (π : Measure (∀ i,X i)) (⋃ k,B k) := by
  let A (d : D) := {x : ∀ i,X i | r (ι₀ d) (j₀ d) (x (ι₀ d)) = r (ι₁ d) (j₁ d) (x (ι₁ d))}
  let B (n : ℕ) := (fun (x : ∀ i,X i) (f : F n) => r (ιf n f) (jf n f) (x (ιf n f))) ⁻¹' S n
  let T := countableCliqueBorelBody μ (⋂ d, A d)
  change T.Nonempty → Monotone B → _ → _
  intro hN hMono hTail
  choose t ht hb hc using fun i : I =>
    (jointlyBorel_polish_refinement (fun j : J => r i j) (hr i))
  let _ : ∀ i, TopologicalSpace (X i) := t
  let _ : ∀ i, PolishSpace (X i) := ht
  let _ : ∀ i, BorelSpace (X i) := hb
  have hA (d : D) : IsClopen (A d) := by
    let Fd (x : ∀ i,X i) := (r (ι₀ d) (j₀ d) (x (ι₀ d)),r (ι₁ d) (j₁ d) (x (ι₁ d)))
    have hF : Continuous Fd := ((hc _ _).comp (continuous_apply _)).prodMk
      ((hc _ _).comp (continuous_apply _))
    exact (show IsClopen {p : Bool×Bool | p.1=p.2} from isClopen_discrete _).preimage hF
  have hB (n : ℕ) : IsClopen (B n) := by
    have hF : Continuous (fun (x : ∀ i,X i) (f : F n) => r (ιf n f) (jf n f) (x (ιf n f))) :=
      continuous_pi (fun f => (hc _ _).comp (continuous_apply (ιf n f)))
    exact (isClopen_discrete (S n)).preimage hF
  have e : T = countableCliqueCouplingBody μ ∩ ⋂ d, {π : ProbabilityMeasure (∀ i,X i) |
    (π : Measure (∀ i,X i)).real (A d)=1} := by
    ext π
    change ((_ : Prop) ∧ _) ↔ (_ ∧ _)
    refine and_congr_right (fun _ ↦ ?_)
    rw [Set.mem_iInter]
    have eq : (∀ᵐ x ∂(π : Measure (∀ i,X i)), x∈⋂ d,A d) ↔
        ∀ d, ∀ᵐ x ∂(π : Measure (∀ i,X i)), x∈A d := by
      simp only [Set.mem_iInter,ae_all_iff]
    refine eq.trans (forall_congr' fun d ↦ ?_)
    change A d∈ae (π : Measure (∀ i,X i)) ↔ _
    rw [mem_ae_iff_prob_eq_one (hA d).2.measurableSet]
    exact ⟨fun he ↦ by simp [measureReal_def,he],fun he ↦ by
      rw [← ENNReal.toReal_one] at he
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.one_ne_top).1 he⟩
  have hT : IsCompact T := by
    rw [e]
    exact (countableCliqueCouplingBody_isCompact μ).inter_right
      (isClosed_iInter fun j ↦ isClosed_eq (clopen_probability_readout_continuous (hA j)) continuous_const)
  exact increasing_clopen_mass_max T hT hN B hMono hB hTail

#print axioms countableCliqueBorelBody_attains_limit

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Filter Function
open InvariantsUniversality.Transport.JunctionGeometry
open scoped Classical ENNReal
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} {G : SimpleGraph I} [Countable I] [Countable V]
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
variable (C : I → Set V) (μ : ∀ i, Measure (CoordinateRecord (C i) X)) [∀ i, IsFiniteMeasure (μ i)]

noncomputable def tapeHeadFlags (A : Finset I) (x : ∀ i,CliqueRecord C i X) : HeadFlags A :=
  fun p ↦ junctionZeroFlag C μ p.1.1 p.2.1 (x p.1.1)

def tapeHeadBad (G : SimpleGraph I) (A : Finset I) : Set (∀ i,CliqueRecord C i X) :=
  tapeHeadFlags C μ A ⁻¹' junctionBadFlags (G.induce (A : Set I))

omit [Countable I] in
theorem tapeHeadBad_preimage (G : SimpleGraph I) (A : Finset I) :
    cliqueTuple (X := X) C ⁻¹' tapeHeadBad C μ G A = headBad C μ G A := by rfl

theorem measurableSet_tapeHeadBad (G : SimpleGraph I) (A : Finset I) :
    MeasurableSet (tapeHeadBad C μ G A) :=
  (MeasurableSet.of_discrete : MeasurableSet (junctionBadFlags _)).preimage
    (measurable_pi_iff.2 (fun p ↦ (measurable_junctionZeroFlag C μ _ _).comp (measurable_pi_apply p.1.1)))

omit [Countable I] in
theorem tapeHeadBad_mono (hG : G.IsTree) {A D : Finset I} (hAD : A⊆D)
    (hA : (G.induce (A : Set I)).Connected) (hD : (G.induce (D : Set I)).Connected) :
    tapeHeadBad C μ G A ⊆ tapeHeadBad C μ G D := by
  intro x hx
  obtain ⟨u,v,a,b,hu,ha,hv,hb,hd⟩ := hx
  let u' : (D : Set I) := ⟨u,hAD u.property⟩
  let v' : (D : Set I) := ⟨v,hAD v.property⟩
  let a' : (D : Set I) := ⟨a,hAD a.property⟩
  let b' : (D : Set I) := ⟨b,hAD b.property⟩
  have hd' := disjoint_head_cuts_disjoint_global hG hA u v a b hu ha hd
  refine ⟨u',v',a',b',hu,ha,hv,hb,Set.disjoint_left.2 fun z hz hz' ↦ ?_⟩
  exact Set.disjoint_left.1 hd'
    ((junctionCutSide_induced_iff hG hD z u' v' hu).1 hz)
    ((junctionCutSide_induced_iff hG hD z a' b' ha).1 hz')

theorem countable_tape_head_optimizer
    (μp : ∀ i, ProbabilityMeasure (CliqueRecord C i X))
    (H : ℕ → Finset I) (hH : Monotone H)
    (hG : G.IsTree) (hc : ∀ n, (G.induce (H n : Set I)).Connected) :
    let μ (i : I) : Measure (CoordinateRecord (C i) X) := μp i
    let T := countableCliqueBorelBody μp {x | separatorConsistent C G.Adj x}
    let B (n : ℕ) := tapeHeadBad C μ G (H n)
    T.Nonempty → (∀ ε : ℝ≥0∞,0<ε → ∃ n, ∀ π∈T,
      (π : Measure (∀ i,CliqueRecord C i X)) ((⋃ k,B k)\B n)≤ε) →
    ∃ π∈T, ∀ η∈T, (η : Measure (∀ i,CliqueRecord C i X)) (⋃ k,B k)≤
      (π : Measure (∀ i,CliqueRecord C i X)) (⋃ k,B k) := by
  let μ (i : I) : Measure (CoordinateRecord (C i) X) := μp i
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (μp i).property
  let T := countableCliqueBorelBody μp {x | separatorConsistent C G.Adj x}
  let B (n : ℕ) := tapeHeadBad C μ G (H n)
  change T.Nonempty → (∀ ε : ℝ≥0∞,0<ε → ∃ n, ∀ π∈T,
    (π : Measure (∀ i,CliqueRecord C i X)) ((⋃ k,B k)\B n)≤ε) → _
  intro hN hTail
  let J := (V×ℕ) ⊕ I
  let D := Σ i : I, Σ j : I, {p : V×ℕ // G.Adj i j ∧ p.1 ∈ C i ∧ p.1 ∈ C j}
  let r (i : I) (j : J) (x : CliqueRecord C i X) : Bool :=
    match j with
    | .inl (v,n) => if hv : v ∈ C i then MeasurableSpace.mapNatBool (X v) (x ⟨v,hv⟩) n else false
    | .inr f => junctionZeroFlag C μ i f x
  have hr (i : I) (j : J) : Measurable (r i j) := by
    cases j with
    | inl p =>
      obtain ⟨v,n⟩ := p
      by_cases h : v ∈ C i
      · have hm : Measurable (fun x : CliqueRecord C i X => MeasurableSpace.mapNatBool (X v) (x ⟨v,h⟩)) :=
          (MeasurableSpace.measurable_mapNatBool (X v)).comp (measurable_pi_apply (⟨v,h⟩ : C i))
        have ht : Measurable (fun x : CliqueRecord C i X => MeasurableSpace.mapNatBool (X v) (x ⟨v,h⟩) n) :=
          (measurable_pi_apply n).comp hm
        simpa only [r,dite_eq_left h] using ht
      · simpa only [r,dite_eq_right h] using (measurable_const : Measurable (fun _ : CliqueRecord C i X => false))
    | inr f => exact measurable_junctionZeroFlag C μ i f
  let p₀ (d : D) := d.1
  let p₁ (d : D) := d.2.1
  let q (d : D) : J := Sum.inl d.2.2.val
  let Af (d : D) := {x : ∀ i,CliqueRecord C i X | r (p₀ d) (q d) (x (p₀ d))=r (p₁ d) (q d) (x (p₁ d))}
  have hA : (⋂ d, Af d)={x | separatorConsistent C G.Adj x} := by
    ext x
    rw [mem_iInter]
    constructor
    · intro h i j he v hi hj
      apply MeasurableSpace.injective_mapNatBool
      funext n
      have h' := h ⟨i,j,⟨(v,n),he,hi,hj⟩⟩
      simpa only [Af,mem_ofPred_eq,p₀,p₁,q,r,dite_eq_left hi,dite_eq_left hj] using h'
    · intro h d
      obtain ⟨i,j,⟨⟨v,n⟩,he,hi,hj⟩⟩ := d
      have h' := congrArg (fun y => MeasurableSpace.mapNatBool (X v) y n) (h i j he v hi hj)
      simpa only [Af,mem_ofPred_eq,p₀,p₁,q,r,dite_eq_left hi,dite_eq_left hj] using h'
  let F (n : ℕ) := Σ _ : (H n : Set I),(H n : Set I)
  let _ (n : ℕ) : Finite (F n) := by unfold F; infer_instance
  let ι (n : ℕ) (f : F n) : I := f.1.1
  let j (n : ℕ) (f : F n) : J := .inr f.2.1
  let S (n : ℕ) : Set (F n → Bool) := junctionBadFlags (G.induce (H n : Set I))
  have h := countableCliqueBorelBody_attains_limit μp r hr p₀ p₁ q q ι j S
  dsimp only at h
  change (countableCliqueBorelBody μp (⋂ d,Af d)).Nonempty → Monotone B →
    (∀ ε : ℝ≥0∞, 0<ε → ∃ n, ∀ π∈countableCliqueBorelBody μp (⋂ d,Af d),
      (π : Measure (∀ i,CliqueRecord C i X)) ((⋃ k,B k)\B n)≤ε) →
    ∃ π∈countableCliqueBorelBody μp (⋂ d,Af d),
      ∀ η∈countableCliqueBorelBody μp (⋂ d,Af d),
        (η : Measure (∀ i,CliqueRecord C i X)) (⋃ k,B k)≤
          (π : Measure (∀ i,CliqueRecord C i X)) (⋃ k,B k) at h
  rw [hA] at h
  exact h hN (fun _ _ ht ↦ tapeHeadBad_mono C μ hG (hH ht) (hc _) (hc _)) hTail

theorem actual_countable_head_bad_attains
    (μp : ∀ i, ProbabilityMeasure (CliqueRecord C i X))
    (H : ℕ → Finset I) (hH : Monotone H)
    (hG : G.IsTree) (hc : ∀ n, (G.induce (H n : Set I)).Connected)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ v, ∃ i, v∈C i) :
    let μ (i : I) : Measure (CoordinateRecord (C i) X) := μp i
    let T := {π : ProbabilityMeasure (∀ v,X v) | ∀ i, π.map (fun x ↦ cliqueTuple C x i)=μp i}
    let B (n : ℕ) := headBad C μ G (H n)
    T.Nonempty → (∀ ε : ℝ≥0∞,0<ε → ∃ n, ∀ π∈T,
      (π : Measure (∀ v,X v)) ((⋃ k,B k)\B n)≤ε) →
    ∃ π∈T, ∀ η∈T, (η : Measure (∀ v,X v)) (⋃ k,B k)≤(π : Measure (∀ v,X v)) (⋃ k,B k) := by
  let μ (i : I) : Measure (CoordinateRecord (C i) X) := μp i
  let _ : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ (μp i).property
  let T := {π : ProbabilityMeasure (∀ v,X v) | ∀ i, π.map (fun x ↦ cliqueTuple C x i)=μp i}
  let U := countableCliqueBorelBody μp {r | separatorConsistent C G.Adj r}
  let B₀ (n : ℕ) := tapeHeadBad C μ G (H n)
  let r := cliqueTuple (X := X) C
  let B (n : ℕ) := r ⁻¹' B₀ n
  change T.Nonempty → (∀ ε : ℝ≥0∞,0<ε → ∃ n, ∀ π∈T,
    (π : Measure (∀ v,X v)) ((⋃ k,B k)\B n)≤ε) → _
  intro hn hTail
  have mr : Measurable r := cliqueTuple_measurable
  have mB₀ (n : ℕ) : MeasurableSet (B₀ n) := measurableSet_tapeHeadBad C μ G (H n)
  have hpush (π : ProbabilityMeasure (∀ v,X v)) (hπ : π∈T) : π.map r∈U := by
    refine ⟨fun i => ?_,?_⟩
    · apply Subtype.ext
      change ((π : Measure (∀ v,X v)).map r).map (fun x => x i) = _
      rw [Measure.map_map (measurable_pi_apply i) mr]
      exact congrArg (fun m : ProbabilityMeasure (CliqueRecord C i X) => (m : Measure (CliqueRecord C i X))) (hπ i)
    · apply (ae_map_iff mr.aemeasurable separatorConsistent_measurable).2
      exact Eventually.of_forall (fun x => cliqueTuple_consistent x)
  have hNu : U.Nonempty := by
    obtain ⟨π,hπ⟩ := hn
    exact ⟨π.map r,hpush π hπ⟩
  let e := cliqueRecordsMeasurableEquiv (X := X) (E := G.Adj) cov (tree_occurrence_reflTransGen C hRI)
  let o (v : V) : {k : I // v∈C k} := ⟨Classical.choose (cov v),Classical.choose_spec (cov v)⟩
  let decode (x : ∀ i,CliqueRecord C i X) (v : V) : X v := x (o v).1 ⟨v,(o v).2⟩
  have md : Measurable decode :=
    measurable_pi_iff.2 (fun v => (measurable_pi_apply (⟨v,(o v).2⟩ : C (o v).1)).comp
      (measurable_pi_apply (o v).1))
  have hback (L : ProbabilityMeasure (∀ i,CliqueRecord C i X)) (hL : L∈U) :
      (L.map decode∈T) ∧ ((L.map decode : ProbabilityMeasure (∀ v,X v)) : Measure (∀ v,X v)).map r=L := by
    have hre : r ∘ decode =ᵐ[(L : Measure (∀ i,CliqueRecord C i X))] id := by
      filter_upwards [hL.2] with x hx
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
    have h : ((L : Measure (∀ i,CliqueRecord C i X)).map decode).map r=L := by
      rw [Measure.map_map mr md,Measure.map_congr hre,Measure.map_id]
    refine ⟨fun i ↦ ?_,h⟩
    apply Subtype.ext
    change ((L : Measure (∀ i,CliqueRecord C i X)).map decode).map ((fun x => x i) ∘ r) = _
    rw [← Measure.map_map (measurable_pi_apply i) mr,h]
    exact congrArg (fun m : ProbabilityMeasure (CliqueRecord C i X) => (m : Measure (CliqueRecord C i X))) (hL.1 i)
  have hTu : ∀ ε : ℝ≥0∞,0<ε → ∃ n, ∀ π∈U,
      (π : Measure (∀ i,CliqueRecord C i X)) ((⋃ k,B₀ k)\B₀ n)≤ε := by
    intro ε hε
    obtain ⟨n,h⟩ := hTail ε hε
    refine ⟨n,fun L hL ↦ ?_⟩
    rw [← (hback L hL).2,Measure.map_apply mr ((MeasurableSet.iUnion mB₀).diff (mB₀ n)),
      Set.preimage_sdiff,Set.preimage_iUnion]
    exact h (L.map decode) (hback L hL).1
  obtain ⟨L,hL,hmax⟩ := countable_tape_head_optimizer C μp H hH hG hc hNu hTu
  refine ⟨L.map decode,(hback L hL).1,fun η hη ↦ ?_⟩
  have hm := hmax (η.map r) (hpush η hη)
  change ((η : Measure (∀ v,X v)).map r) (⋃ k,B₀ k)≤(L : Measure (∀ i,CliqueRecord C i X)) (⋃ k,B₀ k) at hm
  rw [Measure.map_apply mr (MeasurableSet.iUnion mB₀),← (hback L hL).2,
    Measure.map_apply mr (MeasurableSet.iUnion mB₀),Set.preimage_iUnion] at hm
  exact hm

#print axioms actual_countable_head_bad_attains

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))

omit [Countable I] [Countable V] [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)] in
theorem fullCliqueFamily_eq_actual :
    fullCliqueFamily C (fun i ↦ (μ i).toMeasure)=actualJunctionFamily C μ := by
  ext π
  exact ⟨fun h i ↦ Subtype.ext (h i),fun h i ↦ congrArg ProbabilityMeasure.toMeasure (h i)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The true finite-head excess inequality and an attained bad-event
maximum for the original physical feasible laws. -/
theorem EnumeratedJunction.headExcess_attainment
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d, ∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (hc : ∀ n, (G.induce (H.head n : Set I)).Connected) :
    let S := actualJunctionFamily C μ
    let D (n : ℕ) := headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
    let B := ⋃ n,D n
    let b := ⨆ π : S, π.val.toMeasure B
    let K (n : ℕ) (π : ProbabilityMeasure (∀ d,X d)) := E.onOriginalCliques.physicalReplay
          (fun j ↦ (μ (E.e j)).toMeasure) (E.headIndex n) π.toMeasure
    (∀ n M, ∀ π∈S, π.toMeasure (B\D n)≤replayExcess S (K n) M) ∧
    ((∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), M≠∞ ∧
      replayExcess S (K n) M≤ε) → ∃ π∈S, π.toMeasure B=b) := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
  let _ : ∀ j, IsProbabilityMeasure (m j) := fun j ↦ show IsProbabilityMeasure (μ (E.e j)).toMeasure from inferInstance
  let P₀ := T.canonical m
  let P : ProbabilityMeasure (∀ d,X d) := ⟨P₀,T.canonical_isProbability m⟩
  let S := actualJunctionFamily C μ
  let D (n : ℕ) := headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
  let B := ⋃ n,D n
  let b := ⨆ π : S, π.val.toMeasure B
  let K (n : ℕ) (π : ProbabilityMeasure (∀ d,X d)) := T.physicalReplay m (E.headIndex n) π.toMeasure
  have hS : T.SeparatorConsistent m := fun j ↦ hCons _ _ (E.parent_adj j)
  have hP : P∈S := by
    intro i
    obtain ⟨j,rfl⟩ := E.e.surjective i
    apply Subtype.ext
    exact T.canonical_feasible m hS j
  have hTail (n : ℕ) (M : ℝ≥0∞) (π : ProbabilityMeasure (∀ d,X d)) (hπ : π∈S) :
      π.toMeasure (B\D n)≤replayExcess S (K n) M := by
    let a := E.headIndex n
    let A := coordinatesOfCliques C (H.head n : Set I)
    let e : CoordinateRecord A X ≃ᵐ T.HeadRecord (X := X) a :=
      restrictRecordEquiv (X := X) (E.headCoordinates (E.headIndex_spec n)).symm
    let L := (T.physicalTailKernel m a).comap e e.measurable
    have hE : ∀ (q : ProbabilityMeasure (∀ d,X d)),
        L ∘ₘ (q.toMeasure.map (headProjection C (H.head n)))=K n q := by
      intro q
      change (T.physicalTailKernel m a).comap e e.measurable ∘ₘ
        (q.toMeasure.map (headProjection C (H.head n))) = _
      rw [← Kernel.comp_deterministic_eq_comap,← Measure.comp_assoc,
        Measure.deterministic_comp_eq_map,Measure.map_map e.measurable (measurable_headProjection _ _)]
      rfl
    have ht := actual_countable_witness_tail_bound C (fun j ↦ (μ j).toMeasure)
      H.head hG hRI cov H.mono hc n L M
    change ∀ π∈fullCliqueFamily C (fun i ↦ (μ i).toMeasure),
      π.toMeasure (B\D n)≤replayExcess (fullCliqueFamily C (fun i ↦ (μ i).toMeasure)) _ M at ht
    rw [fullCliqueFamily_eq_actual μ] at ht
    have eqK : (fun q : ProbabilityMeasure (∀ d,X d) ↦ L ∘ₘ
      (q.toMeasure.map (headProjection C (H.head n))))=K n := funext hE
    rw [eqK] at ht
    exact ht π hπ
  change (∀ n M,∀ π∈S,π.toMeasure (B\D n)≤replayExcess S (K n) M) ∧ _
  refine ⟨hTail,?_⟩
  intro hCut
  obtain ⟨π,hπ,hmax⟩ := actual_countable_head_bad_attains C μ H.head H.mono hG hc hRI cov
    ⟨P,hP⟩ (fun ε hε ↦ by
      obtain ⟨n,M,_,h⟩ := hCut ε hε
      exact ⟨n,fun q hq ↦ (hTail n M q hq).trans h⟩)
  change π∈S at hπ
  exact ⟨π,hπ,le_antisymm (le_iSup (fun q : S ↦ q.val.toMeasure B) ⟨π,hπ⟩)
    (iSup_le (fun q : S ↦ hmax q.val q.property))⟩

#print axioms EnumeratedJunction.headExcess_attainment

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function Filter
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

/-- Narrow continuity is obtained on a genuine Cantor subcopy
inside the original Borel phase space, in the supplied outcome
topology. Every phase on this Cantor subcopy is retained. -/
theorem borel_law_bank_cantor_continuity
    {A W : Type*} [MeasurableSpace A] [StandardBorelSpace A] [Uncountable A]
    [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]
    (Q : A → Measure W) (mQ : Measurable Q) [∀ z, IsProbabilityMeasure (Q z)] :
    ∃ e : (ℕ→Bool)→A, Measurable e ∧ Injective e ∧ MeasurableSet (Set.range e) ∧
      @Continuous (ℕ→Bool) (ProbabilityMeasure W) _ _ (fun t ↦ ⟨Q (e t),inferInstance⟩) := by
  obtain ⟨b,hb⟩ := TopologicalSpace.exists_seq_basis (α := W)
  let U (s : Finset ℕ) := ⋃ i∈s,b i
  have mU (s : Finset ℕ) : MeasurableSet (U s) :=
    (isOpen_iUnion (fun i ↦ isOpen_iUnion (fun _ ↦ hb.isOpen ⟨i,rfl⟩))).measurableSet
  let read (s : Finset ℕ) (t : A) := Q t (U s)
  have mR (s : Finset ℕ) : Measurable (read s) := (Measure.measurable_coe (mU s)).comp mQ
  obtain ⟨t,pt,bt,ct⟩ := jointlyBorel_polish_refinement read mR
  let _ : TopologicalSpace A := t
  let _ : PolishSpace A := pt
  let _ : BorelSpace A := bt
  obtain ⟨e,_,he,he'⟩ := isClosed_univ.exists_nat_bool_injection_of_not_countable
    (not_countable_univ (α := A))
  refine ⟨e,he.measurable,he', (isCompact_range he).isClosed.measurableSet,?_⟩
  apply continuous_iff_continuousAt.2
  intro x
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  let J := {s : Finset ℕ | ∀ i∈s,b i⊆G}
  have hUG : (⋃ s : J,U s.val)=G := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨s,hs⟩ := mem_iUnion.1 hy
      obtain ⟨i,hi⟩ := mem_iUnion.1 hs
      obtain ⟨hiy,hb'⟩ := mem_iUnion.1 hi
      exact s.property i hiy hb'
    · intro y hy
      obtain ⟨u,⟨i,rfl⟩,hiy,hiG⟩ := hb.exists_subset_of_mem_open hy hG
      apply mem_iUnion.2
      let s : J := ⟨{i},fun j hj ↦ (Finset.mem_singleton.1 hj).symm ▸ hiG⟩
      exact ⟨s,mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨Finset.mem_singleton_self i,hiy⟩⟩⟩
  have hU : Directed (· ⊆ ·) (fun s : J ↦ U s.val) := by
    intro s t
    let w : J := ⟨s.val∪t.val,fun i hi ↦
      (Finset.mem_union.1 hi).elim (s.property i) (t.property i)⟩
    refine ⟨w,?_,?_⟩
    · exact iUnion₂_mono' (fun i hi ↦ ⟨i,Finset.mem_union_left _ hi,Subset.rfl⟩)
    · exact iUnion₂_mono' (fun i hi ↦ ⟨i,Finset.mem_union_right _ hi,Subset.rfl⟩)
  change Q (e x) G ≤ (𝓝 x).liminf (fun y ↦ Q (e y) G)
  rw [← hUG,hU.measure_iUnion]
  apply iSup_le
  intro s
  have hC : Continuous (fun y ↦ Q (e y) (U s.val)) := (ct s.val).comp he
  have hAt : Tendsto (fun y ↦ Q (e y) (U s.val)) (𝓝 x) (𝓝 (Q (e x) (U s.val))) := hC.continuousAt
  rw [← hAt.liminf_eq]
  exact Filter.liminf_le_liminf (Filter.Eventually.of_forall (fun y ↦
    measure_mono (subset_iUnion (fun z : J ↦ U z.val) s))) (by isBoundedDefault) (by isBoundedDefault)

#print axioms borel_law_bank_cantor_continuity

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

/-- Relabel one measurable Cantor subcopy and erase every phase
outside it, without changing any of the label-event preimages. -/
theorem measurable_relabel_phase
    {A B W : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace W]
    [StandardBorelSpace B] [Nonempty B] [MeasurableSpace.CountablySeparated A]
    (θ : W→Unit ⊕ A) (mθ : Measurable θ)
    (e : B→A) (me : Measurable e) (he : Injective e) :
    ∃ φ : W→Unit ⊕ B, Measurable φ ∧
      (∀ t : B, φ ⁻¹' {Sum.inr t}=θ ⁻¹' {Sum.inr (e t)}) ∧
      {x | φ x≠Sum.inl ()} ⊆ {x | θ x≠Sum.inl ()} := by
  let emb := me.measurableEmbedding he
  let ι : A→Unit ⊕ B := fun a ↦
    if a∈range e then Sum.inr (emb.invFun a) else Sum.inl ()
  have mι : Measurable ι :=
    Measurable.ite emb.measurableSet_range (measurable_inr.comp emb.measurable_invFun) measurable_const
  let F : Unit ⊕ A→Unit ⊕ B := Sum.elim (fun _ ↦ Sum.inl ()) ι
  have mF : Measurable F := measurable_const.sumElim mι
  refine ⟨F ∘ θ,mF.comp mθ,?_ ,?_⟩
  · intro t
    ext x
    change F (θ x)=Sum.inr t ↔ θ x=Sum.inr (e t)
    rcases h : θ x with u|a
    · simp [F]
    · constructor
      · intro hx
        change ι a=Sum.inr t at hx
        by_cases ha : a∈range e
        · obtain ⟨u,rfl⟩ := ha
          rw [show ι (e u)=Sum.inr u by simp [ι,emb.leftInverse_invFun _]] at hx
          exact congrArg Sum.inr (congrArg e (Sum.inr.inj hx))
        · change (if a∈range e then Sum.inr (emb.invFun a) else Sum.inl ())=Sum.inr t at hx
          rw [ite_eq_right ha] at hx
          cases hx
      · intro hx
        obtain rfl := Sum.inr.inj hx
        change ι (e t)=Sum.inr t
        simp [ι,emb.leftInverse_invFun _]
  · intro x hx hn
    exact hx (by change F (θ x)=Sum.inl (); rw [hn]; rfl)


#print axioms measurable_relabel_phase

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal NNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {A W : Type*} [MeasurableSpace A] [MeasurableSpace W]

noncomputable def phaseMixture
    (Q : A → ProbabilityMeasure W) (mQ : Measurable (fun a ↦ (Q a).toMeasure))
    (ν : ProbabilityMeasure A) : ProbabilityMeasure W :=
    ⟨ν.toMeasure.bind (fun a ↦ (Q a).toMeasure),⟨by
      rw [Measure.bind_apply MeasurableSet.univ mQ.aemeasurable]
      simp⟩⟩

/-- Narrowly continuous probability averaging of actual physical laws. -/
theorem phaseMixture_continuous
    [TopologicalSpace A] [CompactSpace A] [BorelSpace A]
    [TopologicalSpace W] [OpensMeasurableSpace W]
    (Q : A → ProbabilityMeasure W) (mQ : Measurable (fun a ↦ (Q a).toMeasure))
    (hQ : Continuous Q) :
    Continuous (phaseMixture Q mQ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.2
  intro u
  let g (a : A) : ℝ≥0 := (Q a).toFiniteMeasure.testAgainstNN u
  have hg : Continuous g := (FiniteMeasure.continuous_testAgainstNN_eval u).comp
    (ProbabilityMeasure.toFiniteMeasure_continuous.comp hQ)
  let f : BoundedContinuousFunction A ℝ≥0 := BoundedContinuousFunction.mkOfCompact ⟨g,hg⟩
  have hEq (a : A) : (f a : ℝ≥0∞)=∫⁻ w, (u w : ℝ≥0∞) ∂(Q a).toMeasure :=
    FiniteMeasure.testAgainstNN_coe_eq
  have hcomp : (fun ν : ProbabilityMeasure A ↦ ∫⁻ w, (u w : ℝ≥0∞) ∂(phaseMixture Q mQ ν).toMeasure) =
      (fun ν : ProbabilityMeasure A ↦ ∫⁻ a, (f a : ℝ≥0∞) ∂ν.toMeasure) := by
    funext ν
    change (∫⁻ w, (u w : ℝ≥0∞) ∂ν.toMeasure.bind (fun a ↦ (Q a).toMeasure))=_
    rw [Measure.lintegral_bind mQ.aemeasurable
      (BoundedContinuousFunction.measurable_coe_ennreal_comp u).aemeasurable]
    exact lintegral_congr (fun a ↦ (hEq a).symm)
  rw [hcomp]
  exact ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f

theorem phaseMixture_affine
    (Q : A → ProbabilityMeasure W) (mQ : Measurable (fun a ↦ (Q a).toMeasure))
    (p q ν : ProbabilityMeasure A) (a b : ℝ≥0∞)
    (hν : ν.toMeasure=a • p.toMeasure+b • q.toMeasure) :
    (phaseMixture Q mQ ν).toMeasure=
      a • (phaseMixture Q mQ p).toMeasure+b • (phaseMixture Q mQ q).toMeasure := by
  let κ : Kernel A W := ⟨fun a ↦ (Q a).toMeasure,mQ⟩
  change κ ∘ₘ ν.toMeasure=a • (κ ∘ₘ p.toMeasure)+b • (κ ∘ₘ q.toMeasure)
  rw [hν,Measure.comp_add,Measure.comp_smul,Measure.comp_smul]

#print axioms phaseMixture_continuous
#print axioms phaseMixture_affine

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable (H : ℕ → Finset I)

/-- At an actual optimizer, the phase bank can be thinned to a
genuine narrowly continuous Cantor family in any given compatible
Polish realization, without losing any label mass. -/
theorem countable_actual_narrow_erasure_bank
    (hG : G.IsTree) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i) (hH : Monotone H) (hc : ∀ n,(G.induce (H n : Set I)).Connected)
    (π : ProbabilityMeasure (∀ d,X d)) (hπ : π∈actualJunctionFamily C μ) :
    let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H n)
    let b := π.toMeasure B
    ∃ φ : (∀ d,X d) → Unit ⊕ Stream, ∃ η : Stream → Measure (∀ d,X d),
      ∃ Q : Stream→ProbabilityMeasure (∀ d,X d),
      Measurable φ ∧ Measurable η ∧ Continuous Q ∧
      {x | φ x≠Sum.inl ()}⊆B ∧
      (∀ t, Q t∈actualJunctionFamily C μ) ∧
      (∀ t, (Q t).toMeasure=π.toMeasure.restrict Bᶜ+η t ∧
        η t univ=b ∧ η t (φ ⁻¹' {Sum.inr t})=b) := by
  let m (i : I) := (μ i).toMeasure
  let _ : ∀ i, IsFiniteMeasure (m i) := fun i ↦ show IsFiniteMeasure (μ i).toMeasure from inferInstance
  let B := ⋃ n,headBad C m G (H n)
  have mB : MeasurableSet B := MeasurableSet.iUnion fun n ↦ measurableSet_headBad C m G _
  let P := (univ : Set (FirstFailurePattern C m H G))
  have hB : (⋃ i : P,firstFailureSlice C m H G i.val)=B := by
    change (⋃ i : P,firstFailureSlice C m H G i.val)=(⋃ n,headBad C m G (H n))
    rw [← firstFailureSlices_cover C m H G hH]
    ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨i,hi⟩ ↦ ⟨i.val,hi⟩,fun ⟨i,hi⟩ ↦ ⟨⟨i,mem_univ _⟩,hi⟩⟩
  have hhπ : ∀ i, π.toMeasure.map (staticCliqueRead C i)=m i :=
    fun i ↦ congrArg ProbabilityMeasure.toMeasure (hπ i)
  obtain ⟨θ,ζ,mθ,mζ,hθ,hζ⟩ :=
    countable_actual_phase_readout C m H hG hRI cov hH hc π.toMeasure hhπ P
  rw [hB] at hθ hζ
  let Q₀ (t : Stream) : Measure (∀ d,X d) := π.toMeasure.restrict Bᶜ+ζ t
  have mQ₀ : Measurable Q₀ := by
    apply Measure.measurable_measure.2
    intro A hA
    simp only [Q₀,Measure.add_apply]
    exact measurable_const.add ((Measure.measurable_coe hA).comp mζ)
  let _ (t : Stream) : IsProbabilityMeasure (Q₀ t) := ⟨(hζ t).1.trans measure_univ⟩
  let _ : Uncountable Stream := not_countable_iff.1 (fun hn ↦ by
    have hU : (univ : Set Stream).Countable := countable_univ_iff.2 hn
    have e : fair ℕ (univ : Set Stream)=0 := hU.measure_zero _
    rw [measure_univ] at e
    exact one_ne_zero e)
  obtain ⟨e,me,he,_,hcQ⟩ := borel_law_bank_cantor_continuity Q₀ mQ₀
  obtain ⟨φ,mφ,hφ,hφSub⟩ := measurable_relabel_phase θ mθ e me he
  let Q (t : Stream) : ProbabilityMeasure (∀ d,X d) := ⟨Q₀ (e t),inferInstance⟩
  refine ⟨φ,ζ ∘ e,Q,mφ,mζ.comp me,hcQ,?_,?_,?_⟩
  · exact hφSub.trans (fun x hx ↦ by
      by_contra hn
      exact hx ((hθ x).2 hn))
  · intro t i
    apply Subtype.ext
    exact (hζ (e t)).2.1 i
  · intro t
    refine ⟨rfl,(hζ (e t)).2.2.1,?_⟩
    change ζ (e t) (φ ⁻¹' {Sum.inr t})=π.toMeasure B
    rw [hφ t]
    let A := θ ⁻¹' {Sum.inr (e t)}
    have mA : MeasurableSet A := mθ (measurableSet_stream_label (e t))
    have hA : A⊆B := by
      intro x hx
      have hx' : θ x=Sum.inr (e t) := hx
      by_contra hn
      cases hx'.symm.trans ((hθ x).2 hn)
    have hZero : (π.toMeasure.restrict Bᶜ) A=0 := by
      have hd : Disjoint A Bᶜ := Set.disjoint_left.2 (fun x hx hy ↦ hy (hA hx))
      rw [Measure.restrict_apply mA,hd.inter_eq,measure_empty]
    have hz := (hζ (e t)).2.2.2.1
    change (π.toMeasure.restrict Bᶜ+ζ (e t)) A=π.toMeasure B at hz
    rwa [Measure.add_apply,hZero,zero_add] at hz

#print axioms countable_actual_narrow_erasure_bank

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {A W : Type*} [MeasurableSpace A] [MeasurableSpace W]

/-- The full signed variation norm, written as the sum of the two
positive difference masses. -/
noncomputable def signedVariationDistance (p q : Measure A) : ℝ≥0∞ :=
    (p-q) univ+(q-p) univ

theorem signedVariationDistance_eq_toSignedMeasure (p q : Measure A)
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    signedVariationDistance p q = (p.toSignedMeasure-q.toSignedMeasure).totalVariation univ := by
  rw [signedVariationDistance,SignedMeasure.totalVariation,
    Measure.toJordanDecomposition_toSignedMeasure_sub,
    Measure.jordanDecompositionOfToSignedMeasureSub_posPart,Measure.jordanDecompositionOfToSignedMeasureSub_negPart,
    Measure.add_apply]

theorem phaseMeasure_comp_mono (κ : Kernel A W) :
    Monotone (fun p : Measure A ↦ κ ∘ₘ p) := by
  intro p q h
  apply Measure.le_iff.2
  intro U hU
  rw [Measure.bind_apply hU κ.aemeasurable,Measure.bind_apply hU κ.aemeasurable]
  exact lintegral_mono' h le_rfl

theorem phaseMeasure_comp_sub_le (κ : Kernel A W) (p q : Measure A)
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    (κ ∘ₘ p)-(κ ∘ₘ q)≤κ ∘ₘ (p-q) := by
  have h : p≤(p-q)+q := Measure.sub_le_iff_le_add.1 le_rfl
  have h' := phaseMeasure_comp_mono κ h
  change (κ ∘ₘ p)≤κ ∘ₘ (p-q+q) at h'
  rw [Measure.comp_add] at h'
  exact Measure.sub_le_of_le_add h'

theorem phaseVariation_comp_le (κ : Kernel A W) (p q : Measure A)
    [IsFiniteMeasure p] [IsFiniteMeasure q] (b : ℝ≥0∞)
    (hκ : ∀ a, κ a univ≤b) :
    signedVariationDistance (κ ∘ₘ p) (κ ∘ₘ q)≤b*signedVariationDistance p q := by
  have h (m : Measure A) : (κ ∘ₘ m) univ≤b*m univ := by
    rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable,← MeasureTheory.lintegral_const]
    exact lintegral_mono hκ
  exact (add_le_add ((Measure.le_iff'.1 (phaseMeasure_comp_sub_le κ p q) _).trans (h _))
    ((Measure.le_iff'.1 (phaseMeasure_comp_sub_le κ q p) _).trans (h _))).trans_eq (mul_add _ _ _).symm

theorem phaseMeasure_add_sub_add (k p q : Measure A)
    [IsFiniteMeasure k] [IsFiniteMeasure p] [IsFiniteMeasure q] :
    (k+p)-(k+q)=p-q := by
  apply le_antisymm
  · apply Measure.sub_le_of_le_add
    have h : p≤(p-q)+q := Measure.sub_le_iff_le_add.1 le_rfl
    calc k+p ≤ k+((p-q)+q) := add_le_add le_rfl h
      _ = (p-q)+(k+q) := add_left_comm _ _ _
  · apply Measure.sub_le_of_le_add
    have h : k+p≤((k+p)-(k+q))+(k+q) := Measure.sub_le_iff_le_add.1 le_rfl
    apply Measure.le_of_add_le_add_left (μ := k)
    simpa only [add_left_comm,add_assoc] using h

theorem phaseMeasure_smul_sub (b : ℝ≥0∞) (hb : b≠∞) (p q : Measure A)
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    (b • p)-(b • q)=b • (p-q) := by
  by_cases h : b=0
  · simp [h]
  have hq : IsFiniteMeasure (b • q) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hb.lt_top (measure_lt_top q univ)⟩
  have hp : IsFiniteMeasure (b • p) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hb.lt_top (measure_lt_top p univ)⟩
  apply le_antisymm
  · apply Measure.sub_le_of_le_add
    rw [← smul_add]
    exact smul_mono_right _ (Measure.sub_le_iff_le_add.1 le_rfl)
  · have H : b • p≤(b • p-b • q)+b • q := Measure.sub_le_iff_le_add.1 le_rfl
    have ht := smul_mono_right b⁻¹ H
    rw [smul_add,smul_smul,smul_smul,ENNReal.inv_mul_cancel h hb,one_smul,one_smul] at ht
    have h' := smul_mono_right b (Measure.sub_le_of_le_add ht)
    rwa [smul_smul,ENNReal.mul_inv_cancel h hb,one_smul] at h'

theorem phaseVariation_scale (b : ℝ≥0∞) (hb : b≠∞) (p q : Measure A)
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    signedVariationDistance (b • p) (b • q)=b*signedVariationDistance p q := by
  rw [signedVariationDistance,signedVariationDistance,phaseMeasure_smul_sub _ hb,
    phaseMeasure_smul_sub _ hb,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_add]

#print axioms signedVariationDistance_eq_toSignedMeasure
#print axioms phaseVariation_comp_le
#print axioms phaseVariation_scale

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {A W : Type*} [MeasurableSpace A] [MeasurableSpace W]

noncomputable def exactPhaseReader (φ : W→Unit ⊕ A) (mφ : Measurable φ) : Kernel W A :=
  ⟨Sum.elim (fun _ ↦ 0) Measure.dirac ∘ φ,
    (measurable_const.sumElim Measure.measurable_dirac).comp mφ⟩

theorem exactPhaseReader_univ (φ : W→Unit ⊕ A) (mφ : Measurable φ) :
    ∀ x, exactPhaseReader φ mφ x univ≤1 := by
  intro x
  change Sum.elim (fun _ ↦ 0) Measure.dirac (φ x) univ≤1
  cases φ x <;> simp

theorem measurableSet_phaseSingleton [MeasurableSingletonClass A] (a : A) :
    MeasurableSet ({Sum.inr a} : Set (Unit ⊕ A)) := by
  apply measurableSet_sum_iff.2
  constructor
  · simp
  · rw [show Sum.inr ⁻¹' {Sum.inr a} = ({a} : Set A) from by ext x; simp]
    exact measurableSet_singleton _

theorem exactPhaseReader_recovers_label [MeasurableSingletonClass A]
    (φ : W→Unit ⊕ A) (mφ : Measurable φ) (a : A)
    (q : Measure W) [IsFiniteMeasure q] (b : ℝ≥0∞)
    (hMass : q univ=b) (hExact : q (φ ⁻¹' {Sum.inr a})=b) :
    exactPhaseReader φ mφ ∘ₘ q=b • Measure.dirac a := by
  let D := φ ⁻¹' {Sum.inr a}
  have mD : MeasurableSet D := mφ (measurableSet_phaseSingleton a)
  have hD : D∈ae q := by
    apply mem_ae_iff.2
    rw [measure_compl mD (measure_ne_top _ _)]
    change q univ-q (φ ⁻¹' {Sum.inr a})=0
    rw [hMass,hExact,tsub_self]
  have e : (⇑(exactPhaseReader φ mφ)) =ᵐ[q] (fun _ ↦ Measure.dirac a) := by
    filter_upwards [hD] with x hx
    have hx' : φ x=Sum.inr a := hx
    change Sum.elim (fun _ ↦ 0) Measure.dirac (φ x)=_
    rw [hx']
    rfl
  change q.bind (exactPhaseReader φ mφ)=_
  rw [Measure.bind_congr_right e,Measure.bind_const,hMass]

/-- The full signed variation metric is multiplied by exactly the
calibrated nonerased mass, not just bounded by that mass. -/
theorem calibrated_mixture_variation [MeasurableSingletonClass A]
    (φ : W→Unit ⊕ A) (mφ : Measurable φ)
    (Q : A → ProbabilityMeasure W) (mQ : Measurable (fun a ↦ (Q a).toMeasure))
    (rem : Measure W) [IsFiniteMeasure rem]
    (η : A→Measure W) (mη : Measurable η) (b : ℝ≥0∞) (hb : b≠∞)
    (hRem : ∀ᵐ x ∂rem, φ x=Sum.inl ())
    (hQ : ∀ a, (Q a).toMeasure=rem+η a)
    (hMass : ∀ a, η a univ=b)
    (hExact : ∀ a, η a (φ ⁻¹' {Sum.inr a})=b) :
    (∀ p : ProbabilityMeasure A, exactPhaseReader φ mφ ∘ₘ (phaseMixture Q mQ p).toMeasure=b • p.toMeasure) ∧
    ∀ p q : ProbabilityMeasure A,
      signedVariationDistance (phaseMixture Q mQ p).toMeasure (phaseMixture Q mQ q).toMeasure=
        b*signedVariationDistance p.toMeasure q.toMeasure := by
  let κ : Kernel A W := ⟨fun a ↦ (Q a).toMeasure,mQ⟩
  let k : Kernel A W := ⟨η,mη⟩
  let ρ := exactPhaseReader φ mφ
  have hRec (a : A) : (ρ ∘ₖ κ) a=b • Measure.dirac a := by
    have ha : IsFiniteMeasure (η a) := ⟨(hMass a).trans_lt hb.lt_top⟩
    rw [Kernel.comp_apply]
    change ρ ∘ₘ (Q a).toMeasure = _
    rw [hQ,Measure.comp_add,exactPhaseReader_recovers_label φ mφ a (η a) b (hMass a) (hExact a)]
    have e : ⇑ρ =ᵐ[rem] (fun _ ↦ 0) := by
      filter_upwards [hRem] with x hx
      change Sum.elim (fun _ ↦ 0) Measure.dirac (φ x)=_
      rw [hx]
      rfl
    change rem.bind ρ + _ = _
    rw [Measure.bind_congr_right e,Measure.bind_const,smul_zero,zero_add]
  have hm (p : ProbabilityMeasure A) :
      ρ ∘ₘ (phaseMixture Q mQ p).toMeasure=b • p.toMeasure := by
    change ρ ∘ₘ (κ ∘ₘ p.toMeasure)=_
    rw [Measure.comp_assoc]
    apply Measure.ext
    intro B mB
    rw [Measure.bind_apply mB (Kernel.aemeasurable _),Measure.smul_apply,smul_eq_mul]
    simp only [hRec,Measure.smul_apply,smul_eq_mul]
    have md : Measurable (fun a : A ↦ Measure.dirac a B) := (Measure.measurable_coe mB).comp Measure.measurable_dirac
    rw [lintegral_const_mul b md]
    congr 1
    exact (Measure.bind_apply (m := p.toMeasure) mB Measure.measurable_dirac.aemeasurable).symm.trans
      (congrArg (fun d : Measure A ↦ d B) Measure.bind_dirac)
  refine ⟨hm,?_⟩
  intro p q
  have hMixt (p : ProbabilityMeasure A) :
      (phaseMixture Q mQ p).toMeasure=rem+(k ∘ₘ p.toMeasure) := by
    change p.toMeasure.bind (fun a ↦ (Q a).toMeasure) = _
    apply Measure.ext
    intro B mB
    rw [Measure.bind_apply mB mQ.aemeasurable,Measure.add_apply,Measure.bind_apply mB k.aemeasurable]
    simp only [hQ,Measure.add_apply]
    have hme : Measurable (fun a : A ↦ η a B) := (Measure.measurable_coe mB).comp mη
    rw [lintegral_add_right _ hme]
    simp [MeasureTheory.lintegral_const]
    rfl
  have hf (p : ProbabilityMeasure A) : IsFiniteMeasure (k ∘ₘ p.toMeasure) := by
    refine ⟨?_⟩
    rw [Measure.bind_apply MeasurableSet.univ k.aemeasurable]
    change (∫⁻ a,η a univ ∂p.toMeasure)<∞
    simp only [hMass,MeasureTheory.lintegral_const,measure_univ,mul_one]
    exact hb.lt_top
  apply le_antisymm
  · rw [hMixt p,hMixt q,signedVariationDistance,phaseMeasure_add_sub_add,phaseMeasure_add_sub_add]
    exact phaseVariation_comp_le k p.toMeasure q.toMeasure b (fun a ↦ (hMass a).le)
  · have h := phaseVariation_comp_le ρ (phaseMixture Q mQ p).toMeasure
      (phaseMixture Q mQ q).toMeasure 1 (exactPhaseReader_univ φ mφ)
    rw [hm,hm,phaseVariation_scale _ hb,one_mul] at h
    exact h

#print axioms calibrated_mixture_variation

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory ProbabilityTheory.Kernel
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {A W : Type*}
  [TopologicalSpace A] [T2Space A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace W] [PolishSpace W] [MeasurableSpace W] [BorelSpace W]

theorem calibrate_narrow_mixture_embedding
    (φ : W→Unit ⊕ A) (mφ : Measurable φ)
    (Q : A→ProbabilityMeasure W) (mQ : Measurable (fun a ↦ (Q a).toMeasure)) (cQ : Continuous Q)
    (rem : Measure W) [IsFiniteMeasure rem]
    (η : A→Measure W) (mη : Measurable η) (b : ℝ≥0∞) (hb : 0<b) (hb' : b≠∞)
    (hRem : ∀ᵐ x ∂rem, φ x=Sum.inl ())
    (hQ : ∀ a, (Q a).toMeasure=rem+η a)
    (hMass : ∀ a, η a univ=b)
    (hExact : ∀ a, η a (φ ⁻¹' {Sum.inr a})=b) :
    let mix := phaseMixture Q mQ
    Topology.IsClosedEmbedding mix ∧
      (∀ p q ν : ProbabilityMeasure A, ∀ a b : ℝ≥0∞,
        ν.toMeasure=a • p.toMeasure+b • q.toMeasure →
        (mix ν).toMeasure=a • (mix p).toMeasure+b • (mix q).toMeasure) ∧
      (∀ p q,signedVariationDistance (mix p).toMeasure (mix q).toMeasure=
        b*signedVariationDistance p.toMeasure q.toMeasure) := by
  obtain ⟨hRead,hTV⟩ := calibrated_mixture_variation φ mφ Q mQ rem η mη b hb' hRem hQ hMass hExact
  have hI : Injective (phaseMixture Q mQ) := by
    intro p q h
    have hEq := congrArg (fun ν : ProbabilityMeasure W ↦ exactPhaseReader φ mφ ∘ₘ ν.toMeasure) h
    change exactPhaseReader φ mφ ∘ₘ (phaseMixture Q mQ p).toMeasure =
      exactPhaseReader φ mφ ∘ₘ (phaseMixture Q mQ q).toMeasure at hEq
    rw [hRead p,hRead q] at hEq
    apply ProbabilityMeasure.toMeasure_injective
    simpa only [smul_smul,ENNReal.inv_mul_cancel hb.ne' hb',one_smul] using
      congrArg (fun m : Measure A ↦ b⁻¹ • m) hEq
  exact ⟨(phaseMixture_continuous Q mQ cQ).isClosedEmbedding hI,
    phaseMixture_affine Q mQ,hTV⟩

#print axioms calibrate_narrow_mixture_embedding

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable (H : ℕ → Finset I)

theorem countable_calibrated_physical_simplex
    (hG : G.IsTree) (hRI : ∀ d : V,(G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i) (hH : Monotone H) (hc : ∀ n,(G.induce (H n : Set I)).Connected)
    (π : ProbabilityMeasure (∀ d,X d)) (hπ : π∈actualJunctionFamily C μ)
    (hb : let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H n); 0<π.toMeasure B)
    (hmax : let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H n);
      ∀ ν∈actualJunctionFamily C μ,ν.toMeasure B≤π.toMeasure B) :
    let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H n)
    let b := π.toMeasure B
    let S := actualJunctionFamily C μ
    ∃ φ : (∀ d,X d)→Unit ⊕ Stream, ∃ η : Stream→Measure (∀ d,X d),
      ∃ Q : Stream→ProbabilityMeasure (∀ d,X d),
      ∃ mQ : Measurable (fun t ↦ (Q t).toMeasure),
      Measurable φ ∧ Measurable η ∧ Continuous Q ∧
      (∀ ν∈S,ν.toMeasure {x | φ x≠Sum.inl ()}≤b) ∧
      (∀ t, Q t∈S ∧ (Q t).toMeasure=π.toMeasure.restrict Bᶜ+η t ∧
        (Q t).toMeasure (φ ⁻¹' {Sum.inr t})=b ∧
        (Q t).toMeasure (φ ⁻¹' {Sum.inl ()})=1-b) ∧
      let mix := phaseMixture Q mQ
      Topology.IsClosedEmbedding mix ∧ (∀ p,mix p∈S) ∧
      (∀ p q ν : ProbabilityMeasure Stream, ∀ a c : ℝ≥0∞,
        ν.toMeasure=a • p.toMeasure+c • q.toMeasure →
        (mix ν).toMeasure=a • (mix p).toMeasure+c • (mix q).toMeasure) ∧
      (∀ p q,signedVariationDistance (mix p).toMeasure (mix q).toMeasure=
        b*signedVariationDistance p.toMeasure q.toMeasure) := by
  let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H n)
  let b := π.toMeasure B
  let S := actualJunctionFamily C μ
  have mB : MeasurableSet B := MeasurableSet.iUnion (fun n ↦ measurableSet_headBad C _ G _)
  obtain ⟨φ,η,Q,mφ,mη,cQ,hφ,hQ,hEta⟩ :=
    countable_actual_narrow_erasure_bank μ H hG hRI cov hH hc π hπ
  have mQ : Measurable (fun t ↦ (Q t).toMeasure) := by
    apply Measure.measurable_measure.2
    intro A hA
    have e : (fun t ↦ (Q t).toMeasure A) = fun t ↦ π.toMeasure.restrict Bᶜ A+η t A := by
      funext t
      rw [(hEta t).1,Measure.add_apply]
    rw [e]
    exact measurable_const.add ((Measure.measurable_coe hA).comp mη)
  have hCap (ν : ProbabilityMeasure (∀ d,X d)) (hν : ν∈S) :
      ν.toMeasure {x | φ x≠Sum.inl ()}≤b :=
    (measure_mono hφ).trans (hmax ν hν)
  have hLabel (t : Stream) : (Q t).toMeasure (φ ⁻¹' {Sum.inr t})=b := by
    apply le_antisymm
    · apply le_trans (measure_mono ?_) (hCap (Q t) (hQ t))
      intro x hx he
      have hx' : φ x=Sum.inr t := hx
      cases hx'.symm.trans he
    · rw [(hEta t).1,Measure.add_apply,(hEta t).2.2]
      exact le_add_self
  have hErase (t : Stream) : (Q t).toMeasure (φ ⁻¹' {Sum.inl ()})=1-b := by
    let A := {x | φ x≠Sum.inl ()}
    have mA : MeasurableSet A := by
      change MeasurableSet ((φ ⁻¹' ({Sum.inl ()} : Set (Unit ⊕ Stream)))ᶜ)
      apply MeasurableSet.compl
      apply mφ
      apply measurableSet_sum_iff.2
      constructor
      · rw [show (Sum.inl : Unit→Unit ⊕ Stream) ⁻¹' {Sum.inl ()}=({()} : Set Unit) from by ext x; simp]
        exact measurableSet_singleton _
      · rw [show (Sum.inr : Stream→Unit ⊕ Stream) ⁻¹' {Sum.inl ()}=(∅ : Set Stream) from by ext x; simp]
        exact MeasurableSet.empty
    have hM : (Q t).toMeasure A=b := by
      apply le_antisymm (hCap _ (hQ t))
      rw [← hLabel t]
      apply measure_mono
      intro x hx he
      have hx' : φ x=Sum.inr t := hx
      cases hx'.symm.trans he
    have E : φ ⁻¹' {Sum.inl ()} = Aᶜ := by ext x; simp [A]
    rw [E,measure_compl mA (measure_ne_top _ _),hM,measure_univ]
  let rem := π.toMeasure.restrict Bᶜ
  have hr : ∀ᵐ x ∂rem, φ x=Sum.inl () := by
    apply (ae_restrict_iff' mB.compl).2
    exact Filter.Eventually.of_forall (fun x hx ↦ by
      by_contra hh
      exact hx (hφ hh))
  obtain ⟨hEmb,hAff,hTV⟩ := calibrate_narrow_mixture_embedding (A := ℕ→Bool) φ mφ Q mQ cQ rem η mη b hb
    (measure_ne_top _ _) hr (fun t ↦ (hEta t).1) (fun t ↦ (hEta t).2.1)
    (fun t ↦ (hEta t).2.2)
  refine ⟨φ,η,Q,mQ,mφ,mη,cQ,hCap,fun t ↦ ⟨hQ t,(hEta t).1,hLabel t,hErase t⟩,
    hEmb,?_,hAff,hTV⟩
  intro p i
  apply Subtype.ext
  change (p.toMeasure.bind (fun t ↦ (Q t).toMeasure)).map (staticCliqueRead C i)=(μ i).toMeasure
  apply Measure.ext
  intro A mA
  have mr := measurable_staticCliqueRead (X := X) C i
  rw [Measure.map_apply mr mA,Measure.bind_apply (mr mA) mQ.aemeasurable]
  have h (t : Stream) : (Q t).toMeasure ((staticCliqueRead C i) ⁻¹' A)=(μ i).toMeasure A := by
    have H := congrArg (fun ν : ProbabilityMeasure (CoordinateRecord (C i) X) ↦ ν.toMeasure A) (hQ t i)
    change ((Q t).toMeasure.map (staticCliqueRead C i)) A= _ at H
    rwa [Measure.map_apply mr mA] at H
  simp [h,MeasureTheory.lintegral_const]

#print axioms countable_calibrated_physical_simplex

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {Ω : Type*} [MeasurableSpace Ω]

theorem unitScore_le_one (π : ProbabilityMeasure Ω) (f : UnitScore Ω) :
    scoreRead π f≤1 :=
  (lintegral_mono f.property.2).trans_eq (by simp)

theorem compact_weak_body_unitScore_max
    (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Set (ProbabilityMeasure Ω)) (hU : ∀ π∈U,π.toMeasure≪P)
    (hN : U.Nonempty)
    (hK : IsCompact ((fun π : ProbabilityMeasure Ω ↦
      toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P π.toMeasure)) '' U))
    (f : UnitScore Ω) : ∃ π∈U, ∀ ν∈U, scoreRead ν f≤scoreRead π f := by
  let M := P.withDensity f.val
  have hM : M≤(1:ℝ≥0∞) • P :=
    (withDensity_mono (Filter.Eventually.of_forall f.property.2)).trans_eq
      (withDensity_one.trans (one_smul _ _).symm)
  let ℓ := L1dominatedIntegral P M ENNReal.one_ne_top hM
  let F (π : ProbabilityMeasure Ω) :=
    toWeakSpace ℝ (Lp ℝ 1 P) (actualL1Density P π.toMeasure)
  have hEval : ∀ π∈U, ℓ (actualL1Density P π.toMeasure)=(scoreRead π f).toReal := by
    intro π hπ
    let d (x : Ω) := (π.toMeasure.rnDeriv P x).toReal
    rw [L1dominatedIntegral_apply]
    change (∫ x,actualL1Density P π.toMeasure x ∂M)=_
    have hAC : M≪P := Measure.absolutelyContinuous_of_le_smul hM
    rw [integral_congr_ae (hAC.ae_eq (actualL1Density_coe P π.toMeasure))]
    change (∫ x,d x ∂P.withDensity f.val)=_
    have hfin (A : Measure Ω) : ∀ᵐ x ∂A,f.val x<∞ :=
      Filter.Eventually.of_forall (fun x ↦ (f.property.2 x).trans_lt ENNReal.one_lt_top)
    unfold scoreRead
    rw [integral_withDensity_eq_integral_toReal_smul f.property.1 (hfin P),
      ← integral_toReal f.property.1.aemeasurable (hfin π.toMeasure),
      ← Measure.withDensity_rnDeriv_eq π.toMeasure P (hU π hπ),
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _)]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x ↦ mul_comm _ _))
  let L (d : WeakSpace ℝ (Lp ℝ 1 P)) :=
    ℓ ((toWeakSpace ℝ (Lp ℝ 1 P)).symm d)
  have hL : Continuous L := WeakBilin.eval_continuous _ ℓ
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn (hN.image F) hL.continuousOn
  obtain ⟨π,hπ,rfl⟩ := hx
  refine ⟨π,hπ,fun ν hν ↦ ?_⟩
  have hl := hmax (show F ν∈F '' U from ⟨ν,hν,rfl⟩)
  change ℓ (actualL1Density P ν.toMeasure)≤ℓ (actualL1Density P π.toMeasure) at hl
  rw [hEval ν hν,hEval π hπ] at hl
  exact (ENNReal.toReal_le_toReal
     (ne_top_of_le_ne_top ENNReal.one_ne_top (unitScore_le_one ν f))
     (ne_top_of_le_ne_top ENNReal.one_ne_top (unitScore_le_one π f))).1 hl

#print axioms compact_weak_body_unitScore_max

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory MeasurableSpace Set Function
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  [MeasurableSpace.CountablyGenerated Ω]

theorem measurable_countable_score_profile
    (P : Measure Ω) [IsProbabilityMeasure P]
    (g : Z→UnitScore Ω) (mg : Measurable (fun p : Z×Ω ↦ (g p.1).val p.2)) :
    ∃ c : Z→Finset ℕ→ℝ≥0∞, Measurable c ∧
      (∀ z z', g z=g z' → c z=c z') ∧
      (∀ z z', c z=c z' → ∀ π : ProbabilityMeasure Ω, π.toMeasure≪P →
        scoreRead π (g z)=scoreRead π (g z')) := by
  let B (n : ℕ) := enumerateCountable (countable_countableGeneratingSet (α := Ω)) ∅ n
  have mB (n : ℕ) : MeasurableSet (B n) := measurableSet_enumerateCountable_countableGeneratingSet Ω n
  let A (s : Finset ℕ) := ⋂ n∈s,B n
  have mA (s : Finset ℕ) : MeasurableSet (A s) :=
    MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦ mB n
  have hU : A ∅=univ := by simp [A]
  have hGen : ‹MeasurableSpace Ω›=generateFrom (range A) := by
    apply le_antisymm
    · have e : range B=countableGeneratingSet Ω :=
        range_enumerateCountable_of_mem _ empty_mem_countableGeneratingSet
      rw [← generateFrom_countableGeneratingSet (α := Ω),← e]
      apply generateFrom_mono
      rintro _ ⟨n,rfl⟩
      exact ⟨{n},by simp [A]⟩
    · exact generateFrom_le (by rintro _ ⟨s,rfl⟩; exact mA s)
  have hPi : IsPiSystem (range A) := by
    rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ _
    refine ⟨s∪t,?_⟩
    ext x
    simp only [A,Set.mem_iInter,Finset.mem_union,Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi),fun i hi ↦ h i (Or.inr hi)⟩,
      fun h i hi ↦ hi.elim (h.1 i) (h.2 i)⟩
  let c (z : Z) (s : Finset ℕ) := (P.withDensity (g z).val) (A s)
  have hDen (z : Z) : P.withDensity (g z).val≤P :=
    (withDensity_mono (Filter.Eventually.of_forall (g z).property.2)).trans_eq withDensity_one
  refine ⟨c,measurable_pi_iff.2 (fun s ↦ ?_),?_,?_⟩
  · let f (p : Z×Ω) := (Prod.snd ⁻¹' A s).indicator (fun p ↦ (g p.1).val p.2) p
    have mf : Measurable f := mg.indicator (measurable_snd (mA s))
    have hEq : (fun z ↦ c z s)=fun z ↦ ∫⁻ x,f (z,x) ∂P := by
      funext z
      rw [show c z s=(P.withDensity (g z).val) (A s) from rfl,
        withDensity_apply _ (mA s),← lintegral_indicator (mA s)]
      rfl
    rw [hEq]
    exact mf.lintegral_prod_right
  · intro z z' h
    funext s
    change (P.withDensity (g z).val) (A s)=(P.withDensity (g z').val) (A s)
    rw [h]
  · intro z z' h π hπ
    have e : P.withDensity (g z).val=P.withDensity (g z').val := by
      apply Measure.ext_of_generateFrom_of_cover_subset hGen hPi
        (show ({univ} : Set (Set Ω))⊆range A from singleton_subset_iff.2 ⟨∅,hU⟩)
        (Set.countable_singleton _) (by simp)
      · intro U hU
        exact ne_top_of_le_ne_top (measure_ne_top P U) (Measure.le_iff'.1 (hDen z) U)
      · rintro _ ⟨s,rfl⟩
        exact congrFun h s
    have ee := (withDensity_eq_iff_of_sigmaFinite (g z).property.1.aemeasurable
      (g z').property.1.aemeasurable).1 e
    exact lintegral_congr_ae (hπ.ae_eq ee)

#print axioms measurable_countable_score_profile

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory MeasurableSpace Set Function ProbabilityTheory
open InvariantsUniversality.Transport.Quotas InvariantsUniversality.Transport.Transfer
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {Z Ω C : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]

/-- A physical, jointly Borel reward family on a fixed parameter
quotient. The range is the full printed unit interval. -/
structure InvariantRewardBank (E : Setoid Z) where
  reward : Z→UnitScore Ω
  joint : Measurable (fun p : Z×Ω ↦ (reward p.1).val p.2)
  invariant : ∀ z z', E.r z z' → reward z=reward z'

noncomputable def actualCommonCopyRegret {E : Setoid Z}
    (S : Set (ProbabilityMeasure Ω)) (R : InvariantRewardBank (Ω := Ω) E)
    (D : Set Z) (π : ProbabilityMeasure Ω) : ℝ≥0∞ :=
  ⨆ z : D, ((⨆ ξ : S, scoreRead ξ.val (R.reward z.val))-scoreRead π (R.reward z.val))

/-- Sharp lower half of the printed regret: the reward is a jointly
Borel indicator with attained pointwise optimum, and no feasible
law beats the calibrated loss on any allowed full copy. -/
theorem calibrated_joint_indicator_regret
    [StandardBorelSpace Z] [Nonempty Z] (E : Setoid Z)
    (hE : MeasurableSet {p : Z×Z | E.r p.1 p.2})
    (copy : C→Set Z)
    (hMany : ∀ c,Uncountable (Quotient (Setoid.comap (Subtype.val : copy c→Z) E)))
    (S : Set (ProbabilityMeasure Ω))
    (φ : Ω→Unit ⊕ Stream) (mφ : Measurable φ) (Q : Stream→ProbabilityMeasure Ω)
    (hQ : ∀ t,Q t∈S) (b : ℝ≥0∞)
    (hLabel : ∀ t,b≤(Q t).toMeasure (φ ⁻¹' {Sum.inr t}))
    (hCap : ∀ π∈S,π.toMeasure {x | φ x≠Sum.inl ()}≤b) :
    ∃ R : InvariantRewardBank (Ω := Ω) E,
      (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
      (∀ z, IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b) ∧
      (∀ c π, b≤actualCommonCopyRegret S R (copy c) π) := by
  let e := mapNatBool Z
  have me : Measurable e := measurable_mapNatBool Z
  have he : Injective e := injective_mapNatBool Z
  let emb := me.measurableEmbedding he
  let mark : Unit ⊕ Stream→Z := Sum.elim (fun _ ↦ Classical.choice ‹Nonempty Z›) emb.invFun
  have mm : Measurable mark := measurable_const.sumElim emb.measurable_invFun
  let V : Set (Unit ⊕ Stream) := Sum.inr '' range e
  have mV : MeasurableSet V := by
    apply measurableSet_sum_iff.2
    constructor
    · rw [show Sum.inl ⁻¹' V = (∅ : Set Unit) from by ext t; simp [V]]
      exact MeasurableSet.empty
    · rw [show Sum.inr ⁻¹' V = range e from by ext t; simp [V]]
      exact emb.measurableSet_range
  let A (z : Z) := {x | φ x∈V ∧ E.r z (mark (φ x))}
  have mjoint : MeasurableSet {p : Z×Ω | p.2∈A p.1} := by
    change MeasurableSet (((φ ∘ Prod.snd) ⁻¹' V) ∩
      ((fun p : Z×Ω ↦ (p.1,mark (φ p.2))) ⁻¹' {p : Z×Z | E.r p.1 p.2}))
    exact ((mφ.comp measurable_snd) mV).inter
      ((measurable_fst.prodMk (mm.comp (mφ.comp measurable_snd))) hE)
  have mA (z : Z) : MeasurableSet (A z) :=
    measurable_prodMk_left mjoint
  let f (z : Z) : UnitScore Ω := ⟨(A z).indicator (fun _ ↦ 1),
    (measurable_const.indicator (mA z)),fun x ↦ by
      by_cases h : x∈A z <;> simp [h]⟩
  have hA (z z' : Z) (h : E.r z z') : A z=A z' := by
    ext x
    exact and_congr_right (fun _ ↦
      ⟨fun h' ↦ E.trans (E.symm h) h',fun h' ↦ E.trans h h'⟩)
  let R : InvariantRewardBank (Ω := Ω) E := ⟨f,by
    change Measurable (({p : Z×Ω | p.2∈A p.1}).indicator (fun _ ↦ (1:ℝ≥0∞)))
    exact measurable_const.indicator mjoint,
    fun z z' h ↦ Subtype.ext (by change (A z).indicator _=(A z').indicator _; rw [hA z z' h])⟩
  have hScore (π : ProbabilityMeasure Ω) (z : Z) : scoreRead π (R.reward z)=π.toMeasure (A z) := by
    change (∫⁻ x,(A z).indicator (fun _ ↦ (1:ℝ≥0∞)) x ∂π.toMeasure)=_
    rw [lintegral_indicator (mA z),MeasureTheory.lintegral_const,Measure.restrict_apply_univ,one_mul]
  have hV (z : Z) : A z⊆{x | φ x≠Sum.inl ()} := by
    intro x hx heq
    obtain ⟨t,_,ht⟩ := hx.1
    cases ht.trans heq
  have hWitness (z : Z) : φ ⁻¹' {Sum.inr (e z)}⊆A z := by
    intro x hx
    have hx' : φ x=Sum.inr (e z) := hx
    change φ x∈V ∧ E.r z (mark (φ x))
    rw [hx']
    exact ⟨⟨e z,Set.mem_range_self z,rfl⟩,by
      change E.r z (emb.invFun (e z))
      rw [emb.leftInverse_invFun z]⟩
  have hOpt (z : Z) : IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b := by
    refine ⟨⟨Q (e z),hQ _,?_⟩,?_⟩
    · change scoreRead (Q (e z)) (R.reward z)=b
      rw [hScore]
      exact le_antisymm ((measure_mono (hV z)).trans (hCap _ (hQ _)))
        ((hLabel _).trans (measure_mono (hWitness z)))
    · rintro _ ⟨π,hπ,rfl⟩
      change scoreRead π (R.reward z)≤b
      rw [hScore]
      exact (measure_mono (hV z)).trans (hCap _ hπ)
  refine ⟨R,?_,hOpt,?_⟩
  · intro z x
    change (A z).indicator (fun _ ↦ (1:ℝ≥0∞)) x=0 ∨ (A z).indicator (fun _ ↦ 1) x=1
    by_cases h : x∈A z <;> simp [h]
  · intro c π
    let s := Setoid.comap (Subtype.val : copy c→Z) E
    let Qc := Quotient s
    let dec (i : Qc) := A (i.out.val)
    have md (i : Qc) : MeasurableSet (dec i) := mA _
    have hd : Pairwise (Disjoint on dec) := by
      intro i j hij
      apply Set.disjoint_left.2
      intro x hi hj
      have hE' : E.r i.out.val j.out.val := E.trans hi.2 (E.symm hj.2)
      have e' : Quotient.mk s i.out=Quotient.mk s j.out := Quotient.sound hE'
      rw [Quotient.out_eq,Quotient.out_eq] at e'
      exact hij e'
    have hcnt := Measure.countable_meas_pos_of_disjoint_iUnion (μ := π.toMeasure) md hd
    obtain ⟨i,hi⟩ : ∃ i : Qc, π.toMeasure (dec i)=0 := by
      by_contra! h
      have hAll : {i : Qc | 0<π.toMeasure (dec i)}=univ :=
        eq_univ_iff_forall.2 (fun i ↦ pos_iff_ne_zero.2 (h i))
      exact (not_countable_univ_iff.2 (hMany c)) (hAll ▸ hcnt)
    have e0 : scoreRead π (R.reward i.out.val)=0 := (hScore π _).trans hi
    have e1 : (⨆ ν:S, scoreRead ν.val (R.reward i.out.val))=b := by
      apply le_antisymm
      · exact iSup_le (fun ν ↦ (hOpt _).2 ⟨ν.val,ν.property,rfl⟩)
      · obtain ⟨q,hq,rfl⟩ := (hOpt i.out.val).1
        exact le_iSup (fun ν : S ↦ scoreRead ν.val (R.reward i.out.val)) ⟨q,hq⟩
    unfold actualCommonCopyRegret
    exact (by rw [e1,e0,tsub_zero] : b≤(⨆ ν:S, scoreRead ν.val (R.reward i.out.val))-
      scoreRead π (R.reward i.out.val)).trans (le_iSup (fun z : copy c ↦
        (⨆ ν : S, scoreRead ν.val (R.reward z.val))-scoreRead π (R.reward z.val)) i.out)

#print axioms calibrated_joint_indicator_regret

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {Z Ω C : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
  [MeasurableSpace.CountablyGenerated Ω]

/-- Exact ordinal input needed by the physical argument. The
measurable compact-controller proof never assumes that this is true
for arbitrary E or for arbitrary notions of full copy. -/
def FullCopyScoreHomogeneity (E : Setoid Z) (copy : C→Set Z) : Prop :=
  ∀ f : Z→Finset ℕ→ℝ≥0∞, Measurable f →
    (∀ z z', E.r z z' → f z=f z') →
    ∃ c, (copy c).Nonempty ∧ ∀ z∈copy c,∀ z'∈copy c, f z=f z'

theorem compact_physical_upper_common_copy
    (E : Setoid Z) (copy : C→Set Z) (hHom : FullCopyScoreHomogeneity E copy)
    (S : Set (ProbabilityMeasure Ω)) (hS : S.Nonempty)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℝ≥0∞) (U : Set (ProbabilityMeasure Ω))
    (hSub : U⊆S) (hAC : ∀ π∈U,π.toMeasure≪P)
    (hRepair : ∀ π∈S,∃ ν∈U,FragmentRepair b π ν)
    (hK : IsCompact ((fun μ : ProbabilityMeasure Ω ↦ toWeakSpace ℝ (Lp ℝ 1 P)
      (actualL1Density P μ.toMeasure)) '' U))
    (R : InvariantRewardBank (Ω := Ω) E) :
    ∃ c, ∃ π∈S, actualCommonCopyRegret S R (copy c) π≤b := by
  obtain ⟨u,hu⟩ := hS
  obtain ⟨u',hu',_⟩ := hRepair u hu
  obtain ⟨f,mf,finv,hprof⟩ := measurable_countable_score_profile P R.reward R.joint
  obtain ⟨c,⟨z₀,hz₀⟩,hSame⟩ := hHom f mf (fun z z' h ↦ finv z z' (R.invariant z z' h))
  obtain ⟨π,hπ,hMax⟩ := compact_weak_body_unitScore_max P U hAC ⟨u',hu'⟩ hK (R.reward z₀)
  refine ⟨c,π,hSub hπ,?_⟩
  apply iSup_le
  intro z
  apply tsub_le_iff_right.2
  apply iSup_le
  intro ξ
  obtain ⟨ν,hν,hfr⟩ := hRepair ξ.val ξ.property
  calc
    _ ≤ scoreRead ν (R.reward z.val)+b := (hfr.bounds _ _ _ (R.reward z.val)).1
    _ = scoreRead ν (R.reward z₀)+b := by
      rw [hprof z.val z₀ (hSame z.val z.property z₀ hz₀) ν (hAC ν hν)]
    _ ≤ scoreRead π (R.reward z₀)+b := add_le_add (hMax ν hν) le_rfl
    _ = _ := by rw [hprof z.val z₀ (hSame z.val z.property z₀ hz₀) π (hAC π hπ),add_comm]

omit [MeasurableSpace.CountablyGenerated Ω] in
theorem exact_common_copy_regret_value
    (E : Setoid Z) (copy : C→Set Z) (S : Set (ProbabilityMeasure Ω))
    (b : ℝ≥0∞)
    (hUpper : ∀ R : InvariantRewardBank (Ω := Ω) E,
      ∃ c, ∃ π∈S, actualCommonCopyRegret S R (copy c) π≤b)
    (hLower : 0<b → ∃ R : InvariantRewardBank (Ω := Ω) E,
      (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
      (∀ z, IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b) ∧
      (∀ c π, b≤actualCommonCopyRegret S R (copy c) π)) :
    let loss (R : InvariantRewardBank (Ω := Ω) E) :=
      ⨅ c : C, ⨅ π : S, actualCommonCopyRegret S R (copy c) π.val
    (⨆ R, loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b) ∧ loss R=b) := by
  let loss (R : InvariantRewardBank (Ω := Ω) E) :=
      ⨅ c : C, ⨅ π : S, actualCommonCopyRegret S R (copy c) π.val
  have hu (R : InvariantRewardBank (Ω := Ω) E) : loss R≤b := by
    obtain ⟨c,π,hπ,h⟩ := hUpper R
    exact ((iInf_le _ c).trans (iInf_le _ (⟨π,hπ⟩ : S))).trans h
  have hw (hb : 0<b) : ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
      (∀ z,IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b) ∧ loss R=b := by
    obtain ⟨R,hI,hP,hL⟩ := hLower hb
    exact ⟨R,hI,hP,le_antisymm (hu R) (le_iInf fun c ↦ le_iInf fun π ↦ hL c π.val)⟩
  refine ⟨le_antisymm (iSup_le hu) ?_,hw⟩
  by_cases hb : 0<b
  · obtain ⟨R,_,_,hR⟩ := hw hb
    exact hR.symm.trans_le (le_iSup loss R)
  · rw [le_zero_iff.1 (not_lt.1 hb)]
    exact bot_le

#print axioms compact_physical_upper_common_copy
#print axioms exact_common_copy_regret_value

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory MeasurableSpace Set Function ProbabilityTheory
open InvariantsUniversality.Transport.Transfer InvariantsUniversality.Transport.ConditionalRead
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {Z : Type*} [MeasurableSpace Z] [Nonempty Z]

/-- Full-copy carriers, with an actual Borel reduction of the
whole relation into the carrier with its trace sigma-field. -/
abbrev FullPhysicalParameterCopy (E : Setoid Z) :=
  {D : Set Z // ∃ j : Z→D, Measurable j ∧
    ∀ z z', E.r z z' ↔ E.r (j z).val (j z').val}

omit [Nonempty Z] in
theorem fullCopyScoreHomogeneity_of_smooth_fibers
    (E : Setoid Z)
    (hfiber : ∀ f : Z→Finset ℕ→ℝ≥0∞, Measurable f →
      (∀ z z',E.r z z' → f z=f z') →
      ∃ x : Z, ∃ j : Z→{z | f z=f x}, Measurable j ∧
        ∀ z z',E.r z z' ↔ E.r (j z).val (j z').val) :
    FullCopyScoreHomogeneity E (fun D : FullPhysicalParameterCopy E ↦ D.val) := by
  intro f mf hF
  obtain ⟨x,j,mj,hj⟩ := hfiber f mf hF
  refine ⟨⟨{z|f z=f x},j,mj,hj⟩,⟨x,rfl⟩,?_⟩
  intro z hz w hw
  exact hz.trans hw.symm

omit [Nonempty Z] in
theorem fullCopy_has_uncountably_many_classes
    (E : Setoid Z) (f : Stream→Z)
    (hf : ∀ x y, E.r (f x) (f y) → x=y)
    (c : FullPhysicalParameterCopy E) :
    Uncountable (Quotient (Setoid.comap (Subtype.val : c.val→Z) E)) := by
  let j := Classical.choose c.property
  have hj := (Classical.choose_spec c.property).2
  let _ : Uncountable Stream := not_countable_iff.1 (fun hn ↦ by
    have hU : (univ : Set Stream).Countable := countable_univ_iff.2 hn
    have e : fair ℕ (univ : Set Stream)=0 := hU.measure_zero _
    rw [measure_univ] at e
    exact one_ne_zero e)
  let g (x : Stream) := Quotient.mk (Setoid.comap (Subtype.val : c.val→Z) E) (j (f x))
  have hg : Injective g := by
    intro x y h
    have hEq : (Setoid.comap (Subtype.val : c.val→Z) E).r (j (f x)) (j (f y)) :=
      Quotient.exact h
    exact hf x y ((hj _ _).2 hEq)
  apply not_countable_iff.1
  intro hcount
  let _ := hcount
  exact (not_countable_iff.2 (inferInstance : Uncountable Stream)) hg.countable

#print axioms fullCopyScoreHomogeneity_of_smooth_fibers
#print axioms fullCopy_has_uncountably_many_classes

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical Topology
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Countable I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
  {r : I} {H : HeadExhaustion I} (E : EnumeratedJunction G C r H)
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable {Z Copy : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

set_option backward.isDefEq.respectTransparency false in
/-- Full countable physical regret consumer. The precise ordinal
full-copy inputs are isolated; the tree side assumes no chart,
optimizer, compactness, positive tolerance, or decoder. -/
theorem EnumeratedJunction.countable_exact_regret_of_ordinal
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (hr : ∀ n,r∈H.head n) (hc : ∀ n,(G.induce (H.head n : Set I)).Connected)
    (default : ∀ d,X d)
    (hCut : ∀ ε : ℝ≥0∞, 0<ε → ∃ (n : ℕ) (M : ℝ≥0∞), 1≤M ∧ M≠∞ ∧
      replayExcess (actualJunctionFamily C μ)
        (fun π ↦ E.onOriginalCliques.physicalReplay
          (fun j ↦ (μ (E.e j)).toMeasure) (E.headIndex n) π.toMeasure) M≤ε)
    (F : Setoid Z) (hF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    (copy : Copy→Set Z) (hHom : FullCopyScoreHomogeneity F copy)
    (hMany : ∀ c,Uncountable (Quotient (Setoid.comap (Subtype.val : copy c→Z) F))) :
    let S := actualJunctionFamily C μ
    let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
    let b := ⨆ π : S,π.val.toMeasure B
    let loss (R : InvariantRewardBank (Ω := ∀ d,X d) F) :=
      ⨅ c : Copy, ⨅ π : S, actualCommonCopyRegret S R (copy c) π.val
    (⨆ R,loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b) ∧ loss R=b) := by
  let T := E.onOriginalCliques
  let m (j : ℕ) : Measure (T.Clique (X := X) j) := (μ (E.e j)).toMeasure
  let _ : ∀ j, IsProbabilityMeasure (m j) := fun j ↦ show IsProbabilityMeasure (μ (E.e j)).toMeasure from inferInstance
  let P₀ := T.canonical m
  let _ : IsProbabilityMeasure P₀ := T.canonical_isProbability m
  let S := actualJunctionFamily C μ
  let B := ⋃ n,headBad C (fun j ↦ (μ j).toMeasure) G (H.head n)
  let b := ⨆ π : S,π.val.toMeasure B
  have hCut' (ε : ℝ≥0∞) (he : 0<ε) : ∃ (n : ℕ) (M : ℝ≥0∞), M≠∞ ∧
      replayExcess S (fun π ↦ T.physicalReplay m (E.headIndex n) π.toMeasure) M≤ε := by
    obtain ⟨n,M,_,hM,hh⟩ := hCut ε he
    exact ⟨n,M,hM,hh⟩
  obtain ⟨π,hπ,hπB⟩ := (E.headExcess_attainment μ hG hRI cov hCons hc).2 hCut'
  change π.toMeasure B=b at hπB
  obtain ⟨U,hU,hAC,hRepair,hK,_,_⟩ :=
    E.compact_physical_repair μ hG hRI hCons hr hc default hCut'
  apply exact_common_copy_regret_value F copy S b
  · exact fun R ↦ compact_physical_upper_common_copy F copy hHom S ⟨π,hπ⟩ P₀ b U hU hAC hRepair hK R
  · intro hb
    have hmax (ν : ProbabilityMeasure (∀ d,X d)) (hν : ν∈S) :
      ν.toMeasure B≤π.toMeasure B :=
      (le_iSup (fun ν : S ↦ ν.val.toMeasure B) ⟨ν,hν⟩).trans_eq hπB.symm
    have hbπ : 0<π.toMeasure B := hπB.symm ▸ hb
    obtain ⟨φ,η,Q,mQ,mφ,mη,cQ,hCap,hCal,hEmb,hFea,hAff,hTV⟩ :=
      countable_calibrated_physical_simplex μ H.head hG hRI cov H.mono hc π hπ hbπ hmax
    rw [← hπB]
    exact calibrated_joint_indicator_regret F hF copy hMany S φ mφ Q
      (fun t ↦ (hCal t).1) (π.toMeasure B) (fun t ↦ (hCal t).2.2.1.ge) hCap

#print axioms EnumeratedJunction.countable_exact_regret_of_ordinal

end InvariantsUniversality.Transport.CountableJunction

end
section


open Set MeasureTheory Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.EntropyEnvelope
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Fintype I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]

theorem finite_junction_compact_repair
    (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
    (hG : G.IsTree) (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hSep : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ d,X d) (r₀ : I) :
    let P₀ := actualCanonicalJunctionProbability G C μ default r₀
    let T := actualJunctionFamily C μ
    let B := junctionBadEvent G C (fun j ↦ (μ j).toMeasure)
    let b := ⨆ π : T,π.val.toMeasure B
    ∃ U : Set (ProbabilityMeasure (∀ d,X d)), U⊆T ∧
      (∀ π∈U,π.toMeasure≪P₀.toMeasure) ∧
      (∀ π∈T,∃ ν∈U,Quotas.FragmentRepair b π ν) ∧
      let K := (fun π : ProbabilityMeasure (∀ d,X d) ↦
        toWeakSpace ℝ (Lp ℝ 1 P₀.toMeasure) (Quotas.actualL1Density P₀.toMeasure π.toMeasure)) '' U
      IsCompact K ∧ TopologicalSpace.MetrizableSpace K ∧ Convex ℝ K := by
  let _ := Fintype.ofFinite (JunctionArc G)
  let _ : Fintype (JunctionWitness G) := by
    unfold JunctionWitness
    exact Fintype.ofFinite _
  let m (i : I) : Measure (CoordinateRecord (C i) X) := (μ i).toMeasure
  let P₀ := actualCanonicalJunctionProbability G C μ default r₀
  let T := actualJunctionFamily C μ
  let B := junctionBadEvent G C m
  let b := ⨆ π : T, π.val.toMeasure B
  have mB : MeasurableSet B := measurableSet_junctionBadEvent G C m
  obtain ⟨_,⟨π₀,hπ₀,_⟩,_,hTiers,_,_,_,_,_,_⟩ :=
    actual_finite_junction_defect hG C hRI cov μ hSep default r₀
  have ht : T=Quotas.FixedBudgets (staticCliqueRead C) m := actualJunctionFamily_fixedBudget_eq C μ
  have near (ε : ℝ≥0∞) (hε : 0<ε) : ∃ η : ℝ≥0∞, 0<η ∧ η≤1 ∧ actualJunctionThin G C m η≤ε :=
    actual_finite_junction_arbitrarily_fine_thin (G := G) C μ π₀ hπ₀ ε hε
  let BB := Bᶜ
  let S : Set (ProbabilityMeasure (∀ v,X v)) := {ν∈T |
    ∃ π∈T, ∃ r : ℝ, ∃ Q : ProbabilityMeasure (∀ v,X v), 0≤r ∧ r≤1 ∧
      ν.toMeasure=π.toMeasure.restrict BB+ENNReal.ofReal r • Q.toMeasure ∧
      (0<r → probabilityRelativeEntropy Q.toMeasure P₀.toMeasure≤
        ENNReal.ofReal ((Fintype.card I : ℝ)*Real.log (1/r)))}
  have hS : S⊆T := fun _ h => h.1
  have hRepair : ∀ π∈T, ∃ ν∈S, Quotas.FragmentRepair b π ν := by
    intro π hπ
    obtain ⟨Q,ν,hν,_,hRep,hFrag,hKL⟩ :=
      actual_canonical_complement_fill hG C hRI cov μ hSep default r₀ π hπ BB mB.compl
    let r := π.toMeasure BBᶜ
    have hr : r≤1 := (measure_mono (subset_univ _)).trans_eq measure_univ
    have hr' : r≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hr
    have hBr : r≤b := by
      change π.toMeasure Bᶜᶜ≤b
      rw [compl_compl]
      exact le_iSup (fun π : T => π.val.toMeasure B) ⟨π,hπ⟩
    refine ⟨ν,⟨hν,π,hπ,r.toReal,Q,ENNReal.toReal_nonneg,?_,?_,?_⟩,
      JunctionFragmentRepair_mono hBr hFrag⟩
    · simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hr
    · rw [ENNReal.ofReal_toReal hr']; exact hRep
    · intro h
      exact hKL (by change r≠0; intro hz; exact h.ne' (by rw [hz,ENNReal.toReal_zero]))
  have hCap : Quotas.SmallCap P₀.toMeasure (Quotas.eventRead ∘ ProbabilityMeasure.toMeasure '' S) := by
    refine Quotas.retained_and_entropic_residual_smallCap P₀.toMeasure BB (Fintype.card I : ℝ)
      (by positivity) T S ?_ (fun ν hν => hν.2)
    intro ε hε
    obtain ⟨η,hη,hη₁,hthin⟩ := near ε hε
    have mH := quantitativeRootGood_measurable (junctionOutward G) (junctionPhysicalArcMass C m)
      (junctionArcMass_measurable C m) η
    refine ⟨⟨actualJunctionThreshold G C m η,mH⟩,finiteTreePriceConstant I η,
      finiteTreePriceConstant_ne_top I hη,fun π hπ => ?_⟩
    obtain ⟨hA,hB⟩ := hTiers π hπ η hη hη₁
    exact ⟨hA,hB.trans hthin⟩
  have h := Quotas.fixedBudget_weakCompact_convex_envelope P₀.toMeasure
    (staticCliqueRead C) (measurable_staticCliqueRead C) m S (ht ▸ hS) hCap
  let U := Quotas.FixedBudgets (staticCliqueRead C) m ∩ {ν : ProbabilityMeasure (∀ d,X d) |
    ∀ A : Quotas.Event (∀ d,X d), ν.toMeasure A.val≤⨆ q∈S,q.toMeasure A.val}
  obtain ⟨hin,hAC,hK,hMet,hCv⟩ := h
  refine ⟨U,fun ν hν ↦ ?_,hAC,?_,hK,hMet,hCv⟩
  · change ν∈T
    rw [ht]
    exact hν.1
  · intro π hπ
    obtain ⟨ν,hν,hf⟩ := hRepair π hπ
    exact ⟨ν,hin hν,hf⟩

#print axioms finite_junction_compact_repair

end InvariantsUniversality.Transport.CountableJunction

end
section


open MeasureTheory Set Function ProbabilityTheory
open InvariantsUniversality.Transport.JunctionGeometry InvariantsUniversality.Transport.Transfer
open InvariantsUniversality.Transport.Quotas
open scoped ENNReal ProbabilityTheory Classical
namespace InvariantsUniversality.Transport.CountableJunction

variable {I V : Type*} [Fintype I] [Countable V] {G : SimpleGraph I} {C : I → Set V}
  {X : V → Type*} [∀ v, MeasurableSpace (X v)]
  [∀ v, StandardBorelSpace (X v)] [∀ v, Nonempty (X v)]
  [TopologicalSpace (∀ d,X d)] [PolishSpace (∀ d,X d)] [BorelSpace (∀ d,X d)]
variable (μ : ∀ i, ProbabilityMeasure (CoordinateRecord (C i) X))
variable {Z Copy : Type*} [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]

/-- The finite alternative in the same Chapter 18 statement. Finite
physical quotas are the imported exact finite theorem, and a single
whole head gives the same calibrated phase simplex. -/
theorem finite_exact_regret_of_ordinal
    (hG : G.IsTree)
    (hRI : ∀ d : V, (G.induce {i | d∈C i}).Preconnected)
    (cov : ∀ d,∃ i,d∈C i)
    (hCons : ∀ i j, G.Adj i j →
      (μ i).toMeasure.map (restrictRecord (X := X) (inter_subset_left : C i∩C j⊆C i)) =
      (μ j).toMeasure.map (restrictRecord (X := X) (inter_subset_right : C i∩C j⊆C j)))
    (default : ∀ d,X d) (r : I)
    (F : Setoid Z) (hF : MeasurableSet {p : Z×Z | F.r p.1 p.2})
    (copy : Copy→Set Z) (hHom : FullCopyScoreHomogeneity F copy)
    (hMany : ∀ c,Uncountable (Quotient (Setoid.comap (Subtype.val : copy c→Z) F))) :
    let S := actualJunctionFamily C μ
    let B := junctionBadEvent G C (fun j ↦ (μ j).toMeasure)
    let b := ⨆ π : S,π.val.toMeasure B
    let loss (R : InvariantRewardBank (Ω := ∀ d,X d) F) :=
      ⨅ c : Copy, ⨅ π : S, actualCommonCopyRegret S R (copy c) π.val
    (⨆ R,loss R)=b ∧
      (0<b → ∃ R, (∀ z x,(R.reward z).val x=0 ∨ (R.reward z).val x=1) ∧
        (∀ z,IsGreatest ((fun π ↦ scoreRead π (R.reward z)) '' S) b) ∧ loss R=b) := by
  let _ : Fintype (JunctionWitness G) := by
    unfold JunctionWitness
    exact Fintype.ofFinite _
  let m (j : I) := (μ j).toMeasure
  let S := actualJunctionFamily C μ
  let B := junctionBadEvent G C m
  let b := ⨆ π : S,π.val.toMeasure B
  let P₀ := actualCanonicalJunctionProbability G C μ default r
  have hDef := actual_finite_junction_defect hG C hRI cov μ hCons default r
  have hP : P₀∈S := hDef.1
  obtain ⟨π,hπ,hπB⟩ := hDef.2.1
  change π.toMeasure B=b at hπB
  obtain ⟨U,hU,hAC,hRep,hK,_,_⟩ :=
    finite_junction_compact_repair μ hG hRI cov hCons default r
  apply exact_common_copy_regret_value F copy S b
  · exact fun reward ↦ compact_physical_upper_common_copy F copy hHom S ⟨P₀,hP⟩
      P₀.toMeasure b U hU hAC hRep hK reward
  · intro hb
    let H : ℕ → Finset I := fun _ ↦ Finset.univ
    let V := (Finset.univ : Finset I)
    let iEq : ↥(V : Set I) ≃ I := ⟨Subtype.val,fun i ↦ ⟨i,by simp [V]⟩,
      fun x ↦ Subtype.ext rfl,fun _ ↦ rfl⟩
    let iIso : G.induce (V : Set I) ≃g G := ⟨iEq,Iff.rfl⟩
    have hc (n : ℕ) : (G.induce (H n : Set I)).Connected := iIso.connected_iff.2 hG.connected
    have he : headBad C m G V=B := by
      ext x
      rw [head_bad_iff_no_allowed C m hG V (hc 0),
        actual_bad_event_iff_no_allowed_root hG C m]
      apply not_congr
      constructor
      · rintro ⟨s,hs⟩
        exact ⟨s.val,fun u v hA hD ↦ hs ⟨u,by simp [V]⟩ ⟨v,by simp [V]⟩ hA hD⟩
      · rintro ⟨s,hs⟩
        exact ⟨⟨s,by simp [V]⟩,fun u v hA hD ↦ hs u.val v.val hA hD⟩
    have hB : (⋃ n,headBad C m G (H n))=B := by
      simp [H,show headBad C m G Finset.univ=B from he,Set.iUnion_const]
    have hmax (ν : ProbabilityMeasure (∀ d,X d)) (hν : ν∈S) :
      ν.toMeasure (⋃ n,headBad C m G (H n))≤π.toMeasure (⋃ n,headBad C m G (H n)) := by
      rw [hB,hπB]
      exact le_iSup (fun ν : S ↦ ν.val.toMeasure B) ⟨ν,hν⟩
    have hbπ : 0<π.toMeasure (⋃ n,headBad C m G (H n)) := by rwa [hB,hπB]
    obtain ⟨φ,η,Q,mQ,mφ,mη,cQ,hCap,hCal,hEmb,hFea,hAff,hTV⟩ :=
      countable_calibrated_physical_simplex μ H hG hRI cov (fun _ _ _ ↦ le_rfl) hc π hπ hbπ hmax
    change ∀ ν∈S, ν.toMeasure {x | φ x≠Sum.inl ()}≤
      π.toMeasure (⋃ n,headBad C m G (H n)) at hCap
    change ∀ t, Q t∈S ∧ (Q t).toMeasure=π.toMeasure.restrict (⋃ n,headBad C m G (H n))ᶜ+η t ∧
      (Q t).toMeasure (φ ⁻¹' {Sum.inr t})=π.toMeasure (⋃ n,headBad C m G (H n)) ∧
      (Q t).toMeasure (φ ⁻¹' {Sum.inl ()})=1-π.toMeasure (⋃ n,headBad C m G (H n)) at hCal
    rw [hB,hπB] at hCap hCal
    exact calibrated_joint_indicator_regret F hF copy hMany S φ mφ Q
      (fun t ↦ (hCal t).1) b (fun t ↦ (hCal t).2.2.1.ge) hCap

end InvariantsUniversality.Transport.CountableJunction

end