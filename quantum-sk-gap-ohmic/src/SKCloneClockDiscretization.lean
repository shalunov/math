module
public import SKCloneOriginalConditionalEvent
public import SKR102MeshCells
public import SKOriginalPinTail

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BoundedContinuousFunction BigOperators
namespace SK

abbrev CloneGrid (k : ℕ) := Fin (k+1) × Fin (k+1)

def cloneLower (k : ℕ) (i : Fin (k+1)) : ℝ := (i:ℝ)/((k:ℝ)+1)

theorem clone_grid_cell_interval (k : ℕ) (i : Fin (k+1)) :
    r102GridCell k i = Ioc (cloneLower k i) (r102GridPin k i) := by
  ext t
  have hk : 0<(k:ℝ)+1 := by positivity
  change (⌈t*((k:ℝ)+1)⌉ : ℝ)/((k:ℝ)+1) = ((i:ℝ)+1)/((k:ℝ)+1) ↔ _
  rw [div_left_inj' hk.ne']
  have e : ((⌈t*((k:ℝ)+1)⌉ : ℤ) : ℝ)=((i:ℝ)+1) ↔
      ⌈t*((k:ℝ)+1)⌉=(i.val:ℤ)+1 := by exact_mod_cast Iff.rfl
  rw [e,Int.ceil_eq_iff]
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one,add_sub_cancel_right,
    Set.mem_Ioc,cloneLower,r102GridPin,div_lt_iff₀ hk,le_div_iff₀ hk]

theorem clone_grid_cell_subset (k : ℕ) (i : Fin (k+1)) :
    r102GridCell k i ⊆ Ioc (0:ℝ) 1 := by
  rw [clone_grid_cell_interval]
  apply Set.Ioc_subset_Ioc
  · unfold cloneLower
    positivity
  · unfold r102GridPin
    apply (div_le_one (by positivity)).2
    have h : (i:ℝ)≤k := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    linarith

theorem clone_grid_cell_mass (k : ℕ) (i : Fin (k+1)) :
    clock.real (r102GridCell k i) = ((k:ℝ)+1)⁻¹ := by
  have ha := r102_grid_cell_meas k i
  have hs := Set.inter_eq_left.mpr (clone_grid_cell_subset k i)
  unfold Measure.real clock
  rw [Measure.restrict_apply ha,hs,clone_grid_cell_interval,Real.volume_Ioc]
  rw [ENNReal.toReal_ofReal]
  · simp [cloneLower,r102GridPin,add_div]
  · simp [cloneLower,r102GridPin,add_div]
    positivity

theorem clone_grid_cell_pair_mass (k : ℕ) (i : CloneGrid k) :
    clock2.real (r102GridCellPair k i) = (((k:ℝ)+1)⁻¹)^2 := by
  rw [r102GridCellPair,measureReal_prod_prod,clone_grid_cell_mass,clone_grid_cell_mass,sq]

def clonePhysicalCell (β : ℝ) (k : ℕ) (i : Fin (k+1)) : Set ℝ :=
  Ioc (β*cloneLower k i) (β*r102GridPin k i)

theorem clone_physical_cells_disjoint {β : ℝ} (hb : 0<β) (k : ℕ) :
    Pairwise (fun i j=>Disjoint (clonePhysicalCell β k i) (clonePhysicalCell β k j)) := by
  intro i j ne
  rw [Set.disjoint_left]
  intro t hi hj
  have ha (a : Fin (k+1)) (ht : t∈clonePhysicalCell β k a) : t/β∈r102GridCell k a := by
    rw [clone_grid_cell_interval]
    exact ⟨(lt_div_iff₀ hb).mpr (by simpa [mul_comm] using ht.1),
      (div_le_iff₀ hb).mpr (by simpa [mul_comm] using ht.2)⟩
  exact Set.disjoint_left.mp (r102_grid_cell_disjoint k ne) (ha i hi) (ha j hj)

theorem clone_flips_sum_le {n : ℕ} {ι : Type*} [Fintype ι] (C : ι→Set ℝ)
    (hC : Pairwise (fun i j=>Disjoint (C i) (C j))) (j : ℕ) (p : Tape n j) :
    ∑ a,flips (C a) j p ≤ j := by
  induction j with
  | zero => simp [flips]
  | succ j ih =>
    change Fin n × ℝ × Tape n j at p
    simp only [flips,Finset.sum_add_distrib]
    have h : (∑ i : ι,if p.2.1∈C i then 1 else 0)≤(1:ℕ) := by
      by_cases hh : ∃ i,p.2.1∈C i
      · obtain ⟨i,hi⟩ := hh
        have a (a : ι) : (if p.2.1∈C a then 1 else 0) = (if a=i then 1 else 0) := by
          by_cases e : a=i
          · subst a
            simp [hi]
          · have no : p.2.1∉C a := fun u=>Set.disjoint_left.mp (hC e) u hi
            simp [no,e]
        simp_rw [a]
        simp
      · have a (a : ι) : (if p.2.1∈C a then 1 else 0) = (0:ℕ) :=
          if_neg (fun u=>hh ⟨a,u⟩)
        simp [a]
    exact (Nat.add_le_add h (ih p.2.2)).trans_eq (Nat.add_comm 1 j)

theorem clone_grid_jumps_le {β : ℝ} (hb : 0<β) (k : ℕ) {n : ℕ} (p : History n) :
    (∑ i, (Jumps (clonePhysicalCell β k i) p : ℝ)) ≤ p.count := by
  exact_mod_cast (clone_flips_sum_le _ (clone_physical_cells_disjoint hb k) p.count p.tape)

theorem cloneMeshIndicator (k : ℕ) (i : CloneGrid k) :
    MemLp ((r102GridCellPair k i).indicator (fun _=> (1:ℝ))) 2 clock2 :=
  (memLp_const 1).indicator (r102_grid_cell_pair_meas k i).nullMeasurableSet

def cloneMeshKernel (k : ℕ) (w : CloneGrid k→ℝ) : Kern :=
  ∑ i,w i • (cloneMeshIndicator k i).toLp _

theorem clone_mesh_continuous (k : ℕ) : Continuous (cloneMeshKernel k) := by
  unfold cloneMeshKernel
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)

theorem clone_mesh_apply (k : ℕ) (w : CloneGrid k→ℝ) :
    ∀ᵐ u ∂clock2, ∀ i, u∈r102GridCellPair k i→cloneMeshKernel k w u=w i := by
  have h (i : CloneGrid k) : ∀ᵐ u ∂clock2,
      (w i • (cloneMeshIndicator k i).toLp _) u =
        w i * (r102GridCellPair k i).indicator (fun _=> (1:ℝ)) u := by
    filter_upwards [Lp.coeFn_smul (w i) ((cloneMeshIndicator k i).toLp _),
      (cloneMeshIndicator k i).coeFn_toLp] with u hu hv
    rw [hu,Pi.smul_apply,smul_eq_mul,hv]
  have hfn : ∀ᵐ u ∂clock2, cloneMeshKernel k w u =
      ∑ i,w i * (r102GridCellPair k i).indicator (fun _=> (1:ℝ)) u := by
    have hh (s : Finset (CloneGrid k)) : ∀ᵐ u ∂clock2,
        (∑ i∈s,w i • (cloneMeshIndicator k i).toLp _) u =
          ∑ i∈s,w i * (r102GridCellPair k i).indicator (fun _=> (1:ℝ)) u := by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact (Lp.coeFn_zero (α:=ℝ×ℝ) (E:=ℝ) (μ:=clock2) (p:=2))
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        filter_upwards [Lp.coeFn_add (w i • (cloneMeshIndicator k i).toLp _)
          (∑ j∈s,w j • (cloneMeshIndicator k j).toLp _),h i,ih] with u he hx hy
        rw [he,Pi.add_apply,hx,hy]
    exact hh Finset.univ
  filter_upwards [hfn] with u hu i hui
  rw [hu,Finset.sum_eq_single i]
  · rw [Set.indicator_of_mem hui]
    simp
  · intro j _ hji
    rw [Set.indicator_of_notMem (fun h=>Set.disjoint_left.mp
      (r102_grid_cell_pair_disjoint k hji) h hui),mul_zero]
  · simp

def cloneMeshFor {n : ℕ} (β : ℝ) (k : ℕ) (p r : History n) : Kern :=
  cloneMeshKernel k (fun ij=>crossQ β p r (r102GridPin k ij.1,r102GridPin k ij.2))

theorem clone_mesh_for_mem {n : ℕ} (β : ℝ) (k : ℕ) (p r : History n) :
    cloneMeshFor β k p r ∈ cloneMeshKernel k '' (Set.univ.pi (fun _ => Icc (-1:ℝ) 1)) := by
  refine ⟨_,?_,rfl⟩
  intro i _
  exact abs_le.mp (cross_cap β p r _)

theorem clone_mesh_compact (k : ℕ) :
    IsCompact (cloneMeshKernel k '' (Set.univ.pi (fun _ => Icc (-1:ℝ) 1))) :=
  (isCompact_univ_pi fun _=>isCompact_Icc).image (clone_mesh_continuous k)

end SK
end
end
#print axioms SK.clone_grid_jumps_le
#print axioms SK.clone_grid_cell_pair_mass
#print axioms SK.clone_mesh_apply
#print axioms SK.clone_mesh_compact
