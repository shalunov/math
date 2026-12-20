module
public import SKCloneSiteRename

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Micro WardSpectral Finset ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
namespace SK

variable {n : ℕ}

theorem clone_site_count_preserving (e : Equiv.Perm (Fin n)) :
    MeasurePreserving e Measure.count Measure.count := by
  have he : Measurable e := measurable_of_finite _
  have hei : Measurable e.symm := measurable_of_finite _
  refine ⟨he,le_antisymm (e.injective.map_count_le he) ?_⟩
  calc
    Measure.count = ((Measure.count : Measure (Fin n)).map e.symm).map e := by
      rw [Measure.map_map he hei]
      have h : (e : Fin n→Fin n)∘e.symm=id := funext (fun i=>e.apply_symm_apply i)
      rw [h,Measure.map_id]
    _ ≤ Measure.map e Measure.count := Measure.map_mono (e.symm.injective.map_count_le hei) he

set_option backward.isDefEq.respectTransparency false in
theorem clone_site_baseTape_finite (β : ℝ) (k : ℕ) : IsFiniteMeasure (baseTape n β k) := by
  induction k with
  | zero =>
    change IsFiniteMeasure (Measure.dirac () : Measure Unit)
    infer_instance
  | succ k ih =>
    let h : Measure ℝ := volume.restrict (Ioo 0 β)
    have : IsFiniteMeasure h := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    change IsFiniteMeasure ((Measure.count : Measure (Fin n)).prod (h.prod (baseTape n β k)))
    infer_instance

set_option backward.isDefEq.respectTransparency false in
theorem clone_site_tape_preserving (e : Equiv.Perm (Fin n)) (β : ℝ) (k : ℕ) :
    MeasurePreserving (cloneSiteTape e k) (baseTape n β k) (baseTape n β k) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    let h : Measure ℝ := volume.restrict (Ioo 0 β)
    have : IsFiniteMeasure h := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have := clone_site_baseTape_finite (n:=n) β k
    exact (clone_site_count_preserving e).prod ((MeasurePreserving.id h).prod ih)

theorem clone_site_history_meas (e : Equiv.Perm (Fin n)) : Measurable (cloneSiteHistory e) := by
  apply histories
  intro x k
  exact (measurable_record (cloneSiteCube e x) k).comp (clone_site_tape_preserving e 0 k).measurable

set_option backward.isDefEq.respectTransparency false in
theorem clone_site_tape_inverse (e : Equiv.Perm (Fin n)) {k : ℕ} (w : Tape n k) :
    cloneSiteTape e.symm k (cloneSiteTape e k w)=w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [cloneSiteTape,cloneSiteTape,e.symm_apply_apply,ih]
    rfl

theorem clone_site_history_inverse (e : Equiv.Perm (Fin n)) (p : History n) :
    cloneSiteHistory e.symm (cloneSiteHistory e p)=p := by
  rcases p with ⟨x,k,w⟩
  change record (cloneSiteCube e.symm (cloneSiteCube e x)) k
    (cloneSiteTape e.symm k (cloneSiteTape e k w))=record x k w
  have hx : cloneSiteCube e.symm (cloneSiteCube e x)=x := (cloneSiteCubeEquiv e).left_inv x
  rw [clone_site_tape_inverse,hx]

def cloneSiteHistoryEquiv (e : Equiv.Perm (Fin n)) : History n ≃ᵐ History n where
  toFun := cloneSiteHistory e
  invFun := cloneSiteHistory e.symm
  left_inv := clone_site_history_inverse e
  right_inv p := by simpa only [Equiv.symm_symm] using clone_site_history_inverse e.symm p
  measurable_toFun := clone_site_history_meas e
  measurable_invFun := clone_site_history_meas e.symm

set_option backward.isDefEq.respectTransparency false in
theorem clone_site_tape_valid (e : Equiv.Perm (Fin n)) (β s : ℝ) {k : ℕ} (w : Tape n k) :
    valid β s k (cloneSiteTape e k w) ↔ valid β s k w := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [cloneSiteTape,valid.eq_2,valid.eq_2,ih]

/-- The path density on the relabelled genuine free tapes is
    literally the same scalar weight, including closure and invalid
    jump calendars. -/
theorem clone_site_free_weight (e : Equiv.Perm (Fin n)) (Γ β : ℝ) {k : ℕ} (x : Cube n) (w : Tape n k) :
    closedWeight (0:Cube n→ℝ) Γ β (cloneSiteCube e x) k (cloneSiteTape e k w) =
      closedWeight (0:Cube n→ℝ) Γ β x k w := by
  unfold closedWeight
  rw [clone_site_finish]
  have h : cloneSiteCube e (finish x k w)=cloneSiteCube e x ↔ finish x k w=x :=
    (cloneSiteCubeEquiv e).injective.eq_iff
  by_cases hs : finish x k w=x
  · rw [if_pos (h.2 hs),if_pos hs]
    by_cases hv : valid β 0 k w
    · rw [density_formula _ ((clone_site_tape_valid e β 0 w).2 hv),density_formula _ hv]
      simp
    · rw [density_support _ (fun hh=>hv ((clone_site_tape_valid e β 0 w).1 hh)),
        density_support _ hv]
  · rw [if_neg (fun hh=>hs (h.1 hh)),if_neg hs]

/-- A measurable relabeling transports the entire actual density,
    proved on measurable sets with their genuine restriction. -/
theorem clone_map_density_transport {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {μ : Measure P} {ν : Measure Q} {T : P→Q}
    {V : P→ℝ≥0∞} {W : Q→ℝ≥0∞} (hT : MeasurePreserving T μ ν) (hW : Measurable W)
    (h : ∀ p,W (T p)=V p) :
    (μ.withDensity V).map T=ν.withDensity W := by
  ext S hS
  rw [Measure.map_apply hT.measurable hS,withDensity_apply _ (hS.preimage hT.measurable),
    withDensity_apply _ hS,← hT.map_eq,Measure.restrict_map hT.measurable hS,
    lintegral_map hW hT.measurable]
  simp_rw [h]

theorem clone_site_free_batch (e : Equiv.Perm (Fin n)) (Γ β : ℝ) (x : Cube n) (k : ℕ) :
    (batch (0:Cube n→ℝ) Γ β x k).map (cloneSiteHistory e) =
      batch (0:Cube n→ℝ) Γ β (cloneSiteCube e x) k := by
  unfold batch
  rw [Measure.map_map (clone_site_history_meas e) (measurable_record x k),
    show (cloneSiteHistory e)∘record x k=record (cloneSiteCube e x) k∘cloneSiteTape e k from rfl,
    ← Measure.map_map (measurable_record (cloneSiteCube e x) k) (clone_site_tape_preserving e β k).measurable,
    clone_map_density_transport (clone_site_tape_preserving e β k) (closed_meas 0 Γ β (cloneSiteCube e x) k)
      (clone_site_free_weight e Γ β x)]

theorem clone_site_free_fromStart (e : Equiv.Perm (Fin n)) (Γ β : ℝ) (x : Cube n) :
    (fromStart (0:Cube n→ℝ) Γ β x).map (cloneSiteHistory e) =
      fromStart (0:Cube n→ℝ) Γ β (cloneSiteCube e x) := by
  unfold fromStart
  rw [Measure.map_sum (clone_site_history_meas e).aemeasurable]
  simp_rw [clone_site_free_batch]

theorem clone_site_free_loopMass (e : Equiv.Perm (Fin n)) (Γ β : ℝ) :
    (loopMass (0:Cube n→ℝ) Γ β).map (cloneSiteHistory e)=loopMass (0:Cube n→ℝ) Γ β := by
  unfold loopMass
  rw [Measure.map_sum (clone_site_history_meas e).aemeasurable]
  simp_rw [clone_site_free_fromStart]
  ext S hS
  rw [Measure.sum_apply _ hS,Measure.sum_apply _ hS]
  exact (cloneSiteCubeEquiv e).tsum_eq (fun y=>fromStart (0:Cube n→ℝ) Γ β y S)

theorem clone_site_free_preserving (e : Equiv.Perm (Fin n)) (Γ β : ℝ) :
    MeasurePreserving (cloneSiteHistoryEquiv e) (freeLoops n Γ β) (freeLoops n Γ β) := by
  refine ⟨clone_site_history_meas e,?_⟩
  change (freeLoops n Γ β).map (cloneSiteHistory e)=freeLoops n Γ β
  rw [freeLoops,gibbsLoops,Measure.map_smul _ (clone_site_history_meas e).aemeasurable,clone_site_free_loopMass]

end SK
end
end
#print axioms SK.clone_site_tape_preserving
#print axioms SK.clone_site_free_weight
#print axioms SK.clone_site_free_preserving
