module
public import NamedUniform14
public import ManyJet14
public import VectorException14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open VectorPivot14 Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Exact14 Geo.HorizontalChain14 Geo.ManyJet14
variable {b : Bool} {I α : Type} {p n : ℕ} {U : Set (α → ℂ)}
/-- The definable recursive regularity test costs no order on an open set. -/
theorem region_complete {D : Set (Space p)} (hD : IsOpen D) (N : ℕ) {f : (I → ℝ) → Space p → ℝ}
    {x : I → ℝ} (hs : Smooth N (f x) D) : D ⊆ smoothRegion N f x := by
  induction N generalizing f with
  | zero =>
    exact interior_maximal (fun z hz => (hs z hz).continuousAt) hD
  | succ k ih =>
    intro z hz
    refine ⟨⟨mem_iInter.mpr (fun _ => ?_),mem_iInter.mpr (fun _ => mem_iInter.mpr (fun i => ?_))⟩,
      mem_iInter.mpr (fun i => ih (f := fun x => delta i (f x)) (hs.delta hD i) hz)⟩
    · exact interior_maximal (t := D) (fun w hw => (hs w hw).continuousAt) hD hz
    apply interior_maximal (t:=D) _ hD hz
    intro w hw
    have gd := (hs w hw).differentiableAt (by exact_mod_cast (Nat.succ_ne_zero k))
    have ge : Function.update w i (w i) = w := Function.update_eq_self _ _
    exact (ge.symm ▸ gd : DifferentiableAt ℝ (f x) (Function.update w i (w i))).comp _ (update_deriv w i _).differentiableAt

/-- Actual smoothness and actual bounded mixed derivatives of a chart in the
fibre coordinates; the extra parameter is held fixed in every derivative. -/
def Certificate (D : Bank b p n) (m r B : ℕ) (q : D.Param → ℝ) :=
  ∀ v : Space p, cube v → ∀ j : Fin n,
    v ∈ smoothRegion m (fun p u => D.eval p u j) q ∧
    ∀ a : Fin p → Fin (r+1), |SurfaceSigns.mixed (fun u => D.eval q u j) (letters p (fun i => (a i).val)) v| ≤ B

theorem certificate_form (D : Bank b p n) (m r B : ℕ) {q : α → D.Param → ℝ} (hq : V b U q) :
    Form b U (fun t => Certificate D m r B (q t)) := by
  apply everyV
  let q' : α × Point p → D.Param → ℝ := fun a => q a.1
  have hq' : V b (extra U p) q' := fun k => old (hq k) p
  have hz := freshV b U p
  apply imp (ManyCapture14.cube_formula hz)
  apply Form.all
  intro j
  refine (evalFormat (region_format m (D.form j)) hq' hz).conj ?_
  apply Form.all
  intro a
  let w := letters p (fun i => (a i).val)
  apply plugValue (f := fun p => SurfaceSigns.mixed (fun z => D.eval p z j) w) (mixedForm (f := fun p z => D.eval p z j) (D.form j) w) hq' hz
    (fun _ t => |t| ≤ B)
  exact (((lt (fresh b _) (c (-(B:ℝ)))).neg).conj ((lt (c B) (fresh b _)).neg)).congr
    fun _ => by rw [abs_le];simp

theorem certificate_of_jets (D : Bank b p n) {m r k B : ℕ} {q : D.Param → ℝ}
    (hm : m < k) (hr : r < k) (jets : ∀ j, JetBound k B (fun u => D.eval q u j)) :
    Certificate D m r B q := by
  intro v hv j
  have hs : Smooth m (fun u => D.eval q u j) {u|cube u} := fun u hu =>
    ((jets j).contDiffOn hm).contDiffAt ((cube_open p).mem_nhds hu)
  refine ⟨region_complete (cube_open p) m hs hv,?_⟩
  intro a
  apply (strong_jet_of_higher (jets j) hr).actual _ _ hv
  intro i
  rw [ord_count,letters_count]
  exact Nat.le_of_lt_succ (a i).isLt

theorem certificate_smooth (D : Bank b p n) {m r B : ℕ} {q : D.Param → ℝ}
    (hc : Certificate D m r B q) : ∀ v, cube v → ContDiffAt ℝ m (D.eval q) v := by
  intro v hv
  apply contDiffAt_pi.mpr;intro j
  exact (region_correct m _ q).contDiffAt ((region_open m _ _).mem_nhds (hc v hv j).1)

theorem certificate_mixed (D : Bank b p n) {m r B : ℕ} {q : D.Param → ℝ}
    (hc : Certificate D m r B q) (j : Fin n) {a : HP.Index p} (ha : ∀ i,a i ≤ r)
    {v : Space p} (hv : cube v) :
    |SurfaceSigns.mixed (fun u => D.eval q u j) (letters p a) v| ≤ B :=
  (hc v hv j).2 (fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩)
end EAC.ResultI.Count.HP.Uniform.Tame14
end
