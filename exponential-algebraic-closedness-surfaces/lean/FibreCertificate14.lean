module
public import NamedPlanar14
public import ManyJet14
public import VectorException14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.VectorPivot14
open Geo SurfaceCount SurfaceSigns Product14 Generic14 Trace14 Exact14 Geo.HorizontalChain14 Geo.ManyJet14
variable {I α : Type} {n : ℕ} {U : Set (α → ℂ)}
/-- The definable recursive regularity test costs no order on an open set. -/
theorem smooth_complete {D : Set (Space 2)} (hD : IsOpen D) (N : ℕ) {f : (I → ℝ) → Space 2 → ℝ}
    {x : I → ℝ} (hs : Smooth N (f x) D) : D ⊆ smoothLocus N f x := by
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

theorem ord_count (w : List (Fin n)) (i : Fin n) : Geo.orderOf w i = w.count i := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    by_cases e : i=j
    · subst j;simp [Geo.orderOf,bump,ih]
    simp [Geo.orderOf,bump,ih,e,Ne.symm e]

/-- Actual smoothness and actual bounded mixed derivatives of a chart in the
fibre coordinates; the extra parameter is held fixed in every derivative. -/
def Certificate (D : Bank true 2 n) (m r B : ℕ) (q : D.Param → ℝ) :=
  ∀ v : Space 2, cube v → ∀ j : Fin n,
    v ∈ smoothLocus m (fun p u => D.eval p u j) q ∧
    ∀ a : Fin 2 → Fin (r+1), |SurfaceSigns.mixed (fun u => D.eval q u j) (letters 2 (fun i => (a i).val)) v| ≤ B

theorem certificate_form (D : Bank true 2 n) (m r B : ℕ) {q : α → D.Param → ℝ} (hq : V true U q) :
    Form true U (fun t => Certificate D m r B (q t)) := by
  apply Local.allV
  let q' : α × Point 2 → D.Param → ℝ := fun a => q a.1
  have hq' : V true (extra U 2) q' := fun k => old (hq k) 2
  have hz := freshV true U 2
  apply imp (ManyCapture14.cube_formula hz)
  apply Form.all
  intro j
  refine (evalFormat (smooth_format m (D.form j)) hq' hz).conj ?_
  apply Form.all
  intro a
  let w := letters 2 (fun i => (a i).val)
  apply plugValue (f := fun p => SurfaceSigns.mixed (fun z => D.eval p z j) w) (mixedForm (f := fun p z => D.eval p z j) (D.form j) w) hq' hz
    (fun _ t => |t| ≤ B)
  exact (((lt (fresh true _) (c (-(B:ℝ)))).neg).conj ((lt (c B) (fresh true _)).neg)).congr
    fun _ => by rw [abs_le];simp

theorem certificate_of_jets (D : Bank true 2 n) {m r k B : ℕ} {q : D.Param → ℝ}
    (hm : m < k) (hr : r < k) (jets : ∀ j, JetBound k B (fun u => D.eval q u j)) :
    Certificate D m r B q := by
  intro v hv j
  have hs : Smooth m (fun u => D.eval q u j) {u|cube u} := fun u hu =>
    ((jets j).contDiffOn hm).contDiffAt ((cube_open 2).mem_nhds hu)
  refine ⟨smooth_complete (cube_open 2) m hs hv,?_⟩
  intro a
  apply (strong_jet_of_higher (jets j) hr).actual _ _ hv
  intro i
  rw [ord_count,letters_count]
  exact Nat.le_of_lt_succ (a i).isLt

theorem certificate_smooth (D : Bank true 2 n) {m r B : ℕ} {q : D.Param → ℝ}
    (hc : Certificate D m r B q) : ∀ v, cube v → ContDiffAt ℝ m (D.eval q) v := by
  intro v hv
  apply contDiffAt_pi.mpr;intro j
  exact (smooth_correct m _ q).contDiffAt ((smooth_open m _ _).mem_nhds (hc v hv j).1)

theorem certificate_mixed (D : Bank true 2 n) {m r B : ℕ} {q : D.Param → ℝ}
    (hc : Certificate D m r B q) (j : Fin n) {a : Index 2} (ha : ∀ i,a i ≤ r)
    {v : Space 2} (hv : cube v) :
    |SurfaceSigns.mixed (fun u => D.eval q u j) (letters 2 a) v| ≤ B :=
  (hc v hv j).2 (fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩)
end EAC.ResultI.Count.HP.Uniform.VectorPivot14
end
