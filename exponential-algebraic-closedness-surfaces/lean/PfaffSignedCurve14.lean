module
public import PfaffSpatialWitness14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Uniform.Capture14 Uniform.AffineCuts14
variable {I J : Type} {b : Bool}
def negativeTangent (e : Bool) (X Y : (I→ℝ)→ℝ→ℝ) x t :=
  form e (X x t) (Y x t) (deriv (X x) t) (deriv (Y x) t)<0

theorem negativeForm (e : Bool) {X Y : (I→ℝ)→ℝ→ℝ} (hX : MapR b X) (hY : MapR b Y) :
    Uniform.Test b (negativeTangent e X Y) := by
  let f (x : I→ℝ) (t : ℝ) : Space 4 := ![X x t,Y x t,deriv (X x) t,deriv (Y x) t]
  have hf : Curve b f := by
    intro j;fin_cases j
    · exact hX
    · exact hY
    · exact hX.derive
    · exact hY.derive
  intro α U x t hx ht
  apply Ruled.plug_curve hf hx ht (fun _ w => form e (w 0) (w 1) (w 2) (w 3)<0)
  let w := freshV b U 4
  cases e
  · exact Uniform.lt (Uniform.sub (Ruled.mul_term (Ruled.add_term (Uniform.c 1) (Trace14.pow_term (w 0) 2)) (w 3)) (w 2)) (Uniform.c 0)
  exact Uniform.lt (Uniform.sub (w 3) (Ruled.mul_term (w 1) (w 2))) (Uniform.c 0)
def falls (F : (I→ℝ)→ℝ→ℝ) (x : I→ℝ) (t : ℝ) := deriv (F x) t < 0
def ordered (F : (I→ℝ)→ℝ→ℝ) (x : I→ℝ) (t : ℝ) :=
  DifferentiableAt ℝ (F x) t ∧ Split (falls F) x t
theorem factor_pos (e : Bool) (x : ℝ) : 0<scale e x := by cases e <;> simp only [scale,ite_true,ite_false,Bool.false_eq_true] <;> positivity
theorem ordered_level [Fintype I] (u : Scalar b) (e : Bool)
    {X Y : (I→ℝ)→ℝ→ℝ} (hx : MapR b X) (hy : MapR b Y) :
    Away (ordered (fun x t=>level e (X x t) (Y x t))) := by
  let F := fun x t=>level e (X x t) (Y x t)
  obtain ⟨K,H⟩ := (FibreJoint14.away_near ((regular u hx).both (regular u hy))).both (cuts u (negativeForm e hx hy))
  refine ⟨K,fun x=>?_⟩
  obtain ⟨s,hs,he⟩ := H x
  refine ⟨s,hs,fun t ht=>?_⟩
  obtain ⟨reg,fp⟩ := he t ht
  have de (z) (rr : DifferentiableAt ℝ (X x) z ∧ DifferentiableAt ℝ (Y x) z) :=
    level_deriv e rr.1.hasDerivAt rr.2.hasDerivAt
  refine ⟨(de _ reg.self_of_nhds).differentiableAt,lift_split fp ?_⟩
  filter_upwards [reg] with z rr
  change form _ _ _ _ _<0 ↔ deriv (F x) z<0
  rw [(de z rr).deriv]
  exact ⟨fun h=>mul_neg_of_pos_of_neg (factor_pos ..) h,fun h=>lt_of_not_ge (fun n=>h.not_ge (mul_nonneg (factor_pos ..).le n))⟩

theorem ordered_mono {F : (I→ℝ)→ℝ→ℝ} {x} {a d:ℝ}
    (h : ∀t∈Ioo a d,ordered F x t) :
    MonotoneOn (F x) (Ioo a d) ∨ AntitoneOn (F x) (Ioo a d) := by
  have dF : DifferentiableOn ℝ (F x) (Ioo a d) := fun t ht => (h t ht).1.differentiableWithinAt
  rcases Uniform.fixed (P:=falls F) (x:=x) (fun t ht=>(h t ht).2) with neg|pos
  · exact .inr (antitoneOn_of_deriv_nonpos (convex_Ioo ..) dF.continuousOn (dF.mono interior_subset)
      (fun z hz => (neg z (interior_subset hz)).le))
  exact .inl (monotoneOn_of_deriv_nonneg (convex_Ioo ..) dF.continuousOn (dF.mono interior_subset)
    (fun z hz=>le_of_not_gt (pos z (interior_subset hz))))

def region (F : J→ℝ→ℝ) (a d : ℝ) (ss : J→Fin 3) := {t|t∈Ioo a d ∧ ∀j,sgn3 (F j t)=ss j}
theorem region_connected (F : J→ℝ→ℝ) (a d : ℝ) (s : J→Fin 3)
    (h : ∀j,MonotoneOn (F j) (Ioo a d) ∨ AntitoneOn (F j) (Ioo a d)) :
    IsPreconnected (region F a d s) := by
  apply isPreconnected_iff_ordConnected.mpr
  constructor
  intro x hx z hz y hy
  have ym : y∈Ioo a d := ⟨hx.1.1.trans_le hy.1,hy.2.trans_lt hz.1.2⟩
  refine ⟨ym,fun j=>?_⟩
  rcases h j with inc|dec
  · exact le_antisymm ((sgn3_mono (inc ym hz.1 hy.2)).trans_eq (hz.2 j))
      ((hx.2 j).symm ▸ sgn3_mono (inc hx.1 ym hy.1))
  exact le_antisymm ((sgn3_mono (dec hx.1 ym hy.1)).trans_eq (hx.2 j))
    ((hz.2 j).symm ▸ sgn3_mono (dec ym hz.1 hy.2))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
