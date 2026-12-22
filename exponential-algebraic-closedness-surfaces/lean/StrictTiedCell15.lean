module
public import StrictStableCell15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open Count.HP
variable {n k:ℕ} {J:Type} [Fintype J]
/-- Near ties in a single CLOSED cell give exact ties at bounded (unscaled)
distance, jointly for all specified pairs. No compactness of the cell or orbit
is needed, and the corrected points remain in the cell also at its boundary. -/
theorem tie_cell (P:Tropical.Cell (Space n)) (A:Space n→L[ℝ]Space k) (b:Space k) (v:ℝ→Space n)
    (inP:∀ᶠ t in atTop,v t∈P.carrier) {K:ℝ}
    (small:∀ᶠ t:ℝ in atTop,‖Real.log t • (A (v t)-b)‖≤K):
    ∃L:ℝ,0≤L ∧∃y:ℝ→Space n,∀ᶠ t:ℝ in atTop,
        y t∈P.carrier ∧A (y t)=b ∧‖Real.log t • (v t-y t)‖≤L:=by
  classical
  obtain ⟨m,H,c,rep⟩:=cell_constraints P
  let a (i:Fin m):Space n→L[ℝ]ℝ:=(H i).toContinuousLinearMap
  have eq (x:Space n):x∈P.carrier ↔x∈Tropical.polyhedron a c:=rep x
  have kn:0≤K:=by obtain ⟨t,h⟩:=small.exists;exact (norm_nonneg _).trans h
  have near (e:ℝ) (ep:0<e):∃x∈Tropical.polyhedron a c,‖A x-b‖≤e:=by
    obtain ⟨t,hit,bd,lg,big⟩:=(inP.and (small.and ((Real.tendsto_log_atTop.eventually_ge_atTop (K/e)).and (eventually_gt_atTop (1:ℝ))))).exists
    refine ⟨v t,(eq _).1 hit,?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.log_pos big)] at bd
    have klog:K≤Real.log t*e:=(div_le_iff₀ ep).1 lg
    exact le_of_mul_le_mul_left (bd.trans klog) (Real.log_pos big)
  obtain ⟨_,C,cp,find⟩:=Tropical.hoffman a c A b near
  let y t:=if hx:v t∈P.carrier then (find _ ((eq _).1 hx)).choose else v t
  refine ⟨C*K,mul_nonneg cp.le kn,y,?_⟩
  filter_upwards [inP,small,eventually_gt_atTop (1:ℝ)] with t hit lim big
  obtain ⟨pm,val,est⟩:=(find _ ((eq _).1 hit)).choose_spec
  have yt:y t=(find _ ((eq _).1 hit)).choose:=dif_pos hit
  rw [yt]
  refine ⟨(eq _).2 pm,val,?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.log_pos big)] at lim ⊢
  calc _ ≤ Real.log t*(C*‖A (v t)-b‖):=mul_le_mul_of_nonneg_left est (Real.log_pos big).le
       _ = C*(Real.log t*‖A (v t)-b‖):=by ring
       _ ≤ C*K:=mul_le_mul_of_nonneg_left lim cp.le

/-- All strictly vanishing positions still lose at an exact-tie point.
The same point serves every finite record, not a different point per test. -/
theorem tied_losses (P:Tropical.Cell (Space n)) (A:Space n→L[ℝ]Space k) (b:Space k) (v:ℝ→Space n)
    (inP:∀ᶠ t in atTop,v t∈P.carrier) {K:ℝ}
    (small:∀ᶠ t:ℝ in atTop,‖Real.log t • (A (v t)-b)‖≤K)
    (D:J→Space n→L[ℝ]ℝ) (offset:J→ℝ)
    (lost:∀j,Tendsto (fun t=>Real.log t*(D j (v t)-offset j)) atTop atTop):
    ∃z∈P.carrier,A z=b ∧∀j,offset j<D j z:=by
  obtain ⟨L,_,y,ok⟩:=tie_cell P A b v inP small
  have far:∀ᶠ t:ℝ in atTop,∀j,‖D j‖*L<Real.log t*(D j (v t)-offset j):=
    eventually_all.mpr fun j=>(lost j).eventually_gt_atTop _
  obtain ⟨t,⟨mem,e,bd⟩,out,big⟩:=(ok.and (far.and (eventually_gt_atTop (1:ℝ)))).exists
  refine ⟨y t,mem,e,fun j=>?_⟩
  have sign:=Real.log_pos big
  have op:=((D j).le_opNorm (Real.log t • (v t-y t))).trans (mul_le_mul_of_nonneg_left bd (norm_nonneg _))
  rw [map_smul,map_sub,smul_eq_mul,Real.norm_eq_abs] at op
  have lower:Real.log t*(D j (v t)-D j (y t))≤‖D j‖*L:=(le_abs_self _).trans op
  exact lt_of_mul_lt_mul_left (show Real.log t*offset j<Real.log t*D j (y t) by linarith [out j]) sign.le
end EAC.ResultI.Phase15
end
