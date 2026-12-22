module
public import StrictScaleRealization15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Count.HP.Uniform StrictCone StrictCone.Freeze15
variable {n k:ℕ} {J:Type} [Fintype J] {V:Set (Point n)}
def transSpan (N:Space (2+k)→L[ℝ]Space k) (P:Tropical.Cell (Space k)):Prop:=
  ∀u:Space 2,∀v∈P.S,N (Fin.append u v)=0→u=0 ∧v=0
def weightN (w:WeightedContact V) (A:Rows k n) (b:Space 2):Space (2+k)→L[ℝ]Space k:=
  realJac (physicalGap (fastSheet w A) b) (0,extendL 2 k (topWeight (fastSheet w A) b))
/-- Exact physical realization on the original two-scale chart. The input is a
balanced finite complex of the required codimension, together with a translated
leading ray in cells transverse to the actual physical Jacobian. No analytic
estimates, base normalization, existence of correction points, selectable or
definable path, or inverse on a fixed cell is assumed. -/
theorem physical_feasible (w:WeightedContact V) (A:Rows k n) (b:Space 2) (hy:imagCenter b∈w.O)
    (P:J→Tropical.Cell (Space k)) (dims:∀j,2+Module.finrank ℝ (P j).S=k)
    (balanced:Tropical.Balanced P) (v:Space k)
    (ray:∀s:ℝ,0≤s→∃i,transSpan (weightN w A b) (P i) ∧v+s • topWeight (fastSheet w A) b∈(P i).carrier):
    ∃K:ℝ,0<K ∧∃cells:Cells (2+k),
      (∀l:ℝ,0<l→∀u:Space 2,∀p:Space k,cells.contains l (Fin.append u p) ↔
        ∃y,(∃j,transSpan (weightN w A b) (P j) ∧y∈(P j).carrier) ∧l • y=p) ∧
      (Correction.mk w.b (by have:=w.pos;have:=w.gap;omega) K b (extendL 2 k (topWeight (fastSheet w A) b))
        (1:Rows (2+k) (2+k)) (Fin.castAdd k) cells).feasible (fun z=>augmented b w.b A z (jointPhysical w z)):=by
  let H:=fastSheet w A
  let r:=topWeight H b
  let F:=physicalGap H b
  let N:=weightN w A b
  let pp:=fun j=>freeCell 2 (P j)
  have dim:Tropical.PureDim (F:=Space k) pp:=pure_free dims
  obtain ⟨C,cpos,bound,_⟩:=Tropical.optimal_bound pp N dim
  have rt:∀s:ℝ,0≤s→extendL 2 k v+s • (extendL 2 k r)∈Tropical.retained pp N:=by
    intro s sp
    obtain ⟨i,trans,inside⟩:=ray s sp
    refine ⟨i,(free_good ..).2 trans,(free_carrier ..).2 ?_⟩
    simpa only [map_add,map_smul,right_extend] using inside
  have zerob (j:Fin 2):extendL 2 k r (j.castAdd k)=0:=by unfold extendL;change Fin.append (0:Fin 2→_) (fun i=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin k=>ℝ) i) (j.castAdd k) r=0;rw [Fin.append_left];rfl
  have mp:0<w.b:=by have:=w.pos;have:=w.gap;omega
  obtain ⟨K,Kp,cells,code,feas⟩:=normalized_feasible pp F (extendL 2 k r)
    (gap_smooth b H (fast_hol w A _ hy) r) (gap_zero b H) w.b mp dim (free_balanced P balanced)
    (zero_lt_one.trans_le cpos) bound (extendL 2 k v) rt (1:Rows (2+k) (2+k)) (Fin.castAdd k) b zerob
    (fun z=>augmented b w.b A z (jointPhysical w z))
    (.of_forall (fun z nz hz i=>by rw [add_one];exact weighted_realization w A b z nz hz i))
  refine ⟨K,Kp,cells,?_,feas⟩
  intro l lp u p
  rw [code l lp];constructor
  · rintro ⟨x,⟨i,good,m⟩,e⟩
    refine ⟨rightL 2 k x,⟨i,(free_good ..).1 good,(free_carrier ..).1 m⟩,?_⟩
    simpa only [map_smul,append_rightV] using congrArg (rightL 2 k) e
  · rintro ⟨y,⟨i,good,mem⟩,yp⟩
    let x:=Fin.append (l⁻¹ • u) y
    refine ⟨x,⟨i,(free_good ..).2 good,(free_carrier ..).2 (by simpa only [x,append_rightV] using mem)⟩,?_⟩
    funext j;cases j using Fin.addCases with
    | left j=>simp only [x,Pi.smul_apply,Fin.append_left,smul_eq_mul,←mul_assoc,mul_inv_cancel₀ lp.ne',one_mul]
    | right j=>simpa only [x,Pi.smul_apply,Fin.append_right] using congrFun yp j
end EAC.ResultI.Phase15
end
