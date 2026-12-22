module
public import StrictPhysicalFeasibility15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open Count.HP Count.HP.Geo Count.HP.Uniform StrictCone StrictCone.Freeze15
variable {n k:ℕ} {J:Type} [Fintype J] {V:Set (Point n)}
def realY (w:WeightedContact V) (A:Rows k n) (z:Vec 3):Space k:=fun i=>(addMap A (jointPhysical w z) i).re
theorem physical_path (w:WeightedContact V) (A:Rows k n) (b:Space 2) (hy:imagCenter b∈w.O) (code:CodedPhysical w b)
    (P:J→Tropical.Cell (Space k)) (dims:∀j,2+Module.finrank ℝ (P j).S=k)
    (balanced:Tropical.Balanced P) (v:Space k)
    (ray:∀s:ℝ,0≤s→∃i,transSpan (weightN w A b) (P i) ∧v+s • topWeight (fastSheet w A) b∈(P i).carrier):
    ∃K:ℝ,0<K ∧∃g:ℝ→Space 2,unaryCurve g ∧
      let p:=fun R=> pathArg w.b K b R (g R)
      Tendsto p atTop (𝓝 (Freeze15.center b)) ∧
      (∀ᶠ R in atTop,inBox (g R) ∧ nearRay w.b K (topWeight (fastSheet w A) b) R (realY w A (p R)) ∧
        ∃y,(∃j,transSpan (weightN w A b) (P j) ∧y∈(P j).carrier) ∧Real.log R • y=realY w A (p R)) ∧
      ∀m:ℕ,∀B:Rows m n,∃G:ℝ→Vec m,(G=ᶠ[atTop]fun R=>addMap B (jointPhysical w (p R))) ∧unaryCurve (fun R i=>(G R i).im):=by
  obtain ⟨K,kp,cells,rc,feas⟩:=physical_feasible w A b hy P dims balanced v ray
  let r:=topWeight (fastSheet w A) b
  let D:Correction (2+k) 2 (2+k):=⟨w.b,by have:=w.pos;have:=w.gap;omega,K,b,extendL 2 k r,1,Fin.castAdd k,cells⟩
  let aug:=fun z=>augmented b w.b A z (jointPhysical w z)
  have ac:CodedPuncturedAt aug (Freeze15.center b):=coded_transform code.2 _ (augmented_code b w.b A)
  obtain ⟨g,cg,ok,lim⟩:=D.select ac feas
  let p:=fun R=>D.arg R (g R)
  have good:∀ᶠ R in atTop,inBox (g R) ∧ nearRay w.b K r R (realY w A (p R)) ∧
       ∃y,(∃j,transSpan (weightN w A b) (P j) ∧y∈(P j).carrier) ∧Real.log R • y=realY w A (p R):=by
    filter_upwards [ok,eventually_gt_atTop (1:ℝ)] with R hr big
    let xy:Space (2+k):=fun i=>(aug (p R) i).re
    have xyR:rightL 2 k xy=realY w A (p R):=by
      funext i;change Complex.re (Fin.append (fun j=>(p R j.succ-imagCenter b j)/(p R 0)^w.b) (addMap A (jointPhysical w (p R))) (Fin.natAdd 2 i))=_
      rw [Fin.append_right];rfl
    have h:D.level R (g R) (aug (p R)):=hr.2
    have cell:cells.contains (Real.log R) xy:=by simpa only [Correction.level,D,add_one] using h.1
    have nr:nearRay w.b K (extendL 2 k r) R xy:=by simpa only [D,add_one] using h.2.1
    refine ⟨hr.1,?_,?_⟩
    · intro i;rw [←xyR,←right_extend (d:=2) r]
      exact nr (Fin.natAdd 2 i)
    · apply (rc _ (Real.log_pos big) (leftL 2 k xy) _).1
      rwa [←xyR,join_recover]
  let D':Correction n 2 2:=⟨w.b,D.positive,K,b,0,0,id,⟨1,fun _=>0,fun _ j=>Fin.elim0 j,fun _ j=>Fin.elim0 j⟩⟩
  refine ⟨K,kp,g,cg,lim,good,?_⟩
  intro m B
  exact D'.lift code.2 g cg (good.mono fun R h=>h.1) B
end EAC.ResultI.Phase15
end
