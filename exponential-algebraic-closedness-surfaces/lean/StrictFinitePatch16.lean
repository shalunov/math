module
public import StrictCompactGerms16
@[expose] public section
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace EAC.ResultI.Toric16.Blow
variable {d:ℕ} {J:Type} [Fintype J]
def plot (g:J→Vec d→ℂ) (j:J) (x:Vec (d+1)) :Vec (d+1):=
  Fin.cons (g j (Fin.tail x)+x 0) (Fin.tail x)
def pre (g:J→Vec d→ℂ) (j:J) (x:Vec (d+1)) :Vec (d+1):=
  Fin.cons (x 0-g j (Fin.tail x)) (Fin.tail x)
theorem plot_pre (g:J→Vec d→ℂ) (j:J) (x:Vec (d+1)):plot g j (pre g j x)=x:=by
  have e:Fin.tail (pre g j x)=Fin.tail x:=by funext i;simp [Fin.tail,pre]
  rw [plot,e];simp [pre]

theorem cube_compact (d:ℕ):IsCompact (cube d):=by
  have e:cube d=closedBall 0 1:=by ext z;simp [cube,mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg zero_le_one]
  rw [e];exact isCompact_closedBall _ _
theorem Recipe.reflect (T:Recipe d) {z:Vec d} (h:Torus (T.map z)):Torus z:=by
  induction T with
  | id=>exact h
  | branch i j ne U ih=>exact ih (fun k=>left_ne_zero_of_mul (h k))

theorem dense_plot (g:J→Vec d→ℂ):Dense {x:Vec (d+1)|Torus (Fin.tail x) ∧ ∀j,x 0≠g j (Fin.tail x)}:=by
  classical
  apply Metric.dense_iff.mpr;intro x r rp
  obtain ⟨v,hv,tv⟩:=Metric.dense_iff.mp (Weighted15.dense_full_torus d) (Fin.tail x) r rp
  let S:=range (fun j=>g j v)
  obtain ⟨a,ha,out⟩:=Metric.dense_iff.mp ((finite_range (fun j=>g j v)).countable.dense_compl ℂ) (x 0) r rp
  let z:Vec (d+1):=Fin.cons a v
  have eq:Fin.tail z=v:=by funext j;rfl
  refine ⟨z,(dist_pi_lt_iff rp).mpr ?_,eq ▸ tv,?_⟩
  · intro i;exact Fin.cases ha (fun j=>(dist_pi_lt_iff rp).mp hv j) i
  intro j e;apply out;exact ⟨j,by rw [←eq];exact e.symm⟩

def selected (g:J→Vec d→ℂ) (j:J) (T:Recipe (d+1)):Set (Vec (d+1)):=
  {z|z∈cube _ ∧ Torus z ∧ ∀k,‖T.map z 0‖≤‖(plot g j (T.map z)) 0-g k (Fin.tail (T.map z))‖}
def region (g:J→Vec d→ℂ) (j:J) (T:Recipe (d+1)):=closure (selected g j T)
theorem region_sub (g:J→Vec d→ℂ) (j:J) (T:Recipe (d+1)):region g j T⊆cube _:=
  closure_minimal (fun _ h=>h.1) (cube_compact _).isClosed
theorem region_compact (g:J→Vec d→ℂ) (j:J) (T:Recipe (d+1)):IsCompact (region g j T):=
  (cube_compact _).of_isClosed_subset isClosed_closure (region_sub ..)

theorem plot_ct (g:J→Vec d→ℂ) (ct:∀j,ContinuousOn (g j) (cube d)) (j:J):
    ContinuousOn (plot g j) (cube (d+1)):=by
  have tail:Continuous (Fin.tail (α:=fun _:Fin (d+1)=>ℂ)):=continuous_pi fun k=>continuous_apply k.succ
  have h:ContinuousOn (fun x:Vec (d+1)=>g j (Fin.tail x)) (cube (d+1)):=
    (ct j).comp tail.continuousOn (fun z hz k=>hz k.succ)
  apply continuousOn_pi.mpr;intro k;cases k using Fin.cases with
  | zero=>exact h.add (continuous_apply 0).continuousOn
  | succ j=>exact (continuous_apply j.succ).continuousOn

end EAC.ResultI.Toric16.Blow
end
