module
public import StrictTameLimits15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Uniform Return14
variable {N m q:ℕ}
theorem score_form {G:ℝ→Space N} (hg:unaryCurve G) (w:HExp q N m) (k:Fin m→ℤ) (i:Fin m):
    unaryScalar (fun t=>scalarPhase (exponentRow w i) (G t) - (k i:ℝ)*Real.log t):=by
  intro α U x t y hx ht hy
  apply plug (F:=fun _:Fin 0→ℝ=>fun t=>scalarPhase (exponentRow w i) (G t))
    (scalar_phase_form (F:=fun _:Fin 0→ℝ=>G) hg _) hx ht (fun a v=>v-(k i:ℝ)*Real.log (t a)=y a)
  exact Uniform.eq (Uniform.sub (fresh true U) (ttimes (c _) (tlog (Uniform.w ht)))) (Uniform.w hy)
theorem exp_difference_form {f g:ℝ→ℝ} (hf:unaryScalar f) (hg:unaryScalar g):unaryScalar (fun t=>Real.exp (f t-g t)):=by
  intro α U x t y hx ht hy
  apply plug (F:=fun _:Fin 0→ℝ=>f) hf hx ht (fun a v=>Real.exp (v-g (t a))=y a)
  apply plug (F:=fun _:Fin 0→ℝ=>g) hg (wv hx) (w ht) (fun a v=>Real.exp (Local.readV a.2 0-v)=y a.1)
  exact Local.Real14.exponential_in_log (Uniform.sub (w (fresh true U)) (fresh true _)) (w (w hy))

def score (G:ℝ→Space N) (w:HExp q N m) (k:Fin m→ℤ) (i:Fin m) (t:ℝ):ℝ:=
  scalarPhase (exponentRow w i) (G t)-(k i:ℝ)*Real.log t
theorem fixed_score_pivot {G:ℝ→Space N} (hg:unaryCurve G) (w:HExp q N m) (k:Fin m→ℤ)
    (live:Set (Fin m)) (ne:live.Nonempty):
    ∃j∈live,(∀ᶠ t in atTop,∀i∈live,score G w k i t≤score G w k j t) ∧
      ∀i∈live,∃z∈Icc (0:ℝ) 1,Tendsto (fun t=>Real.exp (score G w k i t-score G w k j t)) atTop (𝓝 z):=by
  classical
  have :Nonempty live:=ne.to_subtype
  obtain ⟨j,top⟩:=stable_pivot (fun (i:live)=>score G w k i.val) (fun i=>score_form hg w k i.val)
  refine ⟨j.val,j.property,top.mono (fun t h i hi=>h ⟨i,hi⟩),?_⟩
  intro i hi
  let f:=fun t=>Real.exp (score G w k i t-score G w k j.val t)
  have bound:∀ᶠ t in atTop,0≤f t ∧ f t≤1:=top.mono fun t h=>⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (sub_nonpos.mpr (h ⟨i,hi⟩))⟩
  obtain ⟨z,lim⟩:=bounded_limit (f:=f) (exp_difference_form (f:=score G w k i) (g:=score G w k j.val) (score_form hg w k i) (score_form hg w k _)) 0 1 bound
  exact ⟨z,isClosed_Icc.mem_of_tendsto lim bound,lim⟩
end EAC.ResultI.Phase15
end
