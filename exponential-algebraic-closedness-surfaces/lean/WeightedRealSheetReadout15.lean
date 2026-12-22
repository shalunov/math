module
public import WeightedReadoutPolynomial15
public import WeightedImaginaryEliminant15
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial
open scoped Classical ComplexConjugate
namespace EAC.ResultI.Weighted15
open Normal14
variable {d n:ℕ}

/-- On one algebraic open in the prescribed real base, a real readout
stays real on EVERY actual continuous selection (hence on every inverse
sheet). Pure inequalities require no extra hypotheses. -/
theorem real_sheet_readout (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (d+1))
    (P:Fin d→BP n) (dom:Dominant S (fun x i=>eval x (P i))) (F:BP n):
    ∃D:BP d,D≠0 ∧ ∀u:Fin d→ℝ,eval (realBase u) D≠0→∀g:(Fin d→ℝ)→Vec n,
      ContinuousAt g u→(∀ᶠ v in 𝓝 u,g v∈S ∧ (fun i=>eval (g v) (P i))=realBase v)→
      (eval (g u) F).im=0→∀ᶠ v in 𝓝 u,(eval (g v) F).im=0:=by
  obtain ⟨c,cn,p,mon,root⟩:=prescribed_readout_polynomial S pr up P dom F
  obtain ⟨m,mm,el⟩:=imaginary_eliminant c p mon
  obtain ⟨D,dn,gap⟩:=principal_root_gap m mm.ne_zero
  refine ⟨D*c,mul_ne_zero dn cn,?_⟩
  intro u hu g cg frame zero
  let Z:=fun v=>eval (g v) F
  let H:=fun v:Fin d→ℝ=>eval (realBase v) c
  let W:=fun v=>(conj (H v)*H v)*(Z v-conj (Z v))
  have ch:Continuous H:=c.continuous_eval.comp realBase_cont
  have cz:ContinuousAt Z u:=F.continuous_eval.continuousAt.comp cg
  have cw:ContinuousAt W u:=((Complex.continuous_conj.comp ch).mul ch).continuousAt.mul (cz.sub (Complex.continuous_conj.continuousAt.comp cz))
  have real0:conj (Z u)=Z u:=Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im,show (Z u).im=0 from zero,neg_zero])
  have wz:W u=0:=by simp [W,real0]
  rw [map_mul] at hu
  have tend:Tendsto (fun v=>(realBase v,W v)) (𝓝 u) (𝓝 (realBase u,(0:ℂ))):=by
    simpa only [wz] using realBase_cont.continuousAt.tendsto.prodMk_nhds cw.tendsto
  have close:=tend.eventually (gap (realBase u) (left_ne_zero_of_mul hu))
  filter_upwards [frame,close,ch.continuousAt.eventually_ne (right_ne_zero_of_mul hu)] with v fr yes hv
  have r:=root _ fr.1
  dsimp only at r;rw [fr.2] at r
  have wv:W v=0:=yes (el v (Z v) r)
  change (conj (H v)*H v)*(Z v-conj (Z v))=0 at wv
  have eq:=sub_eq_zero.mp ((mul_eq_zero.mp wv).resolve_left (mul_ne_zero (fun hh=>hv (by simpa only [Complex.conj_conj,map_zero] using congrArg conj hh)) hv))
  have im:=congrArg Complex.im eq;rw [Complex.conj_im] at im
  change (Z v).im=0;linarith
end EAC.ResultI.Weighted15
end
