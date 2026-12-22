module
public import WeightedPhysicalEnvelopes16
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra AddMonoidAlgebra Matrix Metric Real
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
open Count.HP.Path.Relative.Slab Clock Wronskian16 StrictCone
variable {R:Type}[CommRing R][IsDomain R][Algebra ℂ R]{b k:ℕ}{x y:Fin k→R}
theorem survives (B:DifferentialLeaf R)(z:Fin b→R)(P:LaurentRing (T B.L) b)(W:R[X])(j0:PriorJet x y B z P W):
    ∃N:ℕ,0<N ∧∃cut guard:R[X],cut≠0 ∧guard≠0 ∧∃m:ℕ,∃marks:Fin m→R[X]×R[X],∀H:ℝ,0≤H→
    ∃E>0,∀ᶠD:ℝ in atTop,∀p:OldArc x y,p.readC cut≠0→Mero.D (p.readM W)=1→
      exp (-D)≤‖p.readC guard‖→(∀i,‖p.readC (marks i).1‖≤exp D ∧ ‖p.readC (marks i).2‖≤exp D)→
      (∀i,‖p.η 0 (z i)‖≤H*D)→
      ∃j:Fin N,exp (-E*D)<‖iteratedDeriv j.val (valF B z P p) 0/(j.val.factorial:ℂ)‖:=by
  obtain ⟨N,pos,J,c,g,cn,gn,m,test,jet⟩:=j0
  refine ⟨N,pos,c,g,cn,gn,m,test,?_⟩;intro H hp
  let S:=spanMax P*H
  have sp:0≤S:=by dsimp [S,spanMax];positivity
  let L:=2*((N:ℝ)^2+1)
  have lp:0<L:=by dsimp [L];positivity
  let E:=2*((m:ℝ)+2)+S+1
  have ep:0<E:=by dsimp [E];positivity
  let K₀:=L*(N.factorial:ℝ)
  have absb:=EACJensen16.eventual_absorb K₀ (2*((m:ℝ)+2)+S-E) 0 (by dsimp [E];linarith)
  refine ⟨E,ep,?_⟩;filter_upwards [absb,eventually_gt_atTop (0:ℝ)] with D absb dp
  simp only [zero_mul,exp_zero] at absb
  intro p cc free guard up zw
  obtain ⟨an,i,_,j,low⟩:=jet p cc free (exp D) (one_le_exp dp.le) (by simpa only [one_div,←exp_neg] using guard) up
  refine ⟨j,?_⟩;by_contra! fail
  let f:=valF B z P p
  let a:Row b:=(J i).val
  let v:=p.η 0 (weightArg z a)
  have hsize:-v.re≤S*D:=by
    apply (neg_le_abs _).trans (Complex.abs_re_le_norm _ |>.trans _)
    apply (weight_norm p z a 0 (H*D) zw).trans
    rw [mul_assoc];apply mul_le_mul_of_nonneg_right _ (mul_nonneg hp dp.le);exact Finset.single_le_sum (f:=fun r:Row b=>∑i,‖(r i:ℂ)‖) (fun _ _=>by positivity) (J i).property
  have fa:0<(j.val.factorial:ℝ):=by positivity
  rw [norm_div,Complex.norm_natCast] at fail
  have fac:(j.val.factorial:ℝ)≤N.factorial:=by exact_mod_cast Nat.factorial_le j.isLt.le
  have df:‖iteratedDeriv j.val f 0‖≤ exp (-E*D)*N.factorial:=((div_le_iff₀ fa).mp fail).trans (mul_le_mul_of_nonneg_left fac (exp_pos _).le)
  rw [val_eq,iteratedDeriv_const_mul_field,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at low
  have bound:=mul_le_mul (exp_le_exp.mpr hsize) df (norm_nonneg _) (exp_pos _).le
  change 1/(L*(exp D^(m+2))^2)<exp (-v.re)*‖iteratedDeriv j.val f 0‖ at low
  have posD:0<L*(exp D^(m+2))^2:=by positivity
  have contra:1<exp (S*D)*(exp (-E*D)*(N.factorial:ℝ))*(L*(exp D^(m+2))^2):=(div_lt_iff₀ posD).mp (low.trans_le bound)
  have eq:exp (S*D)*(exp (-E*D)*(N.factorial:ℝ))*(L*(exp D^(m+2))^2)=K₀*exp ((2*((m:ℝ)+2)+S-E)*D):=by
    rw [←exp_nat_mul,←exp_nat_mul]
    push_cast;rw [show (2*((m:ℝ)+2)+S-E)*D=S*D+ -E*D+2*(((m:ℝ)+2)*D) by ring,exp_add,exp_add];dsimp [K₀];ring
  linarith
end EAC.ResultI.Weighted15.Leaf16.Spread.OldArc
end
