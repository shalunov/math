module
public import OrdinaryPencilReading16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
open Normal14 Ordinary16
variable {n d:ℕ} {S:Set (Vec n)} {P:Fin d→BP n}
def centre (v:WeightCone d) (t:ℝ):Vec d:=fun i=>(Real.exp (t*v i):ℂ)
theorem characteristic_bend (h:Weighted15.RootChart S P) (a:Fin n→ℕ) (r:Fin d→ℕ):
    ∃K:ℝ,∀(v:WeightCone d)(t:ℝ)(u x y z:ℂ),
      x≠0→‖x‖≤‖y‖→‖y‖≤‖z‖→Real.log ‖x‖+Real.log ‖z‖=2*Real.log ‖y‖→
      (∀w∈({x,y,z}:Set ℂ), MvPolynomial.eval (lineBase v t r w) h.D≠0 ∧
       MvPolynomial.eval (lineBase v t r w) ((observant h a).coeff h.m.natDegree)≠0)→
      (∃L H:ℝ,0<L ∧ ∀w∈annulus x z,MvPolynomial.eval (lineBase v t r w) h.D≠0→
        let p:=spec (observant h a) (lineBase v t r w)
        L*‖p.coeff h.m.natDegree‖≤‖p.eval u‖ ∧ ‖p.eval u‖≤H*‖p.coeff h.m.natDegree‖)→
      |bend (fun w=>reading h a (lineBase v t r w) u) x y z|≤K:=by
  let F:=observant h a
  let A:=F.coeff h.m.natDegree
  obtain ⟨m,hm⟩:=pencil_deg F r;obtain ⟨n,hn⟩:=line_deg A r
  refine ⟨((m:ℝ)+n)*(4*Real.log 2),fun v t u x y z xp xy yz eq good hb=>?_⟩
  let c:=centre v t;let Z:=pencil c r u F;let Q:=lineHom c r A;let D:=lineHom c r h.D
  have ev (w):Z.eval w=(spec F (lineBase v t r w)).eval u:=pencil_eval _ _ _ _ _
  have ec (w):Q.eval w=(spec F (lineBase v t r w)).coeff h.m.natDegree:=by
    rw [show Q.eval w=MvPolynomial.eval (lineBase v t r w) A from line_eval _ _ _ _];exact (coeff_map ..).symm
  have ed (w):D.eval w=MvPolynomial.eval (lineBase v t r w) h.D:=line_eval _ _ _ _
  have hgood (w)(mem:w∈({x,y,z}:Set ℂ)):D.eval w≠0 ∧ Q.eval w≠0:=⟨ed w ▸ (good w mem).1,(line_eval A c r w) ▸ (good w mem).2⟩
  have ⟨dx,qx⟩:=hgood x (by simp)
  have qn:Q≠0:=fun zero=>qx (by rw [zero,eval_zero])
  have dn:D≠0:=fun zero=>dx (by rw [zero,eval_zero])
  let E:=D.IsRoot
  have ef:{w|E w}.Finite:=D.finite_setOfPred_isRoot dn
  obtain ⟨L,H,lp,ok⟩:=hb
  have test (w)(wa:w∈annulus x z)(out:¬E w):L*‖Q.eval w‖≤‖Z.eval w‖ ∧ ‖Z.eval w‖≤H*‖Q.eval w‖:=by
    simpa only [ev,ec] using ok w wa ((ed w) ▸ out)
  have xA:x∈annulus x z:=by
    constructor <;> linarith [norm_pos_iff.mpr xp]
  have zlive:Z.eval x≠0:=norm_pos_iff.mp ((mul_pos lp (norm_pos_iff.mpr qx)).trans_le (test x xA dx).1)
  have zn:Z≠0:=fun zero=>zlive (by rw [zero,eval_zero])
  have result:=annular_bound Z Q zn qn x y z xp xy yz eq qx (hgood y (by simp)).2 (hgood z (by simp)).2 {w|E w} ef L H lp test
  have ch (j):ratioLog Z Q j=reading h a (lineBase v t r j) u:=by rw [ratioLog,ev,ec];rfl
  simp only [bend,ch] at result ⊢
  exact result.trans (mul_le_mul_of_nonneg_right (add_le_add (by exact_mod_cast hm c u) (by exact_mod_cast hn c)) (by positivity))
end EAC.ResultI.StrictCone.Newton16
end
