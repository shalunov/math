module
public import OrdinaryAnnularMean16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
open scoped Classical
namespace EAC.ResultI.StrictCone.Newton16
def factors (S:Multiset ℂ) (v:ℂ):ℂ:=(S.map (v-·)).prod
theorem bend_product (S:Multiset ℂ) (x y z:ℂ) (xp:x≠0) (xy:‖x‖≤‖y‖) (yz:‖y‖≤‖z‖)
    (eq:Real.log ‖x‖+Real.log ‖z‖=2*Real.log ‖y‖)
    (wide:∀r∈S,2*‖r‖≤‖x‖ ∨ 2*‖z‖≤‖r‖):
    (∀w:ℂ,‖x‖≤‖w‖→‖w‖≤‖z‖→factors S w≠0) ∧
    |bend (fun v=>Real.log ‖factors S v‖) x y z|≤(S.card:ℝ)*(4*Real.log 2):=by
  induction S using Multiset.induction_on with
  | empty=>simp [factors,bend]
  | cons r s ih=>
    have off:=wide r (Multiset.mem_cons_self ..)
    have rne (w:ℂ) (lo:‖x‖≤‖w‖) (hi:‖w‖≤‖z‖):w-r≠0:=by
      have wp:=norm_pos_iff.mp ((norm_pos_iff.mpr xp).trans_le lo)
      exact (log_far w r wp (off.imp (fun h=>h.trans lo) (fun h=>by linarith))).1
    obtain ⟨nz,sm⟩:=ih (fun a h=>wide _ (Multiset.mem_cons_of_mem h))
    have atw (w:ℂ):factors (r::ₘs) w=(w-r)*factors s w:=by simp [factors]
    have lg (w:ℂ)(lo:‖x‖≤‖w‖)(hi:‖w‖≤‖z‖):Real.log ‖factors (r::ₘs) w‖=Real.log ‖w-r‖+Real.log ‖factors s w‖:=by
      rw [atw,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (rne _ lo hi)) (norm_ne_zero_iff.mpr (nz _ lo hi))]
    refine ⟨fun w l h=>atw w ▸ mul_ne_zero (rne w l h) (nz w l h),?_⟩
    have rb:=bend_factor x y z r xp xy yz eq off
    have ez:bend (fun v=>Real.log ‖factors (r::ₘs) v‖) x y z=bend (fun v=>Real.log ‖v-r‖) x y z+bend (fun v=>Real.log ‖factors s v‖) x y z:=by
      simp only [bend];rw [lg x le_rfl (xy.trans yz),lg y xy yz,lg z (xy.trans yz) le_rfl];ring
    rw [ez,Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith [abs_add_le (bend (fun v=>Real.log ‖v-r‖) x y z) (bend (fun v=>Real.log ‖factors s v‖) x y z)]

theorem bend_poly (P:ℂ[X]) (pn:P≠0) (x y z:ℂ) (xp:x≠0) (xy:‖x‖≤‖y‖) (yz:‖y‖≤‖z‖)
    (eq:Real.log ‖x‖+Real.log ‖z‖=2*Real.log ‖y‖) (off:∀r,P.eval r=0→2*‖r‖≤‖x‖ ∨ 2*‖z‖≤‖r‖):
    (∀w:ℂ,‖x‖≤‖w‖→‖w‖≤‖z‖→P.eval w≠0) ∧
    |bend (fun v=>Real.log ‖P.eval v‖) x y z|≤(P.natDegree:ℝ)*(4*Real.log 2):=by
  obtain ⟨nz,bd⟩:=bend_product P.roots x y z xp xy yz eq (fun r h=>off r ((mem_roots pn).mp h))
  have lc:P.leadingCoeff≠0:=leadingCoeff_ne_zero.mpr pn
  have ev (v:ℂ):P.eval v=P.leadingCoeff*factors P.roots v:=(IsAlgClosed.splits P).eval_eq_prod_roots v
  have lg (w:ℂ)(lo:‖x‖≤‖w‖)(hi:‖w‖≤‖z‖):Real.log ‖P.eval w‖=Real.log ‖P.leadingCoeff‖+Real.log ‖factors P.roots w‖:=by
    rw [ev,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr lc) (norm_ne_zero_iff.mpr (nz _ lo hi))]
  refine ⟨fun w lo hi=>ev w ▸ mul_ne_zero lc (nz _ lo hi),?_⟩
  have eq':bend (fun v=>Real.log ‖P.eval v‖) x y z=bend (fun v=>Real.log ‖factors P.roots v‖) x y z:=by
    simp only [bend];rw [lg x le_rfl (xy.trans yz),lg y xy yz,lg z (xy.trans yz) le_rfl];ring
  rw [eq', (IsAlgClosed.splits P).natDegree_eq_card_roots];exact bd

end EAC.ResultI.StrictCone.Newton16
end
