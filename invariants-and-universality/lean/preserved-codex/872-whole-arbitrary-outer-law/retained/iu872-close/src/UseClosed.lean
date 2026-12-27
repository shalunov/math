import UseOpen
import CoinInner

/-! A fixed program computing a prescribed tape on a set of positive
outer measure also computes it everywhere on a positive closed set. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000

def UseClosedFailure := ∃ v c F O, M.E v h.tape ∧ M.E c h.tape ∧ h.UProgram F ∧
  ¬ h.TuringLe c v ∧ h.CoinPositive O ∧ ∀ x, M.E x h.tape → ¬ M.E x O →
    ∃ y, M.E y h.tape ∧ M.Flattens v x y ∧ M.App F y c

end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {R : V → V → Prop} (z : ZFAD R)

theorem use_closed (bad : z.model.UseFailure) : z.model.UseClosedFailure := by
  obtain ⟨v,c,F,k,hv,hc,prog,hk,nc,positive⟩ := bad
  obtain ⟨W,fw,opn,eq⟩ := z.model.use_open hv hc prog.1
  have big : ∃ n, R n z.ops.N ∧ ∀ P, z.model.PrefixCap n z.model.tape P →
      ∃ t, R t z.model.tape ∧ (∀ i U, R i z.ops.N → z.ops.App W i U → R t U) ∧ ¬ R t P := by
    refine ⟨k,hk,?_⟩
    intro P cap
    obtain ⟨x,y,hx,hy,j,yc,out⟩ := positive P cap
    exact ⟨x,hx,(eq _ hx).mp ⟨y,hy,j,yc⟩,out⟩
  obtain ⟨O,pos,good⟩ := z.prefix_inner fw opn big
  exact ⟨v,c,F,O,hv,hc,prog,nc,pos,fun x hx out => (eq _ hx).mpr (good _ hx out)⟩

theorem use_closed_of_exception {J D q L b : V} (d : z.model.Degrees D q L)
    (B : z.model.ArrayData D q J b) (bad : B.ExceptionalLower L) : z.model.UseClosedFailure :=
  z.use_closed (z.use_failure d B bad)

end IU872.ZF.ZFAD
