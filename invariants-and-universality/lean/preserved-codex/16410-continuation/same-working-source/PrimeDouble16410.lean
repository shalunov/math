import ResidueGraphs16410
set_option autoImplicit false
set_option warningAsError true
namespace IU16410
open ZFCModel
universe u
variable {M : ZFCModel.{u}} {p : M.obj} {P : Modulus M}

theorem prime_modulus (h : Prime M p) : ∃ P : Modulus M, P.p.val=p := by
  let two := (1 : M.N).next
  have two_gt : 1 < two := N.lt_next _
  rcases h with rfl|⟨m,u,_⟩
  · exact ⟨⟨two,two_gt⟩,rfl⟩
  exact ⟨⟨⟨p,m⟩,lt_trans two_gt (show two < N.mk p m from u)⟩,rfl⟩

namespace Modulus
theorem not_double (h : Prime M P.p.val) (ne : P.p.val ≠ M.two)
    (r : M.N) : r+r ≠ P.p := by
  intro eq
  have w : (1 : M.N).next * r = P.p := by rw [N.succM,one_mul,eq]
  obtain ⟨T,t⟩ := M.cartesian M.two r.val
  have j := count_product (a := (1 : M.N).next) (b := r) t
  rw [w] at j
  rcases h with e|⟨_,_,q⟩
  · exact ne e
  rcases q _ _ _ (N.next (1 : M.N)).nat r.nat t (eq_symm j) with e|e
  · exact (N.lt_next (1 : M.N)).ne' (N.ext e)
  · have v : r=1 := N.ext e
    rw [v,mul_one] at w
    exact ne (congrArg N.val w.symm)

theorem double_zero (h : Prime M P.p.val) (ne : P.p.val ≠ M.two)
    (x : P.R) (e : x+x=0) : x=0 := by
  have z : P.red (x.n+x.n) = 0 := by rw [red_add,R.unred,e]
  obtain ⟨a,w⟩ := P.red_eq (x.n+x.n)
  rw [z] at w
  change x.n+x.n = a*P.p+0 at w
  rw [add_zero] at w
  rcases a.pred with rfl|⟨b,rfl⟩
  · rw [zero_mul] at w
    exact R.ext (le_antisymm ((N.low _ _).trans_eq w) x.n.nonneg)
  rw [N.succM] at w
  rcases b.pred with rfl|⟨c,rfl⟩
  · rw [zero_mul,zero_add] at w
    exact (not_double h ne _ w).elim
  · rw [N.succM] at w
    have lt := add_lt_add x.lt x.lt
    exact (lt.not_ge (le_trans (add_le_add_left
      (show P.p ≤ c*P.p+P.p by rw [add_comm]; exact N.low _ _) _) w.ge)).elim

theorem tri_vanish (h : Prime M P.p.val) (ne : P.p.val ≠ M.two)
    {k : M.N} (e : k+k+P.p=P.p*P.p) (x : P.R) : times k x=0 := by
  apply double_zero h ne
  have w := congrArg (fun n => times n x) e
  change times (k+k+P.p) x=times (P.p*P.p) x at w
  rw [tplus,tplus,tperiod,add_zero,t_mul,tperiod] at w
  exact w
end Modulus
end IU16410
