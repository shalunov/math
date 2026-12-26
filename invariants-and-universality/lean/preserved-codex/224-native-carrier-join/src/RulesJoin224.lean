import Family224
import IU823Scope
import IU863Tests
open IU16410 IU823FO IU224 Classical
namespace Joined224
universe u
variable {M : Model.{u}}

instance logic : Logic M :=
  ⟨sep, replace, op_inj, V.root M, V.last, V.const, V.up, V.ord, V.rd,
   V.eq, V.mem, D.and, D.iff, D.neg, D.imp, D.ex, D.all, V.pick,
   fun p h k => V.ite p h k, total⟩

instance comp : Computation M :=
  ⟨degree_eq, TLe.trans, degree_spec, join_l, join_r, join_le, V.degree, D.TLe⟩

instance moves : Moves M :=
  ⟨IU823FO.Num.norm, IU823FO.Num.s, IU823FO.Num.lo, IU823FO.Num.hi,
   IU823FO.Num.cp, IU823FO.Num.iter, graph_exists, Graph.fun_eq,
   (fun b {_} h => iter_zero b h), (fun b {_} h => iter_succ b h), hist_calc, lo_cp, hi_cp, cpL, cpR, Sle, casesN, tll, asN_v⟩

instance dyadic : Dyadic M := ⟨view M, RV.view, IU863.ae_bind⟩

end Joined224
