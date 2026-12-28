import NilProducts1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f l i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E N u w z n m d e : V.obj}
namespace Nil
open Multiplication Language
open IU16410 (Sets)
open scoped Classical
variable {μ ν : V.obj → V.obj → V.obj} {v : V.obj}

theorem respects (a : Law V E) (r : Respects V E X o M) (h : V.Map v V.omega X)
    {w t : Short V} (e : Identity V E w t) : w.eval M o v = t.eval M o v := by
  cases w <;> cases t
  · rfl
  · exact (r.nontrivial (ident_letter_zero e.symm)).elim
  · exact (product_zero r e.symm h).symm
  · exact (r.nontrivial (ident_letter_zero e)).elim
  · rename_i i hi j hj
    by_cases d : i = j
    · subst j
      rfl
    exact (r.nontrivial (ident_letters e d)).elim
  · exact (r.nontrivial (ident_letter_prod a e)).elim
  · exact product_zero r e h
  · exact (r.nontrivial (ident_letter_prod a e.symm)).elim
  exact products r h e

theorem classify (a : Law V E) (r : Respects V E X o M)
    (b : Table V.toSets X M) (c : Assoc V X (op V M)) (z : Zero V X (op V M) o)
    (u : Triple V X o (op V M)) : Object V E X o M := by
  refine ⟨b,c,z,?_⟩
  intro n p i j e q hi hj v f h m
  obtain ⟨w,g⟩ := reduced q hi
  obtain ⟨t,k⟩ := reduced q hj
  have d : Data V n p X o M v f := ⟨(represents b).closed,c,z,u,h,m⟩
  exact (g _ _ _ _ _ d).trans ((respects a r h (identities a q e hi hj g k)).trans (k _ _ _ _ _ d).symm)

end Nil
end Interval
end IU1636.Relative
