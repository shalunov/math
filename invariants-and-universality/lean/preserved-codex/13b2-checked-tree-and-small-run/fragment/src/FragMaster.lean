import FragVisit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

namespace Slice
variable (u : Slice V H A T f l)
include u

/-- Use the collapse map itself to visit the internal dense subsets. None
of the dense sets is chosen by externally enumerating the rows. -/
theorem master (hp : V.mem p A) (v : Valid V p) :
    ∃ F g, Walk V (V.app f (pres V).carrier) T p g ∧
      FirstMaster V T (V.app f (C V)) (V.app f (pres V).carrier) p F g (V.sUnion F) := by
  obtain ⟨w,m,o⟩ := u.d.roster
  obtain ⟨g,t⟩ := walk_onto u.sub (u.entry.mpr ⟨hp,v⟩) m o
  obtain ⟨F,b,k,e⟩ := walk_filter (U := T) t u.sub (fun _ a _ => a)
  obtain ⟨a,h,hit,omitRow,seen⟩ := sequence_trace t.desc u.sub (u.resolves t) (u.covers t)
  have z := union_filter h t.rows e
  subst a
  have ref (q) (y : V.mem q F) : Refines (first V) (V.sUnion F) q := by
    obtain ⟨_,i,l,r⟩ := (e q).mp y
    exact (h.lower i l).trans r
  refine ⟨F,g,t,b,k,t.rows,t.start,e,h,rfl,ref _ k,ref,?_,?_,?_⟩
  · intro x
    refine ⟨?_,hit x⟩
    rintro ⟨y,edge⟩
    obtain ⟨i,n,r⟩ := (h.pair x y).mp edge
    exact (u.support (t.rows.2 _ n).1 r).1
  · intro q n miss
    have r := (omitRow _ n).mp (fun d => miss ((e q).mpr ⟨n,d⟩))
    exact ⟨r,(h.block r).1⟩
  exact fun g₀ n q l => (seen g₀ n q l).trans ((e q).trans (and_iff_right l)).symm
end Slice

end IU13B2.Dyadic.Fragment
