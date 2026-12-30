import SharpActualEMInnerSupport
import SharpActualEMSupportCollision
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {J : V.obj → Prop} {A β γ b x y j U O C E S : V.obj}
  {m : Nat} {z : Fin m → V.obj}

/-- In increasing order, the source, target, every point of the support,
and the cap. The cap is last even for empty support. -/
private def supportSeries (V : ZFCModel.{0}) (x y : V.obj) (z : Fin m → V.obj)
    (j : V.obj) : Fin (m + 3) → V.obj
  | ⟨0,_⟩ => x
  | ⟨1,_⟩ => y
  | ⟨n+2,_⟩ => if h : n < m then z ⟨n,h⟩ else j

private theorem supportSeriesLater {i : V.obj} (ord : ∀ r, J r → V.Ordinal r)
    (jx : J x) (jy : J y) (jj : J j) (xi : ¬ V.mem x i) (oi : V.Ordinal i)
    (xy : V.mem x y) (yj : V.mem y j) (supp : sharpEMSupport V J y j z) :
    later V J i (supportSeries V x y z j) := by
  have xj := (ord _ jj).1 _ yj _ xy
  have xz (k : Fin m) := (ord _ (supp.1 k).1).1 _ (supp.1 k).2.1 _ xy
  constructor
  · rintro ⟨_|_|n,hn⟩
    · exact ⟨jx,xi⟩
    · exact ⟨jy,fun yi => xi (oi.1 _ yi _ xy)⟩
    simp only [supportSeries]
    split
    · exact ⟨(supp.1 _).1,fun zi => xi (oi.1 _ zi _ (xz _))⟩
    · exact ⟨jj,fun ji => xi (oi.1 _ ji _ xj)⟩
  · rintro ⟨_|_|k,hk⟩ ⟨_|_|l,hl⟩ kl
    all_goals simp only [Fin.mk_lt_mk] at kl
    all_goals try omega
    · exact xy
    · simp only [supportSeries]
      split
      · exact xz _
      · exact xj
    · simp only [supportSeries]
      split
      · exact (supp.1 _).2.1
      · exact yj
    · have km : k < m := by omega
      simp only [supportSeries,dite_eq_left km]
      split
      · exact supp.2 _ _ (by simp only [Fin.mk_lt_mk]; omega)
      · exact (supp.1 _).2.2

private theorem supportSeriesVaries {p q t : V.obj} {r : Fin m → V.obj}
    (bx : V.mem b x) : ∀ n, varies V x (fun a => a = A)
      (supportSeries V x y z j) (supportSeries V p q r t)
      (sharpEMSupportEnv V A b x y z j n) (sharpEMSupportEnv V A b p q r t n) := by
  intro n
  rcases n with _|_|_|_|_|n
  · exact .inl ⟨rfl,.inr bx⟩
  · exact .inr ⟨⟨0,by omega⟩,rfl,rfl⟩
  · exact .inr ⟨⟨1,by omega⟩,rfl,rfl⟩
  · refine .inr ⟨⟨m+2,by omega⟩,?_,?_⟩ <;> simp only [supportSeries,dite_eq_right (Nat.lt_irrefl m)] <;> rfl
  · exact .inl ⟨rfl,.inl rfl⟩
  · change varies _ _ _ _ _ (if h : n < m then z ⟨n,h⟩ else A)
      (if h : n < m then r ⟨n,h⟩ else A)
    by_cases hn : n < m
    · refine .inr ⟨⟨n+2,by omega⟩,?_,?_⟩ <;> simp only [supportSeries,dite_eq_left hn]
    · rw [dite_eq_right hn,dite_eq_right hn]
      exact .inl ⟨rfl,.inl rfl⟩

/-- Transport the collision on the entire support by ordinary indiscernibility.
The lower bound b is fixed below the first point of both tuples. -/
theorem sharp_actual_em_tail_support_bounded (ag : V.sub A b)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (jx : J x) (jy : J y) (jj : J j) (bx : V.mem b x) (xy : V.mem x y) (yj : V.mem y j)
    (supp : sharpEMSupport V J y j z)
    (f : sharpEMCutFrame V A j U O C E S) : sharpEMSupportedChange V A b x y z U C S := by
  have ord := fun r h => (tail.ord r h).1
  have ox := ord _ jx
  have ob := ord_mem ox bx
  obtain ⟨φ,read⟩ := sharp_actual_em_tail_support_formula ob ag tail m
  obtain ⟨p,q,r,t,W,Q,D,F,T,jp,jq,jt,xp,bp,pq,qt,sup',g,yes⟩ :=
    sharp_actual_em_support_collision ord tail.blocks ob ag ox m
  have left := supportSeriesLater ord jx jy jj (IU16410.not_self V _) ox xy yj supp
  have px : ¬ V.mem p x := fun h => IU16410.not_self V _ (ox.1 _ h _ xp)
  have right := supportSeriesLater ord jp jq jt px ox pq qt sup'
  exact (read _ _ _ _ _ _ _ _ _ _ f ag bx xy yj supp).mp
    ((tail.good _ jx (m + 3) _ _ left right _ _ (supportSeriesVaries bx) φ).mpr
      ((read _ _ _ _ _ _ _ _ _ _ g ag bp pq qt sup').mpr yes))

/-- Bound just the earlier parameters used by the internal code, leaving
the entire later support fixed. Both assignments are arbitrary internal maps. -/
theorem sharp_actual_em_tail_support (ag : V.sub A γ)
    (tail : forcingTail V (sharpLiteralConstructible V A) J (fun z => z = A) β)
    (jx : J x) (jy : J y) (jj : J j) (gx : V.mem γ x) (xy : V.mem x y) (yj : V.mem y j)
    (supp : sharpEMSupport V J y j z)
    (f : sharpEMCutFrame V A j U O C E S) : sharpEMSupportedChange V A x x y z U C S := by
  intro a d am dm vary c cc
  obtain ⟨n,nw,read⟩ := sharp_actual_em_internal_prefix f.2 cc
  obtain ⟨b,bx,gb,bound⟩ := sharp_actual_em_change_bound (tail.ord _ jx).1
    (sharp_actual_em_inner_limits tail jx) gx am nw
  have ab : V.sub A b := fun _ h => gb _ (ag _ h)
  have ch := sharp_actual_em_tail_support_bounded ab tail jx jy jj bx xy yj supp f
  have lu := sharp_actual_em_order_last f.1.2
  have uc := sharp_marked_stage_is_member f.1.1 lu
  have au := (sharp_actual_em_history_mark ab f.1.1
    (f.1.1.1 _ yj _ ((tail.ord _ jy).1.1 _ xy _ bx)) lu).2.1
  obtain ⟨r,_,rm,rt,_,ra⟩ := sharp_actual_em_inner_truncate uc au nw am
  obtain ⟨s,_,sm,st,_,sd⟩ := sharp_actual_em_inner_truncate uc au nw dm
  refine (read r a rm am ra).symm.trans (Iff.trans (ch r s rm sm ?_ c cc) (read s d sm dm sd))
  intro h hw
  by_cases hn : V.mem h n
  · rw [ra _ hn,sd _ hn]
    rcases vary h hw with ⟨eq,ax⟩|mv
    · exact .inl ⟨eq,ax.imp_right (fun e => e.imp_left (bound _ hn))⟩
    · exact .inr mv
  exact .inl ⟨(rt _ hw hn).trans (st _ hw hn).symm,.inl (rt _ hw hn)⟩

end IU13B2.Dyadic.InternalTree.Loom
