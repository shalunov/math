import IU13BNativeRule5ScopedLogic
import IU13BNativeRule5LowerBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
open IU13B1.RankClock.Rule5.Scope

namespace IU13B1.RankClock.Rule5

/- A local adaptation of IU13BNativeElasticInaccessibleCode for the
actual RankInaccessibleAt definition, using ScopedLogic throughout. -/
private theorem rankTransCode (i : Nat) :
    codesIn (fun V _ r => V.isTrans (r i)) :=
  changeCode (ciBall i (ciSub 0 (i+1))) (fun _ _ _ => Iff.rfl)

private theorem rankOrdinalCode (i : Nat) :
    codesIn (fun V _ r => V.Ordinal (r i)) := by
  have cmp := ciBall i (ciBall (i+1)
    (ciOr (ciEq 1 0) (ciOr (ciMem 1 0) (ciMem 0 1))))
  apply changeCode (ciAnd (rankTransCode i) (ciAnd (ciBall i (rankTransCode 0)) cmp))
  intro V H r
  exact ⟨fun h => ⟨h.1,h.2.1,fun x y a b => h.2.2 x a y b⟩,
    fun h => ⟨h.1,h.2.1,fun x a y b => h.2.2 x y a b⟩⟩

private theorem ciNonempty (i : Nat) :
    codesIn (fun V _ r => ∃ x, V.mem x (r i)) :=
  changeCode (ciBex i (ciEq 0 0)) (fun _ _ _ =>
    ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,rfl⟩⟩)

private theorem ciInjection (f a b : Nat) :
    codesIn (fun V _ r => V.Map (r f) (r a) (r b) ∧ V.InjOn (r f) (r a)) := by
  have inj := ciBall a (ciBall (a+1) (ciBall (b+2)
    (ciImp (ciEntry (f+3) 2 0) (ciImp (ciEntry (f+3) 1 0) (ciEq 2 1)))))
  apply changeCode (ciAnd (ciMap f a b) inj)
  intro V H r
  constructor
  · rintro ⟨m,j⟩
    refine ⟨m,fun x y hx hy e => j _ hx _ hy _ (m.2 _ hx).1 (m.2 _ hx).2 ?_⟩
    change V.atPair (r f) y (V.app (r f) x)
    rw [e]
    exact (m.2 _ hy).2
  exact fun ⟨m,j⟩ => ⟨m,fun _ hx _ hy _ _ e d =>
    j _ _ hx hy ((map_at m e).trans (map_at m d).symm)⟩

private theorem rankCofinalCode (a d : Nat) :
    codesIn (fun V U r => RankCofinalAt V U (r a) (r d)) := by
  unfold RankCofinalAt
  have cmp := ciOr (ciEq 2 0) (ciMem 2 0)
  exact ciChange (ciSome (ciAnd (ciMap 0 (a+1) (d+1)) (ciBall (d+1)
    (ciBex (a+2) (ciBex (d+3) (ciAnd (ciEntry 3 1 0) cmp))))))
      (by
        intro V U tr r rr
        constructor
        · rintro ⟨f,fu,m,h⟩
          exact ⟨f,fu,m,fun x hx => by
            obtain ⟨i,ia,y,yd,edge,cmp⟩ := h x hx
            exact ⟨i,y,ia,yd,edge,cmp⟩⟩
        · rintro ⟨f,fu,m,h⟩
          exact ⟨f,fu,m,fun x hx => by
            obtain ⟨i,y,ia,yd,edge,cmp⟩ := h x hx
            exact ⟨i,ia,y,yd,edge,cmp⟩⟩)

private theorem rankPowerCode (a p : Nat) :
    codesIn (fun V U r => RankPowerAt V U (r a) (r p)) :=
  ciAll (ciIff (ciMem 0 (p+1)) (ciSub 0 (a+1)))

theorem native_rank_inaccessible_code (d : Nat) :
    codesIn (fun V U r => RankInaccessibleAt V U (r d)) := by
  unfold RankInaccessibleAt
  refine ciAnd (rankOrdinalCode d) (ciAnd
    (ciBex d (ciAnd (ciNonempty 0) (ciBall 0 (ciBex 1 (ciMem 1 0))))) ?_)
  refine ciChange (ciBall d (ciAnd (ciNot (rankCofinalCode 0 (d+1)))
    (ciSome (ciAnd (rankPowerCode 1 0) (ciBex (d+2) (ciSome (ciInjection 0 2 1))))))) ?_
  intro V U tr r rr
  rfl

end IU13B1.RankClock.Rule5
