import IU4102ChangedReadout
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


def RaisedEntry (f B j x k r : V) : Prop :=
  ∃ t D J, val x k t ∧ val f t D ∧ val B D J ∧ val J j r

def raisedEntryF (f B j x k r : Nat) : F :=
  ex (ex (ex (both (valF (x+3) (k+3) 2) (both (valF (f+3) 2 1)
    (both (valF (B+3) 1 0) (valF 0 (j+3) (r+3)))))))

theorem raisedEntryS (s : Nat → V) (f B j x k r : Nat) :
    sat (raisedEntryF f B j x k r) s ↔ RaisedEntry (s f) (s B) (s j) (s x) (s k) (s r) := by
  simp only [raisedEntryF,RaisedEntry,exS,andS,valS,push]

def RaisedSlots (w C i f B j x b : V) : Prop :=
  RankedRoster w C i b ∧ ∀ k r, val b k r ↔ k ∈ w ∧ RaisedEntry f B j x k r

def raisedSlotsF (w C i f B j x b : Nat) : F :=
  both (succGraphF w C i b) (.all (.all (iffF (valF (b+2) 1 0)
    (both (.mem 1 (w+2)) (raisedEntryF (f+2) (B+2) (j+2) (x+2) 1 0)))))

theorem raisedSlotsS (s : Nat → V) (w C i f B j x b : Nat) :
    sat (raisedSlotsF w C i f B j x b) s ↔
      RaisedSlots (s w) (s C) (s i) (s f) (s B) (s j) (s x) (s b) := by
  simp only [raisedSlotsF,RaisedSlots,RankedRoster,succGraphS,sat,iffS,andS,valS,raisedEntryS,push]

theorem FixedBank.raisedSlotsExist (H : ZF V)
    {w a L W C E Q P A G K M X B i j d f x : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (ha : ord a) (tw : tower w a L C E Q) (ia : i ∈ a) (sj : succ j i)
    (gf : graph f (row C d) (el X)) (gx : RankedRoster w C d x) :
    ∃ b, ∀ c, RaisedSlots w C i f B j x c ↔ c = b := by
  have ja := ha.1 i ia j (succMem sj)
  obtain ⟨b,gb,eb⟩ := makeGraph (A := el w) (B := row C i) H ⟨w,fun _ => Iff.rfl⟩
    (RaisedEntry f B j x) (ex (both (pairF 1 2 0) (raisedEntryF 3 4 5 6 2 0)))
    (push f (push B (push j fun _ => x)))
    (by intros; simp only [exS,andS,pairS,raisedEntryS,push]) (by
      rintro k r _ ⟨_,D,J,_,_,dj,jr⟩
      exact (successorDiagramRow H tw (.inl ia) sj r).mpr
        (((h.eval D J).mp dj).2.2 j r ja jr).choose_spec.2.1)
    (by
      intro k kw
      obtain ⟨t,kt⟩ := total gx kw
      obtain ⟨D,td⟩ := total gf (typed gx kt).2
      obtain ⟨J,dj⟩ := total h.family (typed gf td).2
      have ev := ((h.eval D J).mp dj).2
      obtain ⟨r,jr⟩ := total ev.1 ja
      refine ⟨r,fun s => ⟨?_,fun e => ⟨t,D,J,kt,td,dj,e.symm ▸ jr⟩⟩⟩
      rintro ⟨t',D',J',kt',td',dj',js⟩
      have e₁ := unique gx kt' kt
      subst t'
      have e₂ := unique gf td' td
      subst D'
      have e₃ := unique h.family dj' dj
      subst J'
      exact unique ev.1 js jr)
  exact ⟨b,fun c => ⟨fun p => graphValUnique H p.1 gb fun k r => (p.2 k r).trans (eb k r).symm,
    fun e => e.symm ▸ (show RaisedSlots w C i f B j x b from ⟨gb,eb⟩)⟩⟩

theorem raisedSlotsInclusion (H : ZF V)
    {w a L W C E Q P A G K M X B R i j u b d f x y s t : V}
    (h : FixedBank w a L C E W P A G K M X B)
    (tw : tower w a L C E Q) (ia : i ∈ a) (sj : succ j i)
    (da : le d a) (bd : succ b d) (dp : DirectedPlacement C E X B R u d b j f)
    (gx : RankedRoster w C d x) (gy : RankedRoster w C d y)
    (xs : RaisedSlots w C i f B j x s) (yt : RaisedSlots w C i f B j y t) :
    hit E d x y ↔ hit E i s t := by
  have check {k l p q r v : V} (kp : val x k p) (lq : val y l q) (kr : val s k r) (lv : val t l v) :
      rel E d p q ↔ rel E i r v := by
    obtain ⟨_,p',D,J,kp',pd,dj,jr⟩ := (xs.2 k r).mp kr
    obtain ⟨_,q',U,T,lq',qu,ut,tv⟩ := (yt.2 l v).mp lv
    have e := unique gx kp' kp
    have e' := unique gy lq' lq
    subst p'; subst q'
    have l := (dp.final p q D U pd qu).trans (h.includedRead dj ut jr tv)
    have r' := (dp.final q p U D qu pd).trans (h.includedRead ut dj tv jr)
    exact (successorRosterKernel H tw da bd
      ((successorDiagramRow H tw da bd p).mp (typed gx kp).2)
      ((successorDiagramRow H tw da bd q).mp (typed gy lq).2)).trans
        ((and_congr l r').trans (successorRosterKernel H tw (.inl ia) sj
          ((successorDiagramRow H tw (.inl ia) sj r).mp (typed xs.1 kr).2)
          ((successorDiagramRow H tw (.inl ia) sj v).mp (typed yt.1 lv).2)).symm)
  constructor
  · intro m k r kr
    obtain ⟨p,kp⟩ := total gx (typed xs.1 kr).1
    obtain ⟨l,q,lq,pq⟩ := m k p kp
    obtain ⟨v,lv⟩ := total yt.1 (typed gy lq).1
    exact ⟨l,v,lv,(check kp lq kr lv).mp pq⟩
  · intro m k p kp
    obtain ⟨r,kr⟩ := total xs.1 (typed gx kp).1
    obtain ⟨l,v,lv,rv⟩ := m k r kr
    obtain ⟨q,lq⟩ := total gy (typed yt.1 lv).1
    exact ⟨l,q,lq,(check kp lq kr lv).mpr rv⟩

end IU4102.Native
