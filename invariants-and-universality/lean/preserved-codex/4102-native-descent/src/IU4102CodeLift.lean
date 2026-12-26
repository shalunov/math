import IU4102AddressedCode
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

structure CodeLift (C E j i f : V) : Prop where
  graph : graph f (row C j) (row C i)
  exactKer : ∀ x y u v, val f x u → val f y v → (rel E j x y ↔ rel E i u v)

def Lifts (C E j i : V) : Prop := ∃ f, CodeLift C E j i f

theorem liftId (H : ZF V) {C E i : V} (d : internal (row C i)) : Lifts C E i i := by
  obtain ⟨f,h,e⟩ := idGraph H d (fun _ hx => hx)
  refine ⟨f,h,?_⟩
  intro x y u v xu yv
  rw [((e x u).mp xu).2,((e y v).mp yv).2]

theorem liftComp (H : ZF V) {C E j k i : V}
    (l : Lifts C E j k) (r : Lifts C E k i) : Lifts C E j i := by
  obtain ⟨g,g'⟩ := l
  obtain ⟨h,h'⟩ := r
  obtain ⟨f,hf,ef⟩ := chain H g'.graph h'.graph
  refine ⟨f,hf,?_⟩
  intro x y u v xu yv
  obtain ⟨b,xb,bu⟩ := (ef x u).mp xu
  obtain ⟨c,yc,cv⟩ := (ef y v).mp yv
  exact (g'.exactKer x y b c xb yc).trans (h'.exactKer b c u v bu cv)

/-- The code-level singleton map; in contrast to a quotient injection,
its value is an actual original successor code without a choice of reps. -/
theorem liftSuccCode (H : ZF V) {w a L C E Q j i : V}
    (hw : omega w) (ha : ord a) (t : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (s : succ j i) : Lifts C E j i := by
  have ji := (s j).mpr (.inr rfl)
  have ja : le j a := .inl (subOfLe ha ia j ji)
  obtain ⟨f,gf,ef⟩ := makeGraph (A := row C j) (B := row C i) H (rowSet t.1 ja)
    (fun x y => ConstantRead w x y)
    (ex (both (pairF 1 2 0) (constantReadF 3 2 0))) (fun _ => w)
    (by intros; simp only [exS,andS,pairS,constantReadS,push])
    (fun x y cx k => (successorDiagramRow H t ia s y).mpr (constantReadType k cx))
    (fun x _ => constantReadExists H w x)
  refine ⟨f,gf,?_⟩
  intro x y u v xu yv
  have ⟨cx,ux⟩ := (ef x u).mp xu
  have ⟨cy,vy⟩ := (ef y v).mp yv
  obtain ⟨n,nw,_⟩ := hw.1.1
  have hit (r s' u' v' : V) (ur : ConstantRead w r u') (vs : ConstantRead w s' v') :
      hit E j u' v' ↔ rel E j r s' := by
    constructor
    · intro h
      obtain ⟨k,b,kb,e⟩ := h n r (ur.2 n nw)
      have kb' := vs.2 k (typed vs.1 kb).1
      exact (unique vs.1 kb kb') ▸ e
    · intro h k b kb
      exact ⟨n,s',vs.2 n nw,(unique ur.1 kb (ur.2 k (typed ur.1 kb).1)).symm ▸ h⟩
  constructor
  · intro h
    exact (relSame H t ia).mpr ⟨(typed gf xu).2,(typed gf yv).2,.inr (.inl ⟨j,s,
      (hit x y u v ux vy).mpr h,(hit y x v u vy ux).mpr ((towerEquiv H t lad ha ja).2.1 x y h)⟩)⟩
  · intro h
    rcases ((relSame H t ia).mp h).2.2 with e|⟨k,sk,r,_⟩|e
    · exact (e.1 j ji).elim
    · have kj := succUniq H sk s
      subst k
      exact (hit x y u v ux vy).mp r
    · exact (e.1.2 ⟨j,s⟩).elim

/-- Literal code map into a specified component of an actual model limit,
with one fixed occupied code at all other slots. -/
theorem liftLimitSlot (H : ZF V) {w a L C E Q i j k : V}
    (hw : omega w) (ha : ord a) (t : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (li : lim i) (slot : rel L i k j) : Lifts C E j i := by
  have ja : le j a := .inl (subOfLe ha ia j (ladderRankBelow lad slot))
  obtain ⟨A,hA⟩ := towerOccupied H hw ha lad t i ia
  have ca := (limitDiagramRow t ia li A).mp hA
  obtain ⟨J,hJ⟩ := H.2.2.2.1 k k
  obtain ⟨r,gr,er⟩ := editsMap H ca.1 J (rowSet t.1 ja)
  have atK (x d v : V) (h : val r x d) (l : val d k v) : v = x := by
    obtain ⟨_,_,e|e⟩ := editsVal ((er x d).mp h).2 l
    · exact e.2
    · exact (e.1 ((hJ k).mpr (.inl rfl))).elim
  have away (x d p v : V) (h : val r x d) (l : val d p v) (ne : p ≠ k) :
      val A p v := by
    obtain ⟨_,m,e|e⟩ := editsVal ((er x d).mp h).2 l
    · exact (ne (((hJ p).mp e.1).elim id id)).elim
    · exact e.2.symm ▸ m
  have gc := retype (D := row C i) gr (by
    intro x d v
    refine (limitDiagramRow t ia li d).mpr ⟨(typed gr v).2,?_⟩
    intro p b u pb pu
    by_cases e : p = k
    · subst p
      exact (ladderRankUnique lad pb slot).symm ▸ (atK x d u v pu).symm ▸ (typed gr v).1
    · exact ca.2 p b u pb (away x d p u v pu e))
  refine ⟨r,gc,?_⟩
  intro x y u v xu yv
  constructor
  · intro h
    refine (relSame H t ia).mpr ⟨(typed gc xu).2,(typed gc yv).2,.inr (.inr ⟨li,?_⟩)⟩
    intro p b s t' l ur vr
    by_cases e : p = k
    · subst p
      have bj := ladderRankUnique lad l slot
      subst b
      exact (atK _ _ _ xu ur).symm ▸ (atK _ _ _ yv vr).symm ▸ h
    · have sa := away _ _ _ _ xu ur e
      have ta := away _ _ _ _ yv vr e
      have st := unique ca.1 sa ta
      subst t'
      exact (towerEquiv H t lad ha (.inl (subOfLe ha ia _ (ladderRankBelow lad l)))).1 s
        (ca.2 p b s l sa)
  · intro h
    rcases ((relSame H t ia).mp h).2.2 with e|⟨b,s,_⟩|e
    · exact (li.1 e.1).elim
    · exact (li.2 ⟨b,s⟩).elim
    · obtain ⟨p,kp⟩ := total (typed gr xu).2 (show LadderDomain L i k from ⟨j,slot⟩)
      obtain ⟨q,kq⟩ := total (typed gr yv).2 (show LadderDomain L i k from ⟨j,slot⟩)
      exact (atK _ _ _ xu kp) ▸ (atK _ _ _ yv kq) ▸ e.2 k j p q slot kp kq

def codeMapF (C j i f : Nat) : F :=
  both (.all (.imp (.mem 0 (f+1)) (ex (ex (both (rowF (C+3) (j+3) 1)
    (both (rowF (C+3) (i+3) 0) (pairF 2 1 0)))))))
    (.all (.imp (rowF (C+1) (j+1) 0) (totalF (f+1) 0)))

theorem codeMapS (s : Nat → V) (C j i f : Nat) :
    sat (codeMapF C j i f) s ↔ graph (s f) (row (s C) (s j)) (row (s C) (s i)) := by
  simp only [codeMapF,graph,andS,sat,exS,rowS,pairS,totalS,push]

def liftF (C E j i f : Nat) : F :=
  both (codeMapF C j i f) (.all (.all (.all (.all
    (.imp (valF (f+4) 3 1) (.imp (valF (f+4) 2 0)
      (iffF (relF (E+4) (j+4) 3 2) (relF (E+4) (i+4) 1 0))))))))

theorem liftS (s : Nat → V) (C E j i f : Nat) :
    sat (liftF C E j i f) s ↔ CodeLift (s C) (s E) (s j) (s i) (s f) := by
  simp only [liftF,andS,codeMapS,sat,valS,iffS,relS,push]
  exact ⟨fun ⟨h,e⟩ => ⟨h,e⟩,fun ⟨h,e⟩ => ⟨h,e⟩⟩

/-- Internal ordinal induction on the actual code maps, including lifting
literal real codes from zero even though Q_0 itself is the threshold singleton. -/
theorem actualCodeLift (H : ZF V) {w a L C E Q : V}
    (hw : omega w) (ha : ord a) (t : tower w a L C E Q) (lad : ladder w a L) :
    ∀ j i, le j i → le i a → Lifts C E j i := by
  intro j i ji ia
  obtain ⟨A,hA⟩ := adjunction H a a
  obtain ⟨D,hD⟩ := sep H A (fun r => le j r ∧ ¬ Lifts C E j r)
    (both (alt (.mem 1 0) (.eq 1 0)) (.imp (ex (liftF 3 4 2 1 0)) .bot))
    (push j (push C fun _ => E))
    (by intro; simp only [andS,orS,sat,exS,liftS,push,le,Lifts,Not])
  apply Classical.byContradiction
  intro h
  obtain ⟨r,hr,m⟩ := H.2.1 D (fun z => z i ((hD i).mpr ⟨(hA i).mpr ia,ji,h⟩))
  obtain ⟨rA,jr,fail⟩ := (hD r).mp hr
  have ra := (hA r).mp rA
  have or := leOrd ha ra
  apply fail
  rcases jr with jr|jr
  · have pr : ¬ void r := fun k => k j jr
    have prior (k : V) (kr : k ∈ r) (jk : le j k) : Lifts C E j k :=
      Classical.byContradiction fun no =>
        m k kr ((hD k).mpr ⟨(hA k).mpr (.inl (subOfLe ha ra k kr)),jk,no⟩)
    by_cases sr : ∃ k, succ k r
    · obtain ⟨k,sk⟩ := sr
      exact liftComp H (prior k ((sk k).mpr (.inr rfl)) ((sk j).mp jr))
        (liftSuccCode H hw ha t lad ra sk)
    · have li : lim r := ⟨pr,sr⟩
      obtain ⟨l,rl⟩ := total lad.1 (x := r) ⟨ra,li⟩
      rcases lad.2 r l rl with id'|cof
      · exact liftLimitSlot H hw ha t lad ra li ⟨l,rl,id'.2 j jr⟩
      · obtain ⟨n,k,nk,jk⟩ := cof.2.2 j jr
        exact liftComp H (prior k (typed cof.1 nk).2 (.inl jk))
          (liftLimitSlot H hw ha t lad ra li ⟨l,rl,nk⟩)
  · subst j
    exact liftId H (rowSet t.1 ra)


inductive ParentTransport (f : V) : Option V → Option V → Prop where
  | root : ParentTransport f none none
  | child {x y : V} : val f x y → ParentTransport f (some x) (some y)

theorem transportParent {C E j i f : V} {p : Option V}
    (g : CodeLift C E j i f) (hp : ParentIn C j p) :
    ∃ q, ParentTransport f p q ∧ ParentIn C i q := by
  cases p with
  | none => exact ⟨none,.root,trivial⟩
  | some x =>
    obtain ⟨y,xy⟩ := total g.graph (show row C j x from hp)
    exact ⟨some y,.child xy,(typed g.graph xy).2⟩

theorem transportParentEq {C E j i f : V} {p q P Q' : Option V}
    (g : CodeLift C E j i f) (hp : ParentTransport f p P) (hq : ParentTransport f q Q') :
    ParentEq E i P Q' ↔ ParentEq E j p q := by
  cases hp with
  | root => cases hq <;> exact Iff.rfl
  | child x =>
    cases hq with
    | root => exact Iff.rfl
    | child y => exact (g.exactKer _ _ _ _ x y).symm

/-- Exact addressed successor at any ordinal rank, with a parent at any
earlier rank r ≤ j, not just the immediate predecessor. The internal
coded reduction C_r→C_j is constructed, then the root/parent field is
separated from the possibly empty edge-row set in the genuine C_i. -/
theorem codeAddressedEarlierParent (H : ZF V) {w a L C E Q i j r S T g h : V} {p q : Option V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q) (lad : ladder w a L)
    (ia : le i a) (s : succ j i) (rj : le r j) (sS : sub S w) (sT : sub T w)
    (gg : graph g (el w) (row C j)) (gh : graph h (el w) (row C j))
    (cp : ParentIn C r p) (cq : ParentIn C r q) :
    ∃ f f', row C i f ∧ row C i f' ∧
      (rel E i f f' ↔ SelectedMatch E j S T g h ∧ SelectedMatch E j T S h g ∧ ParentEq E r p q) := by
  have ja : le j a := .inl (subOfLe ha ia j ((s j).mpr (.inr rfl)))
  obtain ⟨b,b'⟩ := actualCodeLift H hw ha tw lad r j rj ja
  obtain ⟨P,tp,cP⟩ := transportParent b' cp
  obtain ⟨Q',tq,cQ⟩ := transportParent b' cq
  obtain ⟨f,f',cf,cf',e⟩ :=
    codeAddressedSuccessor H hw ha tw lad ia s sS sT gg gh cP cQ
  exact ⟨f,f',cf,cf',e.trans (and_congr_right fun _ =>
    and_congr_right fun _ => transportParentEq b' tp tq)⟩

end IU4102.Native
