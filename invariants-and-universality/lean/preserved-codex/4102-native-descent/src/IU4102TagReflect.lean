import IU4102TagTotal
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def TagReflectAt (E U T W S i : V) (sameFlag : Bool) : Prop :=
  ∀ x y u v, BoundedTag U T i x u → BoundedTag W S i y v →
    (rel E i u v ↔ rel E i x y ∧ sameFlag = true)

def yesF (flag : Bool) : F := if flag then .imp .bot .bot else .bot

theorem yesS (s : Nat → V) (flag : Bool) :
    sat (yesF flag) s ↔ flag = true := by
  cases flag <;> simp [yesF,sat]

def tagReflectF (E U T W S i : Nat) (flag : Bool) : F :=
  .all (.all (.all (.all (.imp (boundedTagF (U+4) (T+4) (i+4) 3 1)
    (.imp (boundedTagF (W+4) (S+4) (i+4) 2 0)
      (iffF (relF (E+4) (i+4) 1 0) (both (relF (E+4) (i+4) 3 2) (yesF flag))))))))

theorem tagReflectS (s : Nat → V) (E U T W S i : Nat) (flag : Bool) :
    sat (tagReflectF E U T W S i flag) s ↔
      TagReflectAt (s E) (s U) (s T) (s W) (s S) (s i) flag := by
  simp only [tagReflectF,TagReflectAt,sat,boundedTagS,iffS,relS,andS,yesS,push]

theorem tagReflectSwap {E U T W S i : V} {flag : Bool}
    (sy : ∀ x y, rel E i x y → rel E i y x)
    (h : TagReflectAt E U T W S i flag) : TagReflectAt E W S U T i flag := by
  intro x y u v hx hy
  have eq (a b : V) : rel E i a b ↔ rel E i b a := ⟨sy a b,sy b a⟩
  exact (eq u v).trans ((h y x v u hy hx).trans (and_congr_left fun _ => eq y x))

theorem taggedHit (_H : ZF V) {D C E U T W S j x y u v : V} {flag : Bool}
    (occ : ∃ k, k ∈ D)
    (gx : graph x (el D) (row C j)) (gy : graph y (el D) (row C j))
    (gu : graph u (el D) (row C j)) (gv : graph v (el D) (row C j))
    (fx : ∀ n p q, val x n p → val u n q → BoundedTag U T j p q)
    (fy : ∀ n p q, val y n p → val v n q → BoundedTag W S j p q)
    (r : TagReflectAt E U T W S j flag) :
    hit E j u v ↔ hit E j x y ∧ flag = true := by
  constructor
  · intro h
    obtain ⟨k,dk⟩ := occ
    obtain ⟨s,ks⟩ := total gu dk
    obtain ⟨l,t,lt,st⟩ := h k s ks
    obtain ⟨p,kp⟩ := total gx dk
    obtain ⟨q,lq⟩ := total gy (typed gv lt).1
    refine ⟨?_,((r p q s t (fx k p s kp ks) (fy l q t lq lt)).mp st).2⟩
    intro k' p' kp'
    obtain ⟨p'',kp''⟩ := total gu (typed gx kp').1
    obtain ⟨l',q'',lq'',e⟩ := h k' p'' kp''
    obtain ⟨q',lq'⟩ := total gy (typed gv lq'').1
    exact ⟨l',q',lq',((r p' q' p'' q'' (fx k' p' p'' kp' kp'') (fy l' q' q'' lq' lq'')).mp e).1⟩
  · rintro ⟨h,ef⟩ k s ks
    obtain ⟨p,kp⟩ := total gx (typed gu ks).1
    obtain ⟨l,q,lq,pq⟩ := h k p kp
    obtain ⟨t,lt⟩ := total gv (typed gy lq).1
    exact ⟨l,t,lt,(r p q s t (fx k p s kp ks) (fy l q t lq lt)).mpr ⟨pq,ef⟩⟩

theorem limNonempty (_H : ZF V) {w a L i : V} (hw : omega w)
    (l : ladder w a L) (ia : le i a) (li : lim i) : ∃ k j, rel L i k j := by
  obtain ⟨g,hg⟩ := total l.1 (x := i) ⟨ia,li⟩
  rcases l.2 i g hg with g'|g'
  · obtain ⟨k,ki⟩ := Classical.byContradiction
      (fun h : ¬ ∃ k, k ∈ i => li.1 fun k m => h ⟨k,m⟩)
    obtain ⟨j,kj⟩ := total g'.1 ki
    exact ⟨k,j,g,hg,kj⟩
  · obtain ⟨k,kw,_⟩ := hw.1.1
    obtain ⟨j,kj⟩ := total g'.1 kw
    exact ⟨k,j,g,hg,kj⟩

theorem tagStepReflect (H : ZF V) {w a L C E Q b b' U T W S z i : V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q)
    (lad : ladder w a L) (ia : le i a) (vz : void z) (flag : Bool)
    (k : TagTable a C L b U T) (k' : TagTable a C L b' W S)
    (base : ∀ x y u v, val b x u → val b' y v → (u = v ↔ x = y ∧ flag = true))
    (ih : ∀ j, j ∈ i → TagReflectAt E U T W S j flag) :
    TagReflectAt E U T W S i flag := by
  intro x y u v xu yv
  obtain ⟨_,cx,cu⟩ := k.types i x u xu
  obtain ⟨_,cy,cv⟩ := k'.types i y v yv
  have tx := (k.eq i x u ia cx cu).mp xu
  have ty := (k'.eq i y v ia cy cv).mp yv
  by_cases z' : void i
  · have iz := ext H (a := i) (b := z) fun r =>
      ⟨fun h => (z' r h).elim,fun h => (vz r h).elim⟩
    subst i
    have e (p q : V) (cp : row C z p) (cq : row C z q) :
        rel E z p q ↔ p = q :=
      (rankZeroEquality H tw ia vz).trans ⟨fun h => h.2.2,fun h => ⟨cp,cq,h⟩⟩
    exact (e u v cu cv).trans
      ((base x y u v ((zeroTagEq vz).mp tx) ((zeroTagEq vz).mp ty)).trans
        (and_congr_left fun _ => (e x y cx cy).symm))
  by_cases sj : ∃ j, succ j i
  · obtain ⟨j,hj⟩ := sj
    have ji := (hj j).mpr (.inr rfl)
    have ja : le j a := .inl (subOfLe ha ia j ji)
    have gx := (successorDiagramRow H tw ia hj x).mp cx
    have gy := (successorDiagramRow H tw ia hj y).mp cy
    have gu := (successorDiagramRow H tw ia hj u).mp cu
    have gv := (successorDiagramRow H tw ia hj v).mp cv
    have fx := (succTagEq H hj).mp tx
    have fy := (succTagEq H hj).mp ty
    obtain ⟨n,nw,_⟩ := hw.1.1
    have p := taggedHit H ⟨n,nw⟩ gx gy gu gv fx fy (ih j ji)
    have q := taggedHit H ⟨n,nw⟩ gy gx gv gu fy fx
      (tagReflectSwap (towerEquiv H tw lad ha ja).2.1 (ih j ji))
    have r (x' y' : V) (c' : row C i x') (d' : row C i y') :
        rel E i x' y' ↔ hit E j x' y' ∧ hit E j y' x' := by
      refine (relSame H tw ia).trans ⟨?_,fun ⟨h1,h2⟩ =>
        ⟨c',d',.inr (.inl ⟨j,hj,h1,h2⟩)⟩⟩
      intro e
      rcases e.2.2 with h|⟨m,hm,k,l⟩|h
      · exact (z' h.1).elim
      · exact (succUniq H hm hj) ▸ ⟨k,l⟩
      · exact (h.1.2 ⟨j,hj⟩).elim
    exact (r u v cu cv).trans ⟨fun ⟨p',q'⟩ => by
      obtain ⟨a,ef⟩ := p.mp p'
      exact ⟨(r x y cx cy).mpr ⟨a,(q.mp q').1⟩,ef⟩,
      fun ⟨e,ef⟩ => ⟨p.mpr ⟨((r x y cx cy).mp e).1,ef⟩,q.mpr ⟨((r x y cx cy).mp e).2,ef⟩⟩⟩
  have li : lim i := ⟨z',sj⟩
  have gx := (limitDiagramRow tw ia li x).mp cx
  have gy := (limitDiagramRow tw ia li y).mp cy
  have gu := (limitDiagramRow tw ia li u).mp cu
  have gv := (limitDiagramRow tw ia li v).mp cv
  have fx := (limTagEq li).mp tx
  have fy := (limTagEq li).mp ty
  have r (x' y' : V) (c' : row C i x') (d' : row C i y') :
      rel E i x' y' ↔ ∀ n j p q, rel L i n j → val x' n p → val y' n q → rel E j p q := by
    refine (relSame H tw ia).trans ⟨?_,fun h => ⟨c',d',.inr (.inr ⟨li,h⟩)⟩⟩
    intro e
    rcases e.2.2 with e|⟨j,s,_⟩|e
    · exact (z' e.1).elim
    · exact (sj ⟨j,s⟩).elim
    · exact e.2
  constructor
  · intro h
    have e := (r u v cu cv).mp h
    obtain ⟨n,j,nj⟩ := limNonempty H hw lad ia li
    obtain ⟨p,np⟩ := total gx.1 (show LadderDomain L i n from ⟨j,nj⟩)
    obtain ⟨q,nq⟩ := total gy.1 (show LadderDomain L i n from ⟨j,nj⟩)
    obtain ⟨c,nc⟩ := total gu.1 (show LadderDomain L i n from ⟨j,nj⟩)
    obtain ⟨d,nd⟩ := total gv.1 (show LadderDomain L i n from ⟨j,nj⟩)
    have ef := ((ih j (ladderRankBelow lad nj) p q c d (fx n j p c nj np nc)
      (fy n j q d nj nq nd)).mp (e n j c d nj nc nd)).2
    refine ⟨(r x y cx cy).mpr ?_,ef⟩
    intro k'' j' p' q' n' p'' q''
    obtain ⟨c',nc'⟩ := total gu.1 (show LadderDomain L i k'' from ⟨j',n'⟩)
    obtain ⟨d',nd'⟩ := total gv.1 (show LadderDomain L i k'' from ⟨j',n'⟩)
    exact ((ih j' (ladderRankBelow lad n') p' q' c' d' (fx k'' j' p' c' n' p'' nc')
      (fy k'' j' q' d' n' q'' nd')).mp (e k'' j' c' d' n' nc' nd')).1
  · rintro ⟨e,ef⟩
    refine (r u v cu cv).mpr ?_
    intro n j c d nj nc nd
    obtain ⟨p,np⟩ := total gx.1 (show LadderDomain L i n from ⟨j,nj⟩)
    obtain ⟨q,nq⟩ := total gy.1 (show LadderDomain L i n from ⟨j,nj⟩)
    exact (ih j (ladderRankBelow lad nj) p q c d (fx n j p c nj np nc)
      (fy n j q d nj nq nd)).mpr ⟨(r x y cx cy).mp e n j p q nj np nq,ef⟩

theorem tagReflect (H : ZF V) {w a L C E Q b b' U T W S z : V}
    (hw : omega w) (ha : ord a) (tw : tower w a L C E Q)
    (lad : ladder w a L) (vz : void z) (flag : Bool)
    (k : TagTable a C L b U T) (k' : TagTable a C L b' W S)
    (base : ∀ x y u v, val b x u → val b' y v → (u = v ↔ x = y ∧ flag = true)) :
    ∀ i, le i a → TagReflectAt E U T W S i flag := by
  obtain ⟨A,hA⟩ := adjunction H a a
  obtain ⟨B,hB⟩ := sep H A (fun i => ¬ TagReflectAt E U T W S i flag)
    (.imp (tagReflectF 1 2 3 4 5 0 flag) .bot)
    (push E (push U (push T (push W fun _ => S)))) (by intro; simp only [sat,tagReflectS,push,Not])
  intro i ia
  apply Classical.byContradiction
  intro e
  obtain ⟨j,jB,m⟩ := H.2.1 B (fun v => v i ((hB i).mpr ⟨(hA i).mpr ia,e⟩))
  obtain ⟨jA,bad⟩ := (hB j).mp jB
  have ja := (hA j).mp jA
  apply bad
  exact tagStepReflect H hw ha tw lad ja vz flag k k' base (fun j' jj =>
    Classical.byContradiction fun no => m j' jj ((hB j').mpr ⟨(hA j').mpr (.inl (subOfLe ha ja j' jj)),no⟩))

end IU4102.Native
