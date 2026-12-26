import IU4102RankReaders
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LadderDomain (L i k : V) : Prop := ∃ j, rel L i k j

def LimitCode (L C i x : V) : Prop :=
  fam x (LadderDomain L i) ∧
  ∀ k j y, rel L i k j → val x k y → row C j y

theorem limitDiagramRow {w a L C E Q i : V} (t : tower w a L C E Q)
    (ia : le i a) (limi : lim i) : ∀ x, row C i x ↔ LimitCode L C i x := by
  intro x
  refine ((t.2.2.2 i ia).1 x).trans ⟨?_,fun h => .inr (.inr ⟨limi,h⟩)⟩
  rintro (h|⟨j,h,_⟩|h)
  · exact (limi.1 h.1).elim
  · exact (limi.2 ⟨j,h⟩).elim
  · exact h.2

theorem ladderRankBelow {w a L i k j : V} (lad : ladder w a L)
    (h : rel L i k j) : j ∈ i := by
  obtain ⟨p,hp,hj⟩ := h
  rcases lad.2 i p hp with h|h
  · exact (typed h.1 hj).2
  · exact (typed h.1 hj).2

theorem ladderRankUnique {w a L i k j j' : V} (lad : ladder w a L)
    (h : rel L i k j) (h' : rel L i k j') : j = j' := by
  obtain ⟨p,hp,hj⟩ := h
  obtain ⟨q,hq,hj'⟩ := h'
  have e := unique lad.1 hq hp
  subst q
  rcases lad.2 i p hp with h|h
  · exact unique h.1 hj hj'
  · exact unique h.1 hj hj'

theorem rankReadReflect (H : ZF V) {w a L C E Q j x y U T : V}
    (t : tower w a L C E Q) (ja : le j a) (lad : ladder w a L) (oa : ord a)
    (h : RankRead C E j x U) (k : RankRead C E j y T) :
    U = T ↔ rel E j x y := by
  by_cases z : void j
  · have e : U = x := h.2.elim And.right (fun p => (p.1 z).elim)
    have f : T = y := k.2.elim And.right (fun p => (p.1 z).elim)
    rw [e,f]
    exact (show x = y ↔ row C j x ∧ row C j y ∧ x = y from
      ⟨fun l => ⟨h.1,k.1,l⟩,fun l => l.2.2⟩).trans (rankZeroEquality H t ja z).symm
  · have hU : ∀ v, v ∈ U ↔ row C j v ∧ rel E j x v :=
      h.2.elim (fun p => (z p.1).elim) And.right
    have kT : ∀ v, v ∈ T ↔ row C j v ∧ rel E j y v :=
      k.2.elim (fun p => (z p.1).elim) And.right
    have e := towerEquiv H t lad oa ja
    constructor
    · rintro rfl
      exact ((hU y).mp ((kT y).mpr ⟨k.1,e.1 y k.1⟩)).2
    · intro xy
      exact ext H fun v => (hU v).trans
        ((and_congr_right fun _ => ⟨e.2.2 y x v (e.2.1 x y xy),e.2.2 x y v xy⟩).trans (kT v).symm)

def LimitRead (L F i x k U : V) : Prop :=
  ∃ j y, rel L i k j ∧ val x k y ∧ rel F j y U

def limitReadF (L F i x k U : Nat) : IU4102.F :=
  ex (ex (both (relF (L+2) (i+2) (k+2) 1)
    (both (valF (x+2) (k+2) 0) (relF (F+2) 1 0 (U+2)))))

theorem limitReadS (s : Nat → V) (L F i x k U : Nat) :
    sat (limitReadF L F i x k U) s ↔ LimitRead (s L) (s F) (s i) (s x) (s k) (s U) := by
  simp only [limitReadF,LimitRead,exS,andS,relS,valS,push]

def LimitValueGraph (L F i x g : V) : Prop :=
  ∀ p, p ∈ g ↔ ∃ k U, pair p k U ∧ LimitRead L F i x k U

def limitValueGraphF (L F i x g : Nat) : IU4102.F :=
  .all (iffF (.mem 0 (g+1))
    (ex (ex (both (pairF 2 1 0) (limitReadF (L+3) (F+3) (i+3) (x+3) 1 0)))))

theorem limitValueGraphS (s : Nat → V) (L F i x g : Nat) :
    sat (limitValueGraphF L F i x g) s ↔ LimitValueGraph (s L) (s F) (s i) (s x) (s g) := by
  simp only [limitValueGraphF,LimitValueGraph,sat,iffS,exS,andS,pairS,limitReadS,push]

theorem limitValueExists (H : ZF V) {w a L C E i x F : V}
    (oa : ord a) (ia : le i a) (lad : ladder w a L)
    (fF : fam F (fun j => le j a))
    (rF : ∀ j q, val F j q ↔ le j a ∧ RankReader C E j q)
    (doms : ∀ j, le j a → internal (row C j))
    (hx : LimitCode L C i x) :
    ∃ g, ∀ g', LimitValueGraph L F i x g' ↔ g' = g := by
  obtain ⟨g,hg,eg⟩ := makeGraph (A := LadderDomain L i) (B := fun _ => True)
    H (graphDomain H hx.1) (LimitRead L F i x)
    (ex (both (pairF 1 2 0) (limitReadF 3 4 5 6 2 0)))
    (push L (push F (push i fun _ => x)))
    (by intros; simp only [exS,andS,pairS,limitReadS,push])
    (fun _ _ _ _ => trivial) (by
      intro k hk
      obtain ⟨j,hj⟩ := hk
      obtain ⟨y,hy⟩ := total hx.1 (show LadderDomain L i k from ⟨j,hj⟩)
      have ja : le j a := .inl (subOfLe oa ia j (ladderRankBelow lad hj))
      obtain ⟨U,eU⟩ := rankReadExists H (E := E) (doms j ja) (hx.2 k j y hj hy)
      refine ⟨U,fun T => ⟨?_,?_⟩⟩
      · rintro ⟨j',y',j'k,y'k,hT⟩
        have ej := ladderRankUnique lad j'k hj
        have ey := unique hx.1 y'k hy
        subst j'
        subst y'
        exact (eU T).mp ((rankFamilyValue H fF rF ja).mp hT)
      · intro e
        exact ⟨j,y,hj,hy,(rankFamilyValue H fF rF ja).mpr ((eU T).mpr e)⟩)
  have e : LimitValueGraph L F i x g := by
    intro p
    constructor
    · intro hp
      obtain ⟨k,U,_,_,h⟩ := hg.1 p hp
      exact ⟨k,U,h,((eg k U).mp ⟨p,hp,h⟩).2⟩
    · rintro ⟨k,U,h,j,y,hj,hy,hU⟩
      obtain ⟨r,hr,k'⟩ := (eg k U).mpr ⟨⟨j,hj⟩,j,y,hj,hy,hU⟩
      exact (pairEq H k' h) ▸ hr
  exact ⟨g,fun u => ⟨fun h => ext H fun p => (h p).trans (e p).symm,fun h => h.symm ▸ e⟩⟩

theorem limitValueReadback (H : ZF V) {L F i x g k U : V}
    (e : LimitValueGraph L F i x g) : val g k U ↔ LimitRead L F i x k U := by
  constructor
  · rintro ⟨p,hp,kp⟩
    obtain ⟨k',U',h,h'⟩ := (e p).mp hp
    obtain ⟨rfl,rfl⟩ := pairInj kp h
    exact h'
  · intro h
    obtain ⟨p,hp⟩ := pairExists H k U
    exact ⟨p,(e p).mpr ⟨k,U,hp,h⟩,hp⟩

/-- All actual limit components are read through the unique rank-value bank.
The identity-ladder case retains the literal zero-stage real. No representatives
of the component classes are chosen to construct a value graph. -/
theorem limitValueExact (H : ZF V) {w a L C E Q i x y F g h : V}
    (t : tower w a L C E Q) (oa : ord a) (ia : le i a) (limi : lim i)
    (lad : ladder w a L) (fF : fam F (fun j => le j a))
    (rF : ∀ j q, val F j q ↔ le j a ∧ RankReader C E j q)
    (ex' : row C i x) (ey : row C i y)
    (exg : LimitValueGraph L F i x g) (eyh : LimitValueGraph L F i y h) :
    rel E i x y ↔ g = h := by
  have cx := (limitDiagramRow t ia limi x).mp ex'
  have cy := (limitDiagramRow t ia limi y).mp ey
  have doms (j : V) (ja : le j a) := rowSet t.1 ja
  have ja (k j : V) (l : rel L i k j) : le j a := .inl (subOfLe oa ia j (ladderRankBelow lad l))
  have compute (f b : V) (cf : LimitCode L C i f) (ef : LimitValueGraph L F i f b)
      (k j v : V) (l : rel L i k j) (hv : val f k v) :
      ∃ U, val b k U ∧ RankRead C E j v U := by
    obtain ⟨U,e⟩ := rankReadExists H (E := E) (doms j (ja k j l)) (cf.2 k j v l hv)
    have eU := (e U).mpr rfl
    exact ⟨U,(limitValueReadback H ef).mpr ⟨j,v,l,hv,(rankFamilyValue H fF rF (ja k j l)).mpr eU⟩,eU⟩
  have read (f b : V) (cf : LimitCode L C i f) (ef : LimitValueGraph L F i f b)
      (k j v U : V) (l : rel L i k j) (hv : val f k v) (hu : val b k U) :
      RankRead C E j v U := by
    obtain ⟨j',v',l',kv,hU⟩ := (limitValueReadback H ef).mp hu
    have ej := ladderRankUnique lad l' l
    have ev := unique cf.1 kv hv
    subst j'
    subst v'
    exact (rankFamilyValue H fF rF (ja k j l)).mp hU
  have toRead (k : rel E i x y) : ∀ n j v u,
      rel L i n j → val x n v → val y n u → rel E j v u := by
    rcases ((relSame H t ia).mp k).2.2 with p|⟨j,s,_⟩|p
    · exact (limi.1 p.1).elim
    · exact (limi.2 ⟨j,s⟩).elim
    · exact p.2
  constructor
  · intro k
    apply ext H
    intro p
    refine (exg p).trans (Iff.trans ?_ (eyh p).symm)
    constructor
    · rintro ⟨n,U,pp,j,v,l,hv,rU⟩
      obtain ⟨u,hu⟩ := total cy.1 (show LadderDomain L i n from ⟨j,l⟩)
      obtain ⟨T,_,rT⟩ := compute _ _ cy eyh n j u l hu
      have eq := (rankReadReflect H t (ja n j l) lad oa
        ((rankFamilyValue H fF rF (ja n j l)).mp rU) rT).mpr (toRead k n j v u l hv hu)
      exact ⟨n,U,pp,j,u,l,hu,(rankFamilyValue H fF rF (ja n j l)).mpr (eq.symm ▸ rT)⟩
    · rintro ⟨n,T,pp,j,u,l,hu,rT⟩
      obtain ⟨v,hv⟩ := total cx.1 (show LadderDomain L i n from ⟨j,l⟩)
      obtain ⟨U,_,rU⟩ := compute _ _ cx exg n j v l hv
      have eq := (rankReadReflect H t (ja n j l) lad oa rU
        ((rankFamilyValue H fF rF (ja n j l)).mp rT)).mpr (toRead k n j v u l hv hu)
      exact ⟨n,T,pp,j,v,l,hv,(rankFamilyValue H fF rF (ja n j l)).mpr (eq ▸ rU)⟩
  · intro e
    refine (relSame H t ia).mpr ⟨ex',ey,.inr (.inr ⟨limi,?_⟩)⟩
    intro n j v u l hv hu
    obtain ⟨U,hU,rU⟩ := compute _ _ cx exg n j v l hv
    have rT := read _ _ cy eyh n j u U l hu (e ▸ hU)
    exact (rankReadReflect H t (ja n j l) lad oa rU rT).mp rfl


def LimitValue (L C F i g : V) : Prop :=
  ∃ x, row C i x ∧ LimitValueGraph L F i x g

/-- The native tower's actual Q_i row at any modeled nonzero limit is
internally bijective to the dependent value graphs it attains. This
does not assert that every unsupported sequence of classes has a
simultaneously chosen code, or construct the addressed Polish diagram. -/
theorem limitQuotientValues (H : ZF V) {w a L C E Q i : V}
    (t : tower w a L C E Q) (lad : ladder w a L) (oa : ord a)
    (ia : le i a) (limi : lim i) :
    ∃ F q b, fam F (fun j => le j a) ∧
      (∀ j r, val F j r ↔ le j a ∧ RankReader C E j r) ∧
      graph q (row C i) (LimitValue L C F i) ∧
      (∀ x g, val q x g ↔ row C i x ∧ LimitValueGraph L F i x g) ∧
      graph b (row Q i) (LimitValue L C F i) ∧ inj b ∧ onto b (LimitValue L C F i) := by
  obtain ⟨F,fF,rF⟩ := rankReaderFamily H t
  obtain ⟨r,gr,sr,kr,_⟩ := quotientMap H t lad oa ia limi.1
  obtain ⟨q,gq,eq⟩ := makeGraph (A := row C i) (B := LimitValue L C F i)
    H (rowSet t.1 ia) (LimitValueGraph L F i)
    (ex (both (pairF 1 2 0) (limitValueGraphF 3 4 5 2 0)))
    (push L (push F fun _ => i))
    (by intros; simp only [exS,andS,pairS,limitValueGraphS,push])
    (fun x _ hx g => ⟨x,hx,g⟩)
    (fun x hx => limitValueExists H oa ia lad fF rF (fun _ h => rowSet t.1 h)
      ((limitDiagramRow t ia limi x).mp hx))
  have ker (x y : V) (hx : row C i x) (hy : row C i y) : kernel r x y ↔ kernel q x y := by
    obtain ⟨A,hA⟩ := total gq hx
    obtain ⟨B,hB⟩ := total gq hy
    exact (kr x y hx hy).trans ((limitValueExact H t oa ia limi lad fF rF hx hy
      ((eq x A).mp hA).2 ((eq y B).mp hB).2).trans (kerEq gq hA hB).symm)
  obtain ⟨b,gb,eb⟩ := descend H (rowSet t.2.2.1 ia) gr sr gq (by
    rintro x y ⟨u,xu,yu⟩
    exact (ker x y (typed gr xu).1 (typed gr yu).1).mp ⟨u,xu,yu⟩)
  refine ⟨F,q,b,fF,rF,gq,eq,gb,?_,?_⟩
  · intro u v A h k
    obtain ⟨x,xu,xA⟩ := (eb u A).mp h
    obtain ⟨y,yv,yA⟩ := (eb v A).mp k
    exact (kerEq gr xu yv).mp ((ker x y (typed gr xu).1 (typed gr yv).1).mpr ⟨A,xA,yA⟩)
  · rintro A ⟨x,hx,hA⟩
    obtain ⟨u,xu⟩ := total gr hx
    exact ⟨u,(eb u A).mpr ⟨x,xu,(eq x A).mpr ⟨hx,hA⟩⟩⟩

end IU4102.Native
