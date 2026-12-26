import IU4102AllocateLadders
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def AllocatedLadder (I J t f : V) : Prop :=
  ∃ n y, val I t n ∧ val J n y ∧ pair y t f

def allocatedLadderF (I J t f : Nat) : F :=
  ex (ex (both (valF (I+2) (t+2) 1) (both (valF (J+2) 1 0)
    (pairF 0 (t+2) (f+2)))))

theorem allocatedLadderS (s : Nat → V) (I J t f : Nat) :
    sat (allocatedLadderF I J t f) s ↔ AllocatedLadder (s I) (s J) (s t) (s f) := by
  simp only [allocatedLadderF,AllocatedLadder,exS,andS,valS,pairS,push]

theorem allocatedLadderUnique {I J t f f' : V} {A B W : V}
    (hI : maps I A W) (hJ : fam J (el B))
    (e : AllocatedLadder I J t f) (e' : AllocatedLadder I J t f') : f = f' := by
  obtain ⟨n,y,tn,ny,p⟩ := e
  obtain ⟨n',y',tn',ny',p'⟩ := e'
  have ee := unique hI tn' tn
  subst n'
  have ee := unique hJ ny' ny
  subst y'
  exact (pairInj p p').2

theorem increasingSlotInj (H : ZF V) {w t f : V} (hw : omega w) (h : IncreasingLadder w t f) :
    inj f := by
  intro k l y ky ly
  rcases comparable H (omegaOrd H hw) (typed h.maps ky).1 (typed h.maps ly).1 with (u|u)|u
  · exact (noSelfMem H y (h.strictly k l y y ky ly u)).elim
  · exact u
  · exact (noSelfMem H y (h.strictly l k y y ly ky u)).elim

/-- Allocate the disjoint strictly increasing limit schedules from one
internal ordinal index and one common cofinal reservoir. Each recorded
value carries the actual physical finite-trace avoidance proof. -/
theorem allocateSpacedLadders (H : ZF V) {w a B I S : V} (hw : omega w) (ha : ord a)
    (aB : succ a B) (hI : maps I B w) (ii : inj I)
    (unbounded : ∀ t, le t a → lim t → ∀ x, x ∈ t → ∃ y, y ∈ t ∧ y ∈ S ∧ x ∈ y) :
    ∃ L, ladder w a L ∧ SpacedLadders w a L ∧
      ∀ t n y, rel L t n y → y ∈ S := by
  obtain ⟨z,_,zz⟩ := hw.1.1
  have ow := omegaOrd H hw
  obtain ⟨J,hJ⟩ := internalFunctionalRecursion H ow
    (allocateTotal H hw ha aB hI ii zz unbounded) w (.inr rfl)
  have alloc (t : V) (ht : le t a ∧ lim t) : ∃ f, ∀ g, AllocatedLadder I J t g ↔ g = f := by
    obtain ⟨n,tn⟩ := total hI ((aB t).mpr ht.1)
    have nw := (typed hI tn).2
    obtain ⟨y,ny⟩ := total hJ.1 nw
    obtain ⟨R,_,ar⟩ := hJ.2 n y nw ny
    have nt : AtLimitIndex a I n t := ⟨ht.1,ht.2,tn⟩
    rcases (allocateProgramS w a I S z n R y).mp ar with ⟨_,u,f,nu,_,yp⟩|⟨s,_⟩
    · have e := ii u t n nu.2.2 tn
      subst u
      exact ⟨f,fun g => ⟨fun l => allocatedLadderUnique hI hJ.1 l ⟨n,y,tn,ny,yp⟩,
        fun e => ⟨n,y,tn,ny,e.symm ▸ yp⟩⟩⟩
    · exact (s.elim (fun no => no nw) (fun no => no ⟨t,nt⟩)).elim
  let dom := fun t : V => le t a ∧ lim t
  obtain ⟨D,d⟩ := sep H B lim (limF 0) (fun _ => z) (by intro; simp only [limS,push])
  have bD : ∀ t, t ∈ D ↔ dom t := fun t => (d t).trans (and_congr_left fun _ => aB t)
  obtain ⟨L,hL,eL⟩ := makeGraph (A := dom) (B := fun _ => True) H ⟨D,bD⟩
    (AllocatedLadder I J) (ex (both (pairF 1 2 0) (allocatedLadderF 3 4 2 0)))
    (push I fun _ => J) (by intros; simp only [exS,andS,pairS,allocatedLadderS,push])
    (fun _ _ _ _ => trivial) alloc
  have info (t f : V) (tf : val L t f) :
      ∃ n y R b, val I t n ∧ val J n y ∧ pair y t f ∧ past J n R ∧ BoundedTrace t R n b ∧
        IncreasingLadder w t f ∧ ∀ k x, val f k x → x ∈ S ∧ b ∈ x := by
    obtain ⟨_,n,y,tn,ny,p⟩ := (eL t f).mp tf
    obtain ⟨R,r,ar⟩ := hJ.2 n y (typed hJ.1 ny).1 ny
    have ⟨nt,fr,_⟩ := allocationEntry H hw ha aB hI ii zz
      ((allocateProgramS w a I S z n R y).mp ar) p
    obtain ⟨hi,b,bb,eb⟩ := freshAllocationCorrect H hw ha aB hI ii nt.1 nt.2.1 fr
    exact ⟨n,y,R,b,tn,ny,p,r,bb,hi,eb⟩
  have hd : ladder w a L :=
    ⟨hL,fun t f tf => by
      obtain ⟨_,_,_,_,_,_,_,_,_,hf⟩ := info t f tf
      exact .inr ⟨hf.1.maps,hf.1.strictly,hf.1.cofinal⟩⟩
  refine ⟨L,hd,⟨?_,?_⟩,?_⟩
  · intro t ta lt n
    obtain ⟨f,tf⟩ := total hL (x := t) ⟨.inl ta,lt⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,hf,_⟩ := info t f tf
    constructor
    · rintro ⟨y,g,tg,gy⟩
      exact (typed hf.maps ((unique hL tg tf) ▸ gy)).1
    · intro nw
      obtain ⟨y,ny⟩ := total hf.maps nw
      exact ⟨y,f,tf,ny⟩
  · intro t u k l x _ _ tx ux
    obtain ⟨f,tf,kx⟩ := tx
    obtain ⟨g,ug,lx⟩ := ux
    obtain ⟨n,y,R,b,tn,ny,p,r,hb,hf,eb⟩ := info t f tf
    obtain ⟨m,z',T,c,um,mz,q,s,hc,hg,ec⟩ := info u g ug
    rcases comparable H ow (typed hI tn).2 (typed hI um).2 with (nm|nm)|mn
    · have tr : StoredLadder T n t f := ⟨y,(valPast s).mpr ⟨nm,ny⟩,p⟩
      have xc := hc.2 n t f k x nm tr kx (typed hg.maps lx).2
      have cx := (ec l x lx).2
      exact (xc.elim (fun h => asymm H h cx) (fun e => noSelfMem H x (e.symm ▸ cx))).elim
    · subst m
      have tu := ii t u n tn um
      subst u
      have fg := unique hL ug tf
      subst g
      exact ⟨rfl,increasingSlotInj H hw hf k l x kx lx⟩
    · have tr : StoredLadder R m u g := ⟨z',(valPast r).mpr ⟨mn,mz⟩,q⟩
      have xb := hb.2 m u g l x mn tr lx (typed hf.maps kx).2
      have bx := (eb k x kx).2
      exact (xb.elim (fun h => asymm H h bx) (fun e => noSelfMem H x (e.symm ▸ bx))).elim
  · rintro t n y ⟨f,tf,ny⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ef⟩ := info t f tf
    exact (ef n y ny).1

def PlusIndex (a z I x y : V) : Prop :=
  (x = a ∧ y = z) ∨ (x ∈ a ∧ ∃ k, val I x k ∧ succ k y)

def plusIndexF (a z I x y : Nat) : F :=
  alt (both (.eq x a) (.eq y z)) (both (.mem x a)
    (ex (both (valF (I+1) (x+1) 0) (succF 0 (y+1)))))

theorem plusIndexS (s : Nat → V) (a z I x y : Nat) :
    sat (plusIndexF a z I x y) s ↔ PlusIndex (s a) (s z) (s I) (s x) (s y) := by
  simp only [plusIndexF,PlusIndex,orS,andS,sat,exS,valS,succS,push]

theorem addTopIndex (H : ZF V) {w a B : V} (hw : omega w) (aB : succ a B) :
    emb (el a) (el w) → emb (el B) (el w) := by
  rintro ⟨I,hI,ii⟩
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨g,hg,eg⟩ := makeGraph (A := el B) (B := el w) H ⟨B,fun _ => Iff.rfl⟩
    (PlusIndex a z I) (ex (both (pairF 1 2 0) (plusIndexF 3 4 5 2 0)))
    (push a (push z fun _ => I)) (by intros; simp only [exS,andS,pairS,plusIndexS,push])
    (by
      rintro x y _ (⟨_,e⟩|⟨_,k,xk,sy⟩)
      · exact e.symm ▸ zw
      · obtain ⟨k',kw,sk⟩ := hw.1.2 k (typed hI xk).2
        exact (succEq H sk sy) ▸ kw)
    (by
      intro x xB
      rcases (aB x).mp xB with xa|xa
      · obtain ⟨k,xk⟩ := total hI xa
        obtain ⟨y,_,sy⟩ := hw.1.2 k (typed hI xk).2
        refine ⟨y,fun r => ⟨?_,fun e => .inr ⟨xa,k,xk,e.symm ▸ sy⟩⟩⟩
        rintro (⟨e,_⟩|⟨_,k',xk',s⟩)
        · exact (noSelfMem H a (e ▸ xa)).elim
        · exact succEq H ((unique hI xk' xk) ▸ s) sy
      · subst x
        exact ⟨z,fun r => ⟨fun s => s.elim And.right
          (fun h => (noSelfMem H a h.1).elim),fun e => .inl ⟨rfl,e⟩⟩⟩)
  refine ⟨g,hg,?_⟩
  intro x y v xv yv
  rcases ((eg x v).mp xv).2 with ⟨xa,vz⟩|⟨_,k,xk,kv⟩ <;>
    rcases ((eg y v).mp yv).2 with ⟨ya,vz'⟩|⟨_,l,yl,lv⟩
  · exact xa.trans ya.symm
  · exact (zz l (vz ▸ (lv l).mpr (.inr rfl))).elim
  · exact (zz k (vz' ▸ (kv k).mpr (.inr rfl))).elim
  · exact ii x y k xk ((succUniq H lv kv) ▸ yl)

theorem actualSpacedLadders (H : ZF V) {w a : V}
    (hw : omega w) (ha : ord a) (cnt : emb (el a) (el w)) :
    ∃ L, ladder w a L ∧ SpacedLadders w a L ∧ ∃ z, z ∈ w ∧ void z ∧
      ∀ t n y, rel L t n y → TripleRank w a z y := by
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨B,aB⟩ := adjunction H a a
  obtain ⟨I,hI,ii⟩ := addTopIndex H hw aB cnt
  obtain ⟨S,eS⟩ := sep H a (TripleRank w a z) (tripleRankF 1 2 3 0)
    (push w (push a fun _ => z)) (by intro; simp only [tripleRankS,push])
  obtain ⟨L,l,sl,rl⟩ := allocateSpacedLadders H hw ha aB hI ii (S := S) (by
    intro t ta lt x xt
    obtain ⟨y,yt,ty,xy⟩ := tripleRanksUnbounded H hw ha zw zz ta lt x xt
    exact ⟨y,yt,(eS y).mpr ⟨subOfLe ha ta y yt,ty⟩,xy⟩)
  exact ⟨L,l,sl,z,zw,zz,fun t n y h => ((eS y).mp (rl t n y h)).2⟩

end IU4102.Native
