import IU4102LeastSlot
import IU4102OccupiedBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CanonicalLimit (L i b A R y : V) : Prop :=
  ∃ k j d x J, FirstHighSlot L i b k ∧ rel L i k j ∧
    InheritedCode L i A d ∧ val R j x ∧ two J k k ∧ Edits y d J x

def canonicalLimitF (L i b A R y : Nat) : F :=
  ex (ex (ex (ex (ex (
    both (firstHighSlotF (L+5) (i+5) (b+5) 4) <|
    both (relF (L+5) (i+5) 4 3) <|
    both (inheritedCodeF (L+5) (i+5) (A+5) 2) <|
    both (valF (R+5) 3 1) <|
    both (twoF 0 4 4) <|
    .all (iffF (.mem 0 (y+6)) (editF 0 3 1 2)))))))

theorem canonicalLimitS (s : Nat → V) (L i b A R y : Nat) :
    sat (canonicalLimitF L i b A R y) s ↔
      CanonicalLimit (s L) (s i) (s b) (s A) (s R) (s y) := by
  simp only [canonicalLimitF,CanonicalLimit,exS,andS,firstHighSlotS,relS,inheritedCodeS,
    valS,twoS,sat,iffS,Edits,editS,push]

theorem inheritedBefore (H : ZF V) {w a L i A : V} (ha : ord a)
    (lad : ladder w a L) (ia : le i a) (li : lim i)
    (hA : fam A (fun j => le j a)) :
    ∃ d, fam d (LadderDomain L i) ∧ InheritedCode L i A d := by
  obtain ⟨P,p⟩ := pastExists H A i
  have ji (j : V) (j' : j ∈ i) : le j a := .inl (subOfLe ha ia j j')
  have pp : fam P (el i) := by
    refine ⟨?_,?_⟩
    · intro u hu
      obtain ⟨_,j,h,y,e⟩ := (p u).mp hu
      exact ⟨j,y,h,trivial,e⟩
    · intro j h
      obtain ⟨y,jy⟩ := total hA (ji j h)
      exact ⟨y,fun u => valPast p |>.trans ((and_iff_right h).trans
        ⟨fun k => unique hA k jy,fun e => e.symm ▸ jy⟩)⟩
  obtain ⟨d,hd⟩ := inheritedCodeExists H lad ia li pp
  have dd := (hd d).mpr rfl
  have raw (k x : V) : InheritedRead L i P k x ↔ InheritedRead L i A k x :=
    ⟨fun ⟨j,h,k'⟩ => ⟨j,h,((valPast p).mp k').2⟩,
     fun ⟨j,h,k'⟩ => ⟨j,h,(valPast p).mpr ⟨ladderRankBelow lad h,k'⟩⟩⟩
  refine ⟨d,⟨?_,?_⟩,?_⟩
  · intro u hu
    obtain ⟨n,y,e,j,nj,_⟩ := (dd u).mp hu
    exact ⟨n,y,⟨j,nj⟩,trivial,e⟩
  · rintro n ⟨j,nj⟩
    obtain ⟨y,jy⟩ := total pp (ladderRankBelow lad nj)
    refine ⟨y,fun _ => (inheritedCodeValue H dd).trans ⟨?_,fun e => ⟨j,nj,e.symm ▸ jy⟩⟩⟩
    rintro ⟨k,nk,ky⟩
    have eq := ladderRankUnique lad nk nj
    subst k
    exact unique pp ky jy
  · intro u
    exact (dd u).trans ⟨fun ⟨n,y,p',r⟩ => ⟨n,y,p',(raw n y).mp r⟩,
      fun ⟨n,y,p',r⟩ => ⟨n,y,p',(raw n y).mpr r⟩⟩

theorem canonicalLimitExists (H : ZF V) {w a L i b A R : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (ia : le i a)
    (li : lim i) (bi : b ∈ i) (hA : fam A (fun j => le j a)) (hR : fam R (el i)) :
    ∃ y, ∀ z, CanonicalLimit L i b A R z ↔ z = y := by
  obtain ⟨k,ek⟩ := leastHighSlot H hw ha lad ia li bi
  have hk := (ek k).mpr rfl
  obtain ⟨j,kj,_⟩ := hk.1
  obtain ⟨x,jx⟩ := total hR (ladderRankBelow lad kj)
  obtain ⟨d,gd,hd⟩ := inheritedBefore H ha lad ia li hA
  obtain ⟨J,hJ⟩ := H.2.2.2.1 k k
  obtain ⟨y,hy,_⟩ := editsExist H gd J x
  refine ⟨y,fun z => ⟨?_,fun e => e.symm ▸ ⟨k,j,d,x,J,hk,kj,hd,jx,hJ,hy⟩⟩⟩
  rintro ⟨q,l,d',x',K,hq,ql,hd',lx,hK,hz⟩
  have qk := (ek q).mp hq
  subst q
  have lj := ladderRankUnique lad ql kj
  subst l
  have e := unique hR lx jx
  subst x'
  have dd := ext H fun p => (hd' p).trans (hd p).symm
  subst d'
  have KJ := ext H fun p => (hK p).trans (hJ p).symm
  subst K
  exact ext H fun p => (hz p).trans (hy p).symm

theorem editedAt {y d J k x v : V} (hJ : two J k k)
    (e : Edits y d J x) (vv : val y k v) : v = x := by
  obtain ⟨_,_,h|h⟩ := editsVal e vv
  · exact h.2
  · exact (h.1 ((hJ k).mpr (.inl rfl))).elim

theorem editedAway {y d J k l x v : V} (hJ : two J k k)
    (lk : l ≠ k) (e : Edits y d J x) (vv : val y l v) : val d l v := by
  obtain ⟨_,vu,h|h⟩ := editsVal e vv
  · exact (lk (((hJ l).mp h.1).elim id id)).elim
  · exact h.2.symm ▸ vu

theorem canonicalLimitCode (H : ZF V) {w a L C E Q i b A R y : V}
    (_hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (ia : le i a) (li : lim i) (_bi : b ∈ i) (hA : fam A (fun j => le j a))
    (typeA : ∀ j z, val A j z → row C j z)
    (old : ∀ j x, j ∈ i → le b j → val R j x → row C j x)
    (h : CanonicalLimit L i b A R y) : row C i y := by
  obtain ⟨k,j,d,x,J,hk,kj,hd,jx,hJ,hy⟩ := h
  have bk : le b j := by
    obtain ⟨l,kl,bl⟩ := hk.1
    exact (ladderRankUnique lad kl kj) ▸ bl
  obtain ⟨d',gd',hd'⟩ := inheritedBefore H ha lad ia li hA
  have e := ext H fun p => (hd' p).trans (hd p).symm
  subst d'
  obtain ⟨v,hv,gv⟩ := editsExist H gd' J x
  have e' := ext H fun p => (hv p).trans (hy p).symm
  subst v
  refine (limitDiagramRow t ia li y).mpr ⟨gv,?_⟩
  intro l r u lr lu
  by_cases el : l = k
  · subst l
    have e := ladderRankUnique lad lr kj
    subst r
    exact (editedAt hJ hy lu).symm ▸ old j x (ladderRankBelow lad kj) bk jx
  · obtain ⟨r',h',rv⟩ := (inheritedCodeValue H hd).mp (editedAway hJ el hy lu)
    exact (ladderRankUnique lad h' lr) ▸ typeA r' u rv

theorem canonicalLimitReflect (H : ZF V) {w a L C E Q i b A R S y z : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (t : tower w a L C E Q)
    (ia : le i a) (li : lim i) (bi : b ∈ i) (hA : fam A (fun j => le j a))
    (typeA : ∀ j v, val A j v → row C j v)
    (cy : row C i y) (cz : row C i z)
    (y' : CanonicalLimit L i b A R y) (z' : CanonicalLimit L i b A S z)
    (hR : fam R (el i)) (hS : fam S (el i)) :
    rel E i y z ↔ ∃ k j u v, FirstHighSlot L i b k ∧ rel L i k j ∧
      val R j u ∧ val S j v ∧ rel E j u v := by
  obtain ⟨k,j,d,u,J,hk,kj,hd,ru,hJ,hy⟩ := y'
  obtain ⟨l,r,d',v,K,hl,lr,hd',sv,hK,hz⟩ := z'
  obtain ⟨k',ek⟩ := leastHighSlot H hw ha lad ia li bi
  have lk := ((ek l).mp hl).trans ((ek k).mp hk).symm
  subst l
  have rj := ladderRankUnique lad lr kj
  subst r
  have dd := ext H fun p => (hd' p).trans (hd p).symm
  subst d'
  constructor
  · intro e
    have e' := ((relSame H t ia).mp e).2.2
    rcases e' with h | ⟨j',s,_,_⟩ | ⟨_,h⟩
    · exact (li.1 h.1).elim
    · exact (li.2 ⟨j',s⟩).elim
    · obtain ⟨p,yp⟩ := total ((limitDiagramRow t ia li y).mp cy).1
        (show LadderDomain L i k from ⟨j,kj⟩)
      obtain ⟨q,zq⟩ := total ((limitDiagramRow t ia li z).mp cz).1
        (show LadderDomain L i k from ⟨j,kj⟩)
      exact ⟨k,j,u,v,hk,kj,ru,sv,editedAt hJ hy yp ▸ editedAt hK hz zq ▸
        h k j p q kj yp zq⟩
  · rintro ⟨k'',j'',u',v',hk'',kj'',ru',sv',uv⟩
    have kk := ((ek k'').mp hk'').trans ((ek k).mp hk).symm
    subst k''
    have jj := ladderRankUnique lad kj'' kj
    subst j''
    refine (relSame H t ia).mpr ⟨cy,cz,.inr (.inr ⟨li,?_⟩)⟩
    intro p q s e pq ys ze
    by_cases eq : p = k
    · subst p
      have qj := ladderRankUnique lad pq kj
      subst q
      have sameY := editedAt hJ hy ys
      have sameZ := editedAt hK hz ze
      exact sameY.symm ▸ sameZ.symm ▸ (unique hR ru' ru) ▸ (unique hS sv' sv) ▸ uv
    · obtain ⟨j',pj',js⟩ := (inheritedCodeValue H hd).mp (editedAway hJ eq hy ys)
      obtain ⟨l',pl',le'⟩ := (inheritedCodeValue H hd).mp (editedAway hK eq hz ze)
      have jq := ladderRankUnique lad pj' pq
      have lq := ladderRankUnique lad pl' pq
      subst j'; subst l'
      have se := unique hA js le'
      subst e
      exact (towerEquiv H t lad ha (.inl (subOfLe ha ia q (ladderRankBelow lad pq)))).1 s
        (typeA q s js)

end IU4102.Native
