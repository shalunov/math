import ICRoute
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k l n m f g p q u v t s U B A T C D H F R : V}

def routeWeight (z w g H F s i x a b : V) :=
  ∃ t, ride z w g H F s x i t ∧ reserve g H t a b
def routeTable (z w g H F s R : V) :=
  ∀ i x a b, N w i → (weight R i x a b ↔ routeWeight z w g H F s i x a b)

namespace ZF
variable (h : ZF z w) (P : Policy z w C m g H p q U B T D F s)
include h P

theorem routeTableExists : ∃ R, routeTable z w g H F s R := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨X,hX⟩ := h.product w C
  obtain ⟨Y,hY⟩ := h.product w w
  let M := fun u v => ∃ i x a b, op i x u ∧ op a b v ∧ routeWeight z w g H F s i x a b
  obtain ⟨R,_,pr⟩ := h.relSet X Y M (by fm)
  refine ⟨R,?_⟩
  intro i x a b ni
  constructor
  · rintro ⟨y,u,v,_,yx,o,o',uv⟩
    obtain ⟨j,z',c,d,o1,o2,t,r,rs⟩ := ((pr _ _).mp uv).2.2
    obtain ⟨ji,zy⟩ := opUnique o1 o
    obtain ⟨ca,db⟩ := opUnique o2 o'
    subst j; subst z'; subst c; subst d
    exact ⟨t,r.change yx,rs⟩
  · rintro ⟨t,r,rs⟩
    obtain ⟨y,yi,yx⟩ := h.trace x i
    obtain ⟨u,o⟩ := h.opExists i y
    obtain ⟨v,o'⟩ := h.opExists a b
    have xc := (P.rules.cantor _).mpr (yi.trans (h.natSub ni))
    have ab := (h.routeSafe P ni r rs).1
    exact ⟨y,u,v,yi,yx,o,o',(pr _ _).mpr ⟨(hX _).mpr ⟨i,y,ni,xc,o⟩,
      (hY _).mpr ⟨a,b,ab.1,ab.2.1,o'⟩,i,y,a,b,o,o',t,r.change yx.symm,rs⟩⟩

theorem routeCoherent (tab : routeTable z w g H F s R) : coherent w C R := by
  rintro i j x nj ij _ ⟨a,b,wt⟩
  obtain ⟨t,r,_⟩ := (tab _ _ _ _ nj).mp wt
  obtain ⟨u,ru,_⟩ := h.rideAt nj ij r
  have ni := h.natSub nj _ ij
  obtain ⟨x',y',a',b',st,_⟩ := h.routeValid P ni ru
  exact ⟨a',b',(tab _ _ _ _ ni).mpr ⟨u,ru,x',y',st⟩⟩

theorem secondFlow (tab : routeTable z w g H F s R) : flow h C m R := by
  refine ⟨h.routeCoherent P tab,?_⟩
  intro n x a b nn _ wt
  obtain ⟨t,r,rs⟩ := (tab _ _ _ _ nn).mp wt
  obtain ⟨ab,nz,sf⟩ := h.routeSafe P nn r rs
  let t' := Q.ofRat h ab
  refine ⟨t',rfl,rfl,(Q.positive _).mpr ((h.zeroLe ab.1).resolve_right nz),sf,?_⟩
  intro j u v nj sides
  have jn := h.nextMem nn nj
  obtain ⟨k,tk⟩ := P.pf.1.val (h.routeLocated P nn r).1
  obtain ⟨i,l,a',b',c,d,c',d',il,rt,ri,rl,_,cd,cd',price,pi,pl⟩ := P.pf.2 _ _ tk
  obtain ⟨ea,eb⟩ := reserveUnique P.co rt rs
  subst a'; subst b'
  let f := Q.ofRat h cd
  let g' := Q.ofRat h cd'
  refine ⟨f,g',(h.priceSpec t' f g').mp price,?_,?_⟩
  · by_cases ez : c = z
    · exact .inl (NN.ext ez)
    have edge' : edge z g H F z t i := ⟨k,i,l,tk,il,.inl ⟨rfl,rfl⟩,c,d,ri,ez⟩
    have ni := ((P.reg i).mp (pi ez).1).1
    exact .inr ((tab _ _ _ _ jn).mpr ⟨i,h.rideNext nn nj (r.change sides.2.2.1)
      ni (.inl ⟨sides.2.2.2.2.1,edge'⟩),ri⟩)
  · by_cases ez : c' = z
    · exact .inl (NN.ext ez)
    have edge' : edge z g H F w t l := ⟨k,i,l,tk,il,.inr ⟨h.wne,rfl⟩,c',d',rl,ez⟩
    have nl := ((P.reg l).mp (pl ez).1).1
    exact .inr ((tab _ _ _ _ jn).mpr ⟨l,h.rideNext nn nj (r.change sides.2.2.2.1)
      nl (.inr ⟨sides.2.2.2.2.2,edge'⟩),rl⟩)
end ZF
end IU842
