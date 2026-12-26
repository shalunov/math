import IU4102RelativeSuccessorBase
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def LegalRankSlot (L a I n R k : V) : Prop :=
  (∀ i, val I i n → ∃ t r, succ i t ∧ rel L a k r ∧ le t r) ∧
  ∀ m v, val R m v → v ∈ k

def legalRankSlotF (L a I n R k : Nat) : F :=
  both (.all (.imp (valF (I+1) 0 (n+1)) <|
    ex <| ex <| both (succF 2 1) <| both (relF (L+3) (a+3) (k+3) 0)
      (alt (.mem 1 0) (.eq 1 0)))) <|
    .all <| .all <| .imp (valF (R+2) 1 0) (.mem 0 (k+2))

theorem legalRankSlotS (s : Nat → V) (L a I n R k : Nat) :
    sat (legalRankSlotF L a I n R k) s ↔ LegalRankSlot (s L) (s a) (s I) (s n) (s R) (s k) := by
  simp only [legalRankSlotF,LegalRankSlot,andS,sat,valS,exS,succS,relS,orS,le,push]

def firstRankSlotF (w L a I n R k : Nat) : F :=
  both (.mem k w) <| both (legalRankSlotF L a I n R k) <|
    .all <| .imp (.mem 0 (k+1)) <| .imp (legalRankSlotF (L+1) (a+1) (I+1) (n+1) (R+1) 0) .bot

theorem firstRankSlotS (s : Nat → V) (w L a I n R k : Nat) :
    sat (firstRankSlotF w L a I n R k) s ↔
      firstOn (s w) (LegalRankSlot (s L) (s a) (s I) (s n) (s R)) (s k) := by
  simp only [firstRankSlotF,firstOn,andS,sat,legalRankSlotS,push,Not]

theorem topLadderAt (H : ZF V) {w a L : V} (ha : ord a) (la : lim a)
    (lad : ladder w a L) (_hw : omega w)
    (dom : ∀ n, LadderDomain L a n ↔ n ∈ w) :
    ∀ x, x ∈ a → ∃ n y, n ∈ w ∧ rel L a n y ∧ x ∈ y := by
  obtain ⟨f,af⟩ := total lad.1 (x := a) ⟨.inr rfl,la⟩
  have toRel (k y : V) : val f k y → rel L a k y := fun v => ⟨f,af,v⟩
  intro x xa
  rcases lad.2 a f af with id'|cof
  · obtain ⟨y,h⟩ := adjunction H x x
    have ya := succStaysInLimit H ha la xa h
    have yy := toRel y y (id'.2 y ya)
    exact ⟨y,y,(dom y).mp ⟨y,yy⟩,yy,(h x).mpr (.inr rfl)⟩
  · obtain ⟨n,y,ny,xy⟩ := cof.2.2 x xa
    exact ⟨n,y,(typed cof.1 ny).1,toRel n y ny,xy⟩

theorem legalRankSlotExists (H : ZF V) {w a L I n R : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (dom : ∀ n, LadderDomain L a n ↔ n ∈ w)
    (hI : maps I a w) (ii : inj I) (nw : n ∈ w) (hR : maps R n w) :
    ∃ k, k ∈ w ∧ LegalRankSlot L a I n R k := by
  have ow := omegaOrd H hw
  obtain ⟨z,zw,_⟩ := hw.1.1
  obtain ⟨b,bb⟩ := finiteMapBound H hw ow zw nw hR
  by_cases has : ∃ i, val I i n
  · obtain ⟨i,ni⟩ := has
    obtain ⟨t,st⟩ := adjunction H i i
    have ta := succStaysInLimit H ha la (typed hI ni).1 st
    obtain ⟨p,y,pw,py,ty⟩ := topLadderAt H ha la lad hw dom t ta
    obtain ⟨d,dw,bd,pd⟩ := upperPair H ow bb.1 pw
    obtain ⟨k,kw,dk⟩ := hw.1.2 d dw
    have bk : b ∈ k := (dk b).mpr (leSub H (ordMember ow bb.1) (ordMember ow dw) bd)
    have pk : p ∈ k := (dk p).mpr (leSub H (ordMember ow pw) (ordMember ow dw) pd)
    obtain ⟨r,kr⟩ := (dom k).mpr kw
    have yr := ladderStrict lad kr py pk
    have ra := ladderRankBelow lad kr
    refine ⟨k,kw,⟨?_,?_⟩⟩
    · intro j jn
      have e := ii j i n jn ni
      subst j
      exact ⟨t,r,st,kr,.inl ((ordMember ha ra).1 y yr t ty)⟩
    · intro m v mv
      exact (bb.2 m v (typed hR mv).1 mv).elim (fun h => (ordMember ow kw).1 b bk v h)
        (fun h => h.symm ▸ bk)
  · obtain ⟨k,kw,s⟩ := hw.1.2 b bb.1
    have bk := (s b).mpr (.inr rfl)
    exact ⟨k,kw,⟨fun i h => (has ⟨i,h⟩).elim,fun m v mv =>
      (bb.2 m v (typed hR mv).1 mv).elim (fun e => (ordMember ow kw).1 b bk v e)
        (fun e => e.symm ▸ bk)⟩⟩

/-- Assign every old rank r to a different physical index of the actual
top limit ladder, at a coordinate of rank at least r+1. Gaps need no
choices of ordinal/quotient representatives. -/
theorem actualLimitRankPacking (H : ZF V) {w a L I : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (dom : ∀ n, LadderDomain L a n ↔ n ∈ w) (hI : maps I a w) (ii : inj I) :
    ∃ K, maps K w w ∧ inj K ∧
      ∀ i n k, val I i n → val K n k → ∃ t r, succ i t ∧ rel L a k r ∧ le t r := by
  have ow := omegaOrd H hw
  have fn : stepFn (fun n R k => firstOn w (LegalRankSlot L a I n R) k) w w := by
    intro n nw R hR
    obtain ⟨k,hk⟩ := firstExists H ow (LegalRankSlot L a I n R)
      (legalRankSlotF 1 2 3 4 5 0) (push L (push a (push I (push n fun _ => R))))
      (by intro; simp only [legalRankSlotS,push]) (legalRankSlotExists H hw ha la lad dom hI ii nw hR)
    exact ⟨k,hk.1,fun q _ => ⟨fun h => firstUnique H ow h hk,fun e => e.symm ▸ hk⟩⟩
  obtain ⟨K,hK,rec⟩ := play H ow _ (firstRankSlotF 3 4 5 6 2 1 0)
    (push w (push L (push a fun _ => I))) (by intros; simp only [firstRankSlotS,push]) fn
  have strict (n m x y : V) (nx : val K n x) (my : val K m y) (nm : n ∈ m) : x ∈ y := by
    obtain ⟨R,r⟩ := pastExists H K m
    exact (rec m (typed hK my).1 R r y my).2.1.2 n x ((valPast r).mpr ⟨nm,nx⟩)
  refine ⟨K,hK,?_,?_⟩
  · intro n m x nx mx
    rcases comparable H ow (typed hK nx).1 (typed hK mx).1 with (p|p)|p
    · exact (noSelfMem H x (strict n m x x nx mx p)).elim
    · exact p
    · exact (noSelfMem H x (strict m n x x mx nx p)).elim
  · intro i n k inn nk
    obtain ⟨R,r⟩ := pastExists H K n
    exact (rec n (typed hK nk).1 R r k nk).2.1.1 i inn

end IU4102.Native
