import IU4102RawCoordinateTests
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def CoordinateRead (I S z u v t j i k n m : V) : Prop :=
  ∃ q h b, succ q j ∧ val S h q ∧
    val h z b ∧ val I i b ∧ val h u k ∧ val h v n ∧ val h t m

def coordinateReadF (I S z u v t j i k n m : Nat) : F :=
  ex <| ex <| ex <| both (succF 2 (j+3)) <| both (valF (S+3) 1 2) <|
    both (valF 1 (z+3) 0) <| both (valF (I+3) (i+3) 0) <|
    both (valF 1 (u+3) (k+3)) <| both (valF 1 (v+3) (n+3)) (valF 1 (t+3) (m+3))

theorem coordinateReadS (s : Nat → V) (I S z u v t j i k n m : Nat) :
    sat (coordinateReadF I S z u v t j i k n m) s ↔ CoordinateRead
      (s I) (s S) (s z) (s u) (s v) (s t) (s j) (s i) (s k) (s n) (s m) := by
  simp only [coordinateReadF,CoordinateRead,exS,andS,succS,valS,push]

theorem appendRead (H : ZF V) {P k y Q r l : V} (h : appendAt P k y Q) :
    val Q r l ↔ val P r l ∨ (r = k ∧ l = y) := by
  constructor
  · rintro ⟨c,hc,cp⟩
    exact ((h c).mp hc).elim (fun e => .inl ⟨c,e,cp⟩)
      (fun e => .inr (pairInj cp e))
  · rintro (⟨c,hc,cp⟩|⟨rfl,rfl⟩)
    · exact ⟨c,(h c).mpr (.inl hc),cp⟩
    · obtain ⟨c,cp⟩ := pairExists H _ _
      exact ⟨c,(h c).mpr (.inr cp),cp⟩

theorem finiteTuple (H : ZF V) {w z u v t l b k n m : V} (zz : void z)
    (zu : succ z u) (uv : succ u v) (vt : succ v t) (tl : succ t l)
    (bw : b ∈ w) (kw : k ∈ w) (nw : n ∈ w) (mw : m ∈ w) :
    ∃ h, maps h l w ∧ val h z b ∧ val h u k ∧ val h v n ∧ val h t m := by
  have nil : maps z z w := ⟨fun c hc => (zz c hc).elim,fun x xz => (zz x xz).elim⟩
  obtain ⟨f',e1⟩ := appendExists H z z b
  obtain ⟨f'',e2⟩ := appendExists H f' u k
  obtain ⟨f''',e3⟩ := appendExists H f'' v n
  obtain ⟨h,e4⟩ := appendExists H f''' t m
  exact ⟨h,appendMaps H (appendMaps H (appendMaps H (appendMaps H nil zu bw e1) uv kw e2) vt nw e3) tl mw e4,
    (appendRead H e4).mpr (.inl ((appendRead H e3).mpr (.inl ((appendRead H e2).mpr
      (.inl ((appendRead H e1).mpr (.inr ⟨rfl,rfl⟩))))))),
    (appendRead H e4).mpr (.inl ((appendRead H e3).mpr (.inl ((appendRead H e2).mpr (.inr ⟨rfl,rfl⟩))))),
    (appendRead H e4).mpr (.inl ((appendRead H e3).mpr (.inr ⟨rfl,rfl⟩))),
    (appendRead H e4).mpr (.inr ⟨rfl,rfl⟩)⟩

/-- A genuine countable cylinder index for a × ω × ω × ω. Every tuple is
read from one actual length-four word, and natural zero is reserved for X. -/
structure CoordinatePlan (w a I S z u v t : V) : Prop where
  root : z ∈ w ∧ void z
  unique : ∀ j i k n m i' k' n' m',
    CoordinateRead I S z u v t j i k n m → CoordinateRead I S z u v t j i' k' n' m' →
      i = i' ∧ k = k' ∧ n = n' ∧ m = m'
  onto : ∀ i k n m, i ∈ a → k ∈ w → n ∈ w → m ∈ w →
    ∃ j, j ∈ w ∧ CoordinateRead I S z u v t j i k n m

theorem actualCoordinatePlan (H : ZF V) {w a : V} (hw : omega w) (ad : AD w)
    (cnt : emb (el a) (el w)) : ∃ I S z u v t, CoordinatePlan w a I S z u v t := by
  obtain ⟨I,hI,ii⟩ := cnt
  obtain ⟨J,hJ,ij⟩ := historyIndex H hw ad
  obtain ⟨z,zw,zz⟩ := hw.1.1
  obtain ⟨u,uw,zu⟩ := hw.1.2 z zw
  obtain ⟨v,vw,uv⟩ := hw.1.2 u uw
  obtain ⟨t,tw,vt⟩ := hw.1.2 v vw
  obtain ⟨l,lw,tl⟩ := hw.1.2 t tw
  obtain ⟨S,hS,is,_,_⟩ := canonicalWordSlotsExists H lw
    (fun vz => vz t ((tl t).mpr (.inr rfl))) hJ ij
  refine ⟨I,S,z,u,v,t,⟨zw,zz⟩,?_,?_⟩
  · intro j i k n m i' k' n' m' left right
    obtain ⟨q,h,b,sj,hs,hb,ib,hk,hn,hm⟩ := left
    obtain ⟨q',h',b',sj',hs',hb',ib',hk',hn',hm'⟩ := right
    have eq := succUniq H sj' sj
    subst q'
    have eh := is h' h q hs' hs
    subst h'
    have f := (typed hS hs).1
    have eb := unique f hb' hb
    subst b'
    exact ⟨ii i i' b ib ib',unique f hk hk',unique f hn hn',unique f hm hm'⟩
  · intro i k n m ia kw nw mw
    obtain ⟨b,ib⟩ := total hI ia
    obtain ⟨h,gh,hb,hk,hn,hm⟩ := finiteTuple H zz zu uv vt tl (typed hI ib).2 kw nw mw
    obtain ⟨q,hq⟩ := total hS gh
    obtain ⟨j,jw,sj⟩ := hw.1.2 q (typed hS hq).2
    exact ⟨j,jw,q,h,b,sj,hq,hb,ib,hk,hn,hm⟩

end IU4102.Native
