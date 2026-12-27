import IU4102ObserverExchange
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w z J T s h h' h'' d i j k n m q x y v r p l u b D A U X E R a C g f t B Y Z F₀ θ I o : V}

/-- Product coordinates in a common natural stream. The chart is a
homeomorphism that preserves prefix lengths in both directions. -/
structure StreamProduct (w p q : V) : Prop where
  fst : graph p (RealStream w) (RealStream w)
  snd : graph q (RealStream w) (RealStream w)
  pair : ∀ x y, RealStream w x → RealStream w y → ∃ r, val p r x ∧ val q r y
  prefixEq : ∀ r s x y u v k, val p r x → val q r y → val p s u → val q s v → k ∈ w →
    (SameWord r s k ↔ SameWord x u k ∧ SameWord y v k)

theorem StreamProduct.uniquePair (H : ZF V) (hw : omega w) (a : StreamProduct w p q)
    (rx : val p r x) (ry : val q r y) (sx : val p s x) (sy : val q s y) : r = s := by
  have gr := (typed a.fst rx).1
  have gs := (typed a.fst sx).1
  apply graphValUnique H gr gs
  intro n v
  by_cases nw : n ∈ w
  · obtain ⟨k,kw,nk⟩ := hw.1.2 n nw
    exact (a.prefixEq r s x y x y k rx ry sx sy kw).mpr ⟨.refl _ _,.refl _ _⟩ n v (succMem nk)
  · exact ⟨fun h => (nw (typed gr h).1).elim,fun h => (nw (typed gs h).1).elim⟩

theorem StreamProduct.swap (a : StreamProduct w p q) : StreamProduct w q p :=
  ⟨a.snd,a.fst,fun x y gx gy => by
    obtain ⟨r,ry,rx⟩ := a.pair y x gy gx
    exact ⟨r,rx,ry⟩,fun r s x y u v k rx ry su sv kw =>
      (a.prefixEq r s y x v u k ry rx sv su kw).trans and_comm⟩

def FiberHit (p q D i h x : V) : Prop :=
  ∃ r y, val p r x ∧ val q r y ∧ sub h y ∧ row D i r

def fiberHitF (p q D i h x : Nat) : F :=
  ex (ex (both (valF (p+2) 1 (x+2)) (both (valF (q+2) 1 0)
    (both (subF (h+2) 0) (rowF (D+2) (i+2) 1)))))

theorem fiberHitS (s : Nat → V) (p q D i h x : Nat) :
    sat (fiberHitF p q D i h x) s ↔
      FiberHit (s p) (s q) (s D) (s i) (s h) (s x) := by
  simp only [fiberHitF,FiberHit,exS,andS,valS,subS,rowS,push]

theorem samePrefixSub (H : ZF V) (past' : past x k h) (same : SameWord x y k) : sub h y := by
  intro a ah
  obtain ⟨ax,n,nk,b,e⟩ := (past' a).mp ah
  obtain ⟨a',ay,e'⟩ := (same n b nk).mp ⟨a,ax,e⟩
  exact (pairEq H e' e) ▸ ay

theorem StreamProduct.hitOpen (a : StreamProduct w p q)
    (tests : RealTests w D) (hit : FiberHit p q D i h x) :
    ∃ l, l ∈ w ∧ ∀ u, maps u w w → SameWord x u l → FiberHit p q D i h u := by
  obtain ⟨r,y,rx,ry,hy,U,iU,rU⟩ := hit
  obtain ⟨l,lw,op⟩ := (typed tests iU).2.2.1 r rU
  refine ⟨l,lw,?_⟩
  intro u gu eq
  obtain ⟨s,su,sy⟩ := a.pair u y gu (typed a.snd ry).2
  have same := (a.prefixEq r s x y u y l rx ry su sy lw).mpr ⟨eq,.refl _ _⟩
  exact ⟨s,y,su,sy,hy,U,iU,op s (typed a.fst su).1 same⟩

theorem StreamProduct.hitDense (H : ZF V) (hw : omega w) (a : StreamProduct w p q)
    (tests : RealTests w D) (iw : i ∈ w) (hy : past y k h) (gy : maps y w w) (kw : k ∈ w)
    (gx : maps x w w) (lw : l ∈ w) :
    ∃ u, maps u w w ∧ SameWord x u l ∧ FiberHit p q D i h u := by
  obtain ⟨j,jw,kj,lj⟩ := jointLength H hw kw lw
  obtain ⟨r,rx,ry⟩ := a.pair x y gx gy
  obtain ⟨U,iU⟩ := total tests iw
  obtain ⟨s,gs,eq,sU⟩ := (typed tests iU).2.2.2 r j (typed a.fst rx).1 jw
  obtain ⟨u,su⟩ := total a.fst gs
  obtain ⟨v,sv⟩ := total a.snd gs
  obtain ⟨xu,yv⟩ := (a.prefixEq r s x y u v j rx ry su sv jw).mp eq
  exact ⟨u,(typed a.fst su).2,xu.cut lj,s,v,su,sv,samePrefixSub H hy (yv.cut kj),U,iU,sU⟩


end IU4102.Native
