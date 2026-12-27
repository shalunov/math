import IU4102ActualRawBasic
import IU4101Result
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

/-- One model real enumerates the ordered pairs of model naturals.
The two entries are looked up in the indexed word of length two. -/
def At (J z o k n d : V) := ∃ t, val J t d ∧ val t z k ∧ val t o n

def atF (J z o k n d : Nat) := ex (both (valF (J+1) 0 (d+1))
  (both (valF 0 (z+1) (k+1)) (valF 0 (o+1) (n+1))))

theorem atS (s : Nat → V) (J z o k n d : Nat) :
    sat (atF J z o k n d) s ↔ At (s J) (s z) (s o) (s k) (s n) (s d) := by
  simp only [At,atF,exS,andS,valS,push]

structure Grid (w J z o : V) : Prop where
  zero : void z
  one : succ z o
  zw : z ∈ w
  ow : o ∈ w
  table : ∃ t, succ o t ∧ graph J (fun v => maps v t w) (el w) ∧ inj J ∧ onto J (el w)

namespace Grid
variable {w J z o : V} (g : Grid w J z o)
include g

theorem typedAt {k n d : V} (h : At J z o k n d) : k ∈ w ∧ n ∈ w ∧ d ∈ w := by
  obtain ⟨_,_,m,_⟩ := g.table
  obtain ⟨u,v,k',n'⟩ := h
  have a := (typed m v).1
  exact ⟨(typed a k').2,(typed a n').2,(typed m v).2⟩

theorem unpair {d : V} (h : d ∈ w) : ∃ k n, At J z o k n d := by
  obtain ⟨t,s,m,_,b⟩ := g.table
  obtain ⟨x,v⟩ := b d h
  have a := (typed m v).1
  obtain ⟨k,hk⟩ := total a ((s z).mpr (.inl ((g.one z).mpr (.inr rfl))))
  obtain ⟨n,hn⟩ := total a ((s o).mpr (.inr rfl))
  exact ⟨k,n,x,v,hk,hn⟩

theorem index (H : ZF V) {k n : V} (hk : k ∈ w) (hn : n ∈ w) :
    ∃ d, At J z o k n d := by
  obtain ⟨t,s,m,_⟩ := g.table
  have nil : maps z z w := ⟨fun p hp => (g.zero p hp).elim,fun p hp => (g.zero p hp).elim⟩
  obtain ⟨x,hx⟩ := appendExists H z z k
  obtain ⟨y,hy⟩ := appendExists H x o n
  obtain ⟨d,v⟩ := total m (appendMaps H (appendMaps H nil g.one hk hx) s hn hy)
  exact ⟨d,y,v,(appendRead H hy).mpr (.inl ((appendRead H hx).mpr (.inr ⟨rfl,rfl⟩))),
    (appendRead H hy).mpr (.inr ⟨rfl,rfl⟩)⟩

theorem components {k n d k' n' : V} (h : At J z o k n d) (l : At J z o k' n' d) :
    k = k' ∧ n = n' := by
  obtain ⟨_,_,m,u,_⟩ := g.table
  obtain ⟨a,s,p,q⟩ := h
  obtain ⟨b,r,x,y⟩ := l
  have e := u a b d s r
  subst b
  exact ⟨unique (typed m s).1 p x,unique (typed m s).1 q y⟩

theorem slot (H : ZF V) {k n d d' : V} (h : At J z o k n d) (l : At J z o k n d') :
    d = d' := by
  obtain ⟨t,s,m,_⟩ := g.table
  obtain ⟨a,u,p,q⟩ := h
  obtain ⟨b,v,x,y⟩ := l
  have ga := (typed m u).1
  have gb := (typed m v).1
  have e : a = b := by
    apply graphValUnique H ga gb
    intro i r
    have test (it : i ∈ t) : val a i r ↔ val b i r := by
      rcases (s i).mp it with k'|k'
      · rcases (g.one i).mp k' with c|c
        · exact (g.zero i c).elim
        · subst i
          exact ⟨fun h' => (unique ga h' p).symm ▸ x,fun h' => (unique gb h' x).symm ▸ p⟩
      · subst i
        exact ⟨fun h' => (unique ga h' q).symm ▸ y,fun h' => (unique gb h' y).symm ▸ q⟩
    exact ⟨fun h' => (test (typed ga h').1).mp h',fun h' => (test (typed gb h').1).mpr h'⟩
  subst b
  exact unique m u v

theorem bitW (H : ZF V) {b : V} (hb : Bits b) : b ∈ w := by
  rcases hb with hb|⟨a,ha,s⟩
  · exact (emptyEq H hb g.zero).symm ▸ g.zw
  · have e := emptyEq H ha g.zero
    subst a
    exact (succEq H s g.one).symm ▸ g.ow
end Grid

theorem gridExists (H : ZF V) {w : V} (hw : omega w) (ad : AD w) :
    ∃ J z o, Grid w J z o := by
  obtain ⟨z,hz,v⟩ := hw.1.1
  obtain ⟨o,ho,s⟩ := hw.1.2 z hz
  obtain ⟨t,ht,r⟩ := hw.1.2 o ho
  obtain ⟨F',f,m⟩ := historyIndex H hw ad
  obtain ⟨J,a,b,c,_⟩ := canonicalWordSlotsExists H ht
    (fun k => k o ((r o).mpr (.inr rfl))) f m
  exact ⟨J,z,o,v,s,hz,ho,t,r,a,b,c⟩
end IU4101.Charts
