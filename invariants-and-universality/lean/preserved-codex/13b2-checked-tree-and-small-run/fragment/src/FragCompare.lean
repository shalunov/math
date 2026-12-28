import FragMaster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

theorem components (t : V.isTrans T) (m : V.mem (V.ordered x y) T) :
    V.mem x T ∧ V.mem y T := by
  have a := t _ m (V.pair x y) ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  exact ⟨t _ a _ ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    t _ a _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

namespace Slice
variable (u : Slice V H A T f l) {s t J K L v : V.obj}
include u

theorem out (b : V.mem s T) :
    Out V V.omega (V.app f (C V)) s i x v ↔ Out V V.omega (C V) s i x v := by
  constructor
  · rintro ⟨a,k,m,y,n,w⟩
    exact ⟨(u.reals.mp a).2,_,m,_,(u.reals.mp n).2,w⟩
  rintro ⟨a,k,m,y,n,w,p⟩
  have z := u.d.transitive
  have w₁ := (components z (z _ b _ w)).2
  have w₂ := (components z w₁).2
  obtain ⟨p₁,p₂⟩ := components z w₂
  exact ⟨u.reals.mpr ⟨p₂,a⟩,_,m,_,u.reals.mpr ⟨p₁,n⟩,w,p⟩

theorem active (b : V.mem s T) :
    Active V V.omega (V.app f (C V)) s i x ↔ Active V V.omega (C V) s i x := by
  constructor
  · exact fun ⟨_,a,r⟩ => ⟨_,(u.reals.mp a).2,(u.out b).mp r⟩
  rintro ⟨_,_,r⟩
  have e := (u.out b).mpr r
  exact ⟨_,e.1,e⟩

theorem tests_iff (b : V.mem s T) (c : V.mem t T) :
    Tests V V.omega (V.app f (C V)) s t x y ↔ Tests V V.omega (C V) s t x y := by
  constructor
  · intro h i m r v _ e
    have a := (u.out b).mpr e
    exact h _ m (mt (u.active c).mp r) _ a.1 a
  intro h i m r v _ e
  have a := (u.out b).mp e
  exact h _ m (mt (u.active c).mpr r) _ a.1 a

theorem compare (b : V.mem s T) (c : V.mem t T) (m : V.mem a T) :
    Compare V V.omega (V.app f (C V)) a s J t K ↔ Compare V V.omega (C V) a s J t K := by
  constructor
  · rintro ⟨p,q,h⟩
    refine ⟨p,q,?_⟩
    intro x e
    obtain ⟨y,r,l,n⟩ := h x e
    exact ⟨_,(u.reals.mp r).2,l,(u.tests_iff b c).mp n⟩
  rintro ⟨p,q,h⟩
  refine ⟨p,q,?_⟩
  intro x e
  obtain ⟨y,r,l,n⟩ := h x e
  have a := (components u.d.transitive (u.d.transitive _ m _ l)).2
  exact ⟨_,u.reals.mpr ⟨a,r⟩,l,(u.tests_iff b c).mpr n⟩
end Slice

end IU13B2.Dyadic.Fragment
