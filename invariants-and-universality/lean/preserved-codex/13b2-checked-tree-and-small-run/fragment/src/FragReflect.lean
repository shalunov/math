import FragDecision
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

namespace Slice
variable (u : Slice V H A T f l) {s t J K L v : V.obj}
include u

variable {W : Stock V}

theorem packet_transfer (h : Universe V k χ H) (w : V.mem W.Q A)
    (p : V.Product (C V) (C V) X) (r : V.mem X H)
    (collects : Collects V H (Request V V.omega (C V) W.Q) A)
    (m : V.mem a A) (n : V.mem b A) (g : Valid V a) (e : V.sub b W.Q) (c : Count V b) :
    Cross.Failure W a b ↔ FailureIn V T (V.app f V.omega) (V.app f (C V))
      (V.app f W.Q) (V.app f a) (V.app f b) := by
  have ma := (u.d.maps.1.2 _ m).1
  have nb := (u.d.maps.1.2 _ n).1
  rw [u.d.omega,u.d.assignment g m,u.d.antichain (W := W) e c n]
  rw [u.d.assignment g m] at ma
  rw [u.d.antichain (W := W) e c n] at nb
  refine ⟨?_,u.raise_failure w ma nb⟩
  intro fail
  obtain ⟨s,J,L,D⟩ := (failure W).mp fail
  have l := (defeat W).mp D
  have y := h.transitive _ (u.d.hull.inside _ w) _ ((stock_pair _ _ _).mpr l.1.1)
  have z := h.subset r (Y := L) (by
    intro i hi
    obtain ⟨x,hx,d⟩ := l.1.2.1.1 _ hi
    exact (p _).mpr ⟨_,_,((W.handsets _).mp l.1.1.2.1).1 _ hx,(l.1.2.1.2 _ hx).1,d⟩)
  obtain ⟨_,mz,a',b',_,s',J',L',eq,rfl,rfl,k⟩ := collects a b m n
    ⟨_,h.ordered y z,a,b,_,s,J,L,rfl,rfl,rfl,D⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  obtain ⟨q,t⟩ := u.d.unpack mz
  have v := (defeat W).mp k
  have qt := (u.d.stock W w).mpr ⟨(stock_pair _ _ _).mpr v.1.1,q⟩
  obtain ⟨i,j⟩ := components u.d.transitive
    (u.d.transitive _ (u.d.maps.1.2 _ w).1 _ qt)
  have ll := (u.d.maps.1.2 _ t).1
  obtain ⟨x,y⟩ := (W.handsets _).mp v.1.1.2.1
  rw [u.d.map_fixed (Cross.finite_count y) x v.1.2.1 t] at ll
  exact ⟨_,_,_,i,j,ll,(u.narrow (W := W) w ma nb ll q).mpr k⟩
end Slice

end IU13B2.Dyadic.Fragment
