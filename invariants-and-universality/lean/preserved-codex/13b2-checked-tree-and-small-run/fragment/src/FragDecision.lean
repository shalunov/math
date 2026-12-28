import FragCompare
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

theorem label_map (m : V.mem L T) :
    V.Map L J (V.app f (C V)) ↔ V.Map L J (C V) := by
  constructor
  · exact fun h => ⟨h.1,fun _ e => ⟨(u.reals.mp (h.2 _ e).1).2,(h.2 _ e).2⟩⟩
  intro h
  refine ⟨h.1,?_⟩
  intro x e
  have r := (h.2 _ e).2
  have b := (components u.d.transitive (u.d.transitive _ m _ r)).2
  exact ⟨u.reals.mpr ⟨b,(h.2 _ e).1⟩,r⟩

theorem narrow (w : V.mem W.Q A) (m : V.mem a T) (n : V.mem b T) (z : V.mem L T)
    (e : V.mem (V.ordered s J) A) :
    Defeat V V.omega (V.app f (C V)) (V.app f W.Q) a b s J L ↔
      Defeat V V.omega (C V) W.Q a b s J L := by
  unfold Defeat
  have p : (∃ q, V.mem q (V.app f W.Q) ∧ q = V.ordered s J) ↔
      (∃ q, V.mem q W.Q ∧ q = V.ordered s J) := by
    simp only [exists_eq_right,u.d.stock W w,and_iff_left e]
  rw [p,u.label_map z]
  apply and_congr_right
  rintro ⟨q,h,rfl⟩
  have y := (u.d.stock W w).mpr ⟨h,e⟩
  have tr := u.d.transitive
  have r := (components tr (tr _ (u.d.maps.1.2 _ w).1 _ y)).1
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  refine forall_congr' fun t => forall_congr' fun K => forall_congr' fun i => ?_
  refine imp_congr_right fun j => imp_congr_right fun l => ?_
  subst i
  have h' := (components tr (tr _ n _ j)).1
  exact not_congr (or_congr (u.compare r h' m) (u.compare h' r z))

def FailureIn (V : ZFCModel.{0}) (T o c Q a b : V.obj) :=
  ∃ s J L, V.mem s T ∧ V.mem J T ∧ V.mem L T ∧ Defeat V o c Q a b s J L

theorem raise_failure (w : V.mem W.Q A) (m : V.mem a T) (n : V.mem b T)
    (r : FailureIn V T V.omega (V.app f (C V)) (V.app f W.Q) a b) :
    Cross.Failure W a b := by
  obtain ⟨s,J,L,_,_,z,h⟩ := r
  obtain ⟨q,p,rfl⟩ := h.1
  exact (failure W).mpr ⟨_,_,_,(u.narrow (W := W) w m n z ((u.d.stock W w).mp p).2).mp h⟩
end Slice

end IU13B2.Dyadic.Fragment
