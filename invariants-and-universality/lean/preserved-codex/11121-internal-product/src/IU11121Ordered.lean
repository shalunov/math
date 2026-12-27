import IU11121Plus
import Mathlib.Tactic.Ring
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

instance : CommSemiring (N V) where
  add_assoc := plus_assoc
  zero_add := fun a => (plus_comm _ _).trans (plus_zero a)
  add_zero := plus_zero
  nsmul := nsmulRec
  add_comm := plus_comm
  mul_assoc := times_assoc
  one_mul := times_one
  mul_one := fun a => (times_comm _ _).trans (times_one a)
  zero_mul := fun a => (times_comm _ _).trans (times_zero a)
  mul_zero := times_zero
  left_distrib := left_dist
  right_distrib := by intro a b c; rw [times_comm,left_dist,times_comm c a,times_comm c b]
  mul_comm := times_comm

theorem plus_incr (a : N V) (h : 0 < B) : a < a+B := by
  obtain ⟨x,y,_,fy,d,u,ex,ey⟩ := pieces a B
  obtain ⟨i,hi⟩ := (number_pos fy).mp (ey.symm ▸ h)
  have l : V.sub x (a+B).val := fun z m => (u z).mpr (.inl m)
  have r := strict_subset (a+B).finite l ((u _).mpr (.inr hi)) (fun z => d _ z hi)
  rwa [ex,number_val] at r

theorem gap (h : A ≤ B) : ∃ c, A+c=B := by
  obtain ⟨w,hw⟩ := difference V.laws B.val A.val
  have s : V.sub w B.val := fun z hz => ((hw z).mp hz).1
  have d : Disjoint V.toSets A.val w := fun z hz m => ((hw z).mp m).2 hz
  have u : UnionOf V.toSets A.val w B.val := by
    intro z
    rw [hw]
    have := N.sub.mp h z
    tauto
  have q := sum_count A.finite (fin_sub B.finite s) d u
  rw [number_val,number_val] at q
  exact ⟨_,q.symm⟩

theorem plus_strict (h : A < B) (c : N V) : c+A < c+B := by
  obtain ⟨d,rfl⟩ := gap h.le
  have p : 0 < d := (N.nonneg d).lt_of_ne fun e => by rw [← e,plus_zero] at h; exact lt_irrefl _ h
  rw [← plus_assoc]
  exact plus_incr _ p

instance : IsStrictOrderedRing (N V) where
  add_le_add_left := by
    intro a b h c
    rw [plus_comm a,plus_comm b]
    exact h.eq_or_lt.elim (fun e => le_of_eq (congrArg (c+·) e)) (fun l => (plus_strict l c).le)
  le_of_add_le_add_left := fun a _ _ h => le_of_not_gt fun t => (plus_strict t a).not_ge h
  exists_pair_ne := ⟨0,1,N.one_pos.ne⟩
  zero_le_one := N.one_pos.le
  mul_lt_mul_of_pos_right := fun {_} pos {_ _} h => times_lt h pos
  mul_lt_mul_of_pos_left := by intro a h b c l; rw [times_comm a b,times_comm a c]; exact times_lt l h

end
end IU11121.ProductSpace

