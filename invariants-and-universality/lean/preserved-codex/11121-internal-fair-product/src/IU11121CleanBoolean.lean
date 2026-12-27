import IU11121Test
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

include P

theorem Data.clean_field (he : V.mem e c) : Clean V b g e := by
  have eb := P.field he
  apply P.clean_of eb 1
  intro t a d ht i s m hm
  have ha := P.cap ht eb i
  have hd := P.diff ht eb s
  have at' : V.sub a t := fun z h => ((i z).mp h).1
  have dt : V.sub d t := fun z h => ((s z).mp h).1
  have ae : V.sub a e := fun z h => ((i z).mp h).2
  have de : Disjoint V.toSets d e := fun z h => ((s z).mp h).2
  unfold cost
  rcases below_grid (P.cut ha) hm with z|pa
  · rw [z,zero_add]
    exact (P.cm hd ht dt hm).trans (le_add_of_nonneg_right (N.nonneg _))
  rcases below_grid (P.cut hd) hm with z|pd
  · rw [z,add_zero]
    exact (P.cm ha ht at' hm).trans (le_add_of_nonneg_right (N.nonneg _))
  apply le_of_not_gt
  intro bad
  apply over_grid (P.cut ht) hm
  apply separated_lower P.alg.1 P.led he ae de at' dt (P.ext.2 _ ha) (P.ext.2 _ hd) (P.ext.2 _ ht)
    pa pd ((frac_sum hm hm).mpr rfl) (positive (next_pos _) hm)
  rw [frac_lt hm (times_pos hm hm),← add_mul,← mul_assoc]
  exact times_lt (times_lt bad hm) hm

theorem Data.clean_compl (ce : Clean V b g e) (comp : Diff V.toSets x e u) : Clean V b g u := by
  have ub := P.diff P.alg.2.1.2.1 ce.1 comp
  apply P.clean_of ub 1
  intro t a d ht i s m hm
  have ha := P.cap ht ub i
  have hd := P.diff ht ub s
  rw [add_comm]
  apply P.clean_bound ce ht hd ha _ _ (fun z h => ((s z).mp h).1) (fun z h => ((i z).mp h).1) hm
  · intro z hz
    have r := (s z).mp hz
    exact Classical.byContradiction fun no => r.2 ((comp z).mpr ⟨P.sub ht z r.1,no⟩)
  · exact fun z hz => ((comp z).mp ((i z).mp hz).2).2

theorem Data.clean_join (ce : Clean V b g e) (ch : Clean V b g h) (un : UnionOf V.toSets e h u) :
    Clean V b g u := by
  have ub := P.cup ce.1 ch.1 un
  apply P.clean_of ub (allowance V + (1+1))
  intro t a d ht i s m hm
  have ha := P.cap ht ub i
  have hd := P.diff ht ub s
  obtain ⟨v,iv⟩ := intersection V.laws a e
  obtain ⟨w,sw⟩ := difference V.laws a e
  obtain ⟨z,sz⟩ := difference V.laws t e
  have hv := P.cap ha ce.1 iv
  have hw := P.diff ha ce.1 sw
  have hz := P.diff ht ce.1 sz
  have up := P.union_bound hv hw (pieces_union (V := V) iv sw) hm
  have wh : V.sub w h := by
    intro r rw'
    have l := (sw r).mp rw'
    exact ((un r).mp ((i r).mp l.1).2).resolve_left l.2
  have dz : V.sub d z := by
    intro r rd
    have l := (s r).mp rd
    exact (sz r).mpr ⟨l.1,fun re => l.2 ((un r).mpr (.inl re))⟩
  have wz : V.sub w z := fun r rw' =>
    (sz _).mpr ⟨((i r).mp ((sw r).mp rw').1).1,((sw r).mp rw').2⟩
  have dh : Disjoint V.toSets d h := fun r rd rh => ((s r).mp rd).2 ((un r).mpr (.inr rh))
  have low := P.clean_bound ch hz hw hd wh dh wz dz hm
  have lo := P.clean_bound ce ht hv hz (fun r h => ((iv r).mp h).2) (fun r h => ((sz r).mp h).2)
    (fun r h => ((i r).mp ((iv r).mp h).1).1) (fun r h => ((sz r).mp h).1) hm
  grind only

theorem Data.clean_diff (ce : Clean V b g e) (ch : Clean V b g h) (dif : Diff V.toSets e h u) :
    Clean V b g u := by
  obtain ⟨v,iv⟩ := difference V.laws x e
  obtain ⟨w,uw⟩ := union_set V v h
  apply P.clean_compl (P.clean_join (P.clean_compl ce iv) ch uw)
  intro z
  rw [dif,uw,iv]
  have := P.sub ce.1 z
  tauto

end
end IU11121.ProductSpace

