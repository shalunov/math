import IU11121FiniteCap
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

theorem Data.capture (ha : V.mem a b) (cov : Covers V c a p) (hm : 0 < M) :
    ∃ n, V.mem n V.omega ∧ cost V g a M ≤ cost V g (V.app p n) M := by
  unfold cost
  rcases below_grid (P.cut ha) hm with e|h
  · exact ⟨_,V.laws.infinity.1.1,by rw [e]; exact N.nonneg _⟩
  obtain ⟨n,hn,r⟩ := under P.led (P.ext.2 _ ha) cov h
  have hp := (cov.1.2 n hn).1
  exact ⟨n,hn,below_max (P.cut (P.field hp)) hm (by rw [P.same hp]; exact r)⟩

theorem Data.open_mod (oa : Opens V c a) (od : Opens V c d)
    (un : UnionOf V.toSets a d t) (meet : Intersection V.toSets a d u) (hm : 0 < M) :
    cost V g t M + cost V g u M ≤ cost V g a M + cost V g d M + (2+1) := by
  have ha := P.open_event oa
  have hd := P.open_event od
  obtain ⟨p,mp,ip,up⟩ := oa
  obtain ⟨q,mq,iq,uq⟩ := od
  obtain ⟨r,mr,ir,ru⟩ := union_maps P.led.1 mp mq ip iq
  obtain ⟨s,ms,is',rs⟩ := cap_maps (V := V) mp mq ip iq (fun _ _ _ => inter_field P.led.1)
  have cover := union_maps_un (V := V) up uq un ru
  have cap := cap_maps_un (V := V) mp mq ip iq up uq meet rs
  obtain ⟨i,hi,li⟩ := P.capture (P.cup ha hd un) ⟨mr,ir,fun z => (cover z).mp⟩ hm
  obtain ⟨n,hn,ln⟩ := P.capture (P.cap ha hd meet) ⟨ms,is',fun z => (cap z).mp⟩ hm
  obtain ⟨k,hk,ik,nk⟩ := bound_two (V := V) hi hn
  have lk := li.trans (P.cm (P.field (mr.2 _ hi).1) (P.field (mr.2 _ hk).1)
    (lift_inc (V := V) mr ir hk ik) hm)
  have sk := ln.trans (P.cm (P.field (ms.2 _ hn).1) (P.field (ms.2 _ hk).1)
    (lift_inc (V := V) ms is' hk nk) hm)
  have pk := P.cm (P.field (mp.2 _ hk).1) ha (fun z m => (up _).mpr ⟨k,hk,m⟩) hm
  have qk := P.cm (P.field (mq.2 _ hk).1) hd (fun z m => (uq _).mpr ⟨k,hk,m⟩) hm
  exact (add_le_add lk sk).trans ((P.field_mod (mp.2 _ hk).1 (mq.2 _ hk).1 (ru k hk) (rs k hk) hm).trans
    (add_le_add_left (add_le_add pk qk) _))

theorem Data.open_bound (ha : V.mem a b) (hm : 0 < M) :
    ∃ t, Opens V c t ∧ V.sub a t ∧ cost V g t M ≤ cost V g a M + (1+1) := by
  let n := idx V (V.app g a) M
  have l := (frac_lt hm hm).mpr (times_lt (plus_incr (n+1) N.one_pos) hm)
  obtain ⟨t,ht,op,sub,no⟩ := upper_approx P.alg P.led P.ext ha
    (positive (next_pos n) hm) (positive (next_pos (n+1)) hm) l (over_grid (P.cut ha) hm)
  refine ⟨t,op,sub,?_⟩
  unfold cost
  rw [← add_assoc]
  exact le_of_not_gt fun bad => no (fraction_lower (P.cut ht) (next_pos _) hm hm (times_lt bad hm))

def allowance (V : ZFCModel.{0}) : N V := ((1+1)+(1+1))+(2+1)

theorem Data.submod (ha : V.mem a b) (hd : V.mem d b) (ht : V.mem t b) (hu : V.mem u b)
    (sub : ∀ z, V.mem z t → V.mem z a ∨ V.mem z d) (ua : V.sub u a) (ud : V.sub u d)
    (hm : 0 < M) : cost V g t M + cost V g u M ≤ cost V g a M + cost V g d M + allowance V := by
  obtain ⟨v,ov,av,lv⟩ := P.open_bound ha hm
  obtain ⟨w,ow,dw,lw⟩ := P.open_bound hd hm
  obtain ⟨p,un⟩ := union_set V v w
  obtain ⟨q,mt⟩ := intersection V.laws v w
  have hv := P.open_event ov
  have hw := P.open_event ow
  have tp := P.cm ht (P.cup hv hw un) (fun z m => (un z).mpr ((sub z m).imp (av z) (dw z))) hm
  have uq := P.cm hu (P.cap hv hw mt) (fun z m => (mt z).mpr ⟨av z (ua z m),dw z (ud z m)⟩) hm
  apply (add_le_add tp uq).trans
  apply (P.open_mod ov ow un mt hm).trans
  unfold allowance
  grind only

theorem Data.union_bound (ha : V.mem a b) (hd : V.mem d b) (un : UnionOf V.toSets a d t) (hm : 0 < M) :
    cost V g t M ≤ cost V g a M + cost V g d M + allowance V :=
  (le_add_of_nonneg_right (N.nonneg _)).trans (P.submod ha hd (P.cup ha hd un) (event_empty P.alg)
    (fun z => (un z).mp) (fun _ h => (V.laws.empty_spec _ h).elim)
    (fun _ h => (V.laws.empty_spec _ h).elim) hm)

end
end IU11121.ProductSpace

