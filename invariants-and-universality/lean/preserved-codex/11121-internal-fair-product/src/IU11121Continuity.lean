import IU11121Prefixes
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

theorem omitted (cx : Cut V.toSets x) (hb : 0 < B) (no : ¬ V.mem (frac A B) x) (ha : 0 < A)
    (w : Weight A B t) : V.sub x t := by
  intro q h
  obtain ⟨pq,r,mr,lt⟩ := cx.2.1 q h
  obtain ⟨i,k,_,kp,rfl⟩ := read_pos pq
  obtain ⟨u,v,_,vp,rfl⟩ := read_pos (cx.2.1 _ mr).1
  refine (w _).mpr ⟨pq,(frac_lt (A := i) (C := A) kp hb).mpr ?_⟩
  have le : u*B ≤ A*v := le_of_not_gt fun bad => no
    (cx.2.2 _ _ (positive ha hb) mr ((frac_lt hb vp).mpr bad))
  apply (times_iff vp).mp
  calc
    _ = i*v*B := by ring
    _ < u*k*B := times_lt ((frac_lt kp vp).mp lt) hb
    _ = u*B*k := by ring
    _ ≤ A*v*k := mul_le_mul_of_nonneg_right le kp.le
    _ = _ := by ring

include P

theorem Data.prefix_cost (mp : V.Map p V.omega b) (ip : Inc V.toSets p)
    (mw : V.Map w V.omega b) (h : CloseCovers V g p w M) (hm : 0 < M) (n : N V) :
    ∃ t, V.mem t b ∧ Joined V w (V.succ n.val) t ∧
      cost V g t M ≤ cost V g (V.app p n.val) M + (1+(1+1)+1) := by
  obtain ⟨t,tb,jt,_⟩ := P.all_prefixes mp ip mw h hm N.one_pos n
  refine ⟨t,tb,jt,budget_round (K := n+1) (P.cut tb) (P.cut (mp.2 _ n.num).1) hm ?_⟩
  intro l hl
  obtain ⟨s,_,js,bud⟩ := P.all_prefixes mp ip mw h hm hl n
  have eq := V.laws.ext s t (fun r => (js r).trans (jt r).symm)
  subst s
  exact bud

theorem Data.close_stage (mp : V.Map p V.omega b) (ip : Inc V.toSets p)
    (up : UnionSeq V.toSets p a) (hm : 0 < M) :
    ∃ n, V.mem n V.omega ∧ cost V g a M ≤ cost V g (V.app p n) M + (1+(1+1)+1) := by
  obtain ⟨w,mw,h,v,ar,rows⟩ := P.envelopes mp hm
  obtain ⟨d,md,id',rd⟩ := diagonal P.led.1 ar (fun _ hi => (rows _ hi).1)
  have cov : Covers V c a d := by
    refine ⟨md,id',?_⟩
    intro r ra
    obtain ⟨i,hi,ri⟩ := (up _).mp ra
    have rw' := (h (⟨i,hi⟩ : N V)).1 r ri
    obtain ⟨n,hn,rn⟩ := ((rows _ hi).2 r).mp rw'
    obtain ⟨k,hk,ik,nk⟩ := bound_two (V := V) hi hn
    exact ⟨k,hk,(rd _ hk _).mpr ⟨i,ik,lift_inc (V := V) (ar.2 _ hi) (rows _ hi).1 hk nk _ rn⟩⟩
  have ab := P.alg.2.1.2.2.2 _ _ mp up
  obtain ⟨n,hn,le⟩ := P.capture ab cov hm
  obtain ⟨t,tb,jt,bud⟩ := P.prefix_cost mp ip mw h hm ⟨n,hn⟩
  have sn := V.laws.infinity.1.2 _ hn
  have sub : V.sub (V.app d n) t := by
    intro r rdn
    obtain ⟨i,ik,rn⟩ := (rd _ hn _).mp rdn
    have hi := V.omega_ord.1 _ sn _ ik
    exact ((joined_iff (V := V) mw sn).mp jt r).mpr ⟨i,ik,((rows _ hi).2 _).mpr ⟨n,hn,rn⟩⟩
  exact ⟨n,hn,le.trans ((P.cm (P.field (md.2 _ hn).1) tb sub hm).trans bud)⟩

theorem Data.continuous (mp : V.Map p V.omega b) (ip : Inc V.toSets p)
    (up : UnionSeq V.toSets p a) (q : V.obj) :
    V.mem q (V.app g a) ↔ ∃ n, V.mem n V.omega ∧ V.mem q (V.app g (V.app p n)) := by
  have ab := P.alg.2.1.2.2.2 _ _ mp up
  constructor
  · intro h
    obtain ⟨i,k,hi,hk,rfl⟩ := read_pos ((P.cut ab).2.1 _ h).1
    by_contra no
    obtain ⟨t,w⟩ := low_set i k
    have ct := weight_cut hk w
    have sub : V.sub (V.app g a) t := by
      apply reflect_sub (P.cut ab) ct (1+(1+1)+1)
      intro m hm
      obtain ⟨n,hn,s⟩ := P.close_stage mp ip up hm
      have c' := P.cut (mp.2 _ hn).1
      have ht := omitted c' hk (fun l => no ⟨n,hn,l⟩) hi w
      exact s.trans (add_le_add_left (idx_mono c' ct hm ht) _)
    exact lt_irrefl _ ((frac_lt (A := i) (C := i) hk hk).mp ((w _).mp (sub _ h)).2)
  · rintro ⟨n,hn,h⟩
    exact P.mono (mp.2 _ hn).1 ab (fun r hr => (up r).mpr ⟨n,hn,hr⟩) _ h

end
end IU11121.ProductSpace

