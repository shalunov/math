import IU11121Envelopes
/-! A lower bound for arbitrary targets separated by a field event.
Each part may itself depend on infinitely many coordinates. -/
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}

theorem subtract_seq (cl : FieldOf V j x c) (he : V.mem e c)
    (m : V.Map p V.omega c) (inc : Inc V.toSets p) :
    ∃ q, V.Map q V.omega c ∧ Inc V.toSets q ∧ ∀ i, V.mem i V.omega →
      Diff V.toSets (V.app p i) e (V.app q i) := by
  obtain ⟨r,h⟩ := V.relate V.omega c (push p (V.env e))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ Diff V.toSets a (z 3) (z 1)) (by unfold Diff; int16410)
  obtain ⟨q,mq,sel⟩ := select h (by
    intro i hi
    obtain ⟨t,ht⟩ := difference V.laws (V.app p i) e
    exact ⟨t,(cl _).mpr (local_diff ((cl _).mp (m.2 _ hi).1) ((cl _).mp he) ht),_,(m.2 _ hi).2,ht⟩)
  have read (i) (hi : V.mem i V.omega) : Diff V.toSets (V.app p i) e (V.app q i) := by
    obtain ⟨a,pa,df⟩ := sel _ hi
    change V.atPair p i a at pa
    rw [map_at m pa]
    exact df
  refine ⟨q,mq,?_,read⟩
  intro i hi z hz
  obtain ⟨zi,ze⟩ := (read _ hi _).mp hz
  exact (read _ (V.laws.infinity.1.2 _ hi) _).mpr ⟨inc i hi z zi,ze⟩

theorem split_cover (cl : FieldOf V j x c) (he : V.mem e c)
    (ha : V.sub a e) (hd : Disjoint V.toSets d e)
    (at' : V.sub a t) (dt : V.sub d t) (cov : Covers V c t p) :
    ∃ u v, Covers V c a u ∧ Covers V c d v ∧
      ∀ n, V.mem n V.omega → Disjoint V.toSets (V.app u n) (V.app v n) ∧
        UnionOf V.toSets (V.app u n) (V.app v n) (V.app p n) := by
  obtain ⟨z,hz⟩ := difference V.laws x e
  have zc := (cl _).mpr (local_diff (local_full V j x) ((cl _).mp he) hz)
  obtain ⟨u,mu,iu,ru⟩ := subtract_seq cl zc cov.1 cov.2.1
  obtain ⟨v,mv,iv,rv⟩ := subtract_seq cl he cov.1 cov.2.1
  refine ⟨u,v,⟨mu,iu,?_⟩,⟨mv,iv,?_⟩,?_⟩
  · intro w wa
    obtain ⟨i,hi,wi⟩ := cov.2.2 w (at' w wa)
    exact ⟨i,hi,(ru _ hi _).mpr ⟨wi,fun wz => ((hz _).mp wz).2 (ha w wa)⟩⟩
  · intro w wd
    obtain ⟨i,hi,wi⟩ := cov.2.2 w (dt w wd)
    exact ⟨i,hi,(rv _ hi _).mpr ⟨wi,hd w wd⟩⟩
  · intro n hn
    refine ⟨fun w wu wv => ?_,fun w => ?_⟩
    · have h := (rv _ hn w).mp wv
      exact ((ru _ hn w).mp wu).2 ((hz _).mpr ⟨((cl _).mp (cov.1.2 _ hn).1).1 w h.1,h.2⟩)
    · rw [ru _ hn,rv _ hn,hz]
      tauto

theorem sum_pos (pq : PosRat V.toSets p) (pr : PosRat V.toSets q) (s : RatSum V.toSets p q t) :
    PosRat V.toSets t := by
  obtain ⟨a,b,ap,bp,rfl⟩ := read_pos pq
  obtain ⟨d,e,dp,ep,rfl⟩ := read_pos pr
  obtain rfl := (frac_sum bp ep).mp s
  exact positive (add_pos (times_pos ap ep) (times_pos dp bp)) (times_pos bp ep)

theorem separated_lower {h : V.obj} (sp : Space V j x) (l : Ledger V j x c f)
    (he : V.mem e c) (ha : V.sub a e) (hd : Disjoint V.toSets d e)
    (suba : V.sub a t) (subd : V.sub d t)
    (oa : Outer V c f a u) (od : Outer V c f d v) (ot : Outer V c f t w)
    (pu : V.mem p u) (qv : V.mem q v) (s : RatSum V.toSets p q h)
    (pr : PosRat V.toSets r) (lt : RatLT V.toSets r h) : V.mem r w := by
  have ph := sum_pos (V := V) ((oa _).mp pu).1 ((od _).mp qv).1 s
  obtain ⟨b,pb,rb,bh⟩ := rate_between pr ph lt
  refine (ot _).mpr ⟨pr,b,pb,rb,?_⟩
  intro z cov
  obtain ⟨m,y,um,vy,join⟩ := split_cover l.1 he ha hd suba subd cov
  obtain ⟨i,hi,mi⟩ := under l oa um pu
  obtain ⟨n,hn,yn⟩ := under l od vy qv
  obtain ⟨k,hk,ik,nk⟩ := bound_two (V := V) hi hn
  have mk := score_mono sp l (um.1.2 _ hi).1 (um.1.2 _ hk).1
    (lift_inc (V := V) um.1 um.2.1 hk ik) p mi
  have yk := score_mono sp l (vy.1.2 _ hn).1 (vy.1.2 _ hk).1
    (lift_inc (V := V) vy.1 vy.2.1 hk nk) q yn
  have ad := score_add sp l (um.1.2 _ hk).1 (vy.1.2 _ hk).1 (join k hk).1 (join k hk).2
  have both := (ad.resolve_left (fun e => V.laws.empty_spec p (e.1 ▸ mk))).resolve_left
    (fun e => V.laws.empty_spec q (e.1 ▸ yk))
  exact ⟨k,hk,(both.2.2.2 b).mpr ⟨pb,p,q,h,.inl mk,.inl yk,s,bh⟩⟩

end
end IU11121.ProductSpace

