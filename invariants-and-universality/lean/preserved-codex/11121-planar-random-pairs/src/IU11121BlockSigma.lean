import IU11121BlockOld
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

include G
theorem above_set (ha : W.mem (R.old a) R.G) (ht : V.mem t R.events) (sub : V.sub a t) :
    W.mem (R.old t) R.G := by
  have p := in_ground R ha
  exact R.weaker a t ha ⟨ht,fun e => p.2 (empty_bound (V := V) (e ▸ G.mono p.1 ht sub))⟩
    (Forcing.agrees_sub V.laws G.probability sub)

theorem no_separation (ha : W.mem (R.old a) R.G) (hd : W.mem (R.old d) R.G)
    (bad : Disjoint V.toSets a d) : False := by
  obtain ⟨r,hr,⟨u,du,zu⟩,⟨v,dv,zv⟩⟩ := R.directed a d ha hd
  have pv := in_ground R hr
  have vu := G.diff pv.1 (in_ground R ha).1 du
  have vv := G.diff pv.1 (in_ground R hd).1 dv
  apply pv.2
  apply split_null V.laws G.probability pv.1 vu zu
  intro t ht dt
  have sv : V.sub t v := by
    intro z hz
    obtain ⟨rz,n⟩ := (dt z).mp hz
    exact (dv _).mpr ⟨rz,fun dz => n ((du _).mpr ⟨rz,fun az => bad z az dz⟩)⟩
  exact empty_bound (V := V) (zv ▸ G.mono ht vv sv)

theorem meet_required (u : V.obj)
    (below : ∀ p, Positive V.toSets R.events R.ν p → ∃ q,
      Positive V.toSets R.events R.ν q ∧ V.sub q p ∧ V.mem q u) :
    ∃ q, W.mem (R.old q) R.G ∧ V.mem q u := by
  obtain ⟨_,mg⟩ := G.ext.1
  obtain ⟨D,dd⟩ := V.cut R.events (push u (push R.ν (V.env V.empty)))
    (fun z => V.mem (z 0) (z 1) ∧ ∃ v, V.atPair (z 2) (z 0) v ∧ v ≠ z 3) (by sets16410)
  have eq (q) : V.mem q D ↔ Positive V.toSets R.events R.ν q ∧ V.mem q u := by
    refine (dd q).trans ?_
    exact ⟨fun ⟨e,m,_,p,n⟩ => ⟨⟨e,fun l => n ((map_at mg p).symm.trans l)⟩,m⟩,
      fun ⟨⟨e,n⟩,m⟩ => ⟨e,m,_,(mg.2 _ e).2,n⟩⟩
  obtain ⟨q,t,h⟩ := R.meets D ⟨fun _ z => ((eq _).mp z).1,by
    intro p hp
    obtain ⟨q,vq,sub,hu⟩ := below p hp
    exact ⟨q,(eq q).mpr ⟨vq,hu⟩,Forcing.agrees_sub V.laws G.probability sub⟩⟩
  exact ⟨q,h,((eq _).mp t).2⟩

theorem test_compl (ha : V.mem a R.events) (df : Diff V.toSets R.space a d) :
    W.mem (R.old d) R.G ↔ ¬ W.mem (R.old a) R.G := by
  have hd := G.diff G.alg.2.1.2.1 ha df
  refine ⟨fun h k => no_separation R G k h (fun z l m => ((df _).mp m).2 l),?_⟩
  intro n
  obtain ⟨u,un⟩ := union_set V (V.power a) (V.power d)
  obtain ⟨q,gq,qu⟩ := meet_required R G u (by
    intro p hp
    obtain ⟨t,cap⟩ := intersection V.laws p a
    have ht := G.cap hp.1 ha cap
    by_cases h : V.app R.ν t = V.empty
    · obtain ⟨r,dr⟩ := difference V.laws p t
      have hr := G.diff hp.1 ht dr
      refine ⟨r,⟨hr,?_⟩,fun z hz => ((dr _).mp hz).1,(un _).mpr (.inr
        ((V.laws.power_spec _ _).mpr ?_))⟩
      · intro e
        exact hp.2 (split_null V.laws G.probability hp.1 ht h (fun s _ ds =>
          (V.laws.ext r s (fun z => (dr z).trans (ds z).symm)) ▸ e))
      intro z hz
      obtain ⟨pz,bad⟩ := (dr _).mp hz
      exact (df _).mpr ⟨G.sub hp.1 _ pz,fun l => bad ((cap _).mpr ⟨pz,l⟩)⟩
    exact ⟨t,⟨ht,h⟩,fun z hz => ((cap _).mp hz).1,(un _).mpr (.inl
      ((V.laws.power_spec _ _).mpr (fun z hz => ((cap _).mp hz).2)))⟩)
  rcases (un _).mp qu with qa|qd
  · exact (n (above_set R G gq ha ((V.laws.power_spec _ _).mp qa))).elim
  exact above_set R G gq hd ((V.laws.power_spec _ _).mp qd)

omit G in
theorem Data.union_zero (P : Data V j x b c f g) (mp : V.Map p V.omega b)
    (un : UnionSeq V.toSets p t) (nil : ∀ n, V.mem n V.omega → V.app g (V.app p n) = V.empty) :
    V.app g t = V.empty := by
  obtain ⟨s,hs,eq⟩ := constant_cover (V := V) (d := V.empty) (event_empty P.alg) (fun _ h => h)
  have tot : Totals V g p s := by
    refine ⟨⟨_,hs.1⟩,eq _ V.laws.infinity.1.1,?_⟩
    intro n hn
    rw [eq _ hn,eq _ (V.laws.infinity.1.2 _ hn),nil _ hn]
    exact ⟨zero_cut V,.inl ⟨rfl,rfl⟩⟩
  apply empty_bound (V := V)
  intro z hz
  obtain ⟨n,hn,m⟩ := P.countable_subadditive mp un tot z hz
  rwa [eq _ hn] at m

theorem test_union (mp : V.Map p V.omega R.events) (un : UnionSeq V.toSets p a) :
    W.mem (R.old a) R.G ↔ ∃ n, V.mem n V.omega ∧ W.mem (R.old (V.app p n)) R.G := by
  have ha := G.alg.2.1.2.2.2 _ _ mp un
  refine ⟨?_,fun ⟨n,hn,m⟩ => above_set R G m ha (fun _ h => (un _).mpr ⟨_,hn,h⟩)⟩
  intro ga
  obtain ⟨u,hu⟩ := Forcing.downward_code V.laws mp
  obtain ⟨d,hd⟩ := difference V.laws R.space a
  obtain ⟨l,ul⟩ := union_set V u (V.power d)
  obtain ⟨q,gq,ql⟩ := meet_required R G l (by
    intro r vr
    obtain ⟨s,ms,cap⟩ := Forcing.restricted_sequence V.laws G.alg.2.1 vr.1 mp
    by_cases ex : ∃ n, V.mem n V.omega ∧ V.app R.ν (V.app s n) ≠ V.empty
    · obtain ⟨n,hn,pos⟩ := ex
      have h := (ms.2 _ hn).1
      exact ⟨_,⟨h,pos⟩,fun _ m => ((cap n hn _).mp m).1,
        (ul _).mpr (.inl ((hu _).mpr ⟨h,n,hn,fun _ m => ((cap _ hn _).mp m).2⟩))⟩
    obtain ⟨t,ht⟩ := intersection V.laws r a
    have us : UnionSeq V.toSets s t := by
      intro z
      rw [ht,un]
      exact ⟨fun ⟨zr,n,hn,h⟩ => ⟨n,hn,(cap _ hn _).mpr ⟨zr,h⟩⟩,
        fun ⟨n,hn,h⟩ => ⟨((cap n hn _).mp h).1,n,hn,((cap n hn _).mp h).2⟩⟩
    have zero := G.union_zero ms us (fun n hn => Classical.byContradiction fun h => ex ⟨n,hn,h⟩)
    obtain ⟨v,dv⟩ := difference V.laws r t
    have evt := G.cap vr.1 ha ht
    refine ⟨v,⟨G.diff vr.1 evt dv,?_⟩,fun _ m => ((dv _).mp m).1,
      (ul _).mpr (.inr ((V.laws.power_spec _ _).mpr ?_))⟩
    · intro bad
      exact vr.2 (split_null V.laws G.probability vr.1 evt zero (fun w _ dw =>
        (V.laws.ext v w (fun z => (dv z).trans (dw z).symm)) ▸ bad))
    intro z hz
    obtain ⟨rz,n⟩ := (dv _).mp hz
    exact (hd _).mpr ⟨G.sub vr.1 _ rz,fun m => n ((ht _).mpr ⟨rz,m⟩)⟩)
  rcases (ul _).mp ql with qu|qd
  · obtain ⟨_,n,hn,le⟩ := (hu _).mp qu
    exact ⟨n,hn,above_set R G gq (mp.2 _ hn).1 le⟩
  exact (no_separation R G ga gq (fun z az qz =>
    ((hd _).mp ((V.laws.power_spec _ _).mp qd z qz)).2 az)).elim

end
end IU11121.ProductSpace
