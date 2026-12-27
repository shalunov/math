import IU11121FreshAvoid
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} {R : RandomOver V W k}

theorem dense_block (mono : Mono V R.events R.ν) (mD : V.Map D J R.events)
    (drop : ∀ p, Positive V.toSets R.events R.ν p →
      ∃ j B, V.mem j J ∧ V.mem B R.events ∧ ¬ Compare V R.ν B p (V.app D j)) :
    ∃ j, V.mem j J ∧ ¬ W.mem (R.old (V.app D j)) R.G := by
  have pr := R.product.2.2.2.1
  obtain ⟨_,mg⟩ := pr.2.1
  obtain ⟨T,hT⟩ := V.cut R.events (push R.ν (push D (push J (V.env V.empty))))
    (fun z => (∃ u, V.atPair (z 1) (z 0) u ∧ u ≠ z 4) ∧
      ∃ j d, V.mem j (z 3) ∧ V.atPair (z 2) j d ∧ Disjoint V.toSets (z 0) d)
    (by unfold Disjoint; sets16410)
  have eq (p) : V.mem p T ↔ Positive V.toSets R.events R.ν p ∧
      ∃ j, V.mem j J ∧ Disjoint V.toSets p (V.app D j) := by
    refine (hT p).trans ⟨?_,?_⟩
    · rintro ⟨m,⟨u,pu,nu⟩,j,d,hj,pd,off⟩
      exact ⟨⟨m,fun h => nu ((map_at mg pu).symm.trans h)⟩,j,hj,
        (show V.app D j = d from map_at mD pd).symm ▸ off⟩
    rintro ⟨⟨m,ne⟩,j,hj,off⟩
    exact ⟨m,⟨_,(mg.2 _ m).2,ne⟩,j,_,hj,(mD.2 _ hj).2,off⟩
  have dens : Dense V.toSets R.events R.ν T := by
    refine ⟨fun _ h => ((eq _).mp h).1,?_⟩
    intro p hp
    obtain ⟨j,B,hj,hb,less⟩ := drop p hp
    have hd := (mD.2 _ hj).1
    obtain ⟨u,du⟩ := difference V.laws p (V.app D j)
    have hu := pr.1.2.2.1 _ _ _ hp.1 hd du
    refine ⟨u,(eq _).mpr ⟨⟨hu,?_⟩,j,hj,fun z hz => ((du z).mp hz).2⟩,V.empty,
      fun z => ⟨fun h => (V.laws.empty_spec _ h).elim,fun h =>
        (h.2 ((du _).mp h.1).1).elim⟩,pr.2.2.2.1⟩
    intro zero
    obtain ⟨a,ha,ca⟩ := cap_event pr.1 hb hp.1
    obtain ⟨d,hd',cd⟩ := cap_event pr.1 hb hd
    apply less
    apply (compare_iff pr hb hp.1 hd ca cd).mpr
    apply below_mod_null pr mono ha hd' hu zero
    intro z hz nd
    have pair := (ca z).mp hz
    exact (du _).mpr ⟨pair.2,fun h => nd ((cd z).mpr ⟨pair.1,h⟩)⟩
  obtain ⟨p,pt,gp⟩ := R.meets _ dens
  obtain ⟨hp,j,hj,off⟩ := (eq _).mp pt
  refine ⟨j,hj,fun h => ?_⟩
  obtain ⟨q,gq,⟨u,du,zu⟩,⟨v,dv,zv⟩⟩ := R.directed _ _ gp h
  obtain ⟨q',hq,e⟩ := R.conditions _ gq
  have E := R.inj _ _ e
  subst q'
  have hu := pr.1.2.2.1 _ _ _ hq.1 hp.1 du
  have hv := pr.1.2.2.1 _ _ _ hq.1 (mD.2 _ hj).1 dv
  apply hq.2
  apply split_null V.laws pr hq.1 hu zu
  intro t ht dt
  have sub : V.sub t v := by
    intro z hz
    obtain ⟨h,n⟩ := (dt z).mp hz
    exact (dv _).mpr ⟨h,fun dz => n ((du _).mpr ⟨h,fun m => off _ m dz⟩)⟩
  exact V.laws.ext _ _ fun z => ⟨fun m => zv ▸ mono _ _ ht hv sub _ m,
    fun m => (V.laws.empty_spec _ m).elim⟩

theorem block (mono : Mono V R.events R.ν) (plus : Plus V) (pref : Prefixes V L)
    (rd : Reader V R.space R.events (fun d => W.mem (R.old d) R.G))
    (mU : V.Map U J X) (mA : V.Map A J Y) (mr : V.Map r J R.events)
    (hU : ∀ j, V.mem j J → V.Map (V.app U j) V.omega R.events)
    (hA : ∀ j, V.mem j J → V.Map (V.app A j) V.omega R.events)
    (drop : ∀ p, Positive V.toSets R.events R.ν p →
      ∃ j B, V.mem j J ∧ V.mem B R.events ∧ ¬ Compare V R.ν B p (V.app r j) ∧
      LocalBound V R.space R.events R.ν (V.app U j) (V.app A j) B L
        (V.app R.ν (V.app r j)) (V.app r j))
    (safe : ∀ j, V.mem j J → Bounded V L R.ν (V.app U j) (V.app A j)
      (V.app R.ν (V.app r j)) (fun d => W.mem (R.old d) R.G)) :
    ∃ j, V.mem j J ∧ ¬ Selected V (V.app U j) (V.app A j) (fun d => W.mem (R.old d) R.G) := by
  have pr := R.product.2.2.2.1
  obtain ⟨D,mD,env⟩ := family pr pref mU mA mr hU hA
  obtain ⟨j,hj,no⟩ := dense_block (R := R) mono mD (by
    intro p hp
    obtain ⟨j,B,hj,hb,ng,law⟩ := drop p hp
    have hd := (mD.2 j hj).1
    have hr := (mr.2 j hj).1
    have cmp := (env _ hj).compare pr mono plus pref (hU _ hj) (hA _ hj) hd hr hb law
    refine ⟨j,B,hj,hb,fun h => ng ?_⟩
    obtain ⟨a,_,ca⟩ := cap_event pr.1 hb hp.1
    obtain ⟨d,_,cd⟩ := cap_event pr.1 hb hd
    obtain ⟨e,_,ce⟩ := cap_event pr.1 hb hr
    apply (compare_iff pr hb hp.1 hr ca ce).mpr
    exact fun _ m => (compare_iff pr hb hd hr cd ce).mp cmp _
      ((compare_iff pr hb hp.1 hd ca cd).mp h _ m))
  exact ⟨j,hj,fun hit => no ((env _ hj).read pr.1 pref rd (hU _ hj) (hA _ hj)
    (mD.2 _ hj).1 (safe _ hj) hit)⟩

end
end IU11121.Spectra.Recursive.Fresh
