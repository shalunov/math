import IU11121FreshNull
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

variable {W : ZFCModel.{0}} {R : RandomOver V W k}

theorem positive (ha : W.mem (R.old a) R.G) : Positive V.toSets R.events R.ν a := by
  obtain ⟨d,hd,h⟩ := R.conditions _ ha
  exact R.inj _ _ h ▸ hd

theorem weaken (ha : W.mem (R.old a) R.G) (hd : V.mem d R.events)
    (le : Stronger V.toSets R.ν a d) : W.mem (R.old d) R.G := by
  refine R.weaker _ _ ha ⟨hd,fun zero => (positive ha).2 ?_⟩ le
  apply split_null V.laws R.product.2.2.2.1 (positive ha).1 hd zero
  obtain ⟨v,dv,zv⟩ := le
  exact fun u _ du => (V.laws.ext u v (fun z => (du z).trans (dv z).symm)).symm ▸ zv

theorem increase (ha : W.mem (R.old a) R.G) (hd : V.mem d R.events)
    (sub : V.sub a d) : W.mem (R.old d) R.G :=
  weaken ha hd ⟨V.empty,fun z => ⟨fun m => (V.laws.empty_spec _ m).elim,
    fun h => (h.2 (sub z h.1)).elim⟩,R.product.2.2.2.1.2.2.2.1⟩

theorem both (mono : Mono V R.events R.ν)
    (ha : W.mem (R.old a) R.G) (hd : W.mem (R.old d) R.G)
    (ce : Cap V a d e) : W.mem (R.old e) R.G := by
  have pr := R.product.2.2.2.1
  have he := cap_mem pr.1 (positive ha).1 (positive hd).1 ce
  obtain ⟨p,hp,⟨u,du,zu⟩,⟨v,dv,zv⟩⟩ := R.directed a d ha hd
  obtain ⟨w,dw⟩ := difference V.laws p e
  have mp := (positive hp).1
  have diff := pr.1.2.2.1
  refine weaken hp he ⟨w,dw,?_⟩
  apply split_null V.laws pr (diff _ _ _ mp he dw) (diff _ _ _ mp (positive ha).1 du) zu
  intro y hy dy
  have sub : V.sub y v := by
    intro z hz
    obtain ⟨h,nu⟩ := (dy z).mp hz
    obtain ⟨pz,ne⟩ := (dw z).mp h
    exact (dv _).mpr ⟨pz,fun dz => nu ((du _).mpr ⟨pz,fun az => ne ((ce z).mpr ⟨az,dz⟩)⟩)⟩
  have hv := diff _ _ _ mp (positive hd).1 dv
  exact V.laws.ext _ _ fun z => ⟨fun m => zv ▸ mono _ _ hy hv sub _ m,
    fun m => (V.laws.empty_spec _ m).elim⟩

theorem reject (mono : Mono V R.events R.ν)
    (ha : W.mem (R.old a) R.G) (hd : W.mem (R.old d) R.G)
    (dis : Disjoint V.toSets a d) : False := by
  have both' := both (e := V.empty) mono ha hd (fun z =>
    ⟨fun m => (V.laws.empty_spec _ m).elim,fun h => (dis z h.1 h.2).elim⟩)
  exact (positive both').2 R.product.2.2.2.1.2.2.2.1

theorem decide_family (mono : Mono V R.events R.ν) (mp : V.Map p V.omega R.events)
    (un : UnionSeq V.toSets p a) :
    (∃ i, V.mem i V.omega ∧ W.mem (R.old (V.app p i)) R.G) ∨
      ∃ d, W.mem (R.old d) R.G ∧ Disjoint V.toSets d a := by
  have pr := R.product.2.2.2.1
  have ha := pr.1.2.2.2 _ _ mp un
  obtain ⟨_,mg⟩ := pr.2.1
  obtain ⟨T,hT⟩ := V.cut R.events (push R.ν (push p (push V.omega (push a (V.env V.empty)))))
    (fun z => (∃ u, V.atPair (z 1) (z 0) u ∧ u ≠ z 5) ∧
      ((∃ i d, V.mem i (z 3) ∧ V.atPair (z 2) i d ∧ V.sub (z 0) d) ∨
        Disjoint V.toSets (z 0) (z 4))) (by unfold Disjoint; sets16410)
  have eq (r) : V.mem r T ↔ Positive V.toSets R.events R.ν r ∧
      ((∃ i, V.mem i V.omega ∧ V.sub r (V.app p i)) ∨ Disjoint V.toSets r a) := by
    refine (hT r).trans ⟨?_,?_⟩
    · rintro ⟨m,⟨u,pu,nu⟩,h⟩
      refine ⟨⟨m,fun h => nu ((map_at mg pu).symm.trans h)⟩,Or.imp_left ?_ h⟩
      rintro ⟨i,d,hi,pd,off⟩
      exact ⟨i,hi,(show V.app p i = d from map_at mp pd).symm ▸ off⟩
    rintro ⟨⟨m,ne⟩,h⟩
    exact ⟨m,⟨_,(mg.2 _ m).2,ne⟩,h.imp_left (fun ⟨i,hi,off⟩ => ⟨i,_,hi,(mp.2 _ hi).2,off⟩)⟩
  have dens : Dense V.toSets R.events R.ν T := by
    refine ⟨fun _ h => ((eq _).mp h).1,?_⟩
    intro r hr
    have stronger (s) (sub : V.sub s r) : Stronger V.toSets R.ν s r :=
      ⟨V.empty,fun z => ⟨fun m => (V.laws.empty_spec _ m).elim,
        fun h => (h.2 (sub z h.1)).elim⟩,pr.2.2.2.1⟩
    obtain ⟨t,ht⟩ := V.relate V.omega R.events (push p (V.env r))
      (fun z => ∃ d, V.atPair (z 2) (z 0) d ∧ Cap V (z 3) d (z 1))
      (by unfold Cap; sets16410)
    obtain ⟨f,mf,hf⟩ := select ht (by
      intro i hi
      obtain ⟨v,hv,cv⟩ := cap_event pr.1 hr.1 (mp.2 _ hi).1
      exact ⟨v,hv,_,(mp.2 _ hi).2,cv⟩)
    have cap (i) (hi : V.mem i V.omega) : Cap V r (V.app p i) (V.app f i) := by
      obtain ⟨d,pd,c⟩ := hf i hi
      rw [show V.app p i = d from map_at mp pd]
      exact c
    by_cases some : ∃ i, V.mem i V.omega ∧ V.app R.ν (V.app f i) ≠ V.empty
    · obtain ⟨i,hi,h⟩ := some
      exact ⟨_,(eq _).mpr ⟨⟨(mf.2 _ hi).1,h⟩,.inl ⟨i,hi,fun z m => ((cap i hi z).mp m).2⟩⟩,
        stronger _ (fun z m => ((cap i hi z).mp m).1)⟩
    obtain ⟨v,hv,cv⟩ := cap_event pr.1 hr.1 ha
    have zero : V.app R.ν v = V.empty := by
      apply countable_zero pr mono mf (fun i hi => Classical.byContradiction fun h => some ⟨i,hi,h⟩)
      intro z
      rw [cv,un]
      exact ⟨fun ⟨h,i,hi,m⟩ => ⟨i,hi,(cap i hi z).mpr ⟨h,m⟩⟩,fun ⟨i,hi,m⟩ =>
        ⟨((cap i hi z).mp m).1,i,hi,((cap i hi z).mp m).2⟩⟩
    obtain ⟨u,du⟩ := difference V.laws r v
    have hu := pr.1.2.2.1 _ _ _ hr.1 hv du
    refine ⟨u,(eq _).mpr ⟨⟨hu,fun bad => hr.2 ?_⟩,.inr ?_⟩,stronger _ (fun z h => ((du _).mp h).1)⟩
    · exact split_null V.laws pr hr.1 hv zero (fun w _ dw =>
        (V.laws.ext u w (fun z => (du z).trans (dw z).symm)) ▸ bad)
    exact fun z h m => ((du z).mp h).2 ((cv _).mpr ⟨((du z).mp h).1,m⟩)
  obtain ⟨r,rt,gr⟩ := R.meets _ dens
  rcases ((eq _).mp rt).2 with ⟨i,hi,s⟩|off
  · exact .inl ⟨i,hi,increase gr (mp.2 _ hi).1 s⟩
  exact .inr ⟨r,gr,off⟩

theorem reader (R : RandomOver V W k) (mono : Mono V R.events R.ν) :
    Reader V R.space R.events (fun d => W.mem (R.old d) R.G) := by
  have pr := R.product.2.2.2.1
  have sub (d) (hd : V.mem d R.events) : V.sub d R.space :=
    (V.laws.power_spec _ _).mp (pr.1.1 _ hd)
  obtain ⟨p,gp⟩ := R.nonempty
  refine ⟨increase gp pr.1.2.1 (sub _ (positive gp).1),fun h => (positive h).2 pr.2.2.2.1,
    fun h e s => increase h e s,?_,?_,fun ha hd cap => both mono ha hd cap⟩
  · intro a d ha dd
    refine ⟨fun h g => reject mono h g (fun z m => ((dd z).mp m).2),?_⟩
    intro na
    obtain ⟨t,ht⟩ := V.relate V.omega R.events (V.env a)
      (fun z => z 1 = z 2) (by sets16410)
    obtain ⟨f,mf,hf⟩ := select ht (fun _ _ => ⟨a,ha,rfl⟩)
    change ∀ i, V.mem i V.omega → V.app f i = a at hf
    have un : UnionSeq V.toSets f a := by
      intro z
      exact ⟨fun m => ⟨_,V.laws.infinity.1.1,(hf _ V.laws.infinity.1.1).symm ▸ m⟩,
        fun ⟨i,hi,m⟩ => hf i hi ▸ m⟩
    rcases decide_family (R := R) mono mf un with ⟨i,hi,h⟩|⟨e,ge,off⟩
    · exact (na (hf i hi ▸ h)).elim
    exact increase ge (pr.1.2.2.1 _ _ _ pr.1.2.1 ha dd)
      (fun z m => (dd z).mpr ⟨sub _ (positive ge).1 _ m,off _ m⟩)
  intro f a mf un
  refine ⟨fun h => ?_,fun ⟨i,hi,h⟩ =>
    increase h (pr.1.2.2.2 _ _ mf un) (fun z m => (un z).mpr ⟨i,hi,m⟩)⟩
  exact (decide_family (R := R) mono mf un).resolve_right
    (fun ⟨d,hd,off⟩ => reject mono hd h off)

end
end IU11121.Spectra.Recursive.Fresh
