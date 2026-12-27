import IU11121FreshReader
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Cheap (V : ZFCModel.{0}) (μ A u r : V.obj) : Prop :=
  ∀ e a, Cup V u A e → V.atPair μ e a → V.sub a r

def Guard (V : ZFCModel.{0}) (x L μ U A r E : V.obj) : Prop :=
  ∀ z, V.mem z E ↔ V.mem z x ∧ ∀ u, V.mem u L →
    (∀ i a, V.mem i u → V.atPair U i a → V.mem z a) → Cheap V μ A u r

theorem guard_event (sig : Sigma V.toSets x b)
    (sm : V.AtMost L V.omega) (fin : ∀ u, V.mem u L → V.sub u V.omega)
    (mU : V.Map U V.omega b) (μ A r : V.obj) :
    ∃ E, V.mem E b ∧ Guard V x L μ U A r E ∧
      ∀ H, Reader V x b H →
      (∀ u, V.mem u L → (∀ i, V.mem i u → H (V.app U i)) → Cheap V μ A u r) → H E := by
  obtain ⟨B,hB⟩ := V.cut L (push μ (push A (V.env r)))
    (fun z => ¬ Cheap V (z 1) (z 2) (z 0) (z 3)) (by unfold Cheap Cup; sets16410)
  change ∀ u, V.mem u B ↔ V.mem u L ∧ ¬ Cheap V μ A u r at hB
  have sub : V.sub B L := fun u hu => ((hB _).mp hu).1
  have smB := ZFCModel.trans (sub_bound sub) sm
  obtain ⟨T,hT⟩ := V.relate B b (push U (V.env x))
    (fun z => Meet V (z 0) (z 2) (z 3) (z 1)) (by unfold Meet; sets16410)
  change V.Rel B b T (fun u d => Meet V u U x d) at hT
  obtain ⟨p,mp,hp⟩ := select hT (fun u hu =>
    slice_meet sig (sub_bound (fin _ (sub _ hu))) mU (fin _ (sub _ hu)))
  obtain ⟨d,hd,cd⟩ := slice_cup sig smB mp (fun _ h => h)
  obtain ⟨E,de⟩ := difference V.laws x d
  refine ⟨E,sig.2.2.1 _ _ _ sig.2.1 hd de,?_,?_⟩
  · intro z
    rw [de,(cup_iff mp (fun _ h => h)).mp cd]
    refine and_congr_right fun hx => ⟨?_,?_⟩
    · intro h u hu hz
      apply Classical.byContradiction
      intro n
      have hb := (hB u).mpr ⟨hu,n⟩
      exact h ⟨u,hb,(hp _ hb _).mpr ⟨hx,hz⟩⟩
    rintro h ⟨u,hu,hz⟩
    exact ((hB u).mp hu).2 (h u (sub _ hu) ((hp _ hu _).mp hz).2)
  intro H rd safe
  apply (rd.diff hd de).mpr
  intro hit
  obtain ⟨u,hu,h⟩ := (rd.cup sig smB mp hd cd).mp hit
  have hl := sub _ hu
  apply ((hB u).mp hu).2
  apply safe u hl
  intro i hi
  exact rd.up h (mU.2 _ (fin _ hl _ hi)).1
    (fun z hz => ((hp _ hu z).mp hz).2 i _ hi (mU.2 _ (fin _ hl _ hi)).2)

def Window (V : ZFCModel.{0}) (I U A E F : V.obj) : Prop :=
  ∀ z, V.mem z F ↔ V.mem z E ∧
    ∃ i u a, V.mem i I ∧ V.atPair U i u ∧ V.atPair A i a ∧ V.mem z u ∧ V.mem z a

theorem window_iff (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (sub : V.sub I V.omega) :
    Window V I U A E F ↔ ∀ z, V.mem z F ↔ V.mem z E ∧
      ∃ i, V.mem i I ∧ V.mem z (V.app U i) ∧ V.mem z (V.app A i) := by
  unfold Window
  apply forall_congr'
  intro z
  refine iff_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨i,u,a,hi,pu,pa,hu,ha⟩
    exact ⟨i,hi,map_at mU pu ▸ hu,map_at mA pa ▸ ha⟩
  rintro ⟨i,hi,hu,ha⟩
  exact ⟨i,_,_,hi,(mU.2 _ (sub _ hi)).2,(mA.2 _ (sub _ hi)).2,hu,ha⟩

def Cap (V : ZFCModel.{0}) (a d e : V.obj) : Prop :=
  ∀ z, V.mem z e ↔ V.mem z a ∧ V.mem z d

theorem cap_event (sig : Sigma V.toSets x b) (ha : V.mem a b) (hd : V.mem d b) :
    ∃ e, V.mem e b ∧ Cap V a d e := by
  obtain ⟨u,du⟩ := difference V.laws a d
  obtain ⟨e,de⟩ := difference V.laws a u
  refine ⟨e,sig.2.2.1 _ _ _ ha (sig.2.2.1 _ _ _ ha hd du) de,fun z => ?_⟩
  rw [de,du]
  exact ⟨fun ⟨h,n⟩ => ⟨h,Classical.byContradiction fun m => n ⟨h,m⟩⟩,
    fun ⟨h,m⟩ => ⟨h,fun n => n.2 m⟩⟩

theorem window_event (sig : Sigma V.toSets x b) (hE : V.mem E b)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (sub : V.sub I V.omega) :
    ∃ F, V.mem F b ∧ Window V I U A E F := by
  obtain ⟨t,ht⟩ := V.relate V.omega b (push U (V.env A))
    (fun z => ∃ u a, V.atPair (z 2) (z 0) u ∧ V.atPair (z 3) (z 0) a ∧ Cap V u a (z 1))
    (by unfold Cap; sets16410)
  obtain ⟨p,mp,hp⟩ := select ht (by
    intro i hi
    obtain ⟨e,he,ce⟩ := cap_event sig (mU.2 _ hi).1 (mA.2 _ hi).1
    exact ⟨e,he,_,_,(mU.2 _ hi).2,(mA.2 _ hi).2,ce⟩)
  obtain ⟨v,hv,cv⟩ := slice_cup sig (sub_bound sub) mp sub
  obtain ⟨F,hF,cF⟩ := cap_event sig hE hv
  refine ⟨F,hF,(window_iff mU mA sub).mpr ?_⟩
  intro z
  rw [cF,(cup_iff mp sub).mp cv]
  refine and_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_)
  obtain ⟨u,a,pu,pa,c⟩ := hp i (sub _ hi)
  rw [show V.app U i = u from map_at mU pu,show V.app A i = a from map_at mA pa]
  exact c z

theorem window_hit {H : V.obj → Prop}
    (rd : Reader V x b H) (sig : Sigma V.toSets x b) (hE : V.mem E b)
    (mU : V.Map U V.omega b) (mA : V.Map A V.omega b) (hF : V.mem F b)
    (win : Window V V.omega U A E F) (gE : H E)
    (hit : ∃ i, V.mem i V.omega ∧ H (V.app U i) ∧ H (V.app A i)) : H F := by
  obtain ⟨i,hi,gu,ga⟩ := hit
  obtain ⟨v,hv,cv⟩ := cap_event sig (mU.2 _ hi).1 (mA.2 _ hi).1
  obtain ⟨e,_,ce⟩ := cap_event sig hE hv
  refine rd.up (rd.both gE (rd.both gu ga cv) ce) hF ?_
  intro z hz
  obtain ⟨h,l⟩ := (ce z).mp hz
  exact ((window_iff mU mA (fun _ h => h)).mp win z).mpr ⟨h,i,hi,(cv _).mp l⟩

end
end IU11121.Spectra.Recursive.Fresh
