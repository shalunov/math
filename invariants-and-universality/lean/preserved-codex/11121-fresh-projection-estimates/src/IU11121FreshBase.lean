import IU11121Rows
import CountableFamilies16410
set_option maxHeartbeats 16000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.Recursive.Fresh

noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

def Cup (V : ZFCModel.{0}) (I A e : V.obj) : Prop :=
  ∀ z, V.mem z e ↔ ∃ i a, V.mem i I ∧ V.atPair A i a ∧ V.mem z a

theorem cup_iff (mA : V.Map A J b) (ij : V.sub I J) :
    Cup V I A e ↔ ∀ z, V.mem z e ↔ ∃ i, V.mem i I ∧ V.mem z (V.app A i) := by
  unfold Cup
  apply forall_congr'
  intro z
  refine iff_congr Iff.rfl ⟨?_,fun ⟨i,hi,hz⟩ => ⟨i,_,hi,(mA.2 _ (ij _ hi)).2,hz⟩⟩
  rintro ⟨i,d,hi,pp,hz⟩
  exact ⟨i,hi,map_at mA pp ▸ hz⟩

theorem countable (sig : Sigma V.toSets x b) (sm : V.AtMost I V.omega)
    (ne : ∃ i, V.mem i I) (mA : V.Map A I b) :
    ∃ e p, V.mem e b ∧ Cup V I A e ∧ V.Map p V.omega b ∧ UnionSeq V.toSets p e ∧
      ∀ n, V.mem n V.omega → ∃ i, V.mem i I ∧ V.app p n = V.app A i := by
  obtain ⟨q,mq,oq⟩ := onto_of_small sm ne
  obtain ⟨t,ht⟩ := V.relate V.omega b (push q (V.env A))
    (fun z => ∃ i, V.atPair (z 2) (z 0) i ∧ V.atPair (z 3) i (z 1)) (by sets16410)
  obtain ⟨p,mp,hp⟩ := select ht (fun n hn =>
    ⟨_,(mA.2 _ (mq.2 _ hn).1).1,_,(mq.2 _ hn).2,(mA.2 _ (mq.2 _ hn).1).2⟩)
  have eq (n) (hn : V.mem n V.omega) : V.app p n = V.app A (V.app q n) := by
    obtain ⟨i,hi,ha⟩ := hp n hn
    exact (map_at mA ha).symm.trans (congrArg _ (map_at mq hi).symm)
  obtain ⟨e,mem⟩ := V.cut x (push V.omega (V.env p))
    (fun z => ∃ n d, V.mem n (z 1) ∧ V.atPair (z 2) n d ∧ V.mem (z 0) d) (by sets16410)
  have un : UnionSeq V.toSets p e := by
    intro z
    refine (mem _).trans ⟨?_,fun ⟨n,hn,hz⟩ =>
      ⟨(V.laws.power_spec _ _).mp (sig.1 _ (mp.2 _ hn).1) _ hz,n,_,hn,(mp.2 _ hn).2,hz⟩⟩
    rintro ⟨_,n,d,hn,hd,hz⟩
    exact ⟨n,hn,map_at mp hd ▸ hz⟩
  have he := sig.2.2.2 _ _ mp un
  refine ⟨e,p,he,(cup_iff mA (fun _ h => h)).mpr ?_,mp,un,
    fun n hn => ⟨_,(mq.2 _ hn).1,eq n hn⟩⟩
  intro z
  rw [un]
  constructor
  · rintro ⟨n,hn,hz⟩
    exact ⟨_,(mq.2 _ hn).1,eq n hn ▸ hz⟩
  rintro ⟨i,hi,hz⟩
  obtain ⟨n,hn,rfl⟩ := oq _ hi
  exact ⟨n,hn,(eq n hn).symm ▸ hz⟩

def Meet (V : ZFCModel.{0}) (I A x e : V.obj) : Prop :=
  ∀ z, V.mem z e ↔ V.mem z x ∧ ∀ i a, V.mem i I → V.atPair A i a → V.mem z a

theorem meet_iff (mA : V.Map A J b) (ij : V.sub I J) :
    Meet V I A x e ↔ ∀ z, V.mem z e ↔ V.mem z x ∧ ∀ i, V.mem i I → V.mem z (V.app A i) := by
  unfold Meet
  apply forall_congr'
  intro z
  refine iff_congr Iff.rfl (and_congr Iff.rfl ⟨?_,?_⟩)
  · exact fun h i hi => h i _ hi (mA.2 _ (ij _ hi)).2
  exact fun h i a hi pp => map_at mA pp ▸ h i hi

theorem empty_event (sig : Sigma V.toSets x b) : V.mem V.empty b :=
  sig.2.2.1 _ _ _ sig.2.1 sig.2.1 (fun _ =>
    ⟨fun h => (V.laws.empty_spec _ h).elim,fun h => (h.2 h.1).elim⟩)

theorem slice_cup (sig : Sigma V.toSets x b) (sm : V.AtMost I V.omega)
    (mA : V.Map A J b) (ij : V.sub I J) :
    ∃ e, V.mem e b ∧ Cup V I A e := by
  by_cases ne : ∃ i, V.mem i I
  · obtain ⟨t,ht⟩ := V.relate I b (V.env A) (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
    obtain ⟨p,mp,hp⟩ := select ht (fun i hi => ⟨_,mA.2 _ (ij _ hi)⟩)
    obtain ⟨e,_,he,cu,_⟩ := countable sig sm ne mp
    refine ⟨e,he,(cup_iff mA ij).mpr ?_⟩
    intro z
    rw [(cup_iff mp (fun _ h => h)).mp cu]
    apply exists_congr
    exact fun i => and_congr_right fun hi => by rw [show V.app A i = V.app p i from map_at mA (hp _ hi)]
  exact ⟨_,empty_event sig,fun _ => ⟨fun h => (V.laws.empty_spec _ h).elim,
    fun ⟨i,_,hi,_⟩ => (ne ⟨i,hi⟩).elim⟩⟩

theorem slice_meet (sig : Sigma V.toSets x b) (sm : V.AtMost I V.omega)
    (mA : V.Map A J b) (ij : V.sub I J) :
    ∃ e, V.mem e b ∧ Meet V I A x e := by
  obtain ⟨t,ht⟩ := V.relate I b (push A (V.env x))
    (fun z => ∃ a, V.atPair (z 2) (z 0) a ∧ ∀ y, V.mem y (z 1) ↔ V.mem y (z 3) ∧ ¬V.mem y a)
    (by sets16410)
  obtain ⟨p,mp,hp⟩ := select ht (by
    intro i hi
    obtain ⟨d,df⟩ := difference V.laws x (V.app A i)
    exact ⟨d,sig.2.2.1 _ _ _ sig.2.1 (mA.2 _ (ij _ hi)).1 df,_,(mA.2 _ (ij _ hi)).2,df⟩)
  obtain ⟨v,hv,cv⟩ := slice_cup sig sm mp (fun _ h => h)
  obtain ⟨e,de⟩ := difference V.laws x v
  refine ⟨e,sig.2.2.1 _ _ _ sig.2.1 hv de,(meet_iff mA ij).mpr ?_⟩
  intro z
  have eq (i) (hi : V.mem i I) :
      V.mem z (V.app p i) ↔ V.mem z x ∧ ¬ V.mem z (V.app A i) := by
    obtain ⟨a,pa,da⟩ := hp i hi
    rw [show V.app A i = a from map_at mA pa]
    exact da z
  rw [de,(cup_iff mp (fun _ h => h)).mp cv]
  exact and_congr_right fun hx => ⟨fun h i hi => Classical.byContradiction fun n =>
    h ⟨i,hi,(eq i hi).mpr ⟨hx,n⟩⟩,fun h ⟨i,hi,m⟩ => ((eq i hi).mp m).2 (h i hi)⟩

end
end IU11121.Spectra.Recursive.Fresh
