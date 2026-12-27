import IU11121IntervalSets
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

def Distribution (V : ZFCModel.{0}) (x b g l i d μ : V.obj) :=
  Probability V.toSets i d μ ∧ ∀ a, V.mem a d →
    ∃ t, V.mem t b ∧ Pre V.toSets x l a t ∧ V.app μ a = V.app g t

def Readable (V : ZFCModel.{0}) (x b l a : V.obj) :=
  ∃ t, V.mem t b ∧ Pre V.toSets x l a t

theorem read_sigma (sig : Sigma V.toSets x b) (sg : Sigma V.toSets i d)
    (ml : V.Map l x y) (hi : Readable V x b l i)
    (code : ∀ a, V.mem a u ↔ V.mem a d ∧ Readable V x b l a) : Sigma V.toSets i u := by
  refine ⟨fun _ m => sg.1 _ ((code _).mp m).1,(code _).mpr ⟨sg.2.1,hi⟩,?_,?_⟩
  · intro r s v hr hs df
    obtain ⟨rd,a,ha,pa⟩ := (code _).mp hr
    obtain ⟨sd,t,ht,pt⟩ := (code _).mp hs
    obtain ⟨z,dz⟩ := difference V.laws a t
    refine (code _).mpr ⟨sg.2.2.1 _ _ _ rd sd df,z,sig.2.2.1 _ _ _ ha ht dz,?_⟩
    intro w; rw [dz,pa,pt,df]; tauto
  intro p a mp un
  have md : V.Map p V.omega d := ⟨mp.1,fun _ h => ⟨((code _).mp (mp.2 _ h).1).1,(mp.2 _ h).2⟩⟩
  obtain ⟨q,mq,hq⟩ := gather (V := V) (c := b) ml mp (fun _ h => ((code _).mp (mp.2 _ h).1).2)
  obtain ⟨t,ht,ut⟩ := union_event (V := V) sig mq
  refine (code _).mpr ⟨sg.2.2.2 _ _ md un,t,ht,fun z => ?_⟩
  rw [ut,un]
  exact ⟨fun ⟨n,hn,m⟩ => ⟨((hq _ hn _).mp m).1,n,hn,((hq _ hn _).mp m).2⟩,
    fun ⟨zx,n,hn,h⟩ => ⟨n,hn,(hq _ hn _).mpr ⟨zx,h⟩⟩⟩

theorem pre_eq (h : Pre V.toSets x l a t) (k : Pre V.toSets x l a u) : t = u :=
  V.laws.ext _ _ (fun z => (h z).trans (k z).symm)

variable (P : Data V j x b c f g)
include P
theorem distribute (sg : Sigma V.toSets i d) (ml : V.Map l x y)
    (all : ∀ a, V.mem a d → Readable V x b l a)
    (norm : Pre V.toSets x l i s) (full : V.app g s = V.app g x) :
    ∃ μ, Distribution V x b g l i d μ := by
  obtain ⟨r,mg⟩ := P.ext.1
  obtain ⟨T,hT⟩ := V.relate d r (push b (push x (push l (V.env g)))) (fun z =>
    ∃ t, V.mem t (z 2) ∧ Pull V (z 3) (z 4) (z 0) t ∧ V.atPair (z 5) t (z 1))
    (by unfold Pull; sets16410)
  obtain ⟨μ,mμ,e⟩ := select hT (by
    intro a ha
    obtain ⟨t,ht,pr⟩ := all _ ha
    exact ⟨_,(mg.2 _ ht).1,t,ht,(pull_iff (V := V) ml).mpr pr,(mg.2 _ ht).2⟩)
  have spec (a) (ha : V.mem a d) :
      ∃ t, V.mem t b ∧ Pre V.toSets x l a t ∧ V.app μ a = V.app g t := by
    obtain ⟨t,ht,pr,v⟩ := e a ha
    exact ⟨t,ht,(pull_iff (V := V) ml).mp pr,(map_at mg v).symm⟩
  have val {a t} (ha : V.mem a d) (pr : Pre V.toSets x l a t) : V.app μ a = V.app g t := by
    obtain ⟨u,_,pu,eq⟩ := spec a ha
    rwa [← pre_eq (V := V) pu pr]
  refine ⟨μ,⟨sg,⟨_,mμ⟩,?_,?_,?_,?_,?_⟩,spec⟩
  · intro a ha
    obtain ⟨t,ht,_,eq⟩ := spec a ha
    rw [eq]; exact P.cut ht
  · have emp := sg.2.2.1 i i V.empty sg.2.1 sg.2.1 (fun z =>
      iff_of_false (V.laws.empty_spec _) (fun m => m.2 m.1))
    exact (val emp (t := V.empty) (fun _ =>
      iff_of_false (V.laws.empty_spec _) (fun m => V.laws.empty_spec _ m.2))).trans P.empty
  · rw [val sg.2.1 norm,full]; exact P.full
  · intro a h t ha hh dis un
    obtain ⟨r,hr,pr,er⟩ := spec a ha
    obtain ⟨u,hu,pu,eu⟩ := spec h hh
    obtain ⟨z,_,uz⟩ := event_cup P.alg hr hu
    have ht : V.mem t d := by
      obtain ⟨m,dm⟩ := difference V.laws i a
      obtain ⟨n,dn⟩ := difference V.laws m h
      apply sg.2.2.1 _ _ _ sg.2.1 (sg.2.2.1 _ _ _ (sg.2.2.1 _ _ _ sg.2.1 ha dm) hh dn)
      intro w
      have asub := (V.laws.power_spec _ _).mp (sg.1 _ ha) w
      have hsub := (V.laws.power_spec _ _).mp (sg.1 _ hh) w
      rw [un,dn,dm]; tauto
    have pz : Pre V.toSets x l t z := fun w => by rw [uz,pr,pu,un]; tauto
    rw [er,eu,val ht pz]
    exact P.additive hr hu (fun _ m k => dis _ ((pr _).mp m).2 ((pu _).mp k).2) uz
  intro p a mp inc un q
  obtain ⟨w,mw,read⟩ := gather (V := V) (c := b) ml mp (fun _ h => all _ (mp.2 _ h).1)
  obtain ⟨t,_,ut⟩ := union_event (V := V) P.alg.2.1 mw
  have it : Inc V.toSets w := fun n hn z hz =>
    (read _ (V.laws.infinity.1.2 _ hn) _).mpr ⟨((read _ hn _).mp hz).1,inc n hn _ ((read _ hn _).mp hz).2⟩
  have pre : Pre V.toSets x l a t := by
    intro z; rw [ut,un]
    exact ⟨fun ⟨n,hn,m⟩ => ⟨((read _ hn _).mp m).1,n,hn,((read _ hn _).mp m).2⟩,
      fun ⟨zx,n,hn,h⟩ => ⟨n,hn,(read _ hn _).mpr ⟨zx,h⟩⟩⟩
  rw [val (sg.2.2.2 _ _ mp un) pre,P.continuous mw it ut]
  exact exists_congr fun n => and_congr_right fun hn => by rw [val (mp.2 _ hn).1 (read _ hn)]

end
end IU11121.ProductSpace
