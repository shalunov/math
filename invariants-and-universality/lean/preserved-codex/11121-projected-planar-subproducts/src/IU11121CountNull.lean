import IU11121RealSingleton
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Forcing IU11121.Extension
theorem null_cup (pr : Probability V.toSets i b μ)
    (ma : V.mem a b) (md : V.mem d b) (za : V.app μ a = V.empty)
    (zd : V.app μ d = V.empty) (cup : UnionOf V.toSets a d t) :
    V.mem t b ∧ V.app μ t = V.empty := by
  have m := sigma_cup pr.1 ma md cup
  refine ⟨m,split_null V.laws pr m ma za ?_⟩
  intro u hu du
  have sub := IU11122.measure_mono pr hu md (fun z h =>
    ((cup _).mp ((du z).mp h).1).resolve_left ((du z).mp h).2)
  rw [zd] at sub
  exact empty_bound (V := V) sub

theorem null_sequence (pr : Probability V.toSets i b μ)
    (m : V.Map f V.omega b) (zero : ∀ n, V.mem n V.omega → V.app μ (V.app f n) = V.empty)
    (un : UnionSeq V.toSets f t) : V.mem t b ∧ V.app μ t = V.empty := by
  obtain ⟨J,h⟩ := V.cut b (push μ (V.env V.empty)) (fun z => V.atPair (z 1) (z 0) (z 2))
    (by int16410)
  have jj (a) : V.mem a J ↔ V.mem a b ∧ V.app μ a = V.empty :=
    (h a).trans (and_congr_right fun ma => null_iff pr ma)
  have mf : V.Map f V.omega J := ⟨m.1,fun n hn =>
    ⟨(jj _).mpr ⟨(m.2 _ hn).1,zero n hn⟩,(m.2 _ hn).2⟩⟩
  obtain ⟨q,mq,inc,read⟩ := prefix_maps mf (by
    intro a d u ha hd cup
    obtain ⟨ma,za⟩ := (jj _).mp ha
    obtain ⟨md,zd⟩ := (jj _).mp hd
    exact (jj _).mpr (null_cup pr ma md za zd cup))
  have mb := map_widen (b := b) mq (fun a ha => ((jj a).mp ha).1)
  refine ⟨pr.1.2.2.2 _ _ m un,empty_bound (V := V) ?_⟩
  intro z hz
  obtain ⟨n,hn,v⟩ := (pr.2.2.2.2.2.2 q t mb inc (prefix_un mf un read) z).mp hz
  exact ((jj _).mp (mq.2 _ hn).1).2 ▸ v

theorem countable_null (bi : BorelI V.toSets i b)
    (pr : Probability V.toSets i b μ) (na : Atomless V.toSets i μ)
    (si : V.sub s i) (sm : V.AtMost s V.omega) : V.mem s b ∧ V.app μ s = V.empty := by
  by_cases emp : s = V.empty
  · subst s
    exact ⟨sigma_empty pr.1,pr.2.2.2.1⟩
  obtain ⟨q,mq,oq⟩ := onto_of_small sm (inhabited_of_ne emp)
  obtain ⟨R,hR⟩ := V.relate V.omega b (V.env q) (fun e =>
    ∃ x, V.atPair (e 2) (e 0) x ∧ ∀ z, V.mem z (e 1) ↔ z = x) (by int16410)
  obtain ⟨f,mf,sf⟩ := select hR (fun n hn =>
    ⟨_,singleton_event bi (si _ (mq.2 n hn).1),_,(mq.2 _ hn).2,singleton_iff V.laws _⟩)
  have eq (n) (hn : V.mem n V.omega) : V.app f n = V.singleton (V.app q n) := by
    obtain ⟨x,hx,mem⟩ := sf n hn
    change V.atPair q n x at hx
    rw [map_at mq hx]
    exact V.laws.ext _ _ fun z => (mem z).trans (singleton_iff V.laws _ _).symm
  apply null_sequence pr mf
  · intro n hn
    rw [eq _ hn,na _ (si _ (mq.2 _ hn).1)]
  intro z
  constructor
  · intro m
    obtain ⟨n,hn,rfl⟩ := oq _ m
    exact ⟨n,hn,by rw [eq _ hn,singleton_iff V.laws]⟩
  rintro ⟨n,hn,m⟩
  rw [eq _ hn,singleton_iff V.laws] at m
  exact m.symm ▸ (mq.2 _ hn).1

theorem pair_atomless {W : ZFCModel.{0}} {R : RandomOver V W k} {F I B μ X Y : W.obj}
    (pair : RealPair R F l I B μ X Y) : Atomless W.toSets I μ := by
  obtain ⟨lb,_,_,_,_,_,_,P,rank,op,ds,_⟩ := pair
  intro t ht
  obtain ⟨a,ma,pa,eq⟩ := ds.2 _ (singleton_event lb.1 ht)
  obtain ⟨ct,_,sub,_⟩ := (op t).mp ht
  exact eq.trans (rank_atomless P rank ct sub ma
    (fun z h => (singleton_iff W.laws _ _).mp ((pa _).mp h).2))

end
end IU11121.Spectra
