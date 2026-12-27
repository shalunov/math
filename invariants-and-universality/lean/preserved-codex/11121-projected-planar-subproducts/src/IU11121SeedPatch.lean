import IU11121AtomChoice
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Forcing IU11121.Extension

def PairGeometry (V : ZFCModel.{0}) (i b l e k X Y : V.obj) :=
  ∀ a, V.mem a e →
    (¬ AE V.toSets i b l (NullSection V i l a) →
      ∃ n, V.mem n k ∧ V.atPair a (V.app X n) (V.app Y n)) ∧
    (AE V.toSets i b l (NullSection V i l a) →
      ∃ h, V.sub h k ∧ V.AtMost h V.omega ∧
        ∀ n, V.mem n k → V.atPair a (V.app X n) (V.app Y n) → V.mem n h)

theorem remove_pair_hits (lb : Leb V.toSets i b l) (na : Atomless V.toSets i l)
    (pg : PartialGraph V k i X Y s r) (geom : PairGeometry V i b l e k X Y)
    (ha : V.mem a e) (nil : AE V.toSets i b l (NullSection V i l a)) :
    ∃ h, V.mem h b ∧ V.app l h = V.empty ∧
      ∀ z, V.mem z s → V.atPair a z (V.app r z) → V.mem z h := by
  obtain ⟨mx,ix,_,_,_,im,_,_,rr⟩ := pg
  obtain ⟨w,wk,sm,wv⟩ := (geom _ ha).2 nil
  obtain ⟨h,eq,ih⟩ := bij_image mx ix wk
  have hi : V.sub h i := by
    intro z m
    obtain ⟨n,hn,rfl⟩ := (ih _).mp m
    exact (mx.2 _ (wk _ hn)).1
  have ct := ZFCModel.trans (M := V) (sym_bound eq) sm
  obtain ⟨m,t⟩ := countable_null lb.1 lb.2.1 na hi ct
  refine ⟨h,m,t,?_⟩
  intro z mz u
  obtain ⟨n,hn,rfl⟩ := (im _).mp mz
  rw [rr _ hn] at u
  exact (ih _).mpr ⟨n,wv _ hn u,rfl⟩

theorem patch_null (lb : Leb V.toSets i b l) (na : Atomless V.toSets i l)
    (pg : PartialGraph V k i X Y s r) (geom : PairGeometry V i b l e k X Y)
    (std : Standard V.toSets i b y c) (ker : Kernel V.toSets i b y c Q)
    (sam : Sampler V.toSets i b l y c Q w e t) (pr : Product V.toSets i b y c p d)
    (atoms : AE V.toSets i b l (fun z => HasAtom V.toSets y (V.app Q z)))
    (mg : V.Map g i y)
    (base : ∀ z, V.mem z i → ¬ V.mem z s → HasAtom V.toSets y (V.app Q z) →
      V.app (V.app Q z) (V.singleton (V.app g z)) ≠ V.empty)
    (tr : ∀ z, V.mem z s → V.app g z = V.app t (V.ordered z (V.app r z)))
    (ha : V.mem a d) (nil : AE V.toSets i b l (VerticalNull V.toSets y Q a)) :
    AE V.toSets i b l (fun z => ¬ V.atPair a z (V.app g z)) := by
  obtain ⟨v,f,_,hv,mf,_,read,sections',equiv,_⟩ := sampler_events lb.1.2.1 std.2.1 pr sam ha
  obtain ⟨h,mh,zh,cover⟩ := remove_pair_hits lb na pg geom hv ((equiv _).mp nil)
  obtain ⟨u,mu,zu,atm⟩ := atoms
  obtain ⟨q,mq,zq,sec⟩ := nil
  obtain ⟨a₁,c₁⟩ := union_set V u q
  obtain ⟨m₁,z₁⟩ := null_cup lb.2.1 mu mq zu zq c₁
  obtain ⟨a₂,c₂⟩ := union_set V a₁ h
  obtain ⟨m₂,z₂⟩ := null_cup lb.2.1 m₁ mh z₁ zh c₂
  refine ⟨_,m₂,z₂,?_⟩
  intro z hz out hit
  by_cases inz : V.mem z s
  · rw [tr _ inz] at hit
    exact out ((c₂ _).mpr (.inr (cover _ inz
      ((read _ _ hz (pg.2.2.2.2.2.2.1.2 _ inz).1).mpr hit))))
  have aq := fun m => out ((c₂ _).mpr (.inl ((c₁ _).mpr m)))
  obtain ⟨j,sj,nil'⟩ := sec _ hz (fun m => aq (.inr m))
  have eq := section_eq sj (sections' z hz).1
  have mj : V.mem j c := eq.symm ▸ (mf.2 z hz).1
  have mz := (mg.2 z hz).1
  have sub : V.sub (V.singleton (V.app g z)) j := by
    intro w hw
    rw [(singleton_iff V.laws _ _).mp hw]
    exact (sj _).mpr ⟨mz,hit⟩
  have le := IU11122.measure_mono (ker.2.1 z hz) (standard_singleton lb.1 std mz) mj sub
  rw [nil'] at le
  exact base z hz inz (atm z hz (fun m => aq (.inl m))) (empty_bound (V := V) le)

end
end IU11121.Spectra
