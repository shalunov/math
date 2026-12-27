import IU11121DiagramClosure
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem DiagramSet.joins (db : DiagramSet V i p Q L b) (pool : Pool V p L)
    (mf : V.Map f V.omega b) (un : UnionSeq V.toSets f a) : V.mem a b := by
  obtain ⟨R,hR⟩ := V.relate V.omega (V.power L)
    (push f (push i (push p (push Q (push L (V.env V.omega))))))
    (fun z => ∃ e, V.atPair (z 2) (z 0) e ∧ Recorded V (z 3) (z 4) (z 5) (z 6) (z 7) (z 1) e)
    (by exact D.some ((D.atPair V 6 1 0).both (dRecorded V 7 8 9 10 11 2 0)))
  obtain ⟨g,mg,rg⟩ := select hR (by
    intro n hn
    obtain ⟨s,h⟩ := ((db _).mp (mf.2 _ hn).1).2
    exact ⟨s,(V.laws.power_spec _ _).mpr h.1,_,(mf.2 _ hn).2,h⟩)
  have rec' (n) (hn : V.mem n V.omega) :
      Recorded V i p Q L V.omega (V.app g n) (V.app f n) := by
    obtain ⟨e,fe,he⟩ := rg n hn
    change V.atPair f n e at fe
    rw [map_at mf fe]
    exact he
  obtain ⟨s,sl,sm,all⟩ := Extension.union_bound (V := V) ⟨V.omega_card,.inl rfl⟩
    (fun _ h => h) mg (fun _ hn => (rec' _ hn).2.1)
  obtain ⟨j,hj⟩ := V.cut b (push f (V.env V.omega))
    (fun z => ∃ n, V.mem n (z 2) ∧ V.atPair (z 1) n (z 0)) (by sets16410)
  have codes (e) : V.mem e j ↔ ∃ n, V.mem n V.omega ∧ V.app f n = e := by
    constructor
    · intro h
      obtain ⟨_,n,hn,m⟩ := (hj _).mp h
      exact ⟨n,hn,map_at mf m⟩
    rintro ⟨n,hn,rfl⟩
    exact (hj _).mpr ⟨(mf.2 _ hn).1,n,hn,(mf.2 _ hn).2⟩
  have joint : Combines V a j := by
    intro z
    rw [un]
    refine ⟨fun ⟨n,hn,m⟩ => ⟨_,(codes _).mpr ⟨n,hn,rfl⟩,m⟩,?_⟩
    rintro ⟨e,he,m⟩
    obtain ⟨n,hn,rfl⟩ := (codes _).mp he
    exact ⟨n,hn,m⟩
  have jp : V.sub j (V.power p) := fun e h =>
    (V.laws.power_spec _ _).mpr ((db _).mp ((hj e).mp h).1).1
  have jl := (pool _).mpr (.inr ((V.laws.power_spec _ _).mpr jp))
  have ap : V.sub a p := by
    intro z hz
    obtain ⟨e,he,m⟩ := (joint _).mp hz
    exact (V.laws.power_spec _ _).mp (jp _ he) _ m
  obtain ⟨t,tl,tm,st,jt⟩ := enlarge sl sm jl
  obtain ⟨r,rl,rm,tr,ar⟩ := enlarge tl tm (pool.event ap)
  have into (n) (hn : V.mem n V.omega) : V.sub (V.app g n) r :=
    fun _ h => tr _ (st _ (all n hn _ h))
  have jr : V.sub j r := by
    intro e he
    obtain ⟨n,hn,rfl⟩ := (codes _).mp he
    exact into n hn _ (rec' n hn).2.2.1
  refine (db a).mpr ⟨ap,r,rl,rm,ar,?_⟩
  intro x y v hx hy hv
  refine (hv.2.2.2.2 a j ar (tr _ jt) jr joint).trans (Iff.trans ?_ (joint _).symm)
  refine exists_congr fun e => and_congr_right fun he => ?_
  obtain ⟨n,hn,rfl⟩ := (codes _).mp he
  exact (rec' n hn).2.2.2 x y v hx hy (hv.shrink (into n hn))

theorem DiagramSet.sigma (db : DiagramSet V i p Q L b) (pool : Pool V p L)
    (pr : ProdSet V.toSets i i p) : Sigma V.toSets p b := by
  refine ⟨fun a ha => (V.laws.power_spec _ _).mpr ((db _).mp ha).1,
    (db p).mpr ⟨fun _ h => h,V.singleton p,?_,countable_one V _,
      (Forcing.singleton_iff V.laws p p).mpr rfl,?_⟩,
    fun _ _ _ => db.diff pool,fun _ _ => db.joins pool⟩
  · intro t ht
    rw [(Forcing.singleton_iff V.laws _ _).mp ht]
    exact pool.event (fun _ h => h)
  intro x y v hx hy hv
  exact iff_of_true (hv.1 ((Forcing.singleton_iff V.laws p p).mpr rfl)) ((prod_mem pr).mpr ⟨hx,hy⟩)

end
end IU11121.Spectra
