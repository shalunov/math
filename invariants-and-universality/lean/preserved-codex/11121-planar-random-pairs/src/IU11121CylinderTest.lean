import IU11121RealTracks
set_option maxHeartbeats 9000000
set_option maxRecDepth 3500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
open IU11121.Extension (Controls)
open IU11121.Forcing (Intersection intersection)
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {A B C D E F K L M : N V}

variable {b' c' f' g' : V.obj}
variable (P : Data V j x b c f g) (Q : Data V i y b' c' f' g') (L' : Lens V j x i y h p)

variable {W : ZFCModel.{0}} (R : RandomOver V W k) (G : Data V R.bits R.space R.events c f R.ν)

variable {F' : W.obj}

def FailureAt (V : ZFCModel.{0}) (y u a f n d : V.obj) :=
  ∀ r, V.mem r d ↔ V.mem r y ∧ ∃ z v, V.mem z u ∧ V.atPair f z n ∧ V.atPair a z v ∧ ¬ V.atPair r z v

theorem failure_code (alg : Algebra V i y b') (ui : V.sub u i) (ma : V.Map a u V.two)
    (mf : V.Map f u V.omega) (inj : V.InjOn f u) :
    ∃ p, V.Map p V.omega b' ∧ ∀ n, V.mem n V.omega → FailureAt V y u a f n (V.app p n) := by
  obtain ⟨T,hT⟩ := V.relate V.omega b' (push y (push u (push a (V.env f))))
    (fun z => FailureAt V (z 2) (z 3) (z 4) (z 5) (z 0) (z 1)) (by unfold FailureAt; sets16410)
  obtain ⟨p,mp,pn⟩ := select hT (by
    intro n _
    by_cases ex : ∃ z, V.mem z u ∧ V.atPair f z n
    · obtain ⟨z,hz,zn⟩ := ex
      obtain ⟨e,he,be⟩ := bit_meas alg (ui _ hz) (ma.2 _ hz).1
      obtain ⟨d,df⟩ := difference V.laws y e
      refine ⟨d,alg.2.1.2.2.1 _ _ _ alg.2.1.2.1 he df,fun r => (df r).trans ?_⟩
      constructor
      · rintro ⟨ry,ne⟩
        exact ⟨ry,z,_,hz,zn,(ma.2 _ hz).2,fun h =>
          ne ((be _).mpr ⟨ry,map_at ((alg.1 _).mp ry) h⟩)⟩
      rintro ⟨ry,w,v,hw,wn,e,no⟩
      change V.atPair f w n at wn
      obtain rfl := inj z w hz hw ((map_at mf zn).trans (map_at mf wn).symm)
      refine ⟨ry,?_⟩
      intro m
      have eq := ((be _).mp m).2.trans (map_at ma e)
      exact no (eq ▸ (((alg.1 _).mp ry).2 _ (ui _ hz)).2)
    exact ⟨_,event_empty alg,fun _ => iff_of_false (V.laws.empty_spec _)
      (fun ⟨_,z,_,hz,e,_⟩ => ex ⟨z,hz,e⟩)⟩)
  exact ⟨p,mp,pn⟩

include Q G in
theorem read_cylinder (arr : ArrayBit R F') (mh : V.Map h i R.bits) (ih : V.InjOn h i)
    (fin : FiniteSubset V.toSets u i) (ma : V.Map a u V.two) (cy : Cylinder V.toSets y u a d) :
    ReadsEvent R i h d ↔ ∀ z, V.mem z u → W.app F' (R.old (V.app h z)) = R.old (V.app a z) := by
  obtain ⟨p,mp,rp⟩ := project_map G.alg.1 Q.alg.1 mh
  have ls : Lens V R.bits R.space i y h p := ⟨mh,ih,mp,rp⟩
  refine ⟨read_basic_forward Q R G ls arr fin ma cy,?_⟩
  intro match'
  have hd := Q.alg.2.2.1 _ ⟨_,_,fin,ma,cy⟩
  obtain ⟨n,hn,eq⟩ := fin.2
  obtain ⟨w,mw,inj⟩ := ZFCModel.trans (M := V) (small_of_equinum eq) (sub_bound (V.omega_ord.1 _ hn))
  obtain ⟨q,mq,fail⟩ := failure_code Q.alg fin.1 ma mw inj
  obtain ⟨e,df⟩ := difference V.laws y d
  have un : UnionSeq V.toSets q e := by
    intro r
    rw [df,cy]
    constructor
    · rintro ⟨ry,no⟩
      have bad : ¬ ∀ z, V.mem z u → V.app r z = V.app a z := fun m => no ⟨ry,m⟩
      obtain ⟨z,hz,ne⟩ := not_forall.mp bad |>.imp fun _ => not_imp.mp
      have zw := mw.2 z hz
      exact ⟨_,zw.1,(fail _ zw.1 _).mpr ⟨ry,z,_,hz,zw.2,(ma.2 _ hz).2,fun m =>
        ne (map_at ((Q.alg.1 _).mp ry) m)⟩⟩
    rintro ⟨k,hk,m⟩
    obtain ⟨ry,z,_,hz,_,az,ne⟩ := (fail _ hk _).mp m
    exact ⟨ry,fun ok => ne ((ok.2 z hz).trans (map_at ma az) ▸ (((Q.alg.1 _).mp ry).2 _ (fin.1 _ hz)).2)⟩
  by_contra no
  obtain ⟨k,hk,t,gt,dr⟩ := (read_union Q R G ls mq un).mp ((read_negative Q R G ls hd df).mpr no)
  have pos := in_ground R gt
  obtain ⟨r,rt⟩ := inhabited_of_ne (V := V) (a := t) (fun e => pos.2 (by rw [e,G.empty]))
  obtain ⟨v,vm,_⟩ := dr r rt
  obtain ⟨_,z,_,hz,zk,_⟩ := (fail k hk _).mp vm
  obtain ⟨o,go,bit⟩ := (arr.2 _ _ (mh.2 _ (fin.1 _ hz)).1 (ma.2 _ hz).1).mp (match' z hz)
  apply no_separation R G gt go
  intro s st so
  obtain ⟨q',m,cp⟩ := dr s st
  obtain ⟨qy,z',_,hz',zk',av,no⟩ := (fail k hk _).mp m
  obtain rfl := inj _ _ hz hz' ((map_at mw zk).trans (map_at mw zk').symm)
  obtain ⟨sx,eq⟩ := (bit _).mp so
  have mq' := (Q.alg.1 _).mp qy
  have calc' := (copies_iff (V := V) mh ((G.alg.1 _).mp sx) mq' (fun _ m => m)
    (fun _ m => (mh.2 _ m).1)).mp cp _ (fin.1 _ hz)
  exact no ((calc'.trans (eq.trans (map_at ma av))) ▸ (mq'.2 _ (fin.1 _ hz)).2)

end
end IU11121.ProductSpace
