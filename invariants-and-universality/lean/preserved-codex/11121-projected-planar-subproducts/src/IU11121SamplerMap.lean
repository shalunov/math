import IU11121SectionRead
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem cap_meas (sig : Sigma V.toSets x b) (ha : V.mem a b) (hd : V.mem d b) :
    ∃ t, V.mem t b ∧ ∀ z, V.mem z t ↔ V.mem z a ∧ V.mem z d := by
  obtain ⟨u,du⟩ := difference V.laws a d
  obtain ⟨t,dt⟩ := difference V.laws a u
  refine ⟨t,sig.2.2.1 _ _ _ ha (sig.2.2.1 _ _ _ ha hd du) dt,?_⟩
  intro z
  rw [dt,du]
  tauto

theorem first_map (base : Sigma V.toSets i b) (prod : Product V.toSets i b i b p d) :
    ∃ f, Meas V.toSets p d i b f ∧ ∀ x y, V.mem x i → V.mem y i →
      V.app f (V.ordered x y) = x := by
  obtain ⟨A,hA⟩ := V.relate p i (V.env p)
    (fun z => ∃ y, z 0 = V.ordered (z 1) y) (by sets16410)
  obtain ⟨f,mf,ev⟩ := select hA (by
    intro t ht
    obtain ⟨x,y,hx,_,eq⟩ := (prod.1 t).mp ht
    exact ⟨x,hx,y,eq⟩)
  have val (x y) (hx : V.mem x i) (hy : V.mem y i) : V.app f (V.ordered x y) = x := by
    obtain ⟨w,eq⟩ := ev _ ((prod.1 _).mpr ⟨x,y,hx,hy,rfl⟩)
    exact (ordered_inj (M := V) eq).1.symm
  refine ⟨f,⟨mf,?_⟩,val⟩
  intro a ha
  obtain ⟨s,pr⟩ := V.cartesian a i
  have sub := (V.laws.power_spec _ _).mp (base.1 _ ha)
  refine ⟨s,prod.2.2.1 _ ⟨_,_,ha,base.2.1,pr⟩,?_⟩
  intro t
  rw [pr]
  constructor
  · rintro ⟨x,y,hx,hy,rfl⟩
    exact ⟨(prod.1 _).mpr ⟨_,_,sub _ hx,hy,rfl⟩,by rwa [val _ _ (sub _ hx) hy]⟩
  rintro ⟨m,h⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := (prod.1 _).mp m
  exact ⟨x,y,by rwa [val _ _ hx hy] at h,hy,rfl⟩

theorem pair_map_meas (sig : Sigma V.toSets x b) (prod : Product V.toSets i c y d p e)
    (mf : Meas V.toSets x b i c f) (mg : Meas V.toSets x b y d g) :
    ∃ h, Meas V.toSets x b p e h ∧ ∀ z, V.mem z x →
      V.app h z = V.ordered (V.app f z) (V.app g z) := by
  obtain ⟨A,hA⟩ := V.relate x p (push f (V.env g))
    (fun s => ∃ a t, V.atPair (s 2) (s 0) a ∧ V.atPair (s 3) (s 0) t ∧
      s 1 = V.ordered a t) (by sets16410)
  obtain ⟨h,mh,vh⟩ := select hA (fun z hz => ⟨_,(prod.1 _).mpr
    ⟨_,_,(mf.1.2 _ hz).1,(mg.1.2 _ hz).1,rfl⟩,_,_,(mf.1.2 _ hz).2,(mg.1.2 _ hz).2,rfl⟩)
  have val (z) (hz : V.mem z x) : V.app h z = V.ordered (V.app f z) (V.app g z) := by
    obtain ⟨a,t,gf,gg,eq⟩ := vh _ hz
    change V.atPair f z a at gf
    change V.atPair g z t at gg
    rw [map_at mf.1 gf,map_at mg.1 gg]
    exact eq
  refine ⟨h,generated_read sig prod.2 mh ?_,val⟩
  rintro a ⟨r,s,hr,hs,pr⟩
  obtain ⟨u,hu,ru⟩ := mf.2 _ hr
  obtain ⟨w,hw,sw⟩ := mg.2 _ hs
  obtain ⟨v,hv,cap⟩ := cap_meas sig hu hw
  refine ⟨v,hv,?_⟩
  intro z
  rw [cap,ru,sw]
  by_cases m : V.mem z x
  · rw [val _ m,prod_mem pr]; tauto
  tauto

theorem sampler_map (sig : Sigma V.toSets i b) (prod : Product V.toSets i b y c p d)
    (sam : Sampler V.toSets i b l y c Q w e t) :
    ∃ h, Meas V.toSets w e p d h ∧ ∀ x u, V.mem x i → V.mem u i →
      V.app h (V.ordered x u) = V.ordered x (V.app t (V.ordered x u)) := by
  obtain ⟨f,mf,ev⟩ := first_map sig sam.1
  obtain ⟨h,mh,vh⟩ := pair_map_meas sam.1.2.1 prod mf sam.2.1
  exact ⟨h,mh,fun x u hx hu => by
    rw [vh _ ((sam.1.1 _).mpr ⟨_,_,hx,hu,rfl⟩),ev _ _ hx hu]⟩

end
end IU11121.Spectra
