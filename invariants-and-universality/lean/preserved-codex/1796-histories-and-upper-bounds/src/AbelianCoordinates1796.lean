import AbelianFactors1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H : GroupCode M) {s t R i : M.obj}

def CoversAbelian (t : M.obj) :=
  ∀ (L : GroupCode M) v, Ground.Metrizable L v → WeightLE L v M.K → Abelian L →
    ∃ f, TopEmbedding L G v t f

theorem local_abelian_map (hs : HausdorffSIN G s) (ab : Abelian G) (w : WeightLE G s M.K)
    (cover : CoversAbelian H t) {U} (hu : M.mem U s) (eu : M.mem G.id U) :
    ∃ f, Hom G H f ∧ ContinuousOn M G.carrier s t f ∧
      ∃ V, M.mem V t ∧ M.mem H.id V ∧
        ∀ y, M.mem y G.carrier → M.mem (M.app f y) V → M.mem y U := by
  obtain ⟨L,v,q,B,m,size,a,p,_,cont,hb,e,b⟩ := abelian_factor G hs ab w hu eu
  obtain ⟨k,emb⟩ := cover L v m size a
  obtain ⟨f,r,z⟩ := IU16411.compose p emb.1.1
  refine ⟨f,r,?_,?_⟩
  · intro V hV x hx hfx
    rw [z _ hx] at hfx
    obtain ⟨A,hA,ax,l⟩ := emb.2.1 _ hV _ (p.1.2 _ hx).1 hfx
    obtain ⟨C,hC,cx,u⟩ := cont A hA x hx ax
    refine ⟨C,hC,cx,fun y hy => ?_⟩
    rw [z _ (hs.subsets _ hC _ hy)]
    exact l _ (u _ hy)
  · obtain ⟨V,hV,i,u⟩ := emb.2.2 B hb _ L.unit_mem e
    rw [emb.1.1.2.1] at i
    refine ⟨V,hV,i,fun y hy o => b y hy (u _ (p.1.2 _ hy).1 ?_)⟩
    rw [← z _ hy]
    exact o

theorem abelian_coordinates (hs : HausdorffSIN G s) (ab : Abelian G) (w : WeightLE G s M.K)
    (cover : CoversAbelian H t) (R : M.obj) :
    ∃ C F, M.Map F M.K C ∧ ∀ i, M.mem i M.K → IU16411.Good G H s t R i (M.app F i) := by
  obtain ⟨C,c⟩ := M.map_space G.carrier H.carrier
  refine ⟨C,IU16411.select (IU16411.good_def hs.toGroupTopology t R) ?_⟩
  intro i _
  by_cases valid : ∃ U, M.mem U s ∧ M.mem G.id U ∧ IU16411.Section M R i U
  · obtain ⟨U,hu,eu,p⟩ := valid
    obtain ⟨f,h,m,v⟩ := local_abelian_map G H hs ab w cover hu eu
    refine ⟨f,(c _).mpr h.1,h,m,fun V _ _ b => ?_⟩
    obtain rfl := M.laws.ext U V (fun x => (p x).trans (b x).symm)
    exact v
  · obtain ⟨f,h,m,_⟩ := local_abelian_map G H hs ab w cover hs.univ G.unit_mem
    exact ⟨f,(c _).mpr h.1,h,m,fun U hu e r => (valid ⟨U,hu,e,r⟩).elim⟩

variable (P : GroupCode M) {T B S : M.obj}

theorem grid_upper (grid : Top.Grid H P t T B S) : WeightLE P T M.K := by
  obtain ⟨R,r⟩ := Top.indexed grid.size grid.base.subs (grid.span.opened grid.base)
  refine ⟨R,fun U hu x _ hx => ?_⟩
  obtain ⟨V,v,e,k⟩ := ((grid.span _).mp hu).2 _ hx
  obtain ⟨i,W,hi,hW,a,s,b⟩ := r _ v _ e
  exact ⟨i,W,hi,hW,a,fun _ y => k _ (s _ y),b⟩

theorem grid_abelian (p : Top.Pointwise H P) (a : Abelian H) : Abelian P := by
  intro x y hx hy
  have u := (p.carrier _).mp hx
  have v := (p.carrier _).mp hy
  apply map_unique ((p.carrier _).mp (product_mem P hx hy)) ((p.carrier _).mp (product_mem P hy hx))
  intro i hi
  rw [p.mul _ _ hx hy _ hi,p.mul _ _ hy hx _ hi,a _ _ (u.2 _ hi).1 (v.2 _ hi).1]

end IU1796.History
