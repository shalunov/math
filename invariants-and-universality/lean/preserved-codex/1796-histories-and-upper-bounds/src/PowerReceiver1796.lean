import SmallFactorSet1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H P : GroupCode M) {s t T B S : M.obj}

theorem from_good (grid : Top.Grid H P t T B S)
    (hs : HausdorffGroup G s) (ab : Abelian G)
    (R : M.obj)
    (b : ∀ U, M.mem U s → ∀ x, M.mem x G.carrier → M.mem x U →
      ∃ i V, M.mem i M.K ∧ M.mem V s ∧ M.mem x V ∧ M.sub V U ∧ IU16411.Section M R i V)
    (good : ∀ i, M.mem i M.K → ∃ f, IU16411.Good G H s t R i f) :
    ∃ f, TopEmbedding G P s T f := by
  have h := hs.sin G ab
  obtain ⟨C,c⟩ := M.map_space G.carrier H.carrier
  obtain ⟨F,m,a⟩ := IU16411.select (IU16411.good_def (H := H) hs.toGroupTopology t R)
    (A := M.K) (B := C) (fun i hi => by
      obtain ⟨f,q⟩ := good i hi
      exact ⟨f,(c _).mpr q.1.1,q⟩)
  have p := grid.point
  obtain ⟨f,u,e⟩ := IU16411.transpose m (fun _ hi => (a _ hi).1.1) p.carrier
  have val (x) (hx : M.mem x G.carrier) := (u.2 x hx).1
  have j : Hom G P f := by
    refine ⟨u,?_,?_⟩
    · apply map_unique ((p.carrier _).mp (val _ G.unit_mem)) ((p.carrier _).mp P.unit_mem)
      exact fun i hi => (e _ G.unit_mem i hi).trans ((a _ hi).1.2.1.trans (p.unit _ hi).symm)
    · intro x y hx hy
      have k := product_mem G hx hy
      apply map_unique ((p.carrier _).mp (val _ k))
        ((p.carrier _).mp (product_mem P (val _ hx) (val _ hy)))
      intro i hi
      rw [p.mul _ _ (val _ hx) (val _ hy) _ hi,e _ hx _ hi,e _ hy _ hi,e _ k _ hi]
      exact (a _ hi).1.2.2 _ _ hx hy
  refine ⟨f,IU16411.embedding h grid.group j (grid.initial hs.toGroupTopology u ?_) ?_⟩
  · intro i hi V hv x hx v
    rw [e _ hx _ hi] at v
    obtain ⟨U,hu,k,l⟩ := (a _ hi).2.1 _ hv _ hx v
    refine ⟨U,hu,k,fun y hy => ?_⟩
    rw [e _ (hs.subsets _ hu _ hy) _ hi]
    exact l _ hy
  · intro U hu d
    obtain ⟨i,A,hi,o,q,r,c⟩ := b _ hu _ G.unit_mem d
    obtain ⟨V,hv,k,l⟩ := (a _ hi).2.2 _ o q c
    obtain ⟨L,y,z,n⟩ := grid.proj i hi V hv _ P.unit_mem (by rw [p.unit i hi]; exact k)
    refine ⟨L,y,z,fun x hx v => r _ (l _ hx ?_)⟩
    rw [← e _ hx _ hi]
    exact n _ v

end IU1796.History
