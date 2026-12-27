import AbelianCoordinates1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G H P : GroupCode M) {s t T B S : M.obj}

theorem grid_receives (grid : Top.Grid H P t T B S) (cover : CoversAbelian H t)
    (hs : HausdorffGroup G s) (ab : Abelian G) (w : WeightLE G s M.K) :
    ∃ f, TopEmbedding G P s T f := by
  have h := hs.sin G ab
  obtain ⟨R,b⟩ := w
  obtain ⟨C,F,m,a⟩ := abelian_coordinates G H h ab ⟨R,b⟩ cover R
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

def UniversalAbelianTopological (M : ZFCModel.{0}) :=
  ∃ P : GroupCode M, ∃ T, HausdorffGroup P T ∧ Abelian P ∧ WeightLE P T M.K ∧
    ∀ (G : GroupCode M) s, HausdorffGroup G s → Abelian G → WeightLE G s M.K →
      ∃ f, TopEmbedding G P s T f

theorem abelian_power (gch : M.GCH) (host : UniversalMetric M Abelian) :
    UniversalAbelianTopological M := by
  obtain ⟨L,v,_,_,g,_,w,ab,c⟩ := host
  obtain ⟨J,p⟩ := Top.pointwise L
  obtain ⟨u,_,_,grid⟩ := Top.grid p (metric_sin L g ab) w gch
  exact ⟨J,u,⟨grid.group,grid.sin.hausdorff⟩,grid_abelian L J p ab,
    grid_upper L J grid,fun D _ => grid_receives D L J grid c⟩

/-- Positive group part of §17.9.6. All four classes are interpreted
    in M. The unrestricted abelian class has no countability hypothesis.
    The variety statement works for every internal system of signed words. -/
theorem positive_groups (M : ZFCModel.{0}) (gch : M.GCH) :
    M.Next M.omega M.omegaOne ∧ M.IsAleph M.omegaOne M.K ∧
    UniversalMetric M (fun _ => True) ∧ UniversalMetric M Abelian ∧
    UniversalAbelianTopological M ∧
    ∀ W, WordSystem M W → UniversalMetric M (fun J => Satisfies J W) := by
  obtain ⟨o,k,a,b,v⟩ := positive_metric_groups M gch
  exact ⟨o,k,a,b,abelian_power gch b,v⟩

end IU1796.History
