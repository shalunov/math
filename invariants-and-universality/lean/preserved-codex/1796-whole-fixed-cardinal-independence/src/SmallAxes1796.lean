import BlockMetric1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {G H : GroupCode M} {A B W t F : M.obj}

theorem product_functions (G : GroupCode M) (W : M.obj) :
    ∃ H : GroupCode M, PowerAlgebra G H W ∧
      ∀ f, M.Map f W G.carrier → M.mem f H.carrier := by
  obtain ⟨A,s⟩ := M.map_space W G.carrier
  have p : Pointwise G W A := by
    refine ⟨fun _ h => (s _).mp h,?_,?_,?_⟩
    · obtain ⟨e,m,u⟩ := constant_graph W G.unit_mem
      exact ⟨_,(s _).mpr m,u⟩
    · intro x hx
      obtain ⟨f,m,b⟩ := precompose ((s _).mp hx) G.unary
      exact ⟨_,(s _).mpr m,b⟩
    intro x y hx hy
    obtain ⟨P,q,m⟩ := G.binary
    have a := (s _).mp hx
    have b := (s _).mp hy
    obtain ⟨R,h⟩ := M.relate W P (push x (M.env y))
      (fun w => ∃ u v, M.atPair (w 2) (w 0) u ∧ M.atPair (w 3) (w 0) v ∧ w 1 = M.ordered u v)
      (by sets16410)
    change M.Rel W P R (fun i p => ∃ u v, M.atPair x i u ∧ M.atPair y i v ∧ p = M.ordered u v) at h
    obtain ⟨j,mj,l⟩ := ZFCModel.select h (fun i hi =>
      ⟨_,prod_hit q (a.2 _ hi).1 (b.2 _ hi).1,_,_,(a.2 _ hi).2,(b.2 _ hi).2,rfl⟩)
    obtain ⟨f,k,e⟩ := precompose mj m
    refine ⟨_,(s _).mpr k,?_⟩
    intro i hi
    obtain ⟨u,v,p,r,t⟩ := l _ hi
    rw [e _ hi,t,map_at a p,map_at b r]
    rfl
  obtain ⟨H,d,u⟩ := p.group G
  exact ⟨_,u,fun f m => d.symm ▸ (s _).mpr m⟩

/-- Use all singleton sections of a given map in the internal closure
    construction. Each prescribed entry then lies in the generated hull. -/
theorem small_subgroup (j : M.Map F W H.carrier) (s : M.AtMost W M.K) :
    ∃ D : GroupCode M, Restriction H D ∧ M.AtMost D.carrier M.K ∧ M.Map F W D.carrier := by
  obtain ⟨t,h⟩ := M.cut (M.power H.carrier) (M.env F)
    (fun u => ∃ v x, M.atPair (u 1) v x ∧ u 0 = M.pair x x) (by sets16410)
  change ∀ U, M.mem U t ↔ M.mem U (M.power H.carrier) ∧
    ∃ v x, M.atPair F v x ∧ U = M.pair x x at h
  have d : IndexedDense H t W F := by
    refine ⟨j,?_⟩
    intro U x hu _
    obtain ⟨_,v,y,e,rfl⟩ := (h _).mp hu
    exact ⟨_,(pair_domain j e).1,(singleton_read M _ _).mpr (map_at j e)⟩
  obtain ⟨S,u,k⟩ := DenseHull.exists_dense_hull H d s M.laws.K_spec.1
  obtain ⟨D,a,r⟩ := hull_group H u
  refine ⟨D,r,a.symm ▸ k,j.1,?_⟩
  intro i hi
  have m := j.2 _ hi
  have e := (h (M.singleton (M.app F i))).mpr ⟨(M.laws.power_spec _ _).mpr
    (fun y v => ((singleton_read _ _ _).mp v).symm ▸ m.1),_,_,m.2,rfl⟩
  obtain ⟨y,hy,w⟩ := u.dense _ _ e ((singleton_read _ _ _).mpr rfl)
  rw [(singleton_read M _ _).mp w] at hy
  exact ⟨a.symm ▸ hy,m.2⟩

end IU1796.Lower
