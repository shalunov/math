import DenseSubgroup16411

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

/-- First countability at the identity suffices. No normality of small sets. -/
structure Metrizable (t : M.obj) : Prop extends GroupTopology G t where
  hausdorff : ∀ x y, M.mem x G.carrier → M.mem y G.carrier → x ≠ y →
    ∃ U V, M.mem U t ∧ M.mem V t ∧ M.mem x U ∧ M.mem y V ∧
      ∀ z, M.mem z U → ¬M.mem z V
  atUnit : ∃ R, ∀ U, M.mem U t → M.mem G.id U → Refines M t R M.omega G.id U

/-- Select one point in each nonempty section, using the identity elsewhere. -/
theorem centers (a : GroupTopology G t) (w : WeightLE G t k) : ∃ F, IndexedDense G t k F := by
  obtain ⟨R,r⟩ := w
  obtain ⟨q,hq⟩ := M.relate k G.carrier (push R (M.env G.carrier))
    (fun s => M.atPair (s 2) (s 1) (s 0) ∨
      ¬∃ z, M.mem z (s 3) ∧ M.atPair (s 2) z (s 0)) (by sets16410)
  change M.Rel k G.carrier q (fun i x => M.atPair R x i ∨
    ¬∃ z, M.mem z G.carrier ∧ M.atPair R z i) at hq
  obtain ⟨F,hF,c⟩ := ZFCModel.select hq (fun i _ => by
    by_cases a : ∃ z, M.mem z G.carrier ∧ M.atPair R z i
    · obtain ⟨z,hz,p⟩ := a
      exact ⟨z,hz,.inl p⟩
    · exact ⟨G.id,G.unit_mem,.inr a⟩)
  refine ⟨F,hF,?_⟩
  intro U x ht hx
  obtain ⟨i,V,hi,_,xV,sub,code⟩ := r U ht x (a.subsets _ ht _ hx) hx
  refine ⟨i,hi,sub _ ((code _).mpr ?_)⟩
  exact (c i hi).resolve_right (fun no => no ⟨x,a.subsets _ ht _ hx,(code _).mp xV⟩)

theorem enumerate {S e : M.obj} (he : M.mem e S) (small : M.AtMost S k) :
    ∃ d, M.Map d k S ∧ M.Onto d k S := by
  obtain ⟨j,hj,inj⟩ := small
  obtain ⟨q,hq⟩ := M.relate k S (M.env j)
    (fun s => M.atPair (s 2) (s 1) (s 0) ∨ ¬∃ z, M.atPair (s 2) z (s 0))
    (by sets16410)
  change M.Rel k S q (fun i x => M.atPair j x i ∨ ¬∃ z, M.atPair j z i) at hq
  obtain ⟨d,hd,c⟩ := ZFCModel.select hq (fun i _ => by
    by_cases a : ∃ z, M.atPair j z i
    · obtain ⟨z,p⟩ := a
      exact ⟨z,(pair_domain hj p).1,.inl p⟩
    · exact ⟨e,he,.inr a⟩)
  refine ⟨d,hd,fun y hy => ?_⟩
  obtain ⟨hi,p⟩ := hj.2 y hy
  have hit := (c _ hi).resolve_right (fun no => no ⟨y,p⟩)
  exact ⟨_,hi,inj _ _ (hd.2 _ hi).1 hy (map_at hj hit)⟩

theorem indexed_hull (a : GroupTopology G t) (hk : M.InfiniteCard k)
    (w : WeightLE G t k) :
    ∃ S d, DenseHull.HullSet G t S ∧ M.AtMost S k ∧ M.Map d k S ∧ M.Onto d k S := by
  obtain ⟨_,c⟩ := centers G a w
  obtain ⟨S,h,s⟩ := DenseHull.exists_dense_hull G c (M.refl_bound _) hk
  obtain ⟨d,m,o⟩ := enumerate h.unit s
  exact ⟨S,d,h,s,m,o⟩

end IU1796.Ground
