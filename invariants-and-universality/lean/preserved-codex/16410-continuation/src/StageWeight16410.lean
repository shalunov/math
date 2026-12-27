import JointStageHost16410

/-! The simultaneous host has exactly the printed size and weight. Its
isometric embedding theorem here is for all strictly smaller weights. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
namespace IU16410.Stage
open ZFCModel
variable {M : ZFCModel.{0}} {k s d t e : M.obj} {G H : GroupCode M}

theorem below_size (gch : M.GCH) (m : MetrizableSIN G s) (b : M.mem k M.K)
    (w : WeightLE G s k) : ∃ l, M.mem l M.K ∧ M.AtMost G.carrier l := by
  obtain ⟨l,h,u,t⟩ := larger_card b
  obtain ⟨F,z⟩ := M.map_space M.omega k
  obtain ⟨T,p⟩ := M.cartesian M.omega k
  have ft : M.sub F (M.power T) := by
    intro f q
    have r := (z _).mp q
    apply (M.laws.power_spec _ _).mpr
    intro x mx
    obtain ⟨a,v,e⟩ := r.1 _ mx
    exact (p _).mpr ⟨_,_,v,(r.2 _ v).1,e⟩
  have a := product_low p h (sub_bound (inf_sub h)) (sub_bound (h.1.1.1 _ t))
  obtain ⟨j,_,r,c⟩ := strong_limit gch a u
  exact ⟨j,r,ZFCModel.trans (metrizable_bound m w z) (ZFCModel.trans (sub_bound ft) c)⟩

theorem discrete_size (h : M.InfiniteCard k) :
    ∃ (G : GroupCode M) (d : M.obj), M.Equinum G.carrier k ∧
      BiMetric G (M.power G.carrier) d := by
  have r : M.Rel k k M.empty (M.atPair M.empty) :=
    ⟨fun _ x => (M.laws.empty_spec _ x).elim,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨G,a,_⟩ := internal_incidence_groups M k M.two k M.empty h (.inl rfl) (M.refl_bound k) r
  obtain ⟨d,m⟩ := SINMetric.original_sin_metrization _ _ (discreteSIN G)
  exact ⟨G,d,a.size,m⟩

theorem contains_smaller (gch : M.GCH) :
    ∃ (H : GroupCode M) (t e : M.obj),
    BiMetric H t e ∧ WeightEq H t M.K ∧ M.Equinum H.carrier M.K ∧
      (∀ (G : GroupCode M) (s d : M.obj), BiMetric G s d →
        ∀ k, M.mem k M.K → WeightLE G s k → Isometric G H d e) ∧
      (∀ (G : GroupCode M) (s : M.obj), MetrizableSIN G s →
        ∀ k, M.mem k M.K → WeightLE G s k → ∃ f, TopEmbedding G H s t f) ∧
      (∀ G : GroupCode M, ∀ k, M.mem k M.K → M.AtMost G.carrier k → ∃ f, Embedding G H f) := by
  obtain ⟨J,u,y,m,b,all⟩ := joint_stage_host gch
  have isom (L : GroupCode M) (v r : M.obj) (a : BiMetric L v r)
      (k) (q : M.mem k M.K) (w : WeightLE L v k) : Isometric L J r y := by
    obtain ⟨c,s,l⟩ := below_size gch a.sin q w
    exact all L v r a c s l
  have universal (L : GroupCode M) (v : M.obj) (a : MetrizableSIN L v)
      (k) (q : M.mem k M.K) (w : WeightLE L v k) : ∃ f, TopEmbedding L J v u f := by
    obtain ⟨d,t⟩ := SINMetric.original_sin_metrization L v a
    obtain ⟨f,h,z⟩ := isom L v d t k q w
    exact ⟨f,t.topEmbedding m h z⟩
  have abstractEmb (L : GroupCode M) (k) (q : M.mem k M.K)
      (w : M.AtMost L.carrier k) : ∃ f, Embedding L J f := by
    obtain ⟨f,h⟩ := universal L _ (discreteSIN L) k q (discreteWeightLE L w)
    exact ⟨f,h.1⟩
  have wt : WeightEq J u M.K := by
    refine ⟨weight_of_size m.sin M.laws.K_spec.1 b,?_⟩
    intro k _ q w
    obtain ⟨l,s,a⟩ := below_size gch m.sin q w
    obtain ⟨c,h,p,t⟩ := larger_card s
    obtain ⟨L,_,b,_⟩ := discrete_size h
    obtain ⟨f,v,j⟩ := abstractEmb L c p (small_of_equinum b)
    exact smaller h.1 t (ZFCModel.trans (sym_bound b) (ZFCModel.trans ⟨f,v.1,j⟩ a))
  exact ⟨J,u,y,m,wt,cardinal_of_weight m.sin wt M.laws.K_spec.1
    (omega_lt_K M) (M.ground_sequences gch),isom,universal,abstractEmb⟩
end IU16410.Stage
