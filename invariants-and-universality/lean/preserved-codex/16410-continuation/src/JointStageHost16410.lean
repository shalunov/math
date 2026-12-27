import MetricPullback16410
/-! One internal host at K contains the entirety of every smaller
stage. The construction does not assume a coherent external choice of
stage representatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace IU16410.Stage
open ZFCModel DouchaRoster
variable {M : ZFCModel.{0}} {k d p : M.obj} {G : GroupCode M}

theorem small_diagram (h : M.InfiniteCard k) (v : M.sub G.carrier k)
    (r : M.mem d (tower M 5 k)) :
    M.mem (Diagram M G.carrier G.mul G.id G.inv d) (tower M 13 k) := by
  have c := h.1.1.1
  have a : M.mem G.carrier (tower M 1 k) := (M.laws.power_spec _ _).mpr v
  have i : M.mem G.inv (tower M 3 k) := by
    apply (M.laws.power_spec _ _).mpr
    intro z t
    obtain ⟨x,m,rfl⟩ := G.unary.1 _ t
    exact ordered_up (n := 0) (v _ m) (v _ (G.unary.2 _ m).1)
  have u : M.mem G.mul (tower M 5 k) := by
    obtain ⟨P,b,e⟩ := G.binary
    apply (M.laws.power_spec _ _).mpr
    intro z t
    obtain ⟨x,m,rfl⟩ := e.1 _ t
    have l := (e.2 _ m).1
    obtain ⟨j,o,s,w,rfl⟩ := (b _).mp m
    exact ordered_up (n := 2) (ordered_up (n := 0) (v _ s) (v _ w))
      (up (m := 0) c (by decide) _ (v _ l))
  have i' := up (n := 5) c (by decide) _ i
  have o := up (m := 0) (n := 7) c (by decide) _ (v _ G.unit_mem)
  have m := up (n := 9) c (by decide) _ u
  have b := up (n := 11) c (by decide) _ a
  exact ordered_up b (ordered_up m (ordered_up o (ordered_up i' r)))

theorem valid_decode (v : ValidMetricDiagram M p M.omega M.empty M.one) :
    ∃ (G : GroupCode M) (s d : M.obj),
      p = Diagram M G.carrier G.mul G.id G.inv d ∧ BiMetric G s d := by
  obtain ⟨A,m,e,i,g,⟨_,_,_,rfl,rfl,rfl,u⟩,grp,ps,sep⟩ := v
  obtain ⟨H,rfl,rfl,rfl,rfl⟩ := group_code_of grp
  obtain ⟨s,h,_⟩ := metric_topology_of_raw (G := H) ps sep
  exact ⟨H,s,g,u,h⟩

theorem all_diagrams (g : M.GCH) :
    ∃ D : Family M, D.A=M.K ∧ M.AtMost D.I M.K ∧
      ∀ (G : GroupCode M) (t d k : M.obj), BiMetric G t d →
        M.InfiniteCard k → M.mem k M.K → M.AtMost G.carrier k →
        ∃ (H : GroupCode M) (e : M.obj),
          M.mem (Diagram M H.carrier H.mul H.id H.inv e) D.I ∧ Isometric G H d e := by
  obtain ⟨U,h,r⟩ := all_stages g 13
  obtain ⟨V,w⟩ := M.cut U (push M.omega (push M.empty (M.env M.one)))
    (fun s => ValidMetricDiagram M (s 0) (s 1) (s 2) (s 3)) (dValidMetricDiagram M 0 1 2 3)
  change ∀ p, M.mem p V ↔ M.mem p U ∧ ValidMetricDiagram M p M.omega M.empty M.one at w
  obtain ⟨I,q⟩ := M.defineSet V (fun p => M.sub (dom M p) M.K) (by stage16410)
  let D : Family M := ⟨I,M.K,fun _ m => ((q _).mp m).2,
    fun _ m => valid_decode ((w _).mp ((q _).mp m).1).2⟩
  refine ⟨D,rfl,ZFCModel.trans (sub_bound (fun _ t => ((w _).mp ((q _).mp t).1).1)) h,?_⟩
  intro G t d k m hk b a
  obtain ⟨H,e,s,l,y,z⟩ := normalized m a hk
  refine ⟨H,e,(q _).mpr ⟨(w _).mpr ⟨(r _).mpr ⟨k,b,small_diagram hk s l⟩,?_⟩,?_⟩,y⟩
  · exact ⟨_,_,_,_,_,⟨_,_,_,rfl,rfl,rfl,rfl⟩,group_table_of H,z⟩
  · rw [(decode H e).1]
    exact fun x hx => M.laws.K_spec.1.1.1.1 _ b x (s x hx)

/-- The same internal group accommodates every member of all the physical
stage rosters. There is no stage-dependent host in the conclusion. -/
theorem joint_stage_host (g : M.GCH) :
    ∃ (H : GroupCode M) (t e : M.obj), BiMetric H t e ∧ M.AtMost H.carrier M.K ∧
      ∀ (G : GroupCode M) (s d : M.obj), BiMetric G s d →
        ∀ k, M.mem k M.K → M.AtMost G.carrier k → Isometric G H d e := by
  obtain ⟨D,eq,b,r⟩ := all_diagrams g
  obtain ⟨H,t,e,m,a,j⟩ := D.combined M.laws.K_spec.1 b (by rw [eq];exact M.refl_bound _)
  refine ⟨H,t,e,m,a,?_⟩
  intro G s d met k hk size
  obtain ⟨l,il,lk,kl⟩ := larger_card hk
  obtain ⟨c,J,u,y,ic,ck,small,q,p⟩ := stage_host g il lk
  obtain ⟨T,v,x,z⟩ := r J u y c q ic ck small
  exact (p G s d met (ZFCModel.trans size (sub_bound (il.1.1.1 k kl)))).comp
    (z.comp (j T v x))
end IU16410.Stage
