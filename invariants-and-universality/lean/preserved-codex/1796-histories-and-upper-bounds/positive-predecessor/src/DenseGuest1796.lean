import TraceOpen1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option maxRecDepth 7600

namespace IU1796.Ground
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 Classical
variable {M : ZFCModel.{0}} (G : GroupCode M) {t k : M.obj}

variable {S s R : M.obj}

theorem trace_sections (M : ZFCModel.{0}) (R S : M.obj) :
    ∃ Q, ∀ x i, M.atPair Q x i ↔ M.mem x S ∧ M.atPair R x i := by
  obtain ⟨Q,h⟩ := M.cut R (M.env S)
    (fun v => ∃ y j, M.mem y (v 1) ∧ v 0 = M.ordered y j) (by sets16410)
  refine ⟨Q,fun x i => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨p,y,_,hy,e⟩ := (h _).mp hit
    exact ⟨(ordered_inj e).1.symm ▸ hy,p⟩
  · rintro ⟨hx,p⟩
    exact (h _).mpr ⟨p,x,i,hx,rfl⟩

theorem trace_refinement {Q x U V : M.obj} (r : TraceTopology M t S s)
    (q : ∀ y i, M.atPair Q y i ↔ M.mem y S ∧ M.atPair R y i)
    (hx : M.mem x S) (loc : ∀ y, M.mem y S → M.mem y U → M.mem y V)
    (b : Refines M t R k x U) : Refines M s Q k x V := by
  obtain ⟨i,W,hi,hw,xw,sub,e⟩ := b
  obtain ⟨A,ha,p⟩ := trace_open r hw
  refine ⟨i,A,hi,ha,(p x).mpr ⟨hx,xw⟩,?_,fun y =>
    (p y).trans ((and_congr_right' (e y)).trans (q y i).symm)⟩
  intro y hy
  exact loc y ((p y).mp hy).1 (sub _ ((p y).mp hy).2)

theorem trace_metric {D : GroupCode M} (a : Metrizable G t) (w : WeightLE G t k)
    (h : Restriction G D) (r : TraceTopology M t D.carrier s) :
    Metrizable D s ∧ WeightLE D s k := by
  refine ⟨⟨trace_group G a.toGroupTopology h r,?_,?_⟩,?_⟩
  · intro x y hx hy ne
    obtain ⟨U,V,hu,hv,xu,yv,dis⟩ := a.hausdorff _ _ (h.sub _ hx) (h.sub _ hy) ne
    obtain ⟨A,ha,p⟩ := trace_open r hu
    obtain ⟨B,hb,q⟩ := trace_open r hv
    exact ⟨A,B,ha,hb,(p _).mpr ⟨hx,xu⟩,(q _).mpr ⟨hy,yv⟩,
      fun z za zb => dis z ((p _).mp za).2 ((q _).mp zb).2⟩
  · obtain ⟨R,c⟩ := a.atUnit
    obtain ⟨Q,q⟩ := trace_sections M R D.carrier
    refine ⟨Q,fun V hv ev => ?_⟩
    obtain ⟨U,hu,eu,loc⟩ := ((r V).mp hv).2 _ ev
    rw [h.unit] at eu
    have b := c _ hu eu
    rw [← h.unit] at b
    exact trace_refinement r q D.unit_mem loc b
  · obtain ⟨R,c⟩ := w
    obtain ⟨Q,q⟩ := trace_sections M R D.carrier
    refine ⟨Q,fun V hv x hx xv => ?_⟩
    obtain ⟨U,hu,xu,loc⟩ := ((r V).mp hv).2 _ xv
    exact trace_refinement r q hx loc (c _ hu _ (h.sub _ hx) xu)

theorem trace_embedding {D : GroupCode M} (h : Restriction G D)
    (r : TraceTopology M t D.carrier s) :
    ∃ ι, TopEmbedding D G s t ι ∧ ∀ x, M.mem x D.carrier → M.app ι x = x := by
  obtain ⟨ι,e,fix⟩ := inclusion G h
  refine ⟨ι,⟨e,?_,?_⟩,fix⟩
  · intro V hv x hx hit
    rw [fix x hx] at hit
    obtain ⟨U,hu,p⟩ := trace_open r hv
    refine ⟨U,hu,(p _).mpr ⟨hx,hit⟩,fun y hy => ?_⟩
    rw [fix _ ((p _).mp hy).1]
    exact ((p _).mp hy).2
  · intro U hu x hx hit
    obtain ⟨V,hv,xv,loc⟩ := ((r _).mp hu).2 x hit
    rw [fix x hx]
    refine ⟨V,hv,xv,fun y hy hiy => ?_⟩
    rw [fix _ hy] at hiy
    exact loc _ hy hiy

structure DenseGuest (t k : M.obj) (D : GroupCode M) (s ι d : M.obj) : Prop where
  hull : DenseHull.HullSet G t D.carrier
  restriction : Restriction G D
  size : M.AtMost D.carrier k
  enumeration : M.Map d k D.carrier
  onto : M.Onto d k D.carrier
  trace : TraceTopology M t D.carrier s
  metrizable : Metrizable D s
  weight : WeightLE D s k
  embedding : TopEmbedding D G s t ι
  point : ∀ x, M.mem x D.carrier → M.app ι x = x
  dense : IndexedDense G t k d

theorem dense_guest (hk : M.InfiniteCard k) (a : Metrizable G t) (w : WeightLE G t k) :
    ∃ D s ι d, DenseGuest G t k D s ι d := by
  obtain ⟨S,d,h,b,m,o⟩ := indexed_hull G a.toGroupTopology hk w
  obtain ⟨D,rfl,r⟩ := hull_group G h
  obtain ⟨s,c⟩ := trace_exists M t D.carrier
  obtain ⟨ma,mw⟩ := trace_metric G a w r c
  obtain ⟨ι,e,p⟩ := trace_embedding G r c
  refine ⟨D,s,ι,d,h,r,b,m,o,c,ma,mw,e,p,⟨m.1,fun i hi =>
    ⟨r.sub _ (m.2 _ hi).1,(m.2 _ hi).2⟩⟩,?_⟩
  intro U x hu hx
  obtain ⟨y,hy,yu⟩ := h.dense _ _ hu hx
  obtain ⟨i,hi,eq⟩ := o _ hy
  exact ⟨i,hi,eq.symm ▸ yu⟩

end IU1796.Ground
