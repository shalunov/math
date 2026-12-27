import CompletePower1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G : GroupCode M) {Y Z Q R A B P f g d σ U W : M.obj}

theorem paired_rows (p : M.Product X Y P) (a : M.Map f W X) (b : M.Map g W Y) :
    ∃ z, M.Map z W P ∧ ∀ i, M.mem i W → M.app z i = M.ordered (M.app f i) (M.app g i) := by
  obtain ⟨L,l⟩ := M.relate W P (push f (M.env g))
    (fun t => ∃ x y, M.atPair (t 2) (t 0) x ∧ M.atPair (t 3) (t 0) y ∧ t 1 = M.ordered x y)
    (by sets16410)
  change M.Rel W P L (fun i z => ∃ x y, M.atPair f i x ∧ M.atPair g i y ∧ z = M.ordered x y) at l
  obtain ⟨z,m,h⟩ := ZFCModel.select l (fun i hi => ⟨_,prod_hit p (a.2 _ hi).1 (b.2 _ hi).1,
    _,_,(a.2 _ hi).2,(b.2 _ hi).2,rfl⟩)
  refine ⟨z,m,?_⟩
  intro i hi
  obtain ⟨x,y,u,v,e⟩ := h _ hi
  rw [e,map_at a u,map_at b v]

theorem full_rows (t : Action G R σ) (a : ∀ x, M.mem x A ↔ M.Map x W G.carrier) :
    Pointwise G W A ∧ StableScalars M R σ W A := by
  refine ⟨⟨fun _ h => (a _).mp h,?_,?_,?_⟩,?_⟩
  · obtain ⟨z,m,e⟩ := constant_graph W G.unit_mem
    exact ⟨z,(a _).mpr m,e⟩
  · intro x hx
    obtain ⟨z,m,e⟩ := post ((a _).mp hx) G.unary
    exact ⟨z,(a _).mpr m,e⟩
  · intro x y hx hy
    obtain ⟨P,p,m⟩ := G.binary
    obtain ⟨c,v,k⟩ := paired_rows p ((a _).mp hx) ((a _).mp hy)
    obtain ⟨z,n,e⟩ := post v m
    exact ⟨z,(a _).mpr n,fun _ i => (e _ i).trans (congrArg (M.app G.mul) (k _ i))⟩
  · intro b x hb hx
    obtain ⟨P,p,m⟩ := t
    obtain ⟨l,u,h⟩ := constant_graph W hb
    obtain ⟨c,v,k⟩ := paired_rows p u ((a _).mp hx)
    obtain ⟨z,n,e⟩ := post v m
    refine ⟨z,(a _).mpr n,?_⟩
    intro i hi
    rw [e _ hi,k _ hi,h _ hi]
    rfl

theorem all_bounded (h : LengthRules G Q R d σ f g) (o : MaxFIP M W U) :
    ∃ D : GroupCode M, PowerAlgebra G D W ∧ StableScalars M R σ W D.carrier ∧
      ∀ x, M.mem x D.carrier ↔ M.Map x W G.carrier ∧ BoundedRow M U d x := by
  obtain ⟨A,a⟩ := M.map_space W G.carrier
  obtain ⟨p,k⟩ := full_rows G h.scale a
  obtain ⟨B,b,s,m⟩ := bounded_part G h o p k
  obtain ⟨D,rfl,l⟩ := b.group G
  exact ⟨D,l,s,fun x => (m _).trans (and_congr (a x) Iff.rfl)⟩

end IU1796.History
