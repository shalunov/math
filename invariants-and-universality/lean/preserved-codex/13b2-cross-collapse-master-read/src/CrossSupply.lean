import CrossStage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

namespace Stage
variable (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) (tab : DyadicTables T D a s.site (s.before g) A)

include s g
theorem supply {v z : M.obj} (h : p ∈ segment M G R) (pr : Prefix M p a x)
    (hz : z ∈ segment M G Q) (perm : permitted M T a (segment M G Q) v)
    (cmp : ∀ u, M.atPair p a u → linked M D a (segment M G Q) v u) :
    ∃ q y, M.mem q R ∧ M.atPair L q p ∧ Prefix M q a y ∧
      y ∈ segment M G Q ∧ M.atPair L y z ∧ M.atPair q a v := by
  have hx := s.restrict_mem g h pr
  obtain ⟨j,hj,jx,jz⟩ := (s.before_meets g).directed _ _ hx hz
  obtain ⟨l,hl,lj,m⟩ := s.insert_at g hj perm
  have get : ∃ y ∈ segment M G Q, M.atPair L y l ∧
      ∀ u, M.atPair p a u → v = u ∨ M.atPair D y (M.ordered a (M.ordered v u)) := by
    by_cases e : ∃ u, M.atPair p a u
    · obtain ⟨u,hu⟩ := e
      obtain ⟨y,hy,k,f⟩ := s.extend_at g (cmp _ hu) hl
      refine ⟨_,hy,k,?_⟩
      intro t ht
      have uq := ((s.it.conditions _).mp ((s.right _).mp h.2).1).1.2.1 _ _ _ hu ht
      exact uq ▸ f
    exact ⟨_,hl,(cut_order s.it.orderOn s.left).refl _ hl.2,fun t ht => (e ⟨t,ht⟩).elim⟩
  obtain ⟨y,hy,yl,b⟩ := get
  have o := cut_order s.it.orderOn s.left
  have yj := o.transitive _ _ _ hy.2 hl.2 hj.2 yl lj
  have yx := o.transitive _ _ _ hy.2 hj.2 hx.2 yj jx
  have yz := o.transitive _ _ _ hy.2 hj.2 hz.2 yj jz
  obtain ⟨q,hq,eq,k,vq⟩ := append_value s.it s.here ((s.left _).mp hy.2).1
    ((s.left _).mp hy.2).2 (strengthen_t s.it s.here s.left hl.2 hy.2 yl m)
  have u := (s.right _).mp h.2
  exact ⟨q,y,(s.right _).mpr ⟨hq,eq⟩,
    append_below s.it s.here u.1 u.2 hq pr k yx (fun t ht => ⟨v,vq,b _ ht⟩),k,hy,yz,vq⟩

def active (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) : Set (s.world g).obj :=
  { x | ∃ p ∈ segment M G R, ∃ v, M.atPair p a v ∧
    IU11121.Forcing.Refines (tripleOrder A) ((s.before g).name v) x }

include tab in
theorem active_name (h : p ∈ segment M G R) (v : M.atPair p a t) :
    (s.before g).name t ∈ s.active g A :=
  ⟨p,h,t,v,IU11121.Forcing.self (tab.names _ (s.slot g h v))⟩

end Stage

end IU13B2.Dyadic.Cross
