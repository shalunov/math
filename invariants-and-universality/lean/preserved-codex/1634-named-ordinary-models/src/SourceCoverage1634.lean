import HighStamp1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r p f g u J F X A D O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

def BoundedDecisions (C : Comparison P O H) (J i : ZFSet.{u}) :=
  ∀ x ∈ b, ∀ q : P.locked.Conditions, ∃ p : P.locked.Conditions,
    P.locked.le p q ∧ ∃ z ∈ b, ReadyAt C J i x z p.val

include B v s in
theorem cover_sources (ic : i ∈ c) (d : BoundedDecisions C J i) :
    CoversSources C.graph b i := by
  intro x xb p
  obtain ⟨q,d',e,r,eq,h⟩ := graph_view C p.property
  obtain ⟨t,k,z,zb,g⟩ := d x xb ⟨_,h.base⟩
  obtain ⟨_,_,y,⟨A,m,R,n,rfl,u⟩,⟨D,_,S,_,rfl,_⟩,_⟩ := (P.q.cond _).mp t.property
  have y' := t.property
  change pair t.val q ∈ P.locked.orderCode at k
  rw [y] at g k y'
  have a := (v.steps B).2.1
  obtain ⟨b',c'⟩ := v.bc B
  obtain ⟨W,l⟩ := tier_points B a c' b' m n u
  have r : AtMost M omega d' := ⟨h.dom,(v.steps B).1.reduce B h.dom h.graph.2.1⟩
  obtain ⟨K,kb,stamp,small,above,fresh⟩ := high_stamp B v s xb W h.graph.1 (r.up B (v.steps B).1) zb
  obtain ⟨w,f,thin⟩ := put_stamp B v (P := P) y' ic kb (fun _ m => fresh (l _ _ m))
  have base := order_mid P.locked f k
  have w' := h.lower B (s.down B v) base
  obtain ⟨z,z',j⟩ := source_step B v s w' ic xb kb small
    ⟨stamp,thin,(g.expand above).lower f⟩
  refine ⟨z,?_,K,kb,j⟩
  change pair z.val p.val ∈ C.graph.orderCode
  rw [eq]
  exact order_mid C.graph z' (gdata_order B w' h base (.self _ _) (fun _ t => t))

include B v s in
theorem signed_universal (k : Chain C.graph b)
    (l : ∀ {σ U V i}, SignedBank C.graph (prod b b) b σ U V → i ∈ c → Listed M J i U V →
      BoundedBook M i U → BoundedBook M i V → BoundedDecisions C J i)
    {G : Set C.graph.Conditions} (g : Generic C.graph G) :
    GraphUniversal (extension C.graph G) b (val C.graph G C.host) := by
  apply graph_from_banks B C g (v.steps B).2.2 k
  intro σ _ _ U V a
  obtain ⟨i,ic,w,u,r⟩ := s.book.bounded B v a
  exact ⟨_,B.transitive v.third.1 ic,s.at_bank B v w a,cover_sources B v s ic (l a ic w u r)⟩

end IU1634.Internal
