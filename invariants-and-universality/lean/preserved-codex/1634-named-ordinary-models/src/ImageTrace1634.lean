import StageImages1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c O H i : ZFSet.{u}} {P : Plain M a b c}
    (C : Comparison P O H)

def imageTrace (P : InternalForcing M) (b i : ZFSet.{u}) :=
  relation (prod b b) P.carrier (fun t p =>
    ∃ u ∈ M, ∃ v ∈ M, u = pair ∅ t ∧ v = pair i u ∧ GHas M .signs p v)

include B in
theorem image_trace (bm : b ∈ M) (im : i ∈ M) :
    ∃ τ, Reads C.graph (prod b b) (imageTrace C.graph b i) τ := by
  have z := B.transitive B.nat omega_zero
  apply read_set C.graph B.axioms (B.space.prod bm bm)
  apply B.rel (B.space.prod bm bm) C.graph.carrier_mem
  simp only [GHas,FieldG.read,PartsG]
  internal_def

include B in
theorem image_table (bm : b ∈ M) (im : i ∈ M) {G : Set C.graph.Conditions}
    (g : Generic C.graph G) :
    ∃ T ∈ extension C.graph G, ∀ x ∈ b, ∀ z ∈ b,
      pair x z ∈ T ↔ ∃ p ∈ G, Shows M p.val i x z := by
  obtain ⟨τ,m,n,h⟩ := image_trace B C bm im
  refine ⟨_,(mem_extension C.graph G _).mpr ⟨_,m,n,rfl⟩,?_⟩
  intro x l z k
  rw [h g]
  constructor
  · rintro ⟨_,p,t,u⟩
    obtain ⟨_,_,_,_,_,_,rfl,rfl,v⟩ := rel_mem.mp u
    exact ⟨_,t,v⟩
  rintro ⟨p,t,v⟩
  have a := pair_mem_prod.mpr ⟨l,k⟩
  have d := B.space.pairing (B.transitive B.nat omega_zero) (B.transitive (B.space.prod bm bm) a)
  exact ⟨a,_,t,rel_mem.mpr ⟨a,p.property,_,d,_,B.space.pairing im d,rfl,rfl,v⟩⟩

def CoversSources (P : InternalForcing M) (b i : ZFSet.{u}) :=
  ∀ x ∈ b, ∀ p : P.Conditions, ∃ q : P.Conditions,
    P.le q p ∧ ∃ z ∈ b, Shows M q.val i x z

include B in
theorem image_selected (bm : b ∈ M) (im : i ∈ M) (s : Square M b)
    (k : CoversSources C.graph b i) {G : Set C.graph.Conditions} (g : Generic C.graph G) :
    ∃ F ∈ extension C.graph G, IsFunc b b F ∧
      ∀ x z, pair x z ∈ F → ∃ p ∈ G, Shows M p.val i x z := by
  have inc := stock_in_extension C.graph g B.axioms.basic
  obtain ⟨T,m,h⟩ := image_table B C bm im g
  obtain ⟨E,em,e⟩ := B.idBound bm
  have t : ∀ x ∈ b, ∃ z ∈ b, pair x z ∈ T := by
    intro x l
    have xm := B.transitive bm l
    have zero := B.transitive B.nat omega_zero
    let D := ZFSet.sep (fun p => ∃ z ∈ M, z ∈ b ∧ ∃ t ∈ M, ∃ u ∈ M, ∃ w ∈ M,
      t = pair x z ∧ u = pair ∅ t ∧ w = pair i u ∧ GHas M .signs p w) C.graph.carrier
    have dm : D ∈ M := by
      apply B.sep C.graph.carrier_mem
      simp only [GHas,PartsG,FieldG.read]
      internal_def
    obtain ⟨p,t,y⟩ := g.meets dm (fun _ e => (mem_sep.mp e).1) (by
      intro p
      obtain ⟨q,r,z,j,u⟩ := k x l p
      have n := B.space.pairing xm (B.transitive bm j)
      have a := B.space.pairing zero n
      exact ⟨q,r,mem_sep.mpr ⟨q.property,_,B.transitive bm j,j,_,n,_,a,_,
        B.space.pairing im a,rfl,rfl,rfl,u⟩⟩)
    obtain ⟨_,z,_,j,_,_,_,_,_,_,rfl,rfl,rfl,u⟩ := mem_sep.mp y
    exact ⟨z,j,(h _ l _ j).mpr ⟨_,t,u⟩⟩
  obtain ⟨F,fm,f,v⟩ := space_pick (generic_space B.axioms g) (inc bm) (inc bm) m t
    s.inf.1.1 (inc bm) ⟨_,inc em,e⟩
  refine ⟨_,fm,f,?_⟩
  intro x z r
  obtain ⟨l,j⟩ := pair_mem_prod.mp (f.1 r)
  exact (h _ l _ j).mp (v r)

end IU1634.Internal
