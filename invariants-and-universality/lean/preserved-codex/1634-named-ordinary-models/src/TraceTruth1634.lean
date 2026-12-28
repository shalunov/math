import TraceSignals1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P R : InternalForcing M} {V f r ξ σ x y u v n : ZFSet.{u}}
    (w : IsPair P V f r R) {G : Set R.Conditions}

include B w in
theorem trace_truth (g : Generic R G) (vm : V ∈ M) (bits : BitRead R V ξ) (weights : Weights R σ)
    (h : pair x y ∈ prod V V) (l : n ∈ omega)
    (a : RealRow (val R G ξ) x u) (b : RealRow (val R G ξ) y v) :
    TruthBit (extension R G) (val R G σ) n u v ↔ ∃ z ∈ G, ExcludedAt M (pair x y) n z.val := by
  have tm := B.transitive (B.space.prod vm vm) h
  have nm := B.transitive B.nat l
  have inc := stock_in_extension R g B.axioms.basic
  obtain ⟨_,fn,read⟩ := bits.2.2.2 g
  have sub (z) (q : z ∈ G) {p d i j} (e : Entry P V f r z.val p d i j) :
      d ⊆ val R G ξ := fun _ t => (read _).mpr ⟨z,q,_,e.read B.space,t⟩
  constructor
  · rintro ⟨m,h₀,s⟩
    have mm := B.transitive B.nat h₀
    let L := relation (bitSets M V) (cyls M) (Plays M (pair x y))
    obtain ⟨z,k,r⟩ := ground_avoid B g (posted_mem B R (played_mem B vm tm) nm mm)
      (by
        intro z k t
        obtain ⟨p,d,i,j,e⟩ := w.entry z
        obtain ⟨c,cm,pos,plays⟩ := (e.posted B mm).mp (mem_sep.mp t).2
        exact s ⟨c,inc (fin_mem.mp cm).2.1,(weight_read B.space w weights g).mpr
          ⟨z,k,_,_,_,_,e,pos⟩,plays_hit B a b (sub z k e) plays cm⟩)
    obtain ⟨p,d,i,j,e⟩ := w.entry z
    refine ⟨z,k,(e.blocked B tm).mpr ⟨m,h₀,?_⟩⟩
    by_contra bad
    obtain ⟨q,u,_,_,c,e',i',plays⟩ := add_open B w vm h l h₀ e bad
    exact r q u (mem_sep.mpr ⟨q.property,(e'.posted B mm).mpr
      ⟨c,(pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp e'.pos).1 i')).2).2,i',plays⟩⟩)
  rintro ⟨z,k,t⟩
  obtain ⟨p,d,i,j,e⟩ := w.entry z
  obtain ⟨m,h₀,o⟩ := (e.blocked B tm).mp t
  refine ⟨m,h₀,?_⟩
  rintro ⟨c,_,s,v⟩
  obtain ⟨q,k',_,_,_,_,e',u⟩ := (weight_read B.space w weights g).mp s
  obtain ⟨z',h',l₁,l₂⟩ := g.directed k k'
  obtain ⟨_,_,_,_,e''⟩ := w.entry z'
  have cm := (fin_mem.mp (pair_mem_prod.mp (pair_mem_prod.mp ((fin_mem.mp e'.pos).1 u)).2).2).2.1
  have avoid := e''.apart _ nm _ (B.transitive B.nat h₀) _ tm _ cm
    ((instructions_mono w l₁ e e'').2 o) ((instructions_mono w l₂ e' e'').1 u)
  exact avoid_misses fn a b (sub z' h' e'') avoid v

end IU1634.Internal
