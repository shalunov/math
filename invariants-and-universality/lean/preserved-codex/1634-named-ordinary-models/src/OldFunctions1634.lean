import FirstPreserved1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t I X F σ H : ZFSet.{u}}
  {P : InternalForcing M} {G : Set P.Conditions}

def Supplies (M H p i : ZFSet.{u}) := ∃ y ∈ M, Reports M H p i y
def Settled (M C O H i p : ZFSet.{u}) := Supplies M H p i ∨
    ¬ ∃ q ∈ M, q ∈ C ∧ pair q p ∈ O ∧ Supplies M H q i

include B in
theorem Reading.supply (h : Reading P I X σ H)
    (p : P.Conditions) (i) : Supplies M H p.val i ↔ ∃ y, Positive P H p i y := by
  constructor
  · rintro ⟨y,_,_,_,rfl,d⟩
    exact ⟨y,d⟩
  rintro ⟨y,d⟩
  obtain ⟨u,v,_⟩ := (h.lookup _ _ _).mp d
  have m := B.transitive h.right v
  exact ⟨y,m,_,B.space.pairing (B.transitive h.left u) m,rfl,d⟩

include B in
theorem Reading.simultaneous (h : Reading P I X σ H) (g : Generic P G)
    (v : Levels M l a b c t) (u : IsCohen M t a P) (k : Below M I omega)
    (f : IsFunc I X (val P G σ)) :
    ∃ p ∈ G, ∀ i ∈ I, ∃ y, Positive P H p i y := by
  have c₀ := P.carrier_mem
  have o := P.order_mem
  have m := h.mem
  let R := relation I P.carrier (Settled M P.carrier P.orderCode H)
  have r : R ∈ M := B.rel h.left c₀ (by unfold Settled Supplies Reports; internal_def)
  obtain ⟨p,hp⟩ := g.nonempty
  obtain ⟨s,hs,_,d⟩ := prep_meet B v u h.left k r g p hp (by
    intro i hi x _
    by_cases w : ∃ q ∈ M, q ∈ P.carrier ∧ pair q x.val ∈ P.orderCode ∧ Supplies M H q i
    · obtain ⟨q,_,a,b,e⟩ := w
      exact ⟨⟨q,a⟩,b,rel_mem.mpr ⟨hi,a,.inl e⟩⟩
    exact ⟨x,P.refl _,rel_mem.mpr ⟨hi,x.property,.inr w⟩⟩) (by
    intro i hi x y l w
    refine rel_mem.mpr ⟨hi,y.property,?_⟩
    rcases (rel_mem.mp w).2.2 with e|e
    · obtain ⟨z,a⟩ := (h.supply B x i).mp e
      exact .inl ((h.supply B y i).mpr ⟨z,h.down B l a⟩)
    refine .inr ?_
    rintro ⟨q,qm,qc,ql,qe⟩
    exact e ⟨q,qm,qc,P.trans (p := ⟨_,qc⟩) (q := y) (r := x) ql l,qe⟩)
  refine ⟨s,hs,fun i hi => (h.supply B s i).mp (((rel_mem.mp (d i hi)).2.2).resolve_right ?_)⟩
  obtain ⟨z,w,_⟩ := f.2 i hi
  obtain ⟨q,hq,b⟩ := (h.read B g hi (pair_mem_prod.mp (f.1 w)).2).mp w
  obtain ⟨y,_,l,e⟩ := g.directed hq hs
  exact fun a => a ⟨_,P.down c₀ y.property,y.property,e,(h.supply B y i).mpr ⟨z,h.down B l b⟩⟩

include B in
theorem old_functions (v : Levels M l a b c t) (u : IsCohen M t a P) (g : Generic P G)
    (hi : I ∈ M) (hx : X ∈ M) (k : Below M I omega)
    (hf : F ∈ extension P G) (f : IsFunc I X F) : F ∈ M := by
  obtain ⟨σ,hs,hn,rfl⟩ := (mem_extension P G F).mp hf
  obtain ⟨H,m⟩ := matrix_exists B P hi hx hs
  have h : Reading P I X σ H := ⟨m,hs,hn,hi,hx⟩
  obtain ⟨p,hp,e⟩ := h.simultaneous B g v u k f
  have pm := P.down P.carrier_mem p.property
  have hm := m.mem
  have r : relation I X (Reports M H p.val) ∈ M :=
    B.rel hi hx (by unfold Reports; internal_def)
  suffices w : val P G σ = relation I X (Reports M H p.val) from w.symm ▸ r
  apply ZFSet.ext
  intro z
  constructor
  · intro m
    obtain ⟨i,a,x,b,rfl⟩ := mem_prod.mp (f.1 m)
    obtain ⟨y,d⟩ := e _ a
    have t := (h.read B g a ((h.lookup _ _ _).mp d).2.1).mpr ⟨p,hp,d⟩
    obtain rfl := func_single f m t
    exact rel_mem.mpr ⟨a,b,_,B.space.pairing (B.transitive hi a) (B.transitive hx b),rfl,d⟩
  intro m
  obtain ⟨i,a,x,b,rfl⟩ := mem_prod.mp (mem_sep.mp m).1
  obtain ⟨_,_,_,_,rfl,d⟩ := rel_mem.mp m
  exact (h.read B g a b).mpr ⟨p,hp,d⟩

end IU1634.Internal
