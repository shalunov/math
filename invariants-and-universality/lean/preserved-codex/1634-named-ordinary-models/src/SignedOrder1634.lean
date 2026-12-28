import GroundGates1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i x y z w q d e r J F X A D O H : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v s in
theorem SignedStage.down : LowerSigns P.locked c b O H := by
  intro p q d e r f g u i x y dm em rm a b c' l h m
  constructor
  · intro t
    obtain ⟨ic,am,_,k⟩ := (s.rule (fun _ j => a (h.1 j))).mp t
    have z := (pair_mem_prod.mp (P.locked.order_sub l)).1
    exact (s.rule a).mpr ⟨ic,am,s.raw.data z dm em rm a b c',k.lower l h.1⟩
  rw [s.edges]
  exact edge_book_lower B v.second.1 v.third.1 s.raw dm em rm a b c' l h m

include B s in
theorem GView.admits (h : GView C q d e r) (m : pair i A ∈ r) :
    Admits C F J i A q d := by
  obtain ⟨im,am⟩ := B.unpair (B.transitive h.entries.1 m)
  have t := (passes_iff B h.base_mem h.dom h.edges h.entries).mp h.law _ im _ am m
  exact ((s.rule h.graph.1).mp t.1).2.2.2

include B v s in
theorem SignedStage.build (k : q ∈ P.locked.carrier) (dm : d ∈ M) (em : e ∈ M)
    (g : Graph M b a d e) (a' : Support M c b a r)
    (one : ∀ i A, pair i A ∈ r → Admits C F J i A q d)
    (two : ∀ i A D, pair i A ∈ r → pair i D ∈ r → PairRule P J i A D q d e (Trunc M i r)) :
    GView C q d e r := by
  have qm := P.locked.down P.locked.carrier_mem k
  refine ⟨k,dm,em,g,a',(passes_iff B qm dm em a').mpr ?_⟩
  intro i im A _ m
  obtain ⟨ic,l⟩ := pair_mem_prod.mp (a'.2.1 m)
  have u := s.raw.data k dm em (trunc_in B im a'.1) g.1 g.edges_sub
    (fun _ j => a'.2.1 ((trunc_cut M i r).1 j))
  refine ⟨(s.rule g.1).mpr ⟨ic,l,u,one _ _ m⟩,?_⟩
  intro D _ n
  rw [s.edges]
  exact (edge_book_iff B v.second.1 v.third.1 s.raw).mpr
    ⟨ic,l,(pair_mem_prod.mp (a'.2.1 n)).2,u,two _ _ _ m n⟩

theorem Stamped.source (f : Injects (prod b b) b F)
    (a : Stamped b F x z) (k : Stamped b F y z) : x = y := by
  obtain ⟨_,_,l⟩ := a
  obtain ⟨_,_,r⟩ := k
  exact (pair_inj.mp (f.2 _ _ _ l r)).1

include B v s in
theorem SignedStage.at_bank {U V σ} (j : Listed M J i U V)
    (k : SignedBank C.graph (prod b b) b σ U V) : SignedAt C i U V := by
  intro q d e r h x z u
  obtain ⟨_,l,t,_,_⟩ := (h.admits B s u).paint
  refine ⟨l,?_⟩
  intro y w a
  obtain ⟨_,_,t',_,_⟩ := (h.admits B s a).paint
  refine ⟨fun eq => Stamped.source s.inject t (eq.symm ▸ t'),?_⟩
  intro xy
  have p := h.pair_rule B v.second.1 v.third.1 s.raw s.edges u a
  have e := ((p x z rfl).2 y w rfl xy).2.2
  exact ⟨fun l => (e.1 l).sound B s.book j k h,fun l => (e.2 l).sound B s.book j k h⟩

end IU1634.Internal
