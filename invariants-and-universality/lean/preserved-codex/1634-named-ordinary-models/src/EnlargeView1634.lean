import MarkCells1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (B : Ground M l) {a b c t i j x y z w q d e r p f g u J F X A D S O H K Y : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t) (s : SignedStage C X F J)

include B v s in
theorem GView.finish (h : GView C q d e r) (y : Graph M b a f g)
    (w : AtMost M omega D) (l : D ⊆ c) (fm : f ∈ M) (gm : g ∈ M)
    (o : Induces f g d e) : GView C q f g (r ∪ Blanks M b D f r) := by
  have k := (v.steps B).1
  have a := blanks_small B v w ⟨fm,k.reduce B fm y.2.1⟩ l h.entries.1
  have u := h.entries.merge B v a
  have z := P.locked.refl ⟨_,h.base⟩
  refine s.build B v h.base fm gm y u ?_ ?_
  · intro i A t
    rcases mem_union.mp t with t|t
    · exact (h.admits B s t).lower z o.1
    obtain ⟨_,_,_,j,rfl,_⟩ := rel_mem.mp t
    exact .inl ⟨_,j,rfl⟩
  intro i A L t j x z' eq
  subst A
  have old := mark_paint.mp t
  rcases mem_union.mp j with j|j
  · have im := (B.unpair (B.transitive u.1 t)).1
    exact ((h.pair_rule B v.second.1 v.third.1 s.raw s.edges old j).lower B z o
      (trunc_mono M i (fun _ k => mem_union.mpr (.inl k))) fm gm (trunc_in B im u.1)) _ _ rfl
  obtain ⟨_,_,p,m,rfl,n⟩ := rel_mem.mp j
  refine ⟨?_,fun _ _ t => (image_ne_ban t.symm).elim⟩
  intro t
  obtain rfl := (pair_inj.mp t).2
  have d := (Paint.typed h.entries old).2
  exact n ⟨x,d.1,(has_image_iff B v.second.1 d.1 d.2).mpr old⟩

include B v in
theorem more_vertices (h : GView C q d e r) (w : AtMost M omega f) (l : f ⊆ b) (o : d ⊆ f) :
    ∃ g ∈ M, Graph M b a f g ∧ Induces f g d e := by
  let g := relation f f (fun x y => x = y ∨ pair x y ∈ e)
  have m := h.edges
  have y := h.graph.2.2
  refine ⟨g,B.rel w.1 w.1 (by internal_def),⟨l,⟨_,v.first.2.1.1,w.2⟩,?_,?_⟩,o,?_⟩
  · intro p a
    unfold g relation at a
    exact (mem_sep.mp a).1
  · intro x i
    refine ⟨rel_mem.mpr ⟨i,i,.inl rfl⟩,fun z j n => rel_mem.mpr ⟨j,i,?_⟩⟩
    rcases (rel_mem.mp n).2.2 with e|t
    · exact .inl e.symm
    obtain ⟨a,b⟩ := pair_mem_prod.mp (y.1 t)
    exact .inr ((y.2 _ a).2 _ b t)
  intro x i z j
  refine ⟨fun n => ?_,fun t => rel_mem.mpr ⟨o i,o j,.inr t⟩⟩
  rcases (rel_mem.mp n).2.2 with rfl|t
  · exact (y.2 _ i).1
  exact t
end IU1634.Internal
