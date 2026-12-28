import GraphCandidates1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i q p f r u J F X A D O H K Y I L : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H} (v : Levels M l a b c t)

include B v in
theorem horizontal_capture (k : Horizontals C) (im : AtMost M a I)
    (j : P.locked.Conditions) (lm : L ∈ M) :
    ∃ q : P.locked.Conditions, P.locked.le q j ∧ ∃ Y, AtMost M a Y ∧ Y ⊆ C.graph.carrier ∧
      ∀ i ∈ I, ∀ p : C.graph.Conditions, UnderBase M P.locked.orderCode p.val q.val →
        RegularGraph M p.val → pair i p.val ∈ L →
        ∃ r : C.graph.Conditions, r.val ∈ Y ∧ pair i r.val ∈ L ∧
          ∃ t : C.graph.Conditions, C.graph.le t p ∧ C.graph.le t r := by
  have cm := C.graph.carrier_mem
  have m := candidates_in B v C im (P.locked.down P.locked.carrier_mem j.property) lm
  have s := (v.steps B).2.1
  obtain ⟨D,dm,sub,lin,maxi⟩ := maximal_chain B s m.1 m.2
    (fun _ t => rel_mem.mpr ⟨t,t,.inl rfl⟩) (fun _ => horizontal_size B v k im)
  have d : D ⊆ prod I C.graph.carrier := fun _ e => candidates_sub (sub e)
  obtain ⟨Y,ym,yc,e⟩ := project_snd B s.base im.1 cm dm d
  obtain ⟨z,l,o⟩ := graph_roof B v (C := C) j ym yc (by
    intro x t y u
    obtain ⟨_,_,a⟩ := (e _).mp t
    obtain ⟨_,_,b⟩ := (e _).mp u
    exact (lin _ a _ b).imp (fun w => top_at B w (yc t)) (fun w => top_at B w (yc u))) (by
      intro x t
      obtain ⟨_,_,i⟩ := (e _).mp t
      exact (rel_mem.mp (sub i)).2.2.2.1)
  refine ⟨z,l,Y,ym,yc,?_⟩
  intro i a p w h t
  have pm := B.transitive cm p.property
  have m : pair i p.val ∈ Candidates C I j.val L :=
    rel_mem.mpr ⟨a,p.property,h,w.lower (P := P) l,t⟩
  by_contra no
  have member : pair i p.val ∈ D := by
    apply maxi _ m
    intro y u
    obtain ⟨b,g,r,n,rfl⟩ := mem_prod.mp (d u)
    have v := (e _).mpr ⟨_,g,u⟩
    refine rel_mem.mpr ⟨m,sub u,.inr ⟨_,B.transitive im.1 a,_,pm,_,B.transitive im.1 g,
      _,B.transitive cm n,rfl,rfl,ahead_lower B (P := P) (o _ v) w,?_⟩⟩
    rintro rfl ⟨s,_,sc,b,f⟩
    exact no ⟨⟨_,n⟩,v,(rel_mem.mp (sub u)).2.2.2.2,⟨_,sc⟩,b,f⟩
  exact no ⟨p,(e _).mpr ⟨_,a,member⟩,t,p,C.graph.refl _,C.graph.refl _⟩

end IU1634.Internal
