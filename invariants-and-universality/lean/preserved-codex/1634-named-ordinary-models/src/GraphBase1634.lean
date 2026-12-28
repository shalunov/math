import GraphFields1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {I a b c t O H q d e r q' d' e' r' : ZFSet.{u}}
    {P : Plain M a b c} {C : Comparison P O H}

theorem DirectedIn.view (u : DirectedIn C.graph I) (m : GData q d e r ∈ I) :
    GView C q d e r := by
  obtain ⟨_,_,_,_,x,y⟩ := graph_view C (u.sub m)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := data_inj x
  exact y

theorem DirectedIn.joint (u : DirectedIn C.graph I) (m : GData q d e r ∈ I)
    (n : GData q' d' e' r' ∈ I) :
    ∃ p D E S, GData p D E S ∈ I ∧
      (pair p q ∈ P.locked.orderCode ∧ Induces D E d e ∧ r ⊆ S) ∧
      (pair p q' ∈ P.locked.orderCode ∧ Induces D E d' e' ∧ r' ⊆ S) := by
  obtain ⟨z,l,h,k⟩ := u.direct _ m _ n
  obtain ⟨p,D,E,S,rfl,_⟩ := graph_view C (u.sub l)
  exact ⟨_,_,_,_,l,graph_le C h,graph_le C k⟩

include B in
theorem graph_base_bound (v : Levels M l a b c t) (u : DirectedIn C.graph I)
    (s : Below M I omega) :
    ∃ p : P.locked.Conditions, ∀ q d e r, GData q d e r ∈ I → pair p.val q ∈ P.locked.orderCode := by
  let X := P.locked.carrier
  let L := relation I X (Part M true)
  have lm : L ∈ M := B.rel u.mem P.locked.carrier_mem (by simp only [Part]; internal_def)
  let J := ZFSet.sep (fun z => ∃ p ∈ M, pair p z ∈ L) X
  have jm : J ∈ M := B.sep P.locked.carrier_mem (by internal_def)
  have hit {q d e r} (m : GData q d e r ∈ I) : q ∈ J := by
    have w := u.view m
    have k := B.space.pairing (B.space.pairing w.dom w.edges) w.entries.1
    exact mem_sep.mpr ⟨w.base,_,B.transitive u.mem m,rel_mem.mpr ⟨m,w.base,_,k,rfl⟩⟩
  have back {q} (n : q ∈ J) : ∃ d e r, GData q d e r ∈ I := by
    obtain ⟨_,p,_,m⟩ := mem_sep.mp n
    obtain ⟨i,_,x,_,t⟩ := rel_mem.mp m
    obtain ⟨_,_,_,_,rfl,_⟩ := graph_view C (u.sub i)
    exact ⟨_,_,_,(pair_inj.mp t).1 ▸ i⟩
  have h : DirectedIn P.locked J := by
    refine ⟨jm,fun _ m => (mem_sep.mp m).1,?_⟩
    intro p i q j
    obtain ⟨d,e,r,l⟩ := back i
    obtain ⟨d',e',r',k⟩ := back j
    obtain ⟨_,_,_,_,y,a,b⟩ := u.joint l k
    exact ⟨_,hit y,a.1,b.1⟩
  have j : Below M J omega := by
    refine B.image_bound B.omega_square u.mem jm lm s
      (fun _ _ _ p q => part_unique (rel_mem.mp p).2.2 (rel_mem.mp q).2.2) ?_
    intro x i
    obtain ⟨_,p,_,r⟩ := mem_sep.mp i
    exact ⟨_,(rel_mem.mp r).1,r⟩
  have k := v.steps B
  obtain ⟨p,w⟩ := block_fusion B k.1 k.2.1 (v.bc B).2 P.q h j
  exact ⟨_,fun _ _ _ _ e => w _ (hit e)⟩

end IU1634.Internal
