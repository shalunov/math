import BaseWords1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t i j F X V : ZFSet.{u}} {P : Plain M a b c}
    (v : Levels M l a b c t) {G : Set P.locked.Conditions}
    (g : Generic P.locked G) (p : P.add.Conditions)

include B g p in
theorem base_trace (xm : X ∈ M) (m : V ∈ M) :
    ∃ T ∈ extension P.locked G, T ⊆ X ∧ ∀ z ∈ X,
      z ∈ T ↔ ∃ q ∈ G, pair z (P.last.pack p q).val ∈ V := by
  let L := relation X P.locked.carrier (fun z q => ∃ y ∈ M, y = pair p.val q ∧ pair z y ∈ V)
  have pm := P.add.down P.add.carrier_mem p.property
  have lm : L ∈ M := B.rel xm P.locked.carrier_mem (by internal_def)
  obtain ⟨τ,h⟩ := read_set P.locked B.axioms xm lm
  refine ⟨_,reads_mem P.locked h,fun _ x => ((h.2.2 g _).mp x).1,?_⟩
  intro z i
  rw [h.2.2 g]
  constructor
  · rintro ⟨_,q,a,k⟩
    obtain ⟨_,_,_,_,rfl,e⟩ := rel_mem.mp k
    exact ⟨q,a,e⟩
  rintro ⟨q,a,k⟩
  exact ⟨i,_,a,rel_mem.mpr ⟨i,q.property,_,B.space.pairing pm
    (P.locked.down P.locked.carrier_mem q.property),rfl,k⟩⟩

include B v g p in
theorem base_cover (fm : F ∈ M) (f : Injects (prod c c) c F) (u : i ∈ c) :
    ∃ x ∈ c, RowPool M c F i x ∧ ∃ q ∈ G, CoversTop M a (P.last.pack p q).val x := by
  have im := B.transitive v.third.1 u
  have cm := v.third.1
  have am := v.first.1
  have pm := P.add.down P.add.carrier_mem p.property
  let W := ZFSet.sep (fun q => ∃ x ∈ M, x ∈ c ∧ RowPool M c F i x ∧
    ∃ z ∈ M, z = pair p.val q ∧ CoversTop M a z x) P.locked.carrier
  have wm : W ∈ M := B.sep P.locked.carrier_mem (by unfold RowPool CoversTop Pieces; internal_def)
  obtain ⟨q,r,z⟩ := g.meets wm (fun _ e => (mem_sep.mp e).1) (by
    intro y
    obtain ⟨z,l,x,i,e,A,m,R,n,D,s,S,j,k,h⟩ := coverage_dense B v fm f u (P.last.pack p y)
    obtain ⟨p',q',rfl⟩ := P.last.unpack z
    exact ⟨q',((P.last.order p' p q' y).mp l).2,mem_sep.mpr ⟨q'.property,_,B.transitive cm i,i,
      e,_,B.space.pairing pm (P.locked.down P.locked.carrier_mem q'.property),rfl,
      A,m,R,n,D,s,S,j,move_pieces pm k,h⟩⟩)
  obtain ⟨_,x,_,a,b,_,_,rfl,h⟩ := mem_sep.mp z
  exact ⟨_,a,b,q,r,h⟩

end IU1634.Internal
