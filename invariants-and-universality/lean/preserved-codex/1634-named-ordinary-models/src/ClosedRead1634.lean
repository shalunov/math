import SwapGeneric1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P Q R : InternalForcing M} (J : IsProduct P Q R)
    {A T V σ F E : ZFSet.{u}} {G : Set R.Conditions}

include B J in
theorem ClosedIn.read (d : ClosedIn P) (g : Generic R G)
    (w : IsCohen M A omega Q) (r : Ranked M Q.carrier)
    {X} (xm : X ∈ extension R G) :
    ∃ S ∈ M, S ⊆ prod omega Q.carrier ∧ Below M S omega ∧ Decodes Q (J.right G) S X := by
  obtain ⟨σ,sm,nm,rfl⟩ := (mem_extension R G _).mp xm
  obtain ⟨T,h⟩ := entries_exist B R B.nat sm nm
  obtain ⟨V,v⟩ := B.space.power r.1
  have a := (J.project (B.axioms.basic.checkFragment R).toGroundBase g).1
  obtain ⟨p₀,i⟩ := a.nonempty
  have gm := B.space.prod B.nat B.nat
  obtain ⟨p,hp,_,l⟩ := d.meet B gm B.grid_small (settles_mem B P Q h.mem v.1) a p₀ i (by
    intro t j q _
    obtain ⟨x,u,y,b,rfl⟩ := mem_prod.mp j
    obtain ⟨s,c,D,m,z,e⟩ := code_dense B J h w q x b
    exact ⟨s,c,(settles_iff B P Q s v u b).mpr ⟨_,(v.2 _).mpr ⟨m,z⟩,e⟩⟩) (by
    intro t j q s c f
    obtain ⟨x,u,y,b,rfl⟩ := mem_prod.mp j
    obtain ⟨D,m,e⟩ := (settles_iff B P Q q v u b).mp f
    exact (settles_iff B P Q s v u b).mpr ⟨D,m,net_down J h c ((v.2 _).mp m).2 e⟩)
  obtain ⟨F,fm,k,z⟩ := select_nets B P Q p h.mem v r (by
    intro t j
    obtain ⟨_,_,D,_,m,e⟩ := rel_mem.mp (l t j)
    exact ⟨D,m,e⟩)
  let L := relation grid Q.carrier (fun t q => ∃ D ∈ M, pair t D ∈ F ∧ q ∈ D)
  have lm : L ∈ M := B.rel gm r.1 (by internal_def)
  let E := PastRows M Q.carrier L grid
  have em := B.past r.1 lm gm
  have sub : E ⊆ Q.carrier := fun _ u => (mem_sep.mp u).1
  have c := B.omega_square
  have small : Below M E omega := by
    refine c.union B r.1 gm lm (Ranked.mul B r (c.rank B.nat (B.idBound B.nat)))
      B.grid_small ?_ em sub ?_
    · intro j b
      obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp b
      obtain ⟨D,i,_⟩ := k.2 _ b
      obtain ⟨m,s⟩ := (v.2 D).mp (pair_mem_prod.mp (k.1 i)).2
      refine ⟨D,m,s,B.decode_width m B.nat c.inf.1.1 (z _ _ _ i).1,?_⟩
      intro x _ e
      obtain ⟨_,_,_,_,i',u⟩ := rel_mem.mp e
      exact func_single k i' i ▸ u
    intro q u
    obtain ⟨_,j,_,b,l⟩ := mem_sep.mp u
    exact ⟨j,b,l⟩
  have thin : Thin J T p E := by
    intro n hn i hi u up q y hit
    have j := pair_mem_prod.mpr ⟨hn,hi⟩
    obtain ⟨D,e,_⟩ := k.2 _ j
    obtain ⟨m,s⟩ := (v.2 D).mp (pair_mem_prod.mp (k.1 e)).2
    obtain ⟨_,b,r⟩ := z _ _ _ e
    obtain ⟨x,dm,t,a,_,ac,c₁,c₂⟩ := r _ (P.down P.carrier_mem u.property) up _
      (Q.down Q.carrier_mem q.property) q.property y ((records_iff J u q).mpr hit)
    exact ⟨⟨_,s t⟩,mem_sep.mpr ⟨s t,_,B.transitive gm j,j,rel_mem.mpr ⟨j,s t,D,m,e,t⟩⟩,
      (records_iff J p ⟨_,s t⟩).mp (b _ dm t),⟨_,ac⟩,c₁,c₂⟩
  let S := relation omega E (fun n q => RecordsBit M T n p.val q)
  have pm := P.down P.carrier_mem p.property
  have tm := h.mem
  have m : S ∈ M := B.rel B.nat em (by unfold RecordsBit; internal_def)
  refine ⟨S,m,?_,B.compose m B.nat (B.below_sub m (B.space.prod B.nat em)
    (show S ⊆ prod omega E from fun _ e => (mem_sep.mp e).1))
    (c.mul B B.nat em (B.idBound B.nat) small),?_⟩
  · intro z t
    obtain ⟨_,n,i,q,o,rfl,_⟩ := mem_sep.mp t
    exact pair_mem_prod.mpr ⟨i,sub o⟩
  intro n j
  rw [thin_read B J h w g p hp em thin j]
  exact ⟨fun ⟨q,t,b,y⟩ => ⟨q,t,rel_mem.mpr ⟨j,b,(records_iff J p q).mpr y⟩⟩,
    fun ⟨q,t,y⟩ => ⟨q,t,(rel_mem.mp y).2.1,(records_iff J p q).mp (rel_mem.mp y).2.2⟩⟩

end IU1634.Internal
