import ProbeFamilies1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t D H σ : ZFSet.{u}} {P : Plain M a b c}

include B in
theorem probe_capture (v : Levels M l a b c t) (h : Reading P.full a b σ H)
    (p : P.full.Conditions) (k : DecidesAll P.full a H p) :
    ∃ z : P.full.Conditions, P.full.le z p ∧ ∃ Y, AtMost M a Y ∧ Y ⊆ P.full.carrier ∧
      ∀ r : P.full.Conditions, P.full.le r z → ∀ i ∈ a,
        ∃ q : P.full.Conditions, q.val ∈ Y ∧ (∃ y ∈ b, Positive P.full H q i y) ∧
          ∃ u : P.full.Conditions, P.full.le u r ∧ P.full.le u q := by
  have m := probes_in B v p h.mem
  have s := (v.steps B).2.1
  obtain ⟨D,dm,sub,lin,maxi⟩ := maximal_chain B s m.1 m.2
    (fun _ t => rel_mem.mpr ⟨t,t,.inl rfl⟩) (fun _ => probes_small B v)
  have d : D ⊆ prod a P.full.carrier := by
    intro x u
    have l := sub u
    unfold Probes relation at l
    exact (mem_sep.mp l).1
  obtain ⟨Y,ym,yc,e⟩ := project_snd B s.base v.first.1 P.full.carrier_mem dm d
  have comp : ComparableTops M b Y := by
    intro x t y u
    obtain ⟨_,_,i⟩ := (e _).mp t
    obtain ⟨_,_,j⟩ := (e _).mp u
    exact (lin _ i _ j).imp (probe_top B) (probe_top B)
  have base (x) (t : x ∈ Y) : TopBelow M b x p.val := by
    obtain ⟨_,_,i⟩ := (e _).mp t
    exact top_mono B ⟨_,yc t⟩ p (rel_mem.mp (sub i)).2.2.2.1
  obtain ⟨z,l,o⟩ := top_fusion B v p ym yc comp base
  refine ⟨z,l,Y,ym,yc,?_⟩
  intro r w i j
  have below := P.full.trans (p := r) (q := z) (r := p) w l
  obtain ⟨x,u,y,n⟩ := k r below i j
  obtain ⟨q,qx,g⟩ := normal_dense B v x
  have qr := P.full.trans (p := q) (q := x) (r := r) qx u
  have qp := P.full.trans (p := q) (q := r) (r := p) qr below
  have im := B.transitive v.first.1 j
  have t := ((h.lookup _ _ _).mp n).2.1
  have ym := B.transitive v.second.1 t
  have cm := P.full.carrier_mem
  have qm := B.transitive cm q.property
  have live : pair i q.val ∈ Probes P p.val H := rel_mem.mpr ⟨j,q.property,g,qp,y,ym,_,
    B.space.pairing im ym,rfl,h.down B qx n⟩
  by_contra no
  have member : pair i q.val ∈ D := by
    apply maxi _ live
    intro y a
    obtain ⟨j,m',r',c,rfl⟩ := mem_prod.mp (d a)
    have le := (top_mono B q r qr).trans ((top_mono B r z w).trans (o r' ((e _).mpr ⟨j,m',a⟩)))
    refine rel_mem.mpr ⟨live,sub a,.inr ⟨_,im,_,qm,_,B.transitive v.first.1 m',
      _,B.transitive cm c,rfl,rfl,rel_mem.mpr ⟨q.property,c,le⟩,?_⟩⟩
    rintro rfl ⟨s,_,sc,b,f⟩
    obtain ⟨_,_,_,_,v,_,_,_,rfl,u⟩ := rel_mem.mp (sub a)
    let q' : P.full.Conditions := ⟨r',c⟩
    have pos : Positive P.full H q' i v := u
    exact no ⟨q',(e _).mpr ⟨_,m',a⟩,⟨v,((h.lookup _ _ _).mp pos).2.1,pos⟩,⟨s,sc⟩,
      P.full.trans (p := ⟨s,sc⟩) (q := q) (r := r) b qr,f⟩
  exact no ⟨q,(e _).mpr ⟨_,j,member⟩,⟨y,t,h.down B qx n⟩,q,qr,P.full.refl q⟩

end IU1634.Internal
