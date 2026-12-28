import GreedyRows1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {P : InternalForcing M} {b c I X H σ : ZFSet.{u}}

def Overlaps (M C O x y : ZFSet.{u}) :=
  ∃ i ∈ M, ∃ p ∈ M, ∃ q ∈ M, x = pair i p ∧ y = pair i q ∧ CompatibleAt M C O p q

include B in
theorem overlap_limit (h : Chain P b) (s : Square M b) (im : I ∈ M) (u : Below M I b)
    (xm : X ∈ M) (sub : X ⊆ prod I P.carrier) {D} (dm : D ∈ M)
    (d : SeparatedSet X (relation X X (Overlaps M P.carrier P.orderCode)) D) :
    Below M D b := by
  have pc := P.carrier_mem
  let L := relation I X (fun i z => z ∈ D ∧ ∃ p ∈ M, z = pair i p)
  have lm : L ∈ M := B.rel im xm (by internal_def)
  have rx := Ranked.subset B (Ranked.mul B (s.rank im u) h.ranked) xm sub
  apply s.union B xm im lm (Ranked.mul B rx (s.rank s.mem (B.idBound s.mem))) u _ dm d.1
  · intro z t
    obtain ⟨i,a,p,b,e⟩ := mem_prod.mp (sub (d.1 t))
    exact ⟨_,a,rel_mem.mpr ⟨a,d.1 t,t,p,B.transitive pc b,e⟩⟩
  intro i j
  have m := B.transitive im j
  let S := ZFSet.sep (fun p => pair i p ∈ D) P.carrier
  have sm : S ∈ M := B.sep pc (by internal_def)
  have k : Below M S b := by
    apply h.limit _ sm
    refine ⟨fun _ t => (mem_sep.mp t).1,?_⟩
    intro p q a b r l t
    have pa := (mem_sep.mp a).2
    have qb := (mem_sep.mp b).2
    exact Subtype.ext (pair_inj.mp (d.2 _ pa _ qb (rel_mem.mpr ⟨d.1 pa,d.1 qb,
      _,m,_,P.down pc p.property,_,P.down pc q.property,rfl,rfl,
      _,P.down pc r.property,r.property,l,t⟩))).2
  have tm := singleton_in B.space m
  refine ⟨_,B.space.prod tm sm,?_,s.mul B tm sm (B.singleton_bound s m) k,?_⟩
  · intro z t
    obtain ⟨x,a,y,e,rfl⟩ := mem_prod.mp t
    rw [mem_singleton.mp a]
    exact d.1 (mem_sep.mp e).2
  intro z x t
  obtain ⟨_,_,a,_,_,rfl⟩ := rel_mem.mp t
  exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl,mem_sep.mpr ⟨(pair_mem_prod.mp (sub x)).2,a⟩⟩

include B in
theorem Entries.antichains (e : Entries P I σ H) (v : StepBound M b c)
    (h : Chain P b) (u : Below M I b) :
    ∃ D ∈ M, D ⊆ prod I P.carrier ∧ Below M D b ∧ D ⊆ H ∧
    ∀ i ∈ I, ∀ p : P.Conditions, pair i p.val ∈ H →
      ∃ q : P.Conditions, pair i q.val ∈ D ∧ ∃ r : P.Conditions, P.le r p ∧ P.le r q := by
  have im := e.bound
  have hm := e.mem
  have pc := P.carrier_mem
  have po := P.order_mem
  let X := ZFSet.sep (fun z => z ∈ H) (prod I P.carrier)
  have xm : X ∈ M := B.sep (B.space.prod im pc) (by internal_def)
  have sub : X ⊆ prod I P.carrier := fun _ t => (mem_sep.mp t).1
  have rx := Ranked.subset B (Ranked.mul B (v.base.rank im u) h.ranked) xm sub
  let E := relation X X (Overlaps M P.carrier P.orderCode)
  have em : E ∈ M := B.rel xm xm (by unfold Overlaps CompatibleAt; internal_def)
  have rf (x) (a : x ∈ X) : pair x x ∈ E := by
    obtain ⟨i,j,p,k,rfl⟩ := mem_prod.mp (sub a)
    have m := B.transitive pc k
    have l := P.refl ⟨p,k⟩
    exact rel_mem.mpr ⟨a,a,_,B.transitive im j,_,m,_,m,rfl,rfl,_,m,k,l,l⟩
  have sy (x) (a : x ∈ X) (y) (b : y ∈ X) (k : pair x y ∈ E) : pair y x ∈ E := by
    obtain ⟨_,_,_,m,_,n,_,r,g,l,_,s,t,i,j⟩ := rel_mem.mp k
    exact rel_mem.mpr ⟨b,a,_,m,_,r,_,n,l,g,_,s,t,j,i⟩
  have bound := fun D => overlap_limit B h v.base im u xm sub (D := D)
  obtain ⟨D,dm,d,hit⟩ := maximal_ground B v rx em rf sy bound
  refine ⟨_,dm,fun _ t => sub (d.1 t),bound _ dm d,fun _ t => (mem_sep.mp (d.1 t)).2,?_⟩
  intro i j p m
  obtain ⟨y,a,k⟩ := hit _ (mem_sep.mpr ⟨pair_mem_prod.mpr ⟨j,p.property⟩,m⟩)
  obtain ⟨_,_,_,_,_,_,q,_,x,rfl,r,_,t,l,s⟩ := rel_mem.mp k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp x
  exact ⟨⟨q,(pair_mem_prod.mp (sub (d.1 a))).2⟩,a,⟨r,t⟩,l,s⟩


include B in
theorem Entries.nice (e : Entries P I σ H) (v : StepBound M b c)
    (h : Chain P b) (u : Below M I b) :
    ∃ D ∈ M, D ⊆ prod I P.carrier ∧ Below M D b ∧
      ∀ {G : Set P.Conditions}, Generic P G → ∀ i ∈ I,
        i ∈ val P G σ ↔ ∃ p ∈ G, pair i p.val ∈ D := by
  obtain ⟨D,dm,s,k,a,t⟩ := e.antichains B v h u
  refine ⟨D,dm,s,k,?_⟩
  intro G g i j
  rw [e.hit g _ j]
  refine ⟨?_,fun ⟨q,w,r⟩ => ⟨q,w,a r⟩⟩
  rintro ⟨p,l,y⟩
  have im := B.transitive e.bound j
  have pc := P.carrier_mem
  have po := P.order_mem
  let L := ZFSet.sep (fun r => ∃ q ∈ M, q ∈ P.carrier ∧ pair i q ∈ D ∧ pair r q ∈ P.orderCode)
    P.carrier
  have lm : L ∈ M := B.sep pc (by internal_def)
  obtain ⟨r,m,_,b⟩ := ground_meet_below B g lm p l (by
    intro p' l'
    obtain ⟨q,d,r,w,z⟩ := t i j p' (e.down l' y)
    exact ⟨r,w,mem_sep.mpr ⟨r.property,_,P.down pc q.property,q.property,d,z⟩⟩)
  obtain ⟨_,q,_,c,f,x⟩ := mem_sep.mp b
  exact ⟨⟨q,c⟩,g.upward m x,f⟩

end IU1634.Internal
