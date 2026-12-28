import CohenIndex1634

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
    {a b c t A : ZFSet.{u}} {G : Set R.Conditions}

include B J in
theorem ClosedIn.preserve (d : ClosedIn P) (v : StepBound M omega a)
    (w : IsCohen M A omega Q) (g : Generic R G) : NoCollapse R G a := by
  intro i hi σ hs hn f
  have im := B.transitive v.mem hi
  have small := B.short v.next B.nat v.mem hi
  obtain ⟨H,m⟩ := matrix_exists B R v.mem im hs
  have h : Reading R a i σ H := ⟨m,hs,hn,v.mem,im⟩
  obtain ⟨r,t,z⟩ := h.separate B g f.2
  obtain ⟨p₀,q,rfl⟩ := J.unpack r
  have gl := (J.project (B.axioms.basic.checkFragment R).toGroundBase g).1
  have hm := B.space.prod im B.nat
  have u := B.times_omega im small
  have req := requirements_mem B P Q q v.mem im h.mem
  have atp (p : P.Conditions) {j k} (s : j ∈ i) (a' : k ∈ omega) :=
    requirements_iff B (X := a) (H := H) P Q p q s im a'
  have cm (p : P.Conditions) {j k} (s : j ∈ i) (a' : k ∈ omega) :=
    choices_mem B P Q v.mem h.mem (P.down P.carrier_mem p.property)
      (Q.down Q.carrier_mem q.property) (B.transitive im s) (B.transitive B.nat a')
  obtain ⟨p,hp,_,e⟩ := d.meet B hm u req gl p₀ ⟨q,t⟩ (by
    intro y hy a l
    obtain ⟨j,s,k,b,rfl⟩ := mem_prod.mp hy
    obtain ⟨x,g,z'⟩ := finite_refinement B J h w p₀ q z a l j b
    obtain ⟨F,fm,i⟩ := B.finite_bound (cm x s b) z'
    exact ⟨x,g,(atp x s b).mpr ⟨_,fm,B.coding B.nat i⟩⟩) (by
    intro y hy a a' l v
    obtain ⟨j,s,k,b,rfl⟩ := mem_prod.mp hy
    obtain ⟨F,fm,f,i⟩ := (atp a s b).mp v
    exact (atp a' s b).mpr ⟨F,fm,fun _ r t => f _ r (choices_mono P Q l t),i⟩)
  have k := v.square B
  have aRank := k.rank (B.space.prod v.mem B.nat)
    (k.mul B v.mem B.nat (B.idBound v.mem) (k.omega_le B))
  have pool := pool_mem B P Q p q v.mem im h.mem
  apply v.next.2.1.2 _ v.next.1
  refine B.countable_union v.mem hm pool aRank u ?_ v.mem (fun _ h => h) ?_
  · intro y hy
    obtain ⟨j,s,k,b,rfl⟩ := mem_prod.mp hy
    have t := cm p s b
    have l := B.decode_width t B.nat B.natInfinite.1.1 ((atp p s b).mp (e _ hy))
    refine ⟨_,t,choices_sub _ _ _ _ _ _ _ _,l,?_⟩
    intro x hx z
    obtain ⟨_,_,_,_,_,_,m,r⟩ := rel_mem.mp z
    obtain ⟨rfl,rfl⟩ := pair_inj.mp m
    exact mem_sep.mpr ⟨hx,r⟩
  intro x hx
  obtain ⟨j,u,_⟩ := f.1.2 x hx
  have ji := (pair_mem_prod.mp (f.1.1 u)).2
  obtain ⟨s,y,k⟩ := (h.read B g hx ji).mp u
  obtain ⟨r,_,o,l⟩ := g.directed y ((J.factors g p q).mpr ⟨hp,((J.factors g p₀ q).mp t).2⟩)
  obtain ⟨a,b,rfl⟩ := J.unpack r
  obtain ⟨b₁,b₂⟩ := (J.order _ _ _ _).mp l
  obtain ⟨n,nm,j'⟩ := B.width (Q.down Q.carrier_mem b.property) (w.finite b)
  have m := (choices_iff B J h p q (i := j) (k := n) x).mpr
    ⟨a,b,b₁,b₂,h.down B o k,j'⟩
  have c := pair_mem_prod.mpr ⟨ji,nm⟩
  exact ⟨_,c,rel_mem.mpr ⟨c,hx,_,B.transitive im ji,_,B.transitive B.nat nm,rfl,(mem_sep.mp m).2⟩⟩

include B in
theorem plain_first (v : Levels M l a b c t) (D : Plain M a b c)
    {G : Set D.full.Conditions} (g : Generic D.full G) : NoCollapse D.full G a := by
  obtain ⟨S,U⟩ := product_exists D.locked D.add B.space
  have k := (plain_closed B v D).preserve B U (v.steps B).1 D.reals (transpose_generic B D.last U g)
  intro i hi σ m n f
  have l := (mem_extension D.full G _).mpr ⟨σ,m,n,rfl⟩
  have p := B.space.prod v.first.1 (B.transitive v.first.1 hi)
  have y := transpose_subsets B D.last U g p l f.1.1
  obtain ⟨τ,tm,tn,e⟩ := (mem_extension S _ _).mp y
  exact k i hi τ tm tn (e ▸ f)

end IU1634.Internal
