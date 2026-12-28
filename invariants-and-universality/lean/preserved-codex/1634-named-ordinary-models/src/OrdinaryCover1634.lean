import ProductSchedule1634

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
    {X Y H σ A a b c t : ZFSet.{u}} {G : Set R.Conditions}

def Pool (P Q : InternalForcing M) (X Y H p q : ZFSet.{u}) :=
  relation (prod Y omega) X (fun w x =>
    ∃ i ∈ M, ∃ k ∈ M, w = pair i k ∧ Poss M P.orderCode Q.orderCode H p q i k x)

include B in
theorem pool_mem (P Q : InternalForcing M) (p : P.Conditions) (q : Q.Conditions)
    (hx : X ∈ M) (hy : Y ∈ M) (hh : H ∈ M) : Pool P Q X Y H p.val q.val ∈ M := by
  have u := P.order_mem
  have v := Q.order_mem
  have t := Q.down Q.carrier_mem q.property
  have s := P.down P.carrier_mem p.property
  apply B.rel (B.space.prod hy B.nat) hx
  unfold Poss Reports Width Coding
  internal_def

include B J in
theorem product_cover (v : Levels M l a b c t) (h : Reading R X Y σ H)
    (u : IsCohen M t a P) (w : IsCohen M A omega Q) (small : Below M Y omega)
    (g : Generic R G) (f : ∀ x z y, pair x y ∈ val R G σ → pair z y ∈ val R G σ → x = z)
    (rank : Ranked M (prod X omega)) :
    ∃ D ∈ M, D ⊆ X ∧ Below M D omega ∧
      ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ val R G σ → x ∈ D := by
  obtain ⟨r,hr,z⟩ := h.separate B g f
  obtain ⟨p₀,q,rfl⟩ := J.unpack r
  obtain ⟨p,hp,_,d⟩ := product_schedule B J v h u w small g p₀ q hr z
  have m := pool_mem B P Q p q h.left h.right h.mem
  let E := Pool P Q X Y H p.val q.val
  let D := ZFSet.sep (fun x => ∃ j ∈ M, pair j x ∈ E) X
  have dm : D ∈ M := B.sep h.left (by internal_def)
  have sub : D ⊆ X := fun _ k => (mem_sep.mp k).1
  have im := B.space.prod h.right B.nat
  have rows : NumberedRows M (prod Y omega) X E := by
    intro j e
    obtain ⟨i,hi,k,hk,rfl⟩ := mem_prod.mp e
    have t := choices_mem B P Q h.left h.mem (P.down P.carrier_mem p.property)
      (Q.down Q.carrier_mem q.property) (B.transitive h.right hi) (B.transitive B.nat hk)
    refine ⟨_,t,choices_sub _ _ _ _ _ _ _ _,d i hi k hk,?_⟩
    intro x a b
    obtain ⟨_,_,i',_,k',_,e,t⟩ := rel_mem.mp b
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact mem_sep.mpr ⟨a,t⟩
  have cover (x) (hx : x ∈ D) : ∃ j ∈ prod Y omega, pair j x ∈ E := by
    obtain ⟨_,j,_,a⟩ := mem_sep.mp hx
    exact ⟨j,(rel_mem.mp a).1,a⟩
  refine ⟨D,dm,sub,B.countable_union h.left im m rank (B.times_omega h.right small)
    rows dm sub cover,?_⟩
  intro x hx y hy xy
  obtain ⟨s,hs,k⟩ := (h.read B g hx hy).mp xy
  have pq := (J.factors g p q).mpr ⟨hp,((J.factors g p₀ q).mp hr).2⟩
  obtain ⟨r,_,e,l⟩ := g.directed hs pq
  obtain ⟨i,j,rfl⟩ := J.unpack r
  obtain ⟨li,lj⟩ := (J.order i p j q).mp l
  obtain ⟨n,hn,fn⟩ := B.width (Q.down Q.carrier_mem j.property) (w.finite j)
  have l := (choices_iff B J h p q (i := y) (k := n) x).mpr
    ⟨i,j,li,lj,h.down B e k,fn⟩
  have b := B.transitive h.right hy
  have a := B.transitive B.nat hn
  exact mem_sep.mpr ⟨hx,_,B.space.pairing b a,rel_mem.mpr
    ⟨pair_mem_prod.mpr ⟨hy,hn⟩,hx,_,b,_,a,rfl,(mem_sep.mp l).2⟩⟩

end IU1634.Internal
