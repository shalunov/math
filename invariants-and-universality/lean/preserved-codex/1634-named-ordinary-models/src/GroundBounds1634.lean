import RightRead1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {X Y Z U V s K : ZFSet.{u}}

structure Square (M K : ZFSet.{u}) : Prop where
  mem : K ∈ M
  inf : Infinite M K
  nat : omega ⊆ K
  bound : Below M (prod K K) K

structure StepBound (M s K : ZFSet.{u}) : Prop where
  base : Square M s
  mem : K ∈ M
  next : Next M s K
  power : PowerSize M s K

include B

theorem Ground.idBound (hx : X ∈ M) : Below M X X :=
  B.below_sub hx hx (fun _ h => h)

theorem Ground.prod_bound (hx : X ∈ M) (hy : Y ∈ M) (hu : U ∈ M) (hv : V ∈ M)
    (a : Below M X U) (b : Below M Y V) : Below M (prod X Y) (prod U V) := by
  obtain ⟨F,hf,f⟩ := a
  obtain ⟨G,hg,g⟩ := b
  let m := fun z w => ∃ x ∈ M, ∃ y ∈ M, ∃ u ∈ M, ∃ v ∈ M,
    z = pair x y ∧ w = pair u v ∧ pair x u ∈ F ∧ pair y v ∈ G
  let L := relation (prod X Y) (prod U V) m
  have hm : L ∈ M := B.rel (B.space.prod hx hy) (B.space.prod hu hv) (by unfold m; internal_def)
  refine ⟨L,hm,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro z hz
    obtain ⟨x,p,y,q,rfl⟩ := mem_prod.mp hz
    obtain ⟨u,t,_⟩ := f.1.2 x p
    obtain ⟨v,w,_⟩ := g.1.2 y q
    have a := (pair_mem_prod.mp (f.1.1 t)).2
    have b := (pair_mem_prod.mp (g.1.1 w)).2
    refine ⟨pair u v,rel_mem.mpr ⟨hz,pair_mem_prod.mpr ⟨a,b⟩,_,B.transitive hx p,
      _,B.transitive hy q,_,B.transitive hu a,_,B.transitive hv b,rfl,rfl,t,w⟩,?_⟩
    intro i l
    obtain ⟨_,_,_,_,_,_,_,_,_,_,e,rfl,t',w'⟩ := rel_mem.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact pair_inj.mpr ⟨func_single f.1 t' t,func_single g.1 w' w⟩
  intro z w i p q
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,t,l⟩ := rel_mem.mp p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,e,t',l'⟩ := rel_mem.mp q
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact pair_inj.mpr ⟨f.2 _ _ _ t t',g.2 _ _ _ l l'⟩

theorem Square.mul (h : Square M K) (hx : X ∈ M) (hy : Y ∈ M)
    (a : Below M X K) (b : Below M Y K) : Below M (prod X Y) K :=
  B.compose (B.space.prod hx hy) h.mem (B.prod_bound hx hy h.mem h.mem a b) h.bound

omit B in
theorem Square.rank (h : Square M K) (hx : X ∈ M) (k : Below M X K) : Ranked M X :=
  ⟨hx,K,h.mem,h.inf,k⟩

theorem Square.omega_le (h : Square M K) : Below M omega K :=
  B.below_sub B.nat h.mem h.nat

theorem Square.digits_le (h : Square M K) : Below M digits K := by
  apply B.below_sub B.bits h.mem
  intro x hx
  apply h.nat
  rcases mem_pair.mp hx with rfl|rfl
  · exact omega_zero
  exact number_mem 1

theorem Ground.omega_square : Square M omega :=
  ⟨B.nat,B.natInfinite,fun _ h => h,B.grid_small⟩

theorem StepBound.pack (h : StepBound M s K) (hx : X ∈ M) (hz : Z ∈ M) (b : Below M Z s)
    {d : ZFSet.{u} → ZFSet.{u} → Prop} (v : Pow M Z V)
    (m : relation V X d ∈ M)
    (full : ∀ x ∈ X, ∃ y ∈ V, d y x)
    (sep : ∀ y ∈ V, ∀ x ∈ X, ∀ t ∈ X, d y x → d y t → x = t) : Below M X K := by
  obtain ⟨D,hm,z,F,hF,f,_⟩ := h.power
  have p : Pow M s D := ⟨hm,fun t => ⟨fun a =>
    ⟨B.transitive hm a,(z t (B.transitive hm a)).mp a⟩,fun a => (z t a.1).mpr a.2⟩⟩
  have k := B.compose v.1 h.mem (B.image_power hz h.base.mem b v p) ⟨F,hF,f⟩
  refine B.compose hx h.mem (B.reverse hx v.1 m ?_ ?_ h.next.2.1.1 h.mem k) k
  · intro x a
    obtain ⟨y,j,l⟩ := full _ a
    exact ⟨_,j,rel_mem.mpr ⟨j,a,l⟩⟩
  intro y x t i j
  obtain ⟨c,a,e⟩ := rel_mem.mp i
  obtain ⟨_,r,g⟩ := rel_mem.mp j
  exact sep y c x a t r e g

end IU1634.Internal
