import StableReal1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V I T σ i : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

include B in
theorem slice_name (h : Entries R (prod I omega) σ T) (u : i ∈ I) :
    ∃ τ ∈ M, HereditaryName R τ ∧ ∀ {G : Set R.Conditions}, Generic R G →
      val R G τ ⊆ omega ∧ ∀ n ∈ omega, n ∈ val R G τ ↔ pair i n ∈ val R G σ := by
  have hm := h.mem
  have im := B.transitive (B.transitive (B.transitive h.bound
    (pair_mem_prod.mpr ⟨u,omega_zero⟩)) (mem_pair.mpr (.inr rfl))) (mem_pair.mpr (.inl rfl))
  let L := relation omega R.carrier (fun n r => ∃ z ∈ M, z = pair i n ∧ pair z r ∈ T)
  have lm : L ∈ M := B.rel B.nat R.carrier_mem (by internal_def)
  obtain ⟨τ,t⟩ := read_set R B.axioms B.nat lm
  refine ⟨τ,t.1,t.2.1,?_⟩
  intro G g
  refine ⟨fun _ a => ((t.2.2 g _).mp a).1,?_⟩
  intro n a
  rw [t.2.2 g,h.hit g _ (pair_mem_prod.mpr ⟨u,a⟩)]
  constructor
  · rintro ⟨_,r,w,d⟩
    obtain ⟨_,_,_,_,rfl,m⟩ := rel_mem.mp d
    exact ⟨r,w,m⟩
  rintro ⟨r,w,d⟩
  exact ⟨a,r,w,rel_mem.mpr ⟨a,r.property,_,B.space.pairing im (B.transitive B.nat a),rfl,d⟩⟩

def DiffersAt (R : InternalForcing M) (G : Set R.Conditions) (σ i z : ZFSet.{u}) :=
  ¬ ∀ n ∈ omega, (pair i n ∈ val R (Changed R z G) σ ↔ pair i n ∈ val R G σ)

include B J w in
theorem slice_small (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier)
    (g : Generic R G) (sm : σ ∈ M) (sn : HereditaryName R σ) (im : I ∈ M) (u : i ∈ I) :
    ∃ A, AtMost M omega A ∧ A ⊆ V ∧ ∀ z ∈ V, DiffersAt R G σ i z → z ∈ A := by
  obtain ⟨T,h⟩ := entries_exist B R (B.space.prod im B.nat) sm sn
  obtain ⟨τ,m,k,t⟩ := slice_name B h u
  obtain ⟨A,a,s,e⟩ := stable_real B J w d v r g m k (t g).1
  refine ⟨A,a,s,?_⟩
  intro z b x
  by_contra n
  have f := changed_generic B J w v.1 (B.transitive v.1 b) g
  apply x
  intro j l
  rw [← (t f).2 _ l,← (t g).2 _ l,e z b n]


include B J w in
theorem changed_slices (v : V ∈ M) (g : Generic R G) (h : Entries R (prod I omega) σ T)
    (im : I ∈ M) :
    ∃ D ∈ extension R G, ∀ i ∈ I, ∀ z ∈ V, ∀ n ∈ omega,
      pair (pair i z) n ∈ D ↔ pair i n ∈ val R (Changed R z G) σ := by
  have c := R.carrier_mem
  have b := B.bits
  let A := relation V (prod R.carrier R.carrier)
    (fun z t => ∃ r ∈ M, ∃ s ∈ M, t = pair r s ∧ Change M z r s)
  have am : A ∈ M := B.rel v (B.space.prod c c) (by unfold Change Toggled BitChange; internal_def)
  let X := prod (prod I V) omega
  have xm := B.space.prod (B.space.prod im v) B.nat
  have tm := h.mem
  let L := relation X R.carrier (fun x r => ∃ a ∈ M, ∃ i ∈ M, ∃ z ∈ M, ∃ n ∈ M,
    x = pair a n ∧ a = pair i z ∧ ∃ s ∈ M, s ∈ R.carrier ∧
      (∃ t ∈ M, t = pair r s ∧ pair z t ∈ A) ∧ ∃ y ∈ M, y = pair i n ∧ pair y s ∈ T)
  have lm : L ∈ M := B.rel xm c (by internal_def)
  obtain ⟨τ,t⟩ := read_set R B.axioms xm lm
  refine ⟨_,reads_mem R t,?_⟩
  intro i u z a n d
  have zm := B.transitive v a
  have iz := B.space.pairing (B.transitive im u) zm
  have x := pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨u,a⟩,d⟩
  rw [t.2.2 g,h.hit (changed_generic B J w v zm g) _ (pair_mem_prod.mpr ⟨u,d⟩)]
  constructor
  · rintro ⟨_,r,e,f⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,q,rfl,s,_,sC,⟨_,_,rfl,k⟩,_,_,rfl,j⟩ := rel_mem.mp f
    obtain ⟨q',rfl⟩ := pair_inj.mp q
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q'
    obtain ⟨_,_,_,_,_,_,y,l⟩ := rel_mem.mp k
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    exact ⟨⟨s,sC⟩,⟨r,e,l⟩,j⟩
  rintro ⟨s,⟨r,e,f⟩,j⟩
  have rm := B.transitive c r.property
  have sm := B.transitive c s.property
  have k : pair z (pair r.val s.val) ∈ A := rel_mem.mpr
    ⟨a,pair_mem_prod.mpr ⟨r.property,s.property⟩,_,rm,_,sm,rfl,f⟩
  have m := B.transitive im u
  have l := B.transitive B.nat d
  exact ⟨x,r,e,rel_mem.mpr ⟨x,r.property,_,iz,i,m,z,zm,n,l,rfl,rfl,_,sm,s.property,
    ⟨_,B.space.pairing rm sm,rfl,k⟩,_,B.space.pairing m l,rfl,j⟩⟩


include B J w in
theorem sensitivity (v : V ∈ M) (g : Generic R G) (sm : σ ∈ M) (sn : HereditaryName R σ)
    (im : I ∈ M) :
    ∃ D ∈ extension R G, ∀ i ∈ I, ∀ z ∈ V, pair i z ∈ D ↔ DiffersAt R G σ i z := by
  obtain ⟨T,h⟩ := entries_exist B R (B.space.prod im B.nat) sm sn
  obtain ⟨X,m,e⟩ := changed_slices B J w v g h im
  have inc := stock_in_extension R g B.axioms.basic
  have u := generic_space B.axioms g
  have y := (mem_extension R G _).mpr ⟨σ,sm,sn,rfl⟩
  let D := relation I V (fun i z => ¬ ∀ n ∈ omega, pair (pair i z) n ∈ X ↔ pair i n ∈ val R G σ)
  have a := (two m y).cons (inc B.nat)
  have t := (a.cons (inc v)).cons (inc im)
  have dm : D ∈ extension R G := relation_mem u (inc im) (inc v) a
    (Test.every u (parameter t 2).up.up
      ((markTest u Slot.new.up.up Slot.new.up Slot.new (parameter t 3).up.up.up).iff
       (Test.edge u Slot.new.up.up Slot.new (parameter t 4).up.up.up))).not
  refine ⟨D,dm,?_⟩
  intro i j z s
  unfold D DiffersAt
  rw [rel_mem,and_iff_right j,and_iff_right s]
  exact not_congr (forall_congr' fun n => forall_congr' fun d => iff_congr (e i j z s n d) Iff.rfl)

end IU1634.Internal
