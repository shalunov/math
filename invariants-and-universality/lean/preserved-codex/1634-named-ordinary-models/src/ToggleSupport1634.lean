import ToggleProduct1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V z D S : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

include B J w in
theorem changed_iff (p : P.Conditions) (q : Q.Conditions) (s : Skips q.val z) :
    J.pack p q ∈ Changed R z G ↔ J.pack p q ∈ G := by
  have m := toggle_fixed w q s
  refine ⟨?_,fun h => ⟨_,h,change_pack J p q q m⟩⟩
  rintro ⟨r,u,k⟩
  obtain ⟨p',q',rfl⟩ := J.unpack r
  obtain ⟨rfl,e⟩ := change_unpack J (change_back B J w k)
  obtain rfl := toggle_unique w q q' q e m
  exact u

include B J w in
theorem changed_right (q : Q.Conditions) (s : Skips q.val z) :
    q ∈ J.right (Changed R z G) ↔ q ∈ J.right G :=
  exists_congr fun p => changed_iff B J w p q s

include B w in
theorem skip_finite (q : Q.Conditions) :
    ∃ D, AtMost M omega D ∧ D ⊆ V ∧ ∀ z, z ∉ D → Skips q.val z := by
  obtain ⟨_,D,m,s,⟨i,j,k⟩,f⟩ := (w.cond _).mp q.property
  have a := B.below_sub (B.transitive B.nat j) B.nat (fun _ y => B.natInfinite.1.1.1 _ j _ y)
  exact ⟨_,⟨m,B.compose m B.nat k a⟩,s,fun _ n _ h => n (pair_mem_prod.mp (f.1 h)).1⟩

include B w in
theorem skip_countable (vm : Ranked M V) (m : AtMost M omega D) (s : D ⊆ Q.carrier) :
    ∃ A, AtMost M omega A ∧ A ⊆ V ∧ ∀ q ∈ D, ∀ z, z ∉ A → Skips q z := by
  let L := relation D V (fun q x => ∃ d ∈ M, pair x d ∈ q)
  have lm : L ∈ M := B.rel m.1 vm.1 (by internal_def)
  let A := ZFSet.sep (fun x => ∃ q ∈ M, pair q x ∈ L) V
  have am : A ∈ M := B.sep vm.1 (by internal_def)
  have k := B.omega_square
  have r := Ranked.mul B vm (k.rank B.nat (B.idBound B.nat))
  refine ⟨A,⟨am,k.union B vm.1 m.1 lm r m.2 ?_ am (fun _ t => (mem_sep.mp t).1) ?_⟩,
    fun _ t => (mem_sep.mp t).1,?_⟩
  · intro q a
    obtain ⟨E,e,n,h⟩ := skip_finite B w ⟨_,s a⟩
    refine ⟨_,e.1,n,e.2,?_⟩
    intro z _ t
    obtain ⟨_,_,d,_,u⟩ := rel_mem.mp t
    exact Classical.byContradiction fun no => h z no d u
  · intro z j
    obtain ⟨_,q,_,m⟩ := mem_sep.mp j
    exact ⟨q,(rel_mem.mp m).1,m⟩
  intro q t z n d y
  obtain ⟨_,g,f⟩ := w.typed ⟨_,s t⟩
  obtain ⟨i,u⟩ := pair_mem_prod.mp (f.1 y)
  exact n (mem_sep.mpr ⟨g i,q,B.transitive m.1 t,rel_mem.mpr ⟨t,g i,d,B.transitive B.bits u,y⟩⟩)

include B J w in
theorem keep_condition (p : R.Conditions) (t : p ∈ G) :
    ∃ D, AtMost M omega D ∧ D ⊆ V ∧ ∀ z, z ∉ D → p ∈ Changed R z G := by
  obtain ⟨p,q,rfl⟩ := J.unpack p
  obtain ⟨D,m,s,k⟩ := skip_finite B w q
  exact ⟨D,m,s,fun z n => (changed_iff B J w p q (k z n)).mpr t⟩

end IU1634.Internal
