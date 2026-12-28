import StableCode1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V σ F a b z : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

include B in
theorem signal_index (s : StepBound M a b) : Below M (prod b a) (prod b omega) := by
  have u := s.square B
  have k := u.mul B s.mem s.base.mem (B.idBound s.mem)
    (B.below_sub s.base.mem s.mem (fun _ h => u.inf.1.1.1 _ s.next.1 _ h))
  have zm := B.transitive B.nat omega_zero
  let F := relation b (prod b omega) (fun i x => x = pair i ∅)
  have m := B.space.prod s.mem B.nat
  have fm : F ∈ M := B.rel s.mem m (by internal_def)
  refine B.compose (B.space.prod s.mem s.base.mem) m k ⟨F,fm,⟨fun _ h => (mem_sep.mp h).1,?_⟩,?_⟩
  · intro i t
    exact ⟨_,rel_mem.mpr ⟨t,pair_mem_prod.mpr ⟨t,omega_zero⟩,rfl⟩,fun _ h => (rel_mem.mp h).2.2⟩
  intro i j x v w
  exact (pair_inj.mp (((rel_mem.mp v).2.2).symm.trans (rel_mem.mp w).2.2)).1

include B J w in
theorem signal_flip (v : V ∈ M) (g : Generic R G)
    (h : ProjectRead Q R V J.right σ) (u : z ∈ V) :
    pair z one ∈ val R (Changed R z G) σ ↔ pair z one ∉ val R G σ := by
  have zm := B.transitive v u
  have t := h.2.2 g
  have l := h.2.2 (changed_generic B J w v zm g)
  obtain ⟨d,y,_⟩ := t.2.1.2 _ u
  obtain ⟨q,⟨p,hp⟩,a⟩ := (t.2.2 _).mp y
  obtain ⟨q',e⟩ := toggle_exists B w zm q
  obtain ⟨i,b,m⟩ := change_exists z z (pair_mem_prod.mp (t.2.1.1 y)).2
  have r := (e z zm _ (B.transitive B.bits b)).mpr
    ⟨b,d,B.transitive B.bits (pair_mem_prod.mp (t.2.1.1 y)).2,a,m⟩
  have f := (l.2.2 _).mpr ⟨q',⟨p,_,hp,change_pack J p q q' e⟩,r⟩
  refine ⟨fun j k => (m.resolve_right (fun w => w.1 rfl)).2
    ((func_single l.2.1 f j).trans (func_single t.2.1 k y)),?_⟩
  intro n
  rcases mem_pair.mp b with rfl|rfl
  · rcases mem_pair.mp (pair_mem_prod.mp (t.2.1.1 y)).2 with rfl|rfl
    · exact ((m.resolve_right (fun w => w.1 rfl)).2 rfl).elim
    exact (n y).elim
  exact f

def Signal (b a V F σ : ZFSet.{u}) :=
  relation b a (fun i j => ∃ z ∈ V, pair (pair i j) z ∈ F ∧ pair z one ∈ σ)

theorem signal_eq (f : Injects (prod b a) V F) {i j}
    (e : pair (pair i j) z ∈ F) :
    pair i j ∈ Signal b a V F σ ↔ pair z one ∈ σ := by
  obtain ⟨k,y⟩ := pair_mem_prod.mp (f.1.1 e)
  obtain ⟨m,n⟩ := pair_mem_prod.mp k
  refine ⟨?_,fun x => rel_mem.mpr ⟨m,n,_,y,e,x⟩⟩
  intro t
  obtain ⟨_,_,_,_,u,r⟩ := rel_mem.mp t
  exact func_single f.1 u e ▸ r

theorem signal_in (U : Space M) (bm : b ∈ M) (am : a ∈ M) (vm : V ∈ M)
    (fm : F ∈ M) (sm : σ ∈ M) (om : one.{u} ∈ M) :
    Signal b a V F σ ∈ M := by
  have r := ((two sm om).cons fm).cons vm
  have t := (r.cons am).cons bm
  exact relation_mem U bm am r (Test.someIn U (parameter t 2).up.up
    ((markTest U Slot.new.up.up Slot.new.up Slot.new (parameter t 3).up.up.up).and
      (Test.edge U Slot.new (parameter t 5).up.up.up (parameter t 4).up.up.up)))

end IU1634.Internal
