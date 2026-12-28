import FreshColumn1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V σ X : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

include B J w in
theorem stable_code (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier)
    (g : Generic R G) (sm : σ ∈ M) (sn : HereditaryName R σ) (m : AtMost M omega X) :
    ∃ D, AtMost M omega D ∧ ∀ z ∈ V, z ∉ D → ∀ x ∈ X,
      x ∈ val R (Changed R z G) σ ↔ x ∈ val R G σ := by
  obtain ⟨xm,F,fm,k⟩ := m
  obtain ⟨T,t⟩ := entries_exist B R xm sm sn
  have tm := t.mem
  let L := relation omega R.carrier (fun n p => ∃ x ∈ M, pair x n ∈ F ∧ pair x p ∈ T)
  have lm : L ∈ M := B.rel B.nat R.carrier_mem (by internal_def)
  obtain ⟨τ,h⟩ := read_set R B.axioms B.nat lm
  obtain ⟨D,a,_,e⟩ := stable_real B J w d v r g h.1 h.2.1 (fun _ u => ((h.2.2 g _).mp u).1)
  have read {G : Set R.Conditions} (g : Generic R G) {x n} (b : x ∈ X) (c : pair x n ∈ F) :
      x ∈ val R G σ ↔ n ∈ val R G τ := by
    rw [t.hit g x b,h.2.2 g]
    have j := (pair_mem_prod.mp (k.1.1 c)).2
    refine ⟨fun ⟨p,l,q⟩ => ⟨j,p,l,rel_mem.mpr ⟨j,p.property,x,B.transitive xm b,c,q⟩⟩,?_⟩
    rintro ⟨_,p,l,q⟩
    obtain ⟨_,_,_,_,s,m⟩ := rel_mem.mp q
    exact ⟨p,l,k.2 _ _ _ s c ▸ m⟩
  refine ⟨_,a,?_⟩
  intro z u i x b
  obtain ⟨n,c,_⟩ := k.1.2 x b
  rw [read (changed_generic B J w v.1 (B.transitive v.1 u) g) b c,read g b c,e z u i]

def Free (R : InternalForcing M) (G : Set R.Conditions) (σ z : ZFSet.{u}) :=
  ∀ i ∈ omega, ∀ j ∈ omega, pair i j ∈ val R (Changed R z G) σ ↔ pair i j ∈ val R G σ

include B J w in
theorem free_code (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier)
    (g : Generic R G) (sm : σ ∈ M) (sn : HereditaryName R σ) :
    ∃ D, AtMost M omega D ∧ ∀ z ∈ V, z ∉ D → Free R G σ z := by
  have c := B.omega_square.self B
  obtain ⟨D,m,h⟩ := stable_code B J w d v r g sm sn (c.times B c B.omega_square)
  exact ⟨_,m,fun _ i n _ j _ k => h _ i n _ (pair_mem_prod.mpr ⟨j,k⟩)⟩

end IU1634.Internal
