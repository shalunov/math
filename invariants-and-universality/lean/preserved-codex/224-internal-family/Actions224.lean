import Samples224
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}


structure Action (M : Model.{u}) (I G : M.obj) : Prop where
  maps : ∀ g, M.mem g G → Maps M I I g
  id : ∃ g, M.mem g G ∧ ∀ i, M.mem i I → read M g i = i
  inv : ∀ g, M.mem g G → ∃ h, M.mem h G ∧ ∀ i, M.mem i I →
    read M g (read M h i) = i ∧ read M h (read M g i) = i
  mul : ∀ g h, M.mem g G → M.mem h G → ∃ k, M.mem k G ∧ ∀ i, M.mem i I →
    read M k i = read M h (read M g i)

def same (M : Model.{u}) (I G x y : M.obj) :=
  ∃ g, M.mem g G ∧ ∀ i, M.mem i I → read M y (read M g i) = read M x i

def orbit (M : Model.{u}) (I G x : M.obj) :=
  onSet M (space M I (degrees M)) (same M I G x)

def orbits (M : Model.{u}) (I G : M.obj) :=
  onSet M (M.power (space M I (degrees M))) fun o =>
    ∃ x, M.mem x (space M I (degrees M)) ∧ o = orbit M I G x

variable [Logic M] {I G x y : M.obj} {Γ : Type u} {A : Ctx M Γ}

theorem orbitV (I G : M.obj) {f : Γ → M.obj} (h : V A f) :
    V A (fun a => orbit M I G (f a)) := by
  unfold orbit; apply setV; unfold same; code224

theorem orbit_mem (I G x y : M.obj) :
    M.mem y (orbit M I G x) ↔ Maps M I (degrees M) y ∧ same M I G x y := by
  rw [orbit,on_iff _ (p:=same M I G x) (by unfold same; code224),maps_iff]

theorem orbits_mem (I G o : M.obj) :
    M.mem o (orbits M I G) ↔ ∃ x, Maps M I (degrees M) x ∧ o = orbit M I G x := by
  unfold orbits
  rw [on_iff _ (p:=fun o => ∃ x, M.mem x (space M I (degrees M)) ∧ o = orbit M I G x)
    (by apply Logic.ex; apply Logic.both; code224; apply Logic.eq; code224; apply orbitV; code224)]
  simp only [maps_iff]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨x,_,rfl⟩ := h
  exact (M.power_spec _ _).mpr fun y hy => (maps_iff _ _ _).mpr ((orbit_mem _ _ _ _).mp hy).1

theorem orbit_eq (a : Action M I G) (hy : Maps M I (degrees M) y) :
    orbit M I G x = orbit M I G y ↔ same M I G x y := by
  constructor
  · intro e
    have p : M.mem y (orbit M I G y) := by
      obtain ⟨g,hg,r⟩ := a.id
      exact (orbit_mem _ _ _ _).mpr ⟨hy,g,hg,fun i hi => congrArg _ (r i hi)⟩
    rw [← e] at p
    exact ((orbit_mem _ _ _ _).mp p).2
  rintro ⟨g,hg,e⟩
  apply M.ext
  intro z
  rw [orbit_mem,orbit_mem]
  constructor
  · rintro ⟨m,h,hh,f⟩
    obtain ⟨l,hl,r⟩ := a.inv g hg
    obtain ⟨k,hk,t⟩ := a.mul l h hl hh
    refine ⟨m,k,hk,fun i hi => ?_⟩
    have u := (a.maps l hl).1 i hi
    rw [t i hi, f _ u, ← e _ u, (r i hi).1]
  · rintro ⟨m,h,hh,f⟩
    obtain ⟨k,hk,t⟩ := a.mul g h hg hh
    exact ⟨m,k,hk,fun i hi => by rw [t i hi,f _ ((a.maps g hg).1 i hi),e i hi]⟩

theorem rep_iff (a : Action M I G) {o : M.obj} (ho : M.mem o (orbits M I G)) (y : M.obj) :
    M.mem y o ↔ Maps M I (degrees M) y ∧ orbit M I G y = o := by
  obtain ⟨x,_,rfl⟩ := (orbits_mem _ _ _).mp ho
  rw [orbit_mem]
  exact ⟨fun ⟨h,k⟩ => ⟨h,((orbit_eq a h).mpr k).symm⟩,
    fun ⟨h,k⟩ => ⟨h,(orbit_eq a h).mp k.symm⟩⟩

variable [Computation M]
theorem draw_maps (a r : M.obj)
    (ha : Maps M I (M.power M.omega) a) (hr : Maps M I (M.power M.omega) r) :
    Maps M I (degrees M) (draw M I a r) := by
  have v : V (base M) (row M a r) := by unfold row; apply mergeV <;> code224
  refine ⟨fun i hi => (deg_mem _).mpr ⟨_,sample_row a r hi ha hr⟩,fun t => ?_⟩
  rw [draw,graph_iff _ v]
  exact ⟨fun ⟨i,h,e⟩ => ⟨i,h,by rw [lookup v h,e]⟩,
    fun ⟨i,h,e⟩ => ⟨i,h,by rwa [lookup v h] at e⟩⟩

end IU224
