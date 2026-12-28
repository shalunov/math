import RelayDerivedProjectionNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {X Y j C : V.obj}

def SeedTable (V : ZFCModel.{0}) (X Y j C I F : V.obj) : Prop :=
  (∀ p, V.mem p I ↔ ∃ D z, V.mem D C ∧ V.mem z Y ∧
      V.mem z (V.app j D) ∧ p = V.ordered D z) ∧
  V.Map F I (V.power (V.power X)) ∧
  ∀ D z, V.mem D C → V.mem z Y → V.mem z (V.app j D) →
    SeedSection V j D z (V.app F (V.ordered D z))

theorem SeedSection.unique {D z F F' : V.obj}
    (a : SeedSection V j D z F) (b : SeedSection V j D z F') : F = F' :=
  V.laws.ext _ _ (fun A => (a A).trans (b A).symm)

/-- A single represented family of all bounded derived sections of one
actual elementary map. Neither the sections nor their assembly are assumed. -/
theorem same_embedding_seed_family (e : Elementary V X Y j) (tx : V.isTrans X)
    (powers : ∀ D, V.mem D C → V.mem (V.power D) X) :
    ∃ I F, SeedTable V X Y j C I F := by
  have dX (D) (d : V.mem D C) : V.mem D X :=
    tx _ (powers _ d) _ ((V.laws.power_spec _ _).mpr (fun _ e => e))
  obtain ⟨Q,t⟩ := V.cartesian C Y
  obtain ⟨I,i⟩ := V.cut Q (push C (push Y (V.env j)))
    (fun s => ∃ D z B, V.mem D (s 1) ∧ V.mem z (s 2) ∧
      V.atPair (s 3) D B ∧ V.mem z B ∧ s 0 = V.ordered D z) (by sets16410)
  have ii (p) : V.mem p I ↔ ∃ D z, V.mem D C ∧ V.mem z Y ∧
      V.mem z (V.app j D) ∧ p = V.ordered D z := by
    constructor
    · intro pi
      obtain ⟨_,D,z,B,dc,zy,b,zb,w⟩ := (i _).mp pi
      exact ⟨D,z,dc,zy,(map_at e.1 b).symm ▸ zb,w⟩
    · rintro ⟨D,z,dc,zy,b,rfl⟩
      exact (i _).mpr ⟨(t _).mpr ⟨D,z,dc,zy,rfl⟩,D,z,_,dc,zy,(e.1.2 _ (dX _ dc)).2,b,rfl⟩
  obtain ⟨R,r⟩ := V.relate I (V.power (V.power X)) (V.env j)
    (fun s => ∃ D z, s 0 = V.ordered D z ∧ ∀ A,
      V.mem A (s 1) ↔ V.sub A D ∧ ∃ B, V.atPair (s 2) A B ∧ V.mem z B)
    (by sets16410)
  change V.Rel I (V.power (V.power X)) R (fun p F => ∃ D z, p = V.ordered D z ∧
    ∀ A, V.mem A F ↔ V.sub A D ∧ ∃ B, V.atPair j A B ∧ V.mem z B) at r
  have exact_test {D z F : V.obj} (dc : V.mem D C) :
      (∀ A, V.mem A F ↔ V.sub A D ∧ ∃ B, V.atPair j A B ∧ V.mem z B) ↔
      SeedSection V j D z F := by
    unfold SeedSection
    apply forall_congr'
    intro A
    apply iff_congr Iff.rfl
    refine and_congr_right fun ad => ⟨?_,?_⟩
    · rintro ⟨B,b,zB⟩
      exact (map_at e.1 b).symm ▸ zB
    · intro b
      have aX := tx _ (powers _ dc) _ ((V.laws.power_spec _ _).mpr ad)
      exact ⟨_,(e.1.2 _ aX).2,b⟩
  obtain ⟨f,b⟩ := r.map (by
    intro p hp
    obtain ⟨D,z,dc,zy,zb,rfl⟩ := (ii _).mp hp
    obtain ⟨s,hs⟩ := derived_seed_section (z := z) e tx (powers _ dc)
    have bound : V.mem s (V.power (V.power X)) := (V.laws.power_spec _ _).mpr fun A a =>
      (V.laws.power_spec _ _).mpr (fun u ua => tx _ (dX _ dc) _ (((hs _).mp a).1 _ ua))
    refine ⟨s,bound,⟨D,z,rfl,(exact_test dc).mpr hs⟩,?_⟩
    rintro t _ ⟨L,w,eq,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ((exact_test dc).mp h).unique hs)
  refine ⟨I,R,ii,f,?_⟩
  intro D z dc zy sz
  obtain ⟨E,w,eq,t⟩ := b _ ((ii _).mpr ⟨D,z,dc,zy,sz,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
  exact (exact_test dc).mp t

theorem SeedTable.coherent_projection {I F D E p z : V.obj}
    (tab : SeedTable V X Y j C I F) (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y)
    (powers : ∀ D, V.mem D C → V.mem (V.power D) X)
    (dC : V.mem D C) (eC : V.mem E C) (pX : V.mem p X)
    (m : V.Map p D E) (s : V.mem z (V.app j D)) :
    ∃ w, V.mem w (V.app j E) ∧ V.atPair (V.app j p) z w ∧
    ∀ B, V.sub B E → ∃ A,
      (∀ x, V.mem x A ↔ V.mem x D ∧ V.mem (V.app p x) B) ∧
      (V.mem A (V.app F (V.ordered D z)) ↔ V.mem B (V.app F (V.ordered E w))) := by
  have dX := tx _ (powers _ dC) _ ((V.laws.power_spec _ _).mpr (fun _ z => z))
  have eX := tx _ (powers _ eC) _ ((V.laws.power_spec _ _).mpr (fun _ z => z))
  have zY := ty _ (e.1.2 _ dX).1 _ s
  obtain ⟨w,F₁,F₂,wE,zw,f₁,f₂,q⟩ :=
    derived_seed_projection e tx ty (powers _ dC) (powers _ eC) pX m s
  have wY := ty _ (e.1.2 _ eX).1 _ wE
  rw [f₁.unique (tab.2.2 _ _ dC zY s),f₂.unique (tab.2.2 _ _ eC wY wE)] at q
  exact ⟨w,wE,zw,q⟩

end IU13B2.Dyadic.InternalTree.Loom
