import BasicNeighborhood1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N Y C E V Z A F T n : ZFSet.{u}} (B : Ground M l) (U : Space N) (inc : M ⊆ N)
    (ym : Y ∈ N)

include B in
theorem patch_catalog : AtMost M omega (cyls M) := by
  have o := B.omega_square
  have b : AtMost M omega digits := ⟨B.bits,o.digits_le B⟩
  exact (b.times B ((o.self B).times B b o) o).finite_sets B

include B U inc ym in
theorem patch_matrix : ∃ T ∈ N, ∀ c ∈ cyls M, ∀ z,
    pair c z ∈ T ↔ z ∈ BasicPatch Y (c : Set ZFSet.{u}) := by
  have cm := inc (patch_catalog B).1
  have wm := inc B.nat
  have dm := inc B.bits
  have m := (((two (U.down dm zero_digit) (U.down dm one_digit)).cons dm).cons wm).cons ym
  have v := (m.cons (U.prod ym ym)).cons cm
  let R := fun c z => ∃ x ∈ Y, ∃ y ∈ Y, z = pair x y ∧ Hit omega digits ∅ one c x y
  have t : relation (cyls M) (prod Y Y) R ∈ N := relation_mem U cm (U.prod ym ym) m
    (decodePair U (parameter v 2).up.up (parameter v 2).up.up Slot.new
      (hitTest U (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up
        (parameter v 5).up.up.up.up (parameter v 6).up.up.up.up
        Slot.new.up.up.up Slot.new.up Slot.new))
  refine ⟨_,t,?_⟩
  intro c h z
  rw [rel_mem]
  rw [and_iff_right h, BasicPatch, relation, mem_sep]
  rfl

def ReadsPatch (C F T A i z : ZFSet.{u}) :=
  ∃ c ∈ C, pair c i ∈ F ∧ pair c z ∈ T ∧ ∀ w ∈ A, pair c w ∉ T

def PatchFamily (Y Z C F T A : ZFSet.{u}) :=
  relation omega Z (fun i L => ∀ z ∈ prod Y Y, z ∈ L ↔ ReadsPatch C F T A i z)

include U ym in
theorem patch_family_mem (wm : omega ∈ N) (zm : Z ∈ N) (cm : C ∈ N) (fm : F ∈ N)
    (tm : T ∈ N) (am : A ∈ N) : PatchFamily Y Z C F T A ∈ N := by
  have w := (((two tm am).cons fm).cons cm).cons (U.prod ym ym)
  have v := (w.cons zm).cons wm
  exact relation_mem U wm zm w (by unfold ReadsPatch; space_def U v)

include B U inc in
theorem patch_fiber (zm : Z ∈ N) (h : CylinderAlgebra N Y Z) (f : Injects (cyls M) omega F)
    (k : ∀ c ∈ cyls M, ∀ z, pair c z ∈ T ↔ z ∈ BasicPatch Y (c : Set ZFSet.{u})) (_i : n ∈ omega) :
    ∃ L ∈ Z, ∀ z ∈ prod Y Y, z ∈ L ↔ ReadsPatch (cyls M) F T A n z := by
  by_cases e : ∃ c ∈ cyls M, pair c n ∈ F ∧ ∀ w ∈ A, pair c w ∉ T
  · obtain ⟨c,q,r,u⟩ := e
    have b := fin_mem.mp q
    refine ⟨_,h.patch U (inc B.nat) zm _ (finite_domain b.2.2) (fun _ t => b.1 t),?_⟩
    intro z _
    refine ⟨fun l => ⟨_,q,r,(k _ q _).mpr l,u⟩,?_⟩
    rintro ⟨d,_,s,j,_⟩
    obtain rfl := f.2 _ _ _ s r
    exact (k _ q _).mp j
  refine ⟨_,(h.whole U (inc B.nat) zm).2,fun z _ =>
    ⟨fun m => (notMem_empty _ m).elim,?_⟩⟩
  rintro ⟨c,q,r,_,u⟩
  exact (e ⟨c,q,r,u⟩).elim

end IU1634.Internal
