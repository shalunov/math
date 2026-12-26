import IUPostPopa

/-! §10.7.5. The actual subgroup space and conjugation action. -/
namespace IU1075
open MeasureTheory MulAction Set

variable {G Q X : Type} [Group G] [Group Q]

def coords (H : Subgroup Q) : Q → Prop := fun q => q ∈ H

scoped instance sigmaMeasurable : MeasurableSpace (Subgroup Q) :=
  MeasurableSpace.comap coords inferInstance

theorem range_coords [Countable Q] : MeasurableSet (range (coords (Q := Q))) := by
  have eq : range (coords (Q := Q)) =
      {p : Q → Prop | p 1 ∧ ∀ x y, (p x ∧ p y) → p (x * y⁻¹)} := by
    ext p
    constructor
    · rintro ⟨H, rfl⟩
      exact ⟨H.one_mem, fun _ _ h => H.mul_mem h.1 (H.inv_mem h.2)⟩
    · rintro ⟨h1, h⟩
      exact ⟨Subgroup.ofDiv {x | p x} ⟨1,h1⟩ (fun x hx y hy => h x y ⟨hx,hy⟩), rfl⟩
  rw [eq, measurableSet_setOfPred]
  exact (measurable_pi_apply 1).and (Measurable.forall fun x => Measurable.forall fun y =>
    ((measurable_pi_apply x).and (measurable_pi_apply y)).imp (measurable_pi_apply (x * y⁻¹)))

scoped instance sigmaStandard [Countable Q] : StandardBorelSpace (Subgroup Q) := by
  let e := Equiv.ofInjective (coords (Q := Q)) (by
    intro H K h
    exact Subgroup.ext fun q => Iff.of_eq (congrFun h q))
  obtain ⟨τ, hτ, hpol⟩ := (range_coords (Q := Q)).standardBorel.polish
  let t : TopologicalSpace (Subgroup Q) := τ.induced e
  refine ⟨t, ?_, e.polishSpace_induced⟩
  constructor
  rw [borel_comap, ← hτ.measurable_eq]
  exact (MeasurableSpace.comap_comp (m := inferInstance) (f := Subtype.val) (g := ⇑e)).symm

theorem coord_test {Y : Type} [MeasurableSpace Y] {f : Y → Subgroup Q} :
    Measurable f ↔ ∀ q, Measurable fun y => q ∈ f y :=
  measurable_comap_iff.trans measurable_pi_iff

scoped instance conjugation : MulAction Q (Subgroup Q) where
  smul q H := H.map (MulAut.conj q).toMonoidHom
  one_smul H := by
    change H.map (MulAut.conj 1).toMonoidHom = H
    rw [map_one]
    exact H.map_id
  mul_smul p q H := by
    change H.map (MulAut.conj (p * q)).toMonoidHom =
      (H.map (MulAut.conj q).toMonoidHom).map (MulAut.conj p).toMonoidHom
    rw [Subgroup.map_map, map_mul]
    rfl

scoped instance measurableConjugation : MeasurableConstSMul Q (Subgroup Q) := by
  constructor
  intro q
  apply coord_test.mpr
  intro p
  have eq : (fun H : Subgroup Q => p ∈ q • H) = (fun H => (MulAut.conj q).symm p ∈ H) :=
    funext fun _ => propext Subgroup.mem_map_equiv
  rw [eq]
  exact coord_test.mp measurable_id _

def projected [MulAction G X] (π : G →* Q) (x : X) : Subgroup Q :=
  (stabilizer G x).map π

theorem projected_borel [Countable G] [MeasurableSpace X] [StandardBorelSpace X]
    [MulAction G X] [MeasurableConstSMul G X] (π : G →* Q) :
    Measurable (projected (X := X) π) := by
  apply coord_test.mpr
  intro q
  change Measurable (fun x : X => ∃ g : G, g • x = x ∧ π g = q)
  exact Measurable.exists fun g =>
    ((measurable_id.const_smul g).eq measurable_id).and measurable_const

theorem projected_smul [MulAction G X] (π : G →* Q) (g : G) (x : X) :
    projected π (g • x) = π g • projected π x := by
  change (stabilizer G (g • x)).map π =
    ((stabilizer G x).map π).map (MulAut.conj (π g)).toMonoidHom
  rw [stabilizer_smul_eq_stabilizer_map_conj, Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext a
  change π (g * a * g⁻¹) = π g * π a * (π g)⁻¹
  rw [map_mul, map_mul, map_inv]

theorem orbit_borel (G X : Type) [Group G] [Countable G] [MeasurableSpace X]
    [StandardBorelSpace X] [MulAction G X] [MeasurableConstSMul G X] :
    MeasurableSet {p : X × X | p.1 ∈ orbit G p.2} := by
  change MeasurableSet {p : X × X | ∃ g : G, g • p.2 = p.1}
  exact (Measurable.exists fun g => (measurable_snd.const_smul g).eq measurable_fst).setOf

theorem orbit_count (G : Type) [Group G] [Countable G] [MulAction G X] (x : X) :
    {y : X | x ∈ orbit G y}.Countable := by
  apply (countable_range fun g : G => g • x).mono
  intro y hy
  exact (orbitRel G X).iseqv.symm (show (orbitRel G X) x y from hy)

end IU1075
