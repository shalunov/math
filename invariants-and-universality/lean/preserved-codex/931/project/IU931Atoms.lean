import IU931Choice
import IU931Orbit

/-! Nonmeager fibers of Borel maps along orbits give a Borel complete
section meeting each orbit in a countable set. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Filter MeasureTheory BorelCategory

universe u w

/-- Disjoint nonmeager fibers give disjoint nonempty open sets modulo
meager sets, and hence only countably many values. -/
private theorem countable_atoms {G : Type w} [TopologicalSpace G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] {X : Type u} [MeasurableSpace X]
    [MeasurableSingletonClass X] {f : G → X} (mf : Measurable f) :
    {y | ¬ IsMeagre {g | f g = y}}.Countable := by
  have fibers (y : X) : MeasurableSet {g | f g = y} :=
    (measurableSet_singleton y).preimage mf
  choose U op eq using fun y => (fibers y).residualEq_isOpen
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := U) ?_ (fun y _ => op y) ?_
  · intro y _ z _ ne
    refine disjoint_left.mpr fun g hy hz => ?_
    obtain ⟨a, ⟨hay,haz⟩, ey, ez⟩ := (dense_of_mem_residual
      (inter_mem (eventuallyEqSet_iff.mp (eq y)) (eventuallyEqSet_iff.mp (eq z)))).inter_open_nonempty
        (U y ∩ U z) ((op y).inter (op z)) ⟨g,hy,hz⟩
    exact ne ((show f a = y from ey.mpr hay).symm.trans (ez.mpr haz))
  · intro y hy
    by_contra h
    exact hy ((eventuallyEqSet_iff.mp (eq y)).mono fun g hg he => h ⟨g,hg.mp he⟩)

private theorem transport_atom {G : Type w} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {X : Type u} [MulAction G X] {x z : X} (h : orbitRel G x z)
    (p : X → X) (y : X) (atom : ¬ IsMeagre {g : G | p (g • x) = y}) :
    ¬ IsMeagre {g : G | p (g • z) = y} := by
  rcases h with ⟨a, rfl⟩
  intro hm
  apply atom
  apply (hm.preimage_of_isOpenMap (continuous_mul_const a⁻¹) (isOpenMap_mul_right a⁻¹)).mono
  intro g hg
  change p ((g * a⁻¹) • a • x) = y
  rw [mul_smul, inv_smul_smul]
  exact hg

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type u} [MeasurableSpace X] [StandardBorelSpace X] [MulAction G X]

theorem atoms_ec (act : Measurable (fun p : G × X => p.1 • p.2))
    (bor : MeasurableSet (HKLColoring.graphOf (orbitRel G (X := X))))
    (p : ℕ → X → X) (mp : ∀ n, Measurable (p n))
    (ep : ∀ n x, orbitRel G x (p n x))
    (hits : ∀ x, ∃ n y, ¬ IsMeagre {g : G | p n (g • x) = y}) :
    EC.{u,u} (orbitRel G (X := X)) := by
  classical
  let := upgradeStandardBorel X
  let E := orbitRel G (X := X)
  let V := {y : X | ∃ n, ¬ IsMeagre {g : G | p n (g • y) = y}}
  have m (n : ℕ) : Measurable (fun a : X × G => p n (a.2 • a.1)) :=
    (mp n).comp (act.comp (measurable_snd.prodMk measurable_fst))
  have mv : MeasurableSet V := by
    unfold V
    rw [ofPred_exists]
    apply MeasurableSet.iUnion
    intro n
    have test := measurableSet_largeParameters (measurableSet_eq_fun (m n) measurable_fst)
      (isOpen_univ (X := G))
    simpa only [largeParameters, inter_univ, Section, preimage_ofPred_eq] using test
  have count (x : X) : {y | E x y ∧ y ∈ V}.Countable := by
    let A (n : ℕ) := {y | ¬ IsMeagre {g : G | p n (g • x) = y}}
    have hc (n : ℕ) : (A n).Countable :=
      countable_atoms ((mp n).comp (act.comp (measurable_id.prodMk measurable_const)))
    apply (countable_iUnion hc).mono
    rintro y ⟨hy,n,hn⟩
    exact mem_iUnion.mpr ⟨n, transport_atom (E.symm hy) (p n) y hn⟩
  let Q := {a : X × G | ∃ n, p n (a.2 • a.1) ∈ V}
  have mq : MeasurableSet Q := by
    unfold Q
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => mv.preimage (m n)
  have hq (x : X) : ¬ IsMeagre (Section Q x) := by
    obtain ⟨n,y,h⟩ := hits x
    have hy : E x y := by
      obtain ⟨g,hg⟩ := nonempty_of_not_isMeagre h
      exact E.trans ⟨g,rfl⟩ (hg ▸ ep n (g • x))
    have vy : y ∈ V := ⟨n, transport_atom hy (p n) y h⟩
    intro hm
    apply h
    refine hm.mono ?_
    intro g hg
    exact ⟨n, (show p n (g • x) = y from hg).symm ▸ vy⟩
  obtain ⟨g, mg, good⟩ := ordinary_c X G Q mq hq
  have hit (x : X) : ∃ n, p n (g x • x) ∈ V := good x
  let j (x : X) := Nat.find (hit x)
  have mj : Measurable j := measurable_find hit fun n => mv.preimage
    ((mp n).comp (act.comp (mg.prodMk measurable_id)))
  let f (x : X) : V := ⟨p (j x) (g x • x), Nat.find_spec (hit x)⟩
  have mf : Measurable f := by
    have ev : Measurable (fun a : ℕ × X => p a.1 a.2) :=
      measurable_from_prod_countable_right mp
    exact (ev.comp (mj.prodMk (act.comp (mg.prodMk measurable_id)))).subtype_mk
  have ef (x : X) : E x (f x).val := E.trans ⟨g x, rfl⟩ (ep (j x) _)
  let R := Setoid.comap (Subtype.val : V → X) E
  refine ⟨V, inferInstance, mv.standardBorel, R, f, ⟨bor, ?_, mf, ?_⟩, ?_⟩
  · exact bor.preimage (measurable_subtype_coe.prodMap measurable_subtype_coe)
  · intro x y
    exact ⟨fun h => E.trans (E.symm (ef x)) (E.trans h (ef y)),
      fun h => E.trans (ef x) (E.trans h (E.symm (ef y)))⟩
  · intro z
    apply ((count z.val).preimage (Subtype.val_injective (p := (· ∈ V)))).mono
    exact fun w h => ⟨h,w.property⟩

end InvariantsUniversality.ProductsAndOrbit931
