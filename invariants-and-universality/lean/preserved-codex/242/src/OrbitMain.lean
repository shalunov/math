import OrbitCover
import OrbitSmooth

/-! Products of orbit relations, §2.4.2 (ls:thirdorbit). -/
namespace InvariantsUniversality.ThirdOrbit
open Set Filter Topology TopologicalSpace ThirdPower
universe u v w

/-- All Borel equivalence relations on Polish spaces with Σ⁰₃ classes.
The decomposition into Gδ sets may depend on the individual class. -/
def AllTargets (T : Type u) [MeasurableSpace T] (P : T → T → Prop) : Prop :=
  ∀ (Y : Type w) [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (H : Y → Y → Prop), Equivalence H → MeasurableSet {q : Y × Y | H q.1 q.2} →
    SigmaThree H → Perp P H

variable {G : ℕ → Type v} {X : ℕ → Type u}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, PolishSpace (G i)]
    [∀ i, TopologicalSpace (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [∀ i, ContinuousSMul (G i) (X i)] [∀ i, Nonempty (X i)]

/-- The sufficient direction of §2.4.2. No restriction on the complexity of
individual factor classes is used here. -/
theorem thirdorbit
    (m : ∀ i, MeasurableSet {p : X i × X i | orbits G X i p.1 p.2})
    (d : Perp (prodRel (orbits G X)) (@Eq (ℕ → Bool)))
    (p : ∀ i, Perp (prodRel (orbits G X)) (orbits G X i)) :
    AllTargets.{u,w} _ (prodRel (orbits G X)) := by
  intro Y _ _ _ _ H h mH s f mf hom
  obtain ⟨V,oV,neV,stable,shrink⟩ := cylinders G
  obtain ⟨B,mb,sub,inv,cov⟩ := good_refinement m h mH s mf hom oV shrink
  obtain ⟨k,r,mr,rr,br,pref⟩ := fix_factors (orbits_equiv G X) d p B mb inv cov
  let C (n : ℕ) (x : ∀ i, X i) := orbitLabel (V k n) f (r x)
  have cl (n : ℕ) (x : ∀ i, X i) : IsClosed (C n x) := orbitLabel_closed _ _ _
  have ne (n : ℕ) (x : ∀ i, X i) : (C n x).Nonempty := orbitLabel_nonempty (oV k n) (neV k n) _
  have hit (n : ℕ) (U : Set Y) (o : IsOpen U) : MeasurableSet {x | (C n x ∩ U).Nonempty} :=
    (orbitLabel_borel mf (oV k n) U o).preimage mr
  have eqc (n : ℕ) (x y : ∀ i, X i) (a : prodRel (orbits G X) x y) : C n x = C n y :=
    (orbitLabel_same (stable k n) ((rr x y).mp a) (pref y x)).symm
  have same : Hom (prodRel (orbits G X)) H (f ∘ r) := fun x y a => hom _ _ ((rr x y).mp a)
  have mg (n : ℕ) : MeasurableSet {x | Good H (V k n) f (r x)} :=
    (good_borel mH mf (oV k n)).preimage mr
  have good (x : ∀ i, X i) : ∃ n, Good H (V k n) f (r x) :=
    mem_iUnion.mp (core_sub (prod_equiv (orbits_equiv G X)) _ (sub k (br x)))
  obtain ⟨b,mb',rb,hb⟩ := smooth_labels h d (f ∘ r) C cl ne hit eqc same mg good
  exact ⟨r ∘ b,mr.comp mb',fun x y => (rb x y).trans (rr _ _),hb⟩

section Converse
variable {T : Type u} [MeasurableSpace T] {P : T → T → Prop}

/-- Change only the universe of a target. This allows literal Cantor equality
and every individual factor to be tested in one target universe. -/
theorem specialize_lift {Z : Type v} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {R : Z → Z → Prop}
    (all : AllTargets.{u,max v w} T P) (e : Equivalence R)
    (m : MeasurableSet {p : Z × Z | R p.1 p.2}) (s : SigmaThree R) : Perp P R := by
  let L := ULift.{w} Z
  let _ : PolishSpace L := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let S : L → L → Prop := fun a b => R a.down b.down
  have eS : Equivalence S := ⟨fun _ => e.refl _, fun h => e.symm h, fun h g => e.trans h g⟩
  have down : Measurable (fun z : L => z.down) := continuous_uliftDown.measurable
  have mS : MeasurableSet {p : L × L | S p.1 p.2} :=
    m.preimage ((down.comp measurable_fst).prodMk (down.comp measurable_snd))
  have sS : SigmaThree S := by
    intro z
    obtain ⟨D,gd,eq⟩ := s z.down
    refine ⟨fun n => ULift.down ⁻¹' D n, fun n => (gd n).preimage continuous_uliftDown, ?_⟩
    change ULift.down ⁻¹' {y | R y z.down} = _
    rw [eq,preimage_iUnion]
  intro f mf hf
  have up : Measurable (fun z : Z => (ULift.up z : L)) := continuous_uliftUp.measurable
  exact all L S eS mS sS (fun x => ULift.up (f x)) (up.comp mf) (fun x y h => hf x y h)

theorem necessary_delta (all : AllTargets.{u,w} T P) : Perp P (@Eq (ℕ → Bool)) := by
  let _ : PolishSpace (ℕ → Bool) := PolishSpace.mk
  apply specialize_lift.{u,0,w} all ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
    (measurableSet_eq_fun measurable_fst measurable_snd)
  intro y
  exact ⟨fun _ => {y}, fun _ => isClosed_singleton.isGδ, by simp⟩

end Converse

omit [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, PolishSpace (G i)]
  [∀ i, ContinuousSMul (G i) (X i)] [∀ i, Nonempty (X i)] in
/-- The additional class hypothesis is used only for necessity of the factor tests. -/
theorem necessary_factors
    (m : ∀ i, MeasurableSet {p : X i × X i | orbits G X i p.1 p.2})
    (s : ∀ i, SigmaThree (orbits G X i))
    (all : AllTargets.{u,max u w} _ (prodRel (orbits G X))) :
    ∀ i, Perp (prodRel (orbits G X)) (orbits G X i) :=
  fun i => specialize_lift.{u,u,w} all (orbits_equiv G X i) (m i) (s i)

/-- §2.4.2 with the final, conditional necessity clause. -/
theorem thirdorbit_iff
    (m : ∀ i, MeasurableSet {p : X i × X i | orbits G X i p.1 p.2})
    (s : ∀ i, SigmaThree (orbits G X i)) :
    (Perp (prodRel (orbits G X)) (@Eq (ℕ → Bool)) ∧
      ∀ i, Perp (prodRel (orbits G X)) (orbits G X i)) ↔
      AllTargets.{u,max u w} _ (prodRel (orbits G X)) := by
  exact ⟨fun p => thirdorbit m p.1 p.2,
    fun all => ⟨necessary_delta all, necessary_factors.{u,v,w} m s all⟩⟩

end InvariantsUniversality.ThirdOrbit

#check InvariantsUniversality.ThirdOrbit.orbitLabel_iff
#check InvariantsUniversality.ThirdOrbit.orbitLabel_relative
#check InvariantsUniversality.ThirdOrbit.field_nonmeager
#check InvariantsUniversality.ThirdOrbit.good_refinement
#check InvariantsUniversality.ThirdOrbit.thirdorbit
#check InvariantsUniversality.ThirdOrbit.thirdorbit_iff
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_iff
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_closed
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_nonempty
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_residual
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_relative
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_hit
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_borel
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_code
#print axioms InvariantsUniversality.ThirdOrbit.field_nonmeager
#print axioms InvariantsUniversality.ThirdOrbit.field_test
#print axioms InvariantsUniversality.ThirdOrbit.good_borel
#print axioms InvariantsUniversality.ThirdOrbit.prefix_bases
#print axioms InvariantsUniversality.ThirdOrbit.cylinders
#print axioms InvariantsUniversality.ThirdOrbit.core_coanalytic
#print axioms InvariantsUniversality.ThirdOrbit.orbit_cover
#print axioms InvariantsUniversality.ThirdOrbit.borel_refinement
#print axioms InvariantsUniversality.ThirdOrbit.invariant_enlargement
#print axioms InvariantsUniversality.ThirdOrbit.invariant_cover
#print axioms InvariantsUniversality.ThirdOrbit.good_refinement
#print axioms InvariantsUniversality.ThirdOrbit.fix_factors
#print axioms InvariantsUniversality.ThirdOrbit.orbitLabel_same
#print axioms InvariantsUniversality.ThirdOrbit.smooth_labels
#print axioms InvariantsUniversality.ThirdOrbit.thirdorbit
#print axioms InvariantsUniversality.ThirdOrbit.necessary_delta
#print axioms InvariantsUniversality.ThirdOrbit.necessary_factors
#print axioms InvariantsUniversality.ThirdOrbit.thirdorbit_iff
