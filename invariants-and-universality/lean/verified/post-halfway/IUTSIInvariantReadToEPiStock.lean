import IUVaughtInvariantClassStock
import IUTSIActualPi03InvariantClassesStock

namespace InvariantsUniversality.NonarchimedeanTSI
open Set Function Filter Topology TopologicalSpace MeasureTheory
open MarkedFreeze (BorelRed)
open MarkedFreeze.ExhaustionRoster (IsPi03)
open JPCube (Cantor)
open EPiToken (epi)
open scoped Classical Topology
noncomputable section
universe u v w y z
variable {G : Type u} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
variable {X : Type v} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousSMul G X]
variable {Y : Type y} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
variable {Z : Type z} [MeasurableSpace Z]

theorem exists_nat_topological_basis (W : Type*) [TopologicalSpace W]
    [SecondCountableTopology W] [Nonempty W] :
    ∃ U : ℕ→Set W,IsTopologicalBasis (range U) := by
  obtain ⟨D,hD,_,hDb⟩ := exists_countable_basis W
  let : Countable D := hD.to_subtype
  have hND : Nonempty D := by
    obtain ⟨x⟩ := (inferInstance : Nonempty W)
    obtain ⟨U,hU,_,_⟩ := hDb.exists_subset_of_mem_open (mem_univ x) isOpen_univ
    exact ⟨⟨U,hU⟩⟩
  let := hND
  obtain ⟨f,hf⟩ := exists_surjective_nat D
  refine ⟨fun n=>(f n).val,?_⟩
  rw [show range (fun n=>(f n).val)=D by
    ext d
    constructor
    · rintro ⟨n,rfl⟩
      exact (f n).property
    · intro hd
      obtain ⟨n,hn⟩ := hf ⟨d,hd⟩
      exact ⟨n,congrArg Subtype.val hn⟩]
  exact hDb

theorem invariant_pi03_borel_read_to_epi (B : QuotientChartBasis.{u,w} G) [∀ n,Countable (B.K n)]
    (C : Setoid Y) (hC : ∀ y,IsPi03 {z | C y z})
    (r : X→Y) (mr : Measurable r) (hInv : ∀ (x : X) (g : G),C (r x) (r (g • x)))
    (E : Z→Z→Prop) (f : Z→X) (mf : Measurable f)
    (hOrbit : ∀ z w,E z w→∃ g : G,g • f z=f w)
    (hRef : ∀ z w,C (r (f z)) (r (f w))→E z w) :
    BorelRed E (epi (B:=Cantor)) := by
  by_cases hn : Nonempty Z
  · obtain ⟨z₀⟩ := hn
    let : Nonempty Y := ⟨r (f z₀)⟩
    obtain ⟨U,hU⟩ := exists_nat_topological_basis Y
    choose roots hr using fun i=>VaughtCode.exists_of_borel
      (((hU.isOpen (mem_range_self i)).measurableSet).preimage mr)
    let X' := GateGraph B roots
    let : PolishSpace X' := gateGraph_polish B roots
    let : MeasurableSpace X' := borel _
    let : BorelSpace X' := ⟨rfl⟩
    let F : Z→X' := fun z=>liftVaught B roots (f z)
    have mF : Measurable F := (measurable_liftVaught B roots).comp mf
    let : Nonempty X' := ⟨F z₀⟩
    obtain ⟨V,hV⟩ := exists_nat_topological_basis X'
    let H : Setoid X' := Setoid.comap (fun p : X'=>r p.val.1) C
    have hH (x : X') : IsPi03 {p | H x p} :=
      lifted_invariant_borel_read_pi03 B r mr U hU roots hr (hC (r x.val.1))
        (fun g p=>⟨fun hh=>C.trans hh (C.symm (hInv p g)),fun hh=>C.trans hh (hInv p g)⟩)
    have hHi (x p : X') (g : G) : H x (g • p) ↔ H x p :=
      ⟨fun h=>C.trans h (C.symm (hInv p.val.1 g)),fun h=>C.trans h (hInv p.val.1 g)⟩
    have hP : BorelRed E (fun x y : X'=>∀ n,LevelReadOrbit (B.K n)
        (quotientHitRead (B.q n) V x) (quotientHitRead (B.q n) V y)) := by
      refine ⟨F,mF,fun x y=>?_⟩
      constructor
      · intro h n
        obtain ⟨g,hg⟩ := hOrbit x y h
        have he : g • F x = F y := by
          change liftVaught B roots (g • f x)=liftVaught B roots (f y)
          rw [hg]
        exact ⟨B.q n g,by
          rw [←he,quotientHitRead_equivariant]⟩
      · intro h
        exact hRef x y (actual_pi03_invariant_classes_reflected B V hV H hHi h (hH (F x)) (hH (F y)))
    exact hP.trans (quotientProfiles_to_epi B.q V (fun i=>hV.isOpen (mem_range_self i)))
  · let : IsEmpty Z := not_nonempty_iff.mp hn
    exact ⟨isEmptyElim,measurable_of_countable _,fun x=>isEmptyElim x⟩

end
end InvariantsUniversality.NonarchimedeanTSI

#print axioms InvariantsUniversality.NonarchimedeanTSI.invariant_pi03_borel_read_to_epi
