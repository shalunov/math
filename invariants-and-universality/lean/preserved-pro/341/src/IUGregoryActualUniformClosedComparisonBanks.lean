import IUGregoryActualClosedForbiddenSquareBank
import Mathlib.Topology.Clopen

namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology MeasureTheory
open scoped Classical Topology
universe bankU

def forbiddenCylinderDataEquiv : ForbiddenCylinder ≃
    Σ n : ℕ, (Fin n→Fin n→Bool)×(Fin n→ℕ) :=
  ⟨fun b=>⟨b.width,b.bits,b.digits⟩,fun p=>⟨p.1,p.2.1,p.2.2⟩,
    fun b=>by cases b; rfl,fun p=>by rcases p with ⟨n,b,w⟩; rfl⟩

theorem forbiddenCylinder_countable : Countable ForbiddenCylinder :=
  forbiddenCylinderDataEquiv.injective.countable

/-- Only local parameter-uniform bad cylinders are recorded. This is
not the potentially coanalytic operation of searching all cylinders
disjoint from an individual section. -/
def uniformForbiddenBank {X : Type bankU} [TopologicalSpace X]
    (K : Set (X×(ValueList×(ℕ→ℕ)))) (x : X) : Set ForbiddenCylinder :=
  {b | ∃ U : Set X,IsOpen U ∧ x∈U ∧
    ∀ a∈U,∀ y w,b.matches y w → (a,(y,w))∉K}

theorem uniformForbiddenBank_mem_open {X : Type bankU} [TopologicalSpace X]
    (K : Set (X×(ValueList×(ℕ→ℕ)))) (b : ForbiddenCylinder) :
    IsOpen {x | b∈uniformForbiddenBank K x} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨U,hU,hx,ex⟩
  exact Filter.mem_of_superset (hU.mem_nhds hx) (fun _ha ha=>⟨U,hU,ha,ex⟩)

theorem uniformForbiddenBank_exact {X : Type bankU} [TopologicalSpace X]
    {K : Set (X×(ValueList×(ℕ→ℕ)))} (closed : IsClosed K)
    (x : X) (y : ValueList) (w : ℕ→ℕ) :
    AvoidsForbidden (uniformForbiddenBank K x) y w ↔ (x,(y,w))∈K := by
  constructor
  · intro avoid
    by_contra bad
    have nh : Kᶜ∈𝓝 (x,(y,w)) := closed.isOpen_compl.mem_nhds bad
    rw [nhds_prod_eq] at nh
    obtain ⟨U,hU,V,hV,sub⟩ := Filter.mem_prod_iff.mp nh
    obtain ⟨U',uSub,uOpen,xu⟩ := mem_nhds_iff.mp hU
    obtain ⟨b,hit,covers⟩ := exists_squareCylinder_inside hV
    apply avoid b ?_ hit
    refine ⟨U',uOpen,xu,?_⟩
    exact fun a ha v t vh=>sub ⟨uSub ha,covers v t vh⟩
  · intro mem b hb hit
    obtain ⟨U,_hU,hx,ex⟩ := hb
    exact ex x hx y w hit mem

noncomputable def uniformForbiddenCode {X : Type bankU} [TopologicalSpace X]
    (K : Set (X×(ValueList×(ℕ→ℕ)))) (x : X) (b : ForbiddenCylinder) : Bool :=
  decide (b∈uniformForbiddenBank K x)

theorem uniformForbiddenCode_measurable {X : Type bankU} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (K : Set (X×(ValueList×(ℕ→ℕ)))) :
    Measurable (uniformForbiddenCode K) := by
  apply measurable_pi_iff.mpr
  intro b
  let U : Set X := {x | b∈uniformForbiddenBank K x}
  have e : (fun x=>uniformForbiddenCode K x b) = U.piecewise (fun _=>true) (fun _=>false) := by
    funext x
    change decide (x∈U)=U.piecewise (fun _=>true) (fun _=>false) x
    by_cases h : x∈U <;> simp [Set.piecewise,h]
  rw [e]
  exact measurable_const.piecewise (uniformForbiddenBank_mem_open K b).measurableSet measurable_const

theorem uniformForbiddenBank_has_nat_code {X : Type bankU} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (K : Set (X×(ValueList×(ℕ→ℕ)))) :
    ∃ e : ℕ→ForbiddenCylinder,Surjective e ∧
      ∃ code : X→ℕ→Bool,Measurable code ∧
        ∀ x b,b∈uniformForbiddenBank K x ↔ ∃ n,e n=b ∧ code x n=true := by
  let _ : Countable ForbiddenCylinder := forbiddenCylinder_countable
  let _ : Nonempty ForbiddenCylinder := ⟨⟨0,Fin.elim0,Fin.elim0⟩⟩
  obtain ⟨e,onto⟩ := exists_surjective_nat ForbiddenCylinder
  let code (x : X) (n : ℕ) : Bool := uniformForbiddenCode K x (e n)
  have mCode : Measurable code :=
    measurable_pi_iff.mpr fun n=>(measurable_pi_apply (e n)).comp (uniformForbiddenCode_measurable K)
  refine ⟨e,onto,code,mCode,?_⟩
  intro x b
  constructor
  · intro hb
    obtain ⟨n,rfl⟩ := onto b
    exact ⟨n,rfl,decide_eq_true hb⟩
  · rintro ⟨n,rfl,h⟩
    exact of_decide_eq_true h

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.uniformForbiddenBank_exact
#print axioms InvariantsUniversality.GregoryFragment.uniformForbiddenCode_measurable

#print axioms InvariantsUniversality.GregoryFragment.uniformForbiddenBank_has_nat_code


namespace InvariantsUniversality.GregoryFragment
open Set Function Filter Topology
open scoped Classical Topology

theorem ForbiddenCylinder.fixedWitness_parameter_clopen (b : ForbiddenCylinder) (w : ℕ→ℕ) :
    IsClopen {x : ValueList | b.matches x w} := by
  let Pred : Prop := ∀ i : Fin b.width,w i.val=b.digits i
  have cPred : IsClopen { _x : ValueList | Pred} := by
    by_cases h : Pred
    · simpa only [Set.ofPred_true,h] using (isClopen_univ : IsClopen (univ : Set ValueList))
    · simpa only [Set.ofPred_false,h] using (isClopen_empty : IsClopen (∅ : Set ValueList))
  have eq : {x : ValueList | b.matches x w} =
      (⋂ i : Fin b.width,⋂ j : Fin b.width,{x | x i.val j.val=b.bits i j}) ∩
      { _x : ValueList | Pred} := by
    ext x
    simp [ForbiddenCylinder.matches,Pred]
  rw [eq]
  exact (isClopen_iInter_of_finite fun i=>isClopen_iInter_of_finite fun j=>
    (isClopen_discrete {b.bits i j}).preimage
      ((continuous_apply j.val).comp (continuous_apply i.val))).inter cPred

noncomputable def literalUniformForbiddenTable
    (K : Set (ValueList×(ValueList×(ℕ→ℕ)))) (e : ℕ→ForbiddenCylinder) (i j : ℕ) : Bool :=
  decide (∀ x,(e i).matches x (fun _=>0) →
    ∀ y w,(e j).matches y w → (x,(y,w))∉K)

/-- The a priori open fixed-square membership has an explicit single
fixed matrix code. The varying parameter is queried only at one
finite indexed square per row. A later admissible reader can put
this fixed matrix in its actual standard real parameters. -/
theorem uniformForbiddenCode_exact_fixed_natural_table
    (K : Set (ValueList×(ValueList×(ℕ→ℕ)))) (e : ℕ→ForbiddenCylinder) (onto : Surjective e)
    (x : ValueList) (j : ℕ) :
    uniformForbiddenCode K x (e j)=true ↔
      ∃ i,(e i).matches x (fun _=>0) ∧ literalUniformForbiddenTable K e i j=true := by
  change decide ((e j)∈uniformForbiddenBank K x)=true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨U,hU,hx,disj⟩
    let z : ℕ→ℕ := fun _=>0
    have nbd : U×ˢ (univ : Set (ℕ→ℕ))∈𝓝 (x,z) :=
      (hU.prod isOpen_univ).mem_nhds ⟨hx,mem_univ _⟩
    obtain ⟨a,hit,inside⟩ := exists_squareCylinder_inside nbd
    obtain ⟨i,rfl⟩ := onto a
    refine ⟨i,hit,decide_eq_true ?_⟩
    intro x' hx' y w hy
    exact disj x' (inside x' z hx').1 y w hy
  · rintro ⟨i,hit,good⟩
    refine ⟨{x' | (e i).matches x' (fun _=>0)},
      ((e i).fixedWitness_parameter_clopen _).isOpen,hit,?_⟩
    exact of_decide_eq_true good

end InvariantsUniversality.GregoryFragment
#print axioms InvariantsUniversality.GregoryFragment.uniformForbiddenCode_exact_fixed_natural_table

