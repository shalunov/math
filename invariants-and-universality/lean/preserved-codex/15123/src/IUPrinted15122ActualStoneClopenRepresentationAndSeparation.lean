import IUPrinted15122ActualStoneBooleanPowerOrdinaryEmbeddingObservation
import Mathlib.Order.PrimeIdeal
import Mathlib.Topology.Bases
import Mathlib.Topology.Sets.Closeds

open Set Topology TopologicalSpace

namespace InvariantsUniversality.ResidualDetector.StonePoint

universe u
noncomputable section
variable {B : Type u} [BooleanAlgebra B]

theorem basic_top : basic (⊤ : B) = Set.univ :=
  Set.eq_univ_of_forall fun p => p.top_mem

theorem basic_bot : basic (⊥ : B) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p => p.bot_notMem

theorem basic_inf (b c : B) : basic (b ⊓ c) = basic b ∩ basic c :=
  Set.ext fun p => p.inf_mem b c

theorem basic_sup (b c : B) : basic (b ⊔ c) = basic b ∪ basic c :=
  Set.ext fun p => p.sup_mem b c

theorem basic_mono : Monotone (basic (B := B)) := by
  intro b c h p hb
  have hm : p.mem (b ⊓ c) := by rwa [inf_eq_left.mpr h]
  exact ((p.inf_mem b c).mp hm).2

/-- The evaluation clopens are a basis for this actual Stone topology. -/
theorem actual_eval_basis : IsTopologicalBasis (Set.range (basic (B := B))) := by
  have hb : (Set.univ : Set (StonePoint B)) ∈ Set.range (basic (B := B)) := ⟨⊤,basic_top⟩
  have h := isTopologicalBasis_of_subbasis_of_inter
    (t := (inferInstance : TopologicalSpace (StonePoint B)))
    (r := Set.range (basic (B := B))) rfl
    (by rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩; exact ⟨a ⊓ b,basic_inf a b⟩)
  simpa only [Set.insert_eq_of_mem hb] using h

private def ofPrimeIdeal (J : Order.Ideal B) (hJ : J.IsPrime) : StonePoint B where
  mem b := b ∉ J
  top_mem := Order.Ideal.isProper_iff_top_notMem.mp hJ.toIsProper
  bot_notMem := fun h => h J.bot_mem
  inf_mem b c := by
    constructor
    · intro h
      exact ⟨fun hb => h (J.lower inf_le_left hb),fun hc => h (J.lower inf_le_right hc)⟩
    · intro h hc
      exact (hJ.mem_or_mem hc).elim h.1 h.2
  sup_mem b c := by
    classical
    change (b ⊔ c ∉ J) ↔ b ∉ J ∨ c ∉ J
    rw [Order.Ideal.sup_mem_iff]
    by_cases hb : b ∈ J <;> simp [hb]
  compl_mem b := by
    classical
    constructor
    · intro h hb
      exact h (hJ.compl_mem_of_notMem hb)
    · intro hb hc
      have hbi : b ∈ J := Classical.byContradiction hb
      have ht := Order.Ideal.sup_mem hbi hc
      rw [sup_compl_eq_top] at ht
      exact (Order.Ideal.isProper_iff_top_notMem.mp hJ.toIsProper) ht

/-- The actually required Boolean Stone separation. -/
theorem point_of_nonzero {b : B} (hb : b ≠ ⊥) :
    ∃ p : StonePoint B, p.mem b := by
  have hc : bᶜ ≠ ⊤ := by
    intro e
    apply hb
    simpa only [compl_compl,compl_top] using congrArg (fun x : B => xᶜ) e
  have hI : (Order.Ideal.principal bᶜ).IsProper := Order.Ideal.isProper_principal_iff.mpr hc
  obtain ⟨J,hIJ,hJ⟩ := hI.exists_le_maximal
  let _ : J.IsMaximal := hJ
  let hP : J.IsPrime := inferInstance
  refine ⟨ofPrimeIdeal J hP,?_⟩
  intro h
  have he : bᶜ ∈ J := hIJ (Order.Ideal.mem_principal.mpr le_rfl)
  have ht := Order.Ideal.sup_mem h he
  rw [sup_compl_eq_top] at ht
  exact (Order.Ideal.isProper_iff_top_notMem.mp hP.toIsProper) ht

theorem basic_subset_iff {b c : B} : basic b ⊆ basic c ↔ b ≤ c := by
  refine ⟨fun h => ?_,fun h => basic_mono h⟩
  have hd : b ⊓ cᶜ = ⊥ := by
    by_contra e
    obtain ⟨p,hp⟩ := point_of_nonzero e
    have hh := (p.inf_mem b cᶜ).mp hp
    exact ((p.compl_mem c).mp hh.2) (h hh.1)
  apply inf_eq_left.mp
  simpa only [hd,sup_bot_eq] using (sup_inf_inf_compl (x := b) (y := c))

private def idealBelow (U : Set (StonePoint B)) : Order.Ideal B :=
  Order.IsIdeal.toIdeal
    (I := {b | basic b ⊆ U})
    ⟨(by intro a b hab hb; exact (basic_mono hab).trans hb),
      ⟨⊥,by change basic (⊥ : B) ⊆ U; rw [basic_bot]; exact Set.empty_subset _⟩,
      fun a ha b hb =>
        ⟨a ⊔ b,by change basic (a ⊔ b) ⊆ U; rw [basic_sup]; exact Set.union_subset ha hb,
          le_sup_left,le_sup_right⟩⟩

/-- Every actual clopen is the evaluation clopen of a Boolean
element. The proof uses the ideal of all basic subsets of each
side and the standard maximal-ideal theorem, not a supplied
representation of the clopen. -/
theorem actual_clopen_represented {U : Set (StonePoint B)} (hU : IsClopen U) :
    ∃ b : B, basic b = U := by
  let I := idealBelow U
  let J := idealBelow Uᶜ
  have ht : (⊤ : B) ∈ I ⊔ J := by
    by_contra hnot
    have hproper : (I ⊔ J).IsProper := Order.Ideal.isProper_iff_top_notMem.mpr hnot
    obtain ⟨K,hK,hKm⟩ := hproper.exists_le_maximal
    let _ : K.IsMaximal := hKm
    let p := ofPrimeIdeal K (inferInstance : K.IsPrime)
    by_cases hp : p ∈ U
    · obtain ⟨_,⟨b,rfl⟩,pb,bu⟩ := actual_eval_basis.exists_subset_of_mem_open hp hU.isOpen
      have hI : b ∈ I := bu
      have hK' : b ∈ K := hK ((show I ≤ I ⊔ J from le_sup_left) hI)
      exact (show b ∉ K from pb) hK'
    · have hp' : p ∈ Uᶜ := hp
      obtain ⟨_,⟨b,rfl⟩,pb,bu⟩ := actual_eval_basis.exists_subset_of_mem_open hp' hU.isClosed.isOpen_compl
      have hJ : b ∈ J := bu
      have hK' : b ∈ K := hK ((show J ≤ I ⊔ J from le_sup_right) hJ)
      exact (show b ∉ K from pb) hK'
  obtain ⟨b,hb,c,hc,htop⟩ := Order.Ideal.mem_sup.mp ht
  have hc' : basic c ⊆ Uᶜ := hc
  refine ⟨b,Set.Subset.antisymm (show basic b ⊆ U from hb) ?_⟩
  intro p hp
  have hJoin : b ⊔ c = ⊤ := top_le_iff.mp htop
  have hmem : p.mem (b ⊔ c) := by rw [hJoin]; exact p.top_mem
  have hor : p.mem b ∨ p.mem c := (p.sup_mem b c).mp hmem
  exact hor.resolve_right (fun h => (hc' h) hp)

def canonicalClopen (b : B) : Clopens (StonePoint B) := ⟨basic b,basic_clopen b⟩

theorem canonicalClopen_order (b c : B) : canonicalClopen b ≤ canonicalClopen c ↔ b ≤ c :=
  basic_subset_iff

theorem canonicalClopen_bijective : Function.Bijective (canonicalClopen (B := B)) := by
  constructor
  · intro b c h
    exact le_antisymm ((canonicalClopen_order b c).mp h.le) ((canonicalClopen_order c b).mp h.ge)
  · intro U
    obtain ⟨b,h⟩ := actual_clopen_represented U.isClopen
    exact ⟨b,Clopens.ext h⟩

/-- Read the literal point associated with an actual prime ideal.
This is the same construction used for separation above. -/
def pointFromPrimeIdeal (J : Order.Ideal B) (hJ : J.IsPrime) : StonePoint B :=
  ofPrimeIdeal J hJ

@[simp] theorem pointFromPrimeIdeal_mem (J : Order.Ideal B) (hJ : J.IsPrime) (b : B) :
    (pointFromPrimeIdeal J hJ).mem b ↔ b ∉ J := Iff.rfl

/-- The real Boolean algebra of clopens, with the original Stone
evaluation map as the forward direction. -/
def canonicalClopenOrderIso : B ≃o Clopens (StonePoint B) where
  toEquiv := Equiv.ofBijective canonicalClopen canonicalClopen_bijective
  map_rel_iff' := fun {b c} => canonicalClopen_order b c

end
end InvariantsUniversality.ResidualDetector.StonePoint

#print axioms InvariantsUniversality.ResidualDetector.StonePoint.point_of_nonzero
#print axioms InvariantsUniversality.ResidualDetector.StonePoint.actual_clopen_represented
#print axioms InvariantsUniversality.ResidualDetector.StonePoint.canonicalClopenOrderIso
