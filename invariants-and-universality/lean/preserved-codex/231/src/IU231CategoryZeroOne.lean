import TauKU
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-! Least-Supports.tex, §2.3.1, category zero–one by splitting a finite
head from the tail. We use a head carrying all the restrictions of one
open cylinder. This applies directly to a set with the Baire property. -/

open Set Function Filter Topology TopologicalSpace
open scoped Classical Topology

namespace InvariantsUniversality.Resampling

universe u
variable {X : ℕ → Type u} [∀ i, TopologicalSpace (X i)]
    [∀ i, PolishSpace (X i)] [∀ i, Nonempty (X i)]

/-- A nonmeagre tail event is comeagre. The open cylinder supplies an
open set of heads over which the event is comeagre in the tail. Choose
one good section by Kuratowski–Ulam, then forget the head. -/
theorem category_tail_full {A : Set (∀ i, X i)} (m : BaireMeasurableSet A)
    (h : ∀ x y : (∀ i, X i), {i | x i ≠ y i}.Finite → (x ∈ A ↔ y ∈ A))
    (hA : ¬ IsMeagre A) : A ∈ residual (∀ i, X i) := by
  obtain ⟨U,oU,eq⟩ := m.residualEq_isOpen
  have nU : U.Nonempty := by
    by_contra hn
    exact hA (eq.mem_iff.mono fun x hx h' => hn ⟨x,hx.mp h'⟩)
  obtain ⟨x,hx⟩ := nU
  obtain ⟨I,W,hW,sub⟩ := isOpen_pi_iff.mp oU x hx
  let H := ∀ i : {i : ℕ // i ∈ I}, X i.val
  let T := ∀ i : {i : ℕ // i ∉ I}, X i.val
  let e : (∀ i, X i) ≃ₜ H × T := Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ I) X
  let V : Set H := univ.pi (fun i => W i.val)
  have oV : IsOpen V := isOpen_set_pi (Set.finite_univ) fun i _ => (hW _ i.property).1
  have hv : (e x).1 ∈ V := fun i _ => (hW _ i.property).2
  have hU (z : H) (w : T) (hz : z ∈ V) : e.symm (z,w) ∈ U := by
    apply sub
    intro i hi
    have hh : e.symm (z,w) i = z ⟨i,hi⟩ :=
      congrFun (congrArg Prod.fst (e.apply_symm_apply (z,w))) ⟨i,hi⟩
    rw [hh]
    exact hz ⟨i,hi⟩ trivial
  have split : ∀ᶠ p in residual (H × T), e.symm p ∈ A ↔ e.symm p ∈ U :=
    (tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually eq.mem_iff
  have sec : ∀ᶠ z in residual H, ∀ᶠ w in residual T, e.symm (z,w) ∈ A ↔ e.symm (z,w) ∈ U :=
    TauCeti.eventually_eventually_left_of_mem_residual split
  obtain ⟨z,hz,hs⟩ := (dense_of_mem_residual sec).inter_open_nonempty V oV ⟨_,hv⟩
  change ∀ᶠ w in residual T, e.symm (z,w) ∈ A ↔ e.symm (z,w) ∈ U at hs
  have tail : ∀ᶠ w in residual T, e.symm (z,w) ∈ A :=
    hs.mono fun w hw => hw.mpr (hU z w hz)
  have pull : ∀ᶠ y in residual (∀ i, X i), e.symm (z,(e y).2) ∈ A :=
    (tendsto_residual_of_isOpenMap (continuous_snd.comp e.continuous)
      (isOpenMap_snd.comp e.isOpenMap)).eventually tail
  refine pull.mono fun y hy => (h _ y ?_).mp hy
  refine I.finite_toSet.subset ?_
  intro i hi
  by_contra hn
  apply hi
  exact congrFun (congrArg Prod.snd (e.apply_symm_apply (z,(e y).2))) ⟨i,hn⟩

omit [∀ i, PolishSpace (X i)] [∀ i, Nonempty (X i)] in
private def unpackPairs (X : ℕ → Type u) [∀ i, TopologicalSpace (X i)] :
    (∀ i, X i × X i) ≃ₜ (∀ i, X i) × (∀ i, X i) where
  toFun p := (fun i => (p i).1,fun i => (p i).2)
  invFun q i := (q.1 i,q.2 i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_pi fun i => (continuous_apply i).fst).prodMk
    (continuous_pi fun i => (continuous_apply i).snd)
  continuous_invFun := continuous_pi fun i =>
    ((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd)

/-- The finite change zero–one test on the actual two input tapes.
The factors need not agree at distinct indices. -/
theorem category_pair_zero_one {A : Set ((∀ i, X i) × (∀ i, X i))}
    (m : BaireMeasurableSet A)
    (h : ∀ x y : (∀ i, X i) × (∀ i, X i),
      {i | (x.1 i,x.2 i) ≠ (y.1 i,y.2 i)}.Finite → (x ∈ A ↔ y ∈ A)) :
    IsMeagre A ∨ A ∈ residual _ := by
  by_cases hn : IsMeagre A
  · exact .inl hn
  right
  let e := unpackPairs X
  have m' : BaireMeasurableSet (e ⁻¹' A) := m.preimage e.continuous e.isOpenMap
  have n' : ¬ IsMeagre (e ⁻¹' A) := by
    intro hh
    apply hn
    have p : ∀ᶠ x in residual _, e (e.symm x) ∉ A :=
      (tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually
        (show ∀ᶠ y in residual _, e y ∉ A from hh)
    exact p.mono fun x hx => by rw [Homeomorph.apply_symm_apply] at hx; exact hx
  have q := category_tail_full m' (fun x y hxy => h (e x) (e y) hxy) n'
  have p : ∀ᶠ x in residual _, e (e.symm x) ∈ A :=
    (tendsto_residual_of_isOpenMap e.symm.continuous e.symm.isOpenMap).eventually
      (show ∀ᶠ y in residual _, e y ∈ A from q)
  exact p.mono fun x hx => by rw [Homeomorph.apply_symm_apply] at hx; exact hx

#print axioms category_tail_full
#print axioms category_pair_zero_one

end InvariantsUniversality.Resampling
