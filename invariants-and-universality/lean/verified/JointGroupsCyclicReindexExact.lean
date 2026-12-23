module
public import JointGroupsCyclicFormExact

@[expose] public section
open scoped DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def cyclicCast {n m : ℕ} (h : n = m) : IntCyclic n →+ IntCyclic m := by
  subst m
  exact AddMonoidHom.id _

@[simp] theorem cyclicCast_one {n m : ℕ} (h : n = m) :
    cyclicCast h (intCyclicOne n) = intCyclicOne m := by
  subst m
  rfl

def cyclicReindex {I J : Type u} [DecidableEq I] [DecidableEq J] (e : I ↪ J) {n : I → ℕ} {m : J → ℕ}
    (hs : ∀ i, n i = m (e i)) : (⨁ i, IntCyclic (n i)) →+ ⨁ j, IntCyclic (m j) :=
  DirectSum.toAddMonoid (fun i => (DirectSum.of (fun j : J => IntCyclic (m j)) (e i)).comp
    (cyclicCast (hs i)))

theorem cyclicReindex_of {I J : Type u} [DecidableEq I] [DecidableEq J]
    (e : I ↪ J) {n : I → ℕ} {m : J → ℕ}
    (hs : ∀ i, n i = m (e i)) (i : I) (x : IntCyclic (n i)) :
    cyclicReindex e hs (DirectSum.of (fun k : I => IntCyclic (n k)) i x) =
      DirectSum.of (fun j : J => IntCyclic (m j)) (e i) (cyclicCast (hs i) x) := by
  exact DirectSum.toAddMonoid_of
    (fun k : I => (DirectSum.of (fun j : J => IntCyclic (m j)) (e k)).comp (cyclicCast (hs k))) i x

theorem cyclicReindex_one {I J : Type u} [DecidableEq I] [DecidableEq J]
    (e : I ↪ J) {n : I → ℕ} {m : J → ℕ}
    (hs : ∀ i, n i = m (e i)) (i : I) :
    cyclicReindex e hs (DirectSum.of (fun k : I => IntCyclic (n k)) i (intCyclicOne (n i))) =
      DirectSum.of (fun j : J => IntCyclic (m j)) (e i) (intCyclicOne (m (e i))) := by
  rw [cyclicReindex_of,cyclicCast_one]

theorem cyclicReindex_injective {I J : Type u} [DecidableEq I] [DecidableEq J] (e : I ↪ J) {n : I → ℕ} {m : J → ℕ}
    (hs : ∀ i, n i = m (e i)) : Function.Injective (cyclicReindex e hs) := by
  let r (j : J) : IntCyclic (m j) →+ ⨁ i, IntCyclic (n i) :=
    if h : j ∈ Set.range e then
      (DirectSum.of (fun k : I => IntCyclic (n k)) h.choose).comp
        (cyclicCast ((congrArg m h.choose_spec.symm).trans (hs h.choose).symm))
    else 0
  let back := DirectSum.toAddMonoid r
  have hback : back.comp (cyclicReindex e hs) = AddMonoidHom.id _ := by
    apply cyclicSum_hom_ext n
    intro i
    rw [AddMonoidHom.comp_apply,cyclicReindex_one,AddMonoidHom.id_apply]
    change DirectSum.toAddMonoid r (DirectSum.of (fun j : J => IntCyclic (m j)) (e i) (intCyclicOne (m (e i)))) = _
    rw [DirectSum.toAddMonoid_of]
    have hI : e i ∈ Set.range e := ⟨i,rfl⟩
    have hEi : hI.choose = i := e.injective hI.choose_spec
    rw [show r (e i) = (DirectSum.of (fun k : I => IntCyclic (n k)) i).comp (cyclicCast (hs i).symm) by
      unfold r
      rw [dite_eq_left hI]
      have HH : ∀ (k : I) (h : m (e i) = n k), k = i →
          (DirectSum.of (fun k : I => IntCyclic (n k)) k).comp (cyclicCast h) =
            (DirectSum.of (fun k : I => IntCyclic (n k)) i).comp (cyclicCast (hs i).symm) := by
        intro k h hk
        subst k
        rfl
      exact HH _ _ hEi]
    change DirectSum.of (fun k : I => IntCyclic (n k)) i ((cyclicCast (hs i).symm) (intCyclicOne _)) = _
    rw [cyclicCast_one]
  have hInv : Function.LeftInverse back (cyclicReindex e hs) := fun x => DFunLike.congr_fun hback x
  exact hInv.injective

#print axioms cyclicReindex_injective
end
end IU.Root.Ch17.JointGroups
