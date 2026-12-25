import IUGregoryActualHCOriginalLiteralObjects
import IUGregoryActualFiniteOperationHull
import IUGregoryCountableDeltaFormulaRosterOnly
import IUGregoryWFRankCollection
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical

namespace InvariantsUniversality.GregoryFragment

abbrev ActualHC := HCUniverse.{0}

/-- Closing the literal rank minimum itself matters: a set that
merely covers Q and whose every member is minimal for *some*
input does not assert a minimal witness for each input. -/
theorem HCUniverse.collects_strongly_rank_minimum_actual
    (Q : ActualHC→ActualHC→Prop) : CollectsStrongly hcMem (rankMinimum HCUniverse.rank Q) := by
  intro a h
  obtain ⟨b,hb⟩ := HCUniverse.collection a (rankMinimum HCUniverse.rank Q) h
  obtain ⟨w,hw⟩ := HCUniverse.separation b
    (fun y=>∃ x,hcMem x a ∧ rankMinimum HCUniverse.rank Q x y)
  refine ⟨w,fun x hx=>?_,fun y hy=>((hw y).mp hy).2⟩
  obtain ⟨y,hy,hQ⟩ := hb x hx
  exact ⟨y,(hw y).mpr ⟨hy,x,hx,hQ⟩,hQ⟩

/-- Countably many actual operations. The finite variable tuple
is an actual operation argument, not part of the operation index. -/
abbrev HCHullOperation :=
  Fin 4 ⊕ ((Σ n : ℕ,DeltaFormula (n+1)) ⊕ (Σ n : ℕ,DeltaFormula (n+2)))

def HCHullOperation.arity (i : HCHullOperation) : ℕ :=
  match i with
  | .inl k => if k.val=0 then 2 else 1
  | .inr (.inl ⟨n,_⟩) => n+1
  | .inr (.inr ⟨n,_⟩) => n+1

noncomputable def hcBoundedSeparate (n : ℕ) (q : DeltaFormula (n+1))
    (s : Fin n→ActualHC) (a : ActualHC) : ActualHC :=
  Classical.choose (HCUniverse.separation a (fun x=>q.realize hcMem (Fin.snoc s x)))

theorem hcBoundedSeparate_spec (n : ℕ) (q : DeltaFormula (n+1))
    (s : Fin n→ActualHC) (a x : ActualHC) :
    hcMem x (hcBoundedSeparate n q s a) ↔ hcMem x a ∧ q.realize hcMem (Fin.snoc s x) :=
  Classical.choose_spec (HCUniverse.separation a (fun x=>q.realize hcMem (Fin.snoc s x))) x

noncomputable def hcBoundedRankCollect (n : ℕ) (q : DeltaFormula (n+2))
    (s : Fin n→ActualHC) (a : ActualHC) : ActualHC :=
  if h : ∀ x,hcMem x a→∃ y,rankMinimum HCUniverse.rank
      (fun x y=>q.realize hcMem (Fin.append s ![x,y])) x y then
    Classical.choose (HCUniverse.collects_strongly_rank_minimum_actual
      (fun x y=>q.realize hcMem (Fin.append s ![x,y])) a h)
  else HCUniverse.empty

noncomputable def hcChoiceOn (a : ActualHC) : ActualHC :=
  if h : ∀ x,hcMem x a → ∃ y,hcMem y x then Classical.choose (HCUniverse.choice a h)
  else HCUniverse.empty

noncomputable def hcInternalCountablePair (a : ActualHC) : ActualHC :=
  let d := Classical.choose (HCUniverse.internally_countable a)
  let g := Classical.choose (Classical.choose_spec (HCUniverse.internally_countable a))
  HCUniverse.orderedPair d g

noncomputable def HCHullOperation.run : ∀ i : HCHullOperation,(Fin i.arity→ActualHC)→ActualHC
  | .inl k, t =>
    if h : k.val=0 then
      HCUniverse.orderedPair (t ⟨0,by simp [HCHullOperation.arity,h]⟩)
        (t ⟨1,by simp [HCHullOperation.arity,h]⟩)
    else if h' : k.val=1 then
      let a := t ⟨0,by simp [HCHullOperation.arity,h]⟩
      ⟨ZFSet.sUnion a.val,a.property.union⟩
    else if h'' : k.val=2 then hcChoiceOn (t ⟨0,by simp [HCHullOperation.arity,h]⟩)
    else hcInternalCountablePair (t ⟨0,by simp [HCHullOperation.arity,h]⟩)
  | .inr (.inl ⟨n,q⟩), t =>
    hcBoundedSeparate n q (t∘Fin.castSucc) (t (Fin.last n))
  | .inr (.inr ⟨n,q⟩), t =>
    hcBoundedRankCollect n q (t∘Fin.castSucc) (t (Fin.last n))

structure ClosedActualHCHull (H : Set ActualHC) : Prop where
  countable : H.Countable
  omega : HCUniverse.omega∈H
  down : ∀ x∈H,∀ y,hcMem y x→y∈H
  operation : ∀ (i : HCHullOperation) (t : Fin i.arity→ActualHC),(∀ j,t j∈H)→i.run t∈H

theorem ActualHCHull_exists (seed : Set ActualHC) (hSeed : seed.Countable) :
    ∃ H : Set ActualHC,ClosedActualHCHull H ∧ seed⊆H := by
  have hMembers (a : ActualHC) : {b | hcMem b a}.Countable := by
    apply (Set.countable_range (fun n=>HCUniverse.memberEnumeration n a)).mono
    intro b hb
    exact HCUniverse.memberEnumeration_cover a b hb
  obtain ⟨H,hC,hExt,hDown,hOp⟩ := countable_member_and_finite_operation_hull
    (insert HCUniverse.omega seed) (hSeed.insert _) (fun a=>{b | hcMem b a}) hMembers
    HCHullOperation.arity HCHullOperation.run
  exact ⟨H,⟨hC,hExt (Or.inl rfl),fun a ha b hb=>hDown a ha hb,hOp⟩,
    fun a ha=>hExt (Or.inr ha)⟩

namespace ClosedActualHCHull

variable {H : Set ActualHC} (C : ClosedActualHCHull H)
include C

theorem ordered_pair_closed {a b : ActualHC} (ha : a∈H) (hb : b∈H) : HCUniverse.orderedPair a b∈H := by
  have h := C.operation (.inl 0) (![a,b] : Fin 2→ActualHC) (by intro j; fin_cases j <;> assumption)
  exact h

theorem union_closed {a : ActualHC} (ha : a∈H) :
    (⟨ZFSet.sUnion a.val,a.property.union⟩ : ActualHC)∈H := by
  have h := C.operation (.inl 1) (fun _=>a) (fun _=>ha)
  simpa [HCHullOperation.run] using h

theorem separation_closed {n : ℕ} (q : DeltaFormula (n+1))
    {s : Fin n→ActualHC} {a : ActualHC} (hs : ∀ j,s j∈H) (ha : a∈H) :
    hcBoundedSeparate n q s a∈H := by
  have h := C.operation (.inr (.inl ⟨n,q⟩)) (Fin.snoc s a : Fin (n+1) → ActualHC) (by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_ ) i <;> simp [ha,hs])
  have e : (Fin.snoc s a : Fin (n+1) → ActualHC) ∘ Fin.castSucc = s := by
    funext j
    simp
  change hcBoundedSeparate n q ((Fin.snoc s a : Fin (n+1) → ActualHC) ∘ Fin.castSucc)
      ((Fin.snoc s a : Fin (n+1) → ActualHC) (Fin.last n)) ∈ H at h
  rw [e, Fin.snoc_last] at h
  exact h

theorem rank_collect_closed {n : ℕ} (q : DeltaFormula (n+2))
    {s : Fin n→ActualHC} {a : ActualHC} (hs : ∀ j,s j∈H) (ha : a∈H) :
    hcBoundedRankCollect n q s a∈H := by
  have h := C.operation (.inr (.inr ⟨n,q⟩)) (Fin.snoc s a : Fin (n+1) → ActualHC) (by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_ ) i <;> simp [ha,hs])
  have e : (Fin.snoc s a : Fin (n+1) → ActualHC) ∘ Fin.castSucc = s := by
    funext j
    simp
  change hcBoundedRankCollect n q ((Fin.snoc s a : Fin (n+1) → ActualHC) ∘ Fin.castSucc)
      ((Fin.snoc s a : Fin (n+1) → ActualHC) (Fin.last n)) ∈ H at h
  rw [e, Fin.snoc_last] at h
  exact h

theorem numeral_closed (i : ℕ) : HCUniverse.numeral i∈H :=
  C.down _ C.omega _ ((HCUniverse.mem_omega_iff _).mpr ⟨i,rfl⟩)

end ClosedActualHCHull
end InvariantsUniversality.GregoryFragment
