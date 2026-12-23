module
public import JointGroupsCyclicWordExact

@[expose] public section
open scoped Cardinal DirectSum BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

def receiveCyclicEntry {b : Cardinal.{u}} (marker : CyclicLexeme.{u} → Slot b)
    (p : Fin 3 → Slot b) : Option (Slot b × ℕ × ℤ) :=
  if p 0 ∉ Set.range marker ∧ p 1 ∈ Set.range marker ∧ p 2 ∈ Set.range marker then
    match (Function.invFun marker (p 1)).down, (Function.invFun marker (p 2)).down with
    | some (Sum.inl n),some (Sum.inr z) => some (p 0,n,z)
    | _,_ => none
  else none

def receiveCyclicEntryValue {b : Cardinal.{u}} (p : Option (Slot b × ℕ × ℤ)) :
    CyclicUniformBank b :=
  match p with
  | none => 0
  | some (i,n,z) => z • DirectSum.of (fun j : Slot b × ℕ => IntCyclic j.2) (i,n) (intCyclicOne n)

def receiveCyclicWordN {b : Cardinal.{u}} (marker : CyclicLexeme.{u} → Slot b)
    (p : ℕ → Fin 3 → Slot b) (N : ℕ) : CyclicUniformBank b :=
  if ∀ i : Fin N, receiveCyclicEntry marker (p i.val) ≠ none then
    ∑ i : Fin N, receiveCyclicEntryValue (receiveCyclicEntry marker (p i.val))
  else 0

def receiveCyclicWord {b : Cardinal.{u}} (marker : CyclicLexeme.{u} → Slot b)
    (p : ℕ → Fin 3 → Slot b) : CyclicUniformBank b :=
  if h : ∃ i, p i 0 = marker cyclicEnd then receiveCyclicWordN marker p (Nat.find h) else 0

def labelCyclicBasis {I : Type u} {b : Cardinal.{u}} (n : I → ℕ)
    (e : I ⊕ CyclicLexeme.{u} ↪ Slot b) : I ↪ Slot b × ℕ :=
  ⟨fun j => (e (.inl j),n j),fun _ _ h => Sum.inl_injective (e.injective (congrArg Prod.fst h))⟩

theorem receiveCyclicEntry_valid {I : Type u} {n : I → ℕ} {b : Cardinal.{u}} (x : CyclicCoefficients n)
    (e : I ⊕ CyclicLexeme.{u} ↪ Slot b) (i : Fin (Fintype.card x.support)) :
    receiveCyclicEntry (fun c => e (.inr c)) (fun k => e (cyclicWord x i.val k)) =
      some (e (.inl (cyclicSupportItem x i).val),n (cyclicSupportItem x i).val,
        integerCoefficient (x (cyclicSupportItem x i).val)) := by
  let j := (cyclicSupportItem x i).val
  let m (c : CyclicLexeme.{u}) := e (.inr c)
  have h := cyclicWord_complete x i.val i.isLt
  have h₀ : e (cyclicWord x i.val 0) = e (.inl j) := congrArg e h.1
  have h₁ : e (cyclicWord x i.val 1) = m (cyclicOrderLexeme (n j)) := congrArg e h.2.1
  have h₂ : e (cyclicWord x i.val 2) = m (cyclicIntLexeme (integerCoefficient (x j))) := congrArg e h.2.2
  have hi : e (.inl j) ∉ Set.range m := by
    rintro ⟨c,hc⟩
    exact Sum.inr_ne_inl (e.injective hc)
  have hm : Function.Injective m := fun _ _ h => Sum.inr_injective (e.injective h)
  change receiveCyclicEntry m (fun k => e (cyclicWord x i.val k)) = _
  unfold receiveCyclicEntry
  simp only [h₀,h₁,h₂]
  have hValid : e (.inl j) ∉ Set.range m ∧ m (cyclicOrderLexeme (n j)) ∈ Set.range m ∧
      m (cyclicIntLexeme (integerCoefficient (x j))) ∈ Set.range m :=
    ⟨hi,⟨_,rfl⟩,⟨_,rfl⟩⟩
  rw [ite_eq_left hValid]
  have hInv := Function.leftInverse_invFun hm
  rw [hInv (cyclicOrderLexeme (n j)),hInv (cyclicIntLexeme (integerCoefficient (x j)))]
  rfl

theorem receiveCyclicWord_correct {I : Type u} {n : I → ℕ} {b : Cardinal.{u}} (x : CyclicCoefficients n)
    (e : I ⊕ CyclicLexeme.{u} ↪ Slot b) :
    receiveCyclicWord (fun c => e (.inr c)) (fun i k => e (cyclicWord x i k)) =
      cyclicReindex (labelCyclicBasis n e) (n:=n) (m:=Prod.snd) (fun _ => rfl) x := by
  let N := Fintype.card x.support
  have h : ∃ j, e (cyclicWord x j 0) = e (.inr cyclicEnd) :=
    ⟨N,congrArg e (cyclicWord_stop x)⟩
  have hN : Nat.find h = N := by
    refine le_antisymm (Nat.find_min' h (congrArg e (cyclicWord_stop x))) ?_
    apply Nat.le_of_not_lt
    intro hr
    have hc := (cyclicWord_complete x _ hr).1
    exact Sum.inl_ne_inr (hc.symm.trans (e.injective (Nat.find_spec h)))
  unfold receiveCyclicWord
  rw [dite_eq_left h,hN]
  unfold receiveCyclicWordN
  have hValid (i : Fin N) : receiveCyclicEntry (fun c => e (.inr c))
      (fun k => e (cyclicWord x i.val k)) ≠ none := by
    rw [receiveCyclicEntry_valid]
    exact Option.some_ne_none _
  rw [ite_eq_left hValid]
  conv_rhs => rw [← cyclicSupport_expansion n x]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [receiveCyclicEntry_valid,map_zsmul]
  have hi := cyclicReindex_one (labelCyclicBasis n e) (n:=n) (m:=Prod.snd) (fun _ => rfl)
    (cyclicSupportItem x i).val
  exact congrArg (fun w : CyclicUniformBank b =>
    integerCoefficient (x (cyclicSupportItem x i).val) • w) hi.symm

#print axioms receiveCyclicWord_correct
end
end IU.Root.Ch17.JointGroups
