module
public import JointGroupsSmallDivisibleExact
public import UniformArrayWeakExact

@[expose] public section
open scoped Cardinal BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev DivisibleLetter := ULift.{u} RationalDivisibleAtom

def coefficientAddress {a : Cardinal.{u}} (x : SmallDivisible a)
    (i : Fin (Fintype.card x.support)) : x.support :=
  (Fintype.equivFin x.support).symm i

def coefficientStream {a : Cardinal.{u}} (x : SmallDivisible a) (k : ℕ × Bool) :
    Slot a ⊕ DivisibleLetter.{u} :=
  if hk : k.1 < Fintype.card x.support then
    let j := coefficientAddress x ⟨k.1,hk⟩
    if k.2 then Sum.inr (x j.val) else Sum.inl j.val
  else Sum.inr 0

def decodeCoefficientN {b : Cardinal.{u}} (marker : DivisibleLetter.{u} → Slot b)
    (p : ℕ × Bool → Slot b) (n : ℕ) : SmallDivisible b :=
  if ∀ j : Fin n, p (j.val,true) ∈ Set.range marker ∧ p (j.val,false) ∉ Set.range marker then
    ∑ j : Fin n, Finsupp.single (p (j.val,false)) (Function.invFun marker (p (j.val,true)))
  else 0

def decodeCoefficientStream {b : Cardinal.{u}} (marker : DivisibleLetter.{u} → Slot b)
    (p : ℕ × Bool → Slot b) : SmallDivisible b :=
  if hs : ∃ n, p (n,true) = marker 0 then decodeCoefficientN marker p (Nat.find hs) else 0

theorem coefficientStream_atom {a : Cardinal.{u}} (x : SmallDivisible a) (k : ℕ)
    (hk : k < Fintype.card x.support) :
    coefficientStream x (k,true) = Sum.inr (x (coefficientAddress x ⟨k,hk⟩).val) := by
  rw [coefficientStream,dite_eq_left hk]
  rfl

theorem coefficientStream_idx {a : Cardinal.{u}} (x : SmallDivisible a) (k : ℕ)
    (hk : k < Fintype.card x.support) :
    coefficientStream x (k,false) = Sum.inl (coefficientAddress x ⟨k,hk⟩).val := by
  rw [coefficientStream,dite_eq_left hk]
  rfl

theorem coefficientStream_stop {a : Cardinal.{u}} (x : SmallDivisible a) :
    coefficientStream x (Fintype.card x.support,true) = Sum.inr 0 := by simp [coefficientStream]

theorem decode_coefficientStream_correct {a b : Cardinal.{u}} (x : SmallDivisible a)
    (e : Slot a ⊕ DivisibleLetter.{u} ↪ Slot b) {p : ℕ × Bool → Slot b}
    (h : ∀ k, p k = e (coefficientStream x k)) :
    decodeCoefficientStream (fun c => e (Sum.inr c)) p =
      Finsupp.embDomain ((⟨Sum.inl,Sum.inl_injective⟩ : Slot a ↪ Slot a ⊕ DivisibleLetter.{u}).trans e) x := by
  let marker (c : DivisibleLetter.{u}) := e (Sum.inr c)
  let index : Slot a ↪ Slot b := (⟨Sum.inl,Sum.inl_injective⟩ : Slot a ↪ Slot a ⊕ DivisibleLetter.{u}).trans e
  let N := Fintype.card x.support
  have hs : ∃ n, p (n,true) = marker 0 :=
    ⟨N,(h _).trans (congrArg e (coefficientStream_stop x))⟩
  have hn : Nat.find hs = N := by
    refine le_antisymm (Nat.find_min' hs ((h _).trans (congrArg e (coefficientStream_stop x)))) ?_
    apply Nat.le_of_not_lt
    intro hlt
    have hk := Nat.find_spec hs
    rw [h,coefficientStream_atom x _ hlt] at hk
    have hz := Sum.inr_injective (e.injective hk)
    exact Finsupp.mem_support_iff.mp (coefficientAddress x ⟨_,hlt⟩).property hz
  change decodeCoefficientStream marker p = Finsupp.embDomain index x
  unfold decodeCoefficientStream
  rw [dite_eq_left hs,hn]
  have hAtom (j : Fin N) : p (j.val,true) = marker (x (coefficientAddress x j).val) :=
    (h _).trans (congrArg e (coefficientStream_atom x _ j.isLt))
  have hAddr (j : Fin N) : p (j.val,false) = index (coefficientAddress x j).val :=
    (h _).trans (congrArg e (coefficientStream_idx x _ j.isLt))
  have hValid : ∀ j : Fin N, p (j.val,true) ∈ Set.range marker ∧ p (j.val,false) ∉ Set.range marker := by
    intro j
    refine ⟨⟨_,(hAtom j).symm⟩,?_⟩
    rintro ⟨c,hc⟩
    rw [hAddr] at hc
    exact Sum.inr_ne_inl (e.injective hc)
  have hInject : Function.Injective marker := fun _ _ h => Sum.inr_injective (e.injective h)
  unfold decodeCoefficientN
  rw [ite_eq_left hValid]
  have hsum : (∑ j : Fin N, Finsupp.single (p (j.val,false)) (Function.invFun marker (p (j.val,true)))) =
      ∑ j : Fin N, Finsupp.single (index (coefficientAddress x j).val) (x (coefficientAddress x j).val) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hAddr,hAtom,Function.leftInverse_invFun hInject]
  rw [hsum]
  let part (j : x.support) := Finsupp.single (index j.val) (x j.val)
  have he := ((Fintype.equivFin x.support).symm).sum_comp part
  change (∑ j : Fin N, part ((Fintype.equivFin x.support).symm j)) = _
  rw [he,Finset.univ_eq_attach]
  have hattach := Finset.sum_attach x.support (fun j => Finsupp.single (index j) (x j))
  change (∑ j ∈ x.support.attach, Finsupp.single (index j.val) (x j.val)) = _
  rw [hattach]
  have hf : (Finsupp.embDomain.addMonoidHom index) x =
      ∑ j ∈ x.support, Finsupp.single (index j) (x j) := by
    conv_lhs => rw [← Finsupp.sum_single x]
    change (Finsupp.embDomain.addMonoidHom index) (∑ j ∈ x.support, Finsupp.single j (x j)) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact Finsupp.embDomain_single index j (x j)
  exact hf.symm
end
end IU.Root.Ch17.JointGroups
