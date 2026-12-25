import JointGroupsBoundedDecompositionExact
import JointGroupsCommonPureInjectiveExact
import IU1581G3ReplaySortedGeneratedPoolExact
import JointGroupsArbitraryCyclicStagesExact
import IU1581G3ReplaySortedWeakExact
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.Data.Finsupp.ToDFinsupp
import Mathlib.LinearAlgebra.Multilinear.Curry

set_option autoImplicit false

section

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

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem cyclicReindex_splits {I J : Type u} [DecidableEq I] [DecidableEq J] (e : I ↪ J) {n : I → ℕ} {m : J → ℕ}
    (hs : ∀ i, n i = m (e i)) :
    ∃ r : (⨁ j, IntCyclic (m j)) →+ ⨁ i, IntCyclic (n i),
      Function.LeftInverse r (cyclicReindex e hs) := by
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
  exact ⟨back,hInv⟩


abbrev CyclicUniformBank (b : Cardinal.{u}) :=
  ⨁ i : b.ord.ToType × ℕ, IntCyclic i.2

abbrev CommonSequenceGroup (b : Cardinal.{u}) := SequenceQuotient (CyclicUniformBank b)

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev CyclicCoefficients {I : Type u} (n : I → ℕ) := ⨁ i, IntCyclic (n i)

def integerCoefficient {n : ℕ} (x : IntCyclic n) : ℤ :=
  (QuotientAddGroup.mk'_surjective _ x).choose

theorem integerCoefficient_coe {n : ℕ} (x : IntCyclic n) : (integerCoefficient x : IntCyclic n) = x :=
  (QuotientAddGroup.mk'_surjective _ x).choose_spec

theorem integerCoefficient_smul_cover {n : ℕ} (x : IntCyclic n) :
    integerCoefficient x • intCyclicOne n = x :=
  (intCyclicCoe_as_zsmul (integerCoefficient x)).symm.trans (integerCoefficient_coe x)

def cyclicSupportItem {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n)
    (j : Fin (Fintype.card x.support)) : x.support :=
  (Fintype.equivFin x.support).symm j

theorem cyclicSupport_expansion {I : Type u} (n : I → ℕ) (x : CyclicCoefficients n) :
    (∑ j : Fin (Fintype.card x.support), integerCoefficient (x (cyclicSupportItem x j).val) •
      DirectSum.of (fun i : I => IntCyclic (n i)) (cyclicSupportItem x j).val
        (intCyclicOne (n (cyclicSupportItem x j).val))) = x := by
  let E := (Fintype.equivFin x.support).symm
  let T (j : x.support) := integerCoefficient (x j.val) •
    DirectSum.of (fun i : I => IntCyclic (n i)) j.val (intCyclicOne (n j.val))
  change (∑ j, T (E j)) = x
  rw [E.sum_comp T,Finset.univ_eq_attach]
  have ha : (∑ j ∈ x.support.attach, T j) =
      ∑ j ∈ x.support, integerCoefficient (x j) •
        DirectSum.of (fun i : I => IntCyclic (n i)) j (intCyclicOne (n j)) :=
    Finset.sum_attach x.support (fun j => integerCoefficient (x j) •
      DirectSum.of (fun i : I => IntCyclic (n i)) j (intCyclicOne (n j)))
  rw [ha]
  have hm : (∑ j ∈ x.support, integerCoefficient (x j) •
      DirectSum.of (fun i : I => IntCyclic (n i)) j (intCyclicOne (n j))) =
      ∑ j ∈ x.support, DFinsupp.single j (x j) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← map_zsmul,integerCoefficient_smul_cover]
    rfl
  rw [hm]
  exact DFinsupp.sum_single

abbrev CyclicLexeme := ULift.{u} (Option (ℕ ⊕ ℤ))

def cyclicEnd : CyclicLexeme.{u} := ⟨none⟩
def cyclicOrderLexeme (n : ℕ) : CyclicLexeme.{u} := ⟨some (Sum.inl n)⟩
def cyclicIntLexeme (k : ℤ) : CyclicLexeme.{u} := ⟨some (Sum.inr k)⟩

-- Three channels: the basis label, the cyclic order, and the integer coefficient.
def cyclicWord {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n)
    (j : ℕ) (k : Fin 3) : I ⊕ CyclicLexeme.{u} :=
  if hj : j < Fintype.card x.support then
    let i := (cyclicSupportItem x ⟨j,hj⟩).val
    if k = 0 then .inl i else if k = 1 then .inr (cyclicOrderLexeme (n i))
      else .inr (cyclicIntLexeme (integerCoefficient (x i)))
  else .inr cyclicEnd

theorem cyclicWord_complete {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n) (j : ℕ)
    (hj : j < Fintype.card x.support) :
    let i := (cyclicSupportItem x ⟨j,hj⟩).val
    cyclicWord x j 0 = .inl i ∧ cyclicWord x j 1 = .inr (cyclicOrderLexeme (n i)) ∧
      cyclicWord x j 2 = .inr (cyclicIntLexeme (integerCoefficient (x i))) := by
  dsimp only
  simp only [cyclicWord,dite_eq_left hj,ite_true,
    ite_eq_right (show (1 : Fin 3) ≠ 0 by omega),ite_eq_right (show (2 : Fin 3) ≠ 0 by omega),
    ite_eq_right (show (2 : Fin 3) ≠ 1 by omega),and_self]

theorem cyclicWord_stop {I : Type u} {n : I → ℕ} (x : CyclicCoefficients n) :
    cyclicWord x (Fintype.card x.support) 0 = .inr cyclicEnd := by simp [cyclicWord]

end
end IU.Root.Ch17.JointGroups

end

section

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

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem receiveCyclicWord_empty {b : Cardinal.{u}} (marker : CyclicLexeme.{u} → Slot b) :
    receiveCyclicWord marker (fun _ _ => marker cyclicEnd) = 0 := by
  have h : ∃ i : ℕ, (fun _ => marker cyclicEnd) i = marker cyclicEnd := ⟨0,rfl⟩
  have hN : Nat.find h = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' h rfl)
  unfold receiveCyclicWord
  rw [dite_eq_left h,hN]
  simp [receiveCyclicWordN]

section MovingStage
variable {A : Type u} [AddCommGroup A] {a b : Cardinal.{u}} {S : AdditiveStages A}
variable (Q : StageCyclicPresentation A S a)

abbrev StageCyclicLetter := (Σ m : ℕ, Q.I m) ⊕ CyclicLexeme.{u}

def selectStageCyclicLetter (m : ℕ) : Q.I m ⊕ CyclicLexeme.{u} ↪ StageCyclicLetter Q :=
  ⟨Sum.map (fun i => ⟨m,i⟩) id,fun x y h => by
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inl_injective h)).2)
      | inr c => contradiction
    | inr c =>
      cases y with
      | inl j => contradiction
      | inr d => exact congrArg Sum.inr (Sum.inr_injective h)⟩

def codedStageWord (x : A) (m j : ℕ) (k : Fin 3) : StageCyclicLetter Q :=
  if h : x ∈ S.level m then
    selectStageCyclicLetter Q m (cyclicWord ((Q.iso m).symm ⟨x,h⟩) j k)
  else .inr cyclicEnd

def namedStageReindex (e : StageCyclicLetter Q ↪ Slot b) (m : ℕ) :
    S.level m →+ CyclicUniformBank b :=
  (cyclicReindex (labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e))
    (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl)).comp (Q.iso m).symm.toAddMonoidHom

theorem namedStageReindex_splits (e : StageCyclicLetter Q ↪ Slot b) (m : ℕ) :
    ∃ r : CyclicUniformBank b →+ S.level m, Function.LeftInverse r (namedStageReindex Q e m) := by
  obtain ⟨r,hr⟩ := cyclicReindex_splits (labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e))
    (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl)
  refine ⟨(Q.iso m).toAddMonoidHom.comp r,fun x => ?_⟩
  change Q.iso m (r (cyclicReindex (labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e))
    (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl) ((Q.iso m).symm x))) = x
  rw [hr,(Q.iso m).apply_symm_apply]

theorem namedStageReindex_on_gen (e : StageCyclicLetter Q ↪ Slot b) (m : ℕ) (i : Q.I m) :
    namedStageReindex Q e m (Q.gen m i) =
      DirectSum.of (fun j : Slot b × ℕ => IntCyclic j.2) (e (.inl ⟨m,i⟩),Q.ord m i)
        (intCyclicOne (Q.ord m i)) := by
  let E := labelCyclicBasis (Q.ord m) ((selectStageCyclicLetter Q m).trans e)
  change cyclicReindex E (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl)
    ((Q.iso m).symm (Q.iso m (DirectSum.of (fun i => IntCyclic (Q.ord m i)) i
        (intCyclicOne (Q.ord m i))))) = _
  rw [(Q.iso m).symm_apply_apply]
  exact cyclicReindex_one E (n:=Q.ord m) (m:=Prod.snd) (fun _ => rfl) i

theorem codedStageWord_receives (e : StageCyclicLetter Q ↪ Slot b) (x : A) (m : ℕ) :
    receiveCyclicWord (fun c => e (.inr c)) (fun j k => e (codedStageWord Q x m j k)) =
      S.threadValue (namedStageReindex Q e) x m := by
  by_cases hx : x ∈ S.level m
  · rw [S.threadValue_in _ x m hx]
    have hEq : (fun j k => e (codedStageWord Q x m j k)) =
        fun j k => ((selectStageCyclicLetter Q m).trans e)
          (cyclicWord ((Q.iso m).symm ⟨x,hx⟩) j k) := by
      funext j k
      rw [codedStageWord,dite_eq_left hx]
      rfl
    rw [hEq]
    exact receiveCyclicWord_correct _ ((selectStageCyclicLetter Q m).trans e)
  · have hue : (fun j k => e (codedStageWord Q x m j k)) = fun _ _ => e (.inr cyclicEnd) := by
      funext j k
      rw [codedStageWord,dite_eq_right hx]
    rw [hue,receiveCyclicWord_empty]
    unfold AdditiveStages.threadValue
    rw [dite_eq_right hx]

theorem sequence_read_cyclic_words (e : StageCyclicLetter Q ↪ Slot b) (x : A)
    (p : ℕ → ℕ → Fin 3 → Slot b) (hp : ∀ m j k, p m j k = e (codedStageWord Q x m j k)) :
    sequenceMk (fun m => receiveCyclicWord (fun c => e (.inr c)) (p m)) =
      S.seqEmbedding (namedStageReindex Q e) x := by
  apply congrArg sequenceMk
  funext m
  rw [show p m = (fun j k => e (codedStageWord Q x m j k)) from funext (fun j => funext (hp m j))]
  exact codedStageWord_receives Q e x m
end MovingStage

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section GuestTags
variable {A : Type u} [AddCommGroup A] {S : AdditiveStages A} {a : Cardinal.{u}} (Q : StageCyclicPresentation A S a)

abbrev StageName := Σ n : ℕ, Q.I n

def stageNameSlot (ha : ℵ₀ ≤ a) : StageName Q ↪ Slot a :=
  let E : StageName Q ↪ Slot a × ℕ :=
    ⟨fun x => (toOrdinalSlots (Q.small x.1) x.2,x.1),fun x y h => by
      cases x with
      | mk n i =>
        cases y with
        | mk m j =>
          have hm : n = m := congrArg Prod.snd h
          subst m
          have hi : i = j := (toOrdinalSlots (Q.small n)).injective (congrArg Prod.fst h)
          subst j
          rfl⟩
  E.trans (toOrdinalSlots (by
    rw [Cardinal.mk_prod,Cardinal.mk_ord_toType,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
    exact (mul_le_mul' le_rfl ha).trans_eq (Cardinal.mul_eq_self ha)))
end GuestTags

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

abbrev WordOpIndex (P : SortedOperationSignature.{u}) :=
  (P.Sym × ℕ × ℕ × ℕ × Fin 3) ⊕ (P.sorts × ℕ × ℕ × Fin 3)

instance wordOpIndex_Countable {P : SortedOperationSignature.{u}} [Countable P.sorts] [Countable P.Sym] :
    Countable (WordOpIndex P) := by unfold WordOpIndex; infer_instance

instance cyclicLexeme_Countable : Countable (CyclicLexeme.{u}) :=
  Countable.of_equiv (Option (ℕ ⊕ ℤ)) Equiv.ulift.symm

abbrev wordOpArity (P : SortedOperationSignature.{u}) : WordOpIndex P → ℕ
  | .inl g => P.arity g.1
  | .inr _ => 1

def wordOpInput (P : SortedOperationSignature.{u}) :
    (z : WordOpIndex P) → Fin (wordOpArity P z) → P.sorts
  | .inl g,i => P.input g.1 i
  | .inr g,_ => g.1

abbrev wordExpansionSig (P : SortedOperationSignature.{u}) : SortedOperationSignature.{u} :=
  ⟨P.sorts,WordOpIndex P,wordOpArity P,
    fun z => by cases z with | inl g => exact P.positive g.1 | inr _ => exact Nat.one_pos,
    wordOpInput P,fun z => z.elim (fun g => P.output g.1) Prod.fst⟩

abbrev multiplyWordOp {P : SortedOperationSignature.{u}} (f : P.Sym) (n m j : ℕ) (k : Fin 3) : WordOpIndex P :=
  .inl (f,n,m,j,k)

abbrev pointWordOp {P : SortedOperationSignature.{u}} (s : P.sorts) (m j : ℕ) (k : Fin 3) : WordOpIndex P :=
  .inr (s,m,j,k)

section Translate
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordGuestAddGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)

abbrev SortedWordLetter (s : P.sorts) := StageCyclicLetter (Q s) ⊕ (A.carrier s).verts

def sortGenWord (f : P.Sym) (n : ℕ) (j : ∀ i, (Q (P.input f i)).I n) :
    ∀ i, SortedWordLetter A Q (P.input f i) := fun i => .inl (.inl ⟨n,j i⟩)

theorem sortGenWord_injective (f : P.Sym) (n : ℕ) : Function.Injective (sortGenWord A Q f n) := by
  intro x y h
  funext i
  exact eq_of_heq ((Sigma.mk.inj_iff.mp (Sum.inl_injective
    (Sum.inl_injective (congrFun h i)))).2)

def wordGuestOperation :
    ∀ f : (wordExpansionSig P).Sym, (∀ i, SortedWordLetter A Q ((wordExpansionSig P).input f i)) →
      SortedWordLetter A Q ((wordExpansionSig P).output f)
  | .inl (f,n,m,j,k),x =>
      if h : ∃ v, sortGenWord A Q f n v = x then
        .inl (codedStageWord (Q (P.output f)) (A.operate f
          (fun i => ((Q (P.input f i)).gen n (h.choose i)).val)) m j k)
      else .inl (.inr cyclicEnd)
  | .inr (s,m,j,k),x =>
      match x (show Fin 1 from 0) with
      | .inr y => .inl (codedStageWord (Q s) y m j k)
      | .inl _ => .inl (.inr cyclicEnd)

theorem wordGuestOperation_mult (f : P.Sym) (n m j : ℕ) (k : Fin 3) (v : ∀ i, (Q (P.input f i)).I n) :
    wordGuestOperation A Q (multiplyWordOp f n m j k) (sortGenWord A Q f n v) =
      .inl (codedStageWord (Q (P.output f)) (A.operate f
        (fun i => ((Q (P.input f i)).gen n (v i)).val)) m j k) := by
  have h : ∃ w, sortGenWord A Q f n w = sortGenWord A Q f n v := ⟨v,rfl⟩
  unfold multiplyWordOp
  simp only [wordGuestOperation,dite_eq_left h,sortGenWord_injective A Q f n h.choose_spec]

theorem wordGuestOperation_point (s : P.sorts) (x : (A.carrier s).verts) (m j : ℕ) (k : Fin 3) :
    wordGuestOperation A Q (pointWordOp s m j k) (fun _ => .inr x) = .inl (codedStageWord (Q s) x m j k) :=
  rfl

theorem sortedWordLetter_card (ha : ℵ₀ ≤ a) (s : P.sorts) : Cardinal.mk (SortedWordLetter A Q s) ≤ a := by
  have hN : Cardinal.mk (Σ m : ℕ, (Q s).I m) ≤ a :=
    (Cardinal.mk_le_of_injective (stageNameSlot (Q s) ha).injective).trans_eq (Cardinal.mk_ord_toType a)
  have hStage : Cardinal.mk (StageCyclicLetter (Q s)) ≤ a := by
    rw [StageCyclicLetter,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
    have hL : Cardinal.mk CyclicLexeme.{u} ≤ a := Cardinal.mk_le_aleph0.trans ha
    exact (add_le_add hN hL).trans_eq (Cardinal.add_eq_self ha)
  rw [SortedWordLetter,Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hStage (abBounded_size (A.carrier s))).trans_eq (Cardinal.add_eq_self ha)

def wordSortedGuest (ha : ℵ₀ ≤ a) : SortedSetCode (wordExpansionSig P) a :=
  normalizedSortedSet (S:=wordExpansionSig P) (fun s : P.sorts => SortedWordLetter (P:=P) A Q s) (fun _ => ⟨.inl (.inr cyclicEnd)⟩)
    (sortedWordLetter_card A Q ha) (wordGuestOperation A Q)

theorem wordSortedGuest_reads {b : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (H : SortedSetCode (wordExpansionSig P) b) (h : SortedSetReceives (wordSortedGuest A Q ha) H) :
    ∃ e : ∀ s, SortedWordLetter A Q s ↪ H.carrier s, ∀ f x,
      H.operate f (fun i => e ((wordExpansionSig P).input f i) (x i)) =
        e ((wordExpansionSig P).output f) (wordGuestOperation A Q f x) :=
  normalizedSortedSet_read (S:=wordExpansionSig P) (fun s : P.sorts => SortedWordLetter (P:=P) A Q s) _ (sortedWordLetter_card A Q ha) (wordGuestOperation A Q) H h
end Translate

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem intCyclic_countable (n : ℕ) : Countable (IntCyclic n) :=
  (QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (n : ℤ))).countable

theorem cyclicSum_card_le {I : Type u} (n : I → ℕ) {b : Cardinal.{u}}
    (hb : ℵ₀ ≤ b) (hI : Cardinal.mk I ≤ b) : Cardinal.mk (⨁ i, IntCyclic (n i)) ≤ b := by
  classical
  let f (i : I) : IntCyclic (n i) ↪ ℕ :=
    let _ := intCyclic_countable (n i)
    Classical.choice ((Cardinal.le_def _ _).mp
      (Cardinal.mk_le_aleph0.trans_eq Cardinal.mk_nat.symm))
  let g (i : I) (x : IntCyclic (n i)) : ℤ := (f i x : ℤ) - (f i 0 : ℤ)
  have hg0 (i : I) : g i 0 = 0 := by simp [g]
  have hgi (i : I) : Function.Injective (g i) := by
    intro x y h
    apply (f i).injective
    exact Int.ofNat_inj.mp (sub_left_inj.mp h)
  let E : I ↪ b.ord.ToType := Classical.choice
    ((Cardinal.le_def _ _).mp (hI.trans_eq (Cardinal.mk_ord_toType _).symm))
  have hE : Infinite b.ord.ToType :=
    Cardinal.infinite_iff.mpr ((Cardinal.mk_ord_toType b).symm ▸ hb)
  have hcard : Cardinal.mk (b.ord.ToType →₀ ℤ) = b := by
    rw [Cardinal.mk_finsupp_lift_of_infinite,Cardinal.lift_id',Cardinal.mk_ord_toType,
      Cardinal.mk_int,Cardinal.lift_aleph0,max_eq_left hb]
  exact (Cardinal.mk_le_of_injective
    ((Finsupp.embDomain_injective E).comp (finsuppEquivDFinsupp.symm.injective.comp
      ((DFinsupp.mapRange_injective g hg0).mpr hgi)))).trans_eq hcard

end
end IU.Root.Ch17.JointGroups

end

section

open scoped DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev MultiCyclicAxes {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → ℕ) (i : Fin r) :=
  ⨁ j : I i, IntCyclic (n i j)

def multicyclicGenerator {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → ℕ)
    (j : ∀ i, I i) : ∀ i, MultiCyclicAxes n i :=
  fun i => DirectSum.of (fun a : I i => IntCyclic (n i a)) (j i) (intCyclicOne (n i (j i)))

theorem multicyclicGenerator_annihilated {r : ℕ} {I : Fin r → Type u} (n : ∀ i, I i → ℕ)
    (j : ∀ i, I i) (i : Fin r) :
    (n i (j i) : ℤ) • multicyclicGenerator n j i = 0 := by
  unfold multicyclicGenerator
  rw [← map_zsmul,intCyclicOne_annihilated,map_zero]

theorem finite_multicyclic_ext {D : Type u} [AddCommGroup D] (r : ℕ)
    (I : Fin r → Type u) (n : ∀ i, I i → ℕ)
    (f g : MultilinearMap ℤ (MultiCyclicAxes n) D)
    (h : ∀ j, f (multicyclicGenerator n j) = g (multicyclicGenerator n j)) :
    f = g := by
  induction r with
  | zero =>
      apply MultilinearMap.ext
      intro m
      have E : m = multicyclicGenerator n (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [E,h]
  | succ r ih =>
      have h₀ : f.curryLeft.toAddMonoidHom = g.curryLeft.toAddMonoidHom := by
        apply cyclicSum_hom_ext (n 0)
        intro j
        apply ih (fun i => I i.succ) (fun i a => n i.succ a)
        intro k
        have he :
            Fin.cons (DirectSum.of (fun a : I 0 => IntCyclic (n 0 a)) j (intCyclicOne (n 0 j)))
                (multicyclicGenerator (fun i a => n i.succ a) k) =
              multicyclicGenerator n (Fin.cons j k) := by
          funext i
          refine Fin.cases ?_ (fun l => ?_) i
          · rfl
          · rfl
        simpa only [LinearMap.toAddMonoidHom_coe,MultilinearMap.curryLeft_apply,he] using h (Fin.cons j k)
      apply MultilinearMap.ext
      intro m
      have E := DFunLike.congr_fun (DFunLike.congr_fun h₀ (m 0)) (Fin.tail m)
      simpa only [LinearMap.toAddMonoidHom_coe,MultilinearMap.curryLeft_apply,Fin.cons_self_tail] using E

theorem finite_multicyclic_extend {D : Type u} [AddCommGroup D] (r : ℕ)
    (I : Fin r → Type u) (n : ∀ i, I i → ℕ) (d : (∀ i, I i) → D)
    (hd : ∀ j i, (n i (j i) : ℤ) • d j = 0) :
    ∃ f : MultilinearMap ℤ (MultiCyclicAxes n) D,
      ∀ j, f (multicyclicGenerator n j) = d j := by
  induction r with
  | zero =>
      refine ⟨MultilinearMap.mk' (fun _ => d (fun i => Fin.elim0 i))
        (fun _ i => Fin.elim0 i) (fun _ i => Fin.elim0 i),fun j => ?_⟩
      have E : j = (fun i => Fin.elim0 i) := by
        funext i
        exact Fin.elim0 i
      rw [E]
      rfl
  | succ r ih =>
      have ht (j : I 0) : ∃ f : MultilinearMap ℤ (MultiCyclicAxes (fun i a => n i.succ a)) D,
          ∀ k, f (multicyclicGenerator (fun i a => n i.succ a) k) = d (Fin.cons j k) := by
        refine ih (fun i => I i.succ) (fun i a => n i.succ a) (fun k => d (Fin.cons j k)) ?_
        intro a i
        simpa only [Fin.cons_succ] using hd (Fin.cons j a) i.succ
      choose f hf using ht
      have hk (j : I 0) : (n 0 j : ℤ) • f j = 0 := by
        apply finite_multicyclic_ext r (fun i => I i.succ) (fun i a => n i.succ a)
        intro a
        change (n 0 j : ℤ) • f j (multicyclicGenerator (fun i a => n i.succ a) a) = 0
        rw [hf]
        simpa only [Fin.cons_zero] using hd (Fin.cons j a) 0
      let t := DirectSum.toAddMonoid (fun j : I 0 => cyclicLinear (f j) (hk j))
      refine ⟨t.toIntLinearMap.uncurryLeft,fun j => ?_⟩
      rw [LinearMap.uncurryLeft_apply,AddMonoidHom.coe_toIntLinearMap]
      have htail : Fin.tail (multicyclicGenerator n j) =
          multicyclicGenerator (fun i a => n i.succ a) (Fin.tail j) := rfl
      rw [htail]
      change t (DirectSum.of (fun a : I 0 => IntCyclic (n 0 a)) (j 0) (intCyclicOne (n 0 (j 0))))
        (multicyclicGenerator (fun i a => n i.succ a) (Fin.tail j)) = d j
      unfold t
      rw [DirectSum.toAddMonoid_of,cyclicLinear_one,hf,Fin.cons_self_tail]

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

abbrev FreeSortedCarrier (I : Type u) := ⨁ _ : I, IntCyclic 0

theorem intCyclicOne_zero_nonzero : intCyclicOne 0 ≠ 0 := by
  intro h
  have h0 := (QuotientAddGroup.eq_zero_iff (1 : ℤ)).mp h
  obtain ⟨z,hz⟩ := AddSubgroup.mem_zmultiples_iff.mp h0
  simp at hz

def freeSortedUnit {I : Type u} (x : I) : FreeSortedCarrier I :=
  DirectSum.of (fun _ : I => IntCyclic 0) x (intCyclicOne 0)

theorem freeSortedUnit_injective {I : Type u} : Function.Injective (@freeSortedUnit I) := by
  intro x y h
  by_contra hne
  have h0 := congrArg (fun w : FreeSortedCarrier I => w x) h
  unfold freeSortedUnit at h0
  rw [DirectSum.of_eq_same,DirectSum.of_eq_of_ne y x _ hne] at h0
  exact intCyclicOne_zero_nonzero h0

theorem freeSortedCarrier_card {I : Type u} {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (h : Cardinal.mk I ≤ a) :
    Cardinal.mk (FreeSortedCarrier I) ≤ a := cyclicSum_card_le _ ha h

section FreeOperations
variable {S : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedSetCode S a)
variable (ha : ℵ₀ ≤ a)

include ha in
theorem freeSort_size (s : S.sorts) : Cardinal.mk (FreeSortedCarrier (A.carrier s)) ≤ a :=
  freeSortedCarrier_card ha ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))

theorem freeSort_extension (f : S.Sym) :
    ∃ t : MultilinearMap ℤ (fun i => FreeSortedCarrier (A.carrier (S.input f i)))
        (FreeSortedCarrier (A.carrier (S.output f))),
      ∀ x, t (fun i => freeSortedUnit (x i)) = freeSortedUnit (A.operate f x) := by
  obtain ⟨g,hg⟩ := finite_multicyclic_extend (S.arity f) (fun i => A.carrier (S.input f i))
    (fun _ _ => 0) (fun x => freeSortedUnit (A.operate f x)) (fun _ _ => zero_zsmul _)
  exact ⟨g,hg⟩

def freeSortedAddCode : SortedAddCode S a :=
  letI : ∀ s, AddCommGroup (normalAnyAb (freeSort_size A ha s)).verts :=
    fun s => (normalAnyAb (freeSort_size A ha s)).agroup
  ⟨fun s => normalAnyAb (freeSort_size A ha s),fun f =>
    (normLinear (freeSort_size A ha (S.output f))).toLinearMap.compMultilinearMap
      ((freeSort_extension A f).choose.compLinearMap (fun i =>
        (normLinear (freeSort_size A ha (S.input f i))).symm.toLinearMap))⟩

theorem freeSortedAddCode_decodes {b : Cardinal.{u}} (H : SortedAddCode S b)
    (h : SortedOrdinaryReceives (freeSortedAddCode A ha) H) :
    SortedSetReceives A H.forget := by
  let : ∀ s, AddCommGroup (H.carrier s).verts := fun s => (H.carrier s).agroup
  let : ∀ s, AddCommGroup ((freeSortedAddCode A ha).carrier s).verts :=
    fun s => ((freeSortedAddCode A ha).carrier s).agroup
  let : ∀ s, AddCommGroup (normalAnyAb (freeSort_size A ha s)).verts :=
    fun s => (normalAnyAb (freeSort_size A ha s)).agroup
  obtain ⟨e,he,hm⟩ := h
  let l (s : S.sorts) (x : A.carrier s) := e s (normLinear (freeSort_size A ha s) (freeSortedUnit x))
  refine ⟨fun s => ⟨l s,(he s).comp ((normLinear (freeSort_size A ha s)).injective.comp
    freeSortedUnit_injective)⟩,fun f x => ?_⟩
  have hx := hm f (fun i => normLinear (freeSort_size A ha (S.input f i)) (freeSortedUnit (x i)))
  change H.operate f (fun i => l (S.input f i) (x i)) =
    e (S.output f) (normLinear (freeSort_size A ha (S.output f)) ((freeSort_extension A f).choose
      (fun i => (normLinear (freeSort_size A ha (S.input f i))).symm
        ((normLinear (freeSort_size A ha (S.input f i))) (freeSortedUnit (x i)))))) at hx
  simp only [LinearEquiv.symm_apply_apply,(freeSort_extension A f).choose_spec] at hx
  exact hx
end FreeOperations

theorem sorted_set_le_sorted_pure {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (q : Cardinal.{u}) :
    SortedPureCover S a b q → SortedSetCover S a b q :=
  cofinalAt_of_coding (fun A => freeSortedAddCode A ha) SortedAddCode.forget
    (fun A H h => freeSortedAddCode_decodes A ha H h.toOrdinary) q

theorem sorted_set_le_sorted_ordinary {S : SortedOperationSignature.{u}} {a b : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (q : Cardinal.{u}) :
    SortedOrdinaryCover S a b q → SortedSetCover S a b q :=
  cofinalAt_of_coding (fun A => freeSortedAddCode A ha) SortedAddCode.forget
    (fun A H => freeSortedAddCode_decodes A ha H) q

end
end IU.Root.Ch17.JointGroups

end

section

open scoped DirectSum BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section StageTensor
variable {r : ℕ} {A : Fin r → Type u} {D : Type u} [∀ i, AddCommGroup (A i)] [AddCommGroup D]
variable (S : ∀ i, AdditiveStages (A i))

abbrev StageMulti := ∀ k, MultilinearMap ℤ (fun i => (S i).level k) D

theorem stage_tuple_eventual (x : ∀ i, A i) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ i, x i ∈ (S i).level k := by
  exact finite_eventual_bound _ (fun i => by
    obtain ⟨n,hn⟩ := (S i).covers (x i)
    exact ⟨n,fun k hk => (S i).mono hk hn⟩)

def stageTuple {k : ℕ} (x : ∀ i, A i) (h : ∀ i, x i ∈ (S i).level k) :
    ∀ i, (S i).level k := fun i => ⟨x i,h i⟩

def evaluateStageTuple (t : StageMulti (D:=D) S) (x : ∀ i, A i) (k : ℕ) : D :=
  if h : ∀ i, x i ∈ (S i).level k then t k (stageTuple S x h) else 0

theorem evaluateStageTuple_in (t : StageMulti (D:=D) S) (x : ∀ i, A i) (k : ℕ)
    (hx : ∀ i, x i ∈ (S i).level k) :
    evaluateStageTuple S t x k = t k (stageTuple S x hx) :=
  dite_eq_left hx

theorem evaluateStageUpdate (t : StageMulti (D:=D) S) (x : ∀ i, A i) (k : ℕ)
    (hx : ∀ i, x i ∈ (S i).level k) (i : Fin r) (z : A i) (hz : z ∈ (S i).level k) :
    evaluateStageTuple S t (Function.update x i z) k =
      t k (Function.update (stageTuple S x hx) i ⟨z,hz⟩) := by
  have h (j : Fin r) : Function.update x i z j ∈ (S j).level k := by
    by_cases he : j = i
    · subst j
      simpa only [Function.update_self] using hz
    · simpa only [Function.update_of_ne he] using hx j
  rw [evaluateStageTuple_in S t _ k h]
  congr 1
  funext j
  apply Subtype.ext
  by_cases he : j = i
  · subst j
    simp only [stageTuple,Function.update_self]
  · simp only [stageTuple,Function.update_of_ne he]

def gluedStageMulti (t : StageMulti (D:=D) S) : MultilinearMap ℤ A (SequenceQuotient D) :=
  MultilinearMap.mk' (fun x => sequenceMk (evaluateStageTuple S t x))
    (fun x i a b => by
      rw [← map_add,sequenceMk_eq_iff]
      obtain ⟨N,hN⟩ := stage_tuple_eventual S x
      obtain ⟨n,hn⟩ := (S i).covers a
      obtain ⟨m,hm⟩ := (S i).covers b
      refine ⟨max (max N n) m,fun k hk => ?_⟩
      have hx := hN k ((le_max_left N n).trans ((le_max_left _ _).trans hk))
      have ha := (S i).mono ((le_max_right N n).trans ((le_max_left _ _).trans hk)) hn
      have hb := (S i).mono ((le_max_right _ _).trans hk) hm
      change evaluateStageTuple S t (Function.update x i (a+b)) k =
        evaluateStageTuple S t (Function.update x i a) k +
        evaluateStageTuple S t (Function.update x i b) k
      rw [evaluateStageUpdate S t x k hx i (a+b) ((S i).level k |>.add_mem ha hb),
        evaluateStageUpdate S t x k hx i a ha,evaluateStageUpdate S t x k hx i b hb]
      exact (t k).map_update_add (stageTuple S x hx) i ⟨a,ha⟩ ⟨b,hb⟩)
    (fun x i z a => by
      rw [← map_zsmul,sequenceMk_eq_iff]
      obtain ⟨N,hN⟩ := stage_tuple_eventual S x
      obtain ⟨n,hn⟩ := (S i).covers a
      refine ⟨max N n,fun k hk => ?_⟩
      have hx := hN k ((le_max_left N n).trans hk)
      have ha := (S i).mono ((le_max_right N n).trans hk) hn
      change evaluateStageTuple S t (Function.update x i (z • a)) k =
        z • evaluateStageTuple S t (Function.update x i a) k
      rw [evaluateStageUpdate S t x k hx i (z • a) ((S i).level k |>.zsmul_mem ha z),
        evaluateStageUpdate S t x k hx i a ha]
      exact (t k).map_update_smul (stageTuple S x hx) i z ⟨a,ha⟩)

theorem gluedStageMulti_on (t : StageMulti (D:=D) S) (x : ∀ i, A i) :
    gluedStageMulti S t x = sequenceMk (evaluateStageTuple S t x) := rfl

end StageTensor

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section SequenceMulti
variable {r : ℕ} {A : Fin r → Type u} {D : Type u} [∀ i, AddCommGroup (A i)] [AddCommGroup D]
variable (t : ℕ → MultilinearMap ℤ A D)

def multiSequenceValue (x : ∀ i, SequenceQuotient (A i)) : SequenceQuotient D :=
  sequenceMk (fun k => t k (fun i => (sequenceMk_surjective (x i)).choose k))

theorem multiSequenceValue_on (x : ∀ i, ℕ → A i) :
    multiSequenceValue t (fun i => sequenceMk (x i)) = sequenceMk (fun k => t k (fun i => x i k)) := by
  let y (i : Fin r) := (sequenceMk_surjective (sequenceMk (x i))).choose
  have h (i : Fin r) : sequenceMk (y i) = sequenceMk (x i) :=
    (sequenceMk_surjective (sequenceMk (x i))).choose_spec
  obtain ⟨N,hN⟩ := finite_eventual_bound _ (fun i => (sequenceMk_eq_iff _ _).mp (h i))
  apply (sequenceMk_eq_iff _ _).mpr
  exact ⟨N,fun k hk => congrArg (t k) (funext (hN k hk))⟩

theorem sequenceMk_update_multi (x : ∀ i, ℕ → A i) (i : Fin r) (a : ℕ → A i) :
    (fun j => sequenceMk (Function.update x i a j)) =
      Function.update (fun j => sequenceMk (x j)) i (sequenceMk a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

omit [∀ i, AddCommGroup (A i)] in
theorem sequence_update_eval (x : ∀ i, ℕ → A i) (i : Fin r) (a : ℕ → A i) (k : ℕ) :
    (fun j => Function.update x i a j k) =
      Function.update (fun j => x j k) i (a k) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

def sequenceMultilinear : MultilinearMap ℤ (fun i => SequenceQuotient (A i)) (SequenceQuotient D) :=
  MultilinearMap.mk' (multiSequenceValue t)
    (fun x i a b => by
      choose y hy using fun i => sequenceMk_surjective (x i)
      obtain ⟨a',ha⟩ := sequenceMk_surjective a
      obtain ⟨b',hb⟩ := sequenceMk_surjective b
      have he : (fun j => sequenceMk (y j)) = x := funext hy
      rw [← he,← ha,← hb,← map_add,← sequenceMk_update_multi,← sequenceMk_update_multi,
        ← sequenceMk_update_multi,multiSequenceValue_on,multiSequenceValue_on,multiSequenceValue_on,
        ← map_add]
      congr 1
      funext k
      simp only [Pi.add_apply,sequence_update_eval]
      exact (t k).map_update_add (fun j => y j k) i (a' k) (b' k))
    (fun x i n a => by
      choose y hy using fun i => sequenceMk_surjective (x i)
      obtain ⟨a',ha⟩ := sequenceMk_surjective a
      have he : (fun j => sequenceMk (y j)) = x := funext hy
      rw [← he,← ha,← map_zsmul,← sequenceMk_update_multi,← sequenceMk_update_multi,
        multiSequenceValue_on,multiSequenceValue_on,← map_zsmul]
      congr 1
      funext k
      simp only [Pi.smul_apply,sequence_update_eval]
      exact (t k).map_update_smul (fun j => y j k) i n (a' k))

theorem sequenceMultilinear_on (x : ∀ i, ℕ → A i) :
    sequenceMultilinear t (fun i => sequenceMk (x i)) =
      sequenceMk (fun k => t k (fun i => x i k)) :=
  multiSequenceValue_on t x
end SequenceMulti

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section CommonNames
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (A : SortedAddCode P a)
local instance sameSigRawSourceGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {L : Type u} [AddCommGroup L]
variable (S : ∀ s, AdditiveStages (A.carrier s).verts)
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
variable (e : ∀ s n, (S s).level n →+ L)

def commonName (s : P.sorts) : (A.carrier s).verts →ₗ[ℤ] SequenceQuotient L :=
  ((S s).seqEmbedding (e s)).toIntLinearMap

def stageCommonReceiver
    (R : SequenceQuotient (SequenceQuotient L) →+ SequenceQuotient L)
    (B : (f : P.Sym) → ℕ → MultilinearMap ℤ (fun _ : Fin (P.arity f) => L) (SequenceQuotient L))
    (f : P.Sym) : MultilinearMap ℤ (fun _ : Fin (P.arity f) => SequenceQuotient L) (SequenceQuotient L) :=
  R.toIntLinearMap.compMultilinearMap (sequenceMultilinear (B f))

theorem sorted_receiver_stage {f : P.Sym} {n : ℕ}
    (B : MultilinearMap ℤ (fun _ : Fin (P.arity f) => L) (SequenceQuotient L))
    (h : ∀ j : (i : Fin (P.arity f)) → (Q (P.input f i)).I n,
      B (fun i => e (P.input f i) n ((Q (P.input f i)).gen n (j i))) =
        commonName A S e (P.output f) (A.operate f (fun i => ((Q (P.input f i)).gen n (j i)).val)))
    (x : ∀ i, (S (P.input f i)).level n) :
    B (fun i => e (P.input f i) n (x i)) =
      commonName A S e (P.output f) (A.operate f (fun i => (x i).val)) := by
  let ord (i : Fin (P.arity f)) := (Q (P.input f i)).ord n
  let u (i : Fin (P.arity f)) :=
    ((e (P.input f i) n).comp ((Q (P.input f i)).iso n).toAddMonoidHom).toIntLinearMap
  let v (i : Fin (P.arity f)) :=
    (((S (P.input f i)).level n).subtype.comp ((Q (P.input f i)).iso n).toAddMonoidHom).toIntLinearMap
  have he : B.compLinearMap u =
      (commonName A S e (P.output f)).compMultilinearMap ((A.operate f).compLinearMap v) := by
    apply finite_multicyclic_ext (P.arity f) (fun i => (Q (P.input f i)).I n) ord
    exact h
  have hm := DFunLike.congr_fun he (fun i => ((Q (P.input f i)).iso n).symm (x i))
  change B (fun i => e (P.input f i) n (((Q (P.input f i)).iso n) (((Q (P.input f i)).iso n).symm (x i)))) =
    commonName A S e (P.output f) (A.operate f
      (fun i => (((Q (P.input f i)).iso n) (((Q (P.input f i)).iso n).symm (x i))).val)) at hm
  simpa only [AddEquiv.apply_symm_apply] using hm

theorem sorted_receiver_glues
    (B : (f : P.Sym) → ℕ → MultilinearMap ℤ (fun _ : Fin (P.arity f) => L) (SequenceQuotient L))
    (h : ∀ (f : P.Sym) (n : ℕ) (j : (i : Fin (P.arity f)) → (Q (P.input f i)).I n),
      B f n (fun i => e (P.input f i) n ((Q (P.input f i)).gen n (j i))) =
        commonName A S e (P.output f) (A.operate f (fun i => ((Q (P.input f i)).gen n (j i)).val)))
    (sR : ∀ s n, ∃ p : L →+ (S s).level n, Function.LeftInverse p (e s n)) :
    (∀ s, PureAddEmbedding (commonName A S e s).toAddMonoidHom) ∧
    ∃ R : SequenceQuotient (SequenceQuotient L) →+ SequenceQuotient L,
      ∀ f x,
        stageCommonReceiver (P:=P) R B f (fun i => commonName A S e (P.input f i) (x i)) =
          commonName A S e (P.output f) (A.operate f x) := by
  obtain ⟨R,hR⟩ := sequenceQuotient_diagonal_retract L
  choose p hp using sR
  refine ⟨fun s => (S s).seqEmbedding_pure (e s) (p s) (hp s),R,fun f x => ?_⟩
  let c := commonName A S e (P.output f) (A.operate f x)
  let z (i : Fin (P.arity f)) := (S (P.input f i)).threadValue (e (P.input f i)) (x i)
  change R (sequenceMultilinear (B f) (fun i => sequenceMk (z i))) = c
  rw [sequenceMultilinear_on]
  suffices hk : sequenceMk (fun k => B f k (fun i => z i k)) =
      sequenceDiagonal (SequenceQuotient L) c by rw [hk,hR]
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := stage_tuple_eventual (fun i => S (P.input f i)) x
  refine ⟨N,fun k hk => ?_⟩
  let x' (i : Fin (P.arity f)) : (S (P.input f i)).level k := ⟨x i,hN k hk i⟩
  have he : (fun i => z i k) = fun i => e (P.input f i) k (x' i) := funext fun i =>
    (S (P.input f i)).threadValue_in (e (P.input f i)) (x i) k (hN k hk i)
  change B f k (fun i => z i k) = c
  rw [he]
  exact sorted_receiver_stage A S Q e (B f k) (h f k) x'
end CommonNames

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Reader
variable {P : SortedOperationSignature.{u}} {b : Cardinal.{u}}
    (H : SortedSetCode (wordExpansionSig P) b)
variable (marker : P.sorts → CyclicLexeme.{u} → Slot b)

def rawOutputWord (f : P.Sym) (n : ℕ) (x : ∀ i, H.carrier (P.input f i)) :
    CommonSequenceGroup b :=
  sequenceMk (fun m => receiveCyclicWord (marker (P.output f))
    (fun j k => (H.operate (multiplyWordOp f n m j k) x).val))

def rawCandidateWord (s : P.sorts) (x : H.carrier s) : CommonSequenceGroup b :=
  sequenceMk (fun m => receiveCyclicWord (marker s)
    (fun j k => (H.operate (pointWordOp s m j k) (fun _ => x)).val))

def clippedOutputWord (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ) : CommonSequenceGroup b :=
  if hx : ∀ i, (g i).1 ∈ H.carrier (P.input f i) then
    let z := rawOutputWord H marker f n (fun i => ⟨(g i).1,hx i⟩)
    if ∀ i, ((g i).2 : ℤ) • z = 0 then z else 0
  else 0

theorem clippedOutputWord_killed (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ)
    (i : Fin (P.arity f)) :
    ((g i).2 : ℤ) • clippedOutputWord H marker f n g = 0 := by
  unfold clippedOutputWord
  split_ifs with hn
  · let z := rawOutputWord H marker f n (fun i => ⟨(g i).1,hn i⟩)
    change ((g i).2 : ℤ) • (if ∀ j, ((g j).2 : ℤ) • z = 0 then z else 0) = 0
    split_ifs with h
    · exact h i
    · exact smul_zero _
  · exact smul_zero _

theorem clippedOutputWord_true (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ)
    (hx : ∀ i, (g i).1 ∈ H.carrier (P.input f i))
    (hz : ∀ i, ((g i).2 : ℤ) • rawOutputWord H marker f n (fun i => ⟨(g i).1,hx i⟩) = 0) :
    clippedOutputWord H marker f n g = rawOutputWord H marker f n (fun i => ⟨(g i).1,hx i⟩) := by
  unfold clippedOutputWord
  rw [dite_eq_left hx]
  exact ite_eq_left hz

def wordBankForm (f : P.Sym) (n : ℕ) :
    MultilinearMap ℤ (fun _ : Fin (P.arity f) => CyclicUniformBank b) (CommonSequenceGroup b) :=
  (finite_multicyclic_extend (P.arity f) (fun _ => Slot b × ℕ) (fun _ => Prod.snd)
    (clippedOutputWord H marker f n) (clippedOutputWord_killed H marker f n)).choose

theorem wordBankForm_generator (f : P.Sym) (n : ℕ) (g : Fin (P.arity f) → Slot b × ℕ) :
    wordBankForm H marker f n (multicyclicGenerator (fun _ => Prod.snd) g) =
      clippedOutputWord H marker f n g :=
  (finite_multicyclic_extend (P.arity f) (fun _ => Slot b × ℕ) (fun _ => Prod.snd)
    (clippedOutputWord H marker f n) (clippedOutputWord_killed H marker f n)).choose_spec g

def wordTargetOperation (f : P.Sym) :
    MultilinearMap ℤ (fun _ : Fin (P.arity f) => CommonSequenceGroup b) (CommonSequenceGroup b) :=
  stageCommonReceiver (P:=P) (sequenceQuotient_diagonal_retract (CyclicUniformBank b)).choose
    (wordBankForm H marker) f
end Reader

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u v
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

theorem common_bank_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) :
    Cardinal.mk (CyclicUniformBank b) ≤ b := by
  have h : Cardinal.mk (Slot b × ℕ) ≤ b := by
    rw [Cardinal.mk_prod,Cardinal.mk_ord_toType,Cardinal.mk_nat,Cardinal.lift_uzero,Cardinal.lift_aleph0]
    exact (mul_le_mul' le_rfl hb).trans_eq (Cardinal.mul_eq_self hb)
  exact cyclicSum_card_le _ hb h

theorem common_sequence_group_card {b : Cardinal.{u}} (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b) :
    Cardinal.mk (CommonSequenceGroup b) ≤ b :=
  (sequenceQuotient_card (common_bank_card hb)).trans_eq hpow

theorem directSumOf_decidableEq_independent {I : Type u} (F : I → Type v)
    [∀ i, AddCommMonoid (F i)] (d d' : DecidableEq I) (i : I) (x : F i) :
    @DirectSum.of I F inferInstance d i x = @DirectSum.of I F inferInstance d' i x :=
  congrArg (fun eq => @DirectSum.of I F inferInstance eq i x) (Subsingleton.elim d d')

section
variable {b : Cardinal.{u}} (hb : ℵ₀ ≤ b)
include hb in
theorem wordBig_bound : Cardinal.mk (CommonSequenceGroup b) ≤ b ^ ℵ₀ :=
  sequenceQuotient_card (common_bank_card hb)
end

end
end IU.Root.Ch17.JointGroups

end

section

open scoped Cardinal DirectSum Classical
universe u
namespace IU.Root.Ch17.JointGroups
open IU.Root.Packing
noncomputable section

section Received
variable {P : SortedOperationSignature.{u}} {a b : Cardinal.{u}} (A : SortedAddCode P a)
local instance wordReadAddGroup (s : P.sorts) : AddCommGroup (A.carrier s).verts := (A.carrier s).agroup
variable {S : ∀ s, AdditiveStages (A.carrier s).verts}
variable (Q : ∀ s, StageCyclicPresentation (A.carrier s).verts (S s) a)
variable (H : SortedSetCode (wordExpansionSig P) b)
variable (e : ∀ s : P.sorts, SortedWordLetter A Q s ↪ H.carrier s)

def wordReadBasis (s : P.sorts) : StageCyclicLetter (Q s) ↪ Slot b :=
  ⟨fun x => (e s (.inl x)).val,fun _ _ h => Sum.inl_injective ((e s).injective (Subtype.ext h))⟩

abbrev wordReadMarkers (s : P.sorts) (c : CyclicLexeme.{u}) : Slot b :=
  wordReadBasis A Q H e s (.inr c)

abbrev wordReadStages (s : P.sorts) (n : ℕ) :
    (S s).level n →+ CyclicUniformBank b :=
  namedStageReindex (Q s) (wordReadBasis A Q H e s) n

abbrev wordReadEmbed (s : P.sorts) :
    (A.carrier s).verts →ₗ[ℤ] CommonSequenceGroup b :=
  commonName A S (wordReadStages A Q H e) s

abbrev WordReceipt : Prop :=
  ∀ f x, H.operate f (fun i => e ((wordExpansionSig P).input f i) (x i)) =
        e ((wordExpansionSig P).output f) (wordGuestOperation A Q f x)

abbrev WordOpReceipt : Prop :=
  ∀ (f : P.Sym) (n m j : ℕ) (k : Fin 3) (x : ∀ i, SortedWordLetter A Q (P.input f i)),
    H.operate (multiplyWordOp f n m j k) (fun i => e (P.input f i) (x i)) =
      e (P.output f) (wordGuestOperation A Q (multiplyWordOp f n m j k) x)

theorem WordReceipt.multi (h : WordReceipt A Q H e) : WordOpReceipt A Q H e :=
  fun f n m j k x => h (multiplyWordOp f n m j k) x

theorem rawCandidateWord_matches (he : WordReceipt A Q H e) (s : P.sorts) (x : (A.carrier s).verts) :
    rawCandidateWord H (wordReadMarkers A Q H e) s (e s (.inr x)) = wordReadEmbed A Q H e s x := by
  apply sequence_read_cyclic_words (Q s) (wordReadBasis A Q H e s) x
  intro m j k
  have h := he (pointWordOp s m j k) (fun _ => .inr x)
  rw [wordGuestOperation_point] at h
  exact congrArg Subtype.val h

theorem rawOutputWord_matches (he : WordOpReceipt A Q H e) (f : P.Sym) (n : ℕ)
    (v : ∀ i, (Q (P.input f i)).I n) :
    rawOutputWord H (wordReadMarkers A Q H e) f n
      (fun i => e (P.input f i) (.inl (.inl ⟨n,v i⟩))) =
      wordReadEmbed A Q H e (P.output f)
        (A.operate f (fun i => ((Q (P.input f i)).gen n (v i)).val)) := by
  apply sequence_read_cyclic_words (Q (P.output f)) (wordReadBasis A Q H e (P.output f)) _
  intro m j k
  have h := he f n m j k (sortGenWord A Q f n v)
  rw [wordGuestOperation_mult] at h
  exact congrArg Subtype.val h

theorem honestOutput_killed (f : P.Sym) (n : ℕ)
    (v : ∀ i, (Q (P.input f i)).I n) (i : Fin (P.arity f)) :
    ((Q (P.input f i)).ord n (v i) : ℤ) •
      wordReadEmbed A Q H e (P.output f)
        (A.operate f (fun j => ((Q (P.input f j)).gen n (v j)).val)) = 0 := by
  let z (j : Fin (P.arity f)) := ((Q (P.input f j)).gen n (v j)).val
  let N : ℤ := (Q (P.input f i)).ord n (v i)
  have hz : N • z i = 0 := congrArg Subtype.val ((Q (P.input f i)).gen_killed n (v i))
  have h0 := (A.operate f).map_update_smul z i N (z i)
  rw [hz,(A.operate f).map_update_zero,Function.update_eq_self] at h0
  change N • wordReadEmbed A Q H e (P.output f) (A.operate f z) = 0
  rw [← map_zsmul,h0.symm,map_zero]

theorem wordBankForm_matches (he : WordOpReceipt A Q H e) (f : P.Sym) (n : ℕ)
    (v : ∀ i, (Q (P.input f i)).I n) :
    wordBankForm H (wordReadMarkers A Q H e) f n
      (fun i => wordReadStages A Q H e (P.input f i) n ((Q (P.input f i)).gen n (v i))) =
      wordReadEmbed A Q H e (P.output f) (A.operate f (fun i => ((Q (P.input f i)).gen n (v i)).val)) := by
  let g (i : Fin (P.arity f)) : Slot b × ℕ :=
    ((e (P.input f i) (.inl (.inl ⟨n,v i⟩))).val,(Q (P.input f i)).ord n (v i))
  have hGen : (fun i => wordReadStages A Q H e (P.input f i) n ((Q (P.input f i)).gen n (v i))) =
      multicyclicGenerator (fun _ => Prod.snd) g := by
    funext i
    rw [namedStageReindex_on_gen]
    unfold multicyclicGenerator
    exact directSumOf_decidableEq_independent (fun x : Slot b × ℕ => IntCyclic x.2) _ _ _ _
  rw [hGen,wordBankForm_generator]
  have hx (i : Fin (P.arity f)) : (g i).1 ∈ H.carrier (P.input f i) :=
    (e (P.input f i) (.inl (.inl ⟨n,v i⟩))).property
  have hRead : rawOutputWord H (wordReadMarkers A Q H e) f n (fun i => ⟨(g i).1,hx i⟩) = _ :=
    rawOutputWord_matches A Q H e he f n v
  have hz : ∀ i, ((g i).2 : ℤ) • rawOutputWord H (wordReadMarkers A Q H e) f n
      (fun i => ⟨(g i).1,hx i⟩) = 0 := by
    rw [hRead]
    exact honestOutput_killed A Q H e f n v
  exact (clippedOutputWord_true H (wordReadMarkers A Q H e) f n g hx hz).trans hRead

theorem wordReadEmbed_pure (s : P.sorts) : PureAddEmbedding (wordReadEmbed A Q H e s).toAddMonoidHom := by
  choose r hr using namedStageReindex_splits (Q s) (wordReadBasis A Q H e s)
  exact (S s).seqEmbedding_pure (wordReadStages A Q H e s) r hr

theorem wordTargetOperation_matches (he : WordOpReceipt A Q H e) (f : P.Sym)
    (x : ∀ i, (A.carrier (P.input f i)).verts) :
    wordTargetOperation H (wordReadMarkers A Q H e) f (fun i => wordReadEmbed A Q H e (P.input f i) (x i)) =
      wordReadEmbed A Q H e (P.output f) (A.operate f x) := by
  let L := CyclicUniformBank b
  let R := (sequenceQuotient_diagonal_retract L).choose
  let y (i : Fin (P.arity f)) := (S (P.input f i)).threadValue (wordReadStages A Q H e (P.input f i)) (x i)
  let c := wordReadEmbed A Q H e (P.output f) (A.operate f x)
  change R (sequenceMultilinear (wordBankForm H (wordReadMarkers A Q H e) f) (fun i => sequenceMk (y i))) = c
  rw [sequenceMultilinear_on]
  suffices h : sequenceMk (fun k => wordBankForm H (wordReadMarkers A Q H e) f k (fun i => y i k)) =
      sequenceDiagonal (CommonSequenceGroup b) c by
    rw [h]
    exact (sequenceQuotient_diagonal_retract L).choose_spec c
  apply (sequenceMk_eq_iff _ _).mpr
  obtain ⟨N,hN⟩ := stage_tuple_eventual (fun i => S (P.input f i)) x
  refine ⟨N,fun k hk => ?_⟩
  let z (i : Fin (P.arity f)) : (S (P.input f i)).level k := ⟨x i,hN k hk i⟩
  have hz : (fun i => y i k) = fun i => wordReadStages A Q H e (P.input f i) k (z i) := funext fun i =>
    (S (P.input f i)).threadValue_in _ (x i) k (hN k hk i)
  change wordBankForm H (wordReadMarkers A Q H e) f k (fun i => y i k) = c
  rw [hz]
  exact sorted_receiver_stage A S Q (wordReadStages A Q H e) _ (wordBankForm_matches A Q H e he f k) z
end Received

end
end IU.Root.Ch17.JointGroups

end

#print axioms IU.Root.Ch17.JointGroups.wordReadEmbed_pure
#print axioms IU.Root.Ch17.JointGroups.wordTargetOperation_matches
