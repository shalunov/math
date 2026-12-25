import Steifer.Deck
import Steifer.FiniteRead
import LNGraphs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Real

open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.Chapter8.FixedBorelCounterexample
open MeasureTheory
open scoped Classical ENNReal BigOperators

/-! Real Borel label on the fibres of the arbitrary countable-to-one
map in Steifer §3.1, using the exact independently checked LNGraphs.
Disjoint graph pieces make the unique label already the least one.
No uniform native computation of this Borel label is asserted. -/

open Set Function MeasureTheory
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416

theorem steifer_actualFibreLabel_measurableEmbedding {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] (F : X → Tape)
    (mF : Measurable F) (hF : ∀ y, {x : X | F x = y}.Countable) :
    ∃ l : X → ℕ, Measurable l ∧
      MeasurableEmbedding (fun x => (F x,l x)) := by
  classical
  let P : Set (Tape × X) := {p | F p.2 = p.1}
  have mP : MeasurableSet P := measurableSet_eq_fun (mF.comp measurable_snd) measurable_fst
  have hVert (y : Tape) : {x : X | (y,x) ∈ P}.Countable := hF y
  obtain ⟨G,hGM,hGI,hGD,hGu⟩ :=
    LusinNovikov.exists_disjoint_injOn_fst_iUnion_eq_of_countable_sections mP hVert
  have hFind (x : X) : ∃ n, (F x,x) ∈ G n := by
    have h : (F x,x) ∈ ⋃ n, G n := by
      rw [hGu]
      exact rfl
    exact Set.mem_iUnion.mp h
  let l (x : X) : ℕ := Classical.choose (hFind x)
  have hl (x : X) : (F x,x) ∈ G (l x) := Classical.choose_spec (hFind x)
  have hL (n : ℕ) : l ⁻¹' {n} = {x | (F x,x) ∈ G n} := by
    ext x
    change l x = n ↔ (F x,x) ∈ G n
    constructor
    · intro h
      rw [← h]
      exact hl x
    · intro h
      by_contra hne
      have hd : Disjoint (G (l x)) (G n) := hGD hne
      exact Set.disjoint_left.mp hd (hl x) h
  have hPair : Measurable (fun x => (F x,x)) := mF.prodMk measurable_id
  have ml : Measurable l := measurable_to_countable' fun n => by
    rw [hL]
    exact (hGM n).preimage hPair
  have hi : Injective (fun x => (F x,l x)) := by
    intro x y h
    have he : l x = l y := congrArg Prod.snd h
    have hy : (F y,y) ∈ G (l x) := by
      rw [he]
      exact hl y
    have hf : F x = F y := congrArg Prod.fst h
    exact congrArg Prod.snd (hGI (l x) (hl x) hy hf)
  exact ⟨l,ml,(mF.prodMk ml).measurableEmbedding hi⟩

end InvariantsUniversality.SmoothFiber9416

/-! A Borel least index for the actual simultaneous tagged-child
output calls. This is the exact finite family program-selection step
of Steifer Lemma 3.3, using the already checked finite trace semantics,
not a Borel choice of an unrestricted oracle computation. -/

open Set Function MeasureTheory Part
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.SmoothFiber9416.SharpUpper
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

section ChildProgram

variable {X : Type*} [MeasurableSpace X]

def actualChildOutputPanel (F : X → Tape) (child : Fin 64 → X → X) (z : X) : Tape :=
  fun a => if h : a.unpair.1 < 64 then F (child ⟨a.unpair.1,h⟩ z) a.unpair.2 else false

theorem actualChildOutputPanel_measurable (F : X → Tape) (mF : Measurable F)
    (child : Fin 64 → X → X) (mChild : ∀ i, Measurable (child i)) :
    Measurable (actualChildOutputPanel F child) := by
  apply measurable_pi_iff.mpr
  intro a
  by_cases h : a.unpair.1 < 64
  · have hm : Measurable (fun z => F (child ⟨a.unpair.1,h⟩ z) a.unpair.2) :=
      (measurable_pi_apply a.unpair.2).comp (mF.comp (mChild ⟨a.unpair.1,h⟩))
    simpa only [actualChildOutputPanel,dite_eq_left h] using hm
  · simpa only [actualChildOutputPanel,dite_eq_right h] using
      (measurable_const : Measurable (fun _ : X => false))

def actualChildProgramMatches (F : X → Tape) (child : Fin 64 → X → X) (k : ℕ) (z : X) : Prop :=
  ∀ a, Evaluates (physicalTapeNumericValues (F z)) (exprAt k) a
    ((actualChildOutputPanel F child z a).toNat)

theorem actualChildProgramMatches_measurable (F : X → Tape) (mF : Measurable F)
    (child : Fin 64 → X → X) (mChild : ∀ i, Measurable (child i)) (k : ℕ) :
    MeasurableSet {z | actualChildProgramMatches F child k z} := by
  have hPanel := actualChildOutputPanel_measurable F mF child mChild
  have hE : {z | actualChildProgramMatches F child k z} =
      ⋂ a : ℕ, ⋃ v : ℕ,
        (physicalTapeNumericValues ∘ F) ⁻¹'
          {q : Baire | Evaluates q (exprAt k) a v} ∩ {z | (actualChildOutputPanel F child z a).toNat = v} := by
    ext z
    simp only [actualChildProgramMatches,mem_iInter,mem_iUnion,Set.preimage,mem_ofPred_eq,
      mem_inter_iff,Function.comp_def]
    constructor
    · intro h a
      exact ⟨_,h a,rfl⟩
    · intro h a
      obtain ⟨v,hv,rfl⟩ := h a
      exact hv
  rw [hE]
  exact MeasurableSet.iInter fun a => MeasurableSet.iUnion fun v =>
    ((evaluates_borel_from_actualFiniteTrace (exprAt k) a v).preimage
      (physicalTapeNumericValues_measurable.comp mF)).inter
      ((measurableSet_singleton v).preimage ((measurable_of_countable Bool.toNat).comp
        ((measurable_pi_apply a).comp hPanel)))

omit [MeasurableSpace X] in
theorem every_actualChild_has_joint_program (F : X → Tape) (child : Fin 64 → X → X)
    (hChild : ∀ z i, physicalTapeReducesTo (F (child i z)) (F z)) (z : X) :
    ∃ k, actualChildProgramMatches F child k z := by
  let O : Set (ℕ→.ℕ) := {physicalTapeOracle (F z)}
  have hr (i : Fin 64) : ActualTotalRecursiveIn O (fun a => (F (child i z) a).toNat) := hChild z i
  have hDeck := finiteActualOracleDeck_native (fun i a => (F (child i z) a).toNat) hr
  have hPhys : physicalTapeReducesTo (actualChildOutputPanel F child z) (F z) := by
    apply InvariantsUniversality.SmoothFiber9416.nativeRecursiveIn_pointwise_eq hDeck
    intro a
    by_cases ha : a.unpair.1 < 64
    · simp [finiteActualOracleDeck,actualChildOutputPanel,physicalTapeOracle,ha]
    · simp [finiteActualOracleDeck,actualChildOutputPanel,physicalTapeOracle,ha]
  exact (actualTapeReducesTo_iff_literalCode _ _).mp hPhys

theorem actualChildProgramIndex_borel (F : X → Tape) (mF : Measurable F)
    (child : Fin 64 → X → X) (mChild : ∀ i, Measurable (child i))
    (hChild : ∀ z i, physicalTapeReducesTo (F (child i z)) (F z)) :
    ∃ e : X → ℕ, Measurable e ∧ ∀ z, actualChildProgramMatches F child (e z) z := by
  classical
  let A (n : ℕ) : Set X := {z | actualChildProgramMatches F child n z}
  have mA (n : ℕ) : MeasurableSet (A n) :=
    actualChildProgramMatches_measurable F mF child mChild n
  have hAvail (z : X) : ∃ n, z ∈ A n := every_actualChild_has_joint_program F child hChild z
  let e (z : X) := Nat.find (hAvail z)
  have he (z : X) : z ∈ A (e z) := Nat.find_spec (hAvail z)
  refine ⟨e,measurable_to_countable' fun n => ?_,he⟩
  have hEq : e ⁻¹' {n} = A n \ ⋃ i : Fin n, A i.val := by
    ext z
    change e z = n ↔ z ∈ A n ∧ z ∉ ⋃ i : Fin n, A i.val
    constructor
    · intro h
      refine ⟨h ▸ he z,fun hEarlier => ?_⟩
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hEarlier
      have hlt : i.val < e z := h.symm ▸ i.isLt
      exact Nat.find_min (hAvail z) hlt hi
    · rintro ⟨hN,hPrev⟩
      apply le_antisymm
      · exact Nat.find_min' (hAvail z) hN
      · exact le_of_not_gt fun hlt => hPrev (Set.mem_iUnion.mpr ⟨⟨e z,hlt⟩,he z⟩)
  rw [hEq]
  exact (mA n).diff (MeasurableSet.iUnion fun i : Fin n => mA i.val)

end ChildProgram

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! Steifer §3.1 uses precisely lead, a unary block of zeros, a
positive delimiter and then the untouched child tape. This proves
the native search for that actual delimiter; no zero default for a
missing delimiter. The complete tagged map retains its Borel
measurable inverse on its own range. -/

open Set Function MeasureTheory Part
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def actualZeroDelimiterTag (lead : Bool) (l : ℕ) (x : Tape) : Tape :=
  fun k => if k=0 then lead
    else if k≤l then false
    else if k=l+1 then true
    else x (k-(l+2))

theorem actualZeroDelimiterTag_lead (lead : Bool) (l : ℕ) (x : Tape) :
    actualZeroDelimiterTag lead l x 0 = lead := by
  simp [actualZeroDelimiterTag]

theorem actualZeroDelimiterTag_zero (lead : Bool) (l : ℕ) (x : Tape) (k : ℕ) (h : k<l) :
    actualZeroDelimiterTag lead l x (k+1) = false := by
  simp only [actualZeroDelimiterTag,ite_eq_right (Nat.succ_ne_zero k),
    ite_eq_left (Nat.succ_le_of_lt h)]

theorem actualZeroDelimiterTag_delimiter (lead : Bool) (l : ℕ) (x : Tape) :
    actualZeroDelimiterTag lead l x (l+1) = true := by
  simp [actualZeroDelimiterTag]

theorem actualZeroDelimiterTag_tail (lead : Bool) (l : ℕ) (x : Tape) (k : ℕ) :
    actualZeroDelimiterTag lead l x (l+2+k) = x k := by
  have h0 : l+2+k ≠ 0 := by omega
  have h1 : ¬l+2+k ≤ l := by omega
  have h2 : l+2+k ≠ l+1 := by omega
  have h3 : l+2+k-(l+2) = k := by omega
  simp only [actualZeroDelimiterTag,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2,h3]

theorem actualZeroDelimiterTag_injData {a a' : Bool} {l l' : ℕ} {x x' : Tape}
    (h : actualZeroDelimiterTag a l x = actualZeroDelimiterTag a' l' x') :
    a = a' ∧ l = l' ∧ x = x' := by
  have hh : l ≤ l' := by
    by_contra hlt
    have hk : l' < l := Nat.lt_of_not_ge hlt
    have he := congrFun h (l'+1)
    rw [actualZeroDelimiterTag_zero _ _ _ _ hk,actualZeroDelimiterTag_delimiter] at he
    contradiction
  have hh' : l' ≤ l := by
    by_contra hlt
    have hk : l < l' := Nat.lt_of_not_ge hlt
    have he := congrFun h (l+1)
    rw [actualZeroDelimiterTag_delimiter,actualZeroDelimiterTag_zero _ _ _ _ hk] at he
    contradiction
  have hl := Nat.le_antisymm hh hh'
  subst l'
  refine ⟨?_,rfl,?_⟩
  · simpa only [actualZeroDelimiterTag_lead] using congrFun h 0
  · funext k
    simpa only [actualZeroDelimiterTag_tail] using congrFun h (l+2+k)

section BorelTag

variable {X : Type*} [MeasurableSpace X]

theorem actualZeroDelimiterTag_measurable (lead : X → Bool) (l : X → ℕ) (F : X → Tape)
    (ma : Measurable lead) (ml : Measurable l) (mF : Measurable F) :
    Measurable (fun z => actualZeroDelimiterTag (lead z) (l z) (F z)) := by
  apply measurable_pi_iff.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    simpa only [actualZeroDelimiterTag_lead] using ma
  let G (j : ℕ) (b : Bool) := if k≤j then false else if k=j+1 then true else b
  have hm : Measurable (fun z => F z (k-(l z+2))) := by
    let fiber (j : ℕ) : Set X := {z | l z = j}
    have hPart (b : Bool) : {z | F z (k-(l z+2)) = b} =
        ⋃ j, fiber j ∩ {z | F z (k-(j+2)) = b} := by
      ext z
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_inter_iff,fiber]
      constructor
      · intro h
        exact ⟨l z,rfl,h⟩
      · rintro ⟨j,hj,h⟩
        rw [hj]
        exact h
    apply measurable_to_countable'
    intro b
    change MeasurableSet {z | F z (k-(l z+2)) = b}
    rw [hPart]
    exact MeasurableSet.iUnion fun j =>
      ((measurableSet_singleton j).preimage ml).inter
        ((measurableSet_singleton b).preimage ((measurable_pi_apply (k-(j+2))).comp mF))
  have hG : Measurable (fun v : ℕ × Bool => G v.1 v.2) := measurable_of_countable _
  simpa only [Function.comp_def,actualZeroDelimiterTag,ite_eq_right hk,G] using
    hG.comp (ml.prodMk hm)

theorem actualZeroDelimiterTag_measurableEmbedding [StandardBorelSpace X]
    (lead : X → Bool) (l : X → ℕ) (F : X → Tape)
    (ma : Measurable lead) (ml : Measurable l) (mF : Measurable F)
    (hFL : Injective (fun z => (F z,l z))) :
    MeasurableEmbedding (fun z => actualZeroDelimiterTag (lead z) (l z) (F z)) :=
  (actualZeroDelimiterTag_measurable lead l F ma ml mF).measurableEmbedding
    (fun _ _ h => hFL (Prod.ext (actualZeroDelimiterTag_injData h).2.2
      (actualZeroDelimiterTag_injData h).2.1))

end BorelTag

section NativeTag

open ActualTotalRecursiveIn

def actualZeroDelimiterSearch (D : Tape) : Part ℕ :=
  Nat.rfind (fun n => Part.some (D (n+1)))

theorem actualZeroDelimiterSearch_reads (lead : Bool) (l : ℕ) (x : Tape) :
    actualZeroDelimiterSearch (actualZeroDelimiterTag lead l x) = Part.some l := by
  apply Part.eq_some_iff.mpr
  apply Nat.mem_rfind.mpr
  exact ⟨by simp [actualZeroDelimiterTag_delimiter],fun {m} hm =>
    by simp [actualZeroDelimiterTag_zero _ _ _ m hm]⟩

theorem actualZeroDelimiterSearch_native (D : Tape) :
    Nat.RecursiveIn {physicalTapeOracle D} (fun _ => actualZeroDelimiterSearch D) := by
  let O : Set (ℕ → Part ℕ) := {physicalTapeOracle D}
  have hRead : ActualTotalRecursiveIn O (fun n => (D n).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have h1 : ActualTotalRecursiveIn O (fun p => (D (p.unpair.2+1)).toNat) :=
    comp hRead (comp succ right)
  have hTest : ActualTotalRecursiveIn O (fun p => 1-(D (p.unpair.2+1)).toNat) :=
    diff (const 1) h1
  apply InvariantsUniversality.SmoothFiber9416.nativeRecursiveIn_pointwise_eq (Nat.RecursiveIn.rfind hTest)
  intro a
  unfold actualZeroDelimiterSearch
  congr 1
  funext n
  simp only [Nat.unpair_pair]
  cases D (n+1) <;> simp

theorem actualZeroDelimiterTag_native (lead : Bool) (l : ℕ) (x : Tape) :
    physicalTapeReducesTo (actualZeroDelimiterTag lead l x) x := by
  let O : Set (ℕ → Part ℕ) := {physicalTapeOracle x}
  have hx : ActualTotalRecursiveIn O (fun n => (x n).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have ht : ActualTotalRecursiveIn O (fun n => (x (n-(l+2))).toNat) :=
    comp hx (diff id (const (l+2)))
  have hDelim := branchEqConst (O := O) (l+1) id (const 1) ht
  have hZeros := branchZero (lessThan (const l) id) zero hDelim
  have hLead := branchZero id (const lead.toNat) hZeros
  apply InvariantsUniversality.SmoothFiber9416.nativeRecursiveIn_pointwise_eq hLead
  intro n
  change Part.some (if n=0 then lead.toNat else
    if (if l<n then 1 else 0)=0 then 0 else
    if n=l+1 then 1 else (x (n-(l+2))).toNat) =
    Part.some (actualZeroDelimiterTag lead l x n).toNat
  by_cases h0 : n=0
  · simp [h0,actualZeroDelimiterTag_lead]
  · have hh : (if l<n then (1:ℕ) else 0)=0 ↔ n≤l := by
      by_cases h : l<n <;> simp [h,Nat.not_lt.mp]
    simp only [actualZeroDelimiterTag,ite_eq_right h0,hh]
    by_cases h1 : n≤l <;> by_cases h2 : n=l+1 <;> simp [h1,h2]

theorem actualZeroDelimiterTag_unread_native (lead : Bool) (l : ℕ) (x : Tape) :
    physicalTapeReducesTo x (actualZeroDelimiterTag lead l x) := by
  let O : Set (ℕ → Part ℕ) := {physicalTapeOracle (actualZeroDelimiterTag lead l x)}
  have hx : ActualTotalRecursiveIn O (fun j => (actualZeroDelimiterTag lead l x j).toNat) :=
    Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  have hAt := comp hx (sum (const (l+2)) id)
  apply InvariantsUniversality.SmoothFiber9416.nativeRecursiveIn_pointwise_eq hAt
  intro k
  simp only [physicalTapeOracle,Function.comp_apply,actualZeroDelimiterTag_tail]

end NativeTag

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! Uniform pure historical syntax. Unlike the single-oracle
recursiveIn_denoted theorem, this selects one expression independent
of every later oracle. Exact new source slice; the already strict
substituteOracleExpr is consumed separately. -/

open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

theorem historicalPureExpr_of_emptyNative {f : ℕ → Part ℕ}
    (h : Nat.RecursiveIn (∅ : Set (ℕ → Part ℕ)) f) :
    ∃ e : Expr, ∀ p : Baire, denote p e = f := by
  induction h with
  | zero => exact ⟨.zero,fun _ => rfl⟩
  | succ => exact ⟨.succ,fun _ => rfl⟩
  | left => exact ⟨.left,fun _ => rfl⟩
  | right => exact ⟨.right,fun _ => rfl⟩
  | oracle _ hg => exact (Set.notMem_empty _ hg).elim
  | pair _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨.pair a b,fun p => by simp only [denote,ha p,hb p]; rfl⟩
  | comp _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨.comp a b,fun p => by simp only [denote,ha p,hb p]; rfl⟩
  | prec _ _ h₁ h₂ =>
    obtain ⟨a,ha⟩ := h₁
    obtain ⟨b,hb⟩ := h₂
    exact ⟨.prim a b,fun p => by simp only [denote,ha p,hb p]; rfl⟩
  | rfind _ h₁ =>
    obtain ⟨a,ha⟩ := h₁
    refine ⟨.mu a,fun p => ?_⟩
    simp only [denote,ha p]
    rfl

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! Actual H and its finite-prefix predictor under the Borel
pushforward of Haar, with the full label and all 64 child tags.
The tuple uses native paired numerical registers, not a hidden Borel
oracle or a choice of program depending on a later query. -/

open Set Function MeasureTheory Part
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.InvariantChoice.FiniteSlices
open scoped ENNReal

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def literalTagDeckCode : {n : ℕ} → (Fin n → ℕ) → ℕ
  | 0,_ => 0
  | _n+1,F => Nat.pair (F 0) (literalTagDeckCode (fun j => F j.succ))

def literalTagDeckRead (a i : ℕ) : ℕ :=
  (((fun k : ℕ => k.unpair.2)^[i]) a).unpair.1

theorem literalTagDeckRead_exact {n : ℕ} (F : Fin n → ℕ) (i : Fin n) :
    literalTagDeckRead (literalTagDeckCode F) i.val = F i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [literalTagDeckRead,literalTagDeckCode]
    · change (((fun k : ℕ => k.unpair.2)^[j.val+1])
        (Nat.pair (F 0) (literalTagDeckCode (fun k => F k.succ)))).unpair.1 = F j.succ
      rw [Function.iterate_succ_apply,Nat.unpair_pair]
      exact ih (fun k => F k.succ) j

theorem literalTagDeckRead_native {O : Set (ℕ → Part ℕ)} :
    ActualTotalRecursiveIn O (fun p => literalTagDeckRead p.unpair.1 p.unpair.2) :=
  ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left
    (recursiveIn_iterated_step ActualTotalRecursiveIn.right)

def childTagWordCode (childLead : Bool) (childLabel : ℕ) : ℕ :=
  Nat.pair childLead.toNat childLabel

def taggedProgramAndDeck {n : ℕ} (v : ℕ × (Fin n → Bool × ℕ)) : ℕ :=
  Nat.pair v.1 (literalTagDeckCode (fun i => childTagWordCode (v.2 i).1 (v.2 i).2))

def actualTaggedChildCode {X : Type*} (e label : X → ℕ) (lead : X → Bool)
    (child : Fin 64 → X → X) : X → ℕ :=
  (@taggedProgramAndDeck 64) ∘ (fun z => (e z,fun i => (lead (child i z), label (child i z))))

theorem actualTaggedChildCode_reads {X : Type*} (e label : X → ℕ) (lead : X → Bool)
    (child : Fin 64 → X → X) (z : X) (i : Fin 64) :
    (actualTaggedChildCode e label lead child z).unpair.1 = e z ∧
      (literalTagDeckRead (actualTaggedChildCode e label lead child z).unpair.2 i.val).unpair.1 =
        (lead (child i z)).toNat ∧
      (literalTagDeckRead (actualTaggedChildCode e label lead child z).unpair.2 i.val).unpair.2 =
        label (child i z) := by
  simp [actualTaggedChildCode,Function.comp_apply,taggedProgramAndDeck,literalTagDeckRead_exact,childTagWordCode]


theorem actualTaggedChildCode_measurable {X : Type*} [MeasurableSpace X]
    (e label : X → ℕ) (lead : X → Bool) (child : Fin 64 → X → X)
    (me : Measurable e) (ml : Measurable label) (ma : Measurable lead)
    (mc : ∀ i, Measurable (child i)) :
    Measurable (actualTaggedChildCode e label lead child) := by
  have hr : Measurable (@taggedProgramAndDeck 64) := measurable_of_countable _
  have he : Measurable (fun x => (e x, fun i => (lead (child i x),label (child i x)))) :=
    me.prodMk (measurable_pi_iff.mpr fun i => (ma.comp (mc i)).prodMk (ml.comp (mc i)))
  unfold actualTaggedChildCode
  exact hr.comp he

theorem steiferActualTaggedPrefixPrediction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (D : X → Tape) (mD : MeasurableEmbedding D)
    (H : X → ℕ) (mH : Measurable H) {ε : ℝ} (he : 0 < ε) :
    ∃ (N : ℕ) (T : (Fin N → Bool) → ℕ) (U : Set X), MeasurableSet U ∧ μ.real U < ε ∧
      (∀ z, z ∉ U → T (actualFinitePrefix N (D z)) = H z) := by
  let H' := Function.extend D H (fun _ => 0)
  have hA : Measurable H' := mD.measurable_extend mH measurable_const
  have hAt (x : X) : H' (D x) = H x := mD.injective.extend_apply _ _ _
  obtain ⟨N,T,hT⟩ := steiferActualNumericPrefixTable_for_arbitraryBorel (Measure.map D μ) H' hA he
  let U' : Set Tape := {x | T (actualFinitePrefix N x) ≠ H' x}
  have mT : Measurable (fun x => T (actualFinitePrefix N x)) :=
    (measurable_of_countable T).comp
      (measurable_pi_iff.mpr fun i : Fin N => measurable_pi_apply i.val)
  have mU' : MeasurableSet U' := (measurableSet_eq_fun mT hA).compl
  let U := D ⁻¹' U'
  refine ⟨N,T,U,mU'.preimage mD.measurable,?_,?_⟩
  · change (μ (D ⁻¹' U')).toReal < ε
    rw [← Measure.map_apply mD.measurable mU']
    exact hT
  · intro z hz
    change ¬ T (actualFinitePrefix N (D z)) ≠ H' (D z) at hz
    simpa only [not_not,hAt] using hz

def nativeFinitePrefixNumber : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0,_ => 0
  | _n+1,F => 2*nativeFinitePrefixNumber (fun j => F j.succ) + (F 0).toNat

theorem nativeFinitePrefixNumber_lt {n : ℕ} (v : Fin n → Bool) :
    nativeFinitePrefixNumber v < 2^n := by
  induction n with
  | zero => simp [nativeFinitePrefixNumber]
  | succ n ih =>
    have h := ih (fun i => v i.succ)
    have hb : (v 0).toNat ≤ 1 := by cases v 0 <;> decide
    change 2*nativeFinitePrefixNumber (fun i => v i.succ) + (v 0).toNat < 2^(n+1)
    rw [pow_succ]
    omega

theorem nativeFinitePrefixNumber_injective {n : ℕ} :
    Injective (@nativeFinitePrefixNumber n) := by
  intro u v h
  induction n with
  | zero => exact Subsingleton.elim u v
  | succ n ih =>
    have hu (x : Fin (n+1) → Bool) :
        nativeFinitePrefixNumber x % 2 = (x 0).toNat ∧
          nativeFinitePrefixNumber x / 2 = nativeFinitePrefixNumber (fun k => x k.succ) := by
      change ((2*nativeFinitePrefixNumber (fun k => x k.succ) + (x 0).toNat) % 2 = (x 0).toNat) ∧ _
      have hb : (x 0).toNat ≤ 1 := by cases x 0 <;> decide
      constructor
      · omega
      · change (2*nativeFinitePrefixNumber (fun k => x k.succ) + (x 0).toNat) / 2 = _
        omega
    have h0 := ((hu u).1.symm.trans (congrArg (·%2) h)).trans (hu v).1
    have ht := ((hu u).2.symm.trans (congrArg (·/2) h)).trans (hu v).2
    have ht' := ih ht
    funext i
    refine Fin.cases ?_ (fun k => congrFun ht' k) i
    cases hu0 : u 0 <;> cases hv0 : v 0 <;> simp_all

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! Compile the one arbitrary finite calibration table to one
actual historical Expr, uniformly over all physical tapes. This
reuses the strict finite-cut hardcoding proof that already appears
earlier in this same fused file. It does not make H or the uncalibrated
least program index native. -/

open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def actualArithmeticPrefixRead (p : Baire) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,k => 2*actualArithmeticPrefixRead p n (k+1)+p k

theorem actualArithmeticPrefixRead_actual (x : Tape) (n k : ℕ) :
    actualArithmeticPrefixRead (physicalTapeNumericValues x) n k =
      nativeFinitePrefixNumber (fun j : Fin n => x (k+j.val)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [actualArithmeticPrefixRead,ih]
    change 2*nativeFinitePrefixNumber (fun j : Fin n => x (k+1+j.val))+(x k).toNat =
      2*nativeFinitePrefixNumber (fun j : Fin n => x (k+(j.val+1)))+(x (k+0)).toNat
    have hEq (j : Fin n) : k+1+j.val = k+(j.val+1) := by omega
    simp only [hEq,Nat.add_zero]

private theorem denComp (p : Baire) (a b : Expr) (i v : ℕ)
    (h : denote p b i = Part.some v) :
    denote p (.comp a b) i = denote p a v := by
  change (denote p b i).bind (denote p a) = _
  rw [h]
  exact Part.bind_some _ _

private theorem denPair (p : Baire) (a b : Expr) (i u v : ℕ)
    (h : denote p a i = Part.some u) (g : denote p b i = Part.some v) :
    denote p (.pair a b) i = Part.some (Nat.pair u v) := by
  change (Nat.pair <$> denote p a i <*> denote p b i) = _
  rw [h,g]
  simp [Seq.seq,Functor.map]

theorem actualArithmeticPrefixRead_uniformExpr (n : ℕ) :
    ∃ e : Expr, ∀ p : Baire, ∀ k : ℕ,
      denote p e k = Part.some (actualArithmeticPrefixRead p n k) := by
  let O : Set (ℕ → Part ℕ) := ∅
  have hSum : ActualTotalRecursiveIn O (fun a => 2*a.unpair.1 + a.unpair.2) :=
    ActualTotalRecursiveIn.sum
      (ActualTotalRecursiveIn.comp (ActualTotalRecursiveIn.mulConst 2) ActualTotalRecursiveIn.left)
      ActualTotalRecursiveIn.right
  obtain ⟨addBit,hAddBit⟩ := historicalPureExpr_of_emptyNative hSum
  induction n with
  | zero => exact ⟨.zero,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨old,hOld⟩ := ih
    refine ⟨.comp addBit (.pair (.comp old .succ) .oracle),fun p k => ?_⟩
    have h : denote p (.comp old .succ) k = Part.some (actualArithmeticPrefixRead p n (k+1)) :=
      (denComp p old .succ k (k+1) rfl).trans (hOld p _)
    rw [denComp p _ _ _ _ (denPair p _ .oracle _ _ (p k) h rfl),hAddBit]
    simp only [Nat.unpair_pair,actualArithmeticPrefixRead]




noncomputable def nativeFinitePrefixTable (n : ℕ) (T : (Fin n → Bool) → ℕ) (a : ℕ) : ℕ :=
  Function.extend (@nativeFinitePrefixNumber n) T (fun _ => 0) a

theorem nativeFinitePrefixTable_reads (n : ℕ) (T : (Fin n → Bool) → ℕ) (v : Fin n → Bool) :
    nativeFinitePrefixTable n T (nativeFinitePrefixNumber v) = T v :=
  nativeFinitePrefixNumber_injective.extend_apply _ _ _

theorem nativeFinitePrefixTable_zero_off (n : ℕ) (T : (Fin n → Bool) → ℕ) (a : ℕ) (ha : 2^n ≤ a) :
    nativeFinitePrefixTable n T a = 0 := by
  have hout : a ∉ Set.range (@nativeFinitePrefixNumber n) := by
    rintro ⟨v,rfl⟩
    exact (Nat.not_lt_of_ge ha) (nativeFinitePrefixNumber_lt v)
  unfold nativeFinitePrefixTable
  exact Function.extend_apply' _ _ _ hout

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

theorem nativeFinitePrefixTable_pure (n : ℕ) (T : (Fin n → Bool) → ℕ) :
    ActualTotalRecursiveIn (∅ : Set (ℕ → Part ℕ)) (nativeFinitePrefixTable n T) :=
  native_finite_numeric_table (2^n) (nativeFinitePrefixTable n T) (nativeFinitePrefixTable_zero_off n T)

theorem actualSteiferFinitePrefixTable_uniformExpr (n : ℕ) (T : (Fin n → Bool) → ℕ) :
    ∃ e : Expr, ∀ x : Tape,
      Evaluates (physicalTapeNumericValues x) e 0 (T (actualFinitePrefix n x)) := by
  obtain ⟨table,htable⟩ := historicalPureExpr_of_emptyNative (nativeFinitePrefixTable_pure n T)
  obtain ⟨prefixExpr,hprefix⟩ := actualArithmeticPrefixRead_uniformExpr n
  refine ⟨.comp table prefixExpr,fun x => ?_⟩
  apply (evaluates_denote _ _ _ _).mpr
  rw [denComp (physicalTapeNumericValues x) _ _ 0 _ (hprefix _ 0),htable]
  simp only [actualArithmeticPrefixRead_actual]



  have h0 : (fun j : Fin n => x (0+j.val)) = actualFinitePrefix n x := by
    ext j
    simp only [Nat.zero_add,actualFinitePrefix]
  rw [h0,nativeFinitePrefixTable_reads]
  exact Part.mem_some_iff.mpr rfl

end InvariantsUniversality.SmoothFiber9416.JumpCode

/-! Genuine lazy branch in the historical Expr language. Use a
zero-base primitive recursion with either 0 or 1 visits; the disabled
branch returns zero without evaluating its possibly divergent
program. This is what lets one fixed finite lookup dispatch to
historical child-program bodies without adding a universal oracle. -/

open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

private theorem actualExprGate_zero (e : Expr) (p : Baire) (i : ℕ) :
    denote p (.prim .zero (.comp e .left)) (Nat.pair i 0) = Part.some 0 := by
  simp only [denote,Nat.unpair_pair]
  rfl

private theorem actualExprGate_one (e : Expr) (p : Baire) (i : ℕ) :
    denote p (.prim .zero (.comp e .left)) (Nat.pair i 1) = denote p e i := by
  simp only [denote,Nat.unpair_pair]
  change (Part.some 0).bind (fun _ => (Part.some i).bind (denote p e)) = denote p e i
  rw [Part.bind_some]
  exact Part.bind_some _ _


private theorem actualExprAddZeroRight (f : Part ℕ) :
    (Nat.pair <$> f <*> Part.some 0).bind (fun t => Part.some (t.unpair.1+t.unpair.2)) = f := by
  rcases Part.eq_none_or_eq_some f with h | ⟨a,h⟩
  · simp [h,Seq.seq,Functor.map]
  · simp [h,Seq.seq,Functor.map]

private theorem actualExprAddZeroLeft (f : Part ℕ) :
    (Nat.pair <$> Part.some 0 <*> f).bind (fun t => Part.some (t.unpair.1+t.unpair.2)) = f := by
  rcases Part.eq_none_or_eq_some f with h | ⟨a,h⟩
  · simp [h,Seq.seq,Functor.map]
  · simp [h,Seq.seq,Functor.map]

theorem actualLazyHistoricalExprBranch (test ifZero otherwise : Expr) :
    ∃ e : Expr, ∀ p : Baire, ∀ i n : ℕ, denote p test i = Part.some n →
      denote p e i = if n=0 then denote p ifZero i else denote p otherwise i := by
  let O : Set (ℕ → Part ℕ) := ∅
  open ActualTotalRecursiveIn in
  have hFlag : ActualTotalRecursiveIn O (fun a => if a=0 then 1 else 0) :=
    branchZero id (const 1) zero
  open ActualTotalRecursiveIn in
  have hOther : ActualTotalRecursiveIn O (fun a => if a=0 then 0 else 1) :=
    branchZero id zero (const 1)
  have hAdd : ActualTotalRecursiveIn O (fun a => a.unpair.1+a.unpair.2) := ActualTotalRecursiveIn.add
  obtain ⟨yes,hy⟩ := historicalPureExpr_of_emptyNative hFlag
  obtain ⟨no,hn⟩ := historicalPureExpr_of_emptyNative hOther
  obtain ⟨add,hadd⟩ := historicalPureExpr_of_emptyNative hAdd
  have hId : ActualTotalRecursiveIn O (fun a => a) := ActualTotalRecursiveIn.id
  obtain ⟨idExpr,hIdExpr⟩ := historicalPureExpr_of_emptyNative hId
  let useYes := Expr.comp (.prim .zero (.comp ifZero .left))
    (.pair idExpr (.comp yes test))
  let useNo := Expr.comp (.prim .zero (.comp otherwise .left))
    (.pair idExpr (.comp no test))
  refine ⟨.comp add (.pair useYes useNo),fun p i n htest => ?_⟩
  have hY : denote p useYes i =
      denote p (.prim .zero (.comp ifZero .left)) (Nat.pair i (if n=0 then 1 else 0)) := by
    have h : denote p (.comp yes test) i = Part.some (if n=0 then 1 else 0) := by
      rw [denComp p _ _ i n htest,hy]
    exact denComp p _ _ i _ (denPair p idExpr _ i i _ (congrFun (hIdExpr p) i) h)



  have hN : denote p useNo i =
      denote p (.prim .zero (.comp otherwise .left)) (Nat.pair i (if n=0 then 0 else 1)) := by
    have h : denote p (.comp no test) i = Part.some (if n=0 then 0 else 1) := by
      rw [denComp p _ _ i n htest,hn]
    exact denComp p _ _ i _ (denPair p idExpr _ i i _ (congrFun (hIdExpr p) i) h)



  change ((Nat.pair <$> denote p useYes i <*> denote p useNo i).bind (denote p add)) = _
  rw [hY,hN,hadd]
  by_cases h0 : n=0
  · simp only [ite_eq_left h0,actualExprGate_one,actualExprGate_zero]
    exact actualExprAddZeroRight _
  · simp only [ite_eq_right h0,actualExprGate_one,actualExprGate_zero]
    exact actualExprAddZeroLeft _

theorem actualHistoricalExprFiniteDispatch (N : ℕ) (bank : ℕ → Expr) (selector : Expr) :
    ∃ e : Expr, ∀ p : Baire, ∀ i k : ℕ, denote p selector i = Part.some k →
      denote p e i = denote p (if k<N then bank k else .zero) i := by
  induction N with
  | zero => exact ⟨.zero,fun _ _ _ _ => by simp⟩
  | succ N ih =>
    obtain ⟨old,hOld⟩ := ih
    let O : Set (ℕ → Part ℕ) := ∅
    open ActualTotalRecursiveIn in
    have hEq : ActualTotalRecursiveIn O (fun a => if a=N then 0 else 1) :=
      branchEqConst N id zero (const 1)
    obtain ⟨pure,hPure⟩ := historicalPureExpr_of_emptyNative hEq
    obtain ⟨out,hOut⟩ := actualLazyHistoricalExprBranch (.comp pure selector) (bank N) old
    refine ⟨out,fun p i k hk => ?_⟩
    have hTest : denote p (.comp pure selector) i = Part.some (if k=N then 0 else 1) := by
      simp only [denote,hk,hPure p,Bind.bind,Part.bind_some]
    rw [hOut p i _ hTest]
    by_cases h : k=N
    · subst k
      simp
    · have hBoth : k<N+1 ↔ k<N := by omega
      simp [h,hBoth,hOld p i k hk]

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! Steifer Lemma 3.3 as an actual single historical oracle Expr.
Fixed calibration cells dispatch lazily to the finite list of exact
native child expressions. Every oracle access inside its historical
body is substituted by delimiter-strip reads of the same tagged
parent. No unbounded evaluator for arbitrary historical-code input
is assumed. Invalid/off-calibration cells are not used in fidelity. -/

open Set Function Part MeasureTheory
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

theorem actualDelimiterStrippingExpr :
    ∃ e : Expr, ∀ (lead : Bool) (l : ℕ) (x : Tape) (k : ℕ),
      Evaluates (physicalTapeNumericValues (actualZeroDelimiterTag lead l x)) e k (x k).toNat := by
  let O : Set (ℕ → Part ℕ) := ∅
  open ActualTotalRecursiveIn in
  have hInv : ActualTotalRecursiveIn O (fun a => 1-a) := diff (const 1) id
  open ActualTotalRecursiveIn in
  have hAddress : ActualTotalRecursiveIn O (fun a => a.unpair.1+2+a.unpair.2) :=
    sum (sum left (const 2)) right
  have hId : ActualTotalRecursiveIn O (fun a => a) := ActualTotalRecursiveIn.id
  obtain ⟨counter,hCounter⟩ := historicalPureExpr_of_emptyNative hInv
  obtain ⟨address,hAddr⟩ := historicalPureExpr_of_emptyNative hAddress
  obtain ⟨id,hId⟩ := historicalPureExpr_of_emptyNative hId
  let test := Expr.comp counter (.comp .oracle (.comp .succ .right))
  let find := Expr.mu test
  refine ⟨.comp .oracle (.comp address (.pair find id)),fun lead l x k => ?_⟩
  let D := actualZeroDelimiterTag lead l x
  let p := physicalTapeNumericValues D
  have hTest (j : ℕ) : denote p test (Nat.pair k j) = Part.some (1-(D (j+1)).toNat) := by
    simp only [test,denote,hCounter p,Bind.bind,Part.bind_some,Nat.unpair_pair]
    rfl
  have hFind : denote p find k = Part.some l := by
    apply Part.eq_some_iff.mpr
    change l ∈ Nat.rfind (fun j => (fun a => decide (a=0)) <$> denote p test (Nat.pair k j))
    apply Nat.mem_rfind.mpr
    refine ⟨?_,fun {m} hm => ?_⟩
    · rw [hTest]
      simp [D,actualZeroDelimiterTag_delimiter]
    · rw [hTest]
      simp [D,actualZeroDelimiterTag_zero _ _ _ m hm]
  apply (evaluates_denote p _ k _).mpr
  have hPair := denPair p find id k l k hFind (congrFun (hId p) k)
  have hRead : denote p (.comp address (.pair find id)) k = Part.some (l+2+k) := by
    rw [denComp p _ _ _ _ hPair,hAddr]
    simp only [Nat.unpair_pair]
  rw [denComp p _ _ _ _ hRead]
  change (x k).toNat ∈ Part.some (p (l+2+k))

  exact Part.mem_some_iff.mpr (congrArg Bool.toNat (actualZeroDelimiterTag_tail lead l x k)).symm

def fixedRequestedTagNumeric (a : Bool) (l j : ℕ) : ℕ :=
  if j=0 then a.toNat else if j≤l then 0 else 1

theorem fixedRequestedTagNumeric_pure (a : Bool) (l : ℕ) :
    ActualTotalRecursiveIn (∅ : Set (ℕ → Part ℕ)) (fixedRequestedTagNumeric a l) := by
  open ActualTotalRecursiveIn in
  have h := branchZero (O := ∅) id (const a.toNat)
    (branchZero (lessThan (const l) id) zero (const 1))
  apply InvariantsUniversality.SmoothFiber9416.nativeRecursiveIn_pointwise_eq h
  intro j
  have hh : (if l<j then (1:ℕ) else 0)=0 ↔ j≤l := by
    by_cases h : l<j <;> simp [h,Nat.not_lt.mp]
  simp only [fixedRequestedTagNumeric,hh]

theorem actualFixedRequestedTaggedChildExpr (old : Expr) (slot : ℕ) (childLead : Bool) (childL : ℕ) :
    ∃ e : Expr, ∀ (lead : Bool) (l : ℕ) (x y : Tape),
      (∀ j, Evaluates (physicalTapeNumericValues x) old (Nat.pair slot j) (y j).toNat) →
      ∀ j, Evaluates (physicalTapeNumericValues (actualZeroDelimiterTag lead l x)) e j
        ((actualZeroDelimiterTag childLead childL y) j).toNat := by
  let O : Set (ℕ → Part ℕ) := ∅
  obtain ⟨strip,hStrip⟩ := actualDelimiterStrippingExpr
  obtain ⟨tag,hTag⟩ := historicalPureExpr_of_emptyNative (fixedRequestedTagNumeric_pure childLead childL)
  open ActualTotalRecursiveIn in
  have hTest : ActualTotalRecursiveIn O (fun j => if childL+2 ≤ j then 1 else 0) :=
    by simpa only [Nat.succ_le_iff] using
      (lessThan (O := O) (const (childL+1)) id)
  open ActualTotalRecursiveIn in
  have hRead : ActualTotalRecursiveIn O (fun j => Nat.pair slot (j-(childL+2))) :=
    pair (const slot) (diff id (const (childL+2)))
  obtain ⟨test,hTest⟩ := historicalPureExpr_of_emptyNative hTest
  obtain ⟨tail,hTail⟩ := historicalPureExpr_of_emptyNative hRead
  obtain ⟨Q,hQ⟩ := actualLazyHistoricalExprBranch test tag
    (.comp (substituteOracleExpr strip old) tail)
  refine ⟨Q,fun lead l x y hOld j => ?_⟩
  let p := physicalTapeNumericValues (actualZeroDelimiterTag lead l x)
  have testAt : denote p test j = Part.some (if childL+2 ≤ j then 1 else 0) := hTest p ▸ rfl
  apply (evaluates_denote p Q j _).mpr
  rw [hQ p j _ testAt]
  by_cases ht : childL+2 ≤ j
  · simp only [ht,ite_true,one_ne_zero,ite_false]
    rw [denComp p _ tail j _ (congrFun (hTail p) j)]
    have hStripAll : denote p strip = (fun k => Part.some ((x k).toNat)) := by
      funext k
      exact Part.eq_some_iff.mpr ((evaluates_denote p strip k _).mp (hStrip lead l x k))
    have hApp :
        (y (j-(childL+2))).toNat ∈ denote p (substituteOracleExpr strip old)
          (Nat.pair slot (j-(childL+2))) := by
      rw [denote_substituteOracleExpr (physicalTapeNumericValues x) p strip hStripAll old]
      exact (evaluates_denote _ _ _ _).mp (hOld (j-(childL+2)))
    have h0 : j ≠ 0 := by omega
    have h1 : ¬j≤childL := by omega
    have h2 : j ≠ childL+1 := by omega
    simp only [actualZeroDelimiterTag,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
    exact hApp
  · simp only [ht,ite_false,ite_true,hTag p]
    have hTail : j≠0 → ¬j≤childL → j=childL+1 := by omega
    by_cases h0 : j=0
    · simp [h0,actualZeroDelimiterTag_lead,fixedRequestedTagNumeric]
    · by_cases h1 : j≤childL
      · simp [actualZeroDelimiterTag,fixedRequestedTagNumeric,h0,h1]
      · simp [actualZeroDelimiterTag,fixedRequestedTagNumeric,hTail h0 h1]

noncomputable def literalTaggedCellProgram (d i : ℕ) : Expr :=
  Classical.choose (actualFixedRequestedTaggedChildExpr (exprAt d.unpair.1) i
    (decide ((literalTagDeckRead d.unpair.2 i).unpair.1=1))
    (literalTagDeckRead d.unpair.2 i).unpair.2)

theorem literalTaggedCellProgram_actual
    {X : Type*} (F : X → Tape) (lead : X → Bool) (l e : X → ℕ) (child : Fin 64 → X → X)
    (z : X) (i : Fin 64) (hE : actualChildProgramMatches F child (e z) z) (j : ℕ) :
    Evaluates (physicalTapeNumericValues (actualZeroDelimiterTag (lead z) (l z) (F z)))
      (literalTaggedCellProgram (actualTaggedChildCode e l lead child z) i.val) j
      ((actualZeroDelimiterTag (lead (child i z)) (l (child i z)) (F (child i z))) j).toNat := by
  let d := actualTaggedChildCode e l lead child z
  obtain ⟨he,ha,hl⟩ := actualTaggedChildCode_reads e l lead child z i
  change d.unpair.1=e z at he
  have hLead : decide ((literalTagDeckRead d.unpair.2 i.val).unpair.1=1) = lead (child i z) := by
    change (literalTagDeckRead d.unpair.2 i.val).unpair.1 = _ at ha
    rw [ha]
    cases lead (child i z) <;> decide
  let c := literalTaggedCellProgram d i.val
  have hCore := Classical.choose_spec (actualFixedRequestedTaggedChildExpr (exprAt d.unpair.1) i.val
    (decide ((literalTagDeckRead d.unpair.2 i.val).unpair.1=1))
    (literalTagDeckRead d.unpair.2 i.val).unpair.2)
  have hOld (k : ℕ) : Evaluates (physicalTapeNumericValues (F z)) (exprAt d.unpair.1)
      (Nat.pair i.val k) (F (child i z) k).toNat := by
    rw [he]
    simpa only [actualChildOutputPanel,Nat.unpair_pair,dite_eq_left i.isLt] using
      hE (Nat.pair i.val k)
  specialize hCore (lead z) (l z) (F z) (F (child i z)) hOld j
  change Evaluates _ c j _ at hCore
  change (literalTagDeckRead d.unpair.2 i.val).unpair.2 = _ at hl
  rw [hLead,hl] at hCore
  exact hCore

noncomputable def actualTaggedCellDispatch (d : ℕ) : Expr :=
  Classical.choose (actualHistoricalExprFiniteDispatch 64
    (fun i => Expr.comp (literalTaggedCellProgram d i) .right) .left)

theorem actualTaggedCellDispatch_exact (d : ℕ) (p : Baire) (i : Fin 64) (j : ℕ) :
    denote p (actualTaggedCellDispatch d) (Nat.pair i.val j) =
      denote p (literalTaggedCellProgram d i.val) j := by
  let h := Classical.choose_spec (actualHistoricalExprFiniteDispatch 64
    (fun i => Expr.comp (literalTaggedCellProgram d i) .right) .left)
  have he := h p (Nat.pair i.val j) i.val (by simp [denote])
  rw [ite_eq_left i.isLt] at he
  exact he.trans (denComp p _ .right _ j (by simp [denote]))

theorem actualSteiferChildProgramFromCalibratedTable
    {X : Type*} (F : X → Tape) (lead : X → Bool) (l e : X → ℕ) (child : Fin 64 → X → X)
    (hE : ∀ z, actualChildProgramMatches F child (e z) z)
    (n : ℕ) (T : (Fin n → Bool) → ℕ) :
    ∃ Q : Expr, ∀ z, T (actualFinitePrefix n (actualZeroDelimiterTag (lead z) (l z) (F z))) =
        actualTaggedChildCode e l lead child z →
      ∀ (i : Fin 64) (j : ℕ),
        Evaluates (physicalTapeNumericValues (actualZeroDelimiterTag (lead z) (l z) (F z)))
          Q (Nat.pair i.val j)
          ((actualZeroDelimiterTag (lead (child i z)) (l (child i z)) (F (child i z))) j).toNat := by
  classical
  let M : ℕ := (Finset.univ.sup T)+1
  obtain ⟨selector,hS⟩ := actualSteiferFinitePrefixTable_uniformExpr n T
  obtain ⟨Q,hQ⟩ := actualHistoricalExprFiniteDispatch M actualTaggedCellDispatch (.comp selector .zero)
  refine ⟨Q,fun z hz i j => ?_⟩
  let D := actualZeroDelimiterTag (lead z) (l z) (F z)
  let p := physicalTapeNumericValues D
  let d := actualTaggedChildCode e l lead child z
  have hM : d<M := by
    change T (actualFinitePrefix n D) = d at hz
    rw [← hz]
    exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ (actualFinitePrefix n D)))
  have hSelect : denote p (.comp selector .zero) (Nat.pair i.val j) = Part.some d := by
    have he := (evaluates_denote p selector 0 _).mp (hS D)
    have hh := Part.eq_some_iff.mpr he
    rw [denComp p selector .zero _ 0 rfl, hh]
    exact congrArg Part.some hz
  apply (evaluates_denote p Q _ _).mpr
  rw [hQ p _ _ hSelect,ite_eq_left hM,actualTaggedCellDispatch_exact]
  exact (evaluates_denote _ _ _ _).mp (literalTaggedCellProgram_actual F lead l e child z i (hE z) j)

theorem actualSteiferTaggedChildOracleSmallExceptionalLocus
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F : X → Tape) (lead : X → Bool) (child : Fin 64 → X → X)
    (mF : Measurable F) (mLead : Measurable lead) (mC : ∀ i, Measurable (child i))
    (hSmall : ∀ y, {x | F x=y}.Countable)
    (hChild : ∀ z i, physicalTapeReducesTo (F (child i z)) (F z)) {ε : ℝ} (he : 0<ε) :
    ∃ l : X → ℕ, Measurable l ∧
      ∃ (Q : Expr) (U : Set X), MeasurableSet U ∧ μ.real U < ε ∧
      ∀ z, z ∉ U → ∀ (i : Fin 64) (j : ℕ),
        Evaluates (physicalTapeNumericValues (actualZeroDelimiterTag (lead z) (l z) (F z)))
          Q (Nat.pair i.val j)
          ((actualZeroDelimiterTag (lead (child i z)) (l (child i z)) (F (child i z))) j).toNat := by
  obtain ⟨l,ml,hl⟩ := InvariantsUniversality.SmoothFiber9416.steifer_actualFibreLabel_measurableEmbedding F mF hSmall
  obtain ⟨e,me,hE⟩ := actualChildProgramIndex_borel F mF child mC hChild
  let D (z : X) := actualZeroDelimiterTag (lead z) (l z) (F z)
  have mD : MeasurableEmbedding D := actualZeroDelimiterTag_measurableEmbedding lead l F mLead ml mF hl.injective
  let H := actualTaggedChildCode e l lead child
  have mH : Measurable H := actualTaggedChildCode_measurable e l lead child me ml mLead mC
  obtain ⟨n,T,U,mU,hErr,hT⟩ := steiferActualTaggedPrefixPrediction μ D mD H mH he
  obtain ⟨Q,hQ⟩ := actualSteiferChildProgramFromCalibratedTable F lead l e child hE n T
  exact ⟨l,ml,Q,U,mU,hErr,fun z hz i j => hQ z (hT z hz) i j⟩

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.steifer_actualFibreLabel_measurableEmbedding
#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.actualSteiferTaggedChildOracleSmallExceptionalLocus
