import IUOrdinalConditionalSpine

open Set Function Filter Cardinal Order
open scoped Classical Cardinal
namespace InvariantsUniversality.Chapter1
noncomputable section
universe v

def printedEventuallyDominated (f g : ℕ→ℕ) : Prop := ∀ᶠ n in atTop,f n≤g n

def printedUnboundedFamily (F : Set (ℕ→ℕ)) : Prop :=
  ¬∃ g : ℕ→ℕ,∀ f∈F,printedEventuallyDominated f g

def printedBoundingNumber : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : Set (ℕ→ℕ),Cardinal.mk ↑F=c ∧ printedUnboundedFamily F}

theorem printedBoundingNumber_hasUnbounded :
    ∃ F : Set (ℕ→ℕ), Cardinal.mk ↑F=printedBoundingNumber ∧ printedUnboundedFamily F := by
  change printedBoundingNumber∈{c : Cardinal.{0} | ∃ F : Set (ℕ→ℕ),Cardinal.mk ↑F=c ∧ printedUnboundedFamily F}
  unfold printedBoundingNumber
  apply csInf_mem
  refine ⟨Cardinal.mk (Set.univ : Set (ℕ→ℕ)),Set.univ,rfl,?_⟩
  rintro ⟨g,h⟩
  have e := h (fun n=>g n+1) (Set.mem_univ _)
  obtain ⟨n,hn⟩ := e.exists
  exact Nat.not_succ_le_self _ hn

theorem printedBoundingNumber_le_of_unbounded {F : Set (ℕ→ℕ)} (h : printedUnboundedFamily F) :
    printedBoundingNumber≤Cardinal.mk ↑F :=
  csInf_le (OrderBot.bddBelow _) ⟨F,rfl,h⟩

theorem printedEventuallyBounded_of_countable {F : Set (ℕ→ℕ)} (hF : F.Countable) :
    ∃ g : ℕ→ℕ,∀ f∈F,printedEventuallyDominated f g := by
  by_cases hn : F.Nonempty
  · let _ : Nonempty ↑F := hn.to_subtype
    let _ : Countable ↑F := hF.to_subtype
    obtain ⟨a,ha⟩ := exists_surjective_nat ↑F
    let g (n : ℕ) := (Finset.range (n+1)).sup (fun k=>(a k).val n)
    refine ⟨g,?_⟩
    intro f hf
    obtain ⟨k,hk⟩ := ha ⟨f,hf⟩
    apply eventually_atTop.2
    refine ⟨k,fun n hn=>?_⟩
    have le := Finset.le_sup (f:=fun k=>(a k).val n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    simpa only [g,hk] using le
  · exact ⟨fun _=>0,fun f hf=>(hn ⟨f,hf⟩).elim⟩

theorem printedBoundingNumber_aleph0_lt : ℵ₀<printedBoundingNumber := by
  by_contra! h
  obtain ⟨F,eq,un⟩ := printedBoundingNumber_hasUnbounded
  have count : Countable ↑F := Cardinal.mk_le_aleph0_iff.1 (eq.symm ▸ h)
  exact un (printedEventuallyBounded_of_countable (countable_coe_iff.1 count))

theorem printedEventuallyBounded_of_small_index {D : Type v}
    (fs : D→ℕ→ℕ) (hsmall : Cardinal.mk D<Cardinal.lift.{v} printedBoundingNumber) :
    ∃ g : ℕ→ℕ,∀ i,printedEventuallyDominated (fs i) g := by
  let F := Set.range fs
  let out (i : D) : F := ⟨fs i,mem_range_self i⟩
  have surj : Surjective out := by
    rintro ⟨f,⟨i,rfl⟩⟩
    exact ⟨i,rfl⟩
  by_contra! h
  have un : printedUnboundedFamily F := by
    rintro ⟨g,hg⟩
    obtain ⟨i,hi⟩ := h g
    exact hi (hg (fs i) (mem_range_self i))
  have rel := Cardinal.lift_mk_le_lift_mk_of_surjective surj
  rw [Cardinal.lift_uzero] at rel
  have le := (Cardinal.lift_le.2 (printedBoundingNumber_le_of_unbounded un)).trans rel
  exact hsmall.not_ge le

def printedRunningMax (f : ℕ→ℕ) (n : ℕ) : ℕ := (Finset.range (n+1)).sup f

theorem printedRunningMax_mono (f : ℕ→ℕ) : Monotone (printedRunningMax f) :=
  fun _ _ h=>Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))

theorem printedRunningMax_self (f : ℕ→ℕ) (n : ℕ) : f n≤printedRunningMax f n :=
  Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_self n))

theorem printedBoundingNumber_monotone_witness :
    ∃ F : Set (ℕ→ℕ), Cardinal.mk ↑F=printedBoundingNumber ∧ printedUnboundedFamily F ∧
      ∀ f∈F,Monotone f := by
  obtain ⟨F,eq,h⟩ := printedBoundingNumber_hasUnbounded
  let B := printedRunningMax '' F
  have un : printedUnboundedFamily B := by
    rintro ⟨g,hg⟩
    apply h
    refine ⟨g,fun f hf=>?_⟩
    exact (hg _ (mem_image_of_mem _ hf)).mono fun n=>(printedRunningMax_self f n).trans
  refine ⟨B,le_antisymm ?_ (printedBoundingNumber_le_of_unbounded un),un,?_⟩
  · exact (Cardinal.mk_image_le (f:=printedRunningMax) (s:=F)).trans_eq eq
  · rintro _ ⟨f,_,rfl⟩
    exact printedRunningMax_mono f

def printedStrip (f : ℕ→ℕ) : Set (ℕ×ℕ) := {p | p.2≤f p.1}

theorem printedStrip_injective : Injective printedStrip := by
  intro f g h
  funext n
  have e : (n,f n)∈printedStrip g := by rw [← h]; exact Nat.le_refl _
  have d : (n,g n)∈printedStrip f := by rw [h]; exact Nat.le_refl _
  exact (show f n≤g n from e).antisymm d

/-- A cofinal sequence of selected entries on strictly increasing rows
meets some strip at arbitrarily late positions. -/
theorem printedStrip_infinitely_hits {F : Set (ℕ→ℕ)} (un : printedUnboundedFamily F)
    (mono : ∀ f∈F,Monotone f) (rows cols : ℕ→ℕ) (inc : StrictMono rows) :
    ∃ f∈F,∀ N,∃ n≥N,(rows n,cols n)∈printedStrip f := by
  by_contra! h
  apply un
  refine ⟨cols,fun f hf=>?_⟩
  have hN := h f hf
  obtain ⟨N,hN⟩ := hN
  refine eventually_atTop.2 ⟨N,fun n hn=>?_⟩
  have fled : f n≤f (rows n) := mono f hf (inc.id_le n)
  exact fled.trans (le_of_lt (lt_of_not_ge (hN n hn)))

#print axioms printedBoundingNumber_aleph0_lt
#print axioms printedEventuallyBounded_of_small_index
#print axioms printedBoundingNumber_monotone_witness
#print axioms printedStrip_infinitely_hits
end
end InvariantsUniversality.Chapter1
