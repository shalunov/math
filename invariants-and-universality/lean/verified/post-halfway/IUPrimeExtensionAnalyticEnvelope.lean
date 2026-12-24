import IUPrimeExtensionColumns
import IUPrintedAnalyticIndependentHullStock

open Set Function MeasureTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

def codeJoin {Ω : Type*} (p : Bits Ω × Bits Ω) : Bits Ω := fun i => p.1 i || p.2 i

theorem continuous_codeJoin {Ω : Type*} : Continuous (codeJoin (Ω:=Ω)) := by
  apply continuous_pi
  intro i
  change Continuous ((fun p : Bool × Bool => p.1 || p.2) ∘
    fun p : Bits Ω × Bits Ω => (p.1 i,p.2 i))
  exact (continuous_of_discreteTopology : Continuous (fun p : Bool × Bool => p.1 || p.2)).comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

@[simp] theorem codeJoin_support {Ω : Type*} (x y : Bits Ω) :
    bitsSupport (codeJoin (x,y)) = bitsSupport x ∪ bitsSupport y := by
  ext i
  simp [bitsSupport,codeJoin]

theorem codeSubset_closed {Ω : Type*} :
    IsClosed {p : Bits Ω × Bits Ω | bitsSupport p.1 ⊆ bitsSupport p.2} := by
  have e : {p : Bits Ω × Bits Ω | bitsSupport p.1 ⊆ bitsSupport p.2} =
      ⋂ i : Ω, {p | (p.1 i,p.2 i) ∈ ({(true,false)} : Set (Bool × Bool))ᶜ} := by
    ext p
    simp only [mem_iInter,mem_ofPred_eq,mem_compl_iff,mem_singleton_iff,Prod.mk.injEq]
    change (∀ i,p.1 i = true → p.2 i = true) ↔ _
    constructor
    · intro h i o
      simpa [o.2] using h i o.1
    · intro h i hi
      cases ht : p.2 i
      · exact False.elim (h i ⟨hi,ht⟩)
      · rfl
  rw [e]
  apply isClosed_iInter
  intro i
  exact (isOpen_discrete ({(true,false)} : Set (Bool × Bool))).isClosed_compl.preimage
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

noncomputable def badDown {Ω : Type*} (B : Set (Bits Ω)) : Set (Bits Ω) :=
  {x | ∃ y ∉ B,bitsSupport y ⊆ bitsSupport x}

theorem badDown_analytic {Ω : Type*} [Countable Ω]
    {B : Set (Bits Ω)} (hB : MeasurableSet B) : AnalyticSet (badDown B) := by
  have e : badDown B = Prod.snd '' ({p : Bits Ω × Bits Ω |
      bitsSupport p.1 ⊆ bitsSupport p.2} ∩ Prod.fst ⁻¹' Bᶜ) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨(y,x),⟨h,hy⟩,rfl⟩
    · rintro ⟨⟨y,z⟩,⟨h,hy⟩,rfl⟩
      exact ⟨y,hy,h⟩
  rw [e]
  exact (codeSubset_closed.measurableSet.inter (measurable_fst hB.compl)).analyticSet_image
    measurable_snd

theorem downwardCodeHullStep {Ω : Type*} (I : BitIdeal Ω) (B : Set (Bits Ω))
    [Countable Ω] (hA : AnalyticSet I.codes) (mB : MeasurableSet B) (hB : I.codes ⊆ B) :
    ∃ D : Set (Bits Ω),MeasurableSet D ∧ I.codes ⊆ D ∧ D ⊆ B ∧
      (∀ x∈D,∀ y,bitsSupport y ⊆ bitsSupport x → y ∈ B) ∧
      (∀ x∈D,∀ y∈D,codeJoin (x,y) ∈ B) := by
  let : Encodable Ω := Classical.choice (nonempty_encodable Ω)
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  let : PolishSpace (Bits Ω) := by unfold Bits; exact PolishSpace.mk
  have d : Disjoint I.codes (badDown B) := by
    rw [disjoint_left]
    rintro x hx ⟨y,hy,hs⟩
    exact hy (hB (I.mono_mem hs hx))
  obtain ⟨D,hD,hd,mD⟩ := hA.measurablySeparable (badDown_analytic mB) d
  let R : Bits Ω → Bits Ω → Prop := fun x y => codeJoin (x,y) ∉ B
  have mR : MeasurableSet {p : Bits Ω × Bits Ω | R p.1 p.2} :=
    (continuous_codeJoin.measurable mB).compl
  have symmR {x y : Bits Ω} (h : R x y) : R y x := by
    have e : codeJoin (x,y) = codeJoin (y,x) := by funext i; simp [codeJoin,Bool.or_comm]
    change codeJoin (x,y) ∉ B at h
    change codeJoin (y,x) ∉ B
    rwa [← e]
  have free : ∀ x∈I.codes,∀ y∈I.codes,¬ R x y := by
    intro x hx y hy
    have h : codeJoin (x,y) ∈ I.codes := by
      change bitsSupport (codeJoin (x,y)) ∈ I.sets
      rw [codeJoin_support]
      exact I.union_mem hx hy
    exact not_not_intro (hB h)
  obtain ⟨T,mT,hT,hfree⟩ :=
    InvariantsUniversality.Chapter4.Interval.printedAnalytic_independent_borel_hull mR @symmR hA free
  refine ⟨(D∩B)∩T,(mD.inter mB).inter mT,fun x hx => ⟨⟨hD hx,hB hx⟩,hT hx⟩,
    fun x hx => hx.1.2,?_,?_⟩
  · intro x hx y hs
    by_contra hn
    exact (disjoint_left.mp hd) ⟨y,hn,hs⟩ hx.1.1
  · intro x hx y hy
    exact not_not.mp (hfree x hx.2 y hy.2)

theorem analytic_ideal_borel_envelope {Ω : Type*} [Countable Ω] (I : BitIdeal Ω)
    (hI : AnalyticSet I.codes) {W : Set (Bits Ω)} (hW : AnalyticSet W)
    (hIW : Disjoint I.codes W) :
    ∃ J : BitIdeal Ω, J.Borel ∧ I.sets ⊆ J.sets ∧ Disjoint J.codes W := by
  obtain ⟨B,hB,hd,mB⟩ := hI.measurablySeparable hW hIW
  let family := {B : Set (Bits Ω) // MeasurableSet B ∧ I.codes ⊆ B}
  have pick (B : family) : ∃ D : family,D.val ⊆ B.val ∧
      (∀ x∈D.val,∀ y,bitsSupport y ⊆ bitsSupport x → y ∈ B.val) ∧
      (∀ x∈D.val,∀ y∈D.val,codeJoin (x,y) ∈ B.val) := by
    obtain ⟨D,mD,hD,inc,down,pair⟩ :=
      downwardCodeHullStep I B.val hI B.property.1 B.property.2
    exact ⟨⟨D,mD,hD⟩,inc,down,pair⟩
  let a : ℕ → family := Nat.rec ⟨B,mB,hB⟩ (fun _ q => (pick q).choose)
  have hdwn (n : ℕ) :
      ∀ x∈(a (n+1)).val,∀ y,bitsSupport y ⊆ bitsSupport x → y ∈ (a n).val :=
    (pick (a n)).choose_spec.2.1
  have hp (n : ℕ) :
      ∀ x∈(a (n+1)).val,∀ y∈(a (n+1)).val,codeJoin (x,y) ∈ (a n).val :=
    (pick (a n)).choose_spec.2.2
  let C := ⋂ n,(a n).val
  have mC : MeasurableSet C := MeasurableSet.iInter (fun n => (a n).property.1)
  have hAC : I.codes ⊆ C := fun x hx => mem_iInter.mpr (fun n => (a n).property.2 hx)
  have dk {x y : Bits Ω} (hy : y ∈ C) (hxy : bitsSupport x ⊆ bitsSupport y) :
      x ∈ C := mem_iInter.mpr (fun n => hdwn n y (mem_iInter.mp hy (n+1)) x hxy)
  have pk {x y : Bits Ω} (hx : x ∈ C) (hy : y ∈ C) : codeJoin (x,y) ∈ C :=
    mem_iInter.mpr (fun n => hp n x (mem_iInter.mp hx (n+1)) y (mem_iInter.mp hy (n+1)))
  let J : BitIdeal Ω :=
    { sets := {s | boolCode s ∈ C}
      empty_mem := hAC (by simpa [BitIdeal.codes] using I.empty_mem)
      mono_mem := by
        intro s t h ht
        exact dk ht (by simpa using h)
      union_mem := by
        intro s t hs ht
        apply dk (pk hs ht)
        rw [codeJoin_support]
        simp }
  have eq : J.codes = C := by
    have ident (x : Bits Ω) : boolCode (bitsSupport x) = x := by
      funext i
      cases hi : x i <;> simp [bitsSupport,boolCode,hi]
    ext x
    change boolCode (bitsSupport x) ∈ C ↔ x ∈ C
    rw [ident]
  refine ⟨J,?_,?_,?_⟩
  · rw [BitIdeal.Borel,eq]
    exact mC
  · intro s hs
    exact hAC (by simpa [BitIdeal.codes] using hs)
  · rw [eq]
    exact hd.symm.mono_left (iInter_subset _ (0 : ℕ))

end InvariantsUniversality.PrimeExtension
