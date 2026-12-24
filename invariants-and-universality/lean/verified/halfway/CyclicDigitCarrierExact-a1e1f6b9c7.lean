module
public import CyclicStageGCDExact
public import LevelDivisionBorelFiniteSumExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators LevelDivision.Code
open Set Function MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

def intCyclicZMod (n : ℕ) : IntCyclic n →+ ZMod n :=
  cyclicLinear 1 (by simp [zsmul_eq_mul])

@[simp] theorem intCyclicZMod_mk (n : ℕ) (a : ℤ) :
    intCyclicZMod n (a : IntCyclic n) = (a : ZMod n) := by
  unfold intCyclicZMod
  rw [cyclicLinear_of,zsmul_eq_mul,mul_one]

theorem intCyclicZMod_injective (n : ℕ) : Injective (intCyclicZMod n) := by
  intro a b hab
  have h : intCyclicZMod n (a-b) = 0 := by rw [map_sub,hab,sub_self]
  apply sub_eq_zero.mp
  obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective (a-b)
  rw [← hz] at h ⊢
  rw [intCyclicZMod_mk,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  apply (QuotientAddGroup.eq_zero_iff z).mpr
  obtain ⟨q,hq⟩ := h
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨q,by simpa [mul_comm] using hq.symm⟩

theorem intCyclicZMod_surjective (n : ℕ) [NeZero n] : Surjective (intCyclicZMod n) := by
  intro x
  refine ⟨((x.val : ℤ) : IntCyclic n),?_⟩
  rw [intCyclicZMod_mk,Int.cast_natCast,ZMod.natCast_zmod_val]

abbrev cyclicDigits {X : Type*} (o : X → ℕ) : Type _ :=
  {z : X →₀ ℕ // ∀ i, z i < o i}

def digitEquiv {X : Type*} (o : X → ℕ) (h : ∀ i, 0 < o i) : CyclicSum o ≃ cyclicDigits o where
  toFun x :=
    ⟨finsuppAddEquivDFinsupp.symm (DFinsupp.mapRange (fun i a => (intCyclicZMod (o i) a).val)
      (fun i => by simp) x),fun i => by
        have : NeZero (o i) := ⟨(h i).ne'⟩
        exact ZMod.val_lt _⟩
  invFun z :=
    DFinsupp.mapRange (fun i (a : ℕ) => ((a : ℤ) : IntCyclic (o i))) (fun i => rfl)
      (finsuppAddEquivDFinsupp z.val)
  left_inv x := by
    ext i
    apply intCyclicZMod_injective
    have : NeZero (o i) := ⟨(h i).ne'⟩
    change intCyclicZMod (o i) (((intCyclicZMod (o i) (x i)).val : ℤ) : IntCyclic (o i)) = _
    rw [intCyclicZMod_mk,Int.cast_natCast,ZMod.natCast_zmod_val]
  right_inv z := by
    apply Subtype.ext
    ext i
    have : NeZero (o i) := ⟨(h i).ne'⟩
    change (intCyclicZMod (o i) (((z.val i : ℤ) : IntCyclic (o i)))).val = z.val i
    rw [intCyclicZMod_mk,Int.cast_natCast,ZMod.val_natCast_of_lt (z.property i)]

theorem digitEquiv_value {X : Type*} (o : X → ℕ) (h : ∀ i, 0 < o i)
    (x : CyclicSum o) (i : X) :
    (digitEquiv o h x).val i = (intCyclicZMod (o i) (x i)).val := rfl

theorem digitEquiv_symm_value {X : Type*} (o : X → ℕ) (h : ∀ i, 0 < o i)
    (x : cyclicDigits o) (i : X) :
    (digitEquiv o h).symm x i = ((x.val i : ℤ) : IntCyclic (o i)) := rfl


section Borel
variable {X : Type*} [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X]

def indexedDigits (g : X × ℕ → ℕ) (hg : ∀ i, g (i,0) = 0) (f : X →₀ ℕ) : X →₀ ℕ :=
  Finsupp.onFinset f.support (fun i => g (i,f i)) (fun i hi => by
    contrapose! hi
    rw [Finsupp.notMem_support_iff.mp hi,hg])

omit [LinearOrder X] [Inhabited X] [MeasurableSpace X] [StandardBorelSpace X] in
@[simp] theorem indexedDigits_val (g : X × ℕ → ℕ) (hg : ∀ i, g (i,0) = 0)
    (f : X →₀ ℕ) (i : X) : indexedDigits g hg f i = g (i,f i) := rfl

def indexedRawDigits (g : X × ℕ → ℕ) (p : Raw X ℕ) : Raw X ℕ :=
  (p.1,fun i => ((p.2 i).1,g (p.2 i)))

omit [MeasurableSpace X] [StandardBorelSpace X] in
theorem indexedRawDigits_pack (g : X × ℕ → ℕ) (h₀ : ∀ i, g (i,0) = 0)
    {p : Raw X ℕ} (hp : Valid p) : pack (indexedRawDigits g p) = indexedDigits g h₀ (pack p) := by
  ext x
  rw [indexedDigits_val]
  by_cases h : ∃ i : Fin p.1, (p.2 i.val).1 = x
  · obtain ⟨i,rfl⟩ := h
    rw [pack_eval_visible hp,pack_apply]
    change (∑ j : Fin p.1, if (p.2 j.val).1 = (p.2 i.val).1 then g (p.2 j.val) else 0) = _
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun e => hj (hp.1.injective e))
    · simp
  · rw [pack_eval_not_visible h,h₀]
    apply pack_eval_not_visible
    exact h

theorem indexedDigits_measurable (hX : MeasurableSet {p : X × X | p.1 < p.2})
    (g : X × ℕ → ℕ) (h₀ : ∀ i, g (i,0) = 0) (hg : Measurable g) : Measurable (indexedDigits g h₀) := by
  have h : Measurable (indexedRawDigits g) := measurable_fst.prodMk
    (Measurable.of_eval fun i => (rawEntry_measurable i).fst.prodMk (hg.comp (rawEntry_measurable i)))
  have hm := (pack_measurable hX).comp (h.comp (measurable_subtype_coe.comp
    (canonicalCode_measurable : Measurable ((canonicalCode : (X →₀ ℕ) ≃ Canonical X ℕ) : _ → _))))
  convert hm using 1
  funext f
  change indexedDigits g h₀ f = pack (indexedRawDigits g (canonicalCode f).val)
  rw [indexedRawDigits_pack g h₀ (canonicalCode f).property,pack_canonicalCode]

omit [StandardBorelSpace X] in
theorem cyclicDigits_valid_measurable (o : X → ℕ) (hpos : ∀ i, 0 < o i)
    (ho : Measurable o) :
    MeasurableSet {z : X →₀ ℕ | ∀ i, z i < o i} := by
  let test : Set (Raw X ℕ) := {p | ∀ k : ℕ, k < p.1 → (p.2 k).2 < o (p.2 k).1}
  have htest : MeasurableSet test := by
    refine measurable_forall _ (fun k => measurable_imp ?_ ?_)
    · exact measurable_fst (MeasurableSet.of_discrete : MeasurableSet {n : ℕ | k<n})
    · exact ((rawEntry_measurable k).snd.prodMk (ho.comp (rawEntry_measurable k).fst))
        (MeasurableSet.of_discrete : MeasurableSet {p : ℕ×ℕ | p.1<p.2})
  have he : {z : X →₀ ℕ | ∀ i, z i < o i} =
      (fun z => (canonicalCode z : Canonical X ℕ).val) ⁻¹' test := by
    ext z
    let p : Canonical X ℕ := canonicalCode z
    have eq : pack p.val = z := pack_canonicalCode z
    constructor
    · intro hz k hk
      have H := pack_eval_visible (i:=⟨k,hk⟩) p.property
      rw [eq] at H
      exact H ▸ hz _
    · intro hz i
      by_cases h : ∃ j : Fin p.val.1, (p.val.2 j).1 = i
      · obtain ⟨j,rfl⟩ := h
        rw [← eq,pack_eval_visible p.property]
        exact hz j j.isLt
      · rw [← eq,pack_eval_not_visible h]
        exact hpos _
  rw [he]
  exact (measurable_subtype_coe.comp canonicalCode_measurable) htest

theorem cyclicDigits_standardBorel (hX : MeasurableSet {p : X×X | p.1<p.2})
    (o : X → ℕ) (hpos : ∀ i, 0 < o i) (ho : Measurable o) : StandardBorelSpace (cyclicDigits o) := by
  let : StandardBorelSpace (X →₀ ℕ) := codedFinsupp_standardBorel hX
  exact (cyclicDigits_valid_measurable o hpos ho).standardBorel

end Borel

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.digitEquiv
#print axioms InvariantsUniversality.BorelTensors.cyclicDigits_standardBorel
