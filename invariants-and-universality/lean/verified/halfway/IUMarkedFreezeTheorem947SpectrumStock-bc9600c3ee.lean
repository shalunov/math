import IUMarkedFreezeTheorem947Stock
import MarkedCofinal
import CompactProduct

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open JPCube (Cantor)
open MarkedRoster (Row)
open scoped Topology

abbrev RawRoster := ℕ → Cantor

def DiffCert (i j n : ℕ) (a : RawRoster) : Prop :=
  if i = j then n = 0 else
    (∀ k < n, a i k = a j k) ∧ a i n ≠ a j n

theorem diffCert_clopen (i j n : ℕ) : IsClopen {a | DiffCert i j n a} := by
  by_cases h : i = j
  · by_cases hn : n = 0
    · simpa [DiffCert,h,hn] using (isClopen_univ : IsClopen (univ : Set RawRoster))
    · simpa [DiffCert,h,hn] using (isClopen_empty : IsClopen (∅ : Set RawRoster))
  · have ce (q k : ℕ) : Continuous (fun a : RawRoster => a q k) :=
      (continuous_apply k).comp (continuous_apply q)
    have hb (k : ℕ) : IsClopen {a : RawRoster | a i k = a j k} := by
      let m : RawRoster → Bool × Bool := fun a => (a i k,a j k)
      have hm : Continuous m := (ce i k).prodMk (ce j k)
      have hs : IsClopen {b : Bool × Bool | b.1 = b.2} :=
        ⟨isClosed_discrete _,isOpen_discrete _⟩
      exact hs.preimage hm
    have hh : {a | DiffCert i j n a} =
        ((⋂ k ∈ {k | k < n}, {a : RawRoster | a i k = a j k}) ∩
          {a : RawRoster | a i n = a j n}ᶜ) := by
      ext a
      simp [DiffCert,h]
    rw [hh]
    refine ⟨(isClosed_iInter fun k => isClosed_iInter fun _ => (hb k).isClosed).inter
      (hb n).compl.isClosed,?_⟩
    exact ((Set.finite_lt_nat n).isOpen_biInter fun k _ => (hb k).isOpen).inter
      (hb n).compl.isOpen

theorem diffCert_unique {a : RawRoster} {i j n m : ℕ}
    (h : DiffCert i j n a) (h' : DiffCert i j m a) : n = m := by
  by_cases he : i = j
  · simp only [DiffCert,ite_eq_left he] at h h'
    exact h.trans h'.symm
  · simp only [DiffCert,ite_eq_right he] at h h'
    rcases lt_trichotomy n m with hl | he | hl
    · exact (h.2 (h'.1 n hl)).elim
    · exact he
    · exact (h'.2 (h.1 m hl)).elim

theorem exists_diff (a : Row) (i j : ℕ) (hij : i ≠ j) : ∃ n, a.val i n ≠ a.val j n := by
  by_contra! h
  exact hij (a.property (funext h))

noncomputable def diffIndex (a : Row) (i j : ℕ) : ℕ := by
  classical
  exact if h : i = j then 0 else Nat.find (exists_diff a i j h)

theorem diffIndex_cert (a : Row) (i j : ℕ) : DiffCert i j (diffIndex a i j) a.val := by
  classical
  by_cases h : i = j
  · simp [DiffCert,diffIndex,h]
  · simpa only [DiffCert,ite_eq_right h,diffIndex,dite_eq_right h] using
      (show (∀ k < Nat.find (exists_diff a i j h), a.val i k = a.val j k) ∧
          a.val i (Nat.find (exists_diff a i j h)) ≠ a.val j (Nat.find (exists_diff a i j h)) from
        ⟨fun k hk => Classical.not_not.mp (Nat.find_min _ hk),Nat.find_spec (exists_diff a i j h)⟩)

theorem continuous_diffIndex (i j : ℕ) : Continuous (fun a : Row => diffIndex a i j) := by
  apply continuous_discrete_rng.mpr
  intro n
  have h : (fun a : Row => diffIndex a i j) ⁻¹' {n} =
      Subtype.val ⁻¹' {a | DiffCert i j n a} := by
    ext a
    change diffIndex a i j = n ↔ DiffCert i j n a.val
    exact ⟨fun hp => hp ▸ diffIndex_cert a i j, diffCert_unique (diffIndex_cert a i j)⟩
  rw [h]
  exact (diffCert_clopen i j n).isOpen.preimage continuous_subtype_val

def ValidCodes : Set (RawRoster × (ℕ × ℕ → ℕ)) :=
  {p | ∀ i j, DiffCert i j (p.2 (i,j)) p.1}

theorem closed_validCodes : IsClosed ValidCodes := by
  have h : ValidCodes = ⋂ i : ℕ, ⋂ j : ℕ, ⋂ n : ℕ,
      ((fun p : RawRoster × (ℕ × ℕ → ℕ) => p.2 (i,j)) ⁻¹' {n})ᶜ ∪
        Prod.fst ⁻¹' {a | DiffCert i j n a} := by
    ext p
    simp only [ValidCodes,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff,
      mem_preimage,mem_singleton_iff]
    constructor
    · intro hp i j n
      by_cases he : p.2 (i,j) = n
      · exact Or.inr (he ▸ hp i j)
      · exact Or.inl he
    · exact fun hp i j => (hp i j _).resolve_left (not_not.mpr rfl)
  rw [h]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun n =>
    ((isOpen_discrete _).preimage ((continuous_apply (i,j)).comp continuous_snd)).isClosed_compl.union
      ((diffCert_clopen i j n).isClosed.preimage continuous_fst)

theorem validCodes_injective (p : ValidCodes) : Injective p.val.1 := by
  intro i j h
  by_contra hne
  have hd := p.property i j
  exact (show p.val.1 i (p.val.2 (i,j)) ≠ p.val.1 j (p.val.2 (i,j)) by
    exact (by simpa only [DiffCert,ite_eq_right hne] using hd : _ ∧ _).2) (congrFun h _)

noncomputable def rowCodesHomeo : Row ≃ₜ ValidCodes where
  toEquiv := {
    toFun := fun a => ⟨(a.val,fun p => diffIndex a p.1 p.2),fun i j => diffIndex_cert a i j⟩
    invFun := fun p => ⟨p.val.1,validCodes_injective p⟩
    left_inv := fun _ => rfl
    right_inv := by
      intro p
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      funext q
      exact diffCert_unique (diffIndex_cert ⟨p.val.1,validCodes_injective p⟩ q.1 q.2)
        (p.property q.1 q.2) }
  continuous_toFun := (continuous_subtype_val.prodMk
    (continuous_pi fun p : ℕ × ℕ => continuous_diffIndex p.1 p.2)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

theorem polishRoster : PolishSpace Row := by
  let : PolishSpace (RawRoster × (ℕ × ℕ → ℕ)) := PolishSpace.mk
  let : PolishSpace ValidCodes := closed_validCodes.polishSpace
  exact rowCodesHomeo.isClosedEmbedding.polishSpace

#print axioms polishRoster
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open Set Function Filter MeasureTheory TopologicalSpace
open MarkedRoster (Row R Base Marked T HeadT headMarked)
open CompactRectangles (Candidate)
open scoped Topology

def RowProfile (K : Candidate Row) : Prop :=
  ∃ f : Row → K.val, Measurable f ∧ (∀ a b, R ((f a).val) ((f b).val) ↔ R a b) ∧
    ∀ a b, (f a).val.val 0 = (f b).val.val 0 ↔ a.val 0 = b.val 0

theorem rowProfile_cofinal : CompactProduct.LocallyCofinal RowProfile := by
  intro V hV hVn D hDB hD
  obtain ⟨K,hK,hS⟩ := MarkedCompact.rowFamily_cofinal hV hVn hD
  obtain ⟨f,_,hf,hR,hH⟩ := MarkedCompact.rowFamily_carrier hK
  let g (x : Row) : (CompactProduct.ambientCandidate K).val :=
    ⟨(f x).val.val,⟨(f x).val,(f x).property,rfl⟩⟩
  have hG : Measurable g :=
    (measurable_subtype_coe.comp (measurable_subtype_coe.comp hf)).subtype_mk
  exact ⟨K,⟨g,hG,hR,hH⟩,hS⟩

theorem headMarked_retains_nonmeagre (A : Set Base) (hAB : MeasurableSet A)
    (hA : ¬ IsMeagre A) :
    ∃ e : Base → Base, Measurable e ∧ range e ⊆ A ∧ ∀ x y, HeadT x y ↔ HeadT (e x) (e y) := by
  let : PolishSpace Row := polishRoster
  let : SecondCountableTopology Row := secondCountableRow
  let : BorelSpace Row := inferInstance
  let : BorelSpace Base := (inferInstance : BorelSpace (ℕ → Row))
  obtain ⟨V,hV,hAV⟩ := hAB.residualEq_isOpen
  have hVn : V.Nonempty := by
    by_contra h
    apply hA
    change ∀ᶠ x in residual _, x ∉ A
    filter_upwards [eventuallyEqSet_iff.mp hAV] with x hx
    exact fun h' => h ⟨x,hx.mp h'⟩
  let D : Set V := Subtype.val ⁻¹' A
  have hD : D ∈ residual V := by
    have h := residual_preimage_open
      (continuous_subtype_val : Continuous (Subtype.val : V → Base))
      hV.isOpenEmbedding_subtypeVal.isOpenMap
      (eventuallyEqSet_iff.mp hAV)
    filter_upwards [h] with v hv
    exact hv.mpr v.property
  obtain ⟨K,⟨L,hL,hKL⟩,hKD⟩ := CompactProduct.local_fusion_of_any_profiles
    (fun _ : ℕ => RowProfile) (fun _ => rowProfile_cofinal) hV hVn hD
  choose p hp hP_R hP_H using hL
  let e (a : Base) (i : ℕ) : Row := (p i (a i)).val
  refine ⟨e,measurable_pi_iff.mpr (fun i =>
    (measurable_subtype_coe.comp (hp i)).comp (measurable_pi_apply i)),?_ ,?_⟩
  · rintro _ ⟨a,rfl⟩
    have hK : e a ∈ (CompactProduct.ambientCandidate K).val := by
      rw [hKL]
      exact fun i _ => (p i (a i)).property
    obtain ⟨z,hz,hze⟩ := hK
    exact hze ▸ hKD hz
  · intro a b
    change ((∀ i, R (a i) (b i)) ∧ MarkedRoster.eventuallyEqual
        (fun i => (a i).val 0) (fun i => (b i).val 0)) ↔
      ((∀ i, R (e a i) (e b i)) ∧ MarkedRoster.eventuallyEqual
        (fun i => (e a i).val 0) (fun i => (e b i).val 0))
    exact and_congr (forall_congr' fun i => (hP_R i (a i) (b i)).symm)
      (exists_congr fun n => forall_congr' fun i => imp_congr_right fun _ => (hP_H i (a i) (b i)).symm)

theorem t_has_meager_spectrum_presentation :
    PolishSpace Base ∧ BorelRed T.r HeadT.r ∧ BorelRed HeadT.r T.r ∧
      ∀ A : Set Base, MeasurableSet A → ¬ IsMeagre A →
        ∃ f : Base → Base, Measurable f ∧ range f ⊆ A ∧
          ∀ x y, HeadT x y ↔ HeadT (f x) (f y) := by
  let : PolishSpace Row := polishRoster
  exact ⟨PolishSpace.mk,
    ⟨MarkedRoster.moveMarkToHead,MarkedRoster.measurable_moveMarkToHead,
      MarkedRoster.moveMarkToHead_reduces⟩,
    ⟨headMarked,MarkedRoster.measurable_headMarked,fun _ _ => Iff.rfl⟩,
    headMarked_retains_nonmeagre⟩

/-- Full printed 9.4.7, including that its witness lies in the Borel meager spectrum. -/
theorem kanovei_stronger_dichotomy_spectral :
    MeasurableSet {p : Marked × Marked | T p.1 p.2} ∧
    (PolishSpace Base ∧ BorelRed T.r HeadT.r ∧ BorelRed HeadT.r T.r ∧
      ∀ A : Set Base, MeasurableSet A → ¬ IsMeagre A →
        ∃ f : Base → Base, Measurable f ∧ range f ⊆ A ∧
          ∀ x y, HeadT x y ↔ HeadT (f x) (f y)) ∧
    BorelRed T.r EOneThree ∧ ¬ BorelRed T.r CubeTrace.E3 ∧
    ¬ BorelRed EOne T.r ∧ ¬ BorelRed actualTPower EOneThree :=
  ⟨kanovei_stronger_dichotomy_counterexample.1,t_has_meager_spectrum_presentation,
    kanovei_stronger_dichotomy_counterexample.2⟩

#print axioms headMarked_retains_nonmeagre
#print axioms kanovei_stronger_dichotomy_spectral
end InvariantsUniversality.MarkedFreeze
