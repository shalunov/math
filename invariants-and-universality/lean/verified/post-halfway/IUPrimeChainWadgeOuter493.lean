import IUPrimeChainBoundedCofinalSources493

open Set Function MeasureTheory Ordinal Order Topology TopologicalSpace
open scoped Classical Topology
namespace InvariantsUniversality.PrimeChain
open PrimeExtension

/-- A fixed usable countable clopen basis, in the exact presentation. -/
structure ClopenReads (X : Type*) [TopologicalSpace X] where
  cell : ℕ→Set X
  clopen_cell : ∀ n,IsClopen (cell n)
  gives_opens : ∀ U : Set X,IsOpen U → ∀ x∈U,∃ n,x∈cell n ∧ cell n⊆U

noncomputable def ClopenReads.code {X : Type*} [TopologicalSpace X] (T : ClopenReads X) (x : X) : Cantor :=
  fun n=>(T.cell n).boolIndicator x

theorem ClopenReads.code_continuous {X : Type*} [TopologicalSpace X] (T : ClopenReads X) :
    Continuous T.code := by
  apply continuous_pi
  intro n
  exact (continuous_boolIndicator_iff_isClopen _).mpr (T.clopen_cell n)

theorem ClopenReads.extend_additive {X : Type*} [TopologicalSpace X] (T : ClopenReads X)
    {b : Ordinal.{0}} {S : Set X} (hS : PrimeSigma b S) :
    ∃ A : Set Cantor,PrimeSigma b A ∧ S=T.code ⁻¹' A := by
  induction hS with
  | openSet b S hS =>
    let C (n : ℕ) : Set Cantor := {p|p n=true}
    have oc (n : ℕ) : IsOpen (C n) :=
      (isOpen_discrete ({true} : Set Bool)).preimage
        (continuous_apply n : Continuous (fun p : Cantor=>p n))
    let A := ⋃ n,if T.cell n⊆S then C n else ∅
    have oA : IsOpen A := by
      apply isOpen_iUnion
      intro n
      split_ifs with h
      · exact oc n
      · exact isOpen_empty
    refine ⟨A,PrimeSigma.openSet b A oA,?_⟩
    ext x
    change x∈S ↔ T.code x∈A
    simp only [A,mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n,hc,hs⟩ := T.gives_opens S hS x hx
      exact ⟨n,by simp [hs,C,ClopenReads.code,← (T.cell n).mem_iff_boolIndicator x,hc]⟩
    · rintro ⟨n,h⟩
      split_ifs at h with hs
      · exact hs (by simpa [C,ClopenReads.code,← (T.cell n).mem_iff_boolIndicator x] using h)
      · exact False.elim h
  | countableUnion b c F hc hlt _ ih =>
    choose A hA heq using ih
    refine ⟨⋃ n,(A n)ᶜ,PrimeSigma.countableUnion b c A hc hlt hA,?_⟩
    simp only [preimage_iUnion,preimage_compl,← heq]

theorem ClopenReads.extend_multiplicative {X : Type*} [TopologicalSpace X] (T : ClopenReads X)
    {b : Ordinal.{0}} {S : Set X} (hS : PrimePi b S) :
    ∃ A : Set Cantor,PrimePi b A ∧ S=T.code ⁻¹' A := by
  obtain ⟨Q,hQ,eq⟩ := T.extend_additive hS
  refine ⟨Qᶜ,by simpa only [PrimePi,compl_compl] using hQ,?_⟩
  simpa only [preimage_compl,compl_compl] using congrArg (fun s : Set X=>sᶜ) eq

theorem naturalPath_of_prefix {x y : BaireTape} {n : ℕ}
    (h : ∀ i<n,x i=y i) : naturalPath x n=naturalPath y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show x n::naturalPath x n = y n::naturalPath y n
    rw [h n (Nat.lt_succ_self _), ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))]

def bairePrefixCell (u : List ℕ) : Set BaireTape := {x|naturalPath x u.length=u}

theorem bairePrefixCell_at_path (x : BaireTape) (n : ℕ) :
    bairePrefixCell (naturalPath x n) = PiNat.cylinder x n := by
  ext y
  change naturalPath y (naturalPath x n).length=naturalPath x n ↔ _
  rw [naturalPath_length]
  exact ⟨naturalPath_eq_prefix,naturalPath_of_prefix⟩

theorem bairePrefixCell_clopen (u : List ℕ) : IsClopen (bairePrefixCell u) := by
  by_cases h : (bairePrefixCell u).Nonempty
  · obtain ⟨x,hx⟩ := h
    change naturalPath x u.length=u at hx
    rw [← hx,bairePrefixCell_at_path]
    refine ⟨?_,PiNat.isOpen_cylinder (fun _ : ℕ=>ℕ) _ _⟩
    rw [PiNat.cylinder_eq_pi]
    exact isClosed_set_pi (fun _ _=>isClosed_singleton)
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isClopen_empty

theorem baire_has_clopen_reads : Nonempty (ClopenReads BaireTape) := by
  obtain ⟨e,he⟩ := exists_surjective_nat (List ℕ)
  refine ⟨⟨bairePrefixCell∘e,fun n=>bairePrefixCell_clopen (e n),?_⟩⟩
  intro U oU x hx
  obtain ⟨_,⟨z,n,rfl⟩,h,su⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).exists_subset_of_mem_open hx oU
  obtain ⟨i,hi⟩ := he (naturalPath z n)
  refine ⟨i,?_⟩
  simpa only [comp_apply,hi,bairePrefixCell_at_path] using And.intro h su

/-- One real outer ideal staying above the indicated rank in every proper
extension, and continuously reading each additive-rank test. -/
structure WadgeOuter (b : Ordinal.{0}) where
  ideal : BitIdeal ℕ
  proper : ideal.Proper
  finite : ideal.ContainsFinite
  borel : ideal.Borel
  high : ∀ T : BitIdeal ℕ,T.Proper → ideal.sets⊆T.sets → ¬PrimePi b T.codes
  universalRead : ∀ S : Set Cantor,PrimeSigma b S →
    ∃ f : Cantor→Cantor,Continuous f ∧ S=f ⁻¹' ideal.codes

theorem exists_wadgeOuter (a : Ordinal.{0}) (ha : 1≤a) (hcnt : a<ω₁) :
    Nonempty (WadgeOuter a) := by
  obtain ⟨U,hU⟩ := universal_at_countable_rank a ha hcnt
  let H := pairRead ⁻¹' U
  have hH : PrimeSigma a H := hU.1.preimage pairRead_continuous
  have hard (S : Set Cantor) (hS : PrimeSigma a S) :
      ∃ f : Cantor→Cantor,Continuous f ∧ S=f ⁻¹' H := by
    obtain ⟨p,hp⟩ := hU.2 S hS
    let c : Cantor→Cantor := fun x=>pairWrite (p,x)
    refine ⟨c,pairWrite_continuous.comp (continuous_const.prodMk continuous_id),?_⟩
    ext x
    change x∈S ↔ pairRead (pairWrite (p,x))∈U
    rw [pairRead_write,← hp]
    rfl
  have notPiH : ¬PrimePi a H := by
    intro h
    let B : Set Cantor := {x | (x,x)∈U}
    have hB : PrimePi a B := by
      have q := h.preimage (pairWrite_continuous.comp (continuous_id.prodMk continuous_id))
      convert q using 1
      ext x
      change (x,x)∈U ↔ pairRead (pairWrite (x,x))∈U
      rw [pairRead_write]
    obtain ⟨p,hp⟩ := hU.2 Bᶜ hB
    have eq : p∈B ↔ p∉B := by
      change p∈rankSection U p ↔ p∈Bᶜ
      rw [hp]
    have hn : p∉B := fun h=>(eq.mp h) h
    exact hn (eq.mpr hn)
  obtain ⟨I,f,hI,hFi,mI,fCont,reader⟩ := BitRealizer.every_borel_continuous_read_in_all_proper_extensions hH.measurableSet
  refine ⟨⟨I,hI,hFi,mI,?_,?_⟩⟩
  · intro T hT hinc rank
    apply notPiH
    rw [reader T hT hinc]
    exact rank.preimage fCont
  · intro S hS
    obtain ⟨r,rc,hr⟩ := hard S hS
    refine ⟨f∘r,fCont.comp rc,?_⟩
    rw [hr,reader I hI subset_rfl]
    rfl

def replicateOuter (x : Cantor) : Cantor := fun i=>x (jpRow i)

theorem continuous_replicateOuter : Continuous replicateOuter :=
  continuous_pi (fun _=>continuous_apply _)

theorem primeCompose_replicateOuter_zero {I J : BitIdeal ℕ} (hJ : J.Proper) (x : Cantor) :
    (primeCompose I J).Rel (replicateOuter x) (fun _=>false) ↔ x∈I.codes := by
  have t (n : ℕ) :
      rowTouches (bitsDiff (replicateOuter x) (fun _=>false)) n =
        if x n=true then Set.univ else ∅ := by
    ext m
    change (∃ k, x (jpRow (tripleIndex n m k)) ≠ false) ↔ _
    simp only [jpRow_tripleIndex]
    cases x n <;> simp
  have s : nonSmallRows J (bitsDiff (replicateOuter x) (fun _=>false)) = bitsSupport x := by
    ext n
    change rowTouches (bitsDiff (replicateOuter x) (fun _=>false)) n ∉ J.sets ↔ x n=true
    rw [t]
    cases x n
    · simp [J.empty_mem]
    · simpa using (show Set.univ ∉ J.sets from hJ)
  change nonSmallRows J (bitsDiff (replicateOuter x) (fun _=>false))∈I.sets ↔ bitsSupport x∈I.sets
  rw [s]

theorem WadgeOuter.reduces_additive {b : Ordinal.{0}} (O : WadgeOuter b) {J : BitIdeal ℕ}
    (hJ : J.Proper) {X : Type*} [TopologicalSpace X] (T : ClopenReads X)
    {S : Set X} (hS : PrimeSigma b S) :
    ∃ f : X→Cantor×Cantor,Continuous f ∧ S=f ⁻¹' {p | (primeCompose O.ideal J).Rel p.1 p.2} := by
  obtain ⟨A,hA,hExt⟩ := T.extend_additive hS
  obtain ⟨f,hf,eq⟩ := O.universalRead A hA
  refine ⟨fun x=>(replicateOuter (f (T.code x)),fun _=>false),
    (continuous_replicateOuter.comp (hf.comp T.code_continuous)).prodMk continuous_const,?_⟩
  rw [hExt,eq]
  ext x
  exact (primeCompose_replicateOuter_zero hJ (f (T.code x))).symm

end InvariantsUniversality.PrimeChain
