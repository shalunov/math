
import IUPrintedInjectivePrefixTail
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.BaireMeasurable

/-! Kuratowski–Ulam and the literal independent pair space for the
printed generic tests in Chapter 4. -/
universe u
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Filter Topology TopologicalSpace Order
noncomputable section

/-- The dense-open section test used for each finite substitution of old
payloads into fresh slots. -/
theorem eventually_denseOpen_sections {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] {O : Set (X × Y)}
    (ho : IsOpen O) (hd : Dense O) :
    ∀ᶠ x : X in residual X, IsOpen {y : Y | (x,y) ∈ O} ∧ Dense {y : Y | (x,y) ∈ O} := by
  let K := {V : Set Y // V ∈ countableBasis Y ∧ V.Nonempty}
  have : Countable K := ((countable_countableBasis Y).mono
    (show {V : Set Y | V ∈ countableBasis Y ∧ V.Nonempty} ⊆ countableBasis Y
      from fun _ hV => hV.1)).to_subtype
  let Q (V : K) : Set X := Prod.fst '' (O ∩ (univ ×ˢ V.1))
  have hQ (V : K) : IsOpen (Q V) :=
    isOpenMap_fst _ (ho.inter (isOpen_univ.prod ((isBasis_countableBasis Y).isOpen V.2.1)))
  have hD (V : K) : Dense (Q V) := by
    apply dense_iff_inter_open.2
    intro U hu hU
    obtain ⟨⟨x,y⟩, hUV, hO⟩ := hd.inter_open_nonempty (U ×ˢ V.1)
      (hu.prod ((isBasis_countableBasis Y).isOpen V.2.1)) (hU.prod V.2.2)
    exact ⟨x,hUV.1,⟨(x,y), ⟨hO, mem_univ x,hUV.2⟩, rfl⟩⟩
  have hg : ∀ᶠ x in residual X, ∀ V, x ∈ Q V :=
    eventually_countable_forall.2 fun V => residual_of_dense_open (hQ V) (hD V)
  refine hg.mono fun x hx => ⟨ho.preimage (continuous_const.prodMk continuous_id), ?_⟩
  refine (isBasis_countableBasis Y).dense_iff.2 ?_
  intro V hV hN
  obtain ⟨⟨xx,y⟩,⟨hO,_,hy⟩, he⟩ := hx ⟨V,hV,hN⟩
  change xx = x at he
  exact ⟨y,hy,he ▸ hO⟩

theorem eventually_comeager_sections {X Y : Type*} [TopologicalSpace X] [BaireSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [BaireSpace (X × Y)]
    {O : Set (X × Y)} (hO : O ∈ residual (X × Y)) :
    ∀ᶠ x : X in residual X, {y : Y | (x,y) ∈ O} ∈ residual Y := by
  obtain ⟨G, hGO, hG, hD⟩ := mem_residual.mp hO
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hUD n : Dense (U n) := hD.mono (iInter_subset U n)
  have h : ∀ᶠ x in residual X, ∀ n,
      IsOpen {y : Y | (x,y) ∈ U n} ∧ Dense {y : Y | (x,y) ∈ U n} :=
    eventually_countable_forall.2 fun n => eventually_denseOpen_sections (hU n) (hUD n)
  refine h.mono fun x hx => Filter.mem_of_superset ?_ (fun _ hy => hGO hy)
  have hE : {y : Y | (x,y) ∈ ⋂ n, U n} = ⋂ n, {y : Y | (x,y) ∈ U n} := by
    ext y; simp
  change {y : Y | (x,y) ∈ ⋂ n, U n} ∈ residual Y
  rw [hE]
  exact countable_iInter_mem.mpr fun n => residual_of_dense_open (hx n).1 (hx n).2

/-- A test of all remaining coordinates, after the payloads on (I)
have been fixed. The topology is the genuine product topology. -/
abbrev selectedPayloads {ι : Type*} (A : ι → Type*) (I : Set ι) :=
  ∀ i : {i // i ∈ I}, A i.1

abbrev remainingPayloads {ι : Type*} (A : ι → Type*) (I : Set ι) :=
  ∀ i : {i // i ∉ I}, A i.1

def payloadSplit {ι : Type*} (A : ι → Type*) [∀ i, TopologicalSpace (A i)]
    (I : Set ι) : (∀ i, A i) ≃ₜ selectedPayloads A I × remainingPayloads A I := by
  classical
  exact Homeomorph.piEquivPiSubtypeProd (· ∈ I) A

/-- Exact finite-payload category requirement: a generic tuple in the
specified slots leaves every given dense-open requirement dense-open
on the remaining slots. Finite sets are not needed in this direction. -/
theorem simultaneous_payload_sections {ι : Type*} (A : ι → Type*)
    [∀ i, TopologicalSpace (A i)] (I : Set ι) [SecondCountableTopology (remainingPayloads A I)]
    {J : Type*} [Countable J] (U : J → Set (∀ i, A i))
    (hU : ∀ j, IsOpen (U j)) (hD : ∀ j, Dense (U j)) :
    ∀ᶠ x : selectedPayloads A I in residual _, ∀ j,
      IsOpen {y : remainingPayloads A I | (payloadSplit A I).symm (x,y) ∈ U j} ∧
      Dense {y : remainingPayloads A I | (payloadSplit A I).symm (x,y) ∈ U j} := by
  refine eventually_countable_forall.2 fun j => ?_
  let F := payloadSplit A I
  exact eventually_denseOpen_sections ((hU j).preimage F.symm.continuous)
    ((show IsOpenQuotientMap F.symm from
      ⟨F.symm.surjective,F.symm.continuous,F.symm.isOpenMap⟩).dense_preimage_iff.mpr (hD j))

abbrev RawSuffix {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :=
  ∀ r : {r : Rank a // ¬ r.1 < k}, ℕ → (D.shape r.1).Entry

def rawPrefixSuffix {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :
    Diagram D ≃ₜ RawPrefix D k × RawSuffix D k :=
  payloadSplit (fun r : Rank a => ℕ → (D.shape r).Entry) {r | r.1 < k}

/-- The printed independent pair space shares raw prefix coordinates
and leaves the two suffixes freely independent. -/
abbrev IndependentPairData {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :=
  RawPrefix D k × RawSuffix D k × RawSuffix D k

def IndependentPairData.left {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) : Diagram D :=
  (rawPrefixSuffix D k).symm (p.1,p.2.1)

def IndependentPairData.right {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) : Diagram D :=
  (rawPrefixSuffix D k).symm (p.1,p.2.2)

theorem IndependentPairData.left_continuous {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :
    Continuous (IndependentPairData.left : IndependentPairData D k → Diagram D) :=
  (rawPrefixSuffix D k).symm.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))

theorem IndependentPairData.right_continuous {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) :
    Continuous (IndependentPairData.right : IndependentPairData D k → Diagram D) :=
  (rawPrefixSuffix D k).symm.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))


theorem rawPrefixSuffix_apply {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u})
    (x : Diagram D) :
    rawPrefixSuffix D k x = ((fun r : {r : Rank a // r.1 < k} => x r.1),
      (fun r : {r : Rank a // ¬ r.1 < k} => x r.1)) := rfl

theorem IndependentPairData.prefix_same {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) (r : Rank a) (hr : r.1 < k) : p.left r = p.right r := by
  have hL := congrArg Prod.fst ((rawPrefixSuffix D k).apply_symm_apply (p.1,p.2.1))
  have hR := congrArg Prod.fst ((rawPrefixSuffix D k).apply_symm_apply (p.1,p.2.2))
  have h := hL.trans hR.symm
  rw [rawPrefixSuffix_apply,rawPrefixSuffix_apply] at h
  exact congrFun h ⟨r,hr⟩

theorem IndependentPairData.left_openQuotientMap {a : Ordinal.{u}} (D : DiagramSpec a)
    (k : Ordinal.{u}) : IsOpenQuotientMap (IndependentPairData.left : IndependentPairData D k → Diagram D) := by
  have : Nonempty (RawSuffix D k) := ⟨fun r => distinctEntry (D.shape r.1)⟩
  let F := (rawPrefixSuffix D k).symm
  let R := (Homeomorph.prodAssoc (RawPrefix D k) (RawSuffix D k) (RawSuffix D k)).symm
  exact (show IsOpenQuotientMap F from ⟨F.surjective,F.continuous,F.isOpenMap⟩).comp
    (isOpenQuotientMap_fst.comp ⟨R.surjective,R.continuous,R.isOpenMap⟩)

theorem IndependentPairData.right_openQuotientMap {a : Ordinal.{u}} (D : DiagramSpec a)
    (k : Ordinal.{u}) : IsOpenQuotientMap (IndependentPairData.right : IndependentPairData D k → Diagram D) := by
  have : Nonempty (RawSuffix D k) := ⟨fun r => distinctEntry (D.shape r.1)⟩
  let F := (rawPrefixSuffix D k).symm
  let R := (Homeomorph.prodCongr (Homeomorph.refl (RawPrefix D k))
    (Homeomorph.prodComm (RawSuffix D k) (RawSuffix D k))).trans
      (Homeomorph.prodAssoc (RawPrefix D k) (RawSuffix D k) (RawSuffix D k)).symm
  exact (show IsOpenQuotientMap F from ⟨F.surjective,F.continuous,F.isOpenMap⟩).comp
    (isOpenQuotientMap_fst.comp ⟨R.surjective,R.continuous,R.isOpenMap⟩)

theorem IndependentPairData.prefix {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) : Prefix D k p.left p.right := by
  intro r hr
  have e := vertexEq_dependsOnPrefix D p.left p.right p.left p.left r
    (fun _ _ => rfl) (fun s hs => (p.prefix_same s (hs.trans_lt hr)).symm)
  constructor <;> intro i <;> exact ⟨i,(e i i).2
    ((readsFullVertex L hc D r).equivalence.refl (p.left,i))⟩

theorem IndependentPairData.suffixEntry {a : Ordinal.{u}} {D : DiagramSpec a} {k : Ordinal.{u}}
    (p : IndependentPairData D k) (r : Rank a) (hr : ¬ r.1 < k) :
    p.left r = p.2.1 ⟨r,hr⟩ ∧ p.right r = p.2.2 ⟨r,hr⟩ := by
  have hL := congrArg Prod.snd ((rawPrefixSuffix D k).apply_symm_apply (p.1,p.2.1))
  have hR := congrArg Prod.snd ((rawPrefixSuffix D k).apply_symm_apply (p.1,p.2.2))
  rw [rawPrefixSuffix_apply] at hL hR
  exact ⟨congrFun hL ⟨r,hr⟩,congrFun hR ⟨r,hr⟩⟩

theorem IndependentPairData.crossEntries_ne {a : Ordinal.{u}} (D : DiagramSpec a)
    (r : Rank a) (i j : ℕ) :
    ∀ᶠ p : IndependentPairData D r.1 in residual _, p.left r i ≠ p.right r j := by
  classical
  let S := {p : IndependentPairData D r.1 | p.left r i ≠ p.right r j}
  have hS : IsOpen S :=
    (isClosed_eq ((continuous_apply i).comp
      ((continuous_apply r).comp (IndependentPairData.left_continuous D r.1)))
      ((continuous_apply j).comp
        ((continuous_apply r).comp (IndependentPairData.right_continuous D r.1)))).isOpen_compl
  have hD : Dense S := by
    intro p
    let q : {s : Rank a // ¬ s.1 < r.1} := ⟨r,lt_irrefl _⟩
    let f (n : ℕ) : IndependentPairData D r.1 :=
      (p.1,p.2.1,Function.update p.2.2 q (Function.update (p.2.2 q) j
        (entryPerturb (D.shape r) (p.2.2 q j) (p.2.1 q i) n)))
    have h₃ : Tendsto (fun n => (f n).2.2) atTop (𝓝 p.2.2) := by
      apply tendsto_pi_nhds.2
      intro t
      by_cases ht : t = q
      · subst t
        apply tendsto_pi_nhds.2
        intro l
        by_cases hl : l = j
        · subst l
          simp only [f,Function.update_self]
          exact entryPerturb_tendsto _ _ _
        · simp only [f,Function.update_self,Function.update_of_ne hl]
          exact tendsto_const_nhds
      · simp only [f,Function.update_of_ne ht]
        exact tendsto_const_nhds
    have ht : Tendsto f atTop (𝓝 p) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds h₃)
    apply mem_closure_of_tendsto ht
    exact .of_forall fun n => by
      have h := (f n).suffixEntry r (lt_irrefl _)
      change (f n).left r i ≠ (f n).right r j
      rw [h.1,h.2]
      change p.2.1 q i ≠ Function.update p.2.2 q
        (Function.update (p.2.2 q) j (entryPerturb (D.shape r) (p.2.2 q j) (p.2.1 q i) n)) q j
      rw [Function.update_self, Function.update_self]
      exact (entryPerturb_ne _ _ _ _).symm
  exact residual_of_dense_open hS hD

/-- An actual first differing roster occurs generically at the chosen
rank. This is the independent pair model, not the augmented models. -/
theorem IndependentPairData.firstDifference {a : Ordinal.{u}} (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (D : DiagramSpec a) (r : Rank a) :
    ∀ᶠ p : IndependentPairData D r.1 in residual _,
      Prefix D r.1 p.left p.right ∧ ¬ rosterEq D p.left p.right r := by
  have : Countable (Rank a) := hc
  have hG := (printedGenericDiagrams_isGdelta D).preimage
    (IndependentPairData.left_continuous D r.1)
  have hD := (IndependentPairData.left_openQuotientMap D r.1).dense_preimage_iff.mpr
    (printedGenericDiagrams_dense D)
  have hLeft : ∀ᶠ p : IndependentPairData D r.1 in residual _,
      p.left ∈ printedGenericDiagrams D := by
    obtain ⟨U,hU,he⟩ := isGδ_iff_eq_iInter_nat.mp hG
    change IndependentPairData.left ⁻¹' printedGenericDiagrams D ∈ residual _
    rw [he]
    exact countable_iInter_mem.mpr fun n => residual_of_dense_open (hU n)
      (((show Dense (IndependentPairData.left ⁻¹' printedGenericDiagrams D) from hD).mono)
        (he.symm ▸ iInter_subset U n))
  have hSep : ∀ᶠ p : IndependentPairData D r.1 in residual _,
      ∀ j, p.left r 0 ≠ p.right r j :=
    eventually_countable_forall.2 fun j => IndependentPairData.crossEntries_ne D r 0 j
  filter_upwards [hLeft,hSep] with p hp hsep
  refine ⟨p.prefix L hc,?_⟩
  intro he
  obtain ⟨j,hc'⟩ := he.1 0
  apply hsep j
  refine entryEquality_of_shapeEq (D.shape r) (fun q => vertexEq D p.left p.right q.1)
    (fun q i j he => ?_) ((vertexEq_unfold D p.left p.right r 0 j).1 hc')
  have h := (vertexEq_dependsOnPrefix D p.left p.right p.left p.left q.1
    (fun _ _ => rfl) (fun s hs => (p.prefix_same s (hs.trans_lt q.2)).symm) i j).1 he
  exact printedGenericDiagrams_injective D r.1 hp q.1 q.2 i j h


/-- Transfer residual sets along an open continuous surjection. -/
theorem residual_preimage_of_openQuotientMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [BaireSpace Y] {f : X → Y} (F : IsOpenQuotientMap f)
    {V : Set Y} (hV : V ∈ residual Y) : f ⁻¹' V ∈ residual X := by
  obtain ⟨G,hGV,hG,hgd⟩ := mem_residual.mp hV
  obtain ⟨U,hU,rfl⟩ := isGδ_iff_eq_iInter_nat.mp hG
  apply Filter.mem_of_superset ?_ (Set.preimage_mono hGV)
  rw [Set.preimage_iInter]
  exact countable_iInter_mem.mpr fun n => residual_of_dense_open
    ((hU n).preimage F.continuous) (F.dense_preimage_iff.mpr (hgd.mono (iInter_subset _ _)))

def rawTailSuffix {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u}) (x : Diagram D) :
    RawTail D k x ≃ₜ RawSuffix D k where
  toFun z := (rawPrefixSuffix D k z.1).2
  invFun s := ⟨(rawPrefixSuffix D k).symm ((rawPrefixSuffix D k x).1,s),fun r hr => by
    have h := congrArg Prod.fst ((rawPrefixSuffix D k).apply_symm_apply ((rawPrefixSuffix D k x).1,s))
    rw [rawPrefixSuffix_apply,rawPrefixSuffix_apply] at h
    exact congrFun h ⟨r,hr⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply (rawPrefixSuffix D k).injective
    rw [(rawPrefixSuffix D k).apply_symm_apply]
    refine Prod.ext ?_ rfl
    rw [rawPrefixSuffix_apply,rawPrefixSuffix_apply]
    exact funext fun r => (z.2 r.1 r.2).symm
  right_inv s := congrArg Prod.snd
    ((rawPrefixSuffix D k).apply_symm_apply ((rawPrefixSuffix D k x).1,s))
  continuous_toFun := continuous_snd.comp ((rawPrefixSuffix D k).continuous.comp continuous_subtype_val)
  continuous_invFun := ((rawPrefixSuffix D k).symm.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _

theorem rawSuffixPolish {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u})
    [Countable (Rank a)] : PolishSpace (RawSuffix D k) := by
  have (r : {r : Rank a // ¬ r.1 < k}) : PolishSpace (D.shape r.1).Entry :=
    shapeEntryPolish (D.shape r.1)
  exact inferInstanceAs (PolishSpace (∀ r : {r : Rank a // ¬ r.1 < k}, ℕ → (D.shape r.1).Entry))

theorem rawPrefixPolish {a : Ordinal.{u}} (D : DiagramSpec a) (k : Ordinal.{u})
    [Countable (Rank a)] : PolishSpace (RawPrefix D k) := by
  have (r : {r : Rank a // r.1 < k}) : PolishSpace (D.shape r.1).Entry :=
    shapeEntryPolish (D.shape r.1)
  exact inferInstanceAs (PolishSpace (∀ r : {r : Rank a // r.1 < k}, ℕ → (D.shape r.1).Entry))

/-- The printed independent agreement test. If agreement has a comeager
set in that pair space, the entire prefix relation forces agreement on
a comeager set of individual diagrams. Applies to arbitrary tests that
happen to be residual, not only to Borel ones. -/
theorem independentAgreement_implies_onGeneric {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (k : Ordinal.{u})
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hAgree : {p : IndependentPairData (printedDiagramSpec S) k | E p.left p.right} ∈ residual _) :
    ∃ C : Set (Diagram (printedDiagramSpec S)), C ∈ residual _ ∧
      ∀ x ∈ C, ∀ y ∈ C, Prefix (printedDiagramSpec S) k x y → E x y := by
  let D := printedDiagramSpec S
  have : Countable (Rank a) := hc
  have : PolishSpace (Diagram D) := diagramPolish D
  have : PolishSpace (RawSuffix D k) := rawSuffixPolish D k
  have : PolishSpace (RawPrefix D k) := rawPrefixPolish D k
  have : Nonempty (RawSuffix D k) := ⟨fun r => distinctEntry (D.shape r.1)⟩
  let F := ((rawPrefixSuffix D k).prodCongr (Homeomorph.refl (RawSuffix D k))).trans
    (Homeomorph.prodAssoc (RawPrefix D k) (RawSuffix D k) (RawSuffix D k))
  have hAgree' : {q : Diagram D × RawSuffix D k | E q.1 ((rawTailSuffix D k q.1).symm q.2).1} ∈ residual _ := by
    have hh := residual_preimage_of_openQuotientMap F.isOpenQuotientMap hAgree
    apply Filter.mem_of_superset hh
    intro ⟨x,s⟩ ht
    change E (IndependentPairData.left (D:=D) (k:=k) (F (x,s)))
      (IndependentPairData.right (D:=D) (k:=k) (F (x,s))) at ht
    change E ((rawPrefixSuffix D k).symm (rawPrefixSuffix D k x))
      (((rawTailSuffix D k x).symm s).1) at ht
    change E x ((rawTailSuffix D k x).symm s).1
    simpa only [Homeomorph.symm_apply_apply] using ht
  have hSec := eventually_comeager_sections hAgree'
  let C := {x : Diagram D | x ∈ printedGenericDiagrams D ∧
    {s : RawSuffix D k | E x ((rawTailSuffix D k x).symm s).1} ∈ residual _}
  have hGen : ∀ᶠ x : Diagram D in residual _, x ∈ printedGenericDiagrams D :=
    genericDistinctEntries id D.shape
  refine ⟨C, hGen.and hSec, ?_⟩
  intro x hx y hy hxy
  have xi := printedGenericDiagrams_injective D k hx.1
  have yi := printedGenericDiagrams_injective D k hy.1
  obtain ⟨H,hH,_⟩ := printedInjectivePrefixTailHomeomorphism hc S x y xi yi hxy
  let U := ((rawTailSuffix D k x).symm.trans H).trans (rawTailSuffix D k y)
  have hp : ∀ᶠ s : RawSuffix D k in residual _, E y ((rawTailSuffix D k y).symm (U s)).1 :=
    residual_preimage_of_openQuotientMap U.isOpenQuotientMap hy.2
  have hpx : ∀ᶠ s : RawSuffix D k in residual _, E x ((rawTailSuffix D k x).symm s).1 := hx.2
  obtain ⟨s,hxs,hys⟩ := (dense_of_mem_residual (hpx.and hp)).nonempty
  have e : (rawTailSuffix D k y).symm (U s) = H ((rawTailSuffix D k x).symm s) := by
    simp [U]
  rw [e] at hys
  exact hE.trans hxs (hE.trans (hExt (hH _)) (hE.symm hys))

/-- If the chosen split is too early for agreement on a comeager set,
an independent dichotomy forces residual disagreement. -/
theorem independentGenericDisagreement {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (k : Ordinal.{u})
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hEarly : ¬ ∃ C : Set (Diagram (printedDiagramSpec S)), C ∈ residual _ ∧
      ∀ x ∈ C, ∀ y ∈ C, Prefix (printedDiagramSpec S) k x y → E x y)
    (hDich : {p : IndependentPairData (printedDiagramSpec S) k | E p.left p.right} ∈ residual _ ∨
      {p : IndependentPairData (printedDiagramSpec S) k | ¬ E p.left p.right} ∈ residual _) :
    {p : IndependentPairData (printedDiagramSpec S) k | ¬ E p.left p.right} ∈ residual _ :=
  hDich.resolve_left (fun h => hEarly (independentAgreement_implies_onGeneric hc S k E hE hExt h))


def freeLadderWarpIndex {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (s : Rank a) (n : ℕ) : ℕ ≃ ℕ :=
  (S.words s n).symm.trans ((wordWarp (g s) (n+1)).trans (S.words s n))

def freeWarpIndex {L : LadderSystem.{u}} {a : Ordinal.{u}} {S : PrintedSchedule L a}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (q : Rank a → ℕ ≃ ℕ) (r : Rank a) : ℕ ≃ ℕ := by
  classical
  exact if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    freeLadderWarpIndex S g o.limit o.index
  else q r

theorem freeWarpIndex_occurrence {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (q : Rank a → ℕ ≃ ℕ) {r : Rank a} (o : Occurrence L r) :
    freeWarpIndex (S:=S) g q r = freeLadderWarpIndex S g o.limit o.index := by
  have h : Nonempty (Occurrence L r) := ⟨o⟩
  rw [freeWarpIndex,dite_eq_left h]
  obtain he : Classical.choice h = o := (S.occurrenceSubsingleton r).elim _ _
  rw [he]

theorem freeWarpIndex_ladder {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (q : Rank a → ℕ ≃ ℕ) (s : Rank a) (hs : IsSuccLimit s.1)
    (n : ℕ) : freeWarpIndex (S:=S) g q (ladderRank (L:=L) s hs n) = freeLadderWarpIndex S g s n :=
  freeWarpIndex_occurrence (S:=S) g q (⟨s,hs,n,rfl⟩ : Occurrence L (ladderRank (L:=L) s hs n))

theorem freeWarpIndex_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (q : Rank a → ℕ ≃ ℕ) (r : Rank a) (p : ParentSpec r)
    (hp : parentSpec ((printedDiagramSpec S).shape r) = some p) (i : ℕ) :
    p.parent (freeWarpIndex (S:=S) g q r i) = freeWarpIndex (S:=S) g q p.rank.1 (p.parent i) := by
  rw [(printedDiagramAddressData S).nodeParent] at hp
  change (scheduleNode S r).parent = _ at hp
  by_cases h : Nonempty (Occurrence L r)
  · obtain ⟨⟨s,hs,n,hn⟩⟩ := h
    have e : ladderRank (L:=L) s hs n = r := Subtype.ext hn
    subst r
    cases n with
    | zero => rw [scheduleNode_limitZero S s hs] at hp; cases hp
    | succ n =>
      obtain ⟨he,hne⟩ := scheduleNode_limitLater S s hs n
      rw [hne] at hp
      let p' : ParentSpec (ladderRank (L:=L) s hs (n+1)) :=
        ⟨⟨ladderRank (L:=L) s hs n,he⟩,fun i =>
          S.words s n (Fin.init ((S.words s (n+1)).symm i))⟩
      change some p' = some p at hp
      have hpp : p = p' := (Option.some.inj hp).symm
      rw [hpp,freeWarpIndex_ladder]
      change S.words s n (Fin.init ((S.words s (n+1)).symm
        (freeLadderWarpIndex S g s (n+1) i))) =
        freeWarpIndex (S:=S) g q (ladderRank (L:=L) s hs n)
          (S.words s n (Fin.init ((S.words s (n+1)).symm i)))
      rw [freeWarpIndex_ladder]
      simp only [freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply,wordWarp_init]
  · have hne : scheduleNode S r = .plain := dite_eq_right h
    rw [hne] at hp
    cases hp

def freeWarpPath {a : Ordinal.{u}}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (s : Rank a) (_hs : IsSuccLimit s.1) :
    (ℕ → ℕ) ≃ₜ (ℕ → ℕ) :=
  pathWarpHomeomorph (g s)

theorem freeWarpIndex_path {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (q : Rank a → ℕ ≃ ℕ) (s : Rank a)
    (hs : IsSuccLimit s.1) (ladder : ℕ → Before s) (code : ∀ n, Word (n+1) ≃ ℕ)
    (he : (printedDiagramSpec S).shape s = .limit hs ladder code)
    (z : ℕ → ℕ) (n : ℕ) :
    prefixRead n (code n) (freeWarpPath g s hs z) =
      freeWarpIndex (S:=S) g q (ladder n).1 (prefixRead n (code n) z) := by
  have hc : Shape.limit hs (scheduleLadder L s hs) (S.words s) = Shape.limit hs ladder code :=
    (scheduleShape_limit S s hs).symm.trans he
  cases hc
  rw [freeWarpIndex_ladder]
  change S.words s n (pathPrefix (n+1) (pathWarp (g s) z)) =
    (freeLadderWarpIndex S g s n) (S.words s n (pathPrefix (n+1) z))
  simp only [pathWarp_prefix,freeLadderWarpIndex,Equiv.trans_apply,Equiv.symm_apply_apply]

/-- Independent local choices of child permutations and unaddressed
permutations give an actual reindexing of the literal scheduled diagram. -/
def freePrintedReindexing {L : LadderSystem.{u}} {a : Ordinal.{u}}
    {S : PrintedSchedule L a}
    (g : ∀ _s : Rank a, ∀ n, Word n → ℕ ≃ ℕ) (q : Rank a → ℕ ≃ ℕ) : RawReindexing (printedDiagramSpec S) where
  perm := freeWarpIndex (S:=S) g q
  paths := fun r hl _ _ _ => freeWarpPath g r hl
  parent := freeWarpIndex_parent (S:=S) g q
  path := freeWarpIndex_path (S:=S) g q



def rootChildWarp (f : ℕ ≃ ℕ) : ∀ n, Word n → ℕ ≃ ℕ
  | 0, _ => f
  | _+1, _ => Equiv.refl _

theorem first_wordWarp (f : ℕ ≃ ℕ) (n : ℕ) (w : Word (n+1)) :
    wordWarp (rootChildWarp f) (n+1) w 0 = f (w 0) := by
  induction n with
  | zero =>
    conv_lhs => rw [← Fin.snoc_init_self w,wordWarp_snoc]
    have e : (0 : Fin (0+1)) = Fin.last 0 := rfl
    rw [e,Fin.snoc_last]
    rfl
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self w,wordWarp_snoc]
    have e : (0 : Fin (n+1+1)) = (0 : Fin (n+1)).castSucc := rfl
    rw [e,Fin.snoc_castSucc,ih]
    rfl

def blockSwapFun (m i : ℕ) : ℕ := if i < m then i+m else if i < m+m then i-m else i

theorem blockSwap_involutive (m : ℕ) : Function.Involutive (blockSwapFun m) := by
  intro i
  by_cases h : i < m
  · have h₁ : ¬ i+m < m := by omega
    have h₂ : i+m < m+m := by omega
    simp only [blockSwapFun,ite_eq_left h,ite_eq_right h₁,ite_eq_left h₂]
    omega
  · by_cases h' : i < m+m
    · have h₁ : i-m < m := by omega
      simp only [blockSwapFun,ite_eq_right h,ite_eq_left h',ite_eq_left h₁]
      omega
    · simp [blockSwapFun,h,h']

def blockSwap (m : ℕ) : ℕ ≃ ℕ :=
  ⟨blockSwapFun m,blockSwapFun m,blockSwap_involutive m,blockSwap_involutive m⟩

theorem blockSwap_ge {m i : ℕ} (h : i < m) : m ≤ blockSwap m i := by
  change m ≤ blockSwapFun m i
  rw [blockSwapFun,ite_eq_left h]
  omega


def rankRootDigit {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (r : Rank a) (i : ℕ) : ℕ := by
  classical
  exact if h : Nonempty (Occurrence L r) then
    let o := Classical.choice h
    (S.words o.limit o.index).symm i 0
  else i

def printedRootReindexing {L : LadderSystem.{u}} {a : Ordinal.{u}} (S : PrintedSchedule L a)
    (f : ℕ ≃ ℕ) : RawReindexing (printedDiagramSpec S) :=
  freePrintedReindexing (S:=S) (fun _ => rootChildWarp f) (fun _ => f)

theorem printedRootReindexing_digit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (f : ℕ ≃ ℕ) (r : Rank a) (i : ℕ) :
    rankRootDigit S r ((printedRootReindexing S f).perm r i) = f (rankRootDigit S r i) := by
  classical
  change rankRootDigit S r (freeWarpIndex (S:=S) (fun _ => rootChildWarp f) (fun _ => f) r i) =
    f (rankRootDigit S r i)
  by_cases h : Nonempty (Occurrence L r)
  · rw [freeWarpIndex,dite_eq_left h]
    simp only [rankRootDigit,dite_eq_left h,freeLadderWarpIndex,Equiv.trans_apply,
      Equiv.symm_apply_apply,first_wordWarp]
  · simp only [freeWarpIndex,rankRootDigit,dite_eq_right h]

/-- A common actual tree reindexing can move finitely many vertex slots
off another finite set. The same map can act on both members of an
independent pair, preserving their common prefix. -/
theorem finiteRankDisplacement {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (B : Set (Rank a × ℕ)) (hB : B.Finite) :
    ∃ F : RawReindexing (printedDiagramSpec S),
      ∀ r i j, (r,i) ∈ B → (r,j) ∈ B → F.perm r i ≠ j := by
  let d : Rank a × ℕ → ℕ := fun ri => rankRootDigit S ri.1 ri.2
  obtain ⟨m,hm⟩ := (hB.image d).bddAbove
  let F := printedRootReindexing S (blockSwap (m+1))
  refine ⟨F,?_⟩
  intro r i j hi hj he
  have hi' : rankRootDigit S r i ≤ m := hm ⟨(r,i),hi,rfl⟩
  have hj' : rankRootDigit S r j ≤ m := hm ⟨(r,j),hj,rfl⟩
  have hl : m+1 ≤ blockSwap (m+1) (rankRootDigit S r i) := blockSwap_ge (Nat.lt_succ_of_le hi')
  have he' := (printedRootReindexing_digit S (blockSwap (m+1)) r i).symm
  change blockSwap (m+1) (rankRootDigit S r i) = rankRootDigit S r (F.perm r i) at he'
  rw [he',he] at hl
  omega


def rankwiseTransport {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {ι : Type*} (rank : ι → Rank a) (x : ∀ r : ι, ℕ → (D.shape (rank r)).Entry) :
    ∀ r : ι, ℕ → (D.shape (rank r)).Entry :=
  fun r i => F.entry (rank r) _ rfl (x r ((F.perm (rank r)).symm i))

theorem rankwiseTransport_continuous {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {ι : Type*} (rank : ι → Rank a) : Continuous (rankwiseTransport F rank) :=
  continuous_pi fun r => continuous_pi fun i => (F.entryContinuous (rank r) _ rfl).comp
    ((continuous_apply ((F.perm (rank r)).symm i)).comp (continuous_apply r))

theorem rankwiseTransport_inverse {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {ι : Type*} (rank : ι → Rank a) (x : ∀ r : ι, ℕ → (D.shape (rank r)).Entry) :
    rankwiseTransport F.inverse rank (rankwiseTransport F rank x) = x := by
  funext r i
  change F.inverse.entry (rank r) _ rfl
    (F.entry (rank r) _ rfl (x r ((F.perm (rank r)).symm (F.perm (rank r) i)))) = x r i
  rw [Equiv.symm_apply_apply,F.entryInverse]

theorem rankwiseTransport_inverse' {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {ι : Type*} (rank : ι → Rank a) (x : ∀ r : ι, ℕ → (D.shape (rank r)).Entry) :
    rankwiseTransport F rank (rankwiseTransport F.inverse rank x) = x := by
  funext r i
  change F.entry (rank r) _ rfl
    (F.inverse.entry (rank r) _ rfl (x r (F.perm (rank r) ((F.perm (rank r)).symm i)))) = x r i
  rw [Equiv.apply_symm_apply,F.inverseEntry]

def rankwiseHomeomorph {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {ι : Type*} (rank : ι → Rank a) :
    (∀ r : ι, ℕ → (D.shape (rank r)).Entry) ≃ₜ (∀ r : ι, ℕ → (D.shape (rank r)).Entry) where
  toFun := rankwiseTransport F rank
  invFun := rankwiseTransport F.inverse rank
  left_inv := rankwiseTransport_inverse F rank
  right_inv := rankwiseTransport_inverse' F rank
  continuous_toFun := rankwiseTransport_continuous F rank
  continuous_invFun := rankwiseTransport_continuous F.inverse rank

def IndependentPairData.reindex {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (k : Ordinal.{u}) : IndependentPairData D k ≃ₜ IndependentPairData D k :=
  (rankwiseHomeomorph F Subtype.val).prodCongr
    ((rankwiseHomeomorph F Subtype.val).prodCongr (rankwiseHomeomorph F Subtype.val))

theorem IndependentPairData.reindex_left {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {k : Ordinal.{u}} (p : IndependentPairData D k) :
    (reindex F k p).left = F.map p.left := by
  apply (rawPrefixSuffix D k).injective
  change rawPrefixSuffix D k ((rawPrefixSuffix D k).symm ((reindex F k p).1,(reindex F k p).2.1)) = _
  rw [(rawPrefixSuffix D k).apply_symm_apply,rawPrefixSuffix_apply]
  apply Prod.ext
  · funext r i
    have h := congrArg Prod.fst ((rawPrefixSuffix D k).apply_symm_apply (p.1,p.2.1))
    rw [rawPrefixSuffix_apply] at h
    have he : p.left r.1 = p.1 r := congrFun h r
    change F.entry r.1 _ rfl (p.1 r ((F.perm r.1).symm i)) =
      F.entry r.1 _ rfl (p.left r.1 ((F.perm r.1).symm i))
    rw [he]
  · funext r i
    have he := (p.suffixEntry r.1 r.2).1
    change F.entry r.1 _ rfl (p.2.1 r ((F.perm r.1).symm i)) =
      F.entry r.1 _ rfl (p.left r.1 ((F.perm r.1).symm i))
    rw [he]

theorem IndependentPairData.reindex_right {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    {k : Ordinal.{u}} (p : IndependentPairData D k) :
    (reindex F k p).right = F.map p.right := by
  apply (rawPrefixSuffix D k).injective
  change rawPrefixSuffix D k ((rawPrefixSuffix D k).symm ((reindex F k p).1,(reindex F k p).2.2)) = _
  rw [(rawPrefixSuffix D k).apply_symm_apply,rawPrefixSuffix_apply]
  apply Prod.ext
  · funext r i
    have h := congrArg Prod.fst ((rawPrefixSuffix D k).apply_symm_apply (p.1,p.2.2))
    rw [rawPrefixSuffix_apply] at h
    have he : p.right r.1 = p.1 r := congrFun h r
    change F.entry r.1 _ rfl (p.1 r ((F.perm r.1).symm i)) =
      F.entry r.1 _ rfl (p.right r.1 ((F.perm r.1).symm i))
    rw [he]
  · funext r i
    have he := (p.suffixEntry r.1 r.2).2
    change F.entry r.1 _ rfl (p.2.2 r ((F.perm r.1).symm i)) =
      F.entry r.1 _ rfl (p.right r.1 ((F.perm r.1).symm i))
    rw [he]

def prepareReindex {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (B : Set (Rank a × ℕ)) {ι : Type*} (rank : ι → Rank a)
    (x y : ∀ r : ι, ℕ → (D.shape (rank r)).Entry) :
    ∀ r : ι, ℕ → (D.shape (rank r)).Entry := by
  classical
  exact fun r i => if (rank r,i) ∈ B then x r i else
    F.inverse.entry (rank r) _ rfl (y r (F.perm (rank r) i))

theorem prepareReindex_left {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (B : Set (Rank a × ℕ)) {ι : Type*} (rank : ι → Rank a)
    (x y : ∀ r : ι, ℕ → (D.shape (rank r)).Entry)
    (r : ι) (i : ℕ) (h : (rank r,i) ∈ B) : prepareReindex F B rank x y r i = x r i := by
  rw [prepareReindex,ite_eq_left h]

theorem prepareReindex_right {a : Ordinal.{u}} {D : DiagramSpec a} (F : RawReindexing D)
    (B : Set (Rank a × ℕ))
    (hF : ∀ r i j, (r,i) ∈ B → (r,j) ∈ B → F.perm r i ≠ j)
    {ι : Type*} (rank : ι → Rank a) (x y : ∀ r : ι, ℕ → (D.shape (rank r)).Entry)
    (r : ι) (i : ℕ) (h : (rank r,i) ∈ B) :
    rankwiseTransport F rank (prepareReindex F B rank x y) r i = y r i := by
  let j := (F.perm (rank r)).symm i
  have hn : (rank r,j) ∉ B := fun hj => hF (rank r) j i hj h ((F.perm (rank r)).apply_symm_apply i)
  change F.entry (rank r) _ rfl (prepareReindex F B rank x y r j) = _
  rw [prepareReindex,ite_eq_right hn]
  change F.entry (rank r) _ rfl (F.inverse.entry (rank r) _ rfl (y r (F.perm (rank r) j))) = _
  rw [F.inverseEntry,(F.perm (rank r)).apply_symm_apply i]

/-- The independent pair action can move a point from any nonempty
open set into any other. To meet two finite tests, separate the tested
slots and paste the entries, using inverse transport at the second test. -/
theorem IndependentPairData.topologicallyTransitive {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (k : Ordinal.{u})
    (U V : Set (IndependentPairData (printedDiagramSpec S) k))
    (hU : IsOpen U) (hV : IsOpen V) (nU : U.Nonempty) (nV : V.Nonempty) :
    ∃ F : RawReindexing (printedDiagramSpec S), ∃ p ∈ U, reindex F k p ∈ V := by
  classical
  have : Countable (Rank a) := hc
  obtain ⟨rankNat,hinj⟩ := Countable.exists_injective_nat (Rank a)
  let B (n : ℕ) := {ri : Rank a × ℕ | rankNat ri.1 ≤ n ∧ ri.2 ≤ n}
  have hB (n : ℕ) : (B n).Finite := by
    have hf : Injective (Prod.map rankNat (id : ℕ → ℕ)) := hinj.prodMap injective_id
    exact (((finite_Iic n).prod (finite_Iic n)).preimage hf.injOn)
  choose F hF using fun n => finiteRankDisplacement S (B n) (hB n)
  obtain ⟨u,hu⟩ := nU
  obtain ⟨v,hv⟩ := nV
  have hEventually (r : Rank a) (i : ℕ) : ∀ᶠ n : ℕ in atTop, (r,i) ∈ B n :=
    (eventually_ge_atTop (max (rankNat r) i)).mono fun n hn =>
      ⟨(le_max_left _ _).trans hn,(le_max_right _ _).trans hn⟩
  have A {ι : Type (u+1)} (rank : ι → Rank a)
      (u' v' : ∀ r : ι, ℕ → ((printedDiagramSpec S).shape (rank r)).Entry) :
      Tendsto (fun n => prepareReindex (F n) (B n) rank u' v') atTop (𝓝 u') ∧
      Tendsto (fun n => rankwiseTransport (F n) rank (prepareReindex (F n) (B n) rank u' v'))
        atTop (𝓝 v') := by
    constructor
    · apply tendsto_pi_nhds.2
      intro r
      apply tendsto_pi_nhds.2
      intro i
      exact (tendsto_congr' ((hEventually (rank r) i).mono
        (fun n hn => prepareReindex_left (F n) (B n) rank u' v' r i hn))).2 tendsto_const_nhds
    · apply tendsto_pi_nhds.2
      intro r
      apply tendsto_pi_nhds.2
      intro i
      exact (tendsto_congr' ((hEventually (rank r) i).mono
        (fun n hn => prepareReindex_right (F n) (B n) (hF n) rank u' v' r i hn))).2 tendsto_const_nhds
  let p (n : ℕ) : IndependentPairData (printedDiagramSpec S) k :=
    (prepareReindex (F n) (B n) Subtype.val u.1 v.1,
      prepareReindex (F n) (B n) Subtype.val u.2.1 v.2.1,
      prepareReindex (F n) (B n) Subtype.val u.2.2 v.2.2)
  have hpu : Tendsto p atTop (𝓝 u) :=
    (A Subtype.val u.1 v.1).1.prodMk_nhds
      ((A Subtype.val u.2.1 v.2.1).1.prodMk_nhds (A Subtype.val u.2.2 v.2.2).1)
  have hpv : Tendsto (fun n => reindex (F n) k (p n)) atTop (𝓝 v) :=
    (A Subtype.val u.1 v.1).2.prodMk_nhds
      ((A Subtype.val u.2.1 v.2.1).2.prodMk_nhds (A Subtype.val u.2.2 v.2.2).2)
  obtain ⟨n, hnU, hnV⟩ := ((hpu.eventually (hU.mem_nhds hu)).and
    (hpv.eventually (hV.mem_nhds hv))).exists
  exact ⟨F n,p n,hnU,hnV⟩


/-- The category zero-one test in its literal topological form. -/
theorem residualDichotomy_of_transitive {X : Type*} [TopologicalSpace X] [BaireSpace X]
    (S : Set X) (hS : BaireMeasurableSet S) (A : Set (X ≃ₜ X))
    (hInv : ∀ F ∈ A, ∀ x, F x ∈ S ↔ x ∈ S)
    (hMix : ∀ U V : Set X, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ F ∈ A, ∃ x ∈ U, F x ∈ V) :
    S ∈ residual X ∨ Sᶜ ∈ residual X := by
  classical
  by_cases hs : S ∈ residual X
  · exact Or.inl hs
  right
  by_contra hn
  obtain ⟨U,hu,heU⟩ := hS.residualEq_isOpen
  obtain ⟨V,hv,heV⟩ := hS.compl.residualEq_isOpen
  have nU : U.Nonempty := nonempty_iff_ne_empty.mpr fun he => hn
    ((heU.mem_iff).mono fun _ h hx => by simpa [he] using h.mp hx)
  have nV : V.Nonempty := nonempty_iff_ne_empty.mpr fun he => hs
    ((heV.mem_iff).mono fun x h => by
      have h' : ¬ x ∉ S := fun hx => by simpa [he] using h.mp hx
      exact not_not.mp h')
  obtain ⟨F,hF,x,hx,hFx⟩ := hMix U V hu hv nU nV
  let W := U ∩ F ⁻¹' V
  have hW : IsOpen W := hu.inter (hv.preimage F.continuous)
  have hNW : W.Nonempty := ⟨x,hx,hFx⟩
  have hW' : ∀ᶠ y : X in residual _, F y ∈ Sᶜ ↔ F y ∈ V :=
    residual_preimage_of_openQuotientMap F.isOpenQuotientMap heV.mem_iff
  obtain ⟨y,hy,hSU,hSV⟩ := (dense_of_mem_residual (heU.mem_iff.and hW')).inter_open_nonempty W hW hNW
  exact (hSV.mpr hy.2) ((hInv F hF y).mpr (hSU.mpr hy.1))

theorem IndependentPairData.agreementDichotomy {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (k : Ordinal.{u})
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hBP : BaireMeasurableSet {p : IndependentPairData (printedDiagramSpec S) k | E p.left p.right}) :
    {p : IndependentPairData (printedDiagramSpec S) k | E p.left p.right} ∈ residual _ ∨
      {p : IndependentPairData (printedDiagramSpec S) k | ¬ E p.left p.right} ∈ residual _ := by
  have : Countable (Rank a) := hc
  have : PolishSpace (RawPrefix (printedDiagramSpec S) k) := rawPrefixPolish _ _
  have : PolishSpace (RawSuffix (printedDiagramSpec S) k) := rawSuffixPolish _ _
  have : BaireSpace (IndependentPairData (printedDiagramSpec S) k) := inferInstanceAs
    (BaireSpace (RawPrefix (printedDiagramSpec S) k × RawSuffix (printedDiagramSpec S) k ×
      RawSuffix (printedDiagramSpec S) k))
  refine residualDichotomy_of_transitive _ hBP (Set.range (fun F : RawReindexing (printedDiagramSpec S) =>
    IndependentPairData.reindex F k)) ?_ ?_
  · rintro _ ⟨F,rfl⟩ p
    change E (IndependentPairData.reindex F k p).left (IndependentPairData.reindex F k p).right ↔
      E p.left p.right
    rw [IndependentPairData.reindex_left,IndependentPairData.reindex_right]
    have hL : E p.left (F.map p.left) := hExt (F.prefixRelated p.left a)
    have hR : E p.right (F.map p.right) := hExt (F.prefixRelated p.right a)
    exact ⟨fun h => hE.trans hL (hE.trans h (hE.symm hR)),
      fun h => hE.trans (hE.symm hL) (hE.trans h hR)⟩
  · intro U V hu hv hU hV
    obtain ⟨F,p,hp,hq⟩ := IndependentPairData.topologicallyTransitive hc S k U V hu hv hU hV
    exact ⟨IndependentPairData.reindex F k,⟨F,rfl⟩,p,hp,hq⟩

/-- Exact printed conclusion on independent pairs: a split below any
sufficient generic cut has residual disagreement. The Baire hypothesis
is the pullback along the actual continuous pair chart. -/
theorem independentGenericDisagreement_baire {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Iio a)) (S : PrintedSchedule L a) (k : Ordinal.{u})
    (E : Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) → Prop)
    (hE : Equivalence E)
    (hExt : ∀ {x y}, Prefix (printedDiagramSpec S) a x y → E x y)
    (hEarly : ¬ ∃ C : Set (Diagram (printedDiagramSpec S)), C ∈ residual _ ∧
      ∀ x ∈ C, ∀ y ∈ C, Prefix (printedDiagramSpec S) k x y → E x y)
    (hBP : BaireMeasurableSet {p : IndependentPairData (printedDiagramSpec S) k | E p.left p.right}) :
    {p : IndependentPairData (printedDiagramSpec S) k | ¬ E p.left p.right} ∈ residual _ :=
  independentGenericDisagreement hc S k E hE hExt hEarly
    (IndependentPairData.agreementDichotomy hc S k E hE hExt hBP)

end
end InvariantsUniversality.Chapter4.Interval
