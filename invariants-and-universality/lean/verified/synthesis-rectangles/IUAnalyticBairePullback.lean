import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

namespace InvariantsUniversality.Chapter4.AnalyticBaire
open Set Filter Topology MeasureTheory Function
noncomputable section
set_option linter.unusedSectionVars false

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [BaireSpace X]

theorem meagre_disagreement_of_residualEq {S O : Set X} (h : S =ᵇ O) :
    IsMeagre {z : X | ¬(z∈S ↔ z∈O)} := by
  change {z : X | ¬(z∈S ↔ z∈O)}ᶜ ∈ residual _
  filter_upwards [Filter.eventuallyEqSet_iff.mp h] with z hz
  exact fun h' => h' hz

/-- A category hull of an arbitrary set. There is no regularity hypothesis on A. -/
theorem exists_category_hull (A : Set X) :
    ∃ H : Set X,BaireMeasurableSet H ∧ A⊆H ∧
      ∀ C : Set X,BaireMeasurableSet C → C⊆H → Disjoint C A → IsMeagre C := by
  obtain ⟨B,hBc,_,hB⟩ := TopologicalSpace.exists_countable_basis X
  let I := {W : Set X | W∈B ∧ IsMeagre (A∩W)}
  let _ : Countable I := (hBc.mono (fun _ h => h.1)).to_subtype
  let O := ⋃ W : I,W.val
  have hO : IsOpen O := isOpen_iUnion (fun W => hB.isOpen W.2.1)
  have hAO : IsMeagre (A∩O) := by
    rw [show A∩O = ⋃ W : I,A∩W.val by unfold O; rw [Set.inter_iUnion]]
    exact isMeagre_iUnion fun W => W.2.2
  have largest (W : Set X) (ho : IsOpen W) (hm : IsMeagre (A∩W)) : W⊆O := by
    intro x hx
    obtain ⟨U,hUB,hxU,hUW⟩ := hB.exists_subset_of_mem_open hx ho
    have hn : IsMeagre (A∩U) := hm.mono (inter_subset_inter_right A hUW)
    exact mem_iUnion.mpr ⟨⟨U,hUB,hn⟩,hxU⟩
  let H := Oᶜ∪(A∩O)
  refine ⟨H,hO.baireMeasurableSet.compl.union hAO.baireMeasurableSet,?_,?_⟩
  · intro x hx
    by_cases hxo : x∈O
    · exact Or.inr ⟨hx,hxo⟩
    · exact Or.inl hxo
  · intro C mC sCH hCA
    obtain ⟨W,hoW,he⟩ := mC.residualEq_isOpen
    have hDiff := meagre_disagreement_of_residualEq he
    have hAW : IsMeagre (A∩W) := by
      apply hDiff.mono
      intro x hx e
      exact disjoint_left.mp hCA (e.mpr hx.2) hx.1
    have hWO := largest W hoW hAW
    have hCO : Disjoint C O := disjoint_left.mpr fun x hx hxo => by
      rcases sCH hx with hn | ⟨ha,_⟩
      · exact hn hxo
      · exact disjoint_left.mp hCA hx ha
    have hWM : IsMeagre W := by
      apply hDiff.mono
      intro x hx e
      exact disjoint_left.mp hCO (e.mpr hx) (hWO hx)
    refine (hDiff.union hWM).mono fun x hx => ?_
    by_cases h : x∈W
    · exact Or.inr h
    · exact Or.inl fun e => h (e.mp hx)

theorem exists_category_hull_inside (A D : Set X) (mD : BaireMeasurableSet D) (hAD : A⊆D) :
    ∃ H : Set X,BaireMeasurableSet H ∧ A⊆H ∧ H⊆D ∧
      ∀ C : Set X,BaireMeasurableSet C → C⊆H → Disjoint C A → IsMeagre C := by
  obtain ⟨H,mH,hAH,hH⟩ := exists_category_hull A
  exact ⟨H∩D,mH.inter mD,fun _ h => ⟨hAH h,hAD h⟩,inter_subset_right,
    fun C mC hC => hH C mC (hC.trans inter_subset_left)⟩

#print axioms exists_category_hull
#print axioms exists_category_hull_inside

end
end InvariantsUniversality.Chapter4.AnalyticBaire

namespace InvariantsUniversality.Chapter4.AnalyticBaire
open Set Filter Topology MeasureTheory Function
noncomputable section
set_option linter.unusedSectionVars false

abbrev PrefixWord := Σ n : ℕ,Fin n→ℕ

def firstWord : PrefixWord := ⟨0,Fin.elim0⟩
abbrev appendDigit (p : PrefixWord) (i : ℕ) : PrefixWord := ⟨p.1+1,Fin.snoc p.2 i⟩

def wordCylinder (p : PrefixWord) : Set (ℕ→ℕ) :=
    {x | ∀ i : Fin p.1,x i.val=p.2 i}

theorem wordCylinder_first : wordCylinder firstWord=univ := by
  ext x
  exact ⟨fun _ => trivial,fun _ i => Fin.elim0 i⟩

theorem wordCylinder_children (p : PrefixWord) :
    wordCylinder p=⋃ i : ℕ,wordCylinder (appendDigit p i) := by
  obtain ⟨n,p⟩ := p
  ext x
  constructor
  · intro hx
    refine mem_iUnion.mpr ⟨x n,?_⟩
    change ∀ i : Fin (n+1),x i.val=Fin.snoc (α:=fun _=>ℕ) p (x n) i
    intro i
    refine Fin.lastCases (by rw [Fin.snoc_last];rfl) (fun j => ?_) i
    rw [Fin.snoc_castSucc]
    exact hx j
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    intro i
    have h := hk i.castSucc
    change x i.val=Fin.snoc (α:=fun _=>ℕ) p k i.castSucc at h
    rwa [Fin.snoc_castSucc] at h

def chosenBranch {X : Type*} (H : PrefixWord→Set X) (x : X)
    (h0 : x∈H firstWord) (grow : ∀ p,x∈H p → ∃ i,x∈H (appendDigit p i)) :
    (n : ℕ)→{w : Fin n→ℕ // x∈H ⟨n,w⟩}
  | 0 => ⟨Fin.elim0,h0⟩
  | n+1 =>
    let h := chosenBranch H x h0 grow n
    let e := grow ⟨n,h.val⟩ h.prop
    ⟨Fin.snoc h.val e.choose,e.choose_spec⟩

theorem chosenBranch_coherent {X : Type*} (H : PrefixWord→Set X) (x : X)
    (h0 : x∈H firstWord) (grow : ∀ p,x∈H p → ∃ i,x∈H (appendDigit p i)) :
    ∀ (n : ℕ) (i : Fin n),
    (chosenBranch H x h0 grow n).val i =
      (chosenBranch H x h0 grow (i.val+1)).val (Fin.last i.val) := by
  intro n
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine Fin.lastCases rfl (fun j => ?_) i
    change Fin.snoc (α:=fun _=>ℕ) (chosenBranch H x h0 grow n).val
      (grow ⟨n,(chosenBranch H x h0 grow n).val⟩ (chosenBranch H x h0 grow n).prop).choose j.castSucc=_
    rw [Fin.snoc_castSucc]
    exact ih j

/-- Nested closed images of the exact prefixes of a single infinite code
    can contain only that code's value. No compactness of a real fiber is assumed. -/
theorem continuous_prefix_closures_determine {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : (ℕ→ℕ)→X} (hf : Continuous f) (p : ℕ→ℕ) (y : X)
    (h : ∀ n,y∈closure (f '' wordCylinder ⟨n,fun i => p i.val⟩)) :
    y=f p := by
  by_contra hne
  obtain ⟨V,U,oV,oU,hy,hp,dVU⟩ := t2_separation hne
  obtain ⟨F,W,hW,hFU⟩ := isOpen_pi_iff.mp (oU.preimage hf) p hp
  let n := F.sup id+1
  have sF (i : ℕ) (hi : i∈F) : i<n :=
    Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi)
  have hSub : f '' wordCylinder ⟨n,fun i => p i.val⟩⊆U := by
    rintro _ ⟨x,hx,rfl⟩
    apply hFU
    intro i hi
    have e : x i=p i := hx ⟨i,sF i hi⟩
    exact e.symm ▸ (hW i hi).2
  obtain ⟨z,hz⟩ := (mem_closure_iff.mp (closure_mono hSub (h n))) V oV hy
  exact disjoint_left.mp dVU hz.1 hz.2

theorem continuous_range_baire {X : Type*} [TopologicalSpace X] [PolishSpace X]
    (f : (ℕ→ℕ)→X) (hf : Continuous f) : BaireMeasurableSet (range f) := by
  let A (p : PrefixWord) := f '' wordCylinder p
  have parents (p : PrefixWord) : A p=⋃ i : ℕ,A (appendDigit p i) := by
    unfold A
    rw [wordCylinder_children,image_iUnion]
  have zero : A firstWord=range f := by
    change f '' wordCylinder firstWord=range f
    rw [wordCylinder_first,image_univ]
  have h (p : PrefixWord) := exists_category_hull_inside (A p) (closure (A p))
    isClosed_closure.isOpen_compl.baireMeasurableSet.of_compl subset_closure
  choose H mH hAH hHC hHull using h
  let N := ⋃ p : PrefixWord,H p \ ⋃ i : ℕ,H (appendDigit p i)
  have pMeager (p : PrefixWord) : IsMeagre (H p \ ⋃ i : ℕ,H (appendDigit p i)) := by
    apply hHull p _ ((mH p).inter (BaireMeasurableSet.iUnion (fun i => mH (appendDigit p i))).compl)
      sdiff_subset
    apply disjoint_left.mpr
    intro x hx ha
    rw [parents] at ha
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    exact hx.2 (mem_iUnion.mpr ⟨i,hAH _ hi⟩)
  have hN : IsMeagre N := isMeagre_iUnion pMeager
  have Hgood : H firstWord \ N ⊆ range f := by
    intro x hx
    have grow (p : PrefixWord) (hp : x∈H p) : ∃ i,x∈H (appendDigit p i) := by
      by_contra he
      apply hx.2
      exact mem_iUnion.mpr ⟨p,hp,fun k => he (mem_iUnion.mp k)⟩
    let p := fun n => (chosenBranch H x hx.1 grow (n+1)).val (Fin.last n)
    have hx' (n : ℕ) : x∈closure (f '' wordCylinder ⟨n,fun i => p i.val⟩) := by
      have e : (chosenBranch H x hx.1 grow n).val = fun i => p i.val :=
        funext (chosenBranch_coherent H x hx.1 grow n)
      rw [← e]
      exact hHC _ (chosenBranch H x hx.1 grow n).prop
    exact ⟨p,(continuous_prefix_closures_determine hf p x hx').symm⟩
  have hp : range f⊆H firstWord := zero ▸ hAH firstWord
  have ae : (range f) =ᵇ H firstWord := by
    rw [Filter.eventuallyEqSet_iff]
    have ev : Nᶜ ∈ residual X := hN
    filter_upwards [ev] with x hx
    exact ⟨fun h => hp h,fun h => Hgood ⟨h,hx⟩⟩
  exact (mH firstWord).congr ae.symm

/-- Every actual analytic subset of a Polish space has the Baire property. -/
theorem analytic_baire {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {A : Set X} (hA : AnalyticSet A) : BaireMeasurableSet A := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f,hf,rfl⟩
  · exact isOpen_empty.baireMeasurableSet
  · exact continuous_range_baire f hf

/-- Literal 4.1.1 regularity premise for analytic relations, on every Polish
    test space and every continuous pair map. -/
theorem analytic_continuous_test_baire {X Z : Type*}
    [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Z] [PolishSpace Z]
    {A : Set (X×X)} (hA : AnalyticSet A) {g : Z→X×X} (hg : Continuous g) :
    BaireMeasurableSet (g ⁻¹' A) :=
  analytic_baire (hA.preimage hg)

#print axioms chosenBranch_coherent
#print axioms continuous_range_baire
#print axioms analytic_continuous_test_baire

end
end InvariantsUniversality.Chapter4.AnalyticBaire
