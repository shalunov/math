module
public import PrintedComparisonCumulativeSufficiency
@[expose] public section
open Set Function MeasureTheory Filter
open scoped Cardinal ENNReal
namespace InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
noncomputable section
open InvariantsAndUniversality.MeasureGeometry
open InvariantsAndUniversality.MeasureGeometry.LocalMultiplicity
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
universe u
variable {Y : Type*} [MeasurableSpace Y]

def canonicalTypeDomain (b : Cardinal.{u}→Y→Cardinal.{u}) (i : FullCanonicalSlot.{u}) : Set Y :=
  {x | b i.1 x=i.2.1}

def cardinalOrdEmbedding {a b : Cardinal.{u}} (h : a≤b) : a.ord.ToType↪b.ord.ToType :=
  Classical.choice ((Cardinal.le_def a.ord.ToType b.ord.ToType).1
    (by simpa only [Cardinal.mk_ord_toType] using h))

def canonicalPlace (i : FullCanonicalSlot.{u}) (k : Cardinal.{u}) (h : i.2.1≤k) : FullCanonicalSlot.{u} :=
  ⟨i.1,⟨k,cardinalOrdEmbedding h i.2.2⟩⟩

theorem canonicalPlace_injective_with_same_rank (i j : FullCanonicalSlot.{u})
    (h₀ : i.2.1=j.2.1) (k : Cardinal.{u}) (hi : i.2.1≤k) (hj : j.2.1≤k)
    (e : canonicalPlace i k hi=canonicalPlace j k hj) : i=j := by
  rcases i with ⟨σ,a,x⟩
  rcases j with ⟨τ,b,y⟩
  have st : σ=τ := congrArg Sigma.fst e
  subst τ
  change a=b at h₀
  subst b
  have e' : (⟨k,cardinalOrdEmbedding hi x⟩ : CanonicalCardinalSlot.{u})=
      ⟨k,cardinalOrdEmbedding hi y⟩ := eq_of_heq (Sigma.mk.inj_iff.1 e).2
  have xy : x=y := (cardinalOrdEmbedding hi).injective (eq_of_heq (Sigma.mk.inj_iff.1 e').2)
  subst y
  rfl

theorem canonical_exact_type_one_sided_matrix (μ : Measure Y)
    (a b : Cardinal.{u}→Y→Cardinal.{u})
    (ma : ∀ κ,@Measurable Y Cardinal.{u} _ ⊤ (a κ))
    (mb : ∀ κ,@Measurable Y Cardinal.{u} _ ⊤ (b κ))
    (ca : ∀ κ,(range (a κ)).Countable) (cb : ∀ κ,(range (b κ)).Countable)
    (h : ∀ κ,∀ᵐ x∂μ,a κ x≤b κ x) :
    Nonempty (TypedCutMatrix μ (canonicalTypeDomain a) (canonicalTypeDomain b) (fun i j=>i.1=j.1)) := by
  classical
  let ok (i j : FullCanonicalSlot.{u}) := ∃ hi : i.2.1≤j.2.1,canonicalPlace i j.2.1 hi=j
  let C (i j : FullCanonicalSlot.{u}) : Set Y :=
    if ok i j then canonicalTypeDomain a i∩canonicalTypeDomain b j else ∅
  have cu {i j : FullCanonicalSlot.{u}} {x : Y} (hx : x∈C i j) :
      ok i j ∧ x∈canonicalTypeDomain a i∩canonicalTypeDomain b j := by
    by_cases hh : ok i j
    · exact ⟨hh,by simpa only [C,ite_eq_left hh] using hx⟩
    · simp only [C,ite_eq_right hh,mem_empty_iff_false] at hx
  have ty {i j : FullCanonicalSlot.{u}} (hh : ok i j) : i.1=j.1 := by
    have e : (canonicalPlace i j.2.1 hh.choose).1=j.1 :=
      congrArg (fun z : FullCanonicalSlot.{u}=>z.1) hh.choose_spec
    exact e
  have rcap (i j : FullCanonicalSlot.{u}) (hp : ok i j) (d : Cardinal.{u}) (hd : j.2.1=d) :
      (if he : i.2.1≤d then canonicalPlace i d he else i)=j := by
    subst d
    simp only [dite_eq_left hp.choose,hp.choose_spec]
  have mD (B : Cardinal.{u}→Y→Cardinal.{u}) (mB : ∀ κ,@Measurable Y Cardinal.{u} _ ⊤ (B κ))
      (i : FullCanonicalSlot.{u}) : MeasurableSet (canonicalTypeDomain B i) :=
    mB i.1 (t:={i.2.1}) trivial
  refine ⟨⟨C,?_ ,fun _ _ _ hx=>(cu hx).2,?_,?_,?_,?_,?_,
    fun _ _ ⟨_,hx⟩=>ty (cu hx).1⟩⟩
  · intro i j
    by_cases hh : ok i j
    · simpa only [C,ite_eq_left hh] using (mD a ma i).inter (mD b mb j)
    · simp [C,hh]
  · intro i j k hj
    refine disjoint_left.2 fun x hx hy=>hj ?_
    obtain ⟨oj,_,hxj⟩ := cu hx
    obtain ⟨ok',_,hxk⟩ := cu hy
    have eTy := (ty oj).symm.trans (ty ok')
    have eRank : j.2.1=k.2.1 := (show b j.1 x=j.2.1 from hxj).symm.trans
        (eTy ▸ (show b k.1 x=k.2.1 from hxk))
    exact (rcap i j oj k.2.1 eRank).symm.trans (rcap i k ok' _ rfl)
  · intro j i k hi
    refine disjoint_left.2 fun x hx hy=>hi ?_
    obtain ⟨oj,hxi,_⟩ := cu hx
    obtain ⟨ok',hxk,_⟩ := cu hy
    have eTy := (ty oj).trans (ty ok').symm
    have eRank : i.2.1=k.2.1 := (show a i.1 x=i.2.1 from hxi).symm.trans
        (eTy ▸ (show a k.1 x=k.2.1 from hxk))
    exact canonicalPlace_injective_with_same_rank i k eRank _ oj.choose ok'.choose
      (oj.choose_spec.trans ok'.choose_spec.symm)
  · intro i
    let f (d : Cardinal.{u}) := if h : i.2.1≤d then canonicalPlace i d h else i
    refine ((cb i.1).image f).mono ?_
    rintro j ⟨x,hx⟩
    obtain ⟨oj,_,hz⟩ := cu hx
    have eq : b i.1 x=j.2.1 := (ty oj).symm ▸ hz
    exact ⟨j.2.1,⟨x,eq⟩,rcap i j oj _ rfl⟩
  · intro j
    let s := {i | (C i j).Nonempty}
    have inc : ∀ i : s,i.1.2.1∈range (a j.1) := by
      rintro ⟨i,x,hx⟩
      obtain ⟨hh,ha,_⟩ := cu hx
      exact ⟨x, (ty hh) ▸ ha⟩
    let e (i : s) : range (a j.1) := ⟨i.1.2.1,inc i⟩
    have inj : Injective e := by
      intro i k he
      obtain ⟨x,hx⟩ := i.2
      obtain ⟨y,hy⟩ := k.2
      have hi := (cu hx).1
      have hk := (cu hy).1
      apply Subtype.ext
      exact canonicalPlace_injective_with_same_rank i.1 k.1 (congrArg Subtype.val he) _
        hi.choose hk.choose (hi.choose_spec.trans hk.choose_spec.symm)
    let _ : Countable (range (a j.1)) := (ca j.1).to_subtype
    exact inj.countable
  · intro i
    apply measure_mono_null (t:={x | ¬a i.1 x≤b i.1 x}) _ (ae_iff.1 (h i.1))
    intro x hx hle
    have hi : i.2.1≤b i.1 x := (show a i.1 x=i.2.1 from hx.1) ▸ hle
    let j := canonicalPlace i (b i.1 x) hi
    have hj : ok i j := ⟨hi,rfl⟩
    apply hx.2
    refine mem_iUnion.mpr ⟨j,?_⟩
    simpa only [C,ite_eq_left hj] using (show x∈canonicalTypeDomain a i∩canonicalTypeDomain b j from
      ⟨hx.1,rfl⟩)

#print axioms canonical_exact_type_one_sided_matrix
end
end InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
