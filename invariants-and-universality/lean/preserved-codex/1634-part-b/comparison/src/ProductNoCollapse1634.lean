import ShortPartition1634
import Product1634
import Cohen1634

/-! §16.3.4. In a countably closed order followed by a constant ccc
order, a name of a value in the product can be covered by countably
many names in the first factor. This rules out new collapses even at
cardinals below the chain condition of the combined order. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634
open Cardinal Order EastonGround EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

/-- The converse to the short partition obstruction. Read the proposed
graph on checked ordinals and complete its fibers to total partitions. -/
theorem preserved_of_noShortPartition
    (h : ∀ (I : Type u), #I < κ → ∀ x : I → Index B (Color κ),
      (⨅ i, ⨆ j, (x j).piece i) = ⊥) : (cardinalCollapseTruth κ : B) = ⊥ := by
  let A : Name B := check (ordPreset κ.ord)
  refine bot_unique (iSup_le fun J => ?_)
  rw [checkedRoster_mem,iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun G => ?_
  let d := i.toOrd.val
  let D : Name B := check (ordPreset d)
  let c := SetFormula.bankFunctionTruth A D G
  have hf := functionalGraph_domain_congr A G J D
  have hc := coversGraph_domain_congr A G J D
  apply (le_inf ((inf_le_inf_left _ inf_le_left).trans hf)
    ((inf_le_inf_left _ inf_le_right).trans hc)).trans
  let f (j : d.ToType) (v : Color κ) := c ⊓ checkedGraphRead d κ.ord G j v
  choose g ht hg hfg using fun j =>
    totalize_partial i (f j) (checkedGraphRead_disjoint d κ.ord G c le_rfl j)
  let x (j : d.ToType) : Index B (Color κ) := ⟨g j,ht j,fun _ _ e => hg j _ _ e⟩
  have hi : #d.ToType < κ := (mk_toType d).trans_lt (lt_ord.mp i.toOrd.property)
  refine le_trans ?_ (h _ hi x).le
  refine le_iInf fun v => ?_
  let w : Name B := check (ordLabel κ.ord v)
  have hcov : SetFormula.bankCoverageTruth A D G ≤
      allNameSome D (fun j => mem (pair j w) G) := by
    have hw : mem w A = ⊤ := checkedRoster_mem_at _ _
    have hw' : SetFormula.bankCoverageTruth A D G ≤ mem w A ⇨ allNameSome D (fun j => mem (pair j w) G) := iInf_le _ w
    refine le_trans ?_ (le_himp_iff.mp hw')
    exact le_inf le_rfl (le_top.trans hw.ge)
  unfold D at hcov
  rw [allNameSome_checkOrdinal _ _ (predicate_graph G w)] at hcov
  apply (inf_le_inf_left c hcov).trans
  rw [inf_iSup_eq]
  exact iSup_mono fun j => hfg j v

variable {P Q : Type u} [Preorder P] [Preorder Q]

/-- A nonzero cell of a ccc partition has a countable index. The
injection is needed separately for each partition, with no common
bound on the union of their ground supports. -/
private theorem countableSupport
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (x : Index (PosetRO Q) (Color κ)) :
    #{i : Color κ // x.piece i ≠ ⊥} ≤ ℵ₀ := by
  let S := {i : Color κ // x.piece i ≠ ⊥}
  let f (i : S) := x.piece i.val
  have hi : Function.Injective f := by
    intro i j e
    by_contra h
    have hd : Disjoint (f i) (f j) := x.apart fun r => h (Subtype.ext r)
    rw [e,disjoint_self] at hd
    exact j.property hd
  rw [← mk_range_eq f hi]
  refine lt_succ_iff.mp (ro_cc hQ _ ?_ ?_)
  · rintro ⟨i,hi⟩
    exact i.property hi
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h
    exact x.apart fun r => h (congrArg f (Subtype.ext r))

/-- A countable list of old ordinal names bounding each product name.
The ordinal selected by the full name may depend on both coordinates. -/
theorem productCountableCover [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (x : Index (PosetRO (P × Q)) (Color κ)) :
    ∃ g : Color (ℵ₀ : Cardinal.{u}) → Color κ → PosetRO P,
      (∀ n i j, i ≠ j → Disjoint (g n i) (g n j)) ∧
      ∀ i, x.piece i ≤ leftLift Q (⨆ n, g n i) := by
  let Z := Index (PosetRO Q) (Color κ)
  obtain ⟨ξ,hξ⟩ := splitProduct_mix hP hQ x
  let S (a : Z) := {i : Color κ // a.piece i ≠ ⊥}
  have hcode (a : Z) : Nonempty (S a ↪ Color (ℵ₀ : Cardinal.{u})) :=
    (Cardinal.le_def _ _).mp ((countableSupport hQ a).trans_eq (mk_ord_toType ℵ₀).symm)
  let e (a : Z) := Classical.choice (hcode a)
  let hits (n : Color (ℵ₀ : Cardinal.{u})) (i : Color κ) (a : Z) :=
    ∃ h : a.piece i ≠ ⊥, e a ⟨i,h⟩ = n
  let g (n : Color (ℵ₀ : Cardinal.{u})) (i : Color κ) :=
    ⨆ a : {a // hits n i a}, ξ.piece a.val
  refine ⟨g,?_,?_⟩
  · intro n i j hij
    refine iSup_disjoint_iff.mpr fun a => disjoint_iSup_iff.mpr fun b => ξ.apart ?_
    intro hab
    obtain ⟨hi,he⟩ := a.property
    have hb : hits n j a.val := hab.symm ▸ b.property
    obtain ⟨hj,he'⟩ := hb
    exact hij (congrArg Subtype.val ((e a.val).injective (he.trans he'.symm)))
  · intro i
    rw [← hξ]
    refine iSup_le fun a => ?_
    by_cases h : a.piece i = ⊥
    · change _ ⊓ rightLift P (a.piece i) ≤ _
      rw [h,rightLift_bot,inf_bot_eq]
      exact bot_le
    · refine inf_le_left.trans (leftLift_mono Q ?_)
      exact le_iSup_of_le (e a ⟨i,h⟩)
        (le_iSup_of_le (⟨a,h,rfl⟩ : {a // hits _ i a}) le_rfl)

/-- If the product collapsed an uncountable κ by a map from I, the
old countable lists would collapse it by a map from I × ω. This argument
does not use the chain condition or size of the first forcing. -/
theorem productPreservedUncountable [Nonempty P] [Nonempty Q]
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hQ : DeltaCount.ChainCondition (succ ℵ₀) (@SparseNames.Compatible Q _))
    (hκ : ℵ₀ < κ) (hh : (cardinalCollapseTruth κ : PosetRO P) = ⊥) :
    (cardinalCollapseTruth κ : PosetRO (P × Q)) = ⊥ := by
  refine preserved_of_noShortPartition fun I hI x => ?_
  choose g hu hg using fun i => productCountableCover hP hQ (x i)
  let N := Color (ℵ₀ : Cardinal.{u})
  have hsize : #(I × N) < κ := by
    rw [mk_prod,lift_id,lift_id,show #N = ℵ₀ from mk_ord_toType _]
    exact (mul_le_max _ _).trans_lt (max_lt (max_lt hI hκ) hκ)
  let f (t : I × N) := g t.1 t.2
  have hbot := noShortMatrix hh hsize f (fun t => hu t.1 t.2)
  have hle : (⨅ v, ⨆ i, (x i).piece v) ≤ leftLift Q (⨅ v, ⨆ t, f t v) := by
    rw [leftLift_iInf]
    refine iInf_mono fun v => iSup_le fun i => (hg i v).trans (leftLift_mono Q ?_)
    exact iSup_le fun n => le_iSup (fun t => f t v) (i,n)
  rw [hbot,leftLift_bot] at hle
  exact bot_unique hle

/-- A finite family of names for naturals can be decided together
in the product, and a finite list cannot cover ω. -/
private theorem omegaPreserved (hcl : SparseSpectrum.ClosedBelow ℵ₀ P) :
    (cardinalCollapseTruth ℵ₀ : PosetRO P) = ⊥ := by
  refine preserved_of_noShortPartition fun I hI x => bot_unique ?_
  intro p hp
  obtain ⟨q,hq,f,hf⟩ := ro_decide_short _ hcl hI (fun i => (x i).piece) p
    (fun i => le_top.trans (x i).total.ge)
  have hn : ∃ n, n ∉ Set.range f := by
    by_contra! h
    have he := Set.eq_univ_of_forall h
    have hlt := (mk_range_le (f := f)).trans_lt hI
    rw [he,mk_univ,mk_ord_toType] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨n,hn⟩ := hn
  have ht := (condition_mono hq).trans (((condition_le_iff _ _).mpr hp).trans (iInf_le _ n))
  obtain ⟨r,hr,j,hj⟩ := condition_choose ht
  have hb := (le_inf ((condition_mono hr).trans (hf j)) hj).trans
    ((x j).apart (fun e => hn ⟨j,e⟩)).le_bot
  exact (roSet_bot r ((condition_le_iff _ _).mp hb)).elim

theorem productAddPreserved [Nonempty P] (θ : Cardinal.{u})
    (hP : SparseSpectrum.ClosedBelow (succ ℵ₀) P)
    (hh : ∀ μ : Cardinal.{u}, ℵ₀ ≤ μ → (cardinalCollapseTruth μ : PosetRO P) = ⊥)
    (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) :
    (cardinalCollapseTruth μ : PosetRO (P × Add θ)) = ⊥ := by
  rcases hμ.eq_or_lt with he | h
  · subst μ
    apply omegaPreserved
    intro o ho a ha
    obtain ⟨p,hp⟩ := hP o (ho.trans (lt_succ ℵ₀)) (fun i => (a i).1)
      (fun _ _ h => (ha h).1)
    have hright : SparseSpectrum.ClosedBelow ℵ₀ (Add θ) :=
      IU1637Cohen.closedBelow isRegular_aleph0
    obtain ⟨q,hq⟩ := hright o ho (fun i => (a i).2) (fun _ _ h => (ha h).2)
    exact ⟨(p,q),fun i => ⟨hp i,hq i⟩⟩
  · exact productPreservedUncountable hP (add_ccc θ) h (hh μ h.le)

end IU1634
end
