import IUMarkedSoleckiCompactStock

namespace InvariantsUniversality.MarkedFreeze.Solecki
open Set Filter Function Topology TopologicalSpace MeasureTheory
open JPCube (Cantor)
open Chapter4.AnalyticBaire (PrefixWord firstWord wordCylinder wordCylinder_first)
open PolishOrbitObstruction (wordCylinder_open)
open ExhaustionRoster (RKRowMap)
open scoped Classical Topology
noncomputable section

def NoRK (I : BorelNatIdeal) := ¬ ∃ r : ℕ→ℕ×ℕ,RKRowMap I r

theorem small_empty (I : BorelNatIdeal) : Small I ∅ :=
  ⟨∅,I.finite _ finite_empty,by rw [image_empty]; exact IsMeagre.empty⟩

theorem small_iUnion_countable {J : Type*} [Countable J] (I : BorelNatIdeal) (hI : NoRK I)
    (A : J→Set Cantor) (hA : ∀ j,Small I (A j)) : Small I (⋃ j,A j) := by
  rcases isEmpty_or_nonempty J with hm | hm
  · rw [iUnion_of_empty]
    exact small_empty I
  · let : Nonempty J := hm
    obtain ⟨e,he⟩ := exists_surjective_nat J
    have hEq : (⋃ j,A j) = ⋃ n,A (e n) := by rw [he.iUnion_comp]
    rw [hEq]
    rcases small_union_or_rk I (A ∘ e) (fun n=>hA (e n)) with hs | ⟨r,hr,_⟩
    · exact hs
    · exact (hI ⟨r,hr⟩).elim

theorem small_union (I : BorelNatIdeal) (hI : NoRK I) {A B : Set Cantor}
    (hA : Small I A) (hB : Small I B) : Small I (A∪B) := by
  let C (b : Bool) := if b then A else B
  have hEq : (⋃ b : Bool,C b)=A∪B := by
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      cases b
      · exact Or.inr hb
      · exact Or.inl hb
    · rintro (hx|hx)
      · exact mem_iUnion.mpr ⟨true,hx⟩
      · exact mem_iUnion.mpr ⟨false,hx⟩
  rw [←hEq]
  exact small_iUnion_countable I hI C (fun b=>by cases b <;> assumption)

def idealTape (I : BorelNatIdeal) : Set Cantor := {x | I.small (support x)}

theorem idealTape_nonsmall (I : BorelNatIdeal) : ¬Small I (idealTape I) := by
  rintro ⟨S,hS,hM⟩
  have he : project S '' idealTape I=univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      let y : Cantor := fun i=>if h : i∈S then x ⟨i,h⟩ else false
      have hy : support y⊆S := by
        intro i hi
        by_contra hn
        exact Bool.false_ne_true ((dite_eq_right hn : y i=false).symm.trans hi)
      exact ⟨y,I.mono _ _ hy hS,funext fun i=>dite_eq_left i.property⟩
  exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (he ▸ hM)

theorem wordCylinder_basis_inside {U : Set (ℕ→ℕ)} (oU : IsOpen U) {x : ℕ→ℕ} (hx : x∈U) :
    ∃ p : PrefixWord,x∈wordCylinder p ∧ wordCylinder p⊆U := by
  obtain ⟨_,⟨y,n,rfl⟩,hy,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ=>ℕ)).exists_subset_of_mem_open hx oU
  let p : PrefixWord := ⟨n,fun i=>y i.val⟩
  exact ⟨p,fun i=>hy i.val i.isLt,fun z hz=>hsub (fun i hi=>hz ⟨i,hi⟩)⟩

theorem exists_cofinal_bigCompacts (I : BorelNatIdeal) (hI : NoRK I) :
    ∃ K : ℕ→Set Cantor,(∀ i,BigCompact I (K i)) ∧
      (∀ L : Set Cantor,BigCompact I L→∃ i,K i⊆L) := by
  let : PolishSpace Cantor := PolishSpace.mk
  have hfSet : AnalyticSet (idealTape I) := I.borel.analyticSet
  rw [AnalyticSet] at hfSet
  have hn : idealTape I≠∅ := fun h=>idealTape_nonsmall I (h.symm ▸ small_empty I)
  obtain ⟨f,hf,rf⟩ := hfSet.resolve_left hn
  let B := {p : PrefixWord | Small I (f '' wordCylinder p)}
  let C : Set (ℕ→ℕ) := (⋃ p : B,wordCylinder p.val)ᶜ
  have cC : IsClosed C := (isOpen_iUnion fun p : B=>wordCylinder_open p.val).isClosed_compl
  have hRemoved : Small I (f '' Cᶜ) := by
    change Small I (f '' (⋃ p : B,wordCylinder p.val)ᶜᶜ)
    rw [compl_compl,image_iUnion]
    exact small_iUnion_countable I hI _ (fun p : B=>p.property)
  have live (p : PrefixWord) (h : (C∩wordCylinder p).Nonempty) :
      ¬Small I (f '' (C∩wordCylinder p)) := by
    intro hh
    have hfSub : f '' wordCylinder p ⊆ f '' (C∩wordCylinder p) ∪ f '' Cᶜ := by
      rintro _ ⟨x,hx,rfl⟩
      by_cases hc : x∈C
      · exact Or.inl ⟨x,⟨hc,hx⟩,rfl⟩
      · exact Or.inr ⟨x,hc,rfl⟩
    have hp : p∈B := small_mono hfSub (small_union I hI hh hRemoved)
    obtain ⟨x,hxC,hxp⟩ := h
    exact hxC (mem_iUnion.mpr ⟨⟨p,hp⟩,hxp⟩)
  have lC : C.Nonempty := by
    by_contra h
    have he := not_nonempty_iff_eq_empty.mp h
    exact idealTape_nonsmall I (by rwa [he,compl_empty,image_univ,rf] at hRemoved)
  let J := {p : PrefixWord | (C∩wordCylinder p).Nonempty} × ℕ
  let : Nonempty J := ⟨⟨firstWord,by
    change (C∩wordCylinder firstWord).Nonempty
    rwa [wordCylinder_first,inter_univ]⟩,0⟩
  obtain ⟨e,he⟩ := exists_surjective_nat J
  let L (j : J) := closure (hereditaryHull (tailCut j.2 '' (f '' (C∩wordCylinder j.1.val))))
  have big (j : J) : BigCompact I (L j) := by
    have cL : IsCompact (L j) := isClosed_closure.isCompact
    have hL : Hereditary (L j) := closure_hereditary (hereditary_hereditaryHull _)
    have hN : ¬Small I (L j) := fun h=>
      live j.1.val j.1.property (small_of_truncated j.2 _
        (small_mono ((subset_hereditaryHull _).trans subset_closure) h))
    exact ⟨cL,hL,(nonsmall_iff_absorbs I cL hL).mp hN⟩
  refine ⟨L ∘ e,fun i=>big (e i),?_⟩
  intro K hK
  let : PolishSpace C := cC.polishSpace
  let : Nonempty C := lC.to_subtype
  let E (n : ℕ) : Set C := {x | tailCut n (f x.val)∈K}
  have cE (n : ℕ) : IsClosed (E n) :=
    hK.1.isClosed.preimage ((tailCut_continuous n).comp (hf.comp continuous_subtype_val))
  have Ecover : ⋃ n,E n=univ := by
    ext x
    constructor
    · intro _
      trivial
    · intro _
      have hfx : f x.val∈idealTape I := rf ▸ mem_range_self x.val
      obtain ⟨n,hn⟩ := hK.2.2 (support (f x.val)) hfx
      have heq : encodeSet (support (f x.val)∩Ici n)=tailCut n (f x.val) := by
        rw [←tailCut_support,encode_support]
      have hEn : x∈E n := by change tailCut n (f x.val)∈K; rwa [←heq]
      exact mem_iUnion.mpr ⟨n,hEn⟩
  have lE : ∃ n,(interior (E n)).Nonempty := by
    by_contra! h
    have hm : IsMeagre (⋃ n,E n) := isMeagre_iUnion fun n=>
      ((cE n).isNowhereDense_iff.mpr (h n)).isMeagre
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (Ecover ▸ hm)
  obtain ⟨n,x,hx⟩ := lE
  obtain ⟨U,oU,hU⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior (E n)))
  have hxU : x.val∈U := by
    change x∈Subtype.val ⁻¹' U
    rwa [hU]
  obtain ⟨p,hxp,hpU⟩ := wordCylinder_basis_inside oU hxU
  let j : J := (⟨p,⟨x.val,x.property,hxp⟩⟩,n)
  obtain ⟨i,hi⟩ := he j
  refine ⟨i,?_⟩
  change L (e i)⊆K
  rw [hi]
  apply closure_minimal _ hK.1.isClosed
  rintro y ⟨z,⟨_,⟨a,⟨haC,hap⟩,rfl⟩,rfl⟩,hyz⟩
  apply hK.2.1 hyz
  have haU : (⟨a,haC⟩ : C)∈Subtype.val ⁻¹' U := hpU hap
  have hEm : (⟨a,haC⟩ : C)∈interior (E n) := hU ▸ haU
  exact (show (⟨a,haC⟩ : C)∈E n from interior_subset hEm)

end
end InvariantsUniversality.MarkedFreeze.Solecki

#print axioms InvariantsUniversality.MarkedFreeze.Solecki.exists_cofinal_bigCompacts
