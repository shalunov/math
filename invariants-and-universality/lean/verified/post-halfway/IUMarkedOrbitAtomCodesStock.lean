import IUMarkedOrbitResidualProbesStock

namespace InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (Base)
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section
universe u

variable {G : Type u} [TopologicalSpace G] [PolishSpace G] [Nonempty G]

def tailAtoms (F : Matrix×G→Matrix) (x : Matrix) : Set Matrix :=
  {t | ∃ n : ℕ,¬ IsMeagre {g : G | zeroPrefix n (F (x,g))=t}}

theorem tailAtoms_nonempty {F : Matrix×G→Matrix} (h : ∀ x g,EOne x (F (x,g))) (x : Matrix) :
    (tailAtoms F x).Nonempty := by
  let U (n : ℕ) : Set G := {g | zeroPrefix n (F (x,g))=zeroPrefix n x}
  have hu : (⋃ n,U n)=univ := by
    ext g
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨n,hn⟩ := h x g
      exact mem_iUnion.mpr ⟨n,(zeroPrefix_eq_of_tail hn).symm⟩
  have he : ∃ n,¬ IsMeagre (U n) := by
    by_contra! hm
    exact not_isMeagre_of_isOpen isOpen_univ univ_nonempty (hu ▸ isMeagre_iUnion hm)
  obtain ⟨n,hn⟩ := he
  exact ⟨zeroPrefix n x,n,hn⟩

omit [PolishSpace G] [Nonempty G] in
theorem tailAtoms_eventual {F : Matrix×G→Matrix} (h : ∀ x g,EOne x (F (x,g)))
    {x t : Matrix} (ht : t∈tailAtoms F x) : EOne x t := by
  obtain ⟨n,hn⟩ := ht
  obtain ⟨g,hg⟩ := nonempty_of_not_isMeagre hn
  have he := MarkedRoster.eventuallyEqual_equivalence.trans (h x g) (zeroPrefix_eventual n (F (x,g)))
  exact (show zeroPrefix n (F (x,g))=t from hg) ▸ he

theorem goodX_has_atom_codes {C : Set (Matrix×G)} (cC : IsGδ C) (P : ResidualProbes C)
    {F : Matrix×G→Matrix} (hcont : Continuous (fun p : C=>F p.val))
    (hN : ∀ x,(tailAtoms F x).Nonempty) :
    ∃ c : P.goodX→ℕ→Matrix,Measurable c ∧ ∀ x,range (c x)=tailAtoms F x.val := by
  obtain ⟨B,cB,nB,hB⟩ := exists_countable_basis G
  let J := ↥B
  have ne (U : J) : U.val.Nonempty :=
    nonempty_iff_ne_empty.mpr (fun h=>nB (h ▸ U.property))
  have hjMin (U : J) : ∃ i,P.probe i∈U.val := by
    obtain ⟨g,hg,⟨i,rfl⟩⟩ := P.dense.inter_open_nonempty _ (hB.isOpen U.property) (ne U)
    exact ⟨i,hg⟩
  choose j hj using hjMin
  let : Countable J := cB.to_subtype
  let : Nonempty J := by
    obtain ⟨g⟩ := (inferInstance : Nonempty G)
    obtain ⟨U,hU,_,_⟩ := hB.exists_subset_of_mem_open (mem_univ g) isOpen_univ
    exact ⟨⟨U,hU⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (ℕ×J)
  let val (n : ℕ) (U : J) (x : P.goodX) : Matrix := zeroPrefix n (F (x.val,P.probe (j U)))
  let good (n : ℕ) (U : J) : Set P.goodX :=
    {x | ∀ i,P.probe i∈U.val→zeroPrefix n (F (x.val,P.probe i))=val n U x}
  have cVal (n : ℕ) (U : J) : Continuous (val n U) :=
    (zeroPrefix_continuous n).comp (P.fixedProbe_continuous hcont (j U))
  have cGood (n : ℕ) (U : J) : IsClosed (good n U) := by
    have hEq : good n U = ⋂ i : {k : ℕ | P.probe k∈U.val},
        {x | zeroPrefix n (F (x.val,P.probe i.val))=val n U x} := by
      ext x
      constructor
      · intro h
        exact mem_iInter.mpr fun i=>h i.val i.property
      · intro h i hi
        exact mem_iInter.mp h ⟨i,hi⟩
    rw [hEq]
    exact isClosed_iInter fun i=>isClosed_eq
      ((zeroPrefix_continuous n).comp (P.fixedProbe_continuous hcont i.val)) (cVal n U)
  let D (i : ℕ) := good (e i).1 (e i).2
  let v (i : ℕ) := val (e i).1 (e i).2
  have char (x : P.goodX) (t : Matrix) :
      t∈tailAtoms F x.val ↔ ∃ i,x∈D i ∧ v i x=t := by
    constructor
    · rintro ⟨n,hn⟩
      obtain ⟨U,hU,h⟩ := (atom_iff_basis_probe cC P hcont x.property n t hB nB).mp hn
      let u : J := ⟨U,hU⟩
      obtain ⟨i,eI⟩ := he (n,u)
      have hv : val n u x=t := h (j u) (hj u)
      exact ⟨i,by simp only [D,eI,good,mem_ofPred_eq]; exact fun d hd=>(h d hd).trans hv.symm,
        by simp only [v,eI]; exact hv⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨(e i).1,(atom_iff_basis_probe cC P hcont x.property (e i).1 (v i x) hB nB).mpr
        ⟨(e i).2.val,(e i).2.property,hi⟩⟩
  have live (x : P.goodX) : ∃ i,x∈D i := by
    obtain ⟨t,ht⟩ := hN x.val
    obtain ⟨i,hi,_⟩ := (char x t).mp ht
    exact ⟨i,hi⟩
  let d (x : P.goodX) := Nat.find (live x)
  have md : Measurable d := by
    apply measurable_to_countable'
    intro i
    have hEq : d ⁻¹' {i} = D i ∩ ⋂ j : Fin i,(D j.val)ᶜ := by
      ext x
      change d x=i ↔ _
      constructor
      · intro heq
        subst i
        exact ⟨Nat.find_spec (live x),mem_iInter.mpr (fun j=>Nat.find_min (live x) j.isLt)⟩
      · rintro ⟨hI,hs⟩
        apply le_antisymm (Nat.find_min' (live x) hI)
        by_contra! hlt
        exact (mem_iInter.mp hs (⟨d x,hlt⟩ : Fin i)) (Nat.find_spec (live x))
    rw [hEq]
    exact (cGood _ _).measurableSet.inter (MeasurableSet.iInter fun _=>(cGood _ _).measurableSet.compl)
  let defVal (x : P.goodX) := v (d x) x
  have mDef : Measurable defVal := by
    have h : Measurable (fun q : ℕ×P.goodX=>v q.1 q.2) :=
      measurable_from_prod_countable_right fun i=>(cVal (e i).1 (e i).2).measurable
    exact h.comp (md.prodMk measurable_id)
  let code (x : P.goodX) (i : ℕ) := if x∈D i then v i x else defVal x
  have mc : Measurable code := measurable_pi_iff.mpr fun i=>
    ((cVal (e i).1 (e i).2).measurable.piecewise ((cGood _ _).measurableSet) mDef)
  refine ⟨code,mc,fun x=>?_⟩
  ext t
  constructor
  · rintro ⟨i,rfl⟩
    apply (char x _).mpr
    by_cases hi : x∈D i
    · exact ⟨i,hi,(ite_eq_left hi).symm⟩
    · exact ⟨d x,Nat.find_spec (live x),(ite_eq_right hi).symm⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := (char x t).mp h
    exact ⟨i,ite_eq_left hi⟩

theorem orbitReader_obstruction {F : Matrix×G→Matrix}
    (bF : ∀ i j : ℕ,∀ b : Bool,BaireMeasurableSet {x | F x i j=b})
    (hF : ∀ x g,EOne x (F (x,g)))
    (hInv : ∀ x y,EOne x y→tailAtoms F x=tailAtoms F y) : False := by
  let : PolishSpace Matrix := PolishSpace.mk
  obtain ⟨C,cC,dC,hcont⟩ := matrix_residual_continuity F bF
  obtain ⟨P⟩ := residualProbes_exists (residual_of_dense_Gδ cC dC)
  obtain ⟨code,mc,hC⟩ := goodX_has_atom_codes cC P hcont (tailAtoms_nonempty hF)
  have mX : MeasurableSet P.goodX := (P.goodX_isGδ cC).measurableSet
  have nX : ¬IsMeagre P.goodX := by
    intro hn
    obtain ⟨_,hx⟩ := (dense_of_mem_residual (inter_mem P.goodX_residual hn)).nonempty
    exact hx.2 hx.1
  obtain ⟨v,cv,hv,hEq⟩ := eOne_restrict_nonmeagre P.goodX mX nX
  let q (x : Matrix) : P.goodX := ⟨v x,hv (mem_range_self x)⟩
  let t (x : Matrix) : Matrix := fun i=>CubeTrace.flatten (code (q x) i)
  have mt : Measurable t := measurable_pi_iff.mpr fun i=>
    CubeTrace.continuous_flatten.measurable.comp
      ((measurable_pi_apply i).comp (mc.comp cv.measurable.subtype_mk))
  apply eOne_not_countableRanges
  refine ⟨t,mt,fun x y=>?_⟩
  have eR (a : Matrix) : range (t a)=CubeTrace.flatten '' tailAtoms F (v a) := by
    change range (CubeTrace.flatten ∘ code (q a))=_
    rw [range_comp,hC]
  change EOne x y ↔ range (t x)=range (t y)
  rw [eR,eR]
  constructor
  · intro h
    rw [hInv _ _ ((hEq x y).mp h)]
  · intro heq
    have eq : tailAtoms F (v x)=tailAtoms F (v y) :=
      tapeHomeo.injective.image_injective heq
    obtain ⟨ta,hta⟩ := tailAtoms_nonempty hF (v x)
    exact (hEq x y).mpr (MarkedRoster.eventuallyEqual_equivalence.trans
      (tailAtoms_eventual hF hta)
      (MarkedRoster.eventuallyEqual_equivalence.symm (tailAtoms_eventual hF (eq ▸ hta))))

end
end InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction

#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.goodX_has_atom_codes
#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.orbitReader_obstruction
