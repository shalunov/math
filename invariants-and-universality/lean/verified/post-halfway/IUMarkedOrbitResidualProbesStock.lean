import IUMarkedExhaustionRKDegreeStock

namespace InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction
open Set Filter Function Topology TopologicalSpace MeasureTheory
open MarkedRoster (Base)
open JPCube (Cantor)
open scoped Classical Topology
noncomputable section
set_option linter.unusedSectionVars false
universe u

theorem matrix_residual_continuity {X : Type u} [TopologicalSpace X] [PolishSpace X]
    (F : X→Matrix)
    (hF : ∀ i j : ℕ,∀ b : Bool,BaireMeasurableSet {x | F x i j=b}) :
    ∃ C : Set X, IsGδ C ∧ Dense C ∧ Continuous (fun x : C=>F x.val) := by
  choose U oU eU using fun i j b=>(hF i j b).residualEq_isOpen
  have he : ∀ᵇ x : X,∀ i j : ℕ,∀ b : Bool,F x i j=b ↔ x∈U i j b :=
    eventually_countable_forall.mpr fun i=>eventually_countable_forall.mpr
      fun j=>eventually_countable_forall.mpr fun b=>eventuallyEqSet_iff.mp (eU i j b)
  obtain ⟨C,hC,gC,dC⟩ := mem_residual.mp he
  refine ⟨C,gC,dC,continuous_pi fun i=>continuous_pi fun j=>?_⟩
  apply continuous_discrete_rng.mpr
  intro b
  have he : (fun x : C=>F x.val i j) ⁻¹' {b} = Subtype.val ⁻¹' U i j b := by
    ext x
    exact hC x.property i j b
  rw [he]
  exact (oU i j b).preimage continuous_subtype_val

variable {G : Type u} [TopologicalSpace G] [PolishSpace G] [Nonempty G]

structure ResidualProbes (C : Set (Matrix×G)) where
  probe : ℕ→G
  dense : DenseRange probe
  good : ∀ i : ℕ, (fun x : Matrix=>(x,probe i)) ⁻¹' C∈residual Matrix

theorem residualProbes_exists {C : Set (Matrix×G)} (rC : C∈residual (Matrix×G)) :
    Nonempty (ResidualProbes C) := by
  have hg := TauCeti.eventually_eventually_right_of_mem_residual rC
  obtain ⟨S,hS,cS,dS⟩ := (dense_of_mem_residual hg).exists_countable_dense_subset
  let : Countable S := cS.to_subtype
  let : Nonempty S := dS.nonempty.to_subtype
  obtain ⟨p,hp⟩ := exists_surjective_nat S
  let q (i : ℕ) := (p i).val
  have eq : range q=S := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (p i).property
    · intro hx
      obtain ⟨i,hi⟩ := hp ⟨x,hx⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  refine ⟨⟨q,?_,fun i=>hS (p i).property⟩⟩
  change Dense (range q)
  rwa [eq]

namespace ResidualProbes
variable {C : Set (Matrix×G)} (P : ResidualProbes C)
def goodX : Set Matrix := ⋂ i : ℕ,(fun x : Matrix=>(x,P.probe i)) ⁻¹' C
def fiberC (x : Matrix) : Set G := (fun g : G=>(x,g)) ⁻¹' C
theorem goodX_residual : P.goodX∈residual Matrix := countable_iInter_mem.mpr P.good
theorem goodX_isGδ (cC : IsGδ C) : IsGδ P.goodX :=
  IsGδ.iInter fun _=>cC.preimage (continuous_id.prodMk continuous_const)
theorem goodX_mem {x : Matrix} (hx : x∈P.goodX) (i : ℕ) :
    (x,P.probe i)∈C := mem_iInter.mp hx i

theorem fiberC_dense {x : Matrix} (hx : x∈P.goodX) : Dense (fiberC (C:=C) x) :=
  Dense.mono (show range P.probe ⊆ fiberC (C:=C) x from fun g hg=>by
    obtain ⟨i,rfl⟩ := hg
    exact P.goodX_mem hx i) P.dense
theorem fiberC_residual (cC : IsGδ C) {x : Matrix} (hx : x∈P.goodX) :
    fiberC (C:=C) x∈residual G :=
  residual_of_dense_Gδ (cC.preimage (continuous_const.prodMk continuous_id)) (P.fiberC_dense hx)

theorem fixedProbe_continuous {F : Matrix×G→Matrix}
    (hcont : Continuous (fun p : C=>F p.val)) (i : ℕ) :
    Continuous (fun x : P.goodX=>F (x.val,P.probe i)) := by
  exact hcont.comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk
    (fun x=>P.goodX_mem x.property i))

theorem fixedX_continuous {F : Matrix×G→Matrix}
    (hcont : Continuous (fun p : C=>F p.val)) (x : Matrix) :
    Continuous (fun g : fiberC (C:=C) x=>F (x,g.val)) := by
  exact hcont.comp ((continuous_const.prodMk continuous_subtype_val).subtype_mk
    (fun g=>g.property))
end ResidualProbes

def zeroPrefix (n : ℕ) (x : Matrix) : Matrix := fun i j=>if i<n then false else x i j

theorem zeroPrefix_continuous (n : ℕ) : Continuous (zeroPrefix n) := by
  apply continuous_pi
  intro i
  by_cases h : i<n
  · exact (show Continuous (fun _ : Matrix=>fun _j : ℕ=>false) from continuous_const).congr
      (fun x=>funext fun j=>(ite_eq_left h).symm)
  · exact (continuous_apply i : Continuous (fun x : Matrix=>x i)).congr
      (fun x=>funext fun j=>(ite_eq_right h).symm)

theorem zeroPrefix_eventual (n : ℕ) (x : Matrix) : EOne x (zeroPrefix n x) :=
  ⟨n,fun _i hi=>funext fun _=> (ite_eq_right (not_lt.mpr hi)).symm⟩

theorem zeroPrefix_eq_of_tail {n : ℕ} {x y : Matrix} (h : ∀ i ≥ n,x i=y i) :
    zeroPrefix n x=zeroPrefix n y := by
  funext i j
  by_cases hi : i<n
  · simp [zeroPrefix,hi]
  · simp [zeroPrefix,hi,h i (not_lt.mp hi)]

theorem isMeagre_inter_residual_iff {X : Type*} [TopologicalSpace X]
    {A C : Set X} (hC : C∈residual X) : IsMeagre (A∩C) ↔ IsMeagre A := by
  constructor
  · intro h
    exact (h.union (show IsMeagre Cᶜ from by simpa [IsMeagre] using hC)).mono
      (fun x hx=>by by_cases c : x∈C; exact Or.inl ⟨hx,c⟩; exact Or.inr c)
  · intro h
    exact h.mono inter_subset_left

theorem atom_iff_basis_probe {C : Set (Matrix×G)} (cC : IsGδ C)
    (P : ResidualProbes C) {F : Matrix×G→Matrix}
    (hF : Continuous (fun p : C=>F p.val)) {x : Matrix} (hx : x∈P.goodX)
    (n : ℕ) (t : Matrix) {B : Set (Set G)} (hB : IsTopologicalBasis B)
    (nB : ∅∉B) :
    (¬ IsMeagre {g : G | zeroPrefix n (F (x,g))=t}) ↔
      ∃ U∈B,∀ i : ℕ,P.probe i∈U → zeroPrefix n (F (x,P.probe i))=t := by
  let D := ResidualProbes.fiberC (C:=C) x
  let A := {g : G | zeroPrefix n (F (x,g))=t}
  have hD : D∈residual G := P.fiberC_residual cC hx
  have hcont : Continuous (fun g : D=>zeroPrefix n (F (x,g.val))) :=
    (zeroPrefix_continuous n).comp (ResidualProbes.fixedX_continuous hF x)
  have hclosed : IsClosed (Subtype.val ⁻¹' A : Set D) := isClosed_eq hcont continuous_const
  obtain ⟨K,cK,hEq⟩ := isClosed_induced_iff.mp hclosed
  have hAK : A∩D=K∩D := by
    ext g
    constructor
    · rintro ⟨ha,hd⟩
      exact ⟨(show (⟨g,hd⟩ : D)∈Subtype.val ⁻¹' K from hEq ▸ ha),hd⟩
    · rintro ⟨hk,hd⟩
      exact ⟨(show (⟨g,hd⟩ : D)∈Subtype.val ⁻¹' A from hEq.symm ▸ hk),hd⟩
  change ¬IsMeagre A ↔ _
  rw [←isMeagre_inter_residual_iff hD,hAK,isMeagre_inter_residual_iff hD]
  constructor
  · intro h
    have ne : (interior K).Nonempty := by
      by_contra hc
      exact h ((cK.isNowhereDense_iff.mpr (Set.not_nonempty_iff_eq_empty.mp hc)).isMeagre)
    obtain ⟨g,hg⟩ := ne
    obtain ⟨U,hU,hgU,hs⟩ := hB.exists_subset_of_mem_open hg isOpen_interior
    refine ⟨U,hU,fun i hi=>?_⟩
    have hd : P.probe i∈D := P.goodX_mem hx i
    exact (show P.probe i∈A∩D from hAK.symm ▸ ⟨interior_subset (hs hi),hd⟩).1
  · rintro ⟨U,hU,h⟩ hK
    have hUK : U⊆K := by
      intro g hg
      by_contra hng
      have oW : IsOpen (U∩Kᶜ) := (hB.isOpen hU).inter cK.isOpen_compl
      obtain ⟨w,hW,hw⟩ := P.dense.inter_open_nonempty _ oW ⟨g,hg,hng⟩
      change w∈range P.probe at hw
      change w∈U∩Kᶜ at hW
      obtain ⟨i,hi⟩ := hw
      subst w
      have hd : P.probe i∈D := P.goodX_mem hx i
      exact hW.2 (show P.probe i∈ K∩D from hAK ▸ ⟨h i hW.1,hd⟩).1
    have hne : U.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun e=>nB (e ▸ hU))
    exact not_isMeagre_of_isOpen (hB.isOpen hU) hne (hK.mono hUK)

end
end InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction

#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.matrix_residual_continuity
#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.residualProbes_exists
#print axioms InvariantsUniversality.MarkedFreeze.PolishOrbitObstruction.atom_iff_basis_probe
