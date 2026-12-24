import IUCategoryNamedStabilizerCantorStock
import Mathlib.GroupTheory.GroupAction.Quotient

namespace InvariantsUniversality.Chapter4.CategoryNames
open Set Filter Topology MeasureTheory Function
open InvariantsUniversality.Chapter4.CategoryAlgebra
open scoped Classical Topology
noncomputable section

/-- The group of all automorphisms of the complete regular-open algebra.
Its order determines the complete Boolean operations. -/
def regularOpenAutomorphismSubgroup (X : Type*) [TopologicalSpace X] :
    Subgroup (Equiv.Perm (RegularOpen X)) where
  carrier := {g | ∀ a b, g a ≤ g b ↔ a ≤ b}
  one_mem' := fun _ _=>Iff.rfl
  mul_mem' := by
    intro f g hf hg a b
    change f (g a) ≤ f (g b) ↔ a ≤ b
    exact (hf _ _).trans (hg _ _)
  inv_mem' := by
    intro f hf a b
    change f.symm a ≤ f.symm b ↔ a ≤ b
    exact (by simpa only [Equiv.apply_symm_apply] using (hf (f.symm a) (f.symm b)).symm)

abbrev RegularOpenAutomorphisms (X : Type*) [TopologicalSpace X] :=
  regularOpenAutomorphismSubgroup X

abbrev CommonCohenGroup := RegularOpenAutomorphisms (ℕ→Bool)

variable {X : Type*} [TopologicalSpace X]

def RegularOpenAutomorphisms.asIso (g : RegularOpenAutomorphisms X) :
    RegularOpen X≃o RegularOpen X where
  toEquiv := g.val
  map_rel_iff' := g.property _ _

def RegularOpenAutomorphisms.ofIso (g : RegularOpen X≃o RegularOpen X) :
    RegularOpenAutomorphisms X :=
  ⟨g.toEquiv,fun _ _=>g.le_iff_le⟩

theorem RegularOpenAutomorphisms.asIso_ofIso (g : RegularOpen X≃o RegularOpen X) :
    RegularOpenAutomorphisms.asIso (RegularOpenAutomorphisms.ofIso g)=g := by
  ext x
  rfl

theorem RegularOpenAutomorphisms.asIso_mul (g h : RegularOpenAutomorphisms X) :
    (RegularOpenAutomorphisms.asIso (g*h))=(RegularOpenAutomorphisms.asIso h).trans (RegularOpenAutomorphisms.asIso g) := by
  ext x
  rfl

variable {Y : Type*} [MeasurableSpace Y] [Nonempty Y]
variable {j : Y→ℕ→Bool} (hj : MeasurableEmbedding j) {R : Y→Y→Prop}

def namedPointSetoid (hR : Equivalence R) : Setoid (NicePointName (X:=X) j) where
  r := namedRelated hj R
  iseqv := namedRelated_equivalence hj hR

def NamedPointClasses (hR : Equivalence R) : Type _ := Quotient (namedPointSetoid (X:=X) hj hR)

def namedPointClass (hR : Equivalence R) (r : NicePointName (X:=X) j) :
    NamedPointClasses (X:=X) hj hR :=
  Quotient.mk _ r

theorem namedPointClass_eq_iff (hR : Equivalence R) (r s : NicePointName (X:=X) j) :
    namedPointClass hj hR r=namedPointClass hj hR s ↔ namedRelated hj R r s :=
  @Quotient.eq_iff_equiv _ (namedPointSetoid hj hR) r s

variable [BaireSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X] [StandardBorelSpace X]

def namedPointClassMove (hR : Equivalence R) (g : RegularOpenAutomorphisms X)
    (z : NamedPointClasses (X:=X) hj hR) : NamedPointClasses (X:=X) hj hR :=
  Quotient.map (substitutePoint (RegularOpenAutomorphisms.asIso g) hj)
    (fun _ _ HH=>namedRelated_substitute _ hj R _ _ HH) z

instance namedPointClassAction (hR : Equivalence R) :
    MulAction (RegularOpenAutomorphisms X) (NamedPointClasses (X:=X) hj hR) where
  smul := namedPointClassMove hj hR
  one_smul z := Quotient.inductionOn z fun r => by
    change namedPointClass hj hR (substitutePoint (RegularOpenAutomorphisms.asIso
      (1 : RegularOpenAutomorphisms X)) hj r)=namedPointClass hj hR r
    rfl
  mul_smul g h z := Quotient.inductionOn z fun r => by
    change namedPointClass hj hR (substitutePoint (RegularOpenAutomorphisms.asIso (g*h)) hj r)=
      namedPointClass hj hR (substitutePoint (RegularOpenAutomorphisms.asIso g) hj (substitutePoint (RegularOpenAutomorphisms.asIso h) hj r))
    rw [RegularOpenAutomorphisms.asIso_mul,substitutePoint_trans]

theorem mem_namedPointStabilizer_iff (hR : Equivalence R) (z : NicePointName (X:=X) j)
    (g : RegularOpenAutomorphisms X) :
    g ∈ MulAction.stabilizer (RegularOpenAutomorphisms X) (namedPointClass hj hR z) ↔
      namedRelated hj R (substitutePoint (RegularOpenAutomorphisms.asIso g) hj z) z :=
  namedPointClass_eq_iff hj hR _ _

theorem same_namedPointStabilizer_iff {A : Type*} [MeasurableSpace A] [Nonempty A]
    {jA : A→ℕ→Bool} (hA : MeasurableEmbedding jA)
    {F : A→A→Prop} (hF : Equivalence F)
    (x : NicePointName (X:=X) jA) (hR : Equivalence R) :
    (∃ z : NamedPointClasses (X:=X) hj hR,
      MulAction.stabilizer (RegularOpenAutomorphisms X) z =
        MulAction.stabilizer (RegularOpenAutomorphisms X) (namedPointClass hA hF x)) ↔
    (∃ z : NicePointName (X:=X) j,
      ∀ e : RegularOpen X≃o RegularOpen X,
        namedRelated hj R (substitutePoint e hj z) z ↔
          namedRelated hA F (substitutePoint e hA x) x) := by
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨r,rfl⟩ := Quotient.exists_rep (s:=namedPointSetoid hj hR) z
    refine ⟨r,fun e=>?_⟩
    change MulAction.stabilizer (RegularOpenAutomorphisms X) (namedPointClass hj hR r) = _ at hz
    have h := SetLike.ext_iff.mp hz (RegularOpenAutomorphisms.ofIso e)
    simpa only [mem_namedPointStabilizer_iff,RegularOpenAutomorphisms.asIso_ofIso] using h
  · rintro ⟨r,hr⟩
    exact ⟨namedPointClass hj hR r,SetLike.ext fun g=>
      (mem_namedPointStabilizer_iff hj hR r g).trans
        ((hr (RegularOpenAutomorphisms.asIso g)).trans (mem_namedPointStabilizer_iff hA hF x g).symm)⟩

/-- Every subgroup is allowed here: the source is the actual left coset
G-set, with no normality hypothesis or quotient-group substitution. -/
theorem cosetEquivariantEmbedding_iff_stabilizer {G Z : Type*} [Group G] [MulAction G Z]
    (H : Subgroup G) :
    (∃ f : (G ⧸ H) ↪ Z, ∀ (g : G) (x : G ⧸ H),f (g • x)=g • f x) ↔
      ∃ z : Z,MulAction.stabilizer G z=H := by
  constructor
  · rintro ⟨f,hf⟩
    let o : G ⧸ H := QuotientGroup.mk (1 : G)
    refine ⟨f o,?_⟩
    have ho : MulAction.stabilizer G o=H := MulAction.stabilizer_quotient H
    refine Eq.trans ?_ ho
    apply SetLike.ext
    intro g
    rw [MulAction.mem_stabilizer_iff,MulAction.mem_stabilizer_iff,←hf g o,f.injective.eq_iff]
  · rintro ⟨z,hz⟩
    subst H
    exact ⟨⟨MulAction.ofQuotientStabilizer G z,MulAction.injective_ofQuotientStabilizer G z⟩,
      MulAction.ofQuotientStabilizer_smul G z⟩


/-- Actual first-coordinate point, in one fixed complete Cohen algebra,
via an arbitrary order (hence complete Boolean) identification. -/
def fixedCohenFirstPoint {A : Type*} [TopologicalSpace A] [PolishSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    {jA : A→ℕ→Bool} (hA : MeasurableEmbedding jA)
    {F : A→A→Prop} (eF : Equivalence F)
    (J : RegularOpen (A×(ℕ→Bool))≃o RegularOpen (ℕ→Bool)) :
    NamedPointClasses (X:=ℕ→Bool) hA eF :=
  namedPointClass hA eF (substitutePoint J hA (toNicePoint hA Prod.fst measurable_fst))

theorem fixedCohen_comeager_reduces_iff
    {G A Z : Type*} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]
    [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
    [MulAction G A] [ContinuousSMul G A]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
    {jA : A→ℕ→Bool} (hA : MeasurableEmbedding jA)
    {jZ : Z→ℕ→Bool} (hZ : MeasurableEmbedding jZ)
    {F : A→A→Prop} (eF : Equivalence F)
    (mF : MeasurableSet {p : A×A | F p.1 p.2})
    (hF : ∀ x y,F x y ↔ ∃ g : G,g • x=y)
    {R : Z→Z→Prop} (eR : Equivalence R)
    (hR : AnalyticSet {p : Z×Z | R p.1 p.2})
    (J : RegularOpen (A×(ℕ→Bool))≃o RegularOpen (ℕ→Bool)) :
    (∃ V : Set A, MeasurableSet V ∧ V∈residual A ∧
      ∃ f : V→Z,Measurable f ∧ ∀ x y : V,F x.val y.val↔R (f x) (f y)) ↔
    (∃ z : NamedPointClasses (X:=ℕ→Bool) hZ eR,
      MulAction.stabilizer CommonCohenGroup z =
        MulAction.stabilizer CommonCohenGroup (fixedCohenFirstPoint hA eF J)) := by
  rw [stabilizer_generic_class_cantor hA hZ F mF hF R eR hR]
  let x : NicePointName (X:=A×(ℕ→Bool)) jA := toNicePoint hA Prod.fst measurable_fst
  rw [fixedCohenFirstPoint,same_namedPointStabilizer_iff hZ hA eF]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨substitutePoint J hZ z,named_exact_stabilizer_conjugates J hA hZ F R x z hz⟩
  · rintro ⟨z,hz⟩
    have he := named_exact_stabilizer_conjugates J.symm hA hZ F R
      (substitutePoint J hA x) z hz
    rw [substitutePoint_symm] at he
    exact ⟨substitutePoint J.symm hZ z,he⟩

#print axioms fixedCohen_comeager_reduces_iff

#print axioms namedPointClassAction
#print axioms same_namedPointStabilizer_iff
#print axioms cosetEquivariantEmbedding_iff_stabilizer
end
end InvariantsUniversality.Chapter4.CategoryNames
