module
public import JointGroupsCountableHostBankExact

@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

structure CountableClassTwoChain (G : Type u) [Group G] where
  stage : ℕ → Subgroup G
  mono : Monotone stage
  covers : ∀ x : G, ∃ n, x ∈ stage n
  code : ℕ → ClassTwoCatalogue
  iso : ∀ n, stage n ≃* (code n).GroupAt

namespace CountableClassTwoChain
variable {G : Type u} [Group G] (D : CountableClassTwoChain G)

def step (n : ℕ) : CatalogueTransition (D.code n) (D.code (n+1)) :=
  ⟨(D.iso (n+1)).toMonoidHom.comp
      ((Subgroup.inclusion (D.mono (Nat.le_succ n))).comp (D.iso n).symm.toMonoidHom),
    fun _ _ h => (D.iso n).symm.injective (Subtype.ext (congrArg
      (fun z : D.stage (n+1) => z.val) ((D.iso (n+1)).injective h)))⟩

def correction : ℕ → ClassTwoCountableHost
  | 0 => 1
  | n+1 => correction n * classTwoHostCorrection _ _ (D.step n)

def stageMap (n : ℕ) : D.stage n →* ClassTwoCountableHost :=
  (MulAut.conj (D.correction n)).toMonoidHom.comp ((classTwoHostRegular _).comp (D.iso n).toMonoidHom)

theorem stageMap_injective (n : ℕ) : Function.Injective (D.stageMap n) :=
  (MulAut.conj (D.correction n)).injective.comp
    ((classTwoHostRegular_injective _).comp (D.iso n).injective)

theorem stageMap_succ (n : ℕ) (x : D.stage n) :
    D.stageMap (n+1) ⟨x.val,D.mono (Nat.le_succ n) x.property⟩ = D.stageMap n x := by
  let c := classTwoHostCorrection _ _ (D.step n)
  change MulAut.conj (D.correction n * c)
      (classTwoHostRegular _ (D.iso (n+1) ⟨x.val,D.mono (Nat.le_succ n) x.property⟩)) =
    MulAut.conj (D.correction n) (classTwoHostRegular _ (D.iso n x))
  rw [map_mul]
  apply congrArg (MulAut.conj (D.correction n))
  have h : (D.step n).val (D.iso n x) =
      D.iso (n+1) ⟨x.val,D.mono (Nat.le_succ n) x.property⟩ := by
    change D.iso (n+1)
      (Subgroup.inclusion (D.mono (Nat.le_succ n)) ((D.iso n).symm ((D.iso n) x))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  rw [← h]
  exact classTwoHostCorrection_align _ _ (D.step n) (D.iso n x)

theorem stageMap_le {n m : ℕ} (hn : n ≤ m) (x : D.stage n) :
    D.stageMap m ⟨x.val,D.mono hn x.property⟩ = D.stageMap n x := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact (D.stageMap_succ m ⟨x.val,D.mono hm x.property⟩).trans ih

def value (x : G) : ClassTwoCountableHost :=
  D.stageMap (D.covers x).choose ⟨x,(D.covers x).choose_spec⟩

theorem value_at (x : G) (n : ℕ) (hx : x ∈ D.stage n) :
    D.value x = D.stageMap n ⟨x,hx⟩ := by
  let m := max (D.covers x).choose n
  exact (D.stageMap_le (m:=m) (le_max_left _ _) ⟨x,(D.covers x).choose_spec⟩).symm.trans
    (D.stageMap_le (m:=m) (le_max_right _ _) ⟨x,hx⟩)

def hom : G →* ClassTwoCountableHost where
  toFun := D.value
  map_one' := by rw [D.value_at 1 0 (Subgroup.one_mem _),show (⟨1,Subgroup.one_mem _⟩ : D.stage 0) = 1 from rfl,map_one]
  map_mul' x y := by
    let n := max (D.covers x).choose (D.covers y).choose
    have hx : x ∈ D.stage n := D.mono (le_max_left _ _) (D.covers x).choose_spec
    have hy : y ∈ D.stage n := D.mono (le_max_right _ _) (D.covers y).choose_spec
    rw [D.value_at (x*y) n (Subgroup.mul_mem _ hx hy),D.value_at x n hx,D.value_at y n hy]
    exact (D.stageMap n).map_mul ⟨x,hx⟩ ⟨y,hy⟩

theorem hom_injective : Function.Injective D.hom := by
  intro x y h
  let n := max (D.covers x).choose (D.covers y).choose
  have hx : x ∈ D.stage n := D.mono (le_max_left _ _) (D.covers x).choose_spec
  have hy : y ∈ D.stage n := D.mono (le_max_right _ _) (D.covers y).choose_spec
  change D.value x = D.value y at h
  rw [D.value_at x n hx,D.value_at y n hy] at h
  exact congrArg Subtype.val (D.stageMap_injective n h)

end CountableClassTwoChain

theorem countable_classTwo_into_fixed_host {G : Type u} [Group G] [Countable G] (hg : ClassTwo G) :
    ∃ f : G →* ClassTwoCountableHost, Function.Injective f := by
  obtain ⟨e,he⟩ := exists_surjective_nat G
  let S (n : ℕ) := Set.range (fun i : Fin n => e i)
  let K (n : ℕ) := Subgroup.closure (S n)
  have hmono : Monotone K := by
    intro n m hn
    apply Subgroup.closure_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨i.val,i.isLt.trans_le hn⟩,rfl⟩
  have hcov (x : G) : ∃ n, x ∈ K n := by
    obtain ⟨i,rfl⟩ := he x
    exact ⟨i+1,Subgroup.subset_closure ⟨⟨i,Nat.lt_succ_self _⟩,rfl⟩⟩
  have hcat (n : ℕ) : ∃ i : ClassTwoCatalogue, Nonempty ((K n) ≃* i.GroupAt) := by
    let : Finite (S n) := Set.finite_range _
    let : Group.FG (K n) := Group.closure_finite_fg _
    obtain ⟨i,⟨h⟩⟩ := classTwo_catalogue_exhausts (hg.subgroup (K n))
    exact ⟨i,⟨h.symm⟩⟩
  choose i hi using hcat
  let D : CountableClassTwoChain G := ⟨K,hmono,hcov,i,fun n => Classical.choice (hi n)⟩
  exact ⟨D.hom,D.hom_injective⟩

#print axioms countable_classTwo_into_fixed_host
end
end IU.Root.Ch17.JointGroups
