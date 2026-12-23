module
public import JointGroupsSortedSeedCapacityExact
public import JointGroupsIntegerSystemExact

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section FinitaryClosure
variable {X I : Type u} (n : I → ℕ) (f : ∀ i, (Fin (n i) → X) → X)

def finitelyGeneratedStep (K : Set X) : Set X :=
  K ∪ Set.range (fun u : Σ i, Fin (n i) → K => f u.1 (fun j => (u.2 j).val))

def finitelyGeneratedStages (K : Set X) : ℕ → Set X
  | 0 => K
  | d+1 => finitelyGeneratedStep n f (finitelyGeneratedStages K d)

def finitelyGeneratedSubstructure (K : Set X) : Set X :=
  ⋃ d, finitelyGeneratedStages n f K d

theorem finitelyGeneratedSteps_mono (K : Set X) : Monotone (finitelyGeneratedStages n f K) :=
  monotone_nat_of_le_succ (fun _ => Set.subset_union_left)

theorem finitelyGeneratedSubstructure_contains (K : Set X) :
    K ⊆ finitelyGeneratedSubstructure n f K :=
  Set.subset_iUnion (finitelyGeneratedStages n f K) 0

theorem finitelyGeneratedSubstructure_closed (K : Set X) (i : I)
    (x : Fin (n i) → finitelyGeneratedSubstructure n f K) :
    f i (fun j => (x j).val) ∈ finitelyGeneratedSubstructure n f K := by
  have hx (j : Fin (n i)) : ∃ N : ℕ, ∀ d ≥ N, (x j).val ∈ finitelyGeneratedStages n f K d := by
    obtain ⟨N,hN⟩ := Set.mem_iUnion.mp (x j).property
    exact ⟨N,fun d hd => finitelyGeneratedSteps_mono n f K hd hN⟩
  obtain ⟨N,hN⟩ := finite_eventual_bound _ hx
  apply Set.mem_iUnion.mpr
  exact ⟨N+1,Or.inr ⟨⟨i,fun j => ⟨(x j).val,hN N le_rfl j⟩⟩,rfl⟩⟩

theorem finFunction_card {a : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    {Y : Type u} (h : Cardinal.mk Y ≤ a) (m : ℕ) : Cardinal.mk (Fin m → Y) ≤ a := by
  rw [Cardinal.mk_arrow,Cardinal.mk_fin,Cardinal.lift_uzero,Cardinal.lift_natCast]
  exact (Cardinal.power_le_power_right h).trans (Cardinal.power_nat_le ha)

theorem finitelyGeneratedStep_card {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) {K : Set X} (hK : Cardinal.mk K ≤ a) :
    Cardinal.mk (finitelyGeneratedStep n f K) ≤ a := by
  have hfun (i : I) := finFunction_card ha hK (n i)
  have hSigma : Cardinal.mk (Σ i, Fin (n i) → K) ≤ a := by
    rw [Cardinal.mk_sigma]
    refine (Cardinal.sum_le_sum _ (fun _ : I => a) hfun).trans ?_
    rw [Cardinal.sum_const']
    exact (mul_le_mul' hI le_rfl).trans_eq (Cardinal.mul_eq_self ha)
  dsimp only [finitelyGeneratedStep]
  exact (Cardinal.mk_union_le _ _).trans
    ((add_le_add hK (Cardinal.mk_range_le.trans hSigma)).trans_eq (Cardinal.add_eq_self ha))

theorem finitelyGeneratedSubstructure_card {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hI : Cardinal.mk I ≤ a) {K : Set X} (hK : Cardinal.mk K ≤ a) :
    Cardinal.mk (finitelyGeneratedSubstructure n f K) ≤ a := by
  have h (d : ℕ) : Cardinal.mk (finitelyGeneratedStages n f K d) ≤ a := by
    induction d with
    | zero => exact hK
    | succ d hd => exact finitelyGeneratedStep_card n f ha hI hd
  unfold finitelyGeneratedSubstructure
  have hU := Cardinal.mk_iUnion_le_lift (finitelyGeneratedStages n f K)
  rw [Cardinal.mk_nat,Cardinal.lift_aleph0] at hU
  simp only [Cardinal.lift_uzero] at hU
  exact hU.trans ((mul_le_mul' ha (ciSup_le h)).trans_eq (Cardinal.mul_eq_self ha))
end FinitaryClosure

theorem PureAddEmbedding.restrict_codomain {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    {e : A →+ B} (he : PureAddEmbedding e) (K : AddSubgroup B) (hK : ∀ x, e x ∈ K) :
    PureAddEmbedding (e.codRestrict K hK) := by
  refine ⟨fun _ _ h => he.1 (congrArg Subtype.val h),fun m n M c h => ?_⟩
  obtain ⟨x,hx⟩ := h
  exact he.2 m n M c ⟨K.subtype ∘ x,hx.map K.subtype⟩

theorem pureAddEmbedding_with_leftInverse {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    (e : A →+ B) (r : B →+ A) (h : Function.LeftInverse r e) :
    PureAddEmbedding e := by
  refine ⟨h.injective,fun m n M c hx => ?_⟩
  obtain ⟨x,hx⟩ := hx
  have he : r ∘ e ∘ c = c := funext (fun i => h (c i))
  exact ⟨r ∘ x,he ▸ hx.map r⟩

#print axioms finitelyGeneratedSubstructure_card
#print axioms PureAddEmbedding.restrict_codomain
end
end IU.Root.Ch17.JointGroups
