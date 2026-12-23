module
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.Instances.Discrete
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
open Set Function Filter TopologicalSpace Cardinal
open scoped Topology Classical Cardinal
universe u v
namespace IU.FixedGroupHosts
noncomputable section

abbrev FlipRow := ℕ →₀ ZMod 2

theorem zmod_two_zero_or_one (b : ZMod 2) : b=0 ∨ b=1 := by decide +revert

instance flipRowCountable : Countable FlipRow := by
  refine (show Function.Injective (fun x : FlipRow => x.support) from ?_).countable
  intro x y h
  ext n
  by_cases hx : x n = 0
  · rw [hx]
    have hn : n ∉ x.support := by simp [hx]
    exact (show y n = 0 by simpa [h] using hn).symm
  · have hy : y n ≠ 0 := by
      have hn : n ∈ x.support := by simpa using hx
      simpa [h] using hn
    exact ((zmod_two_zero_or_one _).resolve_left hx).trans ((zmod_two_zero_or_one _).resolve_left hy).symm

instance flipRowTopology : TopologicalSpace FlipRow := ⊥

instance flipRowDiscrete : DiscreteTopology FlipRow := ⟨rfl⟩

instance flipRowTopologicalGroup : IsTopologicalAddGroup FlipRow where
  toContinuousAdd := ⟨continuous_of_discreteTopology⟩
  toContinuousNeg := ⟨continuous_of_discreteTopology⟩

abbrev FlipGroup := ℕ → FlipRow

def tailGroup (m : ℕ) (g : FlipGroup) : Prop := ∀ n < m, g n = 0

theorem tailGroup_neighborhood (U : Set FlipGroup) (hU : U ∈ 𝓝 (0 : FlipGroup)) :
    ∃ m : ℕ, ∀ g : FlipGroup, tailGroup m g → g ∈ U := by
  by_contra! h
  choose g hg hg' using h
  have ht : Tendsto g atTop (𝓝 (0 : FlipGroup)) := by
    apply tendsto_pi_nhds.mpr
    intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    exact (hg m n (by omega)).symm
  obtain ⟨m,hm⟩ := (ht.eventually hU).exists
  exact hg' m hm

def extendHead (m : ℕ) (v : Fin m → FlipRow) : FlipGroup :=
  fun n => if h : n<m then v ⟨n,h⟩ else 0

theorem tailGroup_head_cover (m : ℕ) :
    ∃ s : Set FlipGroup, s.Countable ∧ ∀ g, ∃ h ∈ s, tailGroup m (g-h) := by
  refine ⟨Set.range (extendHead m),Set.countable_range _,?_⟩
  intro g
  let v (i : Fin m) := g i.val
  refine ⟨extendHead m v,Set.mem_range_self v,?_⟩
  intro n hn
  change g n - (if h : n<m then v ⟨n,h⟩ else 0) = 0
  rw [dite_eq_left hn]
  exact sub_self _

def UniformlyLindelofFixed (G : Type u) [AddGroup G] [TopologicalSpace G] : Prop :=
  ∀ U : Set G, U ∈ 𝓝 (0 : G) → ∃ D : Set G, D.Countable ∧
    ∀ g : G, ∃ h ∈ D, g-h ∈ U

theorem flipGroup_uniformlyLindelof : UniformlyLindelofFixed FlipGroup := by
  intro U hU
  obtain ⟨m,hm⟩ := tailGroup_neighborhood U hU
  obtain ⟨D,hD,h⟩ := tailGroup_head_cover m
  exact ⟨D,hD,fun g => by obtain ⟨v,hv,hgv⟩ := h g; exact ⟨v,hv,hm _ hgv⟩⟩

structure FixedAction (X : Type u) [TopologicalSpace X] where
  act : FlipGroup → X → X
  continuity : Continuous fun p : FlipGroup × X => act p.1 p.2
  zero_act : ∀ x, act 0 x = x
  add_act : ∀ g h x, act (g+h) x = act g (act h x)

def EquivariantInclusion {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (A : FixedAction X) (B : FixedAction Y) : Prop :=
  ∃ f : X → Y, Topology.IsEmbedding f ∧ ∀ g x, f (A.act g x) = B.act g (f x)

def WeightAtMost (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  ∃ b : Set (Set X), TopologicalSpace.IsTopologicalBasis b ∧ Cardinal.mk b ≤ κ

def WeightExactly (X : Type u) [TopologicalSpace X] (κ : Cardinal.{u}) : Prop :=
  WeightAtMost X κ ∧ ∀ ν < κ, ¬WeightAtMost X ν

theorem weightAtMost_aleph0_of_secondCountable (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] : WeightAtMost X ℵ₀ :=
  ⟨TopologicalSpace.countableBasis X,TopologicalSpace.isBasis_countableBasis X,
    Cardinal.mk_le_aleph0_iff.mpr (TopologicalSpace.countable_countableBasis X)⟩

theorem flipGroup_weight : WeightExactly FlipGroup ℵ₀ := by
  refine ⟨weightAtMost_aleph0_of_secondCountable FlipGroup,?_⟩
  intro ν hν
  rintro ⟨B,hB,hcard⟩
  let f (g : FlipGroup) : Set B := {U | g ∈ U.val}
  have hf : Function.Injective f := by
    intro g h hh
    by_contra hgh
    obtain ⟨U,hU,hg,hsub⟩ := hB.exists_subset_of_mem_open
      (show g ∈ ({h} : Set FlipGroup)ᶜ from hgh) isClosed_singleton.isOpen_compl
    have h' : (⟨U,hU⟩ : B) ∈ f h := hh ▸ hg
    exact (hsub h') rfl
  have hm : Cardinal.mk FlipGroup ≤ 2 ^ ν :=
    (Cardinal.mk_le_of_injective hf).trans <| Cardinal.mk_set.trans_le
      (Cardinal.power_le_power_left (by simp) hcard)
  let v (n : ℕ) : FlipGroup := fun k => if k = n then Finsupp.single 0 1 else 0
  have hv : Function.Injective v := by
    intro n m hnm
    by_contra h
    have hh := congrArg (fun g : FlipGroup => g n 0) hnm
    simp [v,h] at hh
  have hInf : ℵ₀ ≤ Cardinal.mk FlipGroup := Cardinal.mk_nat ▸ Cardinal.mk_le_of_injective hv
  obtain ⟨n,rfl⟩ := Cardinal.lt_aleph0.mp hν
  exact (show ((2^n : ℕ) : Cardinal) < ℵ₀ from Cardinal.natCast_lt_aleph0).not_ge (by simpa using hInf.trans hm)

#print axioms flipGroup_uniformlyLindelof
#print axioms flipGroup_weight
end
end IU.FixedGroupHosts
