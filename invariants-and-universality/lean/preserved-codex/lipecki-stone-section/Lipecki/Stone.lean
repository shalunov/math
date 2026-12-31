import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-! The one-limit-point space with an isolated point for every natural number. -/
open Set Filter Topology
noncomputable section
namespace Lipecki

def coord (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem coord_pos (n : ℕ) : 0 < coord n := by
  unfold coord
  exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)

theorem coord_injective : Function.Injective coord := by
  intro m n e
  unfold coord at e
  simp only [one_div, inv_inj, add_left_inj, Nat.cast_inj] at e
  exact e

theorem coord_limit : Tendsto coord atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def baseSet : Set ℝ := insert 0 (range coord)
abbrev X := ↥baseSet
instance : CompactSpace X := isCompact_iff_compactSpace.mp coord_limit.isCompact_insert_range

def point (n : ℕ) : X := ⟨coord n, mem_insert_of_mem _ (mem_range_self n)⟩
def infinity : X := ⟨0, mem_insert _ _⟩

theorem classify (x : X) : x = infinity ∨ ∃ n, x = point n := by
  rcases x.property with e|⟨n,e⟩
  · exact .inl (Subtype.ext e)
  · exact .inr ⟨n,Subtype.ext e.symm⟩

theorem point_injective : Function.Injective point :=
  fun _ _ e => coord_injective (congrArg Subtype.val e)

theorem point_ne (n : ℕ) : point n ≠ infinity :=
  fun e => (coord_pos n).ne' (congrArg Subtype.val e)

theorem point_limit : Tendsto point atTop (𝓝 infinity) :=
  tendsto_subtype_rng.mpr coord_limit

theorem isolated (n : ℕ) : IsClopen ({point n} : Set X) := by
  let f := fun i => if i=n then infinity else point i
  have c : Tendsto f atTop (𝓝 infinity) := by
    apply point_limit.congr'
    filter_upwards [eventually_gt_atTop n] with i hi
    exact (ite_eq_right hi.ne').symm
  have e : ({point n} : Set X)ᶜ = insert infinity (range f) := by
    ext x
    constructor
    · intro h
      change x ≠ point n at h
      rcases classify x with rfl|⟨i,rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨i,ite_eq_right (fun e => h (congrArg point e))⟩
    intro h
    change x ≠ point n
    rcases h with rfl|⟨i,rfl⟩
    · exact (point_ne n).symm
    · dsimp [f]
      split
      · exact (point_ne n).symm
      · exact fun e => (by assumption : i ≠ n) (point_injective e)
  refine ⟨isClosed_singleton, isClosed_compl_iff.mp ?_⟩
  rw [e]
  exact c.isCompact_insert_range.isClosed

def tag (n : ℕ) : Bool := decide (Even n)

@[simp] theorem even_tag (n : ℕ) : tag (2*n) = true := by
  simp [tag]
@[simp] theorem odd_tag (n : ℕ) : tag (2*n+1) = false := by
  simp [tag]

def stoneSet : Set (X × Bool) := {z | ∀ n, z.1 = point n → z.2 = tag n}
abbrev S := ↥stoneSet

theorem closed_stone : IsClosed stoneSet := by
  have e : stoneSet = ⋂ n, (Prod.fst ⁻¹' ({point n} : Set X)ᶜ ∪
      Prod.snd ⁻¹' ({tag n} : Set Bool)) := by
    ext z
    simp only [stoneSet,mem_ofPred_eq,mem_iInter,mem_union,mem_preimage,
      mem_compl_iff,mem_singleton_iff,imp_iff_not_or]
  rw [e]
  exact isClosed_iInter fun n => ((isolated n).compl.1.preimage continuous_fst).union
    (isClosed_singleton.preimage continuous_snd)

instance : CompactSpace S := isCompact_iff_compactSpace.mp (closed_stone.isCompact)

def p : C(S, X) := ⟨fun z => z.1.1,continuous_fst.comp continuous_subtype_val⟩
def color : C(S, Bool) := ⟨fun z => z.1.2,continuous_snd.comp continuous_subtype_val⟩

def atom (n : ℕ) : S :=
  ⟨(point n,tag n),fun _ h => congrArg tag (point_injective h)⟩
def endPt (b : Bool) : S :=
  ⟨(infinity,b),fun n h => ((point_ne n) h.symm).elim⟩

@[simp] theorem p_atom (n : ℕ) : p (atom n) = point n := rfl
@[simp] theorem p_endPt (b : Bool) : p (endPt b) = infinity := rfl
@[simp] theorem color_atom (n : ℕ) : color (atom n) = tag n := rfl
@[simp] theorem color_endPt (b : Bool) : color (endPt b) = b := rfl

theorem proj_surj : Function.Surjective p := by
  intro x
  rcases classify x with rfl|⟨n,rfl⟩
  · exact ⟨endPt false,rfl⟩
  exact ⟨atom n,rfl⟩

theorem unique_fiber {z : S} {n : ℕ} (h : p z = point n) : z = atom n :=
  Subtype.ext (Prod.ext h (z.property n h))

theorem classifyS (z : S) : z = endPt (color z) ∨ ∃ n, z = atom n := by
  rcases classify (p z) with h|⟨n,h⟩
  · exact .inl (Subtype.ext (Prod.ext h rfl))
  exact .inr ⟨n,unique_fiber h⟩

theorem atom_injective : Function.Injective atom :=
  fun _ _ e => point_injective (congrArg p e)

theorem isolatedS (n : ℕ) : IsClopen ({atom n} : Set S) := by
  have e : ({atom n} : Set S) = p ⁻¹' {point n} :=
    Set.ext fun _ => ⟨fun h => congrArg p h, fun h => unique_fiber h⟩
  rw [e]
  exact (isolated n).preimage p.continuous

end Lipecki
