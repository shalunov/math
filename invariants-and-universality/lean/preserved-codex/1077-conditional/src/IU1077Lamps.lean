import IU1077Wreath
import RankCut
import Mathlib.MeasureTheory.Group.Arithmetic

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function InvariantsUniversality.RankCut

variable {D E : Type} [Group D] [Group E]

/-- The left Bernoulli shift on the full binary product. -/
def shift (d : D) (b : D → Bool) (a : D) := b (d⁻¹ * a)

theorem shift_mul (d e : D) (b : D → Bool) :
    shift (d*e) b = shift d (shift e b) := by
  funext a
  simp [shift, mul_assoc]

@[simp] theorem shift_one (b : D → Bool) : shift 1 b = b := by
  funext a
  simp [shift]

def bernoulli (D : Type) [Group D] : Setoid (D → Bool) where
  r x y := ∃ d : D, shift d y = x
  iseqv := ⟨fun x => ⟨1, shift_one x⟩, by
    rintro x y ⟨d,rfl⟩
    exact ⟨d⁻¹, by rw [← shift_mul, inv_mul_cancel, shift_one]⟩, by
    rintro x y z ⟨d,rfl⟩ ⟨e,rfl⟩
    exact ⟨d * e, shift_mul d e z⟩⟩

def membership (H : Subgroup D) (d : D) := decide (d ∈ H)

scoped instance subgroupSpace : MeasurableSpace (Subgroup D) :=
  MeasurableSpace.comap membership inferInstance

abbrev sigmaRel (D : Type) [Group D] :=
  MulAction.orbitRel (ConjAct D) (Subgroup D)

theorem sigma_iff (H K : Subgroup D) :
    sigmaRel D H K ↔ ∃ d : D, ConjAct.toConjAct d • K = H := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g,h⟩ => ⟨ConjAct.ofConjAct g,h⟩, fun ⟨d,h⟩ => ⟨_,h⟩⟩

theorem membership_measurable (d : D) : Measurable fun H : Subgroup D => membership H d :=
  (measurable_pi_apply d).comp (Measurable.of_comap_le le_rfl :
    Measurable (membership (D := D)))

theorem conjugate_comap (π : D →* E) (d : D) (H : Subgroup E) :
    ConjAct.toConjAct d • H.comap π = (ConjAct.toConjAct (π d) • H).comap π := by
  apply Subgroup.ext
  intro x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_comap, Subgroup.mem_comap,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv,
    ← ConjAct.toConjAct_inv, ConjAct.toConjAct_smul, ConjAct.toConjAct_smul,
    map_mul, map_mul, map_inv, map_inv, map_inv]

/-- Pullback along an epimorphism reflects conjugacy as well as preserving it. -/
theorem pullback (π : D →* E) (hπ : Surjective π) :
    BorelReduction (sigmaRel E) (sigmaRel D) (Subgroup.comap π) := by
  constructor
  · exact measurable_comap_iff.mpr (measurable_pi_iff.mpr
      fun d => membership_measurable (π d))
  intro H K
  rw [sigma_iff, sigma_iff]
  constructor
  · rintro ⟨e,rfl⟩
    obtain ⟨d,rfl⟩ := hπ e
    exact ⟨d, conjugate_comap π d K⟩
  · rintro ⟨d,h⟩
    rw [conjugate_comap] at h
    exact ⟨π d, Subgroup.comap_injective hπ h⟩

namespace Wr

def lampsOn (b : D → Bool) : Subgroup (Wr D) where
  carrier := {w | w.right = 1 ∧ ∀ a, b a = false → w.left a = 0}
  one_mem' := ⟨rfl, fun _ _ => rfl⟩
  mul_mem' := by
    rintro w v ⟨hw,hb⟩ ⟨hv,hc⟩
    change w.right * v.right = 1 ∧ ∀ a, b a = false →
      (w.left + translate w.right v.left) a = 0
    rw [hw,hv,one_mul,translate_one]
    exact ⟨rfl,fun a ha => by rw [Finsupp.add_apply,hb a ha,hc a ha,zero_add]⟩
  inv_mem' := by
    rintro w ⟨hw,hb⟩
    change w.right⁻¹ = 1 ∧ ∀ a, b a = false → (-translate w.right⁻¹ w.left) a = 0
    rw [hw,inv_one,translate_one]
    exact ⟨rfl,fun a ha => by rw [Finsupp.neg_apply,hb a ha,neg_zero]⟩

theorem test_single (b : D → Bool) (a : D) :
    light (Finsupp.single a 1) ∈ lampsOn b ↔ b a = true := by
  constructor
  · intro h
    by_contra ha
    have ht : (Finsupp.single a (1 : ZMod 2)) a = 0 :=
      h.2 a (Bool.eq_false_iff.mpr ha)
    simp at ht
  intro h
  refine ⟨rfl, fun c hc => ?_⟩
  exact Finsupp.single_eq_of_ne (show c ≠ a by rintro rfl; simp [h] at hc)

theorem lampsOn_injective : Injective (lampsOn (D := D)) := by
  intro b c h
  funext a
  exact Bool.eq_iff_iff.mpr (by rw [← test_single, h, test_single])

theorem lamp_transport (w : Wr D) (b : D → Bool) :
    ConjAct.toConjAct w • lampsOn b ≤ lampsOn (shift w.right b) := by
  intro v hv
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hv
  let z := (ConjAct.toConjAct w)⁻¹ • v
  have hz : z.right = 1 := hv.1
  have he : v = light (translate w.right z.left) := by
    have hx : light z.left = z := Wr.ext rfl hz.symm
    rw [← conjugate_light, hx, ← ConjAct.toConjAct_smul]
    exact (smul_inv_smul (ConjAct.toConjAct w) v).symm
  rw [he]
  refine ⟨rfl, fun a ha => ?_⟩
  change translate w.right z.left a = 0
  rw [translate_apply]
  exact hv.2 _ ha

theorem lamp_conjugacy (w : Wr D) (b : D → Bool) :
    ConjAct.toConjAct w • lampsOn b = lampsOn (shift w.right b) := by
  refine le_antisymm (lamp_transport w b) ?_
  intro v hv
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv]
  have hm := lamp_transport w⁻¹ (shift w.right b)
  change _ ≤ lampsOn (shift w.right⁻¹ (shift w.right b)) at hm
  rw [← shift_mul, inv_mul_cancel, shift_one] at hm
  apply hm
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul]
  exact hv

theorem lampsOn_measurable [Countable D] : Measurable (lampsOn (D := D)) := by
  apply measurable_comap_iff.mpr
  apply measurable_pi_iff.mpr
  intro w
  apply measurable_to_bool
  have he : {b : D → Bool | membership (lampsOn b) w = true} =
      {b : D → Bool | w.right = 1} ∩
        ⋂ a : D, {b : D → Bool | b a = false → w.left a = 0} := by
    ext b
    simp only [Set.mem_ofPred_eq, membership, decide_eq_true_eq, Set.mem_inter_iff,
      Set.mem_iInter]
    rfl
  change MeasurableSet {b : D → Bool | membership (lampsOn b) w = true}
  rw [he]
  refine (MeasurableSet.const _).inter (MeasurableSet.iInter fun a => ?_)
  exact (show Measurable (fun b : D → Bool => b a) from measurable_pi_apply a) (Set.to_countable {v : Bool | v = false → w.left a = 0}).measurableSet

theorem lampsOn_reduction [Countable D] :
    BorelReduction (bernoulli D) (sigmaRel (Wr D)) lampsOn := by
  refine ⟨lampsOn_measurable, fun b c => ?_⟩
  rw [sigma_iff]
  constructor
  · rintro ⟨d,rfl⟩
    exact ⟨move d, lamp_conjugacy _ _⟩
  · rintro ⟨w,h⟩
    rw [lamp_conjugacy] at h
    exact ⟨w.right, lampsOn_injective h⟩

/-- The two reductions composed, with the actual finite-fibre-sum formula. -/
theorem shift_reduction [Countable E] (π : D →* E) (hπ : Surjective π) :
    BorelReduction (bernoulli E) (sigmaRel (Wr D))
      (fun b => (lampsOn b).comap (push π)) := by
  have h := pullback _ (push_surjective π hπ)
  exact ⟨h.1.comp lampsOn_measurable, fun b c =>
    (lampsOn_reduction.2 b c).trans (h.2 _ _)⟩

end Wr
end
end IU1077
