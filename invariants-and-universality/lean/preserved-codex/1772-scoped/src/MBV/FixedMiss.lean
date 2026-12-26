import MBV.FixedPalette
import MBV.FixedSeen

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {P : Type u} [Preorder P] {ρ : Cardinal.{u}}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage ρ

/-- Once a proposed image v of the root is fixed, its group supplies a
coordinate i. Every possible degree choice there conflicts with every
possible image of that child. This is an equality of Boolean values. -/
theorem StarRead.miss {b : V → Cardinal.{u}} {a : DegreeChoices P ρ}
    {X H : BooleanSimpleGraph B V} (R : StarRead b a X)
    (skip : ∀ v, ∃ i, ∀ r k, Disjoint (a.pick i k) (slotDegree b H v r k))
    {c : B} {f : V → V → B} (hf : ValMapAt c X H f) : c = ⊥ := by
  apply bot_unique
  apply (le_inf le_rfl (hf.1.total R.root)).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro v
  obtain ⟨i,hi⟩ := skip v
  have cov : c ⊓ f R.root v ≤ ⨆ k, a.pick i k := le_top.trans (a.all i).ge
  apply (le_inf le_rfl cov).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro k
  apply (le_inf le_rfl ((inf_le_left.trans inf_le_left).trans (hf.1.total (R.arm i)))).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro z
  let d := c ⊓ f R.root v ⊓ a.pick i k ⊓ f (R.arm i) z
  have hc : d ≤ c := inf_le_left.trans (inf_le_left.trans inf_le_left)
  have hv : d ≤ f R.root v := inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hk : d ≤ a.pick i k := inf_le_left.trans inf_le_right
  have hz : d ≤ f (R.arm i) z := inf_le_right
  have h : d ≤ (⨆ r, (ports (H.bit v) (Index ρ)).atSlot r z) ⊓
      degreeAt (H.bit z) (b k) := seen_on_assignment R (hf.shrink hc) hv hz hk
  apply (le_inf hk h).trans
  rw [iSup_inf_eq,inf_iSup_eq]
  apply iSup_le
  intro r
  exact (inf_le_inf le_rfl (le_iSup (fun w =>
    (ports (H.bit v) (Index ρ)).atSlot r w ⊓ degreeAt (H.bit w) (b k)) z)).trans
      (disjoint_iff_inf_le.mp (hi r k))

/-- The printed palette consists of the infinite cardinals indexed below ρ. -/
def fixedDegree (x : V) : Cardinal.{u} := ℵ_ x.toOrd.val

theorem fixed_palette (hfix : ℵ_ ρ.ord = ρ) :
    Function.Injective (fixedDegree (ρ := ρ)) ∧
    (∀ x : V, ℵ₀ ≤ fixedDegree x) ∧ (∀ x : V, fixedDegree x < ρ) := by
  refine ⟨?_,fun x => aleph0_le_aleph _,fun x =>
    (aleph_lt_aleph.mpr x.toOrd.property).trans_eq hfix⟩
  intro x y eq
  exact (Ordinal.ToType.mk (o := ρ.ord)).symm.injective
    (Subtype.ext (Cardinal.aleph.injective eq))

#print axioms StarRead.miss
#print axioms fixed_palette
end MixedBV
end
