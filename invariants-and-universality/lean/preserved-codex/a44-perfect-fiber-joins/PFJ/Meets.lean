import PFJ.Overlap
import PFJ.Transport

/-! Simultaneous actual meets. The first stage allows all addresses.
The second stage uses the independent private addresses to remove them. -/
noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Cyclic PFJ.Geo PFJ.Cyclic.Color

namespace PFJ.Tree
variable {k m : ℕ}

theorem baseTape_cont (q : Degree) (u : Cantor) : Continuous (baseTape (k := k) q u) :=
  cont_pair continuous_const (cont_pair continuous_const wrap_cont)

theorem fixed_addresses (k : ℕ) [NeZero k] (S T : Finset (Fin m)) :
    ∀ᶠ a in high, ∀ q p, a ≼ q → a ≼ p → ∀ β : Cantor, (rep q = β ∨ S.card < k) →
      ∀ z : Fin m → Cantor, Injective z → ∀ᵐ w ∂prob k β,
        LowerTest q p S T (branch (raw w) ∘ z) z := by
  obtain ⟨put,get,_,hg,he,hd⟩ := zip_exists (Finset.univ : Finset (Fin m))
  filter_upwards [simulation k S T get hg,high_shared k S T,high_face_access k get hg]
    with a hsim hs ha
  intro q p haq hap β hβ z hz
  have heq : get (put z) = z := funext fun i => he z i (Finset.mem_univ i)
  let c := overlap k S T z
  let l := exclusive k S T z
  let r := exclusive k T S z
  let Z := baseTape (k := k) q (put z)
  let W := baseTape (k := k) p (put z)
  have sam : ∀ x : Labels k β, ∀ᵐ u ∂Martin.fairCoin,
      Martin.Computability.Reduces (wrap (sample c l (stream k β) (pos k) (masked c x) u))
        (Martin.Computability.join (Z (masked c x)) u) := by
    intro x
    refine Eventually.of_forall fun u => ?_
    have h := hsim q haq β hβ (put z) (masked c x) u
    rw [heq] at h
    exact h
  have h := ae_masked c l r (stream k β) (disjoint_masks S T z) (pos k)
    (Z := Z) (W := W) (D := wrap) (F := wrap) (baseTape_cont _ _).measurable
    (baseTape_cont _ _).measurable wrap_cont.measurable wrap_cont.measurable sam
  have hcl : Color.union c l = seen k S z := left_mask S T z
  have hcr : Color.union c r = seen k T z := right_mask S T z
  rw [hcl,hcr] at h
  filter_upwards [h] with w hw
  intro d hu hv
  have hh := common_degree_iff.mpr hw d
    (hu.trans (ha q haq S β w z (put z) heq (masked c w)))
    (hv.trans (ha p hap T β w z (put z) heq (masked c w)))
  apply hh.trans
  rw [show Z = baseTape (k := k) q (put z) from rfl,baseTape_degree,dj_below,dj_below]
  refine ⟨(le_face _ _).trans (le_face _ _),hd z _ ?_,(hs q haq β w z hz).trans (le_face _ _)⟩
  intro i
  exact point_le_face _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)

end PFJ.Tree
