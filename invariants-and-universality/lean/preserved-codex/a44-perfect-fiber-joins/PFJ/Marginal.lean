import PFJ.JointTape
import PFJ.Branch

/-!
# The face marginal over a high base

The auxiliary tape contains both the chosen addresses and the bits extracted
from the visible shares. The whole map to this tape preserves fair measure
after integrating the addresses. The selected branches compute this tape
above one fixed degree. Conversely, the tape and a base which supplies the
secrets of the fully visible edges recover all selected branches. On a small
face there are no fully visible edges and the supplied secret tape is zero.
-/

noncomputable section
open MeasureTheory Set Filter Function
open scoped Classical Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41 PFJ.Geo

namespace PFJ.Tree
namespace Marginal

variable {k : ℕ} [NeZero k] {I : Type} [Fintype I] [Nonempty I]

def auxiliary {β : Cantor} (w : Labels k β) (z : I → Cantor) : Cantor :=
  Pack.blend z (Pack.encode (mask z) (Pack.observe (mask z) w))

def collect (k : ℕ) [NeZero k] (x : I → Cantor) : Cantor :=
  Pack.blend (addresses x) (Pack.encode (mask (addresses x)) (merge k x))

theorem collect_cont (hk : 2 ≤ k) : Continuous (collect (I := I) k) := by
  have hfirst : Continuous (addresses (I := I)) := addresses_cont
  have hm : Continuous (fun x : I → Cantor ↦
      ((mask (addresses x) : Pack.Mask k), merge k x)) :=
    ((continuous_mask k).comp hfirst).prodMk merge_cont
  have ht : Continuous (fun x : I → Cantor ↦
      Pack.encode (mask (addresses x)) (merge k x)) := by
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (Pack.continuousAt_encode _ (merge k x) (mask_active (addresses x) hk)).comp
      (f := fun y : I → Cantor ↦ (mask (addresses y), merge k y)) hm.continuousAt
  exact Pack.continuous_blend.comp (f := fun x : I → Cantor ↦
    (addresses x, Pack.encode (mask (addresses x)) (merge k x))) (hfirst.prodMk ht)

theorem collect_branches {β : Cantor} (w : Labels k β) (z : I → Cantor) :
    collect k (branch (raw w) ∘ z) = auxiliary w z := by
  simp only [collect, auxiliary, addresses_branch, merge_obs]

def recover (k : ℕ) [NeZero k] (i : I) (β₀ r : Cantor) : Cantor :=
  let u := Pack.unblend (I := I) r
  branch (Pack.decode (mask (k := k) u.1) (stream k β₀) u.2) (u.1 i)

theorem recover_cont (i : I) : Continuous (uncurry (recover k i)) := by
  let u (p : Cantor × Cantor) := Pack.unblend (I := I) p.2
  have hu : Continuous u := Pack.continuous_unblend.comp continuous_snd
  let V (p : Cantor × Cantor) : Pack.Mask k × Cantor × Cantor :=
    (mask (u p).1, stream k p.1, (u p).2)
  have hv : Continuous V := ((continuous_mask k).comp hu.fst).prodMk
    ((stream_cont.comp continuous_fst).prodMk hu.snd)
  let d := fun p ↦ Pack.decode (V p).1 (V p).2.1 (V p).2.2
  have hd : Continuous d := Pack.continuous_decode.comp hv
  exact branch_cont.comp (f := fun p ↦ (d p, (u p).1 i))
    (hd.prodMk ((continuous_apply i).comp hu.fst))

theorem recover_auxiliary {β β₀ : Cantor} (w : Labels k β) (z : I → Cantor)
    (h : β₀ = β ∨ Fintype.card I < k) (i : I) :
    recover k i β₀ (auxiliary w z) = branch (raw w) (z i) := by
  have hs (e : ℕ) (he : ∀ j : Fin k, mask z e j = true) :
      stream k β₀ e = stream k β e := by
    rcases h with rfl | hsmall
    · rfl
    · exact (hsmall.not_ge (full_card z e he)).elim
  simp only [recover, auxiliary, Pack.unblend_blend]
  rw [Pack.decode_encode (mask z) hs w, ← merge_obs w z]
  exact restrict_branch _ _ _

end Marginal

open Marginal

/-- Pointwise identification of the actual join of the selected branches
with the base joined to the auxiliary tape. No randomness assumption is
needed for this identity, even when addresses coincide. -/
theorem marginal_degree {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (S : Finset (Fin m))
    [Nonempty S] :
    ∀ᶠ a in high, ∀ q, a ≼ q → ∀ β : Cantor, (actualDegree β ≼ q ∨ S.card < k) →
      ∀ (w : Labels k β) (z : Fin m → Cantor),
        face q (S.image (branch (raw w) ∘ z)) =
          dj q (actualDegree (auxiliary w (sel S z))) := by
  have hinv : ∀ᶠ a in high, ∀ i : S, ∀ d, a ≼ d → ∀ b r, actualDegree b ≼ d →
      actualDegree r ≼ d → actualDegree (recover k i b r) ≼ d :=
    eventually_all.mpr fun i ↦ high_two _ (recover_cont i)
  filter_upwards [high_many (collect (I := S) k) univ (collect_cont hk).continuousOn,
    hinv] with a hcol hrec
  intro q hq β hβ w z
  let X := branch (raw w) ∘ z
  let r := auxiliary w (sel S z)
  have ho : ∃ β₀ : Cantor, actualDegree β₀ ≼ q ∧ (β₀ = β ∨ Fintype.card S < k) := by
    rcases hβ with hb | hs
    · exact ⟨β, hb, Or.inl rfl⟩
    · exact ⟨fun _ ↦ false, zero_below _, Or.inr (by simpa using hs)⟩
  obtain ⟨β₀, h₀, hs⟩ := ho
  apply Below.antisymm
  · have hqd := le_dj_left q (actualDegree r)
    apply selected_below hqd
    intro i
    have h := hrec i _ (hq.trans hqd) β₀ r (h₀.trans hqd) (le_dj_right _ _)
    rw [show recover k i β₀ r = _ from recover_auxiliary w (sel S z) hs i] at h
    exact h
  · refine dj_below.mpr ⟨le_face _ _, ?_⟩
    have hl := le_face q (S.image X)
    rw [← collect_branches w (sel S z)]
    exact hcol _ (hq.trans hl) _ (mem_univ _) (selected_le q)

/-- The full label field and all sampled addresses carry the fair auxiliary
tape. This is the distribution on which the conull hypothesis is used. -/
theorem good_marginal {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (S : Finset (Fin m))
    (hS : S.Nonempty) :
    ∀ᶠ a in high, ∀ q, a ≼ q → ∀ β : Cantor, (actualDegree β ≼ q ∨ S.card < k) →
      ∀ A : Set Degree, ConullAt q A →
        ∀ᵐ t ∂joint (prob k β) m, face q (S.image (branch (raw t.1) ∘ t.2)) ∈ A := by
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  filter_upwards [marginal_degree hk S] with a he
  intro q hq β hβ A hA
  have hp : MeasurePreserving (fun t : Labels k β × (Fin m → Cantor) ↦ auxiliary t.1 (sel S t.2))
      (joint (prob k β) m) Martin.fairCoin :=
    Pack.joint_law_restrict S (stream k β) (continuous_mask k).measurable
      (fun z ↦ mask_active z hk)
  have haux : ∀ᵐ r ∂Martin.fairCoin, dj q (actualDegree r) ∈ A := hA
  filter_upwards [hp.quasiMeasurePreserving.ae haux] with t ht
  rw [he q hq β hβ t.1 t.2]
  exact ht

end PFJ.Tree
