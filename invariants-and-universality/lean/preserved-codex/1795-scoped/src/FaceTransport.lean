import Faces
import Mathlib.SetTheory.Cardinal.Continuum

/-! Connect the literal §17.9.4 systems to the metric decoder. The producer
may supply the minimum via the system invariant v, or via ExactDecoderNumber.
Only its lower bound is used. No choice of presentation of the finite
index set or of the colors is required. -/
noncomputable section
namespace IU179
universe u
open Cardinal IU1631 InvariantsUniversality.MissingColors
open scoped Classical
variable {κ θ : Cardinal.{u}}

def FaceLower (κ θ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (S : Type u) (X : S → Type u),
    #S = n ∧ (∀ i, #(X i) ≤ θ) ∧
    ∀ (J : Type u) (D : J → (S → Color κ) → Color κ),
      Covers (IU1794.dropFace X) D → 2 ^ κ ≤ #J

def FaceNumbers (κ θ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (S : Type u) (X : S → Type u),
    #S = n ∧ (∀ i, #(X i) ≤ θ) ∧
    ExactDecoderNumber (k := κ) (IU1794.dropFace X) (2 ^ κ)

def SystemNumbers (κ θ : Cardinal.{u}) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ (S : Type u) (_ : Nonempty S) (X : S → Type u),
    #S = n ∧ (∀ i, #(X i) ≤ θ) ∧
    (IU1794.faceSystem X).v κ = ↑(2 ^ κ : Cardinal.{u})

theorem FaceNumbers.lower (h : FaceNumbers κ θ) : FaceLower κ θ := by
  intro n hn
  obtain ⟨S,X,he,hs,hnum⟩ := h n hn
  exact ⟨S,X,he,hs,hnum.2⟩

theorem SystemNumbers.lower (h : SystemNumbers κ θ) : FaceLower κ θ := by
  intro n hn
  obtain ⟨S,_,X,he,hs,hnum⟩ := h n hn
  refine ⟨S,X,he,hs,?_⟩
  intro J D hD
  apply le_of_not_gt
  intro hlt
  exact (System.v_spec hnum).2 _ (ord_lt_ord.mpr hlt)
    (System.reindex ((IU1794.cover_iff X D).mpr hD) rfl)

theorem colorBits (hκ : κ = 𝔠) : Nonempty (Color κ ≃ (ℕ → Bool)) := by
  apply lift_mk_eq.{u,0,0}.mp
  rw [mk_ord_toType, hκ, mk_arrow, mk_bool, mk_nat, lift_id, lift_id, two_power_aleph0,
    lift_continuum, lift_continuum]

private def subface {S : Type u} {n : ℕ} (X : S → Type u) (e : Fin n ≃ S) (i : S)
    (y : IU1794.Face X i) : Face (fun j => X (e j)) (e.symm i) :=
  fun j => y ⟨e j.val.down, fun h => j.property (congrArg ULift.up (e.eq_symm_apply.mpr h))⟩

/-- Any list of fewer than 2^κ bit decoders on the chosen finite enumeration
would pull back to a covering list of color decoders on the original axes. -/
theorem FaceLower.missing (h : FaceLower κ θ) (hκ : κ = 𝔠) : MissingFaces κ θ := by
  intro n hn
  obtain ⟨S,X,hS,hs,hnum⟩ := h n hn
  obtain ⟨e'⟩ := mk_eq_nat_iff.mp hS
  let e := e'.symm
  obtain ⟨b⟩ := colorBits hκ
  obtain ⟨c⟩ : Nonempty (Color κ ≃ κ.out) :=
    Cardinal.eq.mp ((mk_ord_toType κ).trans (mk_out κ).symm)
  refine ⟨fun i => X (e i), fun i => hs _, ?_⟩
  intro J hJ D
  let F (j : J) (a : S → Color κ) := b.symm (D j (fun i => c (a (e i))))
  have hncover : ¬ Covers (IU1794.dropFace X) F := fun hD => hJ.not_ge (hnum J F hD)
  unfold Covers at hncover
  push Not at hncover
  obtain ⟨A,hA⟩ := hncover
  let r (x : (i : Fin n) → X (e i)) : IU1794.Tuple X :=
    fun j => (e.apply_symm_apply j) ▸ x (e.symm j)
  have hr (x : IU1794.Tuple X) : r (fun i => x (e i)) = x := by
    funext j
    have key (a d : S) (hd : a = d) : (hd ▸ x a : X d) = x d := by subst d; rfl
    exact key _ _ (e.apply_symm_apply j)
  refine ⟨fun x => b (A (r x)), ?_⟩
  intro j L hL
  apply hA j
  refine ⟨fun i y => c.symm (L (e.symm i) (subface X e i y)), ?_⟩
  intro x
  apply b.injective
  simp only [F, Equiv.apply_symm_apply]
  have hl := hL (fun i => x (e i))
  simp only [hr x] at hl
  refine Eq.trans (congrArg (D j) ?_) hl
  funext i
  change L (e.symm (e i)) (erase (X := fun j => X (e j)) (fun j => x (e j)) (e.symm (e i))) = _
  rw [Equiv.symm_apply_apply]
end IU179

#print axioms IU179.FaceLower.missing
#print axioms IU179.SystemNumbers.lower
#print axioms IU179.FaceNumbers.lower
