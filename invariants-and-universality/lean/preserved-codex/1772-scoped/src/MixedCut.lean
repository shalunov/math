import MixedNames
import MixedProjection
import IUPrintedSmallForcing1771

/-! Pullbacks of arbitrary short rows of events at the actual sparse cut.
At a limit we use the dense closed suborder of the original full product
to decide an entire tuple of restriction indices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace MixedNames
open Set Cardinal Order EastonGround SparseSpectrum MixedSupport

variable {κ θ : Cardinal.{u}} (hκ : κ.IsSingular)
  (A : GroundScale κ θ) (Q : Index κ → Type u) [∀ i, Preorder (Q i)]
  (D : ∀ i, Q i → Prop)
  (hdense : ∀ i x, ∃ q : Subtype (D i), q.val ≤ x)
  (hclosed : ∀ i, ClosedBelow (A.ν i) (Subtype (D i)))
  (hsize : ∀ i, #(Q i) = succ (succ (A.ν i)))
  (gch : ∀ c : Cardinal.{u}, ℵ₀ ≤ c → (2 : Cardinal) ^ c = succ c)
abbrev Full {I : Type u} (R : I → Type u) := (i : I) → R i
local notation "P" => Full Q

section
variable [∀ i, Nonempty (Q i)]
include hκ hdense hclosed hsize gch in
theorem freeze {X : Type u} (i : Index κ) (hx : #X < A.ν i)
    (G : X → PosetRO P) (p : P) :
    ∃ q ≤ p, ∃ H : X → PosetRO ((j : Iio i) → Q j),
      ∀ x, ∀ t ≤ q, (condition t ≤ G x ↔ condition t ≤ (head Q i).pull (H x)) := by
  let e := splitAt Q i
  let T := denseROIso e.symm (fun _ _ => e.symm.le_iff_le)
    (fun q => ⟨e q, (e.symm_apply_apply _).le⟩)
  let F (x : X) (b : ULift.{u} Bool) := if b.down then T (G x) else (T (G x))ᶜ
  have ht (x : X) : (⨆ b, F x b) = ⊤ := by
    apply top_unique
    have h : T (G x) ⊔ (T (G x))ᶜ ≤ ⨆ b, F x b :=
      sup_le (le_iSup (F x) ⟨true⟩) (le_iSup (F x) ⟨false⟩)
    rwa [sup_compl_eq_top] at h
  have hu (x : X) (a b : ULift.{u} Bool) (hne : a ≠ b) : Disjoint (F x a) (F x b) := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    cases a <;> cases b
    · exact (hne rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hne rfl).elim
  obtain ⟨b,hb,H,_,_,he⟩ := ro_short_at_actual_cut hκ A Q D hdense hclosed hsize gch
    i hx F ht hu (e p).2
  let q := e.symm ((e p).1,b)
  have hq : e q = ((e p).1,b) := e.apply_symm_apply _
  refine ⟨q,e.le_iff_le.mp (hq.trans_le (show ((e p).1,b) ≤ e p from ⟨le_rfl,hb⟩)),
    fun x => H x ⟨true⟩,fun x t htq => ?_⟩
  have ht' : (e t).2 ≤ b := ((e.monotone htq).trans_eq hq).2
  have h := he x ⟨true⟩ (e t).1 (e t).2 ht'
  change e.symm (e t) ∈ roSet (G x) ↔ (e t).1 ∈ roSet (H x ⟨true⟩) at h
  rw [e.symm_apply_apply] at h
  rw [Projection.read_condition,condition_le_iff,condition_le_iff]
  exact h

include hκ hdense hclosed hsize gch in
theorem cover_cut {X : Type u} {r : Cardinal.{u}} (hr : ℵ₀ ≤ r)
    (i : Index κ) (hri : r < A.ν i) (hx : #X ≤ r)
    (hp : #((j : Iio i) → Q j) ≤ succ r)
    (cc : DeltaCount.ChainCondition (succ r)
      (@SparseNames.Compatible ((j : Iio i) → Q j) _)) : Cover P X (succ r) := by
  refine ⟨X → PosetRO ((j : Iio i) → Q j),nice_count hr (gch r hr) hp cc hx,
    fun H x => (head Q i).pull (H x),?_⟩
  exact freeze hκ A Q D hdense hclosed hsize gch i (hx.trans_lt hri)

end

include hdense hclosed gch in
theorem cover_union {X J : Type u} {r : Cardinal.{u}} (hr : ℵ₀ ≤ r)
    (hJ : #J ≤ κ.ord.cof) (hj : #J ≤ r)
    (Y : J → Type u) (f : (j : J) → Y j → X)
    (hit : ∀ x, ∃ j y, f j y = x)
    (c : J → Cardinal.{u}) (hc : ∀ j, c j ≤ r)
    (covers : ∀ j, Cover P (Y j) (c j)) : Cover P X (succ r) := by
  classical
  choose K hk E hE using covers
  choose j y hy using hit
  let Render (a : (i : J) → K i) (x : X) := E (j x) (a (j x)) (y x)
  refine ⟨(i : J) → K i,card_pi_le_succ K hr (gch r hr) hj
    (fun i => (hk i).trans (hc i)),Render,fun G p => ?_⟩
  let B := (i : Index κ) → Subtype (D i)
  let raw (b : B) : P := fun i => (b i).val
  have dense (p : P) : ∃ b : B, raw b ≤ p := by
    choose b hb using fun i => hdense i (p i)
    exact ⟨b,hb⟩
  let R (i : J) (b : B) := ∃ k : K i, ∀ z, ∀ t ≤ raw b,
    (condition t ≤ G (f i z) ↔ condition t ≤ E i k z)
  have hR (i : J) (b : B) : ∃ a ≤ b, R i a := by
    obtain ⟨q,hq,k,hk'⟩ := hE i (G ∘ f i) (raw b)
    obtain ⟨a,ha⟩ := dense q
    exact ⟨a,fun x => (ha x).trans (hq x),k,fun z t ht => hk' z t (ht.trans ha)⟩
  have ho (i : J) {b a : B} (hle : a ≤ b) : R i b → R i a := by
    rintro ⟨k,hk'⟩
    exact ⟨k,fun z t ht => hk' z t (ht.trans (show raw a ≤ raw b from fun x => hle x))⟩
  obtain ⟨b,hb⟩ := dense p
  have H : ClosedBelow (succ κ.ord.cof) B :=
    closedBelow_fullPi (fun i => (hclosed i).mono (succ_le_of_lt (A.width i)))
  obtain ⟨a,ha,h⟩ := meet_small_dense H (lt_succ_iff.mpr hJ) R hR ho b
  choose k hK using h
  refine ⟨raw a,fun i => (show raw a i ≤ raw b i from ha i).trans (hb i),k,fun x t ht => ?_⟩
  have h' := hK (j x) (y x) t ht
  rw [hy] at h'
  exact h'
end MixedNames
